"""Read-only review gate for the migration snapshot. Run from the workspace root."""

import ast
import collections
import functools
import hashlib
import json
import pathlib

HERE = pathlib.Path(__file__).parent


def rows(file):
    return [s.split("\t") for s in (HERE / file).read_text().splitlines()]


def digest(data):
    raw = json.dumps(data, sort_keys=True, ensure_ascii=False, separators=(",", ":"))
    return hashlib.sha256(raw.encode()).hexdigest()


@functools.cache
def targets(package):
    """Read literal rule attributes without executing BUILD files."""
    module = ast.parse(pathlib.Path(package, "BUILD.bazel").read_text())
    constants = {}
    rules = {}
    for node in module.body:
        if isinstance(node, ast.Assign) and isinstance(node.targets[0], ast.Name):
            constants[node.targets[0].id] = node.value
        if isinstance(node, ast.Expr) and isinstance(node.value, ast.Call):
            attrs = {kw.arg: kw.value for kw in node.value.keywords}
            if "name" in attrs:
                rules[ast.literal_eval(attrs["name"])] = (node.value.func.id, attrs, constants)
    return rules


def target(label):
    package, name = label.removeprefix("//").split(":")
    return targets(package)[name]


def policy(label):
    kind, attrs, constants = target(label)
    assert kind == "lean_assurance_test" and ast.literal_eval(attrs["policy_mode"]) == "exact", label
    types = ast.literal_eval(attrs["principal_theorem_types"])
    assert sorted(types) == sorted(ast.literal_eval(attrs["principal_theorems"])), label
    limits = {}
    for k, value in attrs.items():
        if k.startswith("expected_") or k in ("allowed_axioms", "unaudited_module_prefixes", "module_prefixes"):
            limits[k] = ast.literal_eval(constants[value.id] if isinstance(value, ast.Name) else value)
    modules = limits.pop("module_prefixes")
    # The snapshot predates CommonUtils. Require exactly that addition to
    # each policy importing CEL, then check every original limit by digest.
    if label not in {"//lean:boolean_laws_assurance", "//lean:schema_numeric_assurance"}:
        prefixes = limits["unaudited_module_prefixes"]
        assert prefixes.count("CommonUtils") == 1, label
        prefixes.remove("CommonUtils")
    return len(types), digest(types), digest(limits), modules


def verify_policies():
    expected = rows("assurance.tsv")[1:]
    assert len(expected) == 18 and sum(int(r[1]) for r in expected) == 238
    for label, count, types, limits, modules in expected:
        n, actual, actual_limits, prefixes = policy(label)
        assert (n, actual, actual_limits) == (int(count), types, limits), label
        assert set(modules.split(",")) <= set(prefixes), label


def cases(stem, n):
    data = [json.loads(s) for s in (HERE / (stem + ".jsonl")).read_text().splitlines()]
    assert len(data) == n, stem
    return data


def verify_tests():
    mapping = rows("tests.tsv")[1:]
    names = {(path, name) for path, name, *_ in mapping}
    assert len(mapping) == len(names) == 114
    # Sorted (file, test) pairs from the Go reference tree, independently
    # cross-checked with all top-level passing tests in go test -json.
    assert digest(sorted(names)) == "c019934affb64977dcfbe38fb753d53cbeb20e1e70b6f36fd1c742ac82784c51"
    types = cases("types", 662)
    standalone = [r for r in types if r[0] == "TestTranslate"]
    assert len(standalone) == 100
    assert digest(standalone) == "0017d9acc82a2c12c3eab15fa10ab1029d0ea23ff6d0f851efe1089db3bb4d74"
    replay = collections.Counter(r[0] for r in cases("requests", 43) + types)
    for path, name, count, gate, scope in mapping:
        assert replay.pop(name, 0) == int(count), name
        assert target(gate)[0].endswith("_test") and scope, name
    assert not replay, replay
    assert sum(r[2] == 0 for r in cases("parse", 1049)) == 29
    assert sum(r[1] for r in cases("regex", 104)) == 64
    assert sum(len(r[1]) for r in cases("probes", 48)) == 526
    status = collections.Counter(r[3] for r in rows("semantic.tsv"))
    assert status == {"true": 168, "false": 48, "error": 97}
    assert len(rows("schemas.tsv")) == 55
    source = pathlib.Path("cmd/sourcecert/SourceCertificates.lean").read_text()
    inputs = rows("certificates.tsv")
    actual = [s for s in source.splitlines() if s.startswith("derive_cel ")]
    assert len(inputs) == 198
    assert actual == [f'derive_cel certificate{i} "{ty}" "{expr}"'
                      for i, (ty, expr) in enumerate(inputs)]
    registry = pathlib.Path("Conformance/corpus_registry.tsv").read_text().splitlines()
    assert collections.Counter(s.split("\t")[1] for s in registry[1:]) == {
        "supported": 2, "rejected": 6, "deferred": 28}
    assert pathlib.Path("Conformance/expected_failures.yaml").read_text().strip() == "{}"


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertion checking required")
    verify_policies()
    verify_tests()
    print("114 legacy tests mapped, 18 exact policies checked, 238 types unchanged")
