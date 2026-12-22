module

public import Protovalidate.Cel.Format
import all Protovalidate.Cel.Format

/-! Universal recognizer bounds complement the finite `//Test:format_corpus_test` corpus. -/

@[expose] public section

namespace Cel.Format

open CommonUtils

/-! ## IPv4 -/

theorem ipv4Octet?_le_255 {p : String} {v : Nat} (h : ipv4Octet? p = some v) : v ≤ 255 := by
  simp [ipv4Octet?, Net.Ipv4.parseOctet?, guard, Option.bind_eq_some_iff] at h
  exact h.2.2 ▸ Nat.le_of_lt_succ h.2.1.1

/-- Accumulating octets base-256 keeps the running value under `256 ^ n`
(stated with the accumulator general so it inducts). -/
theorem ipv4Fold_bound (l : List String) : ∀ (acc v : Nat),
    l.foldlM (fun acc p => (ipv4Octet? p).map (acc * 256 + ·)) acc = some v →
    v + 1 ≤ (acc + 1) * 256 ^ l.length := by
  induction l with
  | nil =>
    intro acc v h
    simp only [List.foldlM] at h
    simp only [pure] at h
    injection h with h
    subst h
    simp
  | cons p rest ih =>
    intro acc v h
    simp only [List.foldlM] at h
    cases ho : ipv4Octet? p with
    | none => rw [ho] at h; simp at h
    | some o =>
      rw [ho] at h
      simp only [Option.map_some] at h
      simp only [bind, Option.bind] at h
      have hb := ih _ _ h
      have h255 := ipv4Octet?_le_255 ho
      calc v + 1 ≤ (acc * 256 + o + 1) * 256 ^ rest.length := hb
        _ ≤ (acc + 1) * 256 * 256 ^ rest.length := Nat.mul_le_mul_right _ (by omega)
        _ = (acc + 1) * 256 ^ (rest.length + 1) := by rw [Nat.pow_succ]; ac_rfl

/-- An address that parses has exactly four dot-separated parts. -/
theorem ipv4Value?_length {s : String} {v : Nat} (h : ipv4Value? s = some v) :
    (s.splitOn ".").length = 4 := by
  simp only [ipv4Value?] at h
  split at h
  · exact absurd h (by simp)
  · rename_i hlen
    simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hlen
    exact hlen

/-- Every accepted IPv4 address denotes a 32-bit number. -/
theorem ipv4Value?_lt {s : String} {v : Nat} (h : ipv4Value? s = some v) : v < 2 ^ 32 := by
  have hlen := ipv4Value?_length h
  simp only [ipv4Value?] at h
  split at h
  · exact absurd h (by simp)
  · have hb := ipv4Fold_bound _ 0 v h
    rw [hlen] at hb
    have h256 : (0 + 1) * (256 : Nat) ^ 4 = 2 ^ 32 := by decide
    omega

theorem isIpv4_splitOn_length {s : String} (h : isIpv4 s = true) :
    (s.splitOn ".").length = 4 := by
  simp only [isIpv4, Option.isSome_iff_exists] at h
  obtain ⟨v, hv⟩ := h
  exact ipv4Value?_length hv

/-! ## Hostnames, ports, versions -/

theorem isHostname_length {s : String} (h : isHostname s = true) : s.length ≤ 253 :=
  Net.isHostname_length_le h

private theorem decimal_fold {cs : List Char} {acc v : Nat}
    (h : Digits.natOfDigits acc cs = some v) :
    cs.foldl (fun acc c => acc * 10 + (c.toNat - 48)) acc = v := by
  induction cs generalizing acc with
  | nil => exact Option.some.inj h
  | cons c cs ih =>
    rw [Digits.natOfDigits] at h
    split at h
    · exact ih h
    · contradiction

/-- An accepted port denotes a number in the 16-bit range. -/
theorem isPort_le {s : String} (h : isPort s = true) :
    s.toList.foldl (fun acc c => acc * 10 + (c.toNat - 48)) 0 ≤ 65535 := by
  simp only [isPort, Bool.and_eq_true, Option.isSome_iff_exists] at h
  obtain ⟨port, hp⟩ := h.2
  have hn := (Net.parsePort?_eq_some_iff s port).mp hp
  unfold Digits.parseNat? Digits.natOfDigitsFull at hn
  split at hn
  · contradiction
  · rw [decimal_fold hn]
    exact Net.parsePort?_le_65535 hp

/-- Only versions 0, 4 and 6 are ever accepted: `isIp(s, 5)` is false for every
`s`, matching protovalidate (whose conformance suite tests exactly that). -/
theorem isIp_version {s : String} {version : Int} (h : isIp s version = true) :
    version = 0 ∨ version = 4 ∨ version = 6 := by
  simp only [isIp] at h
  repeat' first | split at h | cases h
  all_goals simp_all

end Cel.Format
