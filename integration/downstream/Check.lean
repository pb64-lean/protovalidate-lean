import WindowValid.window

open client.v1

example (x : Valid.Window) : 0 ≤ x.start.val := x.start.property
example (x : Valid.Window) : x.start.val < x.finish := x.ordered
example (b : Window) (x : Valid.Window) (h : Valid.Window.validate b = .ok x) :
    b.start < b.finish := (Valid.Window.validate_sound h).ordered

example (time : Cel.Timestamp) (b : Window) :
    Valid.Window.ValidPred b ↔ Valid.Window.schemaRules.Accepts
      (Valid.Window.schemaBackend time) (Valid.Window.schemaValue b) :=
  Valid.Window.schema_verified time b

def main : IO Unit := do
  let .ok x := Valid.Window.validate {start := 2, finish := 7} | throw (IO.userError "rejected")
  unless x.start.val == 2 && x.finish == 7 do throw (IO.userError "values changed")
  for (start,id) in [(-1,"int64.gte"), (7,"ordered")] do
    let .error v := Valid.Window.validate {start, finish := 7} | throw (IO.userError "accepted")
    unless v.ruleId == id do throw (IO.userError s!"wrong violation {v}")
