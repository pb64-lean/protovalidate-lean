module
public import Std.Data.HashMap.Basic
public import Protovalidate.Cel

/-!
Hand-written stand-ins for grpc-lean-generated message structures, giving the
CEL corpus message-level expressions (`this.field` selects, `has(...)`)
something to elaborate against. Shapes follow the grpc-lean protobuf codegen
conventions: verbatim snake_case field names, `Option` for explicit-presence
fields, fixed-width scalars.
-/

@[expose] public section

abbrev «end» := Bool

namespace CelTest

structure Shipment where
  state : String
  tracking : Option String
  a : Option Int32
  b : Option Int32

/-- Presence predicates mirroring the base codegen's generated `has_<field>`. -/
def Shipment.has_tracking (s : Shipment) : Bool := s.tracking.isSome
def Shipment.has_a (s : Shipment) : Bool := s.a.isSome
def Shipment.has_b (s : Shipment) : Bool := s.b.isSome

structure Range where
  start_time : Int64
  end_time : Int64

/-- Proto field names that collide with Lean keywords arrive guillemet-quoted. -/
structure Weird where
  «end» : Int32
  «from» : Int32

structure Helpers where
  encode_ : Int64 := 0
  decode_ : Int64 := 0
  «end» : Int64 := 0
  deriving BEq

def Helpers.has_encode_ (x : Helpers) := x.encode_ != 0
def Helpers.has_decode_ (x : Helpers) := x.decode_ != 0
def Helpers.has_end (x : Helpers) := x.«end» != 0

abbrev MaybeHelpers := Option Helpers
abbrev Numbers := Array Int64
abbrev StoredKey (α : Type) := α

-- Descriptor-free records expose their stored keys through the actual
-- Lean type, including parameters and fields below other record types.
structure Keyed (κ : Type) [BEq κ] [Hashable κ] where
  entries : Std.HashMap κ Bool

instance [BEq κ] [Hashable κ] : BEq (Keyed κ) := ⟨fun a b => a.entries == b.entries⟩

-- Ordinary definitions require unfolding during stored-key validation.
def KeyAlias (κ : Type) [BEq κ] [Hashable κ] := κ deriving BEq, Hashable
def Keys (κ : Type) [BEq κ] [Hashable κ] := Std.HashMap κ Bool deriving BEq
def OptKeys (κ : Type) [BEq κ] [Hashable κ] := Option (Keys κ)

-- These aliases need CEL null and empty tests even without any stored keys.
def OptStr := Option String deriving BEq
def Strs := Array String
def NestedStr := Option OptStr deriving BEq
def MyInt32 := Int32

structure AliasFields where
  f : OptStr
  g : Strs

-- Field aliases must work independently of how the record is validated.
structure NodeI where
  label : OptStr
  tags : Strs
  attrs : Std.HashMap Cel.LiteralKey Bool := {}
  kids : List NodeI := []

def NodeI.valid : NodeI → Bool
  | ⟨_, _, attrs, kids⟩ => Cel.MapKeys.valid attrs && kids.attach.all (fun child => child.val.valid)
decreasing_by
  have := List.sizeOf_lt_of_mem child.property
  simp_wf
  omega

instance : Cel.MapKeys NodeI := ⟨some NodeI.valid⟩

structure FixedI where
  label : OptStr
  tags : Strs

instance : Cel.MapKeys FixedI := ⟨none⟩

inductive Choice (α : Type) where
  | m (x : α)
  | pair (x y : α)
  | n
  deriving BEq

structure KeyEnvelope (κ : Type) [BEq κ] [Hashable κ] where
  entries : Keys κ

instance [BEq κ] [Hashable κ] : BEq (KeyEnvelope κ) := ⟨fun a b => a.entries == b.entries⟩

structure Bundle (α : Type) where
  items : List (Option α)
  deriving BEq

-- Vary the storage under the reserved name to check that a real map
-- cannot escape validation just by sharing the name of a wire field.
structure Wire (ω α : Type) where
  «Unknown.Fields» : ω
  payload : α

structure WithAlias where
  child : MaybeHelpers := none
  nested : Option MaybeHelpers := none
  label : Option String := none
  sibling : MaybeHelpers := none

-- Only this projection has a protobuf-style default getter.
def WithAlias.siblingD (x : WithAlias) := x.sibling.getD {}

-- Neither a projection nor an unrelated method is a protobuf accessor.
structure AccessorCollision where
  v : Option String
  vD : String
  has_v : Bool
  w : Option String := none

def AccessorCollision.has_w (_ : String) := true
def AccessorCollision.wD (_ : AccessorCollision) : Int64 := 1

-- A oneof accessor family must agree on the arm's value type.
def AccessorCollision.arm (_ : AccessorCollision) := "unrelated"
def AccessorCollision.has_arm (_ : AccessorCollision) := true
def AccessorCollision.armD (_ : AccessorCollision) : Bool := true

structure Fields where
  v : Option String := some "present"

structure Child extends Fields where
  vD : String := "unrelated"
  has_v : Bool := false

structure Envelope where
  encode_ : Option Helpers
  decode_ : Option Helpers
  «end» : Option Helpers

def Envelope.encode_D (x : Envelope) := x.encode_.getD {}
def Envelope.decode_D (x : Envelope) := x.decode_.getD {}
def Envelope.endD (x : Envelope) := x.«end».getD {}

structure Order where
  enabled : Bool
  url : String

structure Line where
  qty : Int32
  enabled : Bool

structure Cart where
  items : Array Line
  by_name : Std.HashMap String Line
  pages : Array (Std.HashMap String Line)

structure Flags where
  a : Int32
  b : Int32
  c : Int32

/-- Stand-in for a generated enum: CEL compares enums as integers, so the
plugin routes enum-typed values through the generated `.toInt32` view. -/
inductive Tier where
  | «Unknown.Value» (n : Int32)
  | TIER_UNSPECIFIED
  | BASIC
  | PREMIUM
deriving DecidableEq

def Tier.toInt32 : Tier → Int32
  | .«Unknown.Value» n => n
  | .TIER_UNSPECIFIED => 0
  | .BASIC => 1
  | .PREMIUM => 2

end CelTest
