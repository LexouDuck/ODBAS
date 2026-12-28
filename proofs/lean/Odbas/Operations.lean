/-! Operations of the catalogue that have no name of their own in core Lean.
The truth tables of `right`, `notRight`, `left`, `notLeft` (⊢ ⊬ ⊣ ⌿|) are those given
in the notes of the original spreadsheet. -/

namespace Odbas.Bool

abbrev constTrue  (_ _ : Bool) : Bool := true
abbrev constFalse (_ _ : Bool) : Bool := false
abbrev nand  (a b : Bool) : Bool := !(a && b)
abbrev nor   (a b : Bool) : Bool := !(a || b)
abbrev iff   (a b : Bool) : Bool := a == b
abbrev imp   (a b : Bool) : Bool := !a || b
abbrev nimp  (a b : Bool) : Bool := a && !b
abbrev conv  (a b : Bool) : Bool := a || !b
abbrev nconv (a b : Bool) : Bool := !a && b
abbrev right    (_ b : Bool) : Bool := b
abbrev notRight (_ b : Bool) : Bool := !b
abbrev left     (a _ : Bool) : Bool := a
abbrev notLeft  (a _ : Bool) : Bool := !a

end Odbas.Bool

namespace Odbas

abbrev Empty.op (a _ : Empty) : Empty := a
abbrev Empty.rel (_ _ : Empty) : Prop := False
abbrev Unit.op (_ _ : Unit) : Unit := ()

def Nat.factorial : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * Nat.factorial n

end Odbas
