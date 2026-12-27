import Targets

/-! Kernel-evaluated finite counts. The correctness proofs live in SepBridge. -/
namespace P8.Sep

def down (x : Nat) : Option Nat → Bool
  | none => false
  | some y => decide (y < x)

def allow (s : Word) (x : Nat) (next : Option Nat) : Bool :=
  down x next == s.contains x

/-- Enumerate all admissible words on the current unused letters.
The guard tests the first letter on behalf of the predecessor. At the end
of the word it receives none, preventing a last-letter descent. -/
def gen (s : Word) : Nat → Word → (Option Nat → Bool) → List Word
  | 0, _, g => if g none then [[]] else []
  | k+1, l, g => (l.filter fun x => g (some x)).flatMap fun x =>
      (gen s k (l.erase x) (allow s x)).map (x :: ·)

/-- Compare the next value with its immediate neighbours in the rank order
of the prefix. A failed comparison discards all continuations. -/
structure Test where
  two : Nat → Nat → Bool
  three : Nat → Nat → Nat → Bool
  four : Nat → Nat → Nat → Nat → Bool

def someTail (f : Nat → Word → Bool) : Word → Bool
  | [] => false
  | x :: w => f x w || someTail f w

def hit (r : Test) : Word → Bool :=
  someTail fun a => someTail fun b v =>
    r.two a b && someTail (fun c u =>
      r.three a b c && someTail (fun d _ => r.four a b c d) u) v

def pass (r : Test) (a b c d : Nat) : Bool :=
  r.two a b && r.three a b c && r.four a b c d

def tally (n : Nat) (s : Word) (r : Test) : Nat :=
  ((gen s n (List.range' 1 n) (fun _ => true)).filter (fun w => !hit r w)).length

/-- Contribution from words beginning with x. It keeps the larger
computations in separately replayable declarations. -/
def branch (k : Nat) (s : Word) (r : Test) (x : Nat) : Nat :=
  ((gen s k ((List.range' 1 (k+1)).erase x) (allow s x)).filter
    (fun w => !hit r (x :: w))).length
end P8.Sep
