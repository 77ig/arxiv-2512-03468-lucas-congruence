/-
SPDX-License-Identifier: MIT
-/
module

public import Init

/-!
# Adjacent Prime-Power Congruences for Lucas V Sequences

Ross, Shen, and Cai, *Cyclotomic Congruences and Lucas Sequences* (arXiv:2512.03468),
Corollary 2.4(c): for any integers `P, Q`, any prime `p`, any `k : Nat`, and any positive
integer `n`, the Lucas V sequence defined by `lucasV P Q 0 = 2`, `lucasV P Q 1 = P`, and
`lucasV P Q (m + 2) = P * lucasV P Q (m + 1) - Q * lucasV P Q m` satisfies
`(p : Int) ^ (k + 1) ∣ lucasV P Q (p ^ (k + 1) * n) - lucasV P Q (p ^ k * n)`.
-/

namespace RossShenCaiLucasV

@[expose] public def isPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

@[expose] public def lucasV (P Q : Int) : Nat → Int
  | 0 => 2
  | 1 => P
  | n + 2 => P * lucasV P Q (n + 1) - Q * lucasV P Q n

public theorem ross_shen_cai_lucasV_congruence
    (P Q : Int) (p k n : Nat) (hp : isPrime p) (hn : 0 < n) :
    ((p : Int) ^ (k + 1)) ∣ lucasV P Q (p ^ (k + 1) * n) - lucasV P Q (p ^ k * n) := by
  sorry

end RossShenCaiLucasV
