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

/-! ### Elementary primality helpers (pure Init) -/

private theorem isPrime_pos {p : Nat} (hp : isPrime p) : 0 < p := by
  have := hp.1; omega

private theorem isPrime_one_lt {p : Nat} (hp : isPrime p) : 1 < p := by
  have := hp.1; omega

private theorem isPrime_not_dvd_one {p : Nat} (hp : isPrime p) : ¬ p ∣ 1 := by
  intro h
  have := Nat.le_of_dvd (by omega) h
  have := hp.1
  omega

private theorem isPrime_dvd_mul {p a b : Nat} (hp : isPrime p) (h : p ∣ a * b) :
    p ∣ a ∨ p ∣ b := by
  by_cases ha : p ∣ a
  · exact Or.inl ha
  · right
    have hg : Nat.gcd p a = 1 := by
      rcases hp.2 (Nat.gcd p a) (Nat.gcd_dvd_left p a) with h1 | h2
      · exact h1
      · exfalso; apply ha; rw [← h2]; exact Nat.gcd_dvd_right p a
    have h1 : p ∣ Nat.gcd (p * b) (a * b) := Nat.dvd_gcd (Nat.dvd_mul_right p b) h
    rw [Nat.gcd_mul_right, hg, Nat.one_mul] at h1
    exact h1

private theorem isPrime_eq_two_or_odd {p : Nat} (hp : isPrime p) : p = 2 ∨ p % 2 = 1 := by
  by_cases h2 : p % 2 = 0
  · left
    have hd : 2 ∣ p := Nat.dvd_of_mod_eq_zero h2
    rcases hp.2 2 hd with h | h
    · omega
    · exact h.symm
  · right; omega

private theorem dvd_prime_pow_exists {p : Nat} (hp : isPrime p) :
    ∀ {r d : Nat}, d ∣ p ^ r → ∃ j, j ≤ r ∧ d = p ^ j := by
  intro r
  induction r with
  | zero =>
    intro d hd
    simp only [Nat.pow_zero] at hd
    exact ⟨0, Nat.le_refl 0, Nat.eq_one_of_dvd_one hd⟩
  | succ r ih =>
    intro d hd
    by_cases hpd : p ∣ d
    · obtain ⟨d', rfl⟩ := hpd
      rw [Nat.pow_succ'] at hd
      have hd' : d' ∣ p ^ r := Nat.dvd_of_mul_dvd_mul_left (isPrime_pos hp) hd
      obtain ⟨j, hj, rfl⟩ := ih hd'
      exact ⟨j + 1, Nat.succ_le_succ hj, by rw [Nat.pow_succ']⟩
    · have hg : Nat.gcd d p = 1 := by
        rcases hp.2 (Nat.gcd d p) (Nat.gcd_dvd_right d p) with h1 | h2
        · exact h1
        · exfalso; apply hpd; rw [← h2]; exact Nat.gcd_dvd_left d p
      have hdrop : ∀ m : Nat, d ∣ p ^ m → d ∣ 1 := by
        intro m
        induction m with
        | zero => intro hm; simpa using hm
        | succ m ihm =>
          intro hm
          rw [Nat.pow_succ'] at hm
          have h1 : d ∣ Nat.gcd (d * p ^ m) (p * p ^ m) :=
            Nat.dvd_gcd (Nat.dvd_mul_right d (p ^ m)) hm
          rw [Nat.gcd_mul_right, hg, Nat.one_mul] at h1
          exact ihm h1
      exact ⟨0, Nat.zero_le _, Nat.eq_one_of_dvd_one (hdrop (r + 1) hd)⟩

/-! ### Part 1: 2x2 integer matrices and Lucas V trace identity -/

private structure Mat2 where
  a : Int
  b : Int
  c : Int
  d : Int

private def Mat2.one : Mat2 := ⟨1, 0, 0, 1⟩

private def Mat2.mul (X Y : Mat2) : Mat2 :=
  ⟨X.a * Y.a + X.b * Y.c, X.a * Y.b + X.b * Y.d,
   X.c * Y.a + X.d * Y.c, X.c * Y.b + X.d * Y.d⟩

private def Mat2.pow (X : Mat2) : Nat → Mat2
  | 0 => Mat2.one
  | n + 1 => Mat2.mul (Mat2.pow X n) X

private def Mat2.tr (X : Mat2) : Int := X.a + X.d

private def Mat2.entry (X : Mat2) (i j : Bool) : Int :=
  match i, j with
  | false, false => X.a
  | false, true => X.b
  | true, false => X.c
  | true, true => X.d

private theorem Mat2.mul_assoc (X Y Z : Mat2) :
    (X.mul Y).mul Z = X.mul (Y.mul Z) := by
  cases X; cases Y; cases Z
  simp only [Mat2.mul, Mat2.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

private theorem Mat2.one_mul (X : Mat2) : Mat2.one.mul X = X := by
  cases X; simp [Mat2.one, Mat2.mul]

private theorem Mat2.mul_one (X : Mat2) : X.mul Mat2.one = X := by
  cases X; simp [Mat2.one, Mat2.mul]

private theorem Mat2.pow_add (X : Mat2) (m n : Nat) :
    X.pow (m + n) = (X.pow m).mul (X.pow n) := by
  induction n with
  | zero => simp [Mat2.pow, Mat2.mul_one]
  | succ n ih =>
    rw [Nat.add_succ, Mat2.pow, Mat2.pow, ih, Mat2.mul_assoc]

private theorem Mat2.pow_succ_left (X : Mat2) (m : Nat) :
    X.pow (m + 1) = X.mul (X.pow m) := by
  have h := Mat2.pow_add X 1 m
  rw [Nat.add_comm] at h
  simpa [Mat2.pow, Mat2.one_mul] using h

private theorem Mat2.pow_mul (X : Mat2) (m n : Nat) :
    X.pow (m * n) = (X.pow m).pow n := by
  induction n with
  | zero => simp [Mat2.pow]
  | succ n ih =>
    rw [Nat.mul_succ, Mat2.pow_add, Mat2.pow, ih]

private theorem Mat2.entry_mul (X Y : Mat2) (i j : Bool) :
    (X.mul Y).entry i j =
      X.entry i false * Y.entry false j + X.entry i true * Y.entry true j := by
  cases i <;> cases j <;> rfl

private def compMat (P Q : Int) : Mat2 := ⟨P, -Q, 1, 0⟩

private theorem tr_mul_compMat_sq (X : Mat2) (P Q : Int) :
    ((X.mul (compMat P Q)).mul (compMat P Q)).tr =
      P * (X.mul (compMat P Q)).tr - Q * X.tr := by
  cases X
  simp only [compMat, Mat2.mul, Mat2.tr]
  grind

private theorem tr_pow_compMat (P Q : Int) : ∀ n : Nat, ((compMat P Q).pow n).tr = lucasV P Q n
  | 0 => by simp [Mat2.pow, Mat2.one, Mat2.tr, lucasV]
  | 1 => by simp [Mat2.pow, Mat2.one, Mat2.mul, Mat2.tr, compMat, lucasV]
  | n + 2 => by
    rw [Mat2.pow, Mat2.pow, tr_mul_compMat_sq, ← Mat2.pow,
      tr_pow_compMat P Q (n + 1), tr_pow_compMat P Q n, lucasV]

/-! ### Part 2: Cyclic words and trace expansion -/

private def allWords : Nat → List (List Bool)
  | 0 => [[]]
  | n + 1 => (allWords n).map (false :: ·) ++ (allWords n).map (true :: ·)

private def openWeight (B : Mat2) (a : Bool) : List Bool → Bool → Int
  | [], b => B.entry a b
  | x :: xs, b => B.entry a x * openWeight B x xs b

private def cycWeight (B : Mat2) : List Bool → Int
  | [] => 1
  | a :: xs => openWeight B a xs a

private def listSum : List Int → Int
  | [] => 0
  | x :: xs => x + listSum xs

private theorem listSum_append (l₁ l₂ : List Int) :
    listSum (l₁ ++ l₂) = listSum l₁ + listSum l₂ := by
  induction l₁ with
  | nil => simp [listSum]
  | cons x xs ih => simp [listSum, ih, Int.add_assoc]

private theorem listSum_map_mul_left (c : Int) (l : List α) (f : α → Int) :
    listSum (l.map fun x => c * f x) = c * listSum (l.map f) := by
  induction l with
  | nil => simp [listSum]
  | cons x xs ih =>
    simp only [List.map_cons, listSum, ih]
    grind

private theorem listSum_map_add (l : List α) (f g : α → Int) :
    listSum (l.map fun x => f x + g x) = listSum (l.map f) + listSum (l.map g) := by
  induction l with
  | nil => simp [listSum]
  | cons x xs ih =>
    simp only [List.map_cons, listSum, ih]
    grind

private theorem listSum_map_sub (l : List α) (f g : α → Int) :
    listSum (l.map fun x => f x - g x) = listSum (l.map f) - listSum (l.map g) := by
  induction l with
  | nil => simp [listSum]
  | cons x xs ih =>
    simp only [List.map_cons, listSum, ih]
    grind

private theorem listSum_map_const (l : List α) (c : Int) :
    listSum (l.map fun _ => c) = (l.length : Int) * c := by
  induction l with
  | nil => simp [listSum]
  | cons x xs ih =>
    simp only [List.map_cons, listSum, List.length_cons, ih]
    grind

private theorem listSum_perm {l₁ l₂ : List Int} (h : l₁.Perm l₂) :
    listSum l₁ = listSum l₂ := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp [listSum, ih]
  | swap x y l => simp [listSum]; grind
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem listSum_flatMap (l : List α) (g : α → List β) (f : β → Int) :
    listSum ((l.flatMap g).map f) = listSum (l.map fun a => listSum ((g a).map f)) := by
  induction l with
  | nil => simp [listSum]
  | cons x xs ih =>
    simp [List.flatMap_cons, List.map_append, listSum_append, listSum, ih]

private theorem listSum_dvd {d : Int} {l : List Int} (h : ∀ x ∈ l, d ∣ x) : d ∣ listSum l := by
  induction l with
  | nil => exact ⟨0, by simp [listSum]⟩
  | cons x xs ih =>
    simp only [listSum]
    exact Int.dvd_add (h x (List.mem_cons_self ..))
      (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

private theorem sum_openWeight_allWords (B : Mat2) :
    ∀ (d : Nat) (a b : Bool),
      listSum ((allWords d).map fun xs => openWeight B a xs b) = (B.pow (d + 1)).entry a b
  | 0, a, b => by
    simp [allWords, openWeight, listSum, Mat2.pow, Mat2.one_mul]
  | d + 1, a, b => by
    simp only [allWords, List.map_append, listSum_append, List.map_map, Function.comp_def,
      openWeight]
    rw [listSum_map_mul_left, listSum_map_mul_left,
      sum_openWeight_allWords B d false b, sum_openWeight_allWords B d true b,
      ← Mat2.entry_mul, ← Mat2.pow_succ_left]

private theorem tr_pow_eq_sum_cycWeight (B : Mat2) (m : Nat) (hm : 0 < m) :
    (B.pow m).tr = listSum ((allWords m).map (cycWeight B)) := by
  obtain ⟨d, rfl⟩ : ∃ d, m = d + 1 := ⟨m - 1, by omega⟩
  simp only [allWords, List.map_append, listSum_append, List.map_map, Function.comp_def, cycWeight]
  rw [sum_openWeight_allWords B d false false, sum_openWeight_allWords B d true true]
  rfl

private theorem openWeight_append_cons (B : Mat2) (a b c : Bool) (xs ys : List Bool) :
    openWeight B a (xs ++ b :: ys) c = openWeight B a xs b * openWeight B b ys c := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append, openWeight, ih, Int.mul_assoc]

private theorem openWeight_append_singleton (B : Mat2) (a b c : Bool) (xs : List Bool) :
    openWeight B a (xs ++ [b]) c = openWeight B a xs b * B.entry b c :=
  openWeight_append_cons B a b c xs []

private def rotate1 : List Bool → List Bool
  | [] => []
  | x :: xs => xs ++ [x]

private def rotate : Nat → List Bool → List Bool
  | 0, w => w
  | k + 1, w => rotate1 (rotate k w)

private theorem cycWeight_rotate1 (B : Mat2) (w : List Bool) :
    cycWeight B (rotate1 w) = cycWeight B w := by
  match w with
  | [] => rfl
  | [a] => rfl
  | a :: b :: ys =>
    simp only [rotate1, List.cons_append, cycWeight, openWeight]
    rw [openWeight_append_singleton, Int.mul_comm]

private def rep : Nat → List Bool → List Bool
  | 0, _ => []
  | t + 1, u => u ++ rep t u

private theorem length_rep (t : Nat) (u : List Bool) : (rep t u).length = t * u.length := by
  induction t with
  | zero => simp [rep]
  | succ t ih => simp [rep, ih, Nat.succ_mul, Nat.add_comm]

private theorem cycWeight_rep (B : Mat2) (t : Nat) (ht : 0 < t) (u : List Bool) (hu : u ≠ []) :
    cycWeight B (rep t u) = (cycWeight B u) ^ t := by
  cases u with
  | nil => exact absurd rfl hu
  | cons a xs =>
    obtain ⟨m, rfl⟩ : ∃ m, t = m + 1 := ⟨t - 1, by omega⟩
    induction m with
    | zero => simp [rep, Int.pow_one]
    | succ m ih =>
      have hrep : rep (m + 2) (a :: xs) = a :: (xs ++ a :: (xs ++ rep m (a :: xs))) := by
        simp [rep, List.cons_append]
      have hprev : rep (m + 1) (a :: xs) = a :: (xs ++ rep m (a :: xs)) := by
        simp [rep, List.cons_append]
      rw [hrep, cycWeight, openWeight_append_cons]
      have h1 : openWeight B a (xs ++ rep m (a :: xs)) a = cycWeight B (rep (m + 1) (a :: xs)) := by
        rw [hprev]; rfl
      rw [h1, ih (Nat.succ_pos m), Int.pow_succ (cycWeight B (a :: xs)) (m + 1), Int.mul_comm]
      rfl

/-! ### Part 3: Combinatorics of rotations, periods, and primitive words -/

private theorem nodup_map_on {α β : Type} {l : List α} {f : α → β}
    (hl : l.Nodup) (hf : ∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b) : (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons a as ih =>
    rw [List.nodup_cons] at hl
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hl.2 fun x hx y hy hxy =>
      hf x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy) hxy⟩
    intro hmem
    rw [List.mem_map] at hmem
    obtain ⟨b, hb, hba⟩ := hmem
    have heq := hf b (List.mem_cons_of_mem _ hb) a (List.mem_cons_self ..) hba
    exact hl.1 (heq ▸ hb)

private theorem mem_allWords_iff : ∀ (m : Nat) (w : List Bool), w ∈ allWords m ↔ w.length = m
  | 0, w => by
    cases w <;> simp [allWords]
  | m + 1, w => by
    cases w with
    | nil => simp [allWords]
    | cons b xs =>
      cases b <;> simp [allWords, mem_allWords_iff m xs]

private theorem nodup_allWords : ∀ m : Nat, (allWords m).Nodup
  | 0 => by simp [allWords]
  | m + 1 => by
    unfold allWords
    rw [List.nodup_append]
    refine ⟨nodup_map_on (nodup_allWords m) (fun _ _ _ _ h => (List.cons.inj h).2),
      nodup_map_on (nodup_allWords m) (fun _ _ _ _ h => (List.cons.inj h).2), ?_⟩
    intro x hx y hy
    simp only [List.mem_map] at hx hy
    obtain ⟨_, _, rfl⟩ := hx
    obtain ⟨_, _, rfl⟩ := hy
    simp

private theorem length_rotate1 (w : List Bool) : (rotate1 w).length = w.length := by
  cases w <;> simp [rotate1]

private theorem rotate1_injective {u v : List Bool} (h : rotate1 u = rotate1 v) : u = v := by
  cases u with
  | nil =>
    cases v with
    | nil => rfl
    | cons y ys =>
      have := congrArg List.length h
      simp [rotate1] at this
  | cons x xs =>
    cases v with
    | nil =>
      have := congrArg List.length h
      simp [rotate1] at this
    | cons y ys =>
      simp only [rotate1] at h
      have hrev := congrArg List.reverse h
      simp only [List.reverse_append, List.reverse_singleton, List.singleton_append,
        List.cons.injEq] at hrev
      have hx : x = y := hrev.1
      have hxs : xs = ys := List.reverse_inj.mp hrev.2
      subst hx; subst hxs; rfl

private theorem rotate_injective (k : Nat) {u v : List Bool} (h : rotate k u = rotate k v) :
    u = v := by
  induction k with
  | zero => exact h
  | succ k ih => exact ih (rotate1_injective h)

private theorem rotate_add (a b : Nat) (w : List Bool) :
    rotate (a + b) w = rotate a (rotate b w) := by
  induction a with
  | zero => simp [rotate]
  | succ a ih =>
    rw [Nat.succ_add, rotate, rotate, ih]

private theorem rotate_append (u v : List Bool) :
    rotate u.length (u ++ v) = v ++ u := by
  induction u generalizing v with
  | nil => simp [rotate]
  | cons x xs ih =>
    simp only [List.length_cons, List.cons_append]
    rw [rotate_add]
    change rotate xs.length (rotate1 (x :: (xs ++ v))) = v ++ (x :: xs)
    have hr : rotate1 (x :: (xs ++ v)) = xs ++ (v ++ [x]) := by
      simp [rotate1, List.append_assoc]
    rw [hr, ih (v ++ [x]), List.append_assoc]
    rfl

private theorem rotate_length (w : List Bool) : rotate w.length w = w := by
  have := rotate_append w []
  simpa using this

private theorem rotate_mul_eq {d : Nat} {w : List Bool} (h : rotate d w = w) :
    ∀ q : Nat, rotate (q * d) w = w
  | 0 => by simp [rotate]
  | q + 1 => by
    rw [Nat.succ_mul, rotate_add, h, rotate_mul_eq h q]

private theorem rotate_dvd_eq {a b : Nat} {w : List Bool} (hab : a ∣ b) (h : rotate a w = w) :
    rotate b w = w := by
  obtain ⟨q, rfl⟩ := hab
  rw [Nat.mul_comm]
  exact rotate_mul_eq h q

private theorem rotate_sub_eq {a b : Nat} {w : List Bool} (hle : a ≤ b)
    (ha : rotate a w = w) (hb : rotate b w = w) : rotate (b - a) w = w := by
  apply rotate_injective a
  rw [← rotate_add, Nat.add_sub_cancel' hle, hb, ha]

private theorem rotate_mod_eq {a : Nat} {w : List Bool} (ha : rotate a w = w) :
    ∀ b : Nat, rotate b w = w → rotate (b % a) w = w := by
  intro b
  induction b using Nat.strongRecOn with
  | ind b ih =>
    intro hb
    by_cases h0 : a = 0
    · subst h0; simpa using hb
    · by_cases hlt : b < a
      · rwa [Nat.mod_eq_of_lt hlt]
      · have hle : a ≤ b := Nat.le_of_not_lt hlt
        have hsub_lt : b - a < b := by omega
        rw [Nat.mod_eq_sub_mod hle]
        exact ih (b - a) hsub_lt (rotate_sub_eq hle ha hb)

private theorem rotate_gcd_eq {w : List Bool} :
    ∀ a b : Nat, rotate a w = w → rotate b w = w → rotate (Nat.gcd a b) w = w := by
  intro a
  induction a using Nat.strongRecOn with
  | ind a ih =>
    intro b ha hb
    by_cases h0 : a = 0
    · subst h0; simpa using hb
    · rw [Nat.gcd_rec]
      have hlt : b % a < a := Nat.mod_lt b (Nat.pos_of_ne_zero h0)
      exact ih (b % a) hlt a (rotate_mod_eq ha b hb) ha

private theorem rep_append_comm (q : Nat) (u : List Bool) :
    rep q u ++ u = u ++ rep q u := by
  induction q with
  | zero => simp [rep]
  | succ q ih =>
    simp only [rep, List.append_assoc, ih]

private theorem rotate_rep_self (q : Nat) (u : List Bool) :
    rotate u.length (rep q u) = rep q u := by
  cases q with
  | zero =>
    have h0 : ∀ k, rotate k [] = [] := by
      intro k; induction k with | zero => rfl | succ k ih => simp [rotate, rotate1, ih]
    exact h0 _
  | succ q =>
    simp only [rep]
    rw [rotate_append, rep_append_comm]

private theorem rotate_rep_of_rotate {d q : Nat} {u : List Bool} (hd : d ≤ u.length)
    (h : rotate d u = u) : rotate d (rep q u) = rep q u := by
  cases q with
  | zero =>
    have h0 : ∀ k, rotate k [] = [] := by
      intro k; induction k with | zero => rfl | succ k ih => simp [rotate, rotate1, ih]
    exact h0 _
  | succ q =>
    have hu : u = u.take d ++ u.drop d := (List.take_append_drop d u).symm
    have hlen : (u.take d).length = d := List.length_take_of_le hd
    have hcomm : u.drop d ++ u.take d = u := by
      have h1 := rotate_append (u.take d) (u.drop d)
      rw [hlen, ← hu, h] at h1
      exact h1.symm
    have hrot : ∀ m : Nat, rotate d (rep (m + 1) u) = rep (m + 1) u := by
      intro m
      have heq : rep (m + 1) u = u.take d ++ (u.drop d ++ rep m u) := by
        rw [rep, ← List.append_assoc, List.take_append_drop]
      have hrot1 : rotate d (u.take d ++ (u.drop d ++ rep m u)) =
          (u.drop d ++ rep m u) ++ u.take d := by
        have := rotate_append (u.take d) (u.drop d ++ rep m u)
        rwa [hlen] at this
      have hstep : (u.drop d ++ rep m u) ++ u.take d = (u.drop d ++ u.take d) ++ rep m u := by
        clear heq hrot1
        induction m with
        | zero => simp [rep]
        | succ m ihm =>
          have h2 : rep (m + 1) u = u ++ rep m u := rfl
          have h3 : (u.drop d ++ (u ++ rep m u)) ++ u.take d =
              (u.drop d ++ u.take d) ++ ((u.drop d ++ rep m u) ++ u.take d) := by
            have hu1 : u.drop d ++ (u ++ rep m u) ++ u.take d =
                u.drop d ++ ((u.take d ++ u.drop d) ++ rep m u) ++ u.take d := by
              rw [List.take_append_drop]
            rw [hu1]
            simp only [List.append_assoc]
          rw [h2, h3, ihm, hcomm]
      rw [heq, hrot1, hstep, hcomm, ← heq]
      rfl
    exact hrot q

private theorem eq_rep_take_of_rotate {d : Nat} :
    ∀ (q : Nat) (w : List Bool), w.length = q * d → rotate d w = w →
      w = rep q (w.take d) := by
  intro q
  induction q with
  | zero =>
    intro w hlen _
    simp only [Nat.zero_mul] at hlen
    cases w <;> simp [rep] at hlen ⊢
  | succ q ih =>
    intro w hlen hrot
    have hdle : d ≤ w.length := by rw [hlen, Nat.succ_mul]; omega
    let u := w.take d
    let v := w.drop d
    have hu_len : u.length = d := List.length_take_of_le hdle
    have hw_uv : w = u ++ v := (List.take_append_drop d w).symm
    have hv_len : v.length = q * d := by
      have h1 : v.length = w.length - d := List.length_drop
      rw [hlen, Nat.succ_mul] at h1
      omega
    have hcomm : v ++ u = u ++ v := by
      have h1 := rotate_append u v
      rw [hu_len, ← hw_uv, hrot, hw_uv] at h1
      exact h1.symm
    cases q with
    | zero =>
      have hv_nil : v = [] := List.eq_nil_of_length_eq_zero (by simpa using hv_len)
      have hw_u : w = u := by rw [hw_uv, hv_nil, List.append_nil]
      calc w = u := hw_u
        _ = u ++ [] := (List.append_nil u).symm
        _ = rep 1 (w.take d) := rfl
    | succ q' =>
      have hv_ge : d ≤ v.length := by rw [hv_len, Nat.succ_mul]; omega
      have htake_v : v.take d = u := by
        have h1 := congrArg (List.take d) hcomm
        rw [List.take_append_of_le_length hv_ge,
          List.take_append_of_le_length (Nat.le_of_eq hu_len.symm),
          List.take_of_length_le (Nat.le_of_eq hu_len)] at h1
        exact h1
      have hrot_v : rotate d v = v := by
        have hv_split : v = u ++ v.drop d := by
          rw [← htake_v, List.take_append_drop]
        have h2 : u ++ (v.drop d ++ u) = u ++ (u ++ v.drop d) := by
          have : (u ++ v.drop d) ++ u = u ++ (u ++ v.drop d) := by
            rw [← hv_split]; exact hcomm
          simpa [List.append_assoc] using this
        have h3 : v.drop d ++ u = u ++ v.drop d := List.append_cancel_left h2
        have h4 := rotate_append u (v.drop d)
        rw [hu_len, ← hv_split] at h4
        rw [h4, h3, ← hv_split]
      have hv_eq : v = rep (q' + 1) (v.take d) := ih v hv_len hrot_v
      rw [htake_v] at hv_eq
      calc w = u ++ v := hw_uv
        _ = u ++ rep (q' + 1) u := by rw [hv_eq]
        _ = rep (q' + 2) (w.take d) := rfl

private theorem take_rep_eq {t : Nat} (ht : 0 < t) (u : List Bool) :
    (rep t u).take u.length = u := by
  obtain ⟨m, rfl⟩ : ∃ m, t = m + 1 := ⟨t - 1, by omega⟩
  simp only [rep]
  rw [List.take_append_of_le_length (Nat.le_refl _), List.take_of_length_le (Nat.le_refl _)]

private def isPrim (p : Nat) : Nat → List Bool → Bool
  | 0, _ => true
  | r + 1, u => decide (rotate (p ^ r) u ≠ u)

private def primWords (p r : Nat) : List (List Bool) :=
  (allWords (p ^ r)).filter (isPrim p r)

private theorem primWords_nodup (p r : Nat) : (primWords p r).Nodup :=
  (nodup_allWords (p ^ r)).filter _

private theorem mem_primWords_iff {p r : Nat} {u : List Bool} :
    u ∈ primWords p r ↔ u.length = p ^ r ∧ (∀ t, r = t + 1 → rotate (p ^ t) u ≠ u) := by
  simp only [primWords, List.mem_filter, mem_allWords_iff]
  cases r with
  | zero => simp [isPrim]
  | succ t => simp [isPrim]

private theorem primWords_free_action {p r : Nat} (hp : isPrime p) {u : List Bool}
    (hu : u ∈ primWords p r) {d : Nat} (hd0 : 0 < d) (hdlt : d < p ^ r) :
    rotate d u ≠ u := by
  rw [mem_primWords_iff] at hu
  intro hrot
  have hlen : rotate (p ^ r) u = u := by rw [← hu.1]; exact rotate_length u
  have hgcd : rotate (Nat.gcd d (p ^ r)) u = u := rotate_gcd_eq d (p ^ r) hrot hlen
  obtain ⟨j, hjle, hjeq⟩ := dvd_prime_pow_exists hp (Nat.gcd_dvd_right d (p ^ r))
  have hjlt : j < r := by
    by_cases hje : j = r
    · subst hje
      have : p ^ j ≤ d := by
        rw [← hjeq]
        exact Nat.le_of_dvd hd0 (Nat.gcd_dvd_left d (p ^ j))
      omega
    · omega
  obtain ⟨t, rfl⟩ : ∃ t, r = t + 1 := ⟨r - 1, by omega⟩
  have hjt : j ≤ t := by omega
  have hdvd : p ^ j ∣ p ^ t := ⟨p ^ (t - j), by rw [← Nat.pow_add, Nat.add_sub_cancel' hjt]⟩
  rw [hjeq] at hgcd
  exact hu.2 t rfl (rotate_dvd_eq hdvd hgcd)

private theorem primWords_rotate1_mem {p r : Nat} {u : List Bool}
    (hu : u ∈ primWords p r) : rotate1 u ∈ primWords p r := by
  rw [mem_primWords_iff] at hu ⊢
  refine ⟨by rw [length_rotate1, hu.1], fun t ht => ?_⟩
  intro hrot
  apply hu.2 t ht
  apply rotate1_injective
  have h1 : rotate1 (rotate (p ^ t) u) = rotate (p ^ t) (rotate1 u) := by
    have ha := rotate_add 1 (p ^ t) u
    have hb := rotate_add (p ^ t) 1 u
    rw [Nat.add_comm] at hb
    exact ha.symm.trans hb
  rw [h1, hrot]

private theorem exists_min_period {p : Nat} (w : List Bool) :
    ∀ s : Nat, rotate (p ^ s) w = w →
      ∃ r, r ≤ s ∧ rotate (p ^ r) w = w ∧ (∀ t, r = t + 1 → rotate (p ^ t) w ≠ w) := by
  intro s
  induction s with
  | zero =>
    intro h
    exact ⟨0, Nat.le_refl 0, h, fun _ ht => by omega⟩
  | succ s ih =>
    intro h
    by_cases hs : rotate (p ^ s) w = w
    · obtain ⟨r, hr, hrot, hmin⟩ := ih hs
      exact ⟨r, Nat.le_succ_of_le hr, hrot, hmin⟩
    · exact ⟨s + 1, Nat.le_refl _, h, fun t ht => by
        have : t = s := by omega
        subst this; exact hs⟩

private def decompWords (p s : Nat) : List (List Bool) :=
  (List.range (s + 1)).flatMap fun r => (primWords p r).map (rep (p ^ (s - r)))

private theorem mem_decompWords_iff {p s : Nat} (hp : isPrime p) {w : List Bool} :
    w ∈ decompWords p s ↔ w.length = p ^ s := by
  constructor
  · intro hw
    simp only [decompWords, List.mem_flatMap, List.mem_range, List.mem_map] at hw
    obtain ⟨r, hr, u, hu, rfl⟩ := hw
    rw [mem_primWords_iff] at hu
    rw [length_rep, hu.1, ← Nat.pow_add, Nat.sub_add_cancel (by omega)]
  · intro hlen
    have hrot_s : rotate (p ^ s) w = w := by rw [← hlen]; exact rotate_length w
    obtain ⟨r, hrle, hrot_r, hmin⟩ := exists_min_period (p := p) w s hrot_s
    have hpow_mul : p ^ s = p ^ (s - r) * p ^ r := by
      rw [← Nat.pow_add, Nat.sub_add_cancel hrle]
    have hw_rep : w = rep (p ^ (s - r)) (w.take (p ^ r)) :=
      eq_rep_take_of_rotate (p ^ (s - r)) w (by rw [hlen, hpow_mul]) hrot_r
    let u := w.take (p ^ r)
    have hpr_le : p ^ r ≤ w.length := by
      rw [hlen]
      exact Nat.pow_le_pow_right (isPrime_pos hp) hrle
    have hu_len : u.length = p ^ r := List.length_take_of_le hpr_le
    have hu_prim : u ∈ primWords p r := by
      rw [mem_primWords_iff]
      refine ⟨hu_len, fun t ht => ?_⟩
      intro hru
      apply hmin t ht
      have hpt_le : p ^ t ≤ u.length := by
        rw [hu_len, ht]
        exact Nat.pow_le_pow_right (isPrime_pos hp) (Nat.le_succ t)
      rw [hw_rep]
      exact rotate_rep_of_rotate hpt_le hru
    simp only [decompWords, List.mem_flatMap, List.mem_range, List.mem_map]
    exact ⟨r, by omega, u, hu_prim, hw_rep.symm⟩

private theorem nodup_flatMap_aux {α β : Type} {l : List α} {f : α → List β}
    (hl : l.Nodup) (hf : ∀ a ∈ l, (f a).Nodup)
    (hdisj : ∀ a ∈ l, ∀ b ∈ l, a ≠ b → ∀ x, x ∈ f a → x ∉ f b) :
    (l.flatMap f).Nodup := by
  induction l with
  | nil => simp
  | cons a as ih =>
    rw [List.nodup_cons] at hl
    simp only [List.flatMap_cons]
    rw [List.nodup_append]
    refine ⟨hf a (List.mem_cons_self ..),
      ih hl.2 (fun b hb => hf b (List.mem_cons_of_mem _ hb))
        (fun b hb c hc hbc => hdisj b (List.mem_cons_of_mem _ hb) c (List.mem_cons_of_mem _ hc) hbc),
      ?_⟩
    intro x hxa y hy
    simp only [List.mem_flatMap] at hy
    obtain ⟨b, hb, hyb⟩ := hy
    intro hxy
    subst hxy
    have hab : a ≠ b := fun h => hl.1 (h ▸ hb)
    exact hdisj a (List.mem_cons_self ..) b (List.mem_cons_of_mem _ hb) hab x hxa hyb

private theorem decompWords_nodup {p s : Nat} (hp : isPrime p) : (decompWords p s).Nodup := by
  unfold decompWords
  apply nodup_flatMap_aux List.nodup_range
  · intro r hr
    rw [List.mem_range] at hr
    apply nodup_map_on (primWords_nodup p r)
    intro u₁ hu₁ u₂ hu₂ heq
    rw [mem_primWords_iff] at hu₁ hu₂
    have hpos : 0 < p ^ (s - r) := Nat.pow_pos (isPrime_pos hp)
    have h1 := congrArg (List.take (p ^ r)) heq
    rw [← hu₁.1, take_rep_eq hpos u₁, hu₁.1, ← hu₂.1, take_rep_eq hpos u₂] at h1
    exact h1
  · intro r₁ hr₁ r₂ hr₂ hne w hw₁ hw₂
    rw [List.mem_range] at hr₁ hr₂
    simp only [List.mem_map] at hw₁ hw₂
    obtain ⟨u₁, hu₁, rfl⟩ := hw₁
    obtain ⟨u₂, hu₂, heq⟩ := hw₂
    have hlt_contra : ∀ {a b : Nat} {ua ub : List Bool},
        a < b → b ≤ s → ua ∈ primWords p a → ub ∈ primWords p b →
        rep (p ^ (s - a)) ua = rep (p ^ (s - b)) ub → False := by
      intro a b ua ub hab hbs hua hub hrep
      have hua' := mem_primWords_iff.mp hua
      have hub' := mem_primWords_iff.mp hub
      have hub_take : ub = (rep (p ^ (s - b)) ub).take (p ^ b) := by
        rw [← hub'.1, take_rep_eq (Nat.pow_pos (isPrime_pos hp)) ub]
      have htake_rep : (rep (p ^ (s - a)) ua).take (p ^ b) = rep (p ^ (b - a)) ua := by
        have hsplit : p ^ (s - a) = p ^ (b - a) + (p ^ (s - a) - p ^ (b - a)) := by
          have : p ^ (b - a) ≤ p ^ (s - a) := Nat.pow_le_pow_right (isPrime_pos hp) (by omega)
          omega
        have hrep_add : ∀ x y : Nat, rep (x + y) ua = rep x ua ++ rep y ua := by
          intro x y
          induction x with
          | zero => simp [rep]
          | succ x ih => rw [Nat.succ_add, rep, rep, ih, List.append_assoc]
        have hlen1 : (rep (p ^ (b - a)) ua).length = p ^ b := by
          rw [length_rep, hua'.1, ← Nat.pow_add, Nat.sub_add_cancel (by omega)]
        calc (rep (p ^ (s - a)) ua).take (p ^ b)
            = (rep (p ^ (b - a) + (p ^ (s - a) - p ^ (b - a))) ua).take (p ^ b) := by rw [← hsplit]
          _ = (rep (p ^ (b - a)) ua ++ rep (p ^ (s - a) - p ^ (b - a)) ua).take (p ^ b) := by
                rw [hrep_add]
          _ = (rep (p ^ (b - a)) ua).take (p ^ b) :=
                List.take_append_of_le_length (Nat.le_of_eq hlen1.symm)
          _ = rep (p ^ (b - a)) ua :=
                List.take_of_length_le (Nat.le_of_eq hlen1)
      have hub_eq : ub = rep (p ^ (b - a)) ua := by
        rw [hub_take, ← hrep, htake_rep]
      have hrot_ub : rotate (p ^ a) ub = ub := by
        rw [hub_eq, ← hua'.1]
        exact rotate_rep_self (p ^ (b - a)) ua
      have hpa_lt : p ^ a < p ^ b := Nat.pow_lt_pow_right (isPrime_one_lt hp) hab
      exact primWords_free_action hp hub (Nat.pow_pos (isPrime_pos hp)) hpa_lt hrot_ub
    by_cases h12 : r₁ < r₂
    · exact hlt_contra h12 (by omega) hu₁ hu₂ heq.symm
    · exact hlt_contra (by omega) (by omega) hu₂ hu₁ heq

private theorem decompWords_perm {p s : Nat} (hp : isPrime p) :
    (decompWords p s).Perm (allWords (p ^ s)) := by
  rw [List.perm_ext_iff_of_nodup (decompWords_nodup hp) (nodup_allWords (p ^ s))]
  intro w
  rw [mem_decompWords_iff hp, mem_allWords_iff]

private theorem tr_pow_prime_pow (B : Mat2) {p : Nat} (hp : isPrime p) (s : Nat) :
    (B.pow (p ^ s)).tr =
      listSum ((List.range (s + 1)).map fun r =>
        listSum ((primWords p r).map fun u => (cycWeight B u) ^ (p ^ (s - r)))) := by
  rw [tr_pow_eq_sum_cycWeight B (p ^ s) (Nat.pow_pos (isPrime_pos hp))]
  rw [← listSum_perm ((decompWords_perm hp).map (cycWeight B))]
  unfold decompWords
  rw [listSum_flatMap]
  congr 1
  apply List.map_congr_left
  intro r hr
  rw [List.mem_range] at hr
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro u hu
  rw [Function.comp_apply]
  have hu' := mem_primWords_iff.mp hu
  have hune : u ≠ [] := by
    intro hnil
    have hlen := hu'.1
    rw [hnil, List.length_nil] at hlen
    have : 0 < p ^ r := Nat.pow_pos (isPrime_pos hp)
    omega
  exact cycWeight_rep B (p ^ (s - r)) (Nat.pow_pos (isPrime_pos hp)) u hune

/-! ### Part 4: Free-orbit divisibility lemma -/

private theorem free_orbit_sum_dvd {m : Nat} (hm : 0 < m) (F : List Bool → Int)
    (hF : ∀ u, F (rotate1 u) = F u) :
    ∀ L : List (List Bool),
      L.Nodup →
      (∀ u ∈ L, rotate1 u ∈ L) →
      (∀ u ∈ L, u.length = m) →
      (∀ u ∈ L, ∀ d, 0 < d → d < m → rotate d u ≠ u) →
      (m : Int) ∣ listSum (L.map F) := by
  have hF_rot : ∀ k u, F (rotate k u) = F u := by
    intro k u
    induction k with
    | zero => rfl
    | succ k ih => rw [rotate, hF, ih]
  have hrot_mem : ∀ {L : List (List Bool)}, (∀ u ∈ L, rotate1 u ∈ L) →
      ∀ k u, u ∈ L → rotate k u ∈ L := by
    intro L hcl k u hu
    induction k with
    | zero => exact hu
    | succ k ih => exact hcl _ ih
  intro L
  induction hlen : L.length using Nat.strongRecOn generalizing L with
  | ind n ih =>
    intro hnodup hcl hlen_m hfree
    cases L with
    | nil => exact ⟨0, by simp [listSum]⟩
    | cons u₀ us =>
      let L0 := u₀ :: us
      let orb := (List.range m).map fun d => rotate d u₀
      have hu0_mem : u₀ ∈ L0 := List.mem_cons_self ..
      have hu0_len : u₀.length = m := hlen_m u₀ hu0_mem
      have horb_nodup : orb.Nodup := by
        apply nodup_map_on List.nodup_range
        intro d₁ hd₁ d₂ hd₂ heq
        rw [List.mem_range] at hd₁ hd₂
        by_cases hlt : d₁ < d₂
        · exfalso
          apply hfree u₀ hu0_mem (d₂ - d₁) (by omega) (by omega)
          apply rotate_injective d₁
          rw [← rotate_add, Nat.add_sub_cancel' (by omega), heq]
        · by_cases hgt : d₂ < d₁
          · exfalso
            apply hfree u₀ hu0_mem (d₁ - d₂) (by omega) (by omega)
            apply rotate_injective d₂
            rw [← rotate_add, Nat.add_sub_cancel' (by omega), heq.symm]
          · omega
      have horb_sub : ∀ x ∈ orb, x ∈ L0 := by
        intro x hx
        simp only [orb, List.mem_map, List.mem_range] at hx
        obtain ⟨d, _, rfl⟩ := hx
        exact hrot_mem hcl d u₀ hu0_mem
      have horb_rot_iff : ∀ x, rotate1 x ∈ orb ↔ x ∈ orb := by
        intro x
        constructor
        · intro hx
          simp only [orb, List.mem_map, List.mem_range] at hx ⊢
          obtain ⟨d, hd, hxeq⟩ := hx
          by_cases hd0 : d = 0
          · subst hd0
            refine ⟨m - 1, by omega, ?_⟩
            apply rotate1_injective
            have h1 : rotate1 (rotate (m - 1) u₀) = rotate ((m - 1) + 1) u₀ := rfl
            rw [h1, Nat.sub_add_cancel hm, ← hu0_len, rotate_length]
            exact hxeq
          · refine ⟨d - 1, by omega, ?_⟩
            apply rotate1_injective
            have h1 : rotate1 (rotate (d - 1) u₀) = rotate ((d - 1) + 1) u₀ := rfl
            rw [h1, Nat.sub_add_cancel (by omega)]
            exact hxeq
        · intro hx
          simp only [orb, List.mem_map, List.mem_range] at hx ⊢
          obtain ⟨d, hd, rfl⟩ := hx
          by_cases hdm : d + 1 = m
          · refine ⟨0, hm, ?_⟩
            have h1 : rotate1 (rotate d u₀) = rotate (d + 1) u₀ := rfl
            rw [h1, hdm, ← hu0_len, rotate_length]; rfl
          · exact ⟨d + 1, by omega, rfl⟩
      let L' := L0.filter fun x => decide (x ∉ orb)
      have hL'_nodup : L'.Nodup := hnodup.filter _
      have hL'_cl : ∀ u ∈ L', rotate1 u ∈ L' := by
        intro u hu
        simp only [L', List.mem_filter, decide_eq_true_eq] at hu ⊢
        refine ⟨hcl u hu.1, ?_⟩
        intro hmem
        exact hu.2 ((horb_rot_iff u).mp hmem)
      have hL'_sub : ∀ u ∈ L', u ∈ L0 := fun u hu => (List.mem_filter.mp hu).1
      have hL0_perm : L0.Perm (orb ++ L') := by
        have happ_nodup : (orb ++ L').Nodup := by
          rw [List.nodup_append]
          refine ⟨horb_nodup, hL'_nodup, fun x hx y hy hxy => ?_⟩
          subst hxy
          simp only [L', List.mem_filter, decide_eq_true_eq] at hy
          exact hy.2 hx
        rw [List.perm_ext_iff_of_nodup hnodup happ_nodup]
        intro x
        simp only [List.mem_append, L', List.mem_filter, decide_eq_true_eq]
        by_cases hx : x ∈ orb
        · constructor
          · intro _; exact Or.inl hx
          · intro _; exact horb_sub x hx
        · constructor
          · intro hmem; exact Or.inr ⟨hmem, hx⟩
          · rintro (h | h)
            · exact absurd h hx
            · exact h.1
      have hL'_lt : L'.length < n := by
        have hlen_eq := hL0_perm.length_eq
        rw [List.length_append] at hlen_eq
        have hL0_len : L0.length = n := hlen
        have horb_len : orb.length = m := by simp [orb]
        omega
      have hdiv_L' : (m : Int) ∣ listSum (L'.map F) :=
        ih L'.length hL'_lt L' rfl hL'_nodup hL'_cl
          (fun u hu => hlen_m u (hL'_sub u hu))
          (fun u hu => hfree u (hL'_sub u hu))
      have horb_sum : listSum (orb.map F) = (m : Int) * F u₀ := by
        have hmap : orb.map F = (List.range m).map (fun _ => F u₀) := by
          simp only [orb, List.map_map]
          apply List.map_congr_left
          intro d _
          exact hF_rot d u₀
        rw [hmap, listSum_map_const, List.length_range]
      rw [listSum_perm (hL0_perm.map F), List.map_append, listSum_append, horb_sum]
      exact Int.dvd_add ⟨F u₀, rfl⟩ hdiv_L'

/-! ### Part 5: Binomial theorem, Fermat's Little Theorem, and Euler's lifting lemma -/

private def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

private def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

private theorem choose_self : ∀ n : Nat, choose n n = 1
  | 0 => rfl
  | n + 1 => by
    have hgt : ∀ m k, m < k → choose m k = 0 := by
      intro m
      induction m with
      | zero => intro k hk; cases k with | zero => omega | succ k => rfl
      | succ m ih =>
        intro k hk
        cases k with
        | zero => omega
        | succ k => simp [choose, ih k (by omega), ih (k + 1) (by omega)]
    simp [choose, choose_self n, hgt n (n + 1) (Nat.lt_succ_self n)]

private theorem choose_one : ∀ n : Nat, choose n 1 = n
  | 0 => rfl
  | n + 1 => by simp [choose, choose_one n, Nat.add_comm]

private theorem choose_mul_fact : ∀ n k : Nat, k ≤ n →
    choose n k * fact k * fact (n - k) = fact n
  | n, 0, _ => by simp [choose, fact]
  | 0, k + 1, hk => by omega
  | n + 1, k + 1, hk => by
    by_cases hkn : k = n
    · subst hkn
      simp [choose_self, fact]
    · have h1 := choose_mul_fact n k (by omega)
      have h2 := choose_mul_fact n (k + 1) (by omega)
      have hsub : n + 1 - (k + 1) = n - k := by omega
      have hsub2 : n - k = (n - (k + 1)) + 1 := by omega
      rw [choose, hsub]
      have hf1 : fact (k + 1) = (k + 1) * fact k := rfl
      have hf2 : fact (n - k) = (n - k) * fact (n - (k + 1)) := by
        calc fact (n - k) = fact (n - (k + 1) + 1) := by rw [hsub2]
          _ = (n - (k + 1) + 1) * fact (n - (k + 1)) := rfl
          _ = (n - k) * fact (n - (k + 1)) := by rw [← hsub2]
      have hfn : fact (n + 1) = (n + 1) * fact n := rfl
      have hsum : (k + 1) + (n - k) = n + 1 := by omega
      calc (choose n k + choose n (k + 1)) * fact (k + 1) * fact (n - k)
          = choose n k * ((k + 1) * fact k) * fact (n - k) +
            choose n (k + 1) * fact (k + 1) * ((n - k) * fact (n - (k + 1))) := by
              rw [hf1, Nat.add_mul, Nat.add_mul]
              congr 1
              rw [← hf1, hf2]
        _ = (k + 1) * (choose n k * fact k * fact (n - k)) +
            (n - k) * (choose n (k + 1) * fact (k + 1) * fact (n - (k + 1))) := by grind
        _ = (k + 1) * fact n + (n - k) * fact n := by rw [h1, h2]
        _ = ((k + 1) + (n - k)) * fact n := (Nat.add_mul ..).symm
        _ = fact (n + 1) := by rw [hsum, hfn]

private theorem prime_not_dvd_fact {p : Nat} (hp : isPrime p) :
    ∀ k : Nat, k < p → ¬ p ∣ fact k
  | 0, _ => by intro hd; exact isPrime_not_dvd_one hp hd
  | k + 1, hk => by
    intro hd
    simp only [fact] at hd
    rcases isPrime_dvd_mul hp hd with h1 | h2
    · have := Nat.le_of_dvd (Nat.succ_pos k) h1
      omega
    · exact prime_not_dvd_fact hp k (by omega) h2

private theorem prime_dvd_choose {p k : Nat} (hp : isPrime p) (hk0 : 0 < k) (hkp : k < p) :
    p ∣ choose p k := by
  have hmul := choose_mul_fact p k (by omega)
  have hpf : p ∣ fact p := by
    obtain ⟨m, rfl⟩ : ∃ m, p = m + 1 := ⟨p - 1, by have := isPrime_pos hp; omega⟩
    exact ⟨fact m, rfl⟩
  rw [← hmul] at hpf
  rcases isPrime_dvd_mul hp hpf with h1 | h2
  · rcases isPrime_dvd_mul hp h1 with h1a | h1b
    · exact h1a
    · exact absurd h1b (prime_not_dvd_fact hp k hkp)
  · exact absurd h2 (prime_not_dvd_fact hp (p - k) (by omega))

private def binomSum (x y : Int) (n : Nat) : Int :=
  listSum ((List.range (n + 1)).map fun j => (choose n j : Int) * x ^ (n - j) * y ^ j)

private theorem listSum_range_succ (n : Nat) (f : Nat → Int) :
    listSum ((List.range (n + 1)).map f) = listSum ((List.range n).map f) + f n := by
  rw [List.range_succ, List.map_append, listSum_append]
  simp [listSum]

private theorem listSum_range_succ' (n : Nat) (f : Nat → Int) :
    listSum ((List.range (n + 1)).map f) =
      f 0 + listSum ((List.range n).map fun j => f (j + 1)) := by
  rw [List.range_succ_eq_map, List.map_cons, listSum, List.map_map]
  rfl

private theorem binomial_theorem (x y : Int) : ∀ n : Nat, (x + y) ^ n = binomSum x y n
  | 0 => by simp [binomSum, listSum, choose]
  | n + 1 => by
    rw [Int.pow_succ, binomial_theorem x y n]
    have hmul : binomSum x y n * (x + y) =
        x * binomSum x y n + y * binomSum x y n := by grind
    rw [hmul]
    have hx : x * binomSum x y n =
        x ^ (n + 1) + listSum ((List.range n).map fun j =>
          (choose n (j + 1) : Int) * x ^ (n - j) * y ^ (j + 1)) := by
      unfold binomSum
      rw [listSum_range_succ', Int.mul_add, ← listSum_map_mul_left]
      congr 1
      · simp [choose, Int.pow_succ]; grind
      · congr 1
        apply List.map_congr_left
        intro j hj
        rw [List.mem_range] at hj
        have hsub : n - j = (n - (j + 1)) + 1 := by omega
        rw [hsub, Int.pow_succ]
        grind
    have hy : y * binomSum x y n =
        listSum ((List.range n).map fun j =>
          (choose n j : Int) * x ^ (n - j) * y ^ (j + 1)) + y ^ (n + 1) := by
      unfold binomSum
      rw [listSum_range_succ, Int.mul_add, ← listSum_map_mul_left]
      congr 1
      · congr 1
        apply List.map_congr_left
        intro j _
        rw [Int.pow_succ]
        grind
      · simp [choose_self, Int.pow_succ]; grind
    have hbin : binomSum x y (n + 1) =
        x ^ (n + 1) +
        listSum ((List.range n).map fun j =>
          ((choose n j : Int) + (choose n (j + 1) : Int)) * x ^ (n - j) * y ^ (j + 1)) +
        y ^ (n + 1) := by
      unfold binomSum
      rw [listSum_range_succ', listSum_range_succ]
      have h0 : (choose (n + 1) 0 : Int) * x ^ (n + 1 - 0) * y ^ 0 = x ^ (n + 1) := by
        simp [choose]
      have htop : (choose (n + 1) (n + 1) : Int) * x ^ (n + 1 - (n + 1)) * y ^ (n + 1) =
          y ^ (n + 1) := by
        simp [choose_self]
      rw [h0, htop]
      have hmid :
          listSum ((List.range n).map fun j =>
            (choose (n + 1) (j + 1) : Int) * x ^ (n + 1 - (j + 1)) * y ^ (j + 1)) =
          listSum ((List.range n).map fun j =>
            ((choose n j : Int) + (choose n (j + 1) : Int)) * x ^ (n - j) * y ^ (j + 1)) := by
        congr 1
        apply List.map_congr_left
        intro j _
        simp only [choose, Nat.succ_sub_succ, Int.natCast_add]
      rw [hmid]
      grind
    rw [hx, hy, hbin]
    have hcomb :
        listSum ((List.range n).map fun j =>
          (choose n (j + 1) : Int) * x ^ (n - j) * y ^ (j + 1)) +
        listSum ((List.range n).map fun j =>
          (choose n j : Int) * x ^ (n - j) * y ^ (j + 1)) =
        listSum ((List.range n).map fun j =>
          ((choose n j : Int) + (choose n (j + 1) : Int)) * x ^ (n - j) * y ^ (j + 1)) := by
      rw [← listSum_map_add]
      congr 1
      apply List.map_congr_left
      intro j _
      grind
    grind

private theorem fermat_nat {p : Nat} (hp : isPrime p) :
    ∀ n : Nat, (p : Int) ∣ (n : Int) ^ p - (n : Int)
  | 0 => by
    have hp0 : p ≠ 0 := Nat.ne_of_gt (isPrime_pos hp)
    rw [Int.natCast_zero, Int.zero_pow hp0]
    exact ⟨0, by simp⟩
  | n + 1 => by
    have hbin := binomial_theorem (n : Int) 1 p
    have h1 : ((n + 1 : Nat) : Int) = (n : Int) + 1 := by omega
    rw [h1, hbin]
    obtain ⟨m, rfl⟩ : ∃ m, p = m + 1 := ⟨p - 1, by have := isPrime_pos hp; omega⟩
    unfold binomSum
    rw [listSum_range_succ', listSum_range_succ]
    have h0 : (choose (m + 1) 0 : Int) * (n : Int) ^ (m + 1 - 0) * (1 : Int) ^ 0 =
        (n : Int) ^ (m + 1) := by simp [choose]
    have htop : (choose (m + 1) (m + 1) : Int) * (n : Int) ^ (m + 1 - (m + 1)) * (1 : Int) ^ (m + 1) =
        1 := by simp [choose_self, Int.one_pow]
    rw [h0, htop]
    have heq : (n : Int) ^ (m + 1) +
        (listSum ((List.range m).map fun j =>
          (choose (m + 1) (j + 1) : Int) * (n : Int) ^ (m + 1 - (j + 1)) * (1 : Int) ^ (j + 1)) + 1) -
        ((n : Int) + 1) =
        ((n : Int) ^ (m + 1) - (n : Int)) +
        listSum ((List.range m).map fun j =>
          (choose (m + 1) (j + 1) : Int) * (n : Int) ^ (m + 1 - (j + 1)) * (1 : Int) ^ (j + 1)) := by
      grind
    rw [heq]
    apply Int.dvd_add (fermat_nat hp n)
    apply listSum_dvd
    intro x hx
    simp only [List.mem_map, List.mem_range] at hx
    obtain ⟨j, hj, rfl⟩ := hx
    have hd : m + 1 ∣ choose (m + 1) (j + 1) :=
      prime_dvd_choose hp (Nat.succ_pos j) (by omega)
    obtain ⟨q, hq⟩ := hd
    refine ⟨(q : Int) * (n : Int) ^ (m + 1 - (j + 1)) * (1 : Int) ^ (j + 1), ?_⟩
    have hqc : (choose (m + 1) (j + 1) : Int) = ((m + 1 : Nat) : Int) * (q : Int) := by
      rw [hq, Int.natCast_mul]
    rw [hqc]
    grind

private theorem fermat_int {p : Nat} (hp : isPrime p) (a : Int) :
    (p : Int) ∣ a ^ p - a := by
  cases a with
  | ofNat n =>
    exact fermat_nat hp n
  | negSucc k =>
    let n : Nat := k + 1
    have hneg_eq : Int.negSucc k = -(n : Int) := by omega
    rw [hneg_eq]
    by_cases hp2 : p = 2
    · subst hp2
      have h1 := fermat_nat hp n
      have h2 : (-(n : Int)) ^ 2 - -(n : Int) = ((n : Int) ^ 2 - (n : Int)) + 2 * (n : Int) := by
        grind
      rw [h2]
      exact Int.dvd_add h1 ⟨(n : Int), rfl⟩
    · have hodd : p % 2 = 1 := by
        rcases isPrime_eq_two_or_odd hp with rfl | h
        · exact absurd rfl hp2
        · exact h
      have hneg : (-(n : Int)) ^ p = -((n : Int) ^ p) := by
        obtain ⟨j, hj⟩ : ∃ j, p = 2 * j + 1 := ⟨p / 2, by omega⟩
        rw [hj, Int.pow_succ, Int.pow_mul]
        have hsq : (-(n : Int)) ^ 2 = (n : Int) ^ 2 := by grind
        rw [hsq, ← Int.pow_mul, Int.pow_succ (n : Int) (2 * j)]
        grind
      rw [hneg]
      have h1 := fermat_nat hp n
      have h2 : -((n : Int) ^ p) - -(n : Int) = -((n : Int) ^ p - (n : Int)) := by grind
      rw [h2]
      exact Int.dvd_neg.mpr h1

private theorem int_pow_dvd_pow {a : Int} {m n : Nat} (h : m ≤ n) : a ^ m ∣ a ^ n :=
  ⟨a ^ (n - m), by rw [← Int.pow_add, Nat.add_sub_cancel' h]⟩

private theorem euler_lift {p : Nat} (hp : isPrime p) (a : Int) :
    ∀ t : Nat, (p : Int) ^ (t + 1) ∣ a ^ (p ^ (t + 1)) - a ^ (p ^ t)
  | 0 => by simpa [Nat.pow_zero, Nat.pow_one, Int.pow_one] using fermat_int hp a
  | t + 1 => by
    have ih := euler_lift hp a t
    let x : Int := a ^ (p ^ t)
    let y : Int := a ^ (p ^ (t + 1))
    obtain ⟨q, hq⟩ := ih
    have hy : y = x + (p : Int) ^ (t + 1) * q := by grind
    have hpow_y : a ^ (p ^ (t + 2)) = y ^ p := by
      simp only [y]; rw [Nat.pow_succ, Int.pow_mul]
    have hpow_x : a ^ (p ^ (t + 1)) = x ^ p := by
      simp only [x]; rw [Nat.pow_succ, Int.pow_mul]
    have hgoal : a ^ (p ^ (t + 2)) - a ^ (p ^ (t + 1)) =
        (x + (p : Int) ^ (t + 1) * q) ^ p - x ^ p := by
      rw [← hy, ← hpow_y, ← hpow_x]
    change (p : Int) ^ (t + 2) ∣ a ^ (p ^ (t + 2)) - a ^ (p ^ (t + 1))
    rw [hgoal, binomial_theorem]
    unfold binomSum
    rw [listSum_range_succ']
    have h0 : (choose p 0 : Int) * x ^ (p - 0) * ((p : Int) ^ (t + 1) * q) ^ 0 = x ^ p := by
      simp [choose]
    rw [h0]
    have hcancel : x ^ p + listSum ((List.range p).map fun j =>
        (choose p (j + 1) : Int) * x ^ (p - (j + 1)) * ((p : Int) ^ (t + 1) * q) ^ (j + 1)) -
        x ^ p =
        listSum ((List.range p).map fun j =>
          (choose p (j + 1) : Int) * x ^ (p - (j + 1)) * ((p : Int) ^ (t + 1) * q) ^ (j + 1)) := by
      grind
    rw [hcancel]
    apply listSum_dvd
    intro term hterm
    simp only [List.mem_map, List.mem_range] at hterm
    obtain ⟨j, hj, rfl⟩ := hterm
    cases j with
    | zero =>
      rw [choose_one]
      refine ⟨x ^ (p - 1) * q, ?_⟩
      rw [Int.pow_one, Int.pow_succ]
      grind
    | succ j' =>
      have hexp : t + 2 ≤ (t + 1) * (j' + 2) := by
        have : (t + 1) * 2 ≤ (t + 1) * (j' + 2) := Nat.mul_le_mul_left (t + 1) (by omega)
        omega
      have hd1 : (p : Int) ^ (t + 2) ∣ ((p : Int) ^ (t + 1)) ^ (j' + 2) := by
        rw [← Int.pow_mul]
        exact int_pow_dvd_pow hexp
      obtain ⟨c, hc⟩ := hd1
      refine ⟨(choose p (j' + 2) : Int) * x ^ (p - (j' + 2)) * c * q ^ (j' + 2), ?_⟩
      rw [Int.mul_pow, hc]
      grind

/-! ### Part 6: General 2x2 matrix trace congruence and main theorem -/

private theorem tr_pow_prime_pow_congr (B : Mat2) {p : Nat} (hp : isPrime p) (k : Nat) :
    (p : Int) ^ (k + 1) ∣ (B.pow (p ^ (k + 1))).tr - (B.pow (p ^ k)).tr := by
  rw [tr_pow_prime_pow B hp (k + 1), tr_pow_prime_pow B hp k]
  rw [listSum_range_succ (k + 1)]
  have hsub :
      listSum ((List.range (k + 1)).map fun r =>
        listSum ((primWords p r).map fun u => (cycWeight B u) ^ (p ^ (k + 1 - r)))) +
      listSum ((primWords p (k + 1)).map fun u => (cycWeight B u) ^ (p ^ (k + 1 - (k + 1)))) -
      listSum ((List.range (k + 1)).map fun r =>
        listSum ((primWords p r).map fun u => (cycWeight B u) ^ (p ^ (k - r)))) =
      listSum ((primWords p (k + 1)).map (cycWeight B)) +
      listSum ((List.range (k + 1)).map fun r =>
        listSum ((primWords p r).map fun u =>
          (cycWeight B u) ^ (p ^ (k + 1 - r)) - (cycWeight B u) ^ (p ^ (k - r)))) := by
    have htop : listSum ((primWords p (k + 1)).map fun u =>
        (cycWeight B u) ^ (p ^ (k + 1 - (k + 1)))) =
        listSum ((primWords p (k + 1)).map (cycWeight B)) := by
      congr 1
      apply List.map_congr_left
      intro u _
      simp [Nat.sub_self, Int.pow_one]
    have hdiff :
        listSum ((List.range (k + 1)).map fun r =>
          listSum ((primWords p r).map fun u => (cycWeight B u) ^ (p ^ (k + 1 - r)))) -
        listSum ((List.range (k + 1)).map fun r =>
          listSum ((primWords p r).map fun u => (cycWeight B u) ^ (p ^ (k - r)))) =
        listSum ((List.range (k + 1)).map fun r =>
          listSum ((primWords p r).map fun u =>
            (cycWeight B u) ^ (p ^ (k + 1 - r)) - (cycWeight B u) ^ (p ^ (k - r)))) := by
      rw [← listSum_map_sub]
      congr 1
      apply List.map_congr_left
      intro r _
      rw [← listSum_map_sub]
    rw [htop]
    grind
  rw [hsub]
  apply Int.dvd_add
  · have h := free_orbit_sum_dvd (Nat.pow_pos (isPrime_pos hp)) (cycWeight B) (cycWeight_rotate1 B)
      (primWords p (k + 1)) (primWords_nodup p (k + 1))
      (fun _ hu => primWords_rotate1_mem hu)
      (fun _ hu => (mem_primWords_iff.mp hu).1)
      (fun _ hu _ h1 h2 => primWords_free_action hp hu h1 h2)
    simpa [Int.natCast_pow] using h
  · apply listSum_dvd
    intro term hterm
    simp only [List.mem_map, List.mem_range] at hterm
    obtain ⟨r, hr, rfl⟩ := hterm
    let t := k - r
    have hkr : k + 1 - r = t + 1 := by omega
    have hrt : (t + 1) + r = k + 1 := by omega
    let F : List Bool → Int := fun u =>
      ((cycWeight B u) ^ (p ^ (t + 1)) - (cycWeight B u) ^ (p ^ t)) / ((p : Int) ^ (t + 1))
    have hF_mul : ∀ u, (p : Int) ^ (t + 1) * F u =
        (cycWeight B u) ^ (p ^ (t + 1)) - (cycWeight B u) ^ (p ^ t) := by
      intro u
      exact Int.mul_ediv_cancel' (euler_lift hp (cycWeight B u) t)
    have hsum_eq :
        listSum ((primWords p r).map fun u =>
          (cycWeight B u) ^ (p ^ (k + 1 - r)) - (cycWeight B u) ^ (p ^ (k - r))) =
        (p : Int) ^ (t + 1) * listSum ((primWords p r).map F) := by
      rw [← listSum_map_mul_left]
      congr 1
      apply List.map_congr_left
      intro u _
      rw [hkr]
      exact (hF_mul u).symm
    rw [hsum_eq]
    have hF_rot : ∀ u, F (rotate1 u) = F u := by
      intro u
      simp only [F, cycWeight_rotate1]
    have horb : (p : Int) ^ r ∣ listSum ((primWords p r).map F) := by
      have h1 := free_orbit_sum_dvd (Nat.pow_pos (isPrime_pos hp)) F hF_rot
        (primWords p r) (primWords_nodup p r)
        (fun _ hu => primWords_rotate1_mem hu)
        (fun _ hu => (mem_primWords_iff.mp hu).1)
        (fun _ hu _ h1 h2 => primWords_free_action hp hu h1 h2)
      simpa [Int.natCast_pow] using h1
    obtain ⟨c, hc⟩ := horb
    refine ⟨c, ?_⟩
    rw [hc, ← Int.mul_assoc, ← Int.pow_add, hrt]

public theorem ross_shen_cai_lucasV_congruence
    (P Q : Int) (p k n : Nat) (hp : isPrime p) (hn : 0 < n) :
    ((p : Int) ^ (k + 1)) ∣ lucasV P Q (p ^ (k + 1) * n) - lucasV P Q (p ^ k * n) := by
  have _ := hn
  have h1 : lucasV P Q (p ^ (k + 1) * n) = (((compMat P Q).pow n).pow (p ^ (k + 1))).tr := by
    rw [← Mat2.pow_mul, Nat.mul_comm, tr_pow_compMat]
  have h2 : lucasV P Q (p ^ k * n) = (((compMat P Q).pow n).pow (p ^ k)).tr := by
    rw [← Mat2.pow_mul, Nat.mul_comm, tr_pow_compMat]
  rw [h1, h2]
  exact tr_pow_prime_pow_congr ((compMat P Q).pow n) hp k

end RossShenCaiLucasV
