module
public import Proofs.iterated_growth_bounds

@[expose] public section

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds
open bounded_height_framework.V.algebraic_independence_bounding

structure subadditive_monotone_functional (R : Type*) [CommRing R] where
  size : R → ℕ
  size_zero : size 0 = 0
  size_one : size 1 = 0
  size_neg : ∀ x, size (-x) = size x
  size_mul : ∀ x y, size (x * y) ≤ size x + size y
  size_add_le_max : ∀ x y, size (x + y) ≤ size x + size y + 1

namespace subadditive_monotone_functional

attribute [simp] size_zero size_one size_neg

variable {R : Type*} [CommRing R] (ν : subadditive_monotone_functional R)

section Linear
variable {α : Type*} {a c n : ℕ} {x y : R}

theorem size_sub_inequality (x y : R) : ν.size (x - y) ≤ ν.size x + ν.size y + 1 := by
  rw [sub_eq_add_neg]
  simpa using ν.size_add_le_max x (-y)

theorem size_nat_bound (n : ℕ) : ν.size (n : R) ≤ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    have := ν.size_add_le_max (n : R) 1
    simp only [size_one] at this
    omega

theorem size_pow_bound (x : R) (n : ℕ) : ν.size (x ^ n) ≤ n * ν.size x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    have := ν.size_mul (x ^ n) x
    rw [Nat.succ_mul]
    omega

theorem size_sum_bound {s : Finset α} {u : α → R} (hu : ∀ l ∈ s, ν.size (u l) ≤ a) :
    ν.size (∑ l ∈ s, u l) ≤ s.card * (a + 1) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert l s hl ih =>
    rw [Finset.sum_insert hl, Finset.card_insert_of_notMem hl]
    have h1 := hu l (Finset.mem_insert_self l s)
    have h2 := ih fun m hm => hu m (Finset.mem_insert_of_mem hm)
    have := ν.size_add_le_max (u l) (∑ m ∈ s, u m)
    rw [Nat.succ_mul]
    omega

theorem size_prod_bound {s : Finset α} {u : α → R} (hu : ∀ l ∈ s, ν.size (u l) ≤ a) :
    ν.size (∏ l ∈ s, u l) ≤ s.card * a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert l s hl ih =>
    rw [Finset.prod_insert hl, Finset.card_insert_of_notMem hl]
    have h1 := hu l (Finset.mem_insert_self l s)
    have h2 := ih fun m hm => hu m (Finset.mem_insert_of_mem hm)
    have := ν.size_mul (u l) (∏ m ∈ s, u m)
    rw [Nat.succ_mul]
    omega

theorem size_matrix_det_bound [Fintype α] [DecidableEq α] {M : Matrix α α R} (hM : ∀ k l, ν.size (M k l) ≤ a) :
    ν.size M.det ≤ (Fintype.card α).factorial * (Fintype.card α * a + 1) := by
  rw [Matrix.det_apply', ← Fintype.card_perm, ← Finset.card_univ]
  refine ν.size_sum_bound fun σ _ => ?_
  have hs : ν.size ((((Equiv.Perm.sign σ : ℤˣ) : ℤ) : R)) = 0 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  have hp : ν.size (∏ k, M (σ k) k) ≤ Fintype.card α * a := by
    simpa using ν.size_prod_bound (s := Finset.univ) fun k _ => hM (σ k) k
  have := ν.size_mul (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : R) (∏ k, M (σ k) k)
  omega

end Linear

section Level
variable {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {i b n : ℕ} {x y : R} {α β : Type*}
include hG

theorem size_zero_le_iterated_bound : ν.size 0 ≤ G^[i] b := by
  rw [size_zero]
  exact (Nat.zero_le b).trans (hG.le_iterate_self i b)

theorem lam_ge_1 : ν.size 1 ≤ G^[i] b := by
  rw [size_one]
  exact (Nat.zero_le b).trans (hG.le_iterate_self i b)

theorem size_neg_le_iterated_bound (hx : ν.size x ≤ G^[i] b) : ν.size (-x) ≤ G^[i] b := by
  rw [size_neg]
  exact hG.up hx le_rfl

theorem c_plus_8_le_C (hx : ν.size x ≤ G^[i] b) (hy : ν.size y ≤ G^[i] b) : ν.size (x + y) ≤ G^[i + 1] b := by
  refine le_trans ?_ (hG.iterate_grow_power_bound (i := i) (b := b) (y := 2) le_rfl (by omega))
  have := ν.size_add_le_max x y
  nlinarith

theorem height_bound_sub (hx : ν.size x ≤ G^[i] b) (hy : ν.size y ≤ G^[i] b) : ν.size (x - y) ≤ G^[i + 1] b := by
  refine le_trans ?_ (hG.iterate_grow_power_bound (i := i) (b := b) (y := 2) le_rfl (by omega))
  have := ν.size_sub_inequality x y
  nlinarith

theorem entropy_subadditive (hx : ν.size x ≤ G^[i] b) (hy : ν.size y ≤ G^[i] b) : ν.size (x * y) ≤ G^[i + 1] b := by
  exact (ν.size_mul x y).trans (hG.c_plus_8_le_C hx hy)

theorem two_pow_q_le_C (hx : ν.size x ≤ G^[i] b) (hn : n ≤ G^[i] b) : ν.size (x ^ n) ≤ G^[i + 1] b := by
  exact (ν.size_pow_bound x n).trans (hG.entropy_subadditive hn hx)

theorem size_ite_le_iterated_bound {p : Prop} [Decidable p] (hx : ν.size x ≤ G^[i] b) (hy : ν.size y ≤ G^[i] b) :
    ν.size (if p then x else y) ≤ G^[i] b := by
  split_ifs
  · exact hG.up hx le_rfl
  · exact hG.up hy le_rfl

theorem norm_sum_le_sup {s : Finset α} {u : α → R} (hs : s.card ≤ G^[i] b) (hu : ∀ l ∈ s, ν.size (u l) ≤ G^[i] b) :
    ν.size (∑ l ∈ s, u l) ≤ G^[i + 1] b := by
  refine (ν.size_sum_bound hu).trans ?_
  refine le_trans ?_ (hG.iterate_grow_power_bound (i := i) (b := b) (y := 2) le_rfl (by omega))
  nlinarith

theorem nonarchimedean_product_sup_bound {s : Finset α} {u : α → R} (hs : s.card ≤ G^[i] b) (hu : ∀ l ∈ s, ν.size (u l) ≤ G^[i] b) :
    ν.size (∏ l ∈ s, u l) ≤ G^[i + 1] b := by
  exact (ν.size_prod_bound hu).trans (hG.entropy_subadditive hs le_rfl)

theorem det_valuation_bound_product [Fintype α] [DecidableEq α] {M : Matrix α α R} (hα : Nat.card α ≤ G^[i] b)
    (hM : ∀ k l, ν.size (M k l) ≤ G^[i] b) : ν.size M.det ≤ G^[i + 3] b := by
  rw [Nat.card_eq_fintype_card] at hα
  refine (ν.size_matrix_det_bound hM).trans ?_
  have h1 : Fintype.card α * G^[i] b + 1 ≤ G^[i + 1] b := by
    refine le_trans ?_ (hG.iterate_grow_power_bound (i := i) (b := b) (y := 2) le_rfl (by omega))
    nlinarith
  exact hG.up (hG.entropy_subadditive (hG.factorial_leq_growth hα) h1) (by omega)

theorem bounded_adjugate_entry [Fintype α] [DecidableEq α] {M : Matrix α α R} (hα : Nat.card α ≤ G^[i] b)
    (hM : ∀ k l, ν.size (M k l) ≤ G^[i] b) (k l : α) : ν.size (M.adjugate k l) ≤ G^[i + 3] b := by
  rw [Matrix.adjugate_apply]
  refine ν.det_valuation_bound_product hG hα fun p q => ?_
  rw [Matrix.updateRow_apply]
  split_ifs
  · rw [Pi.single_apply]
    split_ifs <;> simp
  · exact hM p q

theorem size_cramer_entry_le_iterated_bound [Fintype α] [DecidableEq α] {M : Matrix α α R} {v : α → R} (hα : Nat.card α ≤ G^[i] b)
    (hM : ∀ k l, ν.size (M k l) ≤ G^[i] b) (frame_derivative_formula : ∀ k, ν.size (v k) ≤ G^[i] b) (k : α) :
    ν.size (M.cramer v k) ≤ G^[i + 3] b := by
  rw [Matrix.cramer_apply]
  refine ν.det_valuation_bound_product hG hα fun p q => ?_
  rw [Matrix.updateCol_apply]
  split_ifs
  · exact frame_derivative_formula p
  · exact hM p q

theorem mulVec_size_bound [Fintype β] {M : Matrix α β R} {v : β → R} (hβ : Nat.card β ≤ G^[i] b)
    (hM : ∀ k l, ν.size (M k l) ≤ G^[i] b) (frame_derivative_formula : ∀ l, ν.size (v l) ≤ G^[i] b) (k : α) :
    ν.size (M.mulVec v k) ≤ G^[i + 2] b := by
  rw [Nat.card_eq_fintype_card] at hβ
  simp only [Matrix.mulVec, dotProduct]
  refine ν.norm_sum_le_sup hG (hG.up (by simpa using hβ) (Nat.le_succ i)) fun l _ => ?_
  exact ν.entropy_subadditive hG (hM k l) (frame_derivative_formula l)

end Level

end subadditive_monotone_functional

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
