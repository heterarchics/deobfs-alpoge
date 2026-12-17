module

public import Proofs.bounded_decomposition

@[expose] public section

open Finset

namespace entropy_decomposition_determinant.subadditive_monotone_functional

open summation_exp_bounds

set_option linter.unusedSectionVars false

variable {V : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (Z v)] {ι : Type} [Fintype ι] [DecidableEq ι]

theorem integral_product_cardinality {κ : Type} [Fintype κ] [DecidableEq κ] (T : (∀ v, X v) → ℚ) :
    integer_representable (indexed_mul (X := fun _ : κ => X) fun _ => T) (power_sum_product_bound (Fintype.card κ) T) :=
  integer_representable.sub' (fun _ x i => x ((Fintype.equivFin κ).symm i)) fun x =>
    ((Fintype.equivFin κ).symm.prod_comp fun k => T fun v => x v k).symm

theorem pushforward_weight_existence (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) (n a c : ι → ℕ) :
    integer_representable (indexed_mul fun i => power_sum_product_bound (n i) (kronecker_2 (power_sum_product_bound (a i) S) (power_sum_product_bound (c i) T)))
      (kronecker_2 (power_sum_product_bound (∑ i, n i * a i) S) (power_sum_product_bound (∑ i, n i * c i) T)) := by
  have hcard : ∀ b : ι → ℕ, Fintype.card (Σ i, Fin (n i) × Fin (b i)) = ∑ i, n i * b i := fun b => by simp
  rw [← hcard, ← hcard]
  refine integer_representable.trans (integer_representable.sub' (fun _ x => (fun k => (x k.1 k.2.1).1 k.2.2, fun k => (x k.1 k.2.1).2 k.2.2))
    fun x => ?_) ((integral_product_cardinality S).kronecker_2 (integral_product_cardinality T))
  simp only [indexed_mul, power_sum_product_bound, kronecker_2, prod_mul_distrib, Fintype.prod_sigma, Fintype.prod_prod_type]

def fiber_card {j : ℕ} (ω : Fin j → ι) (i : ι) : ℕ := Fintype.card {l // ω l = i}

theorem fiber_card_weighted_sum {j : ℕ} (ω : Fin j → ι) (a : ι → ℕ) : ∑ i, fiber_card ω i * a i = ∑ l, a (ω l) := by
  rw [← Fintype.sum_fiberwise' ω a]
  simp [fiber_card]

theorem fiber_card_total {j : ℕ} (ω : Fin j → ι) : ∑ i, fiber_card ω i = j := by
  simpa using fiber_card_weighted_sum ω fun _ => 1

theorem fiber_reindex_product_decomposition {j : ℕ} (ω : Fin j → ι) (B : ι → (∀ v, X v) → ℚ) :
    ∃ g : ∀ v, (Fin j → X v) → ∀ i, Fin (fiber_card ω i) → X v, ∀ x,
      indexed_mul (X := fun _ => X) (fun l => B (ω l)) x = indexed_mul (fun i => power_sum_product_bound (fiber_card ω i) (B i)) fun v => g v (x v) := by
  refine ⟨fun _ x i k => x ((Fintype.equivFin {l // ω l = i}).symm k), fun x => ?_⟩
  rw [indexed_mul, ← Fintype.prod_fiberwise ω]
  refine prod_congr rfl fun i _ => ?_
  rw [← (Fintype.equivFin {l // ω l = i}).symm.prod_comp]
  exact prod_congr rfl fun k _ => by rw [((Fintype.equivFin {l // ω l = i}).symm k).2]

variable [Nonempty V]

theorem integral_exponential_bound {T : (∀ v, X v) → ℚ} (hT : Integral T ∧ T ≠ 0) {m n : ℕ} (h : m ≤ n) :
    bounded_approximation_entropy_decomposition_determinant (Real.exp (parameter_q_positive T * n)) (power_sum_product_bound m T) (power_sum_product_bound n T) := by
  refine (bounded_approximation_entropy_decomposition_determinant.relation_pow_monotone hT.1 hT.2 (abs_le_sum_abs T) h).mono ((pow_le_exp_mul (sum_abs_nonneg_summation_exp_bounds T) _).trans ?_)
  gcongr
  exacts [sum_abs_nonneg_summation_exp_bounds T, Nat.sub_le _ _]

theorem bounded_decomposition_fiber_card_integral_bound.conv_finset_prod_bound {B : ι → (∀ v, X v) → ℚ} {S : (∀ v, Y v) → ℚ} {T : (∀ v, Z v) → ℚ}
    (hS : Integral S ∧ S ≠ 0) (hT : Integral T ∧ T ≠ 0) {a c : ι → ℕ} {K : ι → ℝ} {η H : ℝ}
    (h : ∀ i (n : ℕ), bounded_decomposition_fiber_card_integral_bound (K i * Real.exp (η * n)) (H ^ n) (power_sum_product_bound n (B i)) (power_sum_product_bound n (kronecker_2 (power_sum_product_bound (a i) S) (power_sum_product_bound (c i) T))))
    {j : ℕ} (ω : Fin j → ι) {α β : ℕ} (hα : ∑ l, a (ω l) ≤ α) (hβ : ∑ l, c (ω l) ≤ β) :
    bounded_decomposition_fiber_card_integral_bound ((∏ i, K i) * Real.exp (η * j)) (H ^ j * (Real.exp (parameter_q_positive S * α) * Real.exp (parameter_q_positive T * β)))
      (indexed_mul (X := fun _ => X) fun l => B (ω l)) (kronecker_2 (power_sum_product_bound α S) (power_sum_product_bound β T)) := by
  obtain ⟨g, hg⟩ := fiber_reindex_product_decomposition ω B
  rw [← fiber_card_weighted_sum] at hα hβ
  have key := (((bounded_decomposition_fiber_card_integral_bound.indexed_mul fun i => h i (fiber_card ω i)).bounded_approx_right_compose (pushforward_weight_existence S T _ a c)).bounded_approx_left_compose
    ((integral_exponential_bound hS hα).kronecker_2 (integral_exponential_bound hT hβ))).sub_2 g hg
  rwa [prod_mul_distrib, ← Real.exp_sum, ← mul_sum, ← Nat.cast_sum, prod_pow_eq_pow_sum, fiber_card_total] at key

end entropy_decomposition_determinant.subadditive_monotone_functional
