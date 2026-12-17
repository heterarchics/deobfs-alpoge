module

public import Proofs.bounded_decomposition_bounds

@[expose] public section

open Finset

namespace entropy_decomposition_determinant.subadditive_monotone_functional

open summation_exp_bounds

set_option linter.unusedSectionVars false

variable {V : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)] [∀ v, Fintype (Z v)] {ι : Type} [Fintype ι] [DecidableEq ι]

theorem tensor_product_integral_card {κ : Type} [Fintype κ] [DecidableEq κ] (T : (∀ v, X v) → ℚ) :
    integer_factorizable (indexed_mul (X := fun _ : κ => X) fun _ => T) (nat_poly_bound_growth_bound_predicates (Fintype.card κ) T) :=
  integer_factorizable.sub' (fun _ f => f ∘ (Fintype.equivFin κ).symm) fun _ =>
    ((Fintype.equivFin κ).symm.prod_comp _).symm

theorem pushforward_weight_existence (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) (n a c : ι → ℕ) :
    integer_factorizable (indexed_mul fun i => nat_poly_bound_growth_bound_predicates (n i) (proj_second_component (nat_poly_bound_growth_bound_predicates (a i) S) (nat_poly_bound_growth_bound_predicates (c i) T)))
      (proj_second_component (nat_poly_bound_growth_bound_predicates (∑ i, n i * a i) S) (nat_poly_bound_growth_bound_predicates (∑ i, n i * c i) T)) := by
  have e (b : ι → ℕ) : (Σ i, Fin (n i) × Fin (b i)) ≃ Fin (∑ i, n i * b i) :=
    Fintype.equivFinOfCardEq (by simp)
  refine integer_factorizable.sub' (fun _ z => (fun p => let s := (e a).symm p; (z s.1 s.2.1).1 s.2.2,
    fun q => let s := (e c).symm q; (z s.1 s.2.1).2 s.2.2)) fun x => ?_
  simp only [indexed_mul, nat_poly_bound_growth_bound_predicates, proj_second_component, prod_mul_distrib, ← Fintype.prod_prod_type']
  simp only [← Fintype.prod_sigma']
  rw [← (e a).symm.prod_comp, ← (e c).symm.prod_comp]

def floor_log_theta_inverse_over_f {j : ℕ} (ω : Fin j → ι) (i : ι) : ℕ := Fintype.card {l // ω l = i}

theorem multiset_sum_reindex {j : ℕ} (ω : Fin j → ι) (a : ι → ℕ) :
    ∑ i, floor_log_theta_inverse_over_f ω i * a i = ∑ l, a (ω l) := by
  rw [← Fintype.sum_fiberwise' ω a]
  simp only [sum_const, card_univ, smul_eq_mul, floor_log_theta_inverse_over_f]

theorem tensor_product_reindex_existence {j : ℕ} (ω : Fin j → ι) (B : ι → (∀ v, X v) → ℚ) :
    ∃ g : ∀ v, (Fin j → X v) → ∀ i, Fin (floor_log_theta_inverse_over_f ω i) → X v, ∀ x,
      indexed_mul (X := fun _ => X) (fun l => B (ω l)) x =
        indexed_mul (fun i => nat_poly_bound_growth_bound_predicates (floor_log_theta_inverse_over_f ω i) (B i)) fun v => g v (x v) := by
  refine ⟨fun _ f i k => f ((Fintype.equivFin _).symm k).1, fun x => ?_⟩
  simp only [indexed_mul, nat_poly_bound_growth_bound_predicates]
  rw [← Fintype.prod_fiberwise ω]
  exact prod_congr rfl fun i _ => Fintype.prod_equiv (Fintype.equivFin _) _ _ fun l => by
    rw [Equiv.symm_apply_apply, l.2]

variable [Nonempty V]

theorem integral_exp_monotone {T : (∀ v, X v) → ℚ} (hT : Integral T ∧ T ≠ 0) {m n : ℕ} (h : m ≤ n) :
    bounded_approximation_entropy_decomposition_determinant (Real.exp (height_one_inv_le_two T * n)) (nat_poly_bound_growth_bound_predicates m T) (nat_poly_bound_growth_bound_predicates n T) :=
  (bounded_approximation_entropy_decomposition_determinant.relation_between_shifted_sequences hT.1 hT.2 (abs_le_sum_abs T) h).mono ((pow_le_exp_mul (iterated_sum_nonneg T) _).trans
    (Real.exp_le_exp.2 (by gcongr; exacts [iterated_sum_nonneg T, Nat.sub_le n m])))

theorem bounded_decomposition_fiber_card_integral_bound.tensor_product_bound_product {B : ι → (∀ v, X v) → ℚ} {S : (∀ v, Y v) → ℚ} {T : (∀ v, Z v) → ℚ}
    (hS : Integral S ∧ S ≠ 0) (hT : Integral T ∧ T ≠ 0) {a c : ι → ℕ} {K : ι → ℝ} {η H : ℝ}
    (h : ∀ i (n : ℕ), bounded_decomposition_fiber_card_integral_bound (K i * Real.exp (η * n)) (H ^ n) (nat_poly_bound_growth_bound_predicates n (B i))
      (nat_poly_bound_growth_bound_predicates n (proj_second_component (nat_poly_bound_growth_bound_predicates (a i) S) (nat_poly_bound_growth_bound_predicates (c i) T))))
    {j : ℕ} (ω : Fin j → ι) {α β : ℕ} (hα : ∑ l, a (ω l) ≤ α) (hβ : ∑ l, c (ω l) ≤ β) :
    bounded_decomposition_fiber_card_integral_bound ((∏ i, K i) * Real.exp (η * j)) (H ^ j * (Real.exp (height_one_inv_le_two S * α) * Real.exp (height_one_inv_le_two T * β)))
      (indexed_mul (X := fun _ => X) fun l => B (ω l)) (proj_second_component (nat_poly_bound_growth_bound_predicates α S) (nat_poly_bound_growth_bound_predicates β T)) := by
  obtain ⟨g, hg⟩ := tensor_product_reindex_existence ω B
  have hj : ∑ i, floor_log_theta_inverse_over_f ω i = j := by simpa using multiset_sum_reindex ω fun _ => 1
  refine ((((bounded_decomposition_fiber_card_integral_bound.indexed_mul fun i => h i (floor_log_theta_inverse_over_f ω i)).target_weakening
    (pushforward_weight_existence S T (floor_log_theta_inverse_over_f ω) a c)).compose_second_bound ((integral_exp_monotone hS ((multiset_sum_reindex ω a).trans_le hα)).proj_second_component
    (integral_exp_monotone hT ((multiset_sum_reindex ω c).trans_le hβ)))).sub_2 g hg).mono
    (by rw [prod_mul_distrib, ← Real.exp_sum, ← mul_sum, ← Nat.cast_sum, hj])
    (by rw [prod_pow_eq_pow_sum, hj])

end entropy_decomposition_determinant.subadditive_monotone_functional
