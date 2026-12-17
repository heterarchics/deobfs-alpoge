module

public import Proofs.field_extension_transfer
public import Proofs.wronskian_derivation_exchange

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.algebraic_independence_bounding.Field
open MvPolynomial
open Fintype (card)

namespace derivation_wronskian_growth

theorem integrality_degree_monotone_polynomial_homogenization_lift {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : main_estimates_and_descent g P) :
    main_estimates_and_descent g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

theorem approximation_monotone_in_degree_approximation_ring_operations {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : bounded_dependence_with_constant g y x) : bounded_dependence_with_constant g' y x := by
  obtain ⟨H, hH, hb, hz⟩ := hx
  exact ⟨H, hH, integrality_degree_monotone_polynomial_homogenization_lift h hb, hz⟩

theorem lift_is_pointwise_bounded {G G' : ℕ → ℕ} (hG : Lift G G') (g : ℕ) : G (g + 1) ≤ G' g := by
  obtain ⟨⟨hmono, h_det_norm_lower_bound⟩, hle⟩ := hG
  have homogeneous_component_id : ∀ b, b + 1 ≤ G b := fun b =>
    ((Nat.le_succ (b + 1)).trans (Nat.le_self_pow (by omega) (b + 2))).trans (h_det_norm_lower_bound b)
  have fiber_product_construction : id ≤ G := fun b => (Nat.le_succ b).trans (homogeneous_component_id b)
  calc G (g + 1) ≤ G (G g) := hmono (homogeneous_component_id g)
    _ = G^[2] g := rfl
    _ ≤ G^[97] (G^[2] g) := by exact Function.id_le_iterate_of_id_le fiber_product_construction 97 (G^[2] g)
    _ = G^[99] g := by rw [← Function.iterate_add_apply]
    _ ≤ G' g := hle g

theorem derivation_polynomial_evaluation_formula {K σ : Type} [Field K] [CharZero K] [Fintype σ] (D : Derivation ℚ K K) (x : σ → K)
    (P : MvPolynomial σ ℤ) : D (aeval x P) = ∑ j, aeval x (pderiv j P) * D (x j) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    have : D (a : K) = 0 := by
      rw [show (a : K) = algebraMap ℚ K (a : ℚ) by simp]
      exact D.map_algebraMap _
    simp [this]
  | add p q hp hq => simp [hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p i hp =>
    classical
    have aux : ∑ j, aeval x (pderiv j (X i : MvPolynomial σ ℤ)) * D (x j) = D (x i) := by
      simp [pderiv_X, Pi.single_apply]
    have hsum : ∑ j, aeval x (pderiv j (p * X i)) * D (x j) = x i * ∑ j, aeval x (pderiv j p) * D (x j) +
        aeval x p * ∑ j, aeval x (pderiv j (X i : MvPolynomial σ ℤ)) * D (x j) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Derivation.leibniz]
      simp only [smul_eq_mul, map_add, map_mul, aeval_X]
      ring
    rw [hsum, aux, ← hp, map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    ring

theorem tau_nonzero_when_discriminant_nonzero {K : Type} [Field K] [CharZero K] {s : ℕ} (D : Fin s → Derivation ℚ K K)
    {u : Fin s → K} (hu : wronskian_determinant_diophantine_approximation_framework_2_2 D u ≠ 0) (i : Fin s) : u i ≠ 0 := fun h0 =>
  hu (Matrix.det_eq_zero_of_column_eq_zero i fun a => by simp [h0])

end derivation_wronskian_growth

open derivation_wronskian_growth in
theorem field_tools_main : derivation_wronskian_growth := by
  intro G G' hG hL g X τ γ ι _ _ _ y c w hS η η' i₀ log_height_upper_bound_height_bounds_and_monotonicity hη eta_bound heq
  let E : alg_indep_data_algebraic_independence_bounding := ⟨X.K, τ, y, hS.indep⟩
  set z : Option (Fin X.s) → X.K := fun o => o.elim (η' i₀) η with hz
  have hcard := hS.card_le
  have hc : E.good_tuple_structure_truncated_gauge_approximation (g + 1) c :=
    ⟨by change card τ ≤ g + 1; omega, by omega, fun j => approximation_monotone_in_degree_approximation_ring_operations (Nat.le_succ g) (hS.size.1 j)⟩
  have h_factorization_3 : E.good_tuple_structure_truncated_gauge_approximation (g + 1) z := by
    refine ⟨by change card τ ≤ g + 1; omega, by simp; omega, fun o => ?_⟩
    cases o with
    | none => exact approximation_monotone_in_degree_approximation_ring_operations (Nat.le_succ g) (log_height_upper_bound_height_bounds_and_monotonicity i₀).2
    | some i => exact approximation_monotone_in_degree_approximation_ring_operations (Nat.le_succ g) (log_height_upper_bound_height_bounds_and_monotonicity i).1
  have not_indep_x : ¬ AlgebraicIndependent X.κ z := by
    intro hind
    have h1 := hind.lift_cardinalMk_le_trdeg
    have h2 := X.basis.lift_cardinalMk_eq_trdeg
    simp only [Cardinal.lift_id, Cardinal.mk_fintype, Fintype.card_option, Fintype.card_fin] at h1 h2
    rw [← h2] at h1
    norm_cast at h1
    omega
  rw [hS.base] at not_indep_x
  obtain ⟨P, hPb, hP0, j, hj⟩ := hL.2.2.2.1 E (g + 1) γ (Option (Fin X.s)) c z hc h_factorization_3 not_indep_x
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ Q, ring_hom_from_pq c z Q = aeval (Sum.elim c z) Q := fun Q => by
    simp [ring_hom_from_pq, aeval_eq_eval₂Hom, algebraMap_int_eq]
  have hc0 : ∀ a k, X.D a (c k) = 0 := fun a k =>
    X.vertical a (c k) (hS.base ▸ IntermediateField.subset_adjoin ℚ _ ⟨k, rfl⟩)
  have chain : ∀ a, ∑ k, aeval (Sum.elim c z) (pderiv (.inr k) P) * X.D a (z k) = 0 := fun a => by
    have := derivation_polynomial_evaluation_formula (X.D a) (Sum.elim c z) P
    rw [hP0, map_zero, Fintype.sum_sum_type] at this
    simpa [hc0] using this.symm
  obtain ⟨fiber_product_construction, house_zero_eq_zero_house_function_and_theta_polynomials⟩ := integral_over_ideal.wronskian_dependent_entry_relation X.D η η' i₀ hη eta_bound heq _ chain
  have hnone : aeval (Sum.elim c z) (pderiv (.inr none) P) ≠ 0 := fun h0 => hj (house_zero_eq_zero_house_function_and_theta_polynomials h0 j)
  have hsome : aeval (Sum.elim c z) (pderiv (.inr (some i₀)) P) ≠ 0 := by
    intro h0
    rw [h0, mul_zero, neg_zero] at fiber_product_construction
    exact hnone ((mul_eq_zero.mp fiber_product_construction).resolve_left (mul_ne_zero eta_bound (tau_nonzero_when_discriminant_nonzero X.D eta_bound i₀)))
  refine ⟨P, integrality_degree_monotone_polynomial_homogenization_lift (lift_is_pointwise_bounded hG g) hPb, ?_, ?_, ?_, ?_⟩
  · rw [homogeneous_form_eval_diophantine_approximation_main_2]; exact hP0
  · rw [homogeneous_form_eval_diophantine_approximation_main_2]; exact hnone
  · rw [homogeneous_form_eval_diophantine_approximation_main_2]; exact hsome
  · rw [homogeneous_form_eval_diophantine_approximation_main_2, homogeneous_form_eval_diophantine_approximation_main_2]; exact fiber_product_construction


end bounded_height_framework.V.algebraic_independence_bounding.Field
