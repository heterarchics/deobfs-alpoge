module
public import Proofs.witt_vector_polynomials_2

public section

noncomputable section
namespace bounded_height_framework_2.diophantine_approximation_bounds.approximation_teichmuller.witt_vector_teichmuller_main
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework_2.height_bound_implications.ratio_in_submodule bounded_height_framework_2.V.number_field_p_adic_transfer

namespace ideal_membership_conditions

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ)

def witt_frobenius_coeff_map (ι : Type) : WittVector p (local_chart_data_theta_series_lie_algebra K n ι) →+* local_chart_data_theta_series_lie_algebra K n ι :=
  (iterateFrobenius (local_chart_data_theta_series_lie_algebra K n ι) p (n - 1)).comp WittVector.constantCoeff

theorem witt_frobenius_coeff_formula {ι : Type} (x : WittVector p (local_chart_data_theta_series_lie_algebra K n ι)) :
    witt_frobenius_coeff_map p K n ι x = x.coeff 0 ^ p ^ (n - 1) := by
  simp [witt_frobenius_coeff_map, iterateFrobenius_def, WittVector.constantCoeff_apply]

theorem algebra_map_on_variables {ι : Type} (l : ι) :
    d_minus p (fun _ : ι => n) K (X l) = witt_frobenius_coeff_map p K n ι (teichm_ller_lift p (fun _ : ι => n) K l) := by
  simp [d_minus, witt_frobenius_coeff_formula]

theorem ghost_component_of_renamed_monomial {σ ι : Type} (v : σ → ι) (s : σ →₀ ℕ) :
    d_minus p (fun _ : ι => n) K (rename v (monomial s (1 : K))) =
      witt_frobenius_coeff_map p K n ι (eval₂ (WittVector.map C) (fun l => teichm_ller_lift p (fun _ : ι => n) K (v l)) (monomial s 1)) := by
  rw [eval₂_monomial, monomial_eq]
  simp [map_finsuppProd, algebra_map_on_variables]

omit [CharP K p] in
theorem map_commutes_with_ghost_component {σ ι : Type} (e : σ → ι) (s : σ) :
    WittVector.map (pull p K n e).toRingHom (teichm_ller_lift p (fun _ : σ => n) K s) = teichm_ller_lift p (fun _ : ι => n) K (e s) := by
  refine WittVector.ext fun j => ?_
  rw [WittVector.map_coeff]
  by_cases h : j < n
  · simp only [teichm_ller_lift, pull, ev, WittVector.coeff_mk, h, ↓reduceDIte]
    exact (aeval_X _ _).trans (by simp [h])
  · simp [teichm_ller_lift, h]

omit [CharP K p] in
theorem map_commutes_with_polynomial_eval_on_witt {σ ι α : Type} (e : σ → ι) (x : α → WittVector p (local_chart_data_theta_series_lie_algebra K n σ))
    (P : MvPolynomial α (WittVector p K)) :
    WittVector.map (pull p K n e).toRingHom (witt_eval_hom_witt_vector_polynomial_idioms p K x P) =
      eval₂ (WittVector.map C) (fun l => WittVector.map (pull p K n e).toRingHom (x l)) P := by
  rw [witt_eval_hom_witt_vector_polynomial_idioms, coe_eval₂Hom, eval₂_comp_left]
  congr 1
  ext y j
  simp [WittVector.map_coeff, algebraMap_eq]

omit [Fact p.Prime] [CharP K p] in
theorem witt_vector_index_monotone {ι κ : Type} {k₀ k : ℕ} (h : k₀ ≤ k) (r : valuation_ring_structure p κ (local_chart_data_theta_series_lie_algebra K n ι)) :
    evaluation_submodule_bounded_height_framework p K n k₀ r ≤ evaluation_submodule_bounded_height_framework p K n k r :=
  Submodule.map_mono (inf_le_inf_left _ (restrictSupport_mono K
    (Set.ofPred_subset_ofPred.2 fun _ ha => ha.trans (by exact_mod_cast h))))

end ideal_membership_conditions

open ideal_membership_conditions in
theorem witt_vector_main_implication_step1 : main_implication_step1 := by
  intro iterated_exp_properties_hold h_iteration p _ K α β σ μ _ _ _ _ _ n d k a E den num e u mon hn hk i
  have hb := fun q => h_iteration p K n k (evaluated_witt_polynomial p K n den num e u a E mon) q hn hk
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := hb (.inr (.inl false), i)
    rw [← witt_frobenius_coeff_formula] at h
    simp only [evaluated_witt_polynomial, constraint_polynomial_system_number_field_p_adic_transfer, eval₂_sub, eval₂_mul, eval₂_X, eval₂_rename, map_sub, map_mul] at h
    simp only [witt_vector_coefficient_power, denominator_coefficient_power, algebra_map_on_variables, ← witt_frobenius_coeff_formula]
    convert h using 3
    rfl
  · have h := hb (.inr (.inl true), i)
    rw [← witt_frobenius_coeff_formula] at h
    simp only [evaluated_witt_polynomial, constraint_polynomial_system_number_field_p_adic_transfer, eval₂_sub, eval₂_mul, eval₂_X, eval₂_pow, map_sub, map_mul, map_pow] at h
    simp only [witt_vector_coefficient_power, algebra_map_on_variables]
    exact h
  · intro b j
    have h := hb (.inr (.inr (b, j)), i)
    rw [← witt_frobenius_coeff_formula] at h
    simp only [evaluated_witt_polynomial, constraint_polynomial_system_number_field_p_adic_transfer, eval₂_sub, eval₂_mul, eval₂_add, eval₂_X, eval₂_rename, map_sub, map_mul,
      map_add] at h
    simp only [witt_vector_coefficient_power, renamed_polynomial_element, algebra_map_on_variables, ghost_component_of_renamed_monomial]
    convert h using 4
    rfl
  · intro k₀ hk₀
    have hinj : Function.Injective fun l : α ⊕ β => ((.inl l : variable_index_type_number_field_p_adic_transfer α β μ), i) :=
      fun _ _ h => Sum.inl_injective (Prod.ext_iff.1 h).1
    have coeff_zero_injective : Function.Injective fun l : β => ((.inl l : β ⊕ Bool ⊕ μ × μ), i) :=
      fun _ _ h => Sum.inl_injective (Prod.ext_iff.1 h).1
    refine le_trans (((iterated_exp_properties_hold p K n).2.2.2.1 _ hinj).2.2.2.2 _ (rel p K n (den i) (num i))
      (evaluated_witt_polynomial p K n den num e u a E mon) k₀ coeff_zero_injective fun l j _ => ?_) (witt_vector_index_monotone p K n hk₀ _)
    congr 1
    simp only [rel, map_sub, map_mul, map_commutes_with_polynomial_eval_on_witt, map_commutes_with_ghost_component, evaluated_witt_polynomial, constraint_polynomial_system_number_field_p_adic_transfer, eval₂_sub, eval₂_mul,
      eval₂_X, eval₂_rename]
    rfl

end bounded_height_framework_2.diophantine_approximation_bounds.approximation_teichmuller.witt_vector_teichmuller_main
