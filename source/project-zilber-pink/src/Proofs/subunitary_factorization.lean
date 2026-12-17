import Mathlib
import Proofs.add_valuation_to_int
import Proofs.add_valuation_rational_bounds
import Proofs.algebraic_independence_eval

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace elliptic_torsion_conjecture.X.additive_valuation_integer

open MvPolynomial elliptic_torsion_conjecture.E elliptic_torsion_conjecture.G

theorem namespace_scoped_main_result : elliptic_torsion_conjecture.X.span_of_bilinear_pair := by
  intro F _ _ z δ ξ lam m hδ cyclotomic_field_class _ _ η hG w hw triangular_action_conditions h_val_bound_8 total_coeff_degree ht h_total_coeff_degree
  classical
  obtain ⟨-, hind, -, -, hfd, hrk, -⟩ := hG
  have pred_trace : Transcendental (adjoin_intermediate_field_strict z η) (η w) := transcendence_and_valuation_bounds.transcendental_element_transcendence_and_valuation_bounds z η w hw hind
  have hfr : Module.finrank (IntermediateField.adjoin (adjoin_intermediate_field_strict z η) {η w}) cyclotomic_field_class ≤ δ ^ 10 := by
    rw [transcendence_and_valuation_bounds.adjoin_finrank_eq z η w hw]
    simpa [t_pow_r_eq] using hrk
  have hfin : FiniteDimensional (IntermediateField.adjoin (adjoin_intermediate_field_strict z η) {η w}) cyclotomic_field_class := by
    apply FiniteDimensional.of_finrank_pos
    rw [transcendence_and_valuation_bounds.adjoin_finrank_eq z η w hw]
    exact Module.finrank_pos
  have vars_subset_s : triangular_action_conditions.vars ⊆ fin_lt_prefix_10 z := by
    intro i hi
    have h1 := h_val_bound_8.1.1 hi
    simp only [congr_ae_exp, fin_lt_prefix_10, Finset.mem_filter, Finset.mem_univ, true_and] at h1 ⊢
    have h2 : i.val ≤ w.val := h1
    omega
  have h_submodule_ne_zero : triangular_action_conditions ≠ 0 := by
    intro h
    apply h_val_bound_8.1.2
    rw [h]
    simp
  set N := aeval (transcendence_and_valuation_bounds.polynomial_element_construction z η w) triangular_action_conditions with hN
  have h_aeval_substitution : Polynomial.aeval (η w) N = aeval η triangular_action_conditions := transcendence_and_valuation_bounds.aeval_substitution_commutes_transcendence_and_valuation_bounds z η w hw triangular_action_conditions vars_subset_s
  have hNe : aeval η triangular_action_conditions ≠ 0 := transcendence_and_valuation_bounds.algebraic_independent_eval_nonzero_transcendence_and_valuation_bounds z η hind triangular_action_conditions vars_subset_s h_submodule_ne_zero
  have valuation_bound_submodule_2 : N ≠ 0 := by
    intro h
    apply hNe
    rw [← h_aeval_substitution, h, map_zero]
  have h_det_nonzero : N.natDegree ≤ δ ^ 14 := (transcendence_and_valuation_bounds.substitution_poly_degree_bound z η w triangular_action_conditions).trans total_coeff_degree
  let ι := {nu : AddValuation cyclotomic_field_class (WithTop ℤ) //
    (∃ π, valuation_admissibility_height_bounds_and_derivations (κ := adjoin_intermediate_field_strict z η) (η w) nu π) ∧ 0 < nu (aeval η triangular_action_conditions)}
  have hbound : ∀ s : Finset ι, s.card ≤ δ ^ 24 := by
    intro s
    have h := transcendental_valuation_cardinality_main (adjoin_intermediate_field_strict z η) cyclotomic_field_class (η w) pred_trace hfin N (δ ^ 10) (δ ^ 14) valuation_bound_submodule_2 h_det_nonzero hfr s
      (fun j => j.1.1) (fun j => j.1.2.1.choose) (fun a b h => Subtype.ext (Subtype.ext h))
      (fun j => j.1.2.1.choose_spec) (fun j => by rw [h_aeval_substitution]; exact j.1.2.2)
    rw [Fintype.card_coe] at h
    calc s.card ≤ δ ^ 14 * δ ^ 10 := h
      _ = δ ^ 24 := by ring
  have hfinite : Finite ι := by
    by_contra hinf
    rw [not_finite_iff_infinite] at hinf
    obtain ⟨s, hs⟩ := Infinite.exists_subset_card_eq ι (δ ^ 24 + 1)
    have := hbound s
    omega
  have : Fintype ι := Fintype.ofFinite ι
  have triple_sum_card_le : Fintype.card ι ≤ δ ^ 24 := by simpa using hbound Finset.univ
  set x : Fin 10 → cyclotomic_field_class := fun i => aeval η (lam i) with hx
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ P : MvPolynomial (Fin 10) ℤ, aeval η (bind₁ lam P) = aeval x P := fun P => by
    rw [aeval_bind₁]
  have htx : difference_of_lam_evaluations lam η = aeval x discriminant_poly_second_half_variable := by simp [difference_of_lam_evaluations, evaluate_lam_second_half, evaluate_lam_first_half, discriminant_poly_second_half_variable, second_half_variable, first_half_variable, hx]
  have logHeight_nat_bound : ∀ j : ι, ∀ r : ℕ, r ≠ 0 → j.1 (r : cyclotomic_field_class) = 0 := by
    intro j r hr
    obtain ⟨π, hπ⟩ := j.2.1
    have h := hπ.1 (r : adjoin_intermediate_field_strict z η) (by exact_mod_cast hr)
    simpa using h
  obtain ⟨c, hc, cons_le_sum_pairs, norm_inv_two_complex_le_one⟩ := valuation_min_selection_unconditional cyclotomic_field_class ι (fun j => j.1) logHeight_nat_bound x (delta_pow_28 δ)
    (by rw [← htx]; exact ht) (by
      intro j hj
      obtain ⟨π, hπ⟩ := j.2.1
      obtain ⟨i, hi, hgi⟩ := h_total_coeff_degree j.1 π hπ (by rw [htx]; exact hj)
      refine ⟨i, hi, ?_⟩
      rw [AddValuation.map_div, logHeight_nat_bound j _ (Nat.factorial_ne_zero _), sub_zero, homogeneous_form_eval_diophantine_approximation_main_2] at hgi
      exact hgi)
  refine ⟨c, hc.trans (by omega), by rw [homogeneous_form_eval_diophantine_approximation_main_2]; exact cons_le_sum_pairs, ?_⟩
  intro nu π hπ hpos
  obtain ⟨h1, h2⟩ := norm_inv_two_complex_le_one ⟨nu, ⟨π, hπ⟩, hpos⟩
  simp only [homogeneous_form_eval_diophantine_approximation_main_2, htx]
  exact ⟨h1, h2⟩

end elliptic_torsion_conjecture.X.additive_valuation_integer

namespace elliptic_torsion_conjecture.X

theorem matrix_subunitary_factorization_valuation_height_main : span_of_bilinear_pair := additive_valuation_integer.namespace_scoped_main_result

end elliptic_torsion_conjecture.X
