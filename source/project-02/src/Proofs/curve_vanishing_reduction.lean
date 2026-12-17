import Proofs.jacobian_chart_compatibility
import Proofs.power_series_alg_equiv
import Proofs.chain_complex_exactness
import Proofs.laurent_series_coefficients
import Proofs.truncation_coefficient_update

noncomputable section

open scoped LaurentSeries
open HahnSeries (single)

namespace bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.coefficient_bundle

open complex_exactness_coefficient_transfer algebra_equiv_truncation_coefficients

variable {R : Type} [CommRing R] {g : ℕ}

private theorem small_natural_is_unit (h_j_bound_5 : IsUnit (small g : R)) {k : ℕ} (transition_matrix_existence : 0 < k)
    (hk : k ≤ (4 * g + 2) ^ 4) : IsUnit (k : R) := by
  obtain ⟨c, hc⟩ := Nat.dvd_factorial transition_matrix_existence hk
  have h2 : (small g : R) = k * c := by
    unfold small
    rw [hc]
    push_cast
    ring
  exact isUnit_of_mul_isUnit_left (h2 ▸ h_j_bound_5)

private theorem top_degree_bound {C : step_function_structure_matrix_step_filtration_foundations R g} (hg : 0 < g) (hC : C.good_hypotheses) : C.top < 2 * g := by
  unfold step_function_structure_matrix_step_filtration_foundations.top
  rw [Finset.sup_lt_iff (by simp; omega)]
  intro i hi
  exact (hC.range i hi).2

private theorem relation_transitivity_jacobian_chart_compatibility_lifting (hS : main_structure_prop) {C D E : step_function_structure_matrix_step_filtration_foundations R g} {Φ Ψ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (h1 : C.matroid_isomorphism D 1 Φ)
    (h2 : D.matroid_isomorphism E 1 Ψ) : C.matroid_isomorphism E 1 (Φ.trans Ψ) := by
  refine ⟨?_, ?_⟩
  · simpa using (((hS.jacobian_groupoid_props R).2 1).2 Φ h1.1).2.1 1 Ψ h2.1
  · rw [← h2.2, ← h1.2, Subalgebra.map_map]
    rfl

private theorem single_neg_k_is_order_k (k : ℕ) : leading_term_at_k k (single (-(k : ℤ)) (1 : R)) := by
  refine ⟨by simp, fun n hn => ?_⟩
  rw [HahnSeries.coeff_single_of_ne hn.ne]

private theorem curve_reduction_with_vanishing (hS : main_structure_prop) (hL : unique_lift_property) {C : step_function_structure_matrix_step_filtration_foundations R g} (hg : 0 < g)
    (h_j_bound_5 : IsUnit (small g : R)) (hC : C.good_hypotheses) (hE : C.global_zeta_properties) (n : ℕ) (hn : 1 ≤ n) :
    ∃ b C', C.transition_condition C.cardinality_delta_norm_bounds b C' ∧ C'.global_zeta_properties ∧
      ∀ h : Fin (2 * g), h.1 ∉ C.cardinality_delta_norm_bounds → 2 * g - h.1 < n → C'.denominator_2 h.1 = 0 := by
  induction n, hn using Nat.le_induction with
  | base =>
    obtain ⟨C', hC'⟩ := existence_of_decomposition_C_prime hS hg h_j_bound_5 hC hE 0 (fun _ _ => rfl)
    obtain ⟨Φ, hΦ, -⟩ := hC'.2.2.2
    exact ⟨0, C', hC', exactness_transfers_between_complexes hS hC hE hC'.2.1 hC'.2.2.1 hΦ, fun h _ hh => by omega⟩
  | succ n hn ih =>
    obtain ⟨b, D, hSt, hDE, hz⟩ := ih
    by_cases hn2 : 2 * g < n
    · exact ⟨b, D, hSt, hDE, fun h hh hlt => hz h hh (by omega)⟩
    have h_etale_chart_2 := hSt.2.1
    have h_valuation_bound_4 := hSt.2.2.1
    obtain ⟨Φ, hΦ, -⟩ := hSt.2.2.2
    have local_cont_diff_congruence_2 : D.f (2 * g) = single (-(2 * g : ℕ) : ℤ) 1 := ((hL R g C hg h_j_bound_5 hC).1 _ _ _ hSt).1
    have galois_stab_snd : D.top = C.top := by unfold step_function_structure_matrix_step_filtration_foundations.top; rw [h_valuation_bound_4]
    have htop := top_degree_bound hg hC
    have left_kernel_of_one_minus_eps : IsUnit ((D.top + n : ℕ) : R) := by
      refine small_natural_is_unit h_j_bound_5 (by omega) ?_
      have h1 : 4 * g + 2 ≤ (4 * g + 2) ^ 4 := Nat.le_self_pow (by norm_num) _
      omega
    have h2g : IsUnit ((2 * g : ℕ) : R) := by
      refine small_natural_is_unit h_j_bound_5 (by omega) ?_
      have h1 : 4 * g + 2 ≤ (4 * g + 2) ^ 4 := Nat.le_self_pow (by norm_num) _
      omega
    let β : Fin (2 * g) → R := fun h =>
      if 2 * g - h.1 = n ∧ h.1 ∉ C.cardinality_delta_norm_bounds then ↑left_kernel_of_one_minus_eps.unit⁻¹ * ((2 * g : ℕ) * D.denominator_2 h.1) else 0
    have h_cov_fourth : ∀ h : Fin (2 * g), h.1 ∈ D.cardinality_delta_norm_bounds → β h = 0 := fun h hh => by
      simp only [β, h_valuation_bound_4 ▸ hh, not_true_eq_false, and_false, ite_false]
    obtain ⟨D', h_decomposition_exists⟩ := existence_of_decomposition_C_prime hS hg h_j_bound_5 h_etale_chart_2 hDE β h_cov_fourth
    obtain ⟨Ψ, hΨ, -⟩ := h_decomposition_exists.2.2.2
    have h_matroid_iso_2 : C.matroid_isomorphism D' 1 (Φ.trans Ψ) := relation_transitivity_jacobian_chart_compatibility_lifting hS hΦ hΨ
    have d_prime_le : D'.f (2 * g) = single (-(2 * g : ℕ) : ℤ) 1 :=
      ((hL R g D hg h_j_bound_5 h_etale_chart_2).1 _ _ _ h_decomposition_exists).1
    have cardinality_delta_eq_2 : D'.cardinality_delta_norm_bounds = C.cardinality_delta_norm_bounds := h_decomposition_exists.2.2.1.trans h_valuation_bound_4
    obtain ⟨b', hb', -⟩ := (hL R g C hg h_j_bound_5 hC).2 D' (Φ.trans Ψ) h_decomposition_exists.2.1 h_matroid_iso_2 d_prime_le
    refine ⟨b', D', cardinality_delta_eq_2 ▸ hb', exactness_transfers_between_complexes hS hC hE h_decomposition_exists.2.1 cardinality_delta_eq_2 h_matroid_iso_2, fun h hh hlt => ?_⟩
    have h_not_in_bounds : h.1 ∉ D.cardinality_delta_norm_bounds := h_valuation_bound_4 ▸ hh
    have key := diagonal_update_coefficient_relation hS hg h_j_bound_5 h_etale_chart_2 hDE local_cont_diff_congruence_2 n hn β (fun h' hlt' => by
      simp only [β]; rw [ite_eq_right_iff]; intro hc; omega) h_decomposition_exists h h_not_in_bounds
    rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt | heq
    · rw [key.1 hlt]; exact hz h hh hlt
    · have degree_formula_local_embedding_approximation := key.2 heq
      simp only [β, heq, hh, not_false_eq_true, and_self, ite_true] at degree_formula_local_embedding_approximation
      rw [← mul_assoc, ← mul_assoc, IsUnit.mul_val_inv, one_mul, sub_self] at degree_formula_local_embedding_approximation
      exact (h2g.mul_right_eq_zero).mp degree_formula_local_embedding_approximation

theorem vanishing_power_ideal_membership_result : cond_a_implies_b_f := by
  intro hS hL R _ g C hg h_j_bound_5 hC hE
  refine ⟨laurent_series_derivative_product_coefficients.is_unit_laurent_series_derivative_product_coefficients hg h_j_bound_5 hC hE, ?_, ?_⟩
  · obtain ⟨b, C', hSt, h_k_exists, hz⟩ := curve_reduction_with_vanishing hS hL hg h_j_bound_5 hC hE (2 * g + 1) (by omega)
    have hg' := hSt.2.2.1
    refine ⟨b, C', ⟨hSt, ⟨((hL R g C hg h_j_bound_5 hC).1 _ _ _ hSt).1, fun h hh hng => ?_⟩,
      laurent_series_derivative_product_coefficients.is_unit_laurent_series_derivative_product_coefficients hg h_j_bound_5 hSt.2.1 h_k_exists⟩, h_k_exists⟩
    exact hz ⟨h, hh⟩ (hg' ▸ hng) (by simp only; omega)
  · intro C' Φ hN hC' hN' hr_intro poly_eval_hypothesis
    obtain ⟨b, hSt, chosen_prop⟩ := (hL R g C hg h_j_bound_5 hC).2 C' Φ hC' poly_eval_hypothesis hN'.1
    rw [hr_intro] at hSt
    have h_c_ne_top : C'.top = C.top := by unfold step_function_structure_matrix_step_filtration_foundations.top; rw [hr_intro]
    have htop := top_degree_bound hg hC
    have corollary_Q : ∀ n : ℕ, ∀ h : Fin (2 * g), 2 * g - h.1 < n → b h = 0 := by
      intro n
      induction n with
      | zero => intro h hlt; omega
      | succ n ih =>
        intro h hlt
        rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt | heq
        · exact ih h hlt
        by_cases sieve_nonzero_cond : h.1 ∈ C.cardinality_delta_norm_bounds
        · exact hSt.1 h sieve_nonzero_cond
        have hn : 1 ≤ n := by omega
        have degree_formula_local_embedding_approximation := (diagonal_update_coefficient_relation hS hg h_j_bound_5 hC hE hN.1 n hn b ih hSt h sieve_nonzero_cond).2 heq
        have e1 : C.denominator_2 h.1 = 0 := hN.2 h.1 h.2 sieve_nonzero_cond
        have e2 : C'.denominator_2 h.1 = 0 := hN'.2 h.1 h.2 (hr_intro ▸ sieve_nonzero_cond)
        rw [e1, e2, mul_zero, zero_sub, eq_comm, neg_eq_zero] at degree_formula_local_embedding_approximation
        have left_kernel_of_one_minus_eps : IsUnit ((C.top + n : ℕ) : R) := by
          refine small_natural_is_unit h_j_bound_5 (by omega) ?_
          have h1 : 4 * g + 2 ≤ (4 * g + 2) ^ 4 := Nat.le_self_pow (by norm_num) _
          omega
        exact (left_kernel_of_one_minus_eps.mul_right_eq_zero).mp degree_formula_local_embedding_approximation
    have hb : b = 0 := funext fun h => corollary_Q (2 * g + 1) h (by omega)
    have bilinear_form_neg_left : C.snd_via_image b = single (-(2 * g : ℕ) : ℤ) 1 := by
      simp [step_function_structure_matrix_step_filtration_foundations.snd_via_image, hb, hN.1]
    have h2g : IsUnit ((2 * g : ℕ) : R) := by
      refine small_natural_is_unit h_j_bound_5 (by omega) ?_
      have h1 : 4 * g + 2 ≤ (4 * g + 2) ^ 4 := Nat.le_self_pow (by norm_num) _
      omega
    have hΦ : Φ = AlgEquiv.refl := (hS.root R (2 * g) _ (by omega) h2g (single_neg_k_is_order_k _)).unique
      ⟨poly_eval_hypothesis.1, bilinear_form_neg_left ▸ chosen_prop⟩ ⟨(hS.jacobian_groupoid_props R).1, rfl⟩
    have mv_poly_bounded : C'.ring = C.ring := by
      rw [← poly_eval_hypothesis.2, hΦ]
      exact Subalgebra.map_id C.ring
    exact ⟨(hS.ring_span_char R g C hC).2.2.1 C' hC' hr_intro mv_poly_bounded, hΦ⟩

end bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.coefficient_bundle
