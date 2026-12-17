import Mathlib
import Proofs.monomial_basis_span
import Proofs.coverable_bound_monotonicity
import Proofs.covering_bound_halfplane

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace abc_analytic_foundation.H.polynomial_vanishing_cardinality_bound

open Metric Finset

noncomputable section

variable {n : ℕ}

theorem card_bound_256 (substitution_preserves_property : ℕ) : Fintype.card (size_m_subsets substitution_preserves_property) ≤ 2 ^ 8 :=
  (Fintype.card_subtype_le _).trans (by simp [Fintype.card_finset])

theorem card_bound_antidiagonal (J : Finset (Fin 8)) (d : ℕ) :
    Fintype.card (supported_antidiagonal_subtype J d) ≤ (Finset.Nat.antidiagonalTuple 8 d).card := by
  rw [Fintype.card_coe]
  exact Finset.card_le_card (Finset.filter_subset _ _)

theorem log_one_over_eta_bound (T η : ℝ) (hT : 2 ≤ T) (hη : 0 < η) (eta_bound : η ≤ 1 / 4) :
    0 ≤ Real.log (1 / η) ∧ Real.log (1 / η) ≤ Real.log (T / η) ^ 2 := by
  have z_sub_x_ne_zero : 8 ≤ T / η := by
    rw [le_div_iff₀ hη]; nlinarith
  have complexification_tensor_lift_2 : 1 ≤ Real.log (T / η) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9
    linarith
  have h0 : 0 ≤ Real.log (1 / η) := Real.log_nonneg (by rw [le_div_iff₀ hη]; linarith)
  have h1 : Real.log (1 / η) ≤ Real.log (T / η) :=
    Real.log_le_log (by positivity) (div_le_div_of_nonneg_right (by linarith) hη.le)
  exact ⟨h0, by nlinarith⟩

open scoped Classical in
theorem exp_linear_map (P : analytic_data_structure n) (S₀ : Finset (Fin n)) (hI : Indep P S₀) (E d : ℕ) :
    ∃ integral_valuation_lift : ℝ, 0 ≤ integral_valuation_lift ∧ ∀ (substitution_preserves_property : ℕ) (Q : size_m_subsets substitution_preserves_property → (Fin 8 → ℕ) → MvPolynomial S₀ ℂ),
      (∀ J' α s, (Q J' α).degreeOf s ≤ E) → (∀ J' : size_m_subsets substitution_preserves_property, ∃ α ∈ supported_antidiagonal_tuple J'.1 d, Q J' α ≠ 0) →
      ∀ (symmetric_positive_definite_imaginary : Finset ℂ) (T r η : ℝ), (symmetric_positive_definite_imaginary : Set ℂ) ⊆ R → 2 ≤ T → 0 < r → r ≤ 1 / 4 → 0 < η →
      η ≤ 1 / 4 → ((∀ s ∈ S₀, P.e s = 0) ∨ ∀ u ∈ symmetric_positive_definite_imaginary, u.im ≤ T) →
      ∃ (m : ℕ) (W : Fin m → Set ℂ), (m : ℝ) ≤ integral_valuation_lift * r⁻¹ ^ 2 * Real.log (T / η) ^ 2 ∧
        (∀ u ∈ symmetric_positive_definite_imaginary, ∃ j, u ∈ W j) ∧
        ∀ j, combinatorial_data_structure (box_theta_transform P d Q) r η (W j ∩ symmetric_positive_definite_imaginary) ∨ ((symmetric_positive_definite_imaginary.filter (fun u => u ∈ W j)).card : ℝ) ≤ 3 := by
  obtain ⟨C0, valuation_compat_3⟩ := abc_analytic_foundation.A.covering_bound_linear_combination_abc_approximation_bounds_3 (number_field_data S₀ E) (monomial_basis_function P S₀ E)
    (Finset.Nat.antidiagonalTuple 8 d).card (2 ^ 8) (monomial_basis_differentiable P S₀ E)
  obtain ⟨C1, spectrum_map_comp_4⟩ := abc_analytic_foundation.A.covering_bound_halfplane_intersection_abc_approximation_bounds_3 (number_field_data S₀ E) (n * E) (monomial_basis_function P S₀ E)
    (Finset.Nat.antidiagonalTuple 8 d).card (2 ^ 8) (monomial_basis_differentiable P S₀ E)
  refine ⟨max C0 0 + max C1 0, by positivity, ?_⟩
  intro substitution_preserves_property Q total_coeff_degree kernel_nonzero symmetric_positive_definite_imaginary T r η pure_shimura_hypothesis hT hr hr' hη eta_bound p_j_eq_two_false
  have hp := card_bound_256 substitution_preserves_property
  have hm : ∀ J' : size_m_subsets substitution_preserves_property, Fintype.card (supported_antidiagonal_subtype J'.1 d) ≤ (Finset.Nat.antidiagonalTuple 8 d).card :=
    fun J' => card_bound_antidiagonal J'.1 d
  obtain ⟨l_pos, hL⟩ := log_one_over_eta_bound T η hT hη eta_bound
  have hA : 0 ≤ r⁻¹ ^ 2 := by positivity
  have omega1_relation : C0 ≤ max C0 0 := le_max_left _ _
  have hM1 : C1 ≤ max C1 0 := le_max_left _ _
  have h_max_pos : 0 ≤ max C0 0 := le_max_right _ _
  have h_m_ge_one : 0 ≤ max C1 0 := le_max_right _ _
  have hL2 : 0 ≤ Real.log (T / η) ^ 2 := by positivity
  rcases p_j_eq_two_false with h0 | ideal_restriction_norm_bound
  ·
    let bound_card_product_function_space : (J' : size_m_subsets substitution_preserves_property) → ℂ → supported_antidiagonal_subtype J'.1 d → ℂ :=
      fun J' q α => MvPolynomial.eval (fun s : S₀ => P.φ s q) (Q J' α.1)
    have hct : ∀ J' u, box_theta_transform P d Q J' u = bound_card_product_function_space J' (e_anticommutation u) := by
      intro J' u
      funext α
      have hf : (fun s : S₀ => P.β u s) = (fun s : S₀ => P.φ s (e_anticommutation u)) := by
        funext s
        simp [analytic_data_structure.β, h0 s.1 s.2]
      simp only [box_theta_transform, bound_card_product_function_space, hf]
    choose w hw using fun (J' : size_m_subsets substitution_preserves_property) (α : supported_antidiagonal_subtype J'.1 d) => mv_poly_linear_combination_of_basis P S₀ E (Q J' α.1) (total_coeff_degree J' α.1)
    have hnz : ∀ J' : size_m_subsets substitution_preserves_property, ∃ α, ∃ q ∈ ball (0 : ℂ) 1, bound_card_product_function_space J' q α ≠ 0 := by
      intro J'
      obtain ⟨α, hα, hQ⟩ := kernel_nonzero J'
      obtain ⟨u, hu, ratio_le_sum_cross⟩ := independent_polynomial_nonvanishing P S₀ hI _ hQ
      refine ⟨⟨α, hα⟩, e_anticommutation u, transform_maps_to_unit_ball hu, ?_⟩
      have := congrFun (hct J' u) ⟨α, hα⟩
      rw [← this]
      exact ratio_le_sum_cross
    obtain ⟨m, W, hmN, hcov, hW⟩ := valuation_compat_3 (size_m_subsets substitution_preserves_property) (fun J' => supported_antidiagonal_subtype J'.1 d) bound_card_product_function_space w r η hp hm
      (fun J' α q _ => hw J' α q) hnz hr hr' hη eta_bound
    refine ⟨m, fun j => e_anticommutation ⁻¹' W j, ?_, ?_, ?_⟩
    · calc (m : ℝ) ≤ C0 * r⁻¹ ^ 2 * Real.log (1 / η) := hmN
        _ ≤ max C0 0 * r⁻¹ ^ 2 * Real.log (1 / η) := by gcongr
        _ ≤ max C0 0 * r⁻¹ ^ 2 * Real.log (T / η) ^ 2 := by gcongr
        _ ≤ (max C0 0 + max C1 0) * r⁻¹ ^ 2 * Real.log (T / η) ^ 2 := by gcongr; linarith
    · intro u hu
      obtain ⟨j, hj⟩ := Set.mem_iUnion.1 (hcov (mobius_in_closed_ball_quarter (pure_shimura_hypothesis hu)))
      exact ⟨j, hj⟩
    · intro j
      rcases hW j with hc | hs
      · left
        obtain ⟨t, ch, h1, h2, h3, h4, h5⟩ := hc
        refine ⟨t ∘ e_anticommutation, ch, fun u hu => h1 _ hu.1, h2, h3, h4, fun u hu a => ?_⟩
        obtain ⟨l, hl⟩ := h5 _ hu.1 a
        refine ⟨l, ?_⟩
        rw [hct a u]
        exact hl
      · right
        have : (symmetric_positive_definite_imaginary.filter (fun u => u ∈ e_anticommutation ⁻¹' W j)).card ≤ 3 := by
          apply equal_mobius_image_card_le_three
          · intro u hu
            exact pure_shimura_hypothesis (Finset.mem_filter.1 hu).1
          · intro u hu v ratio_le_sum_cross
            exact hs (Finset.mem_filter.1 hu).2 (Finset.mem_filter.1 ratio_le_sum_cross).2
        exact_mod_cast this
  ·
    choose w hw using fun (J' : size_m_subsets substitution_preserves_property) (α : supported_antidiagonal_subtype J'.1 d) => beta_mv_poly_evaluation_expansion P S₀ E (Q J' α.1) (total_coeff_degree J' α.1)
    have hnz : ∀ J' : size_m_subsets substitution_preserves_property, ∃ α, ∃ u ∈ upper_half_plane_abc_analytic_foundation, box_theta_transform P d Q J' u α ≠ 0 := by
      intro J'
      obtain ⟨α, hα, hQ⟩ := kernel_nonzero J'
      obtain ⟨u, hu, ratio_le_sum_cross⟩ := independent_polynomial_nonvanishing P S₀ hI _ hQ
      exact ⟨⟨α, hα⟩, u, hu, ratio_le_sum_cross⟩
    obtain ⟨m, W, hmN, hcov, hW⟩ := spectrum_map_comp_4 (size_m_subsets substitution_preserves_property) (fun J' => supported_antidiagonal_subtype J'.1 d) (box_theta_transform P d Q) w r η T hp hm
      (fun J' α u _ => hw J' α u) hnz hr hr' hη eta_bound hT
    refine ⟨m, W, ?_, ?_, ?_⟩
    · calc (m : ℝ) ≤ C1 * r⁻¹ ^ 2 * Real.log (T / η) ^ 2 := hmN
        _ ≤ max C1 0 * r⁻¹ ^ 2 * Real.log (T / η) ^ 2 := by gcongr
        _ ≤ (max C0 0 + max C1 0) * r⁻¹ ^ 2 * Real.log (T / η) ^ 2 := by gcongr; linarith
    · intro u hu
      exact Set.mem_iUnion.1 (hcov ⟨pure_shimura_hypothesis hu, ideal_restriction_norm_bound u hu⟩)
    · intro j
      rcases hW j with hc | hs
      · left
        exact abc_analytic_foundation.A.approx_char_monotone_in_parameters (size_m_subsets substitution_preserves_property) _ (box_theta_transform P d Q) r r η η (W j) (W j ∩ symmetric_positive_definite_imaginary) le_rfl le_rfl
          Set.inter_subset_left hc
      · right
        have : (symmetric_positive_definite_imaginary.filter (fun u => u ∈ W j)).card ≤ 1 :=
          Finset.card_le_one.2 (fun a ha b hb =>
            hs (Finset.mem_filter.1 ha).2 (Finset.mem_filter.1 hb).2)
        have h' : ((symmetric_positive_definite_imaginary.filter (fun u => u ∈ W j)).card : ℝ) ≤ 1 := by exact_mod_cast this
        linarith

end

end abc_analytic_foundation.H.polynomial_vanishing_cardinality_bound
