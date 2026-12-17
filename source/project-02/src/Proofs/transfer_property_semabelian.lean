import Proofs.iterated_function_bound
import Proofs.homogeneous_vanishing_sets

namespace abelian_variety_computability

open CategoryTheory AlgebraicGeometry MonObj NumberField Height Module MvPolynomial valuation_height_bounds_3.derivation_height_main
  bounded_height_framework.V.algebraic_independence_bounding

open implies_opaque_from_opaque finite_place_norm_bounds_2 valuations_heights transfer_property_three growth_function_bounds_and_valuation_monotonicity in
theorem transfer_property_four_holds : transfer_property_four := by
  intro model_bounded_2 cut presentation main_result_180 holds_for_zero_special_polynomials_evaluation isometry_equivariance_of_bilinear_form G G' left_kernel_of_one_minus_eps resize invariant_2 g K _ θ A r c hc n' σ e hn' hσ h_sigma_in_s
    W hW range_subset_w w_continuous_on
  obtain ⟨n, ρ, ω, G₁, f, _, _, _, _, _, hρ, span, closed, hΛ, h_condition_5, _, _, hf⟩ :=
    main_presentation_construction model_bounded_2 presentation main_result_180 resize hc
  have hirr := empty_set_implies main_result_180 hρ hΛ hf
  obtain ⟨cyclotomic_field_class, _, _, o, ξ, h_inr_eq_one, gauge_condition, hadj, hξ⟩ := surj_units_and_elements (E := hypothesis_bundle_discriminant_height_main) hρ hirr
  have xi_in_variety : ∀ (q : MvPolynomial (Fin (r + 1)) K) (m : ℕ), q.IsHomogeneous m →
      (aeval ξ q = 0 ↔ ∀ y : Fin (r + 1) → hypothesis_bundle_discriminant_height_main, nonzero_common_zero ρ y → aeval y q = 0) :=
    fun q m hq => homogeneous_vanishing_equivalence hρ hirr h_inr_eq_one hξ hq
  have hgen := evaluation_vector_satisfies_good_point (ω := ω) hρ hΛ h_inr_eq_one gauge_condition hadj xi_in_variety
  have co_intertwining := existence_iff_vanishing hρ hΛ hf
  have h_total_coeff_4 : abelian_function_data σ := fun i => ⟨e, hσ i⟩
  have h_is_pull_family_4 : ∃ i, aeval ξ (σ i) ≠ 0 := by
    by_contra hno
    push_neg at hno
    have h_unique : Set.univ ⊆ W := (main_result_180 K A r c).2 _ W isClosed_univ hW fun P _ => by
      obtain ⟨y, hy⟩ := exists_chart_data hf P
      exact range_subset_w P y hy fun i => (xi_in_variety (σ i) e (hσ i)).1 (hno i) y ((co_intertwining y).1 ⟨P, hy⟩)
    obtain ⟨Y', -, -, hY', -⟩ := w_continuous_on Set.univ h_unique isClosed_univ (univ_is_irreducible A)
    exact hY'.2 (Set.subset_univ _)
  have h_special_poly_eval := holds_for_zero_special_polynomials_evaluation K r (Fin n) ρ hρ ω G₁ span closed cyclotomic_field_class o ξ hgen hΛ (Fin n') σ h_total_coeff_4 h_is_pull_family_4
  have h_trans_degree_bound : ω.transcendence_degree_bound_good_points_derivations cyclotomic_field_class σ := fun L _ _ b x hx h_x_decomposition =>
    trdeg_lower_bound_with_specialization (E := hypothesis_bundle_discriminant_height_main) hρ hirr gauge_condition hξ xi_in_variety σ h_total_coeff_4
      (fun S hS term_buslya h_sum_eq_13 => strict_scaling_increase cut main_result_180 hρ hΛ hf σ hW range_subset_w w_continuous_on S hS term_buslya h_sum_eq_13) L b x hx.2.1 hx.2.2 h_x_decomposition
  have h_isometry_equivariance := isometry_equivariance_of_bilinear_form K r (Fin n) ρ hρ ω G₁ span closed cyclotomic_field_class o ξ hgen hΛ
  have hcard : Fintype.card (Fin n') ≤ G g := by
    rw [Fintype.card_fin]
    exact hn'.trans (left_kernel_of_one_minus_eps.1.lower_tail_sup g).le
  obtain ⟨q, m, q_in_set, hq, h_aeval_eq_q, h⟩ := invariant_2 (G g) K θ r (Fin n) ρ hρ ω G₁ span closed h_condition_5 cyclotomic_field_class o ξ hgen h_isometry_equivariance (Fin n')
    σ e hσ hcard (fun i => monotone_in_L (left_kernel_of_one_minus_eps.1.lower_tail_sup g).le (h_sigma_in_s i)) h_trans_degree_bound h_special_poly_eval
  refine ⟨q, m, monotone_in_L (size_le_iff left_kernel_of_one_minus_eps g) q_in_set, hq, ?_, fun F _ exp_upper_bound P z hz => ?_⟩
  · by_contra hno
    push_neg at hno
    exact h_aeval_eq_q ((xi_in_variety q m hq).2 fun y hy => by obtain ⟨P, hP⟩ := (co_intertwining y).2 hy; exact hno P y hP)
  letI : Algebra K F := (IntermediateField.inclusion exp_upper_bound).toRingHom.toAlgebra
  haveI : IsScalarTower K F hypothesis_bundle_discriminant_height_main := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsAlgClosure F hypothesis_bundle_discriminant_height_main := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := ℚ) F⟩
  rcases h F hypothesis_bundle_discriminant_height_main z (f (.ofMul P)) ((hf P _).2 hz) with ⟨H, hH, hb⟩ | hz'
  · refine .inl ⟨preimage_indices f H, ?_, fun b hb' y hy => ?_⟩
    · exact Infinite.of_injective (β := H) (fun h => ⟨(f.symm h.1).toMul, by simp [mem_preimage_iff_x, h.2]⟩)
        fun h h' e => Subtype.ext (f.symm.injective (by simpa using congrArg (fun x => Additive.ofMul x.1) e))
    · have hPb := hb _ ((mem_preimage_iff_x f H b).1 hb')
      rw [← map_add, ← ofMul_mul] at hPb
      exact (aeval_rep_vanishes_iff ((hf _ _).2 hy) hq).1 (hPb ())
  · rw [omega_vanishing hΛ, mul_zero, add_zero] at hz'
    exact .inr (bound_by_exponential left_kernel_of_one_minus_eps (logHeight_nonneg z) (discriminant_log_bound_iterated_function_inequality F) hz')

end abelian_variety_computability
