import Proofs.ideal_containment_growth
import Proofs.theta_evaluation_bounds
import Proofs.theta_transformations_implication
import Proofs.semilinear_poly_map
import Proofs.abelian_surface_height_bound
import Proofs.tensor_lift_injectivity
import Proofs.embedding_degree_scaling
import Proofs.height_lower_bound_lifts
import Proofs.local_height_bounds
import Proofs.ramification_fundamental_identity_2
import Proofs.modular_inverse_coprime
import Proofs.gaussian_theta_galois_equivariance

namespace bounded_height_framework_2.gaussian_theta_transformations

open matrix_quadratic_forms_2

theorem reduced_implies_main_existence (hP : reduced_existence_statement) : main_existence_statement_gaussian_theta_transformations_4 := by
  intro g
  obtain ⟨M₁, hM₁, h₁⟩ := uniform_M0_existence g
  obtain ⟨M₂, hM₂, h₂⟩ := hP g
  refine ⟨M₁ * M₂ * conductivity_threshold g,
    Nat.mul_pos (Nat.mul_pos hM₁ hM₂) (genus_is_positive g), fun M hM hd => ?_⟩
  obtain ⟨δ, b₀, hb₀, ideal_restriction_norm_bound, total_coeff_degree, hsep⟩ :=
    h₁ M hM ((Dvd.intro (M₂ * conductivity_threshold g) (by ring)).trans hd)
  obtain ⟨N₁, hN₁, hpres⟩ := h₂ M hM ((Dvd.intro_left M₁ (by ring) :
    M₂ ∣ M₁ * M₂) |>.trans ((Dvd.intro (conductivity_threshold g) rfl).trans hd))
  exact ⟨N₁, δ, b₀, hN₁, hb₀, hpres, ideal_restriction_norm_bound,
    auxiliary_growth_implies_range_membership hM ((Dvd.intro_left _ rfl).trans hd), total_coeff_degree, hsep⟩

theorem height_lower_bound_lifting_unconditional : height_lower_bound_lifting :=
  height_lower_bound_from_lifting_and_scaling height_lower_bound_main_result_gaussian_theta_transformations main_result_gaussian_theta_transformations_25
    embedding_sum_scaling_holds
    (height_bound_under_morphism_from_scaling local_factor_scaling_theorem height_one_spectrum_fundamental_identity_gaussian_theta_transformations)

theorem property_P_and_T_implies_S (hP : reduced_existence_statement)
    (hT : prime_ideal_condition) : log_height_bound_conjecture_gaussian_theta_transformations :=
  main_implication_chain_gaussian_theta_transformations_7 (reduced_implies_main_existence hP) (prime_ideal_implies_algebraic_element hT)
    height_lower_bound_lifting_unconditional


open MvPolynomial IsDedekindDomain NumberField MeasureTheory Module in
theorem long_hypothesis_chain_implies_S (hIn : main_existence_statement_gaussian_theta_transformations_4) (nonvanishing_period : nonvanishing_of_period_matrix_gaussian_theta_transformations_2)
    (h_mult_jacobian : multiplicativity_of) (subharmonic_implication : holomorphic_division_lemma_gaussian_theta_transformations)
    (h_meromorphic_periodic : meromorphic_representation_with_periodicity_gaussian_theta_transformations_2) (analytic_chain_constant : analytic_chain_to_constant)
    (transcendence_main : algebraic_chain_to_proportionality) (hGE : valuation_subring_extension_property_gaussian_theta_transformations) (h_intro_var_62 : transcendence_basis_extension_property_gaussian_theta_transformations)
    (h_val_bound_13 : kahler_differential_integrality_bound) (h_prop_4 : height_compatibility_under_extension_gaussian_theta_transformations_2)
    (scalar_prop : scalar_compat_under_base_change) (chain_finite : base_change_chain_to_finite_place) (const_fn_bound : local_height_lower_bound_via_extension)
    (jacobian_det_bound : constant_function_bound) (main_result_ref : kernel_determines_evaluation) (h_log_inequality : log_inequality_from_height_bound)
    (h_intro_19 : height_bound_conjecture_gaussian_theta_transformations_2) (h_regularization : base_change_lift_of_conditions) (l_le_l_plus_kq : log_height_scaling_frame_height_scaling)
    (hAlg : ∀ (g M : ℕ) (hM : 0 < M), conductivity_threshold g ∣ M → algebraic_element_in_base_field_gaussian_theta_transformations_2 g M hM)
    (hBC : height_lower_bound_lifting) : log_height_bound_conjecture_gaussian_theta_transformations := by
  intro g
  obtain ⟨M₁, hM₁, h₁⟩ := height_bound_with_primitive_root_gaussian_theta_transformations_2 hIn nonvanishing_period h_mult_jacobian (analytic_chain_constant subharmonic_implication h_meromorphic_periodic) transcendence_main hGE h_intro_var_62
    h_val_bound_13 h_prop_4 scalar_prop chain_finite const_fn_bound jacobian_det_bound main_result_ref h_log_inequality g
  refine ⟨M₁ * conductivity_threshold g, Nat.mul_pos hM₁ (genus_is_positive g), fun M hM h_extra_80 d => ?_⟩
  have hdvd : M₁ ∣ M := (dvd_mul_right _ _).trans h_extra_80
  have hrel : conductivity_threshold g ∣ M := (dvd_mul_left _ _).trans h_extra_80
  obtain ⟨N, b, N₁, hN, hb, h_remainder_31, hloc⟩ := h₁ M hM hdvd
  refine ⟨d * (Real.log N - Real.log b), fun τ hτ L _ _ i y hd hy hζ h_ih_result_6 F _ _ ρ hρ m hm => ?_⟩
  obtain ⟨L₁, _, _, _, i₁, hi₁, -, cubic_diophantine_bound_for_helper_fn⟩ := h_remainder_31 τ hτ L i y hy hζ h_ih_result_6
  have hclosed : ∀ k : intermediate_field_from_ratio hM ρ, IsAlgebraic L k →
      k ∈ Set.range (algebraMap L (intermediate_field_from_ratio hM ρ)) :=
    hAlg g M hM hrel τ hτ L i y hy h_ih_result_6 hζ F ρ hρ
  obtain ⟨F₁, _, _, ρ₁, φ, h_psi_prop_3, h_comp_condition, hcomp⟩ := h_regularization g M hM τ L i L₁ i₁ F ρ hτ hi₁ hρ h_ih_result_6 hclosed
  obtain ⟨m', hm', hle⟩ := hBC g L L₁ (intermediate_field_from_ratio hM ρ) (intermediate_field_from_ratio hM ρ₁) φ hcomp
    (fun x hx => hclosed x hx.isAlgebraic) m hm
  have hy₁ : proportional_to_embedding i₁ (theta_series_zero_linear_term M τ) (algebraMap L L₁ ∘ y) := by
    obtain ⟨κ, hκ⟩ := hy
    refine ⟨κ, ?_⟩
    rw [hκ, ← hi₁]
    rfl
  have hζ₁ : ∃ ζ : L₁, IsPrimitiveRoot ζ (M ^ 2) := by
    obtain ⟨ζ, hζ⟩ := hζ
    exact ⟨algebraMap L L₁ ζ, hζ.map_of_injective (algebraMap L L₁).injective⟩
  obtain ⟨hy0, a, ha, hfin, gauss_theta_result⟩ :=
    hloc τ hτ L₁ i₁ _ hy₁ hζ₁ h_comp_condition F₁ ρ₁ h_psi_prop_3 (cubic_diophantine_bound_for_helper_fn F₁ ρ₁ h_psi_prop_3) m' hm'
  have key := h_intro_19 g L₁ _ m' (derivation_rank_kernel_structure g M) _ a N b hy0 ha hN hb hfin gauss_theta_result
  rw [l_le_l_plus_kq L L₁ _ y] at key
  have hn : (0 : ℝ) < Module.finrank L L₁ := Nat.cast_pos.mpr Module.finrank_pos
  have h_aux_3 : (Module.finrank ℚ L₁ : ℝ) = d * Module.finrank L L₁ := by
    rw [← hd, ← Module.finrank_mul_finrank ℚ L L₁]
    push_cast
    ring
  apply erreal_mul_le_cancel hn
  refine hle.trans (key.trans (le_of_eq ?_))
  congr 1
  rw [h_aux_3]
  ring

theorem reduced_hypotheses_implies_S (hIn : main_existence_statement_gaussian_theta_transformations_4)
    (hAlg : ∀ (g M : ℕ) (hM : 0 < M), conductivity_threshold g ∣ M → algebraic_element_in_base_field_gaussian_theta_transformations_2 g M hM)
    (hBC : height_lower_bound_lifting) : log_height_bound_conjecture_gaussian_theta_transformations :=
  long_hypothesis_chain_implies_S hIn nonvanishing_of_period_matrix_gaussian_theta_transformations_3 multiplicativity_of_twisted_jacobian_determinant
    holomorphic_division_lemma_result_gaussian_theta_transformations meromorphic_representation_with_periodicity_gaussian_theta_transformations_3
    analytic_chain_implies_constant main_result_transcendence_omega
    valuation_subring_extension_property_holds transcendence_basis_extension_main_gaussian_theta_transformations
    (derives_gaussian_theta_transformations_2 main_derivation_extension_result strong_derivation_ext_implies_weak_gaussian_theta_transformations_3
      derivation_extension_implies_main valuation_contradiction_for_unit_root_gaussian_theta_transformations_2
      contradiction_implies_uniqueness_instance discrete_valuation_preserved_by_intermediate_extension_gaussian_theta_transformations_3
      valuation_uniqueness_instance tower_from_dvr_propagation_result
      valuation_uniqueness_implies_norm_membership main_result_gaussian_theta_transformations_13 valuation_separation_property_theorem
      derivation_bound_implies_kahler_bound_gaussian_theta_transformations_3)
    height_compatibility_under_extension_gaussian_theta_transformations_3 scalar_proportionality_preserved_under_base_change base_change_chain_to_finite_place_holds
    base_result constant_twisted_jacobian_determinant_bound main_result_33
    log_inequality_from_height_bound_proof height_bound_main_theorem_gaussian_theta_transformations main_result_111
    log_height_scales_by_finrank_assertion hAlg hBC

theorem property_P_and_AC_implies_S (hP : reduced_existence_statement)
    (hAC : modular_inverse_implies_coprime_gaussian_theta_transformations_2) : log_height_bound_conjecture_gaussian_theta_transformations :=
  reduced_hypotheses_implies_S (reduced_implies_main_existence hP)
    (fun g M hM hd => hAC g M hM (auxiliary_growth_implies_range_membership hM hd)) height_lower_bound_lifting_unconditional

end bounded_height_framework_2.gaussian_theta_transformations
