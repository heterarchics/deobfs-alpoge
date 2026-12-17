module
public import Proofs.smooth_adelic_approximation

@[expose] public section

noncomputable section
namespace bounded_height_framework.gaussian_theta_transformations.smooth_frame_approximation_height_bounds
open height_discriminant_degree_bounds
open scoped Nat

structure verification_structure_A : Prop where
  gauss_norm : valuation_subring_extension_property_gaussian_theta_transformations
  exact_transcendence_degree_integrality : transcendence_basis_extension_property_gaussian_theta_transformations
  form : scalar_compat_under_base_change
  derivation_ratio_height_bound_holds : derivation_integrality_bound
  cover : bounded_ratios_in_valuation_subring
  span : differential_form_expansion_in_adjoined_basis
  level : main_existence_statement_gaussian_theta_transformations_2
  degree_bound_with_explicit_formula_2 : degree_bound_with_explicit_formula
  field : main_conclusion_statement_gaussian_theta_transformations
  model : morphism_lifting_property
  discriminant : discriminant_bound_with_explicit_error_height_discriminant_degree_bounds
  relations : algebraic_independence_transfer_gaussian_theta_transformations_2

structure main_theorem_structure_entropy_axioms_and_sumset_bounds : Prop where
  formal_smoothness_pullback_lifting : neron_model_factorization
  proper : proper_approximation_property_smooth_frame_approximation_height_bounds_3
  germ_image_set : smooth_approximation_stalk_maps
  option_eval_helper : integrally_closed_subalgebra_conjectures
  polarization_data_result : theorem_chain_one_smooth_frame_approximation_height_bounds
  up : formally_smooth_valuation_extension
  valuation_extension_implies_opaque_prop : smooth_formally_etale_criteria
  chain_from_atTop_convergence : valuation_subring_main_results
  taylor : valuation_power_series_derivations
  commutator_is_torsion : valuation_specialization_derivations
  eight_hyp_imply_extension : eight_hypotheses_imply_smooth_frame_extension
  degree : integrality_norm_valuation_bounds
  down : height_bound_base_change
  auxiliary_polynomial_pair : kahler_differential_covering
  theta : asymptotic_log_counting_bound_with_factorial_correction
  smooth : height_inequality_bounds
  top : height_bound_implies_integral_extension_property

theorem height_bound_with_correction.mono {M₀ : ℕ → ℕ} {C C' : ℕ → ℕ → ℝ} (h : height_bound_with_correction M₀ C)
    (le : ∀ g M, C g M ≤ C' g M) : height_bound_with_correction M₀ C' :=
  fun g => ⟨(h g).1, fun M hM hd τ hτ L _ _ i y hy hζ hr F _ _ ρ hρ m hm hc => by
  obtain ⟨L₁, _, _, a, H⟩ := (h g).2 M hM hd τ hτ L i y hy hζ hr F ρ hρ m hm hc
  refine ⟨L₁, _, ‹_›, a, fun L' K' _ _ _ _ _ b hb => ?_⟩
  obtain ⟨I, h₀, h₁, h₂⟩ := H L' K' b hb
  exact ⟨I, h₀, h₁, h₂.trans (by linarith [le g M])⟩⟩

theorem height_bound_via_transfer_smooth_frame_approximation_height_bounds.mono {C C' : ℕ → ℕ → ℕ → ℕ} (h : height_bound_via_transfer_smooth_frame_approximation_height_bounds C) (le : ∀ g n d, C g n d ≤ C' g n d) :
    height_bound_via_transfer_smooth_frame_approximation_height_bounds C' := fun n K _ A hA S hS m hm => by
  obtain ⟨L₁, _, _, a, H⟩ := h n K A hA S hS m hm
  refine ⟨L₁, _, ‹_›, a, fun L' K' _ _ _ _ _ b hb => ?_⟩
  obtain ⟨I, h₀, h₁, h₂⟩ := H L' K' b hb
  exact ⟨I, h₀, h₁, h₂.trans (add_le_add le_rfl (Nat.cast_le.2 (le _ _ _)))⟩

theorem main_composite_bound (K : verification_structure_A) (S : main_theorem_structure_entropy_axioms_and_sumset_bounds) {M₁ : ℕ → ℕ → ℕ} {C₁ : ℕ → ℕ → ℕ → ℕ → ℕ} (hθ : single_map_equivalence_data.height_bound_property_admissible_structure_main_existence_3 M₁ C₁)
    {L : ℕ → ℕ} {N δ : ℕ → ℕ → ℕ} {b : ℕ → ℕ → ℝ} (hI : level_function_with_bounds L N δ b)
    (hA : ∀ (g M : ℕ) (hM : 0 < M), L g ∣ M → algebraic_element_in_base_field_gaussian_theta_transformations_2 g M hM) {C₂ : ℕ → ℕ → ℕ}
    (hC : ∀ g M, Real.log (N g M * (δ g M)! ^ (6 * g) : ℕ) - Real.log ((2 * Real.pi) ^ g * √(b g M)) ≤ C₂ g M)
    {C : ℕ → ℕ → ℕ → ℕ} (le : ∀ g n d, degree_bound_formula_smooth_frame_approximation_height_bounds M₁ (fun g => L g * L g) C₁ C₂ g n d ≤ C g n d) :
    model_conductor_agreement ∧ height_bound_via_transfer_smooth_frame_approximation_height_bounds C ∧ existence_of_integral_extension_with_property C :=
  have polarization_data_result := S.polarization_data_result S.formal_smoothness_pullback_lifting S.proper S.germ_image_set S.option_eval_helper
  have smooth := S.smooth S.down (S.auxiliary_polynomial_pair K.cover K.span K.level K.field K.model S.down) K.degree_bound_with_explicit_formula_2 K.field
    K.model K.discriminant K.relations _ _ _ _ hθ ((S.theta (S.eight_hyp_imply_extension K.gauss_norm K.exact_transcendence_degree_integrality K.form S.valuation_extension_implies_opaque_prop S.up
      (S.chain_from_atTop_convergence K.gauss_norm S.valuation_extension_implies_opaque_prop) (S.commutator_is_torsion K.derivation_ratio_height_bound_holds (S.taylor S.valuation_extension_implies_opaque_prop))) S.degree S.down L L N δ b hI
        (fun g => (hI g).1) hA).mono hC)
  ⟨polarization_data_result, smooth.mono le, S.top polarization_data_result _ (smooth.mono le)⟩

end bounded_height_framework.gaussian_theta_transformations.smooth_frame_approximation_height_bounds
