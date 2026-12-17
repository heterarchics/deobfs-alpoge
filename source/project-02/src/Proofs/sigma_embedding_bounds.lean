import Proofs.norm_bound_approximation
import Proofs.valuation_approximation_property

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.extended_scheme_cofinal_bounds

open Module reduced_basis_valuation IntermediateField main_theorems_and_valuation_conditions
open scoped NNReal Classical Matrix

set_option linter.unusedVariables false

section hypothesis_bundle_cocycle_weight_difference

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {ρ r : ℕ} {t : Ω}

structure continuous_automorphism_extension (E : Ext Ω F ρ r) (N : finite_intermediate_fields L t) (j : (Ω ≃ₐ[N.1] Ω) → FieldIsomorphism Ω F F) : Prop where
  base : ∀ γ c, (j γ).τ c = γ c
  fixed : ∀ γ, E.frame_branch_basis_condition L t (j γ)
  one : ∀ f, (j 1).σ f = f
  cont : ∀ f, ∃ N' : finite_intermediate_fields L t, ∀ γ γ', (∀ a ∈ N'.1, γ a = γ' a) → (j γ).σ f = (j γ').σ f

variable (L Ω) in
def almost_every_def {ι : Type} [Fintype ι] (s : ι → F) (p : F → Prop) : Prop :=
  ∃ Z : Finset (ι → L), 0 ∉ Z ∧ ∀ l : ι → L, (∀ z ∈ Z, l ⬝ᵥ z ≠ 0) → p (∑ i, card_le_pow_self Ω (l i) * s i)

variable (K : Type) [Field K] [Algebra Ω K] [Algebra F K] (t) (E : Ext Ω F ρ r) (d : Finset (ExtData Ω F ρ))

def sigma_embedding_s_component : lattice_integral_closure K := mk_word (algebraMap F K ∘ fun i : d => i.1.s)

def sigma_embedding_t_component : lattice_integral_closure K := (1 / 3 : ℚ) • (mk_word (algebraMap F K ∘ fun q : E.l => q.1) - (E.k : ℚ) • ef K t)

def sigma_embedding_combined : lattice_integral_closure K := sigma_embedding_s_component K d + sigma_embedding_t_component t K E - mk_word (algebraMap F K ∘ fun i : d => i.1.g.2)

variable (L) in
def uniform_measure_bound (n : ℤ) (z : ring_hom_data L t → ℝ) (q : F) : Prop := ∀ b, ∃ μ, ext_is_bounded_by_mu t E b.1 d μ ∧ weighted_sum_with_shift E.X μ n q ≤ z b

end hypothesis_bundle_cocycle_weight_difference

def ext_property_universal (p : ∀ (L Ω F K : Type) [Field L] [Field Ω] [Field F] [Field K] [Algebra L Ω] [Algebra Ω F] [Algebra Ω K]
    [Algebra F K] [alg_closed_char_zero_with_transcendental_ext Ω F] (_ : Ω) (ρ r : ℕ), Ext Ω F ρ r → (lattice_integral_closure K →ₗ[ℚ] lattice_integral_closure K →ₗ[ℚ] ℝ) → Prop) : Prop :=
  frame_height_property_holds fun L Ω F _ _ _ _ _ _ t ρ r E η ξ => ∀ (K : Type) [Field K] [Algebra Ω K] [Algebra F K] [IsScalarTower Ω F K],
    transcendental_extension_setup Ω (algebraMap F K E.X.x) → ∀ B, bilinear_form_axioms L t (algebraMap F K E.X.x) B → p L Ω F K t ρ r E B

def ramification_data_hahn_series_order_ramification : Prop := uniform_property_across_extensions fun L Ω F _ _ _ _ _ _ t C => ∀ (r : ℕ) (ξ : Fin r → F →ₗ[Ω] Ω) (d : Derivation ℤ Ω Ω)
  (a : Derivation ℤ F F), d t = 1 → (∀ c, d (algebraMap L Ω c) = 0) → good_element_condition_growth_sequence_moments d a →
  (∀ η ∈ C.X.R 2 0, (∀ i, ξ i η = 0) → frame_deriv_sum C.X a η = 0) →
    ∃ (ρ : ℕ) (E : Ext Ω F ρ r) (η : _), E.X = C.X ∧ E.Is L t η ξ ∧ ∀ v, E.Ξ *ᵥ v = 0 → E.κ ⬝ᵥ v = 0

def frame_element_transcendence : Prop := frame_height_property_holds fun L Ω F _ _ _ _ _ _ t ρ r E η ξ =>
  transcendental_extension_setup Ω (algebraMap F (AlgebraicClosure F) E.X.x) ∧ 0 < finrank Ω⟮E.X.x⟯ F ∧
  ∃ A A', derivation_pair_structure L t (algebraMap F (AlgebraicClosure F) E.X.x) A A' ∧
    ∀ f, A (algebraMap F _ f) = algebraMap F _ (E.a f) ∧ A' (algebraMap F _ f) = algebraMap F _ (E.X.D f)

def cofinal_bound_existence : Prop := frame_height_property_holds fun L Ω F _ _ _ _ _ _ t ρ r E η ξ => ∀ N₀ : finite_intermediate_fields L t,
  ∃ (N : finite_intermediate_fields L t) (j : _), N₀.1 ≤ N.1 ∧ continuous_automorphism_extension E N j

def derivation_image_transfer : Prop := frame_height_property_holds fun L Ω F _ _ _ _ _ _ t ρ r E η ξ => ∀ j, E.frame_branch_basis_condition L t j → ∀ (b b' : ring_hom_data L t) n d,
  b.row_op_closed_property j.τ b' → (quotient_etale_pderiv_vanishing L t E n b'.1 d → quotient_etale_pderiv_vanishing L t E n b.1 (d.image (ExtData.map_4 j))) ∧
    ∀ z y, ext_is_approximable E b'.1 d z y → ext_is_approximable E b.1 (d.image (ExtData.map_4 j)) z y

def galois_descent_valuation_frame : Prop := frame_height_property_holds fun L Ω F _ _ _ _ _ _ t ρ r E η ξ => ∀ j, E.frame_branch_basis_condition L t j → ∀ (b b' : ring_hom_data L t) n d μ 𝒱 z,
  b.row_op_closed_property j.τ b' → bounded_depth_valuation_condition t E n b'.1 d μ 𝒱 z → ∃ μ' sub_index_family, bounded_depth_valuation_condition t E n b.1 (d.image (ExtData.map_4 j)) μ' sub_index_family z ∧
    ∀ (k : ℤ) q, q ≠ 0 → weighted_sum_with_shift E.X μ' k (j.σ q) = weighted_sum_with_shift E.X μ k q

def subadditive_monotone_function_weight_system_pairing_2 : Prop := frame_height_property_holds fun L Ω F _ _ _ _ _ _ t ρ r E η ξ => ∀ (b : ring_hom_data L t) n d d' y, good_function_structure_probabilistic_independence_bounds L t E n b.1 d y →
  d ⊆ d' → (∀ i ∈ d', i ∈ d ∨ val_subring_condition b.1 d i) → good_function_structure_probabilistic_independence_bounds L t E n b.1 d' y

def scale_params : Prop := frame_height_property_holds fun L Ω F _ _ _ _ _ _ t ρ r E η ξ => ∀ (b : ring_hom_data L t) n d y (c : Ω), c ≠ 0 →
  good_function_structure_probabilistic_independence_bounds L t E n b.1 d y → good_function_structure_probabilistic_independence_bounds L t E n b.1 (d.image (ExtData.smul_2 c)) y

def bounded_height_number_field_structure : Prop := frame_height_property_holds fun L Ω F _ _ _ _ _ _ t ρ r E η ξ => ∀ (b₀ : ring_hom_data L t) n d d', quotient_etale_pderiv_vanishing L t E n b₀.1 d →
  ext_is_good E n d' → ∃ A : Finset Ω, ∀ (b : ring_hom_data L t) (c c' : Ω), c ≠ 0 → b.1 c' ≤ b.1 c → (∀ a ∈ A, b.1 (c' * a) ≤ b.1 c) →
    ∀ i ∈ d', val_subring_condition b.1 (d.image (ExtData.smul_2 c)) (i.smul_2 c')

def integer_span_valuation : Prop := frame_height_property_holds fun L Ω F _ _ _ _ _ _ t ρ r E η ξ => ∀ n d, ext_is_good E n d → generic_valuation_property fun b : ring_hom_data L t =>
  bounded_degree_set b.1 d = {v | ∀ j, b.1 (v j) ≤ 1} ∧ ext_is_approximable E b.1 d 0 0 ∧ (∀ v ∈ bounded_degree_set b.1 d, b.1 (E.κ ⬝ᵥ v * t) ≤ 1) ∧
  bounded_depth_valuation_condition t E n b.1 d 0 ∅ 0 ∧ ∀ V, adjoin_simple_condition b.1 V → value_group_s d V ≠ 0 ∧ sign_of_bool d V ≠ 0 ∧
    sign_of_bool d V ^ 3 * level_weight t E V = value_group_s d V ^ 3 * E.l.sup V.valuation

def cone_type : Prop := frame_height_property_holds fun L Ω F _ _ _ _ _ _ t ρ r E η ξ => ∀ (b₀ : ring_hom_data L t) n d, quotient_etale_pderiv_vanishing L t E n b₀.1 d →
  generic_valuation_property fun b : ring_hom_data L t => quotient_etale_pderiv_vanishing L t E n b.1 d

def approximation_data_dual_basis_matrix_structure : Prop := implies_for_all_valuation_extensions fun L Ω _ _ _ t => ∀ (I : Type) (N : finite_intermediate_fields L t) (smul_2 : Ω → I → I)
  (mv : (Ω ≃ₐ[N.1] Ω) → I → I) (p : ring_hom_data L t → Finset I → Prop) (dom : ring_hom_data L t → Finset I → I → Prop),
  (∀ i, ∃ N' : finite_intermediate_fields L t, ∀ γ γ', (∀ a ∈ N'.1, γ a = γ' a) → mv γ i = mv γ' i) →
  (∀ (γ : Ω ≃ₐ[N.1] Ω) b b' d, b.row_op_closed_property γ b' → p b' d → p b (d.image (mv γ))) → (∀ b, ∃ d, p b d) →
  (∀ b d, p b d → generic_valuation_property fun b' => p b' d) → (∀ b d d', p b d → d ⊆ d' → (∀ i ∈ d', i ∈ d ∨ dom b d i) → p b d') →
  (∀ b d c, c ≠ 0 → p b d → p b (d.image (smul_2 c))) →
  (∀ b₀ b₁ d d', p b₀ d → p b₁ d' → ∃ A : Finset Ω, ∀ b c c', c ≠ 0 → b.1 c' ≤ b.1 c →
    (∀ a ∈ A, b.1 (c' * a) ≤ b.1 c) → ∀ i ∈ d', dom b (d.image (smul_2 c)) (smul_2 c' i)) → ∃ d, ∀ b, p b d

def dominated_by_weights : Prop := frame_height_property_holds fun L Ω F _ _ _ _ _ _ t ρ r E η ξ =>
  (∀ b : ring_hom_data L t, ∃ (S : galois_frame_structure L) (M : reduction_problem_data Ω F S), good_model_structure_scheme_height_bounds E.X b.1 M ∅) ∧ generic_valuation_property fun b : ring_hom_data L t =>
    ∃ (S : galois_frame_structure L) (M : reduction_problem_data Ω F S), good_model_structure_scheme_height_bounds E.X b.1 M ∅ ∧ S.count_in_N = ∅ ∧ threshold_power E.X b.1 M ∅ ξ ≤ 0

def approximation_by_derivation : Prop := frame_height_property_holds fun L Ω F _ _ _ _ _ _ t ρ r E η ξ => ∀ (φ : ring_hom_data L t → ℝ) (ε : ℝ), finite_dg_structure φ →
  (∀ b, diophantine_approximation_main_results L E.X b.1 ξ (φ b)) → 0 < ε → ∃ (y : ring_hom_data L t → ℝ) (n : ℕ), finite_dg_structure y ∧ step_mean y ≤ step_mean φ + ε ∧
    ∀ b, ∃ d, good_function_structure_probabilistic_independence_bounds L t E n b.1 d (y b)

def uniform_derivation_witness : Prop := frame_height_property_holds fun L Ω F _ _ _ _ _ _ t ρ r E η ξ => ∀ (y : ring_hom_data L t → ℝ) n, finite_dg_structure y →
  (∀ b, ∃ d, good_function_structure_probabilistic_independence_bounds L t E n b.1 d (y b)) → ∃ d, ∀ b, good_function_structure_probabilistic_independence_bounds L t E n b.1 d (y b)

def mordell_heights_and_laurent_derivatives : Prop := ∀ (L Ω F : Type) [Field L] [Infinite L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] (ι : Type)
  [Fintype ι] (s : ι → F), (∀ p, almost_every_def L Ω s p → ∃ l : ι → L, p (∑ i, card_le_pow_self Ω (l i) * s i)) ∧ (s ≠ 0 →
    ∀ 𝒱 : Finset (ValuationSubring F), (∀ V ∈ 𝒱, Over L Ω V) →
      almost_every_def L Ω s fun q => q ≠ 0 ∧ ∀ V ∈ 𝒱, V.valuation q = Finset.univ.sup fun i => V.valuation (s i))

def valuation_frame_properties : Prop := frame_height_property_holds fun L Ω F _ _ _ _ _ _ t ρ r E η ξ =>
  ((fun q : E.l => q.1) ≠ 0 ∧ neg_low_s Ω (fun q : E.l => q.1) = (3 : ℤ) • E.X.K) ∧ ∀ n d, ext_is_good E n d →
    ((fun i : d => i.1.s) ≠ 0 ∧ neg_low_s Ω (fun i : d => i.1.s) = (n : ℤ) • E.X.K) ∧
    ((fun i : d => i.1.g.2) ≠ 0 ∧ neg_low_s Ω (fun i : d => i.1.g.2) = (n + 1 : ℤ) • E.X.K) ∧
    ∀ i ∈ d, i.s ∈ E.X.R n 0 ∧ i.g.2 ∈ E.X.R (n + 1) 0

def graded_index_type : Prop := frame_height_property_holds fun L Ω F _ _ _ _ _ _ t ρ r E η ξ => ∀ (y z : ring_hom_data L t → ℝ) (n : ℕ) d, finite_dg_structure z →
  (∀ b, good_function_structure_probabilistic_independence_bounds L t E n b.1 d (y b)) → (∀ b z', ext_is_approximable E b.1 d z' (y b) → z' ≤ z b) →
    almost_every_def L Ω (fun i : d => i.1.g.2) (uniform_measure_bound L t E d (n + 1) z) ∧ almost_every_def L Ω (fun i : d => i.1.s) (uniform_measure_bound L t E d n 0) ∧
      almost_every_def L Ω (fun q : E.l => q.1) (uniform_measure_bound L t E d 3 0)

def exp_dominance_condition : Prop := frame_height_property_holds fun L Ω F _ _ _ _ _ _ t ρ r E η ξ => ∀ n d, ext_is_good E n d → ∀ y : valuation_subring_data_reduced_basis_valuation Ω F,
  ∃ ψ : ring_hom_data L t → ℝ, finite_dg_structure ψ ∧ 3 * step_mean ψ = 3 * weighted_sum_sieve_parameters_and_approximation L (fun i : d => i.1.s) t y + weighted_sum_sieve_parameters_and_approximation L (fun q : E.l => q.1) t y -
    E.k - 3 * weighted_sum_sieve_parameters_and_approximation L (fun i : d => i.1.g.2) t y ∧ ∀ b μ, ext_is_bounded_by_mu t E b.1 d μ → ψ b ≤ μ y

def height_bound_via_rank_and_bilinear_form : Prop := ext_property_universal fun L Ω F K _ _ _ _ _ _ _ _ _ t ρ r E B => ∀ n d, ext_is_good E n d → ∀ (ι : Type) [Fintype ι]
  (s : ι → F) (k : ℤ) (z : ring_hom_data L t → ℝ), s ≠ 0 → neg_low_s Ω s = k • E.X.K → finite_dg_structure z → almost_every_def L Ω s (uniform_measure_bound L t E d k z) →
    finrank Ω⟮E.X.x⟯ F * B (sigma_embedding_combined t K E d) (mk_word (algebraMap F K ∘ s)) ≤ step_mean z

def frame_valuation_bounds : Prop := ext_property_universal fun L Ω F K _ _ _ _ _ _ _ _ _ t ρ r E B => bilinear_form_nonneg_extended_scheme_cofinal_bounds L Ω B (sigma_embedding_t_component t K E) ∧
  B (ef K t) (ef K t) = 0 ∧ finrank Ω⟮E.X.x⟯ F * B (ef K t) (sigma_embedding_t_component t K E) = 2 * genus_2 Ω F - 2

def frame_valuation_power_bounds : Prop := ext_property_universal fun L Ω F K _ _ _ _ _ _ _ _ _ t ρ r E B => ∀ C : derivation_interpolation_data L F t, C.X = E.X →
  C.scaled_la_minus_delta ≤ finrank Ω⟮E.X.x⟯ F * B (sigma_embedding_t_component t K E) (sigma_embedding_t_component t K E)

def main_implication_framework : Prop := ext_property_universal fun L Ω F K _ _ _ _ _ _ _ _ _ t ρ r E B => ∀ (A A' : Derivation ℤ K K) n d
  (ν : ring_hom_data L t → (Fin ρ → Ω) → ℝ≥0),
  (∀ f, A (algebraMap F K f) = algebraMap F K (E.a f) ∧ A' (algebraMap F K f) = algebraMap F K (E.X.D f)) →
  (∀ b : ring_hom_data L t, quotient_etale_pderiv_vanishing L t E n b.1 d) → admissible_norm ν (⊤ : Submodule Ω (Fin ρ → Ω)) →
  (∀ b v, ν b v ≤ 1 ↔ v ∈ bounded_degree_set b.1 d) →
    algebraic_independence_bounding L Ω (sigma_embedding_combined t K E d) ∧ ∃ G, approx_condition_A A A' E.κ ν (e_image_finset d) G (sigma_embedding_s_component K d) (sigma_embedding_t_component t K E) (sigma_embedding_combined t K E d)

def is_cluster_center : Prop := ext_property_universal fun L Ω F K _ _ _ _ _ _ _ _ _ t ρ r E B => ∀ n d (z : ring_hom_data L t → ℝ) (k : ℕ), ext_is_good E n d →
  finite_dg_structure z → algebraic_independence_bounding L Ω (sigma_embedding_combined t K E d) → almost_every_def L Ω (fun i : d => i.1.g.2) (uniform_measure_bound L t E d (n + 1) z) →
  almost_every_def L Ω (fun i : d => i.1.s) (uniform_measure_bound L t E d n 0) → almost_every_def L Ω (fun q : E.l => q.1) (uniform_measure_bound L t E d 3 0) →
    arithmetic_intersection_structure L t B (sigma_embedding_s_component K d + (k : ℚ) • ef K t) (sigma_embedding_t_component t K E) (sigma_embedding_combined t K E d) (step_mean z / finrank Ω⟮E.X.x⟯ F)

def main_implication_chain_extended_scheme_cofinal_bounds : Prop := main_prop_structure → hyperelliptic_data_bundle → ramification_data_hahn_series_order_ramification
def extended_scheme_implies_algebraic_closure_rank_extended_scheme_cofinal_bounds_3 : Prop := main_prop_structure → frame_element_transcendence
def extended_scheme_implies_cofinal_bound_existence : Prop := main_prop_structure → cofinal_bound_existence
def extended_scheme_implies_derivation_image_transfer : Prop := main_prop_structure → derivation_image_transfer
def extended_scheme_implies_measure_image_compatibility : Prop := main_prop_structure → galois_descent_valuation_frame
def extended_scheme_implies_derivation_subset_monotone : Prop := main_prop_structure → subadditive_monotone_function_weight_system_pairing_2
def implies_bounded_lifting : Prop := main_prop_structure → scale_params
def implies_fg_condition : Prop := main_prop_structure → hyperelliptic_data_bundle → valuation_frame_properties → bounded_height_number_field_structure
def prop_implication_extended_scheme_cofinal_bounds_3 : Prop := main_prop_structure → hyperelliptic_data_bundle → valuation_frame_properties → integer_span_valuation
def extended_scheme_hyperelliptic_implication_prop : Prop := main_prop_structure → hyperelliptic_data_bundle → valuation_frame_properties → integer_span_valuation → cone_type
def prop_four_hypothesis_chain : Prop := main_prop_structure → approximation_data_dual_basis_matrix_structure
def prop_implication_extended_scheme_cofinal_bounds_6 : Prop := main_prop_structure → hyperelliptic_data_bundle → dominated_by_weights
def main_number_theoretic_result : Prop := main_prop_structure → geometric_data → rules_have_short_pl → cofinal_bound_existence → derivation_image_transfer → galois_descent_valuation_frame → dominated_by_weights → approximation_by_derivation
def long_chain_implies_uniform_derivation_witness : Prop := main_prop_structure → cofinal_bound_existence → derivation_image_transfer → galois_descent_valuation_frame → subadditive_monotone_function_weight_system_pairing_2 → scale_params → bounded_height_number_field_structure → integer_span_valuation → cone_type → approximation_data_dual_basis_matrix_structure →
  uniform_derivation_witness
def prop_alias : Prop := mordell_heights_and_laurent_derivatives
def prop_implication_extended_scheme_cofinal_bounds_7 : Prop := main_prop_structure → valuation_frame_properties
def valuation_transfer_implication_chain : Prop := main_prop_structure → cofinal_bound_existence → galois_descent_valuation_frame → integer_span_valuation → mordell_heights_and_laurent_derivatives → valuation_frame_properties → graded_index_type
def prop_implication_extended_scheme_cofinal_bounds_8 : Prop := main_prop_structure → hyperelliptic_data_bundle → valuation_frame_properties → exp_dominance_condition
def prop_implication_extended_scheme_cofinal_bounds_9 : Prop := main_prop_structure → mordell_heights_and_laurent_derivatives → valuation_frame_properties → exp_dominance_condition → height_bound_via_rank_and_bilinear_form
def prop_implication_extended_scheme_cofinal_bounds_10 : Prop := main_prop_structure → hyperelliptic_data_bundle → valuation_frame_properties → frame_valuation_bounds
def bilinear_form_degree_bound_implication : Prop := main_prop_structure → hyperelliptic_data_bundle → module_action_scalar_compat → dominated_by_weights → valuation_frame_properties → frame_valuation_bounds → frame_valuation_power_bounds
def prop_j_h_k : Prop := main_prop_structure → hyperelliptic_data_bundle → valuation_divisibility_axioms → valuation_frame_properties → integer_span_valuation → main_implication_framework
def cluster_center_existence_implication : Prop := main_prop_structure → frame_element_transcendence → valuation_frame_properties → height_bound_via_rank_and_bilinear_form → frame_valuation_bounds → frame_valuation_power_bounds → is_cluster_center

end bounded_height_framework.scheme_height_bounds.extended_scheme_cofinal_bounds
