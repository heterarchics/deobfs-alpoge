import Proofs.integral_section_conditions

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.extended_scheme_cofinal_bounds.field_setup

open Module reduced_basis_valuation IntermediateField main_theorems_and_valuation_conditions
open scoped NNReal Classical Matrix

set_option linter.unusedVariables false

structure valuation_frame_bundle : Prop where
  k : main_prop_structure
  valuation_extension_property_via_adjoin : hyperelliptic_data_bundle
  gen : valuation_divisibility_axioms
  finset_enumeration_bound : norm_existence_from_finset
  valuation_log_weighted_summability : summable_log_weighted
  lift_scale_factor : place_log_inequality
  flags : linear_map_valuation_transfer
  triangular_map : triangular_factorization_fin
  holds : invertible_matrix_existence
  uniform_boundedness : bilinear_height_inequality
  thin : base_case_generators_span
  flag : graded_family_basis_construction
  upper_triangular_repr_2 : upper_triangular_repr
  twist : geometric_data
  scalar_compat : module_action_scalar_compat
  mean : valuation_zero_splitting
  adapted : norm_valuation_module_bounds
  frames : partial_fraction_valuation
  conj_derivations : solution_to_translation
  span : Span
  ideal : extended_scheme_cofinal_bounds.local_ideal_axiom
  valuation_frame_bundle_2 : target_witness_existence
  conj_fixed_valuation : conjugation_fixed_field_valuation
  zeros : unit_quotient_valuation_residue
  frame_invertibility : matrix_is_condition
  valuation_genus_zero_isomorphism : ramification_data_hahn_series_order_ramification
  closure : frame_element_transcendence
  apply_endo_to_family : cofinal_bound_existence
  galois_descent_frame : galois_descent_valuation_frame
  bounded : extended_scheme_cofinal_bounds.bounded_height_number_field_structure
  integer_span_val : integer_span_valuation
  glue : approximation_data_dual_basis_matrix_structure
  case_split_fn : dominated_by_weights
  exists_derivation_on_quotient_by_principal_ideal : mordell_heights_and_laurent_derivatives
  neg_low_s : valuation_frame_properties
  valuation_bounds_3 : frame_valuation_bounds
  valuation_power_bounds_5 : frame_valuation_power_bounds
  vert : is_cluster_center

def lipschitz_gradient_closure : Prop := universal_quantification_over_frames_extended_scheme_cofinal_bounds fun L Ω F _ _ _ _ _ _ X b S M P => ∀ ω, (∀ β ∈ P, M.approx_condition_D b β ω) →
  ∃ N₀ > 0, ∀ N > 0, N₀ ∣ N → ∃ k, power_condition b M P ω N k

def base_existence_condition : Prop := universal_quantification_with_finset_map fun L Ω F _ _ _ _ _ _ t ρ r E ξ b S M P io => ∀ ω N k, power_condition b M P ω N k →
  ∃ la, scale_constraints b M P ω io la

def power_lift_condition : Prop := universal_quantification_over_frames_extended_scheme_cofinal_bounds fun L Ω F _ _ _ _ _ _ X b S M P => ∀ N G (k : S.dependent_pair_type → ℕ), 0 < N → growth_param_conditions X M N G →
  (∀ β, k (S.H_dominates_image β) = k β) → (∀ β, k β ≤ N) → growth_param_conditions X M (N * N) (G ^ N) ∧ ∀ ε : F, ε = 1 ∨ ε = -1 → ∀ q : S.dependent_pair_type → F,
    (∀ β, q β = if β ∈ P ∨ S.H_dominates_image β ∈ P then M.par β + ε * M.par (S.H_dominates_image β) else 1) →
      gauss_valuation_nondegeneracy M (fun β => G β ^ N * q β ^ k β) ∧ ∀ i, S.d i + 2 < gauss_valuation_exponent M (fun β => G β ^ N * q β ^ k β) i

def parameter_constraints_main_result_estimates {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {S : galois_frame_structure L} (M : reduction_problem_data Ω F S)
    (P : Finset S.dependent_pair_type) (G : S.dependent_pair_type → F) (k : S.dependent_pair_type → ℕ) : Prop := gauss_valuation_nondegeneracy M G ∧ (∀ β, 1 ≤ k β) ∧ ∀ ε : F, ε = 1 ∨ ε = -1 →
  ∀ q : S.dependent_pair_type → F, (∀ β, q β = if β ∈ P ∨ S.H_dominates_image β ∈ P then M.par β + ε * M.par (S.H_dominates_image β) else 1) →
    gauss_valuation_nondegeneracy M (fun β => G β * q β ^ k β) ∧ ∀ i, S.d i + 2 < gauss_valuation_exponent M (fun β => G β * q β ^ k β) i

def separates_points_by_algebra_maps : Prop := universal_quantification_over_frames_extended_scheme_cofinal_bounds fun L Ω F _ _ _ _ _ _ X b S M P => ∀ G k, parameter_constraints_main_result_estimates M P G k →
  (∃ J : Finset F, ∀ β V, solution_point_data M P β V → J.sup V.valuation = V.valuation (G β * par_or_unit M P β ^ k β)) ∧
  ∀ β₀, ∃ s : F, ∀ β V, solution_point_data M P β V →
    (s - if β = β₀ ∨ S.H_dominates_image β = β₀ then G β₀ else 0) / (G β * par_or_unit M P β ^ k β) ∈ V

def Lift : Prop := universal_quantification_with_finset_map fun L Ω F _ _ _ _ _ _ t ρ r E ξ b S M P io => ∀ f lam G k, regularity_lift_condition E M P io f lam →
  parameter_constraints_main_result_estimates M P G k → ∃ Γ : Finset (multiplicative_submultiplicative F ρ), ∀ β V, solution_point_data M P β V →
    (Γ.sup fun g => V.valuation g.2) = V.valuation (G β * par_or_unit M P β ^ k β / M.gen E.X β) ∧
    ∀ g ∈ Γ, g - g.2 • (lam β, 1) ∈ span_scaled_image V (G β * par_or_unit M P β ^ k β)
      (insert ((par_or_unit M P β ^ 2)⁻¹ • up F (prime_subgroup P io (1 : Fin ρ → Ω) β)) (submodule_of_sub F (1 : Fin ρ → Ω)))

def decomposition_condition_integral_section_main : Prop := universal_quantification_with_finset_map fun L Ω F _ _ _ _ _ _ t ρ r E ξ b S M P io => ∀ f lam n G k ω la τ,
  regularity_lift_condition E M P io f lam → growth_param_conditions E.X M n G → parameter_constraints_main_result_estimates M P G k → scale_constraints b M P ω io la →
    ∃ d d', main_construction_structure_integral_section_main E.X M P τ lam G k io la d d'

def specialization_condition_integral_section_main : Prop := universal_quantification_with_finset_map fun L Ω F _ _ _ _ _ _ t ρ r E ξ b S M P io => ∀ f lam G (c : L) d,
  regularity_lift_condition E M P io f lam → scaling_preservation_condition E b M (t - algebraMap L Ω c) lam → valuation_span_compatibility E.X M P (t - algebraMap L Ω c) lam G d →
    (∀ β ∈ P, b ((t - algebraMap L Ω c) * E.κ (io β)) ≤ M.v (S.H_dominates_image β).1 (M.par β)) ∧
    ∀ β (V : ValuationSubring F), (∀ a ∈ M.computable_with_exp_bound β, a ∈ V) →
      ((algebraMap Ω F (t - algebraMap L Ω c))⁻¹, 0) ∈ log_derivative_set E d ∧
      valuation_subring_ring_hom_quadratic_adjoin_valuation E.κ (lam β, 1) ∈ span_scaled_image V (M.gen E.X β) (log_derivative_set E d)

def inductive_scheme_integral_section_main (p : ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [alg_closed_char_zero_with_transcendental_ext Ω F] (_ : Ω)
    (ρ r : ℕ) (_ : Ext Ω F ρ r) (_ : Fin r → F →ₗ[Ω] Ω) (_ : Valuation Ω ℝ≥0) (S : galois_frame_structure L), reduction_problem_data Ω F S →
      Finset S.dependent_pair_type → Ω → ℕ → ℕ → Finset (ExtData Ω F ρ) → Finset (ExtData Ω F ρ) → Prop) : Prop :=
  universal_quantification_with_finset_map fun L Ω F _ _ _ _ _ _ t ρ r E ξ b S M P io => ∀ f lam n N G k ω la (c : L) d d', regularity_lift_condition E M P io f lam →
    growth_param_conditions E.X M n G → scaling_preservation_condition E b M (t - algebraMap L Ω c) lam → 0 < N → power_condition b M P ω N k → scale_constraints b M P ω io la →
      main_construction_structure_integral_section_main E.X M P (t - algebraMap L Ω c) lam G k io la d d' → p L Ω F t ρ r E ξ b S M P ω n N d d'

def base_case_condition_integral_section_main : Prop := inductive_scheme_integral_section_main fun L Ω F _ _ _ _ _ _ t ρ r E ξ b S M P ω n N d d' => ext_is_good E n d ∧ flat_auxiliary_condition d d ∧ flat_auxiliary_condition d d'

def valuation_bound_case : Prop := inductive_scheme_integral_section_main fun L Ω F _ _ _ _ _ _ t ρ r E ξ b S M P ω n N d d' =>
  (∀ V, adjoin_simple_condition b V → approximation_conditions_one_point_action_gl_transform t E N b d d' V) ∧ ∃ c : L, ∀ v ∈ bounded_degree_set b d, b (E.κ ⬝ᵥ v * (t - algebraMap L Ω c)) ≤ 1

def sum_bound_case : Prop := inductive_scheme_integral_section_main fun L Ω F _ _ _ _ _ _ t ρ r E ξ b S M P ω n N d d' =>
  ∀ y, threshold_power E.X b M P ω ξ ≤ y → ext_is_approximable E b d (∑ β ∈ P, neg_log (b ω) ^ 2 / M.edge_length β) y

def integral_linearity : Prop := inductive_scheme_integral_section_main fun L Ω F _ _ _ _ _ _ t ρ r E ξ b S M P ω n N d d' =>
  ∃ μ 𝒱, bounded_depth_valuation_condition t E n b d μ 𝒱 (N ^ 2 * ∑ β ∈ P, neg_log (b ω) ^ 2 / M.edge_length β)

def symmetry_data_matrix_quadratic_forms_3 : Prop := frame_height_property_holds fun L Ω F _ _ _ _ _ _ t ρ r E η ξ => ∀ m : Matrix (Fin ρ) (Fin ρ) Ω, m.det ≠ 0 →
  ∀ n N (b : ring_hom_data L t) d d' y, good_function_structure_probabilistic_independence_bounds L t (E.matrix_action m) n N b.1 d d' y →
    good_function_structure_probabilistic_independence_bounds L t E n N b.1 (d.image (ExtData.matrix_action m)) (d'.image (ExtData.matrix_action m)) y

def rules_have_short_pl : Prop := frame_height_property_holds fun L Ω F _ _ _ _ _ _ t ρ r E η ξ => ∀ (b : ring_hom_data L t) (S : galois_frame_structure L) (M : reduction_problem_data Ω F S) P ω
  N G k y, good_model_structure_scheme_height_bounds E.X b.1 M P → 0 < N → growth_param_conditions E.X M N G → power_condition b.1 M P ω N k → threshold_power E.X b.1 M P ω ξ ≤ y →
    ∃ d d', good_function_structure_probabilistic_independence_bounds L t E (N * N) N b.1 d d' y

def phase_map_structure_matrix_quadratic_forms_3 : Prop := frame_height_property_holds fun L Ω F _ _ _ _ _ _ t ρ r E η ξ => ∀ j, E.frame_branch_basis_condition L t j → ∀ (b b' : ring_hom_data L t) n N d d' y,
  b.row_op_closed_property j.τ b' → good_function_structure_probabilistic_independence_bounds L t E n N b'.1 d d' y → good_function_structure_probabilistic_independence_bounds L t E n N b.1 (d.image (ExtData.map_4 j)) (d'.image (ExtData.map_4 j)) y

def subadditive_monotone_function_weight_system_pairing_2 : Prop := frame_height_property_holds fun L Ω F _ _ _ _ _ _ t ρ r E η ξ => ∀ (b : ring_hom_data L t) n N d d' e e' y,
  good_function_structure_probabilistic_independence_bounds L t E n N b.1 d d' y → d ⊆ e → d' ⊆ e' → (∀ i ∈ e, i ∈ d ∨ val_subring_condition b.1 d i) → (∀ i ∈ e', index_membership_condition_integral_section_main b.1 d' i) →
    good_function_structure_probabilistic_independence_bounds L t E n N b.1 e e' y

def scale_params : Prop := frame_height_property_holds fun L Ω F _ _ _ _ _ _ t ρ r E η ξ => ∀ (b : ring_hom_data L t) n N d d' y (c : Ω), c ≠ 0 →
  good_function_structure_probabilistic_independence_bounds L t E n N b.1 d d' y → good_function_structure_probabilistic_independence_bounds L t E n N b.1 (d.image (ExtData.smul_2 c)) (d'.image (ExtData.smul_2 c)) y

def cone_type : Prop := frame_height_property_holds fun L Ω F _ _ _ _ _ _ t ρ r E η ξ => ∀ (b₀ : ring_hom_data L t) n N d d', 0 < N →
  quotient_etale_pderiv_vanishing L t E n N b₀.1 d d' → generic_valuation_property fun b : ring_hom_data L t => quotient_etale_pderiv_vanishing L t E n N b.1 d d' ∧ extended_scheme_cofinal_bounds.quotient_etale_pderiv_vanishing L t E n b.1 d

def bounded_height_number_field_structure : Prop := frame_height_property_holds fun L Ω F _ _ _ _ _ _ t ρ r E η ξ => ∀ (b₀ b₁ : ring_hom_data L t) n N d d' e e',
  quotient_etale_pderiv_vanishing L t E n N b₀.1 d d' → quotient_etale_pderiv_vanishing L t E n N b₁.1 e e' → ∃ A : Finset Ω, ∀ (b : ring_hom_data L t) (c c' : Ω), c ≠ 0 →
    b.1 c' ≤ b.1 c → (∀ a ∈ A, b.1 (c' * a) ≤ b.1 c) → ∀ i ∈ e', index_membership_condition_integral_section_main b.1 (d'.image (ExtData.smul_2 c)) (i.smul_2 c')

def approximation_by_derivation : Prop := frame_height_property_holds fun L Ω F _ _ _ _ _ _ t ρ r E η ξ => ∀ (φ : ring_hom_data L t → ℝ) (ε : ℝ), finite_dg_structure φ →
  (∀ b, approximability_condition L E.X b.1 ξ (φ b)) → 0 < ε → ∃ (y : ring_hom_data L t → ℝ) (n N : ℕ), 0 < N ∧ finite_dg_structure y ∧
    step_mean y ≤ step_mean φ + ε ∧ ∀ b, ∃ d d', good_function_structure_probabilistic_independence_bounds L t E n N b.1 d d' (y b)

def uniform_derivation_witness : Prop := frame_height_property_holds fun L Ω F _ _ _ _ _ _ t ρ r E η ξ => ∀ (y : ring_hom_data L t → ℝ) n N, 0 < N → finite_dg_structure y →
  (∀ b, ∃ d d', good_function_structure_probabilistic_independence_bounds L t E n N b.1 d d' (y b)) → ∃ d d', ∀ b, good_function_structure_probabilistic_independence_bounds L t E n N b.1 d d' (y b)

def graded_index_type : Prop := frame_height_property_holds fun L Ω F _ _ _ _ _ _ t ρ r E η ξ => ∀ (z : ring_hom_data L t → ℝ) (n : ℕ) d, finite_dg_structure z →
  ext_is_good E n d → (∀ b, ∃ z' μ 𝒱, z' ≤ z b ∧ bounded_depth_valuation_condition t E n b.1 d μ 𝒱 z') →
    almost_every_def L Ω (fun i : d => i.1.g.2) (uniform_measure_bound L t E d (n + 1) z) ∧ almost_every_def L Ω (fun i : d => i.1.s) (uniform_measure_bound L t E d n 0) ∧
      almost_every_def L Ω (fun q : E.l => q.1) (uniform_measure_bound L t E d 3 0)

def main_implication_framework : Prop := ext_property_universal fun L Ω F K _ _ _ _ _ _ _ _ _ t ρ r E B => ∀ (A A' : Derivation ℤ K K) n N d d', 0 < N →
  (∀ f, A (algebraMap F K f) = algebraMap F K (E.a f) ∧ A' (algebraMap F K f) = algebraMap F K (E.X.D f)) →
  (∀ b : ring_hom_data L t, quotient_etale_pderiv_vanishing L t E n N b.1 d d') → ∀ (s : ℕ) (π : Matrix (Fin s) (Fin ρ) Ω) κ'
    (ν' : ring_hom_data L t → (Fin s → Ω) → ℝ≥0), admissible_norm ν' (⊤ : Submodule Ω (Fin s → Ω)) →
    (∀ b, ∀ v ∈ bounded_degree_set b.1 d, ν' b (π *ᵥ v) ≤ 1) → κ' ᵥ* π = E.κ → finite_approximation_set_exists ν' κ' → algebraic_independence_bounding L Ω (sigma_embedding_combined t K E d) ∧
      ∃ P G G' Ψ, localization_hypothesis A A' κ' ν' P G G' Ψ N (sigma_embedding_s_component K d) (sigma_embedding_t_component t K E) ((1 / N : ℚ) • sigma_embedding_combined t K E d)

def braid_monodromy_data : Prop := ∀ (K : Type) [Field K] [IsAlgClosed K],
  (∀ (ι : Type) [Fintype ι] (s : ι → K), modular_form_existence_property (mk_word s)) ∧ (∀ D D' : lattice_integral_closure K, modular_form_existence_property D → modular_form_existence_property D' → modular_form_existence_property (D + D')) ∧
  (∀ (q : ℚ) (D : lattice_integral_closure K), 0 ≤ q → modular_form_existence_property D → modular_form_existence_property (q • D)) ∧ ∀ D : lattice_integral_closure K, ∃ D', modular_form_existence_property D' ∧ modular_form_existence_property (D' - D)

def finite_set_decomposition_integral_section_main : Prop := ∀ (K W : Type) [Field K] [IsAlgClosed K] [AddCommGroup W] [Module K W] (G₁ G₂ : Finset W)
  (D D₁ D₂ : lattice_integral_closure K), modular_form_existence_property (D - D₁) → modular_form_existence_property (D - D₂) → ∃ G : Finset W, ∀ V u u₁ sum_problem_instance_parameters, good_element_structure_derivation_valuation_approximation D V u → good_element_structure_derivation_valuation_approximation D₁ V u₁ →
    good_element_structure_derivation_valuation_approximation D₂ V sum_problem_instance_parameters → energy_vector G V = span_scaled_image V (u / u₁) G₁ ⊔ span_scaled_image V (u / sum_problem_instance_parameters) G₂

def prime_sum_bounded_measurable : Prop := universal_quantifier_wrapper_scheme_height_bounds fun L Ω K _ _ _ _ _ t x => ∀ A A', derivation_pair_structure L t x A A' → ∀ (r : ℕ) κ
  (ν : ring_hom_data L t → (Fin r → Ω) → ℝ≥0) P G G' Ψ N D full_reduction_construction admissible_degree_instances Q, localization_hypothesis A A' κ ν P G G' Ψ N D full_reduction_construction admissible_degree_instances → modular_form_existence_property Q →
    modular_form_existence_property (D - admissible_degree_instances + Q) → ∃ (H H' : _) (D' : _) (k : ℕ), approx_condition_A A A' κ ν P H D' full_reduction_construction admissible_degree_instances ∧
      Sub L Ω H H' D' (D - admissible_degree_instances + Q + (k : ℚ) • ef K t)

def bounded_implies_matrix_bound : Prop := universal_quantifier_wrapper_scheme_height_bounds fun L Ω K _ _ _ _ _ t x => ∀ B, bilinear_form_axioms L t x B → (∀ D, modular_form_existence_property D → bilinear_form_nonneg_extended_scheme_cofinal_bounds L Ω B D) ∧
  ∀ (r : ℕ) (G G' : Finset (multiplicative_submultiplicative K (r + 1))) D D' (ε : Matrix (Fin (r + 1)) (Fin (r + 1)) Ω) e M, Sub L Ω G G' D D' →
    basis_from_matrix_condition ε e → polynomial_conditions_structure L Ω G e M → bilinear_form_nonneg_extended_scheme_cofinal_bounds L Ω B (M (Fin.last r).castSucc - D + D')

def multi_step_construction : Prop := inductive_predicate_transfer fun L Ω K _ _ _ _ _ t x r ν P G D full_reduction_construction admissible_degree_instances => ∀ B z G' D', bilinear_form_axioms L t x B →
  arithmetic_intersection_structure L t B (D' + admissible_degree_instances) full_reduction_construction admissible_degree_instances z → bilinear_form_nonneg_extended_scheme_cofinal_bounds L Ω B D' → Sub L Ω G G' D D' →
  (∀ i, 0 ≤ borel_step (Ω := Ω) ν (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) Ω) i) →
    B full_reduction_construction full_reduction_construction ≤ volume_of_submodule ν (⊤ : Submodule Ω (Fin (r + 1) → Ω)) * B (ef K t) full_reduction_construction + 3 * z

def nonzero_valuation_sum_identity_conditional : Prop := valuation_frame_bundle → lipschitz_gradient_closure
def degree_injection_implies_base_existence : Prop := valuation_frame_bundle → base_existence_condition
def prop_a_implies_f : Prop := valuation_frame_bundle → power_lift_condition
def three_hypotheses_to_independent_valuations : Prop := valuation_frame_bundle → separates_points_by_algebra_maps
def lift_from_setup_hypotheses : Prop := valuation_frame_bundle → Lift
def degree_injection_with_separation_implies_decomposition : Prop := valuation_frame_bundle → separates_points_by_algebra_maps → Lift → decomposition_condition_integral_section_main
def prop_a_degree_injection_implies_specialization_condition : Prop := valuation_frame_bundle → specialization_condition_integral_section_main
def prop_b_degree_injection_implies_base_case_condition : Prop := valuation_frame_bundle → base_case_condition_integral_section_main
def prop_c_degree_injection_and_specialization_implies_valuation_bound : Prop := valuation_frame_bundle → specialization_condition_integral_section_main → valuation_bound_case
def prop_d_degree_injection_implies_sum_bound : Prop := valuation_frame_bundle → sum_bound_case
def prop_e_degree_injection_implies_measure_existence : Prop := valuation_frame_bundle → integral_linearity
def extended_scheme_implies_holomorphic_change : Prop := valuation_frame_bundle → symmetry_data_matrix_quadratic_forms_3
def implication_from_to : Prop := valuation_frame_bundle → phase_map_structure_matrix_quadratic_forms_3
def extended_scheme_implies_derivation_subset_monotone : Prop := valuation_frame_bundle → subadditive_monotone_function_weight_system_pairing_2
def implies_bounded_lifting : Prop := valuation_frame_bundle → scale_params
def extended_scheme_hyperelliptic_implication_prop : Prop := valuation_frame_bundle → cone_type
def implies_fg_condition : Prop := valuation_frame_bundle → bounded_height_number_field_structure
def main_number_theoretic_result : Prop := valuation_frame_bundle → lipschitz_gradient_closure → rules_have_short_pl → phase_map_structure_matrix_quadratic_forms_3 → approximation_by_derivation
def long_chain_implies_uniform_derivation_witness : Prop := valuation_frame_bundle → phase_map_structure_matrix_quadratic_forms_3 → subadditive_monotone_function_weight_system_pairing_2 → scale_params → cone_type → bounded_height_number_field_structure → uniform_derivation_witness
def valuation_transfer_implication_chain : Prop := valuation_frame_bundle → graded_index_type
def prop_j_h_k : Prop := valuation_frame_bundle → main_implication_framework
def braid_monodromy_implication_chain : Prop := braid_monodromy_data
def representable_as_sum : Prop := finite_set_decomposition_integral_section_main
def base_and_condition_implies_result : Prop := valuation_frame_bundle → braid_monodromy_data → finite_set_decomposition_integral_section_main → prime_sum_bounded_measurable
def degree_injection_implies_bounded_matrix_bound_integral_section_main_2 : Prop := valuation_frame_bundle → bounded_implies_matrix_bound
def multidegree_valuation : Prop := valuation_frame_bundle → existence_of_module_approximation → main_inequality_scheme_height_bounds → bounded_implies_matrix_bound → multi_step_construction

end bounded_height_framework.scheme_height_bounds.extended_scheme_cofinal_bounds.field_setup
