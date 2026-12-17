import Proofs.abelian_scheme_isogeny

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.descent_approximation_framework
open Matrix Complex
open W hiding universal_tuple_predicate exists_good_decomposition_basis_existence_decomposition all_decomposable bounded_element_approximation parametric_transfer_property bounded_element_norm_inequality step_5_property morphism_data_spectral_diophantine_framework existence_of_galois_span_family dimension_bound_statement linear_independence_span_bound transfer_property_matrix_determinant_diophantine_approximation extension_rank_statement main_hypothesis_bundle_patching_and_fixed_points algebraic_closure derivation_galois_valuation_integrality projections_sum_norm_bound norm_lower_bound_polynomial_coefficients jet_extension_local
open matrix_entrywise_analytic_complex_structure_analytic_matrices (shift_le_out integer_cast_bound_at_level uniformly_expressible_family inner_product_of_Z_up proj_second_component)
open matrix_determinant_diophantine_approximation hiding joint_property_prop subring_sup_etale_patching existence_of_galois_span_family linear_independence_span_bound goal_g transfer_of_structure_between_domains
open matrix_quadratic_form_bounds (triplet_structure matrix_over chain_threshold_structure)

def transcendence_setup_transcendence_approximation_main {D : data_bundle_almost_complex_lattice_automorphic} {m : ℕ} (ρ : Fin D.n → sq_matrix m ℚ) (ψ : sq_matrix m ℚ) (z : sq_matrix m ℝ) (y : vec_2 D.n ℝ) : Prop :=
  (over_morphism_component_properties ψ * NormedSpace.exp ((Real.pi / 2) • ((2 : ℝ) • ∑ k, y k • over_morphism_component_properties (ρ k) + z))).PosDef
def antitone_cone_extension : Prop := ∀ D m ρ ψ a y z t e, quaternion_structure (D := D) (m := m) ρ ψ a y z t e → transcendence_setup_transcendence_approximation_main ρ ψ z y
def joint_property_prop : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) (α : sq_matrix D.n ℚ) (q : ℕ), irreducibility_and_nonzero D → D.matroid_isomorphism D α → q.Coprime 3 →
  IsIntegral ℤ (((q : ℚ) / 3) • (α - 1)) → over_morphism_component_properties α ∈ height_growth_structure D
def growth_bound_def : Prop := ∀ D, irreducibility_and_nonzero D → ∃ (J : _) (m : ℕ) (A : sq_matrix m ℤ) (e f : _), TransferData D J A e f
def lie_implies_decomposition : Prop := Lie.coefficient_valuation_transfer → growth_bound_def
def decomposition_implies_main_goals : Prop := growth_bound_def → stability_from_coprime_condition → stability_implies_membership → joint_property_prop ∧ matrix_determinant_diophantine_approximation.joint_property_prop

section
variable (D : data_bundle_almost_complex_lattice_automorphic) (y₀ : vec_2 D.n ℝ) (t : Fin 2 → sq_matrix D.n ℚ) (η : ℝ) (Γ : Subgroup (gl_int D.n)) (B T k : ℕ)
abbrev pair_nb_condition := Fin 2 → sq_matrix D.n ℚ → vec_2 D.n ℝ → ℂ
def holds_free_lattice_evaluation (P : Fin 2 → sq_matrix D.n ℚ → vec_2 D.n ℝ → Prop) : Prop := ∀ i l, morphism_data_spectral_diophantine_framework D B (t i) l → ∀ y ∈ symplectic_structure D (over_morphism_component_properties l), P i l y
def bounded_commutator_data (f : pair_nb_condition D) : Prop := holds_free_lattice_evaluation D t B (fun i l y => cell_lifting_data D l (f i l) ∧ ∀ γ ∈ Γ,
  f i (map_int_to_rat γ * l * map_int_to_rat γ⁻¹) (multiplicative_action_instance γ y) = D.twisted_determinant (integer_cast_bound_at_level D γ) y ^ k * f i l y) ∧
  ∀ l x, (∀ i, morphism_data_spectral_diophantine_framework D B (t i) (l i)) → contraction_condition_matrix_determinant_diophantine_approximation D y₀ t η T l x → f 0 (l 0) x = f 1 (l 1) x
def bounded_by_constant_descent_approximation_framework (f : pair_nb_condition D) (C : ℝ) : Prop := holds_free_lattice_evaluation D t B fun i l y => p_adic_norm_formula D k (f i l) y ≤ C
def nondegenerate_shift (v : vec_2 D.n ℝ → ℂ) : Prop := poly_degree_bound_structure D Γ 1 k v ∧ ∃ y ∈ D.X, v y ≠ 0
def compatible_family_truncated_gauge_approximation (β : ℝ) (F : pair_nb_condition D) : Prop := (∀ l x, (∀ i, morphism_data_spectral_diophantine_framework D B (t i) (l i)) → contraction_condition_matrix_determinant_diophantine_approximation D y₀ t η T l x → nonvanishing_up_to_scalar β fun i => F i (l i) x) ∧
  ∀ i l, morphism_data_spectral_diophantine_framework D B (t i) l → ∃ (m : ℕ) (φ : vec_2 D.n ℝ → Fin m → ℂ), m ≤ β ∧ Span D (symplectic_structure D (over_morphism_component_properties l)) (poly_degree_bound_structure D Γ l k) φ ∧
    ∀ y, integrality_conditions_main l y = y → multiplicative_submultiplicative D T y → F i l y ≠ 0 ∧ (nonvanishing_up_to_scalar β fun o : Option (Fin m) => o.elim (F i l y) (φ y)) ∧
      ∀ γ ∈ Γ, nonvanishing_up_to_scalar β ![F i (map_int_to_rat γ * l * map_int_to_rat γ⁻¹) (multiplicative_action_instance γ y), D.twisted_determinant (integer_cast_bound_at_level D γ) y ^ k * F i l y]
end
def universal_tuple_predicate (P : ℕ → ∀ D : data_bundle_almost_complex_lattice_automorphic, ℕ → (Fin 2 → sq_matrix D.n ℚ) → Subgroup (gl_int D.n) → ℕ → (ℕ → pair_nb_condition D → Prop) → Prop) : Prop :=
  ∀ η > 0, simplified_uniform_bound fun c D X y₀ t => ∀ Γ Y B, filtration_pair D Γ Y → P c D (X + Y) t Γ B (bounded_commutator_data D y₀ t η Γ B (B ^ c))
def approximation_property_descent_approximation_framework : Prop := universal_tuple_predicate fun c D X t Γ B T => ∀ k Z f, c ≤ k → (X + k + Z + 2) ^ c ≤ B → T k f → bounded_by_constant_descent_approximation_framework D t B k f 1 → ∃ u, poly_degree_bound_structure D Γ 1 k u ∧
  (∀ y ∈ D.X, p_adic_norm_formula D k u y ≤ c) ∧ holds_free_lattice_evaluation D t B fun i l y => section_data D Z y → p_adic_norm_formula D k (u - f i l) y ≤ 1 / 2
def main_implication_chain_descent_approximation_framework_2 : Prop := lie_algebra_padic_definitions → gl_n_over_l → ackermann_growth_bounds_3 → isomorphism_existence → joint_property_prop → bounded_element_norm_inequality → fixed_point_approximation_matrix_determinant_diophantine_approximation → one_step_reduction → approximation_property_descent_approximation_framework
def multiplicative_approximation : Prop := universal_tuple_predicate fun c D X t Γ B T => ∀ k k₀ (κ : ℕ) f u₀, c ≤ k₀ → (X + k + k₀ + κ + 2) ^ c ≤ B → T k f → bounded_by_constant_descent_approximation_framework D t B k f 1 →
  poly_degree_bound_structure D Γ 1 k₀ u₀ → (∀ y ∈ D.X, p_adic_norm_formula D k₀ u₀ y ≤ 1) → ∃ v, poly_degree_bound_structure D Γ 1 (k₀ + k) v ∧
    bounded_by_constant_descent_approximation_framework D t B (k₀ + k) (fun i l => u₀ * f i l - v) (Real.exp (-κ))
def combined_implication : Prop := approximation_property_descent_approximation_framework → step_5_property → multiplicative_approximation
def growth_bound_property_descent_approximation_framework : Prop := simplified_uniform_bound fun c D X _ t => ∀ B (Z k : ℕ) f, 0 < k → D.smooth_decay_condition f → holds_free_lattice_evaluation D t B fun _ l x => (∀ y ∈ symplectic_structure D (over_morphism_component_properties l), p_adic_norm_formula D k f y ≤ 1) →
  section_data D Z x → ∃ y ∈ symplectic_structure D (over_morphism_component_properties l), section_data D ((X + 2) ^ c) y ∧ p_adic_norm_formula D k f x ≤ (X + Z + 2) ^ (c * k) * p_adic_norm_formula D k f y
def growth_implication : Prop := lie_algebra_padic_definitions → isomorphism_existence → number_field_height_bounds_2 → growth_bound_property_descent_approximation_framework
def lub_bound_property : Prop := simplified_uniform_bound fun c D X _ t => ∀ B k₀, (X + 2) ^ c ≤ k₀ → ∃ u₀, nondegenerate_shift D (D.tag_of 3) k₀ u₀ ∧ (∀ y ∈ D.X, p_adic_norm_formula D k₀ u₀ y ≤ 1) ∧
  ∀ Γ Y k f (C : ℝ) i l, filtration_pair D Γ Y → morphism_data_spectral_diophantine_framework D B (t i) l → poly_degree_bound_structure D Γ l k f → (∃ C', ∀ y ∈ symplectic_structure D (over_morphism_component_properties l), p_adic_norm_formula D (k₀ + k) (u₀ * f) y ≤ C') ∧
    (0 < k → IsLUB (p_adic_norm_formula D k f '' symplectic_structure D (over_morphism_component_properties l)) C → ∃ y ∈ symplectic_structure D (over_morphism_component_properties l),
      C ≤ (B + Y + k₀ + k + 2) ^ (c * (k₀ + k)) * p_adic_norm_formula D (k₀ + k) (u₀ * f) y)
def main_conjecture_implies_product_sd_lower_bound : Prop := domain_regular_axiom → ackermann_growth_bounds_3 → self_referential_bounded_existence_a → property_with_bound → h_evaluation_property → step_5_property → growth_bound_property_descent_approximation_framework → good_data → product_evaluation_bound_matrix_determinant_diophantine_approximation → lub_bound_property
def good_triples_height : Prop := ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] (U V : Submodule ℂ E) (N : ℕ), Module.rank ℂ V ≤ N →
  (∀ u ∈ U, ∃ v ∈ V, (N + 2) * ‖u - v‖ ≤ ‖u‖) → Module.rank ℂ U ≤ N
def linear_dependence_property : Prop := universal_tuple_predicate fun c D X t Γ B T => ∀ k k₀ N (z : vec_2 D.n ℝ → Fin N → ℂ) (f : Fin (N + 1) → pair_nb_condition D), 0 < k → (X + 2) ^ c ≤ k₀ →
  (X + k + k₀ + 2) ^ c ≤ B → Span D D.X (poly_degree_bound_structure D Γ 1 (k₀ + k)) z → (∀ j, T k (f j) ∧ bounded_by_constant_descent_approximation_framework D t B k (f j) 1) →
    ∃ a : Fin (N + 1) → ℂ, a ≠ 0 ∧ holds_free_lattice_evaluation D t B fun i l y => ∑ j, a j * f j i l y = 0
def hypothesis_chain_1 : Prop := rank_transfer_property → multiplicative_approximation → lub_bound_property → good_triples_height → linear_dependence_property
def holomorphic_division_lemma_descent_approximation_framework_2 : Prop := ∀ e (Ω : Set (Fin e → ℂ)) f g, IsOpen Ω → IsPreconnected Ω → DifferentiableOn ℂ f Ω → DifferentiableOn ℂ g Ω →
  (∃ x ∈ Ω, g x ≠ (0 : ℂ)) → (∀ x ∈ Ω, ∃ C : ℝ, ∀ᶠ y in nhds x, ‖f y‖ ≤ C * ‖g y‖) →
    ∃ q, DifferentiableOn ℂ q Ω ∧ ∀ x ∈ Ω, f x = q x * g x
def subring_sup_etale_patching : Prop := universal_tuple_predicate fun c D X t Γ B T => ∀ k f, (X + k + 2) ^ c ≤ B → T k f → ∃ u w v, poly_degree_bound_structure D Γ 1 k u ∧ w ≤ (X + k + 2) ^ c ∧
  nondegenerate_shift D Γ w v ∧ holds_free_lattice_evaluation D t B fun i l y => v y ≠ 0 → u y = f i l y
def long_hypothesis_chain_1 : Prop := joint_property_prop → property_with_bound → h_evaluation_property → existence_of_spanning_family_with_growth_bound → dense_matrix_existence → rank_transfer_property → vanishing_on_orbit_implies_zero → lub_bound_property → linear_dependence_property → adjoin_power_membership → holomorphic_division_lemma_descent_approximation_framework_2 → subring_sup_etale_patching
def linear_independent_span_extension : Prop := ∀ η > 0, simplified_uniform_bound fun c D X y₀ t => ∀ Γ Y B k β F, filtration_pair D Γ Y → (X + Y + k + 2) ^ c ≤ B → 0 ≤ β →
  compatible_family_truncated_gauge_approximation D y₀ t η Γ B (B ^ c) k β F → ∃ (r : ℕ) (z : vec_2 D.n ℝ → Fin r → ℂ) (w : ℕ) (v : _), LinearIndependent ℂ (fun i (y : D.X) => z y i) ∧
    Span D D.X (poly_degree_bound_structure D Γ 1 k) z ∧ w ≤ (X + Y + k + 2) ^ c ∧ nondegenerate_shift D Γ w v ∧ ∀ l y, morphism_data_spectral_diophantine_framework D B (t 0) l → integrality_conditions_main l y = y → multiplicative_submultiplicative D B y → v y ≠ 0 →
      nonvanishing_up_to_scalar ((B + β + 2) ^ c) fun o : Option (Fin r) => o.elim (F 0 l y) (z y)
def hypothesis_chain_3 : Prop := joint_property_prop → property_with_bound → h_evaluation_property → vanishing_on_orbit_implies_zero → subring_sup_etale_patching → null_space_span_bound_patching_and_fixed_points → linear_independent_span_extension
def hypothesis_chain_4 : Prop := matrix_quadratic_form_bounds.divisibility_base_property → symmetric_nonempty_conjecture → submodule_membership_bound_matrix_determinant_diophantine_approximation → bounded_theta_coordinate_condition → group_action_theta_compatibility → twist_bound_statement → dense_matrix_existence → rank_transfer_property → vanishing_on_orbit_implies_zero → linear_independent_span_extension → definable_lattice_transfer → inductive_span_step

structure structure_equiv_lift (D : data_bundle_almost_complex_lattice_automorphic) (t : Fin 2 → sq_matrix D.n ℚ) where
  H : Fin 2 → data_bundle_almost_complex_lattice_automorphic
  φ : ∀ i, Matrix (Fin D.n) (Fin (H i).n) ℚ
  c : Fin 2 → vec_2 D.n ℝ
  y : ∀ i, vec_2 (H i).n ℝ
  s : ∀ i, Fin 2 → sq_matrix (H i).n ℚ
  ok : ∀ i, algebra_homomorphism_data D (t i) (H i) (φ i) (c i) ∧ involutive_structure (H i) (y i) (s i) ∧ ∀ j, ∃ H' φ' c', algebra_homomorphism_data (H i) (s i j) H' φ' c'
def main_existence_statement_descent_approximation_framework : Prop := ∀ D₀ y₀ t₀, main_hypothesis_bundle_derivations_valuations_frobenius D₀ y₀ t₀ → ∃ W : structure_equiv_lift D₀ t₀, ∀ n, ∃ (c : ℕ) (q : ℚ) (η : ℝ), 0 < η ∧ ∀ D ι X t B, irreducibility_and_nonzero D → D.n ≤ n →
  theta_functoriality D₀ D ι X X → root_system_parameters D ι t₀ t → ∃ g ≤ c, ∃ (α : Fin 2 → sq_matrix D.n ℚ → sq_matrix D.n ℚ)
    (r : Fin 2 → sq_matrix D.n ℚ → Fin D.n → matrix_over g ℚ) (τ : Fin 2 → sq_matrix D.n ℚ → vec_2 D.n ℝ → triplet_structure g),
    (∀ l T x, (∀ i, morphism_data_spectral_diophantine_framework D B (t i) (l i)) → contraction_condition_matrix_determinant_diophantine_approximation D (integrality_conditions_main ι y₀) t η T l x →
      ∃ φ, delta_approximation_relation ((X + B + T + 2) ^ c) (τ 0 (l 0) x) (τ 1 (l 1) x) φ) ∧ ∀ i l, morphism_data_spectral_diophantine_framework D B (t i) l → admissible_automorphism D B (α i l) ∧
      l * α i l = α i l * t i ∧ transfer_structure_embedding_tower_proportionality D l (r i l) (τ i l) ((X + B + 2) ^ c) q ∧ (∀ γ ∈ D.tag_of 3, ∀ T y, integrality_conditions_main l y = y → section_data D T y →
        ∃ φ, delta_approximation_relation ((X + B + T + 2) ^ c) (τ i l y) (τ i (map_int_to_rat γ * l * map_int_to_rat γ⁻¹) (multiplicative_action_instance γ y)) φ) ∧ ∀ H φ ι' s B' j l',
        algebra_homomorphism_data D l H φ (integrality_conditions_main (α i l * ι) (W.c i)) → denominators_bounded_by 1 φ → φ * ι' = α i l * ι * W.φ i → theta_functoriality (W.H i) H ι' B' B' → root_system_parameters H ι' (W.s i) s →
        morphism_data_spectral_diophantine_framework H B' (s j) l' → ∃ d ≤ (X + B + B' + 2) ^ c,
          good_element_structure_valuation_integral_closure_convergence D l (τ i l) D.tag_of ((fun x => integrality_conditions_main φ x + integrality_conditions_main (α i l * ι) (W.c i)) '' symplectic_structure H (over_morphism_component_properties l')) d
def galois_conjugate_height_transfer : Prop := ∀ g, chain_threshold_structure fun M => ∀ n q p b c₁, ∃ c : ℕ, ∀ (D : data_bundle_almost_complex_lattice_automorphic) l l' r r' τ τ' B B₀ 𝒥 h_j_2 γ φ y, D.n ≤ n → irreducibility_and_nonzero D →
  |(transpose_relation D.L ℤ).det| ≤ (B : ℕ) → matrix_factorization_of_submodule D.L D.y₀ D.y₀ B₀ → transfer_structure_embedding_tower_proportionality (g := g) D l r τ B q → transfer_structure_embedding_tower_proportionality D l' r' τ' B q → γ ∈ D.tag_of 3 → integrality_conditions_main l y = y →
  integrality_conditions_main l' (multiplicative_action_instance γ y) = multiplicative_action_instance γ y → multiplicative_submultiplicative D B y → delta_approximation_relation B (τ y) (τ' (multiplicative_action_instance γ y)) φ → 𝒥 y ≠ 0 → h_j_2 (multiplicative_action_instance γ y) ≠ 0 → (∀ T ≥ (B + 2) ^ c₁,
    height_bound_sum_elim D τ B₀ p b 𝒥 y T ((T + 2) ^ c₁) ∧ height_bound_sum_elim D τ' B₀ p b h_j_2 (multiplicative_action_instance γ y) T ((T + 2) ^ c₁)) →
  nonvanishing_up_to_scalar ((B + 2) ^ c) (Sum.elim (trace_sequence D τ' M b h_j_2 (multiplicative_action_instance γ y)) (D.twisted_determinant (integer_cast_bound_at_level D γ) y ^ p • trace_sequence D τ M b 𝒥 y))
def hypothesis_chain_5 : Prop := spectral_and_orbit_bound → bounded_theta_coordinate_condition → submodule_membership_bound_matrix_determinant_diophantine_approximation → def_conjecture_hypothesis_coercions_4 → galois_conjugate_height_transfer
def quadratic_form_transfer : Prop := ∀ q' : ℚ, universal_analytic_vector_field_property fun c q D g l r τ B => ∀ l' (H : data_bundle_almost_complex_lattice_automorphic) φ z, symplectic_structure D (over_morphism_component_properties l') ⊆ symplectic_structure D (over_morphism_component_properties l) → D.matroid_isomorphism D l' → l' * l' = 1 →
  denominators_bounded_by B l' → algebra_homomorphism_data D l' H φ z → denominators_bounded_by 1 φ → φᵀ * transpose_relation D.L ℚ * φ = q' • transpose_relation H.L ℚ →
    transfer_structure_embedding_tower_proportionality (g := g) H 1 (fun k => ∑ i, φ i k • r i) (fun x => τ (integrality_conditions_main φ x + z)) ((B + 2) ^ c) (q * q')
def jacobian_power_bound : Prop := ∀ n g, ∃ N > 0, ∀ (D : data_bundle_almost_complex_lattice_automorphic) l r τ B q (p b : ℕ) 𝒥 (C : ℝ), D.n ≤ n → irreducibility_and_nonzero D → transfer_structure_embedding_tower_proportionality (g := g) D l r τ B q → D.smooth_decay_condition 𝒥 →
  (∃ H φ z, algebra_homomorphism_data D l H φ z) → 0 < C → (∀ y ∈ symplectic_structure D (over_morphism_component_properties l), ‖𝒥 y‖ ^ 2 * inner_product_of_Z_up D y ^ p = C * ((τ y).map im).det ^ b) → section_retraction_structure D l τ (N * p) (N * b) (𝒥 ^ N)
def lattice_reduction_property_descent_approximation_framework : Prop := ∀ D₀ t₀ H₀ φ₀ c₀, irreducibility_and_nonzero D₀ → D₀.matroid_isomorphism D₀ t₀ → t₀ * t₀ = 1 → algebra_homomorphism_data D₀ t₀ H₀ φ₀ c₀ → ∀ n, ∃ (c : ℕ) (q' : ℚ),
  ∀ D ι X t B α l, irreducibility_and_nonzero D → D.n ≤ n → theta_functoriality D₀ D ι X X → root_system_parameters D ι (fun _ => t₀) (fun _ => t) → admissible_automorphism D B α → l * α = α * t → ∃ H φ ι',
    algebra_homomorphism_data D l H φ (integrality_conditions_main (α * ι) c₀) ∧ denominators_bounded_by 1 φ ∧ φ * ι' = α * ι * φ₀ ∧ theta_functoriality H₀ H ι' ((X + B + 2) ^ c) ((X + B + 2) ^ c) ∧
    φᵀ * transpose_relation D.L ℚ * φ = q' • transpose_relation H.L ℚ ∧ D.matroid_isomorphism D l ∧ l * l = 1 ∧ denominators_bounded_by ((X + B + 2) ^ c) l ∧
    (∀ Γ Y, filtration_pair D Γ Y → ∃ Γ', filtration_pair H Γ' ((X + Y + B + 2) ^ c) ∧ (∀ γ ∈ Γ, map_int_to_rat γ * l = l * map_int_to_rat γ → ∃ γ', map_int_to_rat γ * φ = φ * map_int_to_rat γ' ∧
      multiplicative_action_instance γ (integrality_conditions_main (α * ι) c₀) = integrality_conditions_main (α * ι) c₀) ∧ ∀ γ', γ' ∈ Γ' ↔ ∃ γ ∈ Γ, map_int_to_rat γ * φ = φ * map_int_to_rat γ' ∧ map_int_to_rat γ * l = l * map_int_to_rat γ) ∧
    ∀ y ∈ H.X, ∀ T, (multiplicative_submultiplicative H T y → multiplicative_submultiplicative D ((X + B + T + 2) ^ c) (integrality_conditions_main φ y + integrality_conditions_main (α * ι) c₀)) ∧
      (multiplicative_submultiplicative D T (integrality_conditions_main φ y + integrality_conditions_main (α * ι) c₀) → multiplicative_submultiplicative H ((X + B + T + 2) ^ c) y)
def padic_prop_statement : Prop := ∀ n (q' : ℚ), ∃ p q : ℕ, 0 < p ∧ 0 < q ∧ ∀ (D H : data_bundle_almost_complex_lattice_automorphic) l φ z, D.n ≤ n → irreducibility_and_nonzero D → D.matroid_isomorphism D l → l * l = 1 →
  algebra_homomorphism_data D l H φ z → φᵀ * transpose_relation D.L ℚ * φ = q' • transpose_relation H.L ℚ → (∀ f', H.smooth_decay_condition f' ↔ ∃ f, D.smooth_decay_condition f ∧ ∀ y ∈ H.X, f' y = f (integrality_conditions_main φ y + z)) ∧
    ∃ j ∈ H.tempered_analytic_functions, (fun y => (j y)⁻¹) ∈ H.tempered_analytic_functions ∧ ∀ y ∈ H.X, ‖j y‖ ^ 2 * inner_product_of_Z_up H y ^ q = inner_product_of_Z_up D (integrality_conditions_main φ y + z) ^ p ∧
      ∀ γ ∈ D.tag_of 3, ∀ γ', map_int_to_rat γ * φ = φ * map_int_to_rat γ' → map_int_to_rat γ * l = l * map_int_to_rat γ →
        j (multiplicative_action_instance γ' y) * D.twisted_determinant (integer_cast_bound_at_level D γ) (integrality_conditions_main φ y + z) ^ p = H.twisted_determinant (integer_cast_bound_at_level H γ') y ^ q * j y
def hypothesis_chain_6 : Prop := lie_algebra_padic_definitions → domain_regular_axiom → gl_n_over_l → ackermann_growth_bounds_3 → spectral_and_orbit_bound → bounded_rational_solution_existence_bounded_complex_field_properties → field_adjoin_span_bound_property → property_with_bound → h_evaluation_property → joint_property_prop → lattice_reduction_property_descent_approximation_framework ∧ padic_prop_statement
def existence_of_galois_span_family : Prop := uniform_bound_with_transfer main_hypothesis_bundle_derivations_valuations_frobenius (fun τ : ℕ × ℝ => 0 < τ.1 ∧ 0 < τ.2) fun c τ D X y₀ t => ∀ M k B T, 0 < M → 3 ∣ M →
  ∃ F, compatible_family_truncated_gauge_approximation D y₀ t τ.2 (D.tag_of M) B T (τ.1 * k) ((X + M + k + B + T + 2) ^ c) F
def long_hypothesis_chain_2 : Prop := matrix_quadratic_form_bounds.divisibility_base_property → symmetric_nonempty_conjecture → joint_property_prop → main_existence_statement_descent_approximation_framework → theta_norm_determinant_power_relation → jacobian_power_bound → nonvanishing_scalar_existence → submodule_membership_bound_matrix_determinant_diophantine_approximation → bounded_theta_coordinate_condition → galois_conjugate_height_transfer → lattice_reduction_property_descent_approximation_framework → padic_prop_statement → quadratic_form_transfer → exists_auxiliary_structure → inductive_span_step → existence_of_galois_span_family
def linear_independence_span_bound : Prop := uniform_bound_with_transfer main_hypothesis_bundle_derivations_valuations_frobenius (fun w₀ : ℕ => 0 < w₀) fun c w₀ D X _ t => ∀ M w B, 0 < M → 3 ∣ M → w₀ ∣ w →
  ∃ (r : ℕ) (z : vec_2 D.n ℝ → Fin r → ℂ) (w' : ℕ) (v : _), LinearIndependent ℂ (fun i (y : D.X) => z y i) ∧ Span D D.X (D.symplectic_change_of_basis M w) z ∧
    w' ≤ (X + M + w + 2) ^ c ∧ nondegenerate_shift D (D.tag_of M) w' v ∧ ∀ l y, morphism_data_spectral_diophantine_framework D B (t 0) l → integrality_conditions_main l y = y → multiplicative_submultiplicative D B y → v y ≠ 0 → z y ≠ 0 →
      nonvanishing_up_to_scalar ((X + M + w + B + 2) ^ c) (z y)
def medium_hypothesis_chain_1 : Prop := existence_of_galois_span_family → linear_independent_span_extension → linear_independence_span_bound
def auxiliary_prop_b : Prop := simplified_uniform_bound fun c D X y₀ _ => ∀ Γ Y k v, filtration_pair D Γ Y → nondegenerate_shift D Γ k v → ∃ α, admissible_automorphism D ((X + Y + k + 2) ^ c) α ∧ v (integrality_conditions_main α y₀) ≠ 0
def auxiliary_prop_c : Prop := ∀ n, ∃ c : ℕ, ∀ (D D' : data_bundle_almost_complex_lattice_automorphic) p (N : ℕ), D.n ≤ n → irreducibility_and_nonzero D → irreducibility_and_nonzero D' → theta_functoriality D' D p N N → |(transpose_relation D'.L ℤ).det| ≤ N →
  ∃ (q : ℕ) (j : vec_2 D'.n ℝ → ℂ), 0 < q ∧ q ≤ (N + 2) ^ c ∧ D'.smooth_decay_condition j ∧ (∀ y ∈ D'.X, j y ≠ 0) ∧ (∀ M w f, D.symplectic_change_of_basis M w f →
    D'.symplectic_change_of_basis (M * q) (D.n / D'.n * w) fun y => j y ^ w * f (integrality_conditions_main p y)) ∧ ∀ M w r (z : vec_2 D.n ℝ → Fin r → ℂ) Δ M' k f, embedding_data_automorphic_transfer_framework D M w z Δ →
      0 < M' → D'.symplectic_change_of_basis M' (D.n / D'.n * w * k) f → Int D'.X Set.univ k f fun y => j y ^ w • z (integrality_conditions_main p y)
def goal_g : Prop := ∀ S, matrix_determinant_diophantine_approximation.extension_rank_statement → vanishing_on_orbit_implies_zero → linear_independence_span_bound → theta_condition S → cross_domain_galois_bound S → matrix_determinant_diophantine_approximation.algebraic_closure → lam_power_invariance_axioms → weight_distribution_existence → comparison_with_auxiliary_multiplier → lift_property_through_extension → matrix_determinant_diophantine_approximation.transfer_property_matrix_determinant_diophantine_approximation → auxiliary_prop_b → auxiliary_prop_c → matrix_determinant_diophantine_approximation.parametric_transfer_property S

end almost_complex_lattice_automorphic.descent_approximation_framework
