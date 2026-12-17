import Proofs.bounded_resolution
import Proofs.bounded_complex_properties
import Proofs.hilbert_irred_kolmogorov
import Proofs.smoothness_elimination_density
import Proofs.analytic_convergence_rigidity

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.irreducible_triple_structure
open almost_complex_lattice_automorphic almost_complex_lattice_automorphic.data_bundle_almost_complex_lattice_automorphic Matrix MvPolynomial Filter Topology
open matrix_quadratic_form_bounds (valid_params_probabilistic_independence_bounds)
open W (irreducibility_and_nonzero theta_functoriality derivation_as_end integrality_conditions_main over_morphism_component_properties)
open matrix_determinant_diophantine_approximation (poly_degree_bound_structure filtration_pair Span)
open galois_descent_framework (compatible_data matrix_inverse_data cartan_matrix_condition degree_bound_transfer idempotent_projection full_point rational_hat_eval)

def contraction_like_map {κ : Type} (b : ℕ) (x : κ → ℂ) : Prop := x ≠ 0 ∧ ∃ s : ℂ, s ≠ 0 ∧ ∀ i, vanishing_ideal_cone_geometry b (s * x i)
section
variable (F : ℕ → ℕ) (D : data_bundle_almost_complex_lattice_automorphic) {κ : Type} {r : ℕ}
def main_structure_valuation_subgroup_factorization (B : ℕ) (y : vec_2 D.n ℝ) : Prop := D.matrix_entrywise_bounded_analytic y ∧ coordinate_integrality ℝ B y
def Val (R : ℕ) (u : vec_2 D.n ℝ → κ → ℂ) : Prop := ∀ B ≥ R, ∀ y, main_structure_valuation_subgroup_factorization D B y → contraction_like_map (F B) (u y)
def alternating_bilinear_trace_nondegenerate (f : vec_2 D.n ℝ → κ → ℂ) : Prop := LinearIndependent ℂ fun i (y : D.X) => f y i
def data_structure_height_bounds_and_theta_series_approximation [Fintype κ] (k : ℕ) (u : vec_2 D.n ℝ → κ → ℂ) : Prop := 0 < k ∧ ∀ j f, D.symplectic_change_of_basis 3 (k * j) f → ∃ C : ℝ, ∀ y ∈ D.X, ‖f y‖ ≤ C * ‖u y‖ ^ j
structure good_bound_structure_approximation_hypotheses_valuation_definitions (R : ℕ) : Prop where
  sd : bounded_integral_element_bounded_integrality D R
  dim : ∀ B ≥ R, ∀ Γ k n (f : _ → Fin n → ℂ), filtration_pair D Γ B → (∀ i, poly_degree_bound_structure D Γ 1 k (f · i)) → alternating_bilinear_trace_nondegenerate D f → n ≤ F B * (k + 1) ^ derivation_as_end D
  bounded_vanishing_extends : ∀ B ≥ R, ∀ Γ, ∀ k ≤ B, ∀ f, filtration_pair D Γ B → poly_degree_bound_structure D Γ 1 k f → (∀ y, main_structure_valuation_subgroup_factorization D (F B) y → f y = 0) → ∀ y ∈ D.X, f y = 0
  gen : ∀ B ≥ R, ∀ M, OpSubgroupStructure M B → bounded_group_generation D M (F B)
structure approximation_data_approximation_hypotheses_valuation_definitions_2 (B : ℕ) (Γ : Subgroup (gl_int D.n)) (k : ℕ) (u : vec_2 D.n ℝ → Fin r → ℂ) : Prop where
  sz : filtration_pair D Γ (F B) ∧ k + r ≤ F B ∧ Val F D B u
  theta_specialization : (∀ i, poly_degree_bound_structure D Γ 1 k (u · i)) ∧ data_structure_height_bounds_and_theta_series_approximation D k u
  sep : ∀ x ∈ D.X, ∀ x' ∈ D.X, valid_params_probabilistic_independence_bounds (u x) (u x') → ∃ γ ∈ Γ, x' = multiplicative_action_instance γ x
def eventually_has_approximation_data (R : ℕ) : Prop := ∀ B ≥ R, ∀ M, OpSubgroupStructure M B → ∃ Γ ≤ D.tag_of M, ∃ k r u, approximation_data_approximation_hypotheses_valuation_definitions_2 (r := r) F D B Γ k u
def good_eta_pair (M w : ℕ) {r : ℕ} (η : vec_2 D.n ℝ → Fin r → ℂ) : Prop := alternating_bilinear_trace_nondegenerate D η ∧ almost_complex_lattice_automorphic.good_tuple_structure_polynomial_representation_and_determinant_solvers.p_adic_condition D M η w
def compatibility_condition_extension_data_boundedness (P : ∀ (_ _ : ℕ) {r : ℕ}, (vec_2 D.n ℝ → Fin r → ℂ) → Prop) (R : ℕ) : Prop := ∀ B ≥ R, ∀ M m, OpSubgroupStructure M B → 0 < m → m ≤ B →
  ∃ (w r : ℕ) (η : _ → Fin r → ℂ), m ∣ w ∧ w + r ≤ F B ∧ P M w η ∧ Val F D B η
def approx_pair_polynomial_approximation_bounds_2 (c : vec_2 D.n ℝ) (α : sq_matrix D.n ℚ) : Prop := degree_bound_transfer D α ∧ over_morphism_component_properties α ∈ W.height_growth_structure D ∧ integrality_conditions_main α c = c ∧ ∃ (O : ValuationSubring ℂ) (π : ℂ), π ≠ 0 ∧
  O.valuation π < 1 ∧ LinearMap.range (D.pm c).mulVecLin ≤ ⨆ l, ⨆ _ : O.valuation l = O.valuation π,
    Module.End.eigenspace (galois_descent_framework.le_pow_base_bound D α).mulVecLin l
def denominable_element (R : ℕ) : Prop := ∃ t, ∀ B ≥ R, (∀ Γ, ∀ k ≤ B, ∀ f, filtration_pair D Γ B → poly_degree_bound_structure D Γ 1 k f → (∀ l y, matrix_determinant_diophantine_approximation.morphism_data_spectral_diophantine_framework D (F B) t l → integrality_conditions_main l y = y →
    W.multiplicative_submultiplicative D (F B) y → f y = 0) → ∀ y ∈ D.X, f y = 0) ∧ ∀ M, OpSubgroupStructure M B → ∃ w, (∀ r (z : _ → Fin r → ℂ), alternating_bilinear_trace_nondegenerate D z → Span D D.X (D.symplectic_change_of_basis M w) z →
  W.embedding_data_automorphic_transfer_framework D M w z (F B)) ∧ ∀ B' ≥ B, ∃ (r : ℕ) (z : _ → Fin r → ℂ) (w' : ℕ) (v : _), alternating_bilinear_trace_nondegenerate D z ∧ Span D D.X (D.symplectic_change_of_basis M w) z ∧ w' ≤ F B ∧
    descent_approximation_framework.nondegenerate_shift D (D.tag_of M) w' v ∧ ∀ l y, matrix_determinant_diophantine_approximation.morphism_data_spectral_diophantine_framework D B' t l → integrality_conditions_main l y = y → W.multiplicative_submultiplicative D B' y → v y ≠ 0 → contraction_like_map (F B') (z y)
def valuation_existence_approximation_hypotheses_valuation_definitions (R : ℕ) : Prop := ∀ B ≥ R, ∀ M, OpSubgroupStructure M B → ∃ (w r : ℕ) (z : _ → Fin r → ℂ), W.embedding_data_automorphic_transfer_framework D M w z (F B) ∧ Val F D B z
def transcendence_period_bounds (K : ℂ → Prop) (j : ℕ) (η : vec_2 D.n ℝ → Fin r → ℂ) (f : vec_2 D.n ℝ → κ → ℂ) : Prop := ∃ (t : ℂ) (P : κ → MvPolynomial (Fin r) ℂ),
  t ≠ 0 ∧ ∀ i, (P i).IsHomogeneous j ∧ (∀ m, K ((P i).coeff m)) ∧ ∀ y ∈ D.X, f y i = t * eval (η y) (P i)
def deriv_coefficient_vanishing (a : ℕ) (θ : vec_2 D.n ℝ → κ → ℂ) (y : vec_2 D.n ℝ) (I : Fin a → κ) : ℂ := ∏ l, θ y (I l)
end
variable (F : ℕ → ℕ)

def inductive_step_or_descent : Prop := ∀ D R, bounded_integral_element_bounded_integrality D R → irreducibility_and_nonzero D → (∃ g m, Nonempty (automorphic_forms_lie_algebra.group_action_separation_structure D.L D.y₀ g m)) ∨
  ∃ D' ι, bounded_integral_element_bounded_integrality D' (F R) ∧ irreducibility_and_nonzero D' ∧ neighborhood_structure (F R) ι ∧ theta_functoriality D D' ι (F R) (F R) ∧ denominable_element F D' (F R)
def conditional_termination : Prop := ∀ D R, bounded_integral_element_bounded_integrality D R → irreducibility_and_nonzero D → (∃ g m, Nonempty (automorphic_forms_lie_algebra.group_action_separation_structure D.L D.y₀ g m)) → eventually_has_approximation_data F D R
def unconditional_main_result_approximation_hypotheses_valuation_definitions : Prop := ∀ D R, bounded_integral_element_bounded_integrality D R → irreducibility_and_nonzero D → good_bound_structure_approximation_hypotheses_valuation_definitions F D R
def pointwise_valuation_closure : Prop := ∀ D R y, bounded_integral_element_bounded_integrality D R → W.multiplicative_submultiplicative D R y → (∃ γ ∈ D.tag_of 3, main_structure_valuation_subgroup_factorization D (F R) (multiplicative_action_instance γ y)) ∧
  ∀ α, D.matroid_isomorphism D α → neighborhood_structure R α → neighborhood_structure R α⁻¹ → W.multiplicative_submultiplicative D (F R) (integrality_conditions_main α y)
def orthogonal_decomposition_approximation_hypotheses_valuation_definitions : Prop := ∀ D R, bounded_integral_element_bounded_integrality D R → ∃ (m : ℕ) (E : Fin m → data_bundle_almost_complex_lattice_automorphic) (π : ∀ j, Matrix (Fin (E j).n) (Fin D.n) ℚ)
  (ι : ∀ j, Matrix (Fin D.n) (Fin (E j).n) ℚ), (∀ j, bounded_integral_element_bounded_integrality (E j) (F R) ∧ irreducibility_and_nonzero (E j) ∧ neighborhood_structure (F R) (π j) ∧ neighborhood_structure (F R) (ι j) ∧ D.Hom (E j) (π j) ∧
    π j * ι j = 1 ∧ ∀ i, i ≠ j → π i * ι j = 0) ∧ ∀ y ∈ D.X, ∑ j, integrality_conditions_main (ι j * π j) y = y

def schmidt_subspace_theorem_analytic_homogeneous_polynomial_framework : Prop := ∀ (e Δ : ℕ) (Y κ : Type) [Fintype κ] (X : Set Y) (z : Y → κ → ℂ), let V := fun P => ∀ y ∈ X, eval (z y) P = 0
  (∀ j j' (P P' : MvPolynomial κ ℂ), P.IsHomogeneous j → P'.IsHomogeneous j' → V (P * P') → V P ∨ V P') →
  (∀ j n (P : Fin n → MvPolynomial κ ℂ), (∀ i, (P i).IsHomogeneous j) → LinearIndependent ℂ (fun i (y : X) => eval (z y) (P i)) →
    n ≤ Δ * (j + 1) ^ e) → (∃ L : Matrix (Fin (e + 1)) κ ℂ, W.is_good_basis X fun y => L *ᵥ z y) → ∀ x,
  (∀ j ≤ Δ * (e + 1) ^ e, ∀ P, P.IsHomogeneous j → V P → eval x P = 0) → ∀ j P, P.IsHomogeneous j → V P → eval x P = 0
def def_conjecture_hypothesis_coercions_4 : Prop := ∀ (σ : Type) [Fintype σ] R (S : (σ → ℂ) → Prop) x, growth_param_conditions R → Fintype.card σ ≤ R → complex_invariance R S → S x →
  (∀ᶠ x' in 𝓝[≠] x, ¬ S x') → coordinate_integrality ℂ (A 15 R) x
def bounded_coefficient_growth : Prop := ∀ (n : ℕ) (l : Fin n → ℂ) (f : (Fin n → ℂ) → ℂ) (O : ValuationSubring ℂ) (π a : ℂ), π ≠ 0 → O.valuation π < 1 →
  (∀ i, O.valuation (l i) = O.valuation π) → AnalyticAt ℂ f 0 → (∀ᶠ v in 𝓝 0, f (l * v) = a * f v) →
  (a = 1 → ∀ᶠ v in 𝓝 0, f v = f 0) ∧ (O.valuation a = O.valuation π → ∀ᶠ v in 𝓝 0, f v = fderiv ℂ f 0 v)
def proportional_tuple_existence : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) Γ Y k r (a b : _ → Fin r → ℂ), filtration_pair D Γ Y → (∀ i, poly_degree_bound_structure D Γ 1 k (a · i) ∧ poly_degree_bound_structure D Γ 1 k (b · i)) → data_structure_height_bounds_and_theta_series_approximation D k b →
  (∀ y ∈ D.X, ∀ i j, a y i * b y j = a y j * b y i) → ∃ t : ℂ, ∀ y ∈ D.X, a y = t • b y
def homogeneous_polynomial_ratio_decomposition : Prop := ∀ G (D : data_bundle_almost_complex_lattice_automorphic) B Γ k r (u : _ → Fin r → ℂ) j f, approximation_data_approximation_hypotheses_valuation_definitions_2 G D B Γ k u → poly_degree_bound_structure D Γ 1 (k * j) f → W.Int D.X Set.univ j f u ∧
  ∃ (i : ℕ) (P Q : MvPolynomial _ ℂ), P.IsHomogeneous (i + j) ∧ Q.IsHomogeneous i ∧ (∃ y ∈ D.X, eval (u y) Q ≠ 0) ∧
    ∀ y ∈ D.X, f y * eval (u y) Q = eval (u y) P
def invertible_scaling_element_exists_approximation_hypotheses_valuation_definitions : Prop := ∀ D R c, bounded_integral_element_bounded_integrality D R → main_structure_valuation_subgroup_factorization D R c → ∃ α, neighborhood_structure (F R) α ∧ neighborhood_structure (F R) α⁻¹ ∧ approx_pair_polynomial_approximation_bounds_2 D c α

def for_all_lie_algebras (P : ∀ D : data_bundle_almost_complex_lattice_automorphic, ℕ → Prop) : Prop := ∀ D R, good_bound_structure_approximation_hypotheses_valuation_definitions F D R → P D R
def lie_algebra_valuation_implication : Prop := for_all_lie_algebras F fun D R => denominable_element F D R → valuation_existence_approximation_hypotheses_valuation_definitions (iterate_99 F) D R
def domain_transfer_to : Prop := ∀ D D' ι R, bounded_integral_element_bounded_integrality D R → bounded_integral_element_bounded_integrality D' R → irreducibility_and_nonzero D → irreducibility_and_nonzero D' → neighborhood_structure R ι → theta_functoriality D D' ι R R → valuation_existence_approximation_hypotheses_valuation_definitions F D' R → eventually_has_approximation_data (iterate_99 F) D R
def direct_sum_construction : Prop := orthogonal_decomposition_approximation_hypotheses_valuation_definitions F → self_referential_property F → (∀ D R, bounded_integral_element_bounded_integrality D R → irreducibility_and_nonzero D → good_bound_structure_approximation_hypotheses_valuation_definitions F D R ∧ eventually_has_approximation_data F D R) → ∀ D R, bounded_integral_element_bounded_integrality D R → good_bound_structure_approximation_hypotheses_valuation_definitions (iterate_99 F) D R ∧ eventually_has_approximation_data (iterate_99 F) D R
def rational_pullback_bounds_axioms : Prop := for_all_lie_algebras F fun D R => eventually_has_approximation_data F D R → compatibility_condition_extension_data_boundedness (iterate_99 F) D (good_eta_pair D) R
def valuation_extension_with_polynomial_constraints : Prop := for_all_lie_algebras F fun D R => ∀ B ≥ R, ∀ M w r (η : _ → Fin r → ℂ) j s (f : _ → Fin s → ℂ), OpSubgroupStructure M B → w + r + j + s ≤ B → good_eta_pair D M w η →
  Val F D B η → (∀ i, D.symplectic_change_of_basis M (w * j) (f · i)) → data_structure_height_bounds_and_theta_series_approximation D (w * j) f → Val F D B f → transcendence_period_bounds D (vanishing_ideal_cone_geometry (iterate_99 F B)) j η f
def jacobian_determinant_bound_group_action_analytic_solution : Prop := for_all_lie_algebras F fun D R => compatibility_condition_extension_data_boundedness F D (good_eta_pair D) R → ∀ B ≥ R, ∀ M w r (η : _ → Fin r → ℂ) β, OpSubgroupStructure M B → w + r ≤ B → good_eta_pair D M w η →
  Val F D B η → W.cartan_matrix_condition D β → transcendence_period_bounds D (vanishing_ideal_cone_geometry (iterate_99 F B)) (w * (derivation_as_end D + 1) + 1) η fun y I => W.taylor_determinant D β (fun x => η x ∘ I) y ^ w
def base_property_from_nonvanishing_cover_approximation_hypotheses_valuation_definitions : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) M w r (η : _ → Fin r → ℂ) (T : Finset (Fin r)), 0 < M → 3 ∣ M → good_eta_pair D M w η →
  (∀ i ∈ T, matrix_entrywise_analytic_complex_structure_analytic_matrices.shift_le_out D w (η · i)) → (∀ y ∈ D.X, ∃ i ∈ T, η y i ≠ 0) → D.Base M η (T.image ({·}))
def double_functor_transfer : Prop := for_all_lie_algebras F fun D R => compatibility_condition_extension_data_boundedness F D (good_eta_pair D) R → compatibility_condition_extension_data_boundedness (iterate_99 (iterate_99 F)) D cartan_matrix_condition R

def conclusion_holds (P : ∀ (D D' : data_bundle_almost_complex_lattice_automorphic) (_ : Matrix (Fin D'.n) (Fin D.n) ℚ) (_ : vec_2 D'.n ℝ), ℕ → ℕ → Prop) : Prop :=
  ∀ D D' α z M' R, bounded_integral_element_bounded_integrality D R → bounded_integral_element_bounded_integrality D' R → OpSubgroupStructure M' R → neighborhood_structure R α → coordinate_integrality ℝ R z → compatible_embedding_structure D D' α z → P D D' α z M' R
def strong_lift_property : Prop := conclusion_holds fun D D' α z M' R => ∃ Γ, filtration_pair D Γ (F R) ∧ ∀ γ ∈ Γ, ∃ γ' ∈ D'.tag_of M', multiplicative_action_instance γ' z = z ∧
  ∀ y ∈ D.X, ∀ x, integrality_conditions_main (int_vec_to_rat γ' * α - α * int_vec_to_rat γ) (ad D.L ℝ y *ᵥ x) = 0
def polynomial_identity_with_shifted_argument : Prop := conclusion_holds fun D D' α z M' R => ∃ Γ q k G, filtration_pair D Γ (F R) ∧ 0 < q ∧ q + k ≤ F R ∧ (∃ y ∈ D.X, G y ≠ 0) ∧ D.smooth_decay_condition G ∧
  ∀ w f, D'.symplectic_change_of_basis M' (q * w) f → poly_degree_bound_structure D Γ 1 (k * w) fun y => G y ^ w * f (map_to_real_x α *ᵥ y + z)
def evaluation_range_property : Prop := polynomial_identity_with_shifted_argument F → conclusion_holds fun D D' α z M' R => ∀ M w w' r r' (θ : _ → Fin r → ℂ) (θ' : _ → Fin r' → ℂ), good_bound_structure_approximation_hypotheses_valuation_definitions F D R → OpSubgroupStructure M R →
  w + r + w' + r' ≤ R → cartan_matrix_condition M w θ → cartan_matrix_condition M' w' θ' → Val F D R θ → Val F D' R θ' → complex_invariance (iterate_99 F R) (pair_in_scaled_fiber_product D.X θ fun y => θ' (map_to_real_x α *ᵥ y + z))

def jet_extension_local : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) M k r (θ : _ → Fin r → ℂ), 0 < M → 3 ∣ M → cartan_matrix_condition M k θ → ∀ y ∈ D.X, ∀ O ∈ 𝓝[D.X] y, ∀ᶠ p in 𝓝 (θ y),
  (∀ j (P : MvPolynomial _ ℂ), P.IsHomogeneous j → (∀ x ∈ D.X, eval (θ x) P = 0) → eval p P = 0) → ∃ x ∈ O, valid_params_probabilistic_independence_bounds (θ x) p
def sigma_conjugation_pairing {D : data_bundle_almost_complex_lattice_automorphic} {κ : Type} (σ : ℂ ≃+* ℂ) (η : vec_2 D.n ℝ → κ → ℂ) : Prop :=
  ∀ y ∈ D.X, (∃ x ∈ D.X, valid_params_probabilistic_independence_bounds (σ ∘ η y) (η x)) ∧ ∃ x ∈ D.X, valid_params_probabilistic_independence_bounds (σ ∘ η x) (η y)
def congruence_subgroup_conjecture : Prop := galois_descent_framework.universal_property_at_level_3 fun {D} K k {_} θ => ∀ (c : compatible_data D) θ' S, galois_descent_framework.growth_bound_structure D S → IsPreconnected S → c.y' ∈ S → K.flat_up_to_order c k θ θ' → sigma_conjugation_pairing c.σ θ →
  (∀ x ∈ S, (∀ i, galois_descent_framework.analytic_at_point_galois_descent_framework D (θ' · i) x) ∧ (∃ y ∈ D.X, valid_params_probabilistic_independence_bounds (θ' x) (θ y)) ∧ ∃ I : _ → _, transfer_structure_congruence.taylor_determinant K.tochart_data_structure (fun i y => θ' y (I i)) x ≠ 0) →
  ∀ x ∈ S, ∀ y ∈ D.X, valid_params_probabilistic_independence_bounds (θ' x) (c.σ ∘ θ y) → ∃ d : compatible_data D, d.y = y ∧ galois_descent_framework.shift_le_x K k θ θ' c.σ x d
def column_operation_step : Prop := galois_descent_framework.universal_property_at_level_3 fun {D} K k {_} θ => ∀ (σ : ℂ ≃+* ℂ) e α N a r (η : _ → Fin r → ℂ), D.matrix_entrywise_bounded_analytic D.y₀ → approx_pair_polynomial_approximation_bounds_2 D D.y₀ α → idempotent_projection D e → 0 < N →
  3 ∣ N → cartan_matrix_condition N (k * a) η → σ Complex.I = Complex.I → (∀ i, σ (D.y₀ i) = D.y₀ i ∧ ∀ j, σ (e i j) = e i j) → valid_params_probabilistic_independence_bounds (σ ∘ η D.y₀) (η D.y₀) →
  sigma_conjugation_pairing σ η → transcendence_period_bounds D (fun z => σ z = z) 1 η (deriv_coefficient_vanishing D a θ) →
  transcendence_period_bounds D (fun z => σ z = z) 1 η (deriv_coefficient_vanishing D a (rational_hat_eval D α k θ)) → full_point σ fun c => K.flat_up_to_order c k θ θ ∧ ∃ t : ℂ, t ≠ 0 ∧ K.flat_up_to_order c (k * a) η (t • η)
structure automorphic_data_structure_automorphic_equivariance_bounds (D : data_bundle_almost_complex_lattice_automorphic) where
  w : ℕ → ℕ
  r : ℕ → ℕ
  η : ∀ M, vec_2 D.n ℝ → Fin (r M) → ℂ
  bs : ∀ M, 0 < M → 3 ∣ M → w 3 ∣ w M ∧ cartan_matrix_condition M (w M) (η M)
def hypothesis_structure_nonzero_weights {D : data_bundle_almost_complex_lattice_automorphic} (K : matrix_inverse_data D) (Y : automorphic_data_structure_automorphic_equivariance_bounds D) (N : ℕ) (c : compatible_data D) : Prop := K.flat_up_to_order c (Y.w 3) (Y.η 3) (Y.η 3) ∧ ∀ M, 3 ∣ M → M ∣ N → ∃ t : ℂ, t ≠ 0 ∧
  ∀ γ ∈ D.tag_of 3, ∀ i, K.J c (Y.w M) (matrix_entrywise_analytic_complex_structure_analytic_matrices.fiber_set_bounded_dependence_structure D γ (Y.w M) (Y.η M · i)) (t • matrix_entrywise_analytic_complex_structure_analytic_matrices.fiber_set_bounded_dependence_structure D γ (Y.w M) (Y.η M · i))
def theta_function_properties_trace_identities_and_valuation_bounds {D : data_bundle_almost_complex_lattice_automorphic} (Y : automorphic_data_structure_automorphic_equivariance_bounds D) (R : ℕ) : Prop := ∀ B ≥ R, ∀ M, OpSubgroupStructure M B → Y.w M + Y.r M ≤ F B ∧ Val F D B (Y.η M)
def symplectic_structure (b : ℕ) (σ : ℂ ≃+* ℂ) : Prop := ∀ z, vanishing_ideal_cone_geometry b z → σ z = z
def galois_invariance_implies_k_invariance : Prop := for_all_lie_algebras F fun D R => D.matrix_entrywise_bounded_analytic D.y₀ → compatibility_condition_extension_data_boundedness F D cartan_matrix_condition R → ∀ K Y, theta_function_properties_trace_identities_and_valuation_bounds F Y R → ∀ B ≥ R, ∀ N, OpSubgroupStructure N B → ∀ σ, symplectic_structure (iterate_99 (iterate_99 F) B) σ → full_point σ (hypothesis_structure_nonzero_weights (D := D) K Y N)
def valuation_agreement_on_range : Prop := for_all_lie_algebras F fun D R => ∀ K Y, (∀ B ≥ R, ∀ N, OpSubgroupStructure N B → ∀ σ, symplectic_structure (F B) σ → full_point σ (hypothesis_structure_nonzero_weights (D := D) K Y N)) → ∃ C : D.galois_descent_data_approximation_admissibility,
  C.r = Y.r ∧ C.θ ≍ Y.η ∧ ∀ B ≥ R, ∀ M, OpSubgroupStructure M B → vanishing_ideal_cone_geometry (iterate_99 F B) (C.ζ M) ∧ ∀ T ∈ C.𝒯 M, T.card = 1
def cover_extension_property : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) c (h : c ∈ special_mu_set D.L) (C : galois_descent_data_approximation_admissibility ⟨D.n, D.L, c, h⟩), c ∈ D.X → ∃ (C' : D.galois_descent_data_approximation_admissibility) (e : C'.r = C.r), C'.ζ = C.ζ ∧ C'.𝒯 ≍ C.𝒯 ∧
  ∀ M, 0 < M → 3 ∣ M → ‖C'.θ M D.y₀‖ = 1 ∧ (∀ y ∈ D.X, valid_params_probabilistic_independence_bounds (C'.θ M y) (C.θ M y ∘ Fin.cast (congrFun e M))) ∧
    ∀ k, cartan_matrix_condition M k (C.θ M) → cartan_matrix_condition M k (C'.θ M)
def goal_g : Prop := fast_growing_structure F → inductive_step_or_descent F → conditional_termination F → unconditional_main_result_approximation_hypotheses_valuation_definitions F → orthogonal_decomposition_approximation_hypotheses_valuation_definitions F → self_referential_property F → polynomial_identity_with_shifted_argument F → (∀ G, fast_growing_structure G → F ≤ G → lie_algebra_valuation_implication G ∧ domain_transfer_to G ∧ direct_sum_construction G ∧ rational_pullback_bounds_axioms G ∧ double_functor_transfer G ∧ evaluation_range_property G ∧
  galois_invariance_implies_k_invariance G ∧ valuation_agreement_on_range G) → cover_extension_property → exists_auxiliary_structure (iterate_99^[20] F)
def auxiliary_field_reduction : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) R M w r (θ : _ → Fin r → ℂ) β h_q, bounded_integral_element_bounded_integrality D R → OpSubgroupStructure M R → w + r ≤ R → cartan_matrix_condition M w θ → W.cartan_matrix_condition D β → vanishing_ideal_cone_geometry R h_q → complex_invariance R (pair_in_scaled_fiber_product D.X θ θ) →
  transcendence_period_bounds D (vanishing_ideal_cone_geometry R) (w * (derivation_as_end D + 1) + 1) θ (fun y I => W.taylor_determinant D β (fun x => θ x ∘ I) y ^ w) → ∃ (s : ℕ) (ϑ : Fin s → _) (ζ : ℂ) (P : Fin s → MvPolynomial (Fin r) ℂ),
    presentation_data_descent_data_frobenius_lifting D.L D.y₀ ϑ M (A 20 R) ζ ∧ h_q ∈ IntermediateField.adjoin ℚ {ζ} ∧ (∀ i, analytic_path_structure (A 1 R) (P i)) ∧
      ∀ y B, matrix_factorization_of_submodule D.L D.y₀ y B → valid_params_probabilistic_independence_bounds (fun i => eval (θ y) (P i)) (ϑ · B)

end fast_growing_bounds_algebraic.irreducible_triple_structure
