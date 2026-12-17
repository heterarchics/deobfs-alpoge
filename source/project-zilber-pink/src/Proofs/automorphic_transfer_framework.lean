import Proofs.tangent_space_lie_algebra

set_option autoImplicit false
noncomputable section
namespace automorphic_transfer_framework
open Matrix Complex almost_complex_lattice_automorphic Filter Topology augmented_filter_structure
open matrix_quadratic_form_bounds (triplet_structure valid_params_probabilistic_independence_bounds)
open matrix_quadratic_form_bounds.F (theta_specialization)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
section
variable {n : ℕ} (D : theta_structure_torus_fourier_theta_series n) (μ₀ : vec_2 n ℂ)
structure automorphic_form_data_automorphic_transfer_framework (k : ℕ) (χ : vec_2 n ℚ) (f : period_domain_seminorm_axiom_bundle D μ₀ → ℂ) : Prop where
  holo : AnalyticOn ℂ f {B | ∃ μ, matrix_factorization_of_submodule D μ₀ μ B}
  wt : ∀ μ B, matrix_factorization_of_submodule D μ₀ μ B → ∀ g : sq_matrix (good_dim D μ₀) ℂ, g.det ≠ 0 → f (Matrix.of B * g) * g.det ^ k = f B
  index : ∀ s ∈ to_onnf_abbrev D.L D.w ℂ 2, ∀ μ B, matrix_factorization_of_submodule D μ₀ μ B →
    f ((1 + ad D.L ℂ s)ᵀ * Matrix.of B) = theta_series_lie_algebra.exp_decay_factor (bounded_of_le ℂ χ ⬝ᵥ s) * f B
  grow_function : ∀ μ B, matrix_factorization_of_submodule D μ₀ μ B → ∃ (C : ℝ) (N : ℕ), ∀ a, preserves_structure D μ₀ a →
    ‖f ((a.map ofReal)ᵀ * Matrix.of B)‖ ≤ C * (1 + ∑ i, ∑ j, |a i j|) ^ N
def tempered_analytic_functions : Set (vec_2 n ℂ → ℂ) := {F | ∃ (k : ℕ) (s : Finset (vec_2 n ℚ)) (f : vec_2 n ℚ → period_domain_seminorm_axiom_bundle D μ₀ → ℂ),
  (∀ χ ∈ s, automorphic_form_data_automorphic_transfer_framework D μ₀ k χ (f χ) ∧ ∀ χ' ∈ s, ∀ x ∈ D.u, χ ⬝ᵥ x = χ' ⬝ᵥ x) ∧
    ∀ μ B, matrix_factorization_of_submodule D μ₀ μ B → (F μ = 0 ↔ ∑ χ ∈ s, f χ B = 0)}
def e2 (ξ : vec_2 n ℂ) : sq_matrix n ℂ := 1 + ad D.L ℂ ξ + (2 : ℂ)⁻¹ • ad D.L ℂ ξ ^ 2
def theta_structure_torus_fourier_theta_series.bot_2 : theta_structure_torus_fourier_theta_series n := { D with u := ⊥, low := fun x h => by simp [show x = 0 by simpa using h, to_onnf_abbrev] }
structure embedding_data_automorphic_transfer_framework {g : ℕ} (r : ℕ) (B : augmented_filter_structure g) (𝔲 : theta_series_lie_algebra.Sub r) where
  ρ : vec_2 n ℚ →ₗ[ℚ] matrix_quadratic_form_bounds.matrix_over (g + r) ℚ
  α : Matrix (Fin B.D.n) (Fin n) ℚ
  σ : vec_2 n ℂ → B.P r
  witt_trunc_lift : theta_series_lie_algebra.height_bounds_and_theta_series_approximation.automorphic_data_structure_automorphic_equivariance_bounds 𝔲 ∧ ∀ A, A ∈ theta_series_lie_algebra.pair_well_formed g 𝔲 ↔ ∃ x ∈ D.u, A = ρ x
  commutator_x : ∀ x, theta_series_lie_algebra.is_block_upper_triangular (ρ x) ∧ α * ad D.L ℚ x = ad B.D.L ℚ (α *ᵥ x) * α ∧ ∀ y, ρ (ad D.L ℚ x *ᵥ y) = ρ x * ρ y - ρ y * ρ x
  inj : α.rank = B.D.n ∧ (∀ x, ρ x = 0 → α *ᵥ x = 0 → x = 0) ∧ ρ D.w = -theta_series_lie_algebra.central_element g r ∧
    ∀ x ∈ to_onnf_abbrev D.L D.w ℚ 0, α *ᵥ x = 0 → ∀ y ∈ to_onnf_abbrev D.L D.w ℚ 0, ad D.L ℚ x *ᵥ y = 0
  pt : ∀ μ (x : B.P r), (μ ∈ affine_set D μ₀ ∧ x = σ μ) ↔ (x ∈ B.X r ∧ unit_conjugate x.2 = I • (α.map (Rat.cast : ℚ → ℂ) *ᵥ μ) ∧
    theta_series_lie_algebra.to_onnf_abbrev x.1 = (2 * I) • ∑ i, μ i • theta_series_lie_algebra.toC (ρ (Pi.single i 1)))
  col : Set.BijOn (fun (v : Fin r → vec_2 n ℚ) i => ∑ j, ρ (v j) (theta_series_lie_algebra.g_inverse_lipschitz g r (.inl i)) (theta_series_lie_algebra.g_inverse_lipschitz g r (.inr (.inr j))))
    {v | ∀ j, v j ∈ to_onnf_abbrev D.L D.w ℚ 1} Set.univ
  energy_vector : ∀ s ∈ to_onnf_abbrev D.L D.w ℚ 2, (∀ i j, (2 * ρ s i j).den = 1) → ∀ i, (s i).den = 1
variable {D μ₀} {g r : ℕ} {B : augmented_filter_structure g} {𝔲 : theta_series_lie_algebra.Sub r} (e : embedding_data_automorphic_transfer_framework D μ₀ r B 𝔲)
def embedding_data_automorphic_transfer_framework.lie_subalgebra_from_embedding (U : nat_le_mul_class n) : B.L r := (LieSubalgebra.lieSpan ℚ _ (e.ρ '' U),
  Submodule.span ℚ {z | ∃ x ∈ U, ∃ a, B.ρ a = theta_series_lie_algebra.submatrix_top_left_sum_type (e.ρ x) ∧ z = transfer_structure_congruence.probability_x B.e a (e.α *ᵥ x)})
def embedding_data_automorphic_transfer_framework.arithmetic_group_condition_automorphic_transfer_framework (M : ℕ) (Γ : Subgroup (gl_int n)) : Prop := galois_scheme_definitions D μ₀ Γ ∧
  (∀ γ ∈ Γ, ∃ β ∈ theta_series_lie_algebra.star_preserves_lie_bracket g r M, ∃ δ ∈ B.D.tag_of M, e.α * γ.1.map Int.cast = δ.1.map Int.cast * e.α ∧
    ∀ x, e.ρ (γ.1.map Int.cast *ᵥ x) * matrix_quadratic_form_bounds.omega_is_good β.1 = matrix_quadratic_form_bounds.omega_is_good β.1 * e.ρ x) ∧
  ∀ μ ∈ affine_set D μ₀, ∀ μ' ∈ affine_set D μ₀, (e.σ μ' ∈ jet_universe_contains_special_set M {e.σ μ} ↔ Eqv D.bot_2 Γ μ μ') ∧
    (e.σ μ' ∈ jet_universe_contains_special_set M (shifted_set (theta_series_lie_algebra.pair_well_formed g 𝔲, ⊥) (e.σ μ)) ↔ Eqv D Γ μ μ')
end
def uniform_property_wrapper (Q : ∀ (n : ℕ), theta_structure_torus_fourier_theta_series n → vec_2 n ℂ → Prop) : Prop := ∀ n D μ₀, μ₀ ∈ special_mu_set D → Q n D μ₀
def universal_tuple_predicate (Q : ∀ (n : ℕ) (D : theta_structure_torus_fourier_theta_series n) (μ₀ : vec_2 n ℂ) (g r : ℕ) (B : augmented_filter_structure g) (𝔲 : theta_series_lie_algebra.Sub r), embedding_data_automorphic_transfer_framework D μ₀ r B 𝔲 → Prop) : Prop :=
  uniform_property_wrapper fun n D μ₀ => ∀ g r B 𝔲 e, Q n D μ₀ g r B 𝔲 e
def conclusion_holds (Q : ∀ (n : ℕ) (D : theta_structure_torus_fourier_theta_series n) (_ : vec_2 n ℂ) (κ : Type) [Fintype κ], (vec_2 n ℂ → κ → ℂ) → Subgroup (gl_int n) → Prop) : Prop :=
  inductive_property_with_base_transfer fun _ r M 𝔲 B κ _ θ => ∀ n D μ₀ (e : embedding_data_automorphic_transfer_framework D μ₀ r B 𝔲) Γ, μ₀ ∈ special_mu_set D → e.arithmetic_group_condition_automorphic_transfer_framework M Γ → Q n D μ₀ κ (fun μ => θ (e.σ μ)) Γ
def ring_homomorphism_transfer : Prop := ∀ n (D : theta_structure_torus_fourier_theta_series n) J₀, is_admissible_sub D J₀ → ∃ (D' : data_bundle_almost_complex_lattice_automorphic) (α : Matrix (Fin D'.n) (Fin n) ℚ), α.rank = D'.n ∧
  (∀ x, α * ad D.L ℚ x = ad D'.L ℚ (α *ᵥ x) * α) ∧ (∀ x ∈ to_onnf_abbrev D.L D.w ℚ 0, α *ᵥ x = 0 ↔ ∀ y ∈ to_onnf_abbrev D.L D.w ℚ 0, ad D.L ℚ x *ᵥ y = 0) ∧
  D'.y₀ = map_to_real_x α *ᵥ J₀ ∧ Set.BijOn (map_to_real_x α).mulVec (connectedComponentIn {J | is_admissible_sub D J} J₀) D'.X ∧
  ∀ J ∈ connectedComponentIn {J | is_admissible_sub D J} J₀, ∀ z ∈ to_onnf_abbrev D.L D.w ℚ 0, α *ᵥ z = 0 → int_to_rat_coe z ⬝ᵥ transpose_relation D.L ℝ *ᵥ (J - J₀) = 0
def embedding_existence_automorphic_transfer_framework : Prop := uniform_property_wrapper fun _ D μ₀ => ∃ g r, ∃ (B : augmented_filter_structure g), ∃ 𝔲, Nonempty (embedding_data_automorphic_transfer_framework D μ₀ r B 𝔲)
def weight_inclusion : Prop := universal_tuple_predicate fun _ D μ₀ g _ _ 𝔲 e => product_height (e.lie_subalgebra_from_embedding ⊤) (e.σ μ₀) = good_dim D μ₀ ∧ Module.finrank ℚ 𝔲 = Module.finrank ℚ D.u ∧
  (∀ U : nat_le_mul_class _, (∀ x ∈ U, ∀ y ∈ U, ad D.L ℚ x *ᵥ y ∈ U) → ∀ μ ∈ h_omega_set D μ₀ U, good_sequence_properties (e.lie_subalgebra_from_embedding U) (e.σ μ) ∧
    (D.u ≤ U → theta_series_lie_algebra.pair_well_formed g 𝔲 ≤ (e.lie_subalgebra_from_embedding U).1) ∧ shifted_set (e.lie_subalgebra_from_embedding U) (e.σ μ) = e.σ '' h_omega_set D μ₀ U) ∧
  ∀ l, ∀ μ ∈ affine_set D μ₀, good_sequence_properties l (e.σ μ) → theta_series_lie_algebra.pair_well_formed g 𝔲 ≤ l.1 → ∃ U : nat_le_mul_class _, (∀ x ∈ U, ∀ y ∈ U, ad D.L ℚ x *ᵥ y ∈ U) ∧ D.u ≤ U ∧
    h_omega_set D μ₀ U = {μ' ∈ affine_set D μ₀ | e.σ μ' ∈ shifted_set l (e.σ μ)}
def local_analytic_chart_existence_automorphic_transfer_framework : Prop := uniform_property_wrapper fun n D μ₀ => ∃ (B₀ A : Matrix (Fin n) (Fin (good_dim D μ₀)) ℂ) (Ω : Set (vec_2 (good_dim D μ₀) ℂ)) (Φ : vec_2 (good_dim D μ₀) ℂ → vec_2 n ℂ),
  IsOpen Ω ∧ Convex ℝ Ω ∧ Set.BijOn Φ Ω (affine_set D μ₀) ∧ AnalyticOnNhd ℝ Φ Ω ∧ Φ 0 = μ₀ ∧ ad D.L ℂ μ₀ * A = -A ∧ Aᵀ * B₀ = 1 ∧
  (∀ w ∈ Ω, matrix_factorization_of_submodule D μ₀ (Φ w) ((e2 D (-(A *ᵥ w)))ᵀ * B₀ :)) ∧ ∀ μ μ' F, matrix_factorization_of_submodule D μ₀ μ F → matrix_factorization_of_submodule D μ₀ μ' F → μ = μ'
def structural_axioms : Prop := uniform_property_wrapper fun n D μ₀ => (∀ a b, preserves_structure D μ₀ a → preserves_structure D μ₀ b → preserves_structure D μ₀ (a * b) ∧ preserves_structure D μ₀ a⁻¹) ∧
  (∀ μ ∈ affine_set D μ₀, (∀ s ∈ to_onnf_abbrev D.L D.w ℂ 2, (1 + ad D.L ℂ s) *ᵥ μ ∈ affine_set D μ₀) ∧
    (∃ a s, preserves_structure D μ₀ a ∧ s ∈ to_onnf_abbrev D.L D.w ℂ 2 ∧ μ = (a.map ofReal * (1 + ad D.L ℂ s)) *ᵥ μ₀) ∧
    ∃ (C : ℝ) (N : ℕ), ∀ a, preserves_structure D μ₀ a → ∀ i j, |a i j| + |a⁻¹ i j| ≤ C * (1 + ‖a.map ofReal *ᵥ μ‖) ^ N) ∧
  ∀ Γ Γ', galois_scheme_definitions D μ₀ Γ → galois_scheme_definitions D μ₀ Γ' → ∃ Λ ≤ Γ ⊓ Γ', galois_scheme_definitions D μ₀ Λ ∧
    ∀ γ : gl_int n, preserves_structure D μ₀ (γ.1.map Int.cast) → ∀ s ∈ Λ, γ * s * γ⁻¹ ∈ Λ
def separation_and_eigenvalue_conditions : Prop := uniform_property_wrapper fun _ D μ₀ => ∀ Γ, galois_scheme_definitions D μ₀ Γ →
  (∀ W, matrix_quadratic_form_bounds.F.ring_like_structure_on_relation (affine_set D μ₀) (eval_family_on_support D μ₀ Γ) W ↔ matrix_quadratic_form_bounds.F.ring_like_structure_on_relation (affine_set D μ₀) (tempered_analytic_functions D μ₀) W ∧ theta_series_lie_algebra.relation_image_theta_series_lie_algebra (Eqv D Γ) W = W) ∧
  ∀ μ ∈ affine_set D μ₀, ∀ T ⊆ affine_set D μ₀, T.Finite → μ ∉ theta_series_lie_algebra.relation_image_theta_series_lie_algebra (Eqv D Γ) T → ∃ F ∈ eval_family_on_support D μ₀ Γ, F μ ≠ 0 ∧ ∀ t ∈ T, F t = 0
def ring_structure_axiom : Prop := universal_tuple_predicate fun _ _ _ _ _ _ _ e => matrix_quadratic_form_bounds.chain_threshold_structure fun M => ∃ Γ, e.arithmetic_group_condition_automorphic_transfer_framework M Γ
def theta_function_space_inclusion : Prop := conclusion_holds fun _ D μ₀ _ _ Θ _ => ∀ W, matrix_quadratic_form_bounds.F.ring_like_structure_on_relation (affine_set D μ₀) (theta_specialization Θ) W → matrix_quadratic_form_bounds.F.ring_like_structure_on_relation (affine_set D μ₀) (tempered_analytic_functions D μ₀) W
def evaluation_range_property : Prop := ∀ (G : group_action_analytic_solution.main_structure_unitary_approximation_setup) (m : Type) [Fintype m] (U : group_action_analytic_solution.proper_analytic_action_data G m) P (Λ : Subgroup (group_action_analytic_solution.multiplicative_submultiplicative G)) (φ : group_action_analytic_solution.upper_triangle_function G → ℂ), group_action_analytic_solution.ideal_is_prime_zero_locus U P →
  IsPreconnected U.Ω → Λ ≤ U.Γ → (Λ.subgroupOf U.Γ).FiniteIndex → AnalyticOnNhd ℂ φ U.Ω →
  (∀ γ ∈ Λ, ∀ v ∈ U.Ω, φ (group_action_analytic_solution.extend_action γ v) = φ v) → group_action_analytic_solution.chain_and_tails_property U φ →
    ∃ U' : group_action_analytic_solution.proper_analytic_action_data G (Option m), U'.Γ = Λ ∧ U'.Ω = U.Ω ∧ (U'.x = fun v o => o.elim (φ v) (U.x v)) ∧ ∃ P', group_action_analytic_solution.ideal_is_prime_zero_locus U' P'
def gamma_function_space_inclusion : Prop := conclusion_holds fun _ D μ₀ _ _ Θ Γ => ∀ W, matrix_quadratic_form_bounds.F.ring_like_structure_on_relation (affine_set D μ₀) (eval_family_on_support D μ₀ Γ) W → matrix_quadratic_form_bounds.F.ring_like_structure_on_relation (affine_set D μ₀) (theta_specialization Θ) W
def gamma_space_is_eigenspace : Prop := uniform_property_wrapper fun _ D μ₀ => ∀ Γ S, galois_scheme_definitions D μ₀ Γ → schneider_transcendence_height D μ₀ Γ S → matrix_quadratic_form_bounds.F.is_irreducible_component_irreducible_component_dimension_3 (affine_set D μ₀) (eval_family_on_support D μ₀ Γ) S
def main_conclusion_conjunction : Prop := divisibility_base_property → local_contractibility → dimension_and_lattice_properties → countable_cover_property → embedding_existence_automorphic_transfer_framework → weight_inclusion → structural_axioms → separation_and_eigenvalue_conditions → ring_structure_axiom → theta_function_space_inclusion → gamma_function_space_inclusion → gamma_space_is_eigenspace → (∀ S, def_spec_with_algebraic_point S) → conditional_implication_prop_automorphic_transfer_framework
end automorphic_transfer_framework
