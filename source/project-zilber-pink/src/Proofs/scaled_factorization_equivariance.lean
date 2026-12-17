import Proofs.zeta_separation_property
import Proofs.analytic_fiber_lifting
import Proofs.bounded_approximation_2

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.pair_factorization_definitions
open almost_complex_lattice_automorphic almost_complex_lattice_automorphic.data_bundle_almost_complex_lattice_automorphic MvPolynomial Filter Topology
open matrix_quadratic_form_bounds (valid_params_probabilistic_independence_bounds)
open analytic_homogeneous_polynomial_framework (differential_matrix_data)
open good_tuple_structure_polynomial_representation_and_determinant_solvers (hensel_structure p_adic_condition)

section
variable {κ μ : Type} [Fintype μ] {N : ℕ} (Φ : MvPolynomial (κ ⊕ Option μ) ℂ)
def ev (x : κ → ℂ) (t₀ : ℂ) (t : μ → ℂ) : ℂ := eval (Sum.elim x fun o => o.elim t₀ t) Φ
def e7_structure (x : κ → ℂ) (u : Fin N → μ → ℂ) : Prop := ∀ t₀ t, ev Φ x t₀ t = ∏ q, (t₀ - t ⬝ᵥ u q)
def approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition (j : ℕ) (x : κ → ℂ) (u : Fin N → μ → ℂ) : Prop := ∀ s : ℂ, s ≠ 0 → e7_structure Φ (s • x) (s ^ j • u)
variable (D : data_bundle_almost_complex_lattice_automorphic) (M k : ℕ) (u : vec_2 D.n ℝ → Fin N → μ → ℂ)
def projector_pair_structure (γ : gl_int D.n) (q q' : Fin N) : Prop := ∀ y ∈ D.X, u (multiplicative_action_instance γ y) q = D.twisted_determinant (matrix_entrywise_analytic_complex_structure_analytic_matrices.integer_cast_bound_at_level D γ) y ^ k • u y q'
def approx_condition_A : Prop := (∀ q a, (u · q a) ∈ D.tempered_analytic_functions) ∧ ∀ γ ∈ D.tag_of M, ∃ e : Equiv.Perm (Fin N), ∀ q, projector_pair_structure D k u γ q (e q)
def transfer_structure_embedding_tower_proportionality (Γ : Subgroup (gl_int D.n)) (o : Fin N) : Prop := approx_condition_A D M k u ∧ (∀ y ∈ D.X, Function.Injective (u y)) ∧ Γ ≤ D.tag_of M ∧
  (∀ γ ∈ D.tag_of M, γ ∈ Γ ↔ projector_pair_structure D k u γ o o) ∧ ∀ q, ∃ γ ∈ D.tag_of M, projector_pair_structure D k u γ o q
variable [Fintype κ] (θ : vec_2 D.n ℝ → κ → ℂ) (j : ℕ)
def morphism_compatibility_structure : Prop := (∀ y ∈ D.X, approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition Φ j (θ y) (u y)) ∧ ∃ C : ℝ, ∀ y ∈ D.X, ‖u y‖ ≤ C * ‖θ y‖ ^ j
end
def evaluate_over_D {κ μ : Type} (𝒯 : Finset (Finset κ)) (j : ℕ) (x : κ → ℂ) (v : μ → ℂ) (c : {p : κ // {p} ∈ 𝒯} × (κ ⊕ μ)) : ℂ :=
  c.2.elim (fun i => x c.1 ^ j * x i) fun a => x c.1 * v a
section
variable (D : data_bundle_almost_complex_lattice_automorphic) (Γ : Subgroup (gl_int D.n)) (w : ℕ) {ι : Type} [Fintype ι] (Z : vec_2 D.n ℝ → ι → ℂ)
def structure_morphism : Prop := ∀ i φ, φ ∈ D.tempered_analytic_functions → hensel_structure D Γ (w * i) φ → ∀ x ∈ D.X, ∃ (e : ℕ) (P Q : MvPolynomial ι ℂ), P.IsHomogeneous (e + i) ∧
  Q.IsHomogeneous e ∧ eval (Z x) Q ≠ 0 ∧ ∀ y ∈ D.X, φ y * eval (Z y) Q = eval (Z y) P
structure PerfectoidData (b : ℕ) : Prop where
  theta_specialization : ∀ i, D.smooth_decay_condition (Z · i) ∧ hensel_structure D Γ w (Z · i) ∧ matrix_entrywise_analytic_complex_structure_analytic_matrices.shift_le_out D w (Z · i)
  sep : ∀ x ∈ D.X, ∀ y ∈ D.X, valid_params_probabilistic_independence_bounds (Z x) (Z y) → ∃ γ ∈ Γ, y = multiplicative_action_instance γ x
  g_S_bound : ∃ S : Set ι, (∀ y ∈ D.X, ∃ p ∈ S, Z y p ≠ 0) ∧ ∀ z : ι → ℂ, (∃ p ∈ S, z p ≠ 0) →
    (∀ i (P : MvPolynomial ι ℂ), P.IsHomogeneous i → (∀ y ∈ D.X, eval (Z y) P = 0) → eval z P = 0) → z ∈ differential_matrix_data D.X Z
  col_dot_symm : complex_invariance b (· ∈ differential_matrix_data D.X Z)
end
def uniform_bound_with_transfer (P : ∀ (D : data_bundle_almost_complex_lattice_automorphic) (_ _ r : ℕ), (vec_2 D.n ℝ → Fin r → ℂ) → Finset (Finset (Fin r)) → Prop) : Prop :=
  ∀ (D : data_bundle_almost_complex_lattice_automorphic) M k r θ 𝒯, 0 < M → 3 ∣ M → D.Base M θ 𝒯 → p_adic_condition D M θ k → P D M k r θ 𝒯
def Pair {n : ℕ} (L : structure_alt_jac n) (J : Fin n → ℝ) (Λ : Subgroup (GL (Fin n) ℤ)) (M R : ℕ) : Prop :=
  ∃ (r r' : ℕ) (Θ : Fin r' → period_domain_seminorm_axiom_bundle L J → ℂ) (θ : Fin r → period_domain_seminorm_axiom_bundle L J → ℂ) (g : Fin r → Fin r') (ζ : ℂ) (Z : (Fin n → ℝ) → Fin r' → ℂ),
    g.Injective ∧ zeta_separation_structure L J Θ Λ R ζ ∧ presentation_data_descent_data_frobenius_lifting L J θ M R ζ ∧
      ∀ y ∈ affine_set L J, span_membership_set L J Θ {y} = differential_matrix_data {y} Z ∧ span_membership_set L J θ {y} = differential_matrix_data {y} fun x => Z x ∘ g

def support_separation_property : Prop := uniform_bound_with_transfer fun D M k r _ _ => ∀ Γ ≤ D.tag_of M, ∀ b w, growth_param_conditions b → D.n ≤ b → r ≤ b → k ≤ b → A 1 b ≤ w → ∀ y ∈ D.X,
  ∃ f ∈ D.tempered_analytic_functions, hensel_structure D Γ w f ∧ f y ≠ 0 ∧ ∀ β ∈ D.tag_of M, β ∉ Γ → f (multiplicative_action_instance β y) = 0
def bounded_dimension_reduction_pair_factorization_definitions : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) M w d, ∀ Γ ≤ D.tag_of M, 3 ∣ M → Γ.relIndex (D.tag_of M) ≠ 0 →
  (∀ n (f : _ → Fin n → ℂ), (∀ i, matrix_determinant_diophantine_approximation.poly_degree_bound_structure D Γ 1 w (f · i)) → irreducible_triple_structure.alternating_bilinear_trace_nondegenerate D f → n ≤ d) →
  (∀ y ∈ D.X, ∃ f ∈ D.tempered_analytic_functions, hensel_structure D Γ w f ∧ f y ≠ 0 ∧ ∀ β ∈ D.tag_of M, β ∉ Γ → f (multiplicative_action_instance β y) = 0) →
    ∃ m ≤ d, ∃ (u : _ → Fin (Γ.relIndex (D.tag_of M)) → Fin m → ℂ), ∃ o, transfer_structure_embedding_tower_proportionality D M w u Γ o
def monic_polynomial_separation : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) M k (κ μ : Type) [Fintype μ] (θ : _ → κ → ℂ) j N (u : _ → Fin N → μ → ℂ), p_adic_condition D M θ k → approx_condition_A D M (k * j) u →
  ∃ Φ : MvPolynomial (κ ⊕ Option μ) ℂ, Φ.totalDegree ≤ N * (j + 1) ∧ ∀ y ∈ D.X, approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition Φ j (θ y) (u y)
def ring_homomorphism_transfer : Prop := ∀ (κ μ : Type) [Fintype μ] N (Φ : MvPolynomial (κ ⊕ Option μ) ℂ) x (u : Fin N → μ → ℂ), e7_structure Φ x u →
  (∀ v, (∀ t, ev Φ x (t ⬝ᵥ v) t = 0) ↔ ∃ q, v = u q) ∧ (u.Injective → (∃ t, Function.Injective fun q => t ⬝ᵥ u q) ∧
    ∀ u' : Fin N → μ → ℂ, e7_structure Φ x u' ↔ ∃ e : Equiv.Perm (Fin N), u' = u ∘ e) ∧ ∀ t q,
      ev (pderiv (.inr none) Φ) x (t ⬝ᵥ u q) t = ∏ q' ∈ Finset.univ.erase q, (t ⬝ᵥ u q - t ⬝ᵥ u q') ∧
        ∀ a, ev (pderiv (.inr (some a)) Φ) x (t ⬝ᵥ u q) t = -(u q a * ev (pderiv (.inr none) Φ) x (t ⬝ᵥ u q) t)
def jet_extension_local : Prop := ∀ e (κ μ : Type) [Fintype κ] [Fintype μ] N (Φ : MvPolynomial (κ ⊕ Option μ) ℂ) (x : (Fin e → ℂ) → κ → ℂ) w u₀,
  AnalyticAt ℂ x w → e7_structure Φ (x w) u₀ → u₀.Injective → (∀ᶠ v in 𝓝 w, ∃ u : Fin N → μ → ℂ, e7_structure Φ (x v) u) →
    ∃ u : _ → Fin N → μ → ℂ, AnalyticAt ℂ u w ∧ u w = u₀ ∧ ∀ᶠ v in 𝓝 w, e7_structure Φ (x v) (u v)
def analytic_selection_on_convex_set : Prop := ∀ e (σ I : Type) [Fintype σ] [Finite I] [Nonempty I] (Ω : Set (Fin e → ℂ)) (S : (Fin e → ℂ) → Set (σ → ℂ)), IsOpen Ω →
  Convex ℝ Ω → (∀ w ∈ Ω, ∃ g : I → (Fin e → ℂ) → σ → ℂ, (∀ i, AnalyticAt ℂ (g i) w) ∧ (Function.Injective fun i => g i w) ∧
    ∀ᶠ v in 𝓝 w, S v = Set.range (g · v)) → ∃ g, AnalyticOnNhd ℂ g Ω ∧ ∀ v ∈ Ω, g v ∈ S v
def orbit_covered_by_translates : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) M k (κ μ : Type) [Fintype κ] [Fintype μ] (θ : _ → κ → ℂ) j N (Φ : MvPolynomial (κ ⊕ Option μ) ℂ),
  (∀ i, D.symplectic_change_of_basis M k (θ · i)) → (∀ y ∈ D.X, θ y ≠ 0 ∧ ∃ u : Fin N → μ → ℂ, u.Injective ∧ approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition Φ j (θ y) u) →
    ∃ u : _ → Fin N → μ → ℂ, approx_condition_A D M (k * j) u ∧ (∀ y ∈ D.X, Function.Injective (u y)) ∧ morphism_compatibility_structure Φ D u θ j
def ramsey_type_neighbor_existence : Prop := ∀ (σ : Type) [Fintype σ] R t (S : (σ → ℂ) → Prop) (E : (σ → ℂ) × (σ → ℂ) → Prop), growth_param_conditions R → Fintype.card σ ≤ R → t ≤ R →
  complex_invariance R S → complex_invariance R E → (∀ a : Fin (t + 1) → σ → ℂ, (∀ i, S (a i)) → ∃ i l, i ≠ l ∧ E (a i, a l)) →
    ∀ a, S a → ∃ a', S a' ∧ coordinate_integrality ℂ (A 9 R) a' ∧ (E (a, a') ∨ E (a', a))
def polynomial_root_factorization_step_pair_factorization_definitions : Prop := uniform_bound_with_transfer fun D M k r θ _ => ∀ j N m (u : _ → Fin N → Fin m → ℂ) Γ o b, growth_param_conditions b → D.n + r + j + N + m ≤ b → bounded_group_generation D M b →
  complex_invariance b (· ∈ differential_matrix_data D.X θ) → transfer_structure_embedding_tower_proportionality D M (k * j) u Γ o → ∃ (Φ : _) (u' : _ → Fin N → Fin m → ℂ), ∃ o', analytic_path_structure (A 20 b) Φ ∧ transfer_structure_embedding_tower_proportionality D M (k * j) u' Γ o' ∧ morphism_compatibility_structure Φ D u' θ j
def separation_structure_from_polynomial_data : Prop := uniform_bound_with_transfer fun D M k r θ 𝒯 => (∀ T ∈ 𝒯, T.card = 1) → ∀ j N m (u : _ → Fin N → Fin m → ℂ) Γ o Φ b, 0 < j → growth_param_conditions b →
  r + j + m ≤ b → complex_invariance b (· ∈ differential_matrix_data D.X θ) → analytic_path_structure b Φ → transfer_structure_embedding_tower_proportionality D M (k * j) u Γ o → morphism_compatibility_structure Φ D u θ j →
    PerfectoidData D Γ (k * (j + 1)) (fun y => evaluate_over_D 𝒯 j (θ y) (u y o)) (A 1 b)
def ring_closure_property : Prop := uniform_bound_with_transfer fun D M k _ θ 𝒯 => (∀ T ∈ 𝒯, T.card = 1) → ∀ j N m (u : _ → Fin N → Fin m → ℂ) Γ o, 0 < j → transfer_structure_embedding_tower_proportionality D M (k * j) u Γ o →
  structure_morphism D Γ (k * (j + 1)) fun y => evaluate_over_D 𝒯 j (θ y) (u y o)
def main_pair_conclusion_pair_factorization_definitions : Prop := ∀ b, growth_param_conditions b → ∃ ζ, ∀ (D : data_bundle_almost_complex_lattice_automorphic), ∀ Γ ≤ D.tag_of 1, ∀ w (ι : Type) [Fintype ι] (Z : _ → ι → ℂ) r (e : Fin r ≃ ι), 0 < w →
  w + r ≤ b → PerfectoidData D Γ w Z b → structure_morphism D Γ w Z → ∃ Θ : Fin r → period_domain_seminorm_axiom_bundle D.L D.y₀ → ℂ, zeta_separation_structure D.L D.y₀ Θ Γ (A 20 b) ζ ∧
    ∀ y ∈ D.X, span_membership_set D.L D.y₀ Θ {y} = differential_matrix_data {y} fun x => Z x ∘ e
def dependence_transfer_lemma : Prop := ∀ n (L : structure_alt_jac n) J r (θ : Fin r → period_domain_seminorm_axiom_bundle L J → ℂ) Λ R ζ Γ V, zeta_separation_structure L J θ Λ R ζ → Λ ≤ Γ → ring_like_structure_on_relation L J Γ V →
  ∃ (δ D : ℕ) (K : IntermediateField ℚ ℂ), graded_finite_generation D K ∧ ζ ∈ K ∧ polynomially_defined_subset L J θ K δ V
def subgroup_lift_for_polynomials : Prop := holds_free_lattice_evaluation fun L J M s => ∀ Γ, witt_eval2_map_commute L J Γ s → Pair L J (Γ ⊓ tag_of L J M) M (entropy_bound_function s)
def subgroup_lift_implication : Prop := support_separation_property → bounded_dimension_reduction_pair_factorization_definitions → polynomial_root_factorization_step_pair_factorization_definitions → separation_structure_from_polynomial_data → ring_closure_property → main_pair_conclusion_pair_factorization_definitions → ∀ F, sufficient_hypotheses_structure F → irreducible_triple_structure.transfer_from_height_to_finiteness F → subgroup_lift_for_polynomials
def exists_torsion_bound : Prop := dependence_transfer_lemma → subgroup_lift_for_polynomials → iterative_sequence_structure → main_zeta_property

end fast_growing_bounds_algebraic.pair_factorization_definitions
