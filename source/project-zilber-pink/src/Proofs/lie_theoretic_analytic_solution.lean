import Mathlib
import Proofs.uniformization_admissibility
import Proofs.theta_series_local_chart
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace theta_series_lie_algebra.good_uniformization_hypotheses
open Matrix Complex Filter Topology Metric matrix_quadratic_form_bounds matrix_quadratic_form_bounds.good_uniformization_hypotheses
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
section
variable {d : Type}
def all_coeffs_over_subfield (K : Subfield ℂ) (P : Polynomial (MvPolynomial d ℂ)) : Prop := ∀ n, Over K (P.coeff n)
def is_over_subfield_at_point (K : Subfield ℂ) (a : d → ℂ) (y : ℂ) : Prop := ∃ P, P ≠ 0 ∧ all_coeffs_over_subfield K P ∧ eval_mod_p P a y = 0
def analytic_over_subfield [Fintype d] (K : Subfield ℂ) (a : d → ℂ) (ψ : (d → ℂ) → ℂ) : Prop :=
  AnalyticAt ℂ ψ a ∧ ∃ P, P ≠ 0 ∧ all_coeffs_over_subfield K P ∧ ∀ᶠ w in 𝓝 a, eval_mod_p P w (ψ w) = 0
def finite_generation_bound {n : Type} [Fintype d] (ω : d → (d → ℂ) → Matrix n n ℂ) (a : d → ℂ) (s : Finset d) (μ : d → s → (d → ℂ) → ℂ) : Prop :=
  ∀ᶠ w in 𝓝 a, LinearIndependent ℂ (fun k : s => ω k.1 w) ∧ ∀ i, ω i w = ∑ k, μ i k w • ω k.1 w
structure analytic_solution_data {G : ℕ} {m : Type} [Fintype m] [Fintype d] (U : proper_analytic_action_data G m) (tower_fixed_subgroup : upper_triangle_function G → matrix_over G ℂ)
    (Q : bezout_coprime_data d (m ⊕ topologically_generates G × topologically_generates G)) (D : Set (d → ℂ)) (a : d → ℂ) (s : (d → ℂ) → upper_triangle_function G) (gl_int_to_matrix_R : (d → ℂ) → matrix_over G ℂ)
    (A : matrix_over G ℂ) : Prop where
  dom : IsOpen D ∧ Convex ℝ D ∧ a ∈ D
  analytic : AnalyticOnNhd ℂ s D ∧ matrix_analytic_on ℂ gl_int_to_matrix_R D
  unique_solution_bound : ∀ w ∈ D, sub_equiv_inductive U Q w (s w, fun x : topologically_generates G × topologically_generates G => gl_int_to_matrix_R w x.1 x.2) ∧ (gl_int_to_matrix_R w).det ≠ 0
  one : A * gl_int_to_matrix_R a = tower_fixed_subgroup (s a)
end

def equivariant_under_linear_iso : Prop := ∀ (G : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (full_point G d e)) Γ
  (L : (e → ℂ) ≃L[ℂ] (e → ℂ)), good_set_conditions h S Γ → good_set_conditions h ((fun p : full_point G d e => (p.1, p.2.1, L p.2.2)) '' S) Γ
def uniqueness_claim : Prop := ∀ (g r : ℕ) (m d : Type) [Fintype m] [Fintype d] [DecidableEq d] (U : proper_analytic_action_data (g + r) m) v1
  (C : analytic_connection_data U v1) Q (D : Set (d → ℂ)) a s gl_int_to_matrix_R A, is_good_uniformization U → normalization_structure U C → analytic_solution_data U C.tower_fixed_subgroup Q D a s gl_int_to_matrix_R A →
    let c := fun w => A * gl_int_to_matrix_R w * (C.tower_fixed_subgroup (s w))⁻¹
    let H := Submodule.span ℂ (Set.range fun i => alternating_bilinear_form_siegel_parabolic_covering c i a)
    good_subalgebra_structure c a → submodule_is_closed_under_commutator H → (∀ w ∈ D, ∀ j, alternating_bilinear_form_siegel_parabolic_covering c j w ∈ H) →
    ∃ (S : Set (full_point (g + r) d (topologically_generates (g + r) × topologically_generates (g + r)))) (Γ : Subgroup (multiplicative_submultiplicative (g + r))) (𝔩 : Lie (g + r)) (𝔫 : Lie g),
      lifted_set_structure Q.h S Γ ∧ good_period_domain_structure ((fun p => sym p.2.1) '' S) Γ 𝔩 𝔫 ∧
      (∀ w ∈ D, (w, s w, fun x : topologically_generates (g + r) × topologically_generates (g + r) => (A * gl_int_to_matrix_R w) x.1 x.2) ∈ S) ∧
      ∀ E : Submodule ℂ (triplet_structure (g + r)), (∀ x ∈ H, ev (sym (s a)) x ∈ E) → theta_series_lie_algebra.product_height 𝔩 (sym (s a)) ≤ Module.finrank ℂ E
def conditional_core_propagation : Prop := beta_representation_prop → matrix_quadratic_form_bounds.good_uniformization_hypotheses.zero_sum_existence → matrix_quadratic_form_bounds.good_uniformization_hypotheses.connected_component_subgroup → etale_lifting → matrix_quadratic_form_bounds.good_uniformization_hypotheses.analytic_diophantine_approximation → equivariant_under_linear_iso → lift_decomposition_property → existence_of_good_structure → unique_fixed_point_nearby → multivariable_analytic_lift_property → subgroup_action_scalar_nonzero → span_range_lie_membership → goal_g → uniqueness_claim
def alternative_hypothesis_chain : Prop := height_bound_implications → prime_ideal_divisibility_tools → nonempty_extension_existence_symmetric_matrix_foundation → nonempty_second_extension_existence → solution_properties → field_extension_ideal_transfer → matrix_quadratic_form_bounds.good_uniformization_hypotheses.germ_valuation_axioms → analytic_derivative_vanishing → norm_slice_decomposition → orbit_topology_axioms → germ_existence_statement → finite_cover_existence_good_uniformization_hypotheses → uniqueness_claim → nonvanishing_lie_ideal_bound
def prime_ideal_zero_locus_covering : Prop := ∀ (G : ℕ) (m : Type) [Fintype m] (U : proper_analytic_action_data G m) (P : Ideal (MvPolynomial m ℂ)), P.IsPrime →
  MvPolynomial.zeroLocus ℂ P ⊆ U.x '' U.Ω → ∃ (n : ℕ) (i : Fin n → m) (Q : bezout_coprime_data (Fin n) (m ⊕ Empty))
    (S : Set (full_point G (Fin n) Empty)) (Γ : Subgroup (multiplicative_submultiplicative G)), Γ ≤ U.Γ ∧ good_set_conditions Q.h S Γ ∧ IsConnected S ∧
      (∀ p ∈ S, sub_equiv_inductive U Q p.1 p.2 ∧ U.x p.2.1 ∈ MvPolynomial.zeroLocus ℂ P ∧ U.x p.2.1 ∘ i = p.1) ∧
      ∀ z ∈ MvPolynomial.zeroLocus ℂ P, MvPolynomial.eval (z ∘ i) Q.h ≠ 0 → ∃ p ∈ S, U.x p.2.1 = z
def hypothesis_chain_for_ideal_covering : Prop := finite_algebraic_independence_extraction_symmetric_matrix_foundation_2 → common_multiple_existence_symmetric_matrix_foundation_3 → matrix_quadratic_form_bounds.good_uniformization_hypotheses.zero_sum_existence → matrix_quadratic_form_bounds.good_uniformization_hypotheses.connected_component_subgroup → lattice_fundamental_domain_bound → solve_linear_system → uniform_scaling_bound → surjectivity_from_section → prime_ideal_zero_locus_covering
def main_hypothesis_chain_1_good_uniformization_hypotheses : Prop := base_data_existence_prop → orbit_stabilizer_axioms → measurable_bounded_measurable_bounded_integrability → prop_canonical_bound → group_action_analytic_cocycle → prime_ideal_zero_locus_existence → injective_fderiv_and_chart_existence → lift_decomposition_property → prime_ideal_zero_locus_covering → existence_of_good_structure → minimality_of_lie_algebra → lie_algebra_decomposition_property_theta_series_lie_algebra

def main_hypothesis_chain_2_good_uniformization_hypotheses : Prop := measurable_bounded_measurable_bounded_integrability → triangular_action_conditions → differentiable_implies_analytic_good_uniformization_hypotheses → prime_ideal_zero_locus_existence → reduced_equiv_property → injective_fderiv_and_chart_existence → analytic_function_subalgebra_membership → analytic_extension_property_good_uniformization_hypotheses → preconnected_periodic_point → main_conjecture_unfolded

def nonsingular_extension_property : Prop := ∀ (d ι : Type) [Fintype ι] (K : Subfield ℂ) (P : ι → Polynomial (MvPolynomial d ℂ)),
  (∀ j, P j ≠ 0 ∧ all_coeffs_over_subfield K (P j)) → ∃ Q : bezout_coprime_data d ι, Over K Q.h ∧ ∀ j, all_coeffs_over_subfield K (Q.P j) ∧ (∃ n, 0 < n ∧ P j ∣ Q.P j ^ n) ∧
    ∃ u v, all_coeffs_over_subfield K u ∧ all_coeffs_over_subfield K v ∧ u * Q.P j + v * Polynomial.derivative (Q.P j) = Polynomial.C Q.h
def noetherian_operators_existence : Prop := ∀ (d : Type) [Fintype d] [DecidableEq d] (K : Subfield ℂ) (a : d → ℂ), AlgebraicIndependent K a →
  ∃ 𝒩 : Subring ((d → ℂ) → ℂ), (∀ ψ, ψ ∈ 𝒩 ↔ analytic_over_subfield K a ψ) ∧ (∀ t ∈ K, (fun _ => t) ∈ 𝒩) ∧ (∀ i, (fun w => w i) ∈ 𝒩) ∧
    ∀ ψ ∈ 𝒩, (∀ i, (fun w => fderiv ℂ ψ w (Pi.single i 1)) ∈ 𝒩) ∧ (ψ a ≠ 0 → (fun w => (ψ w)⁻¹) ∈ 𝒩) ∧
      (ψ a = 0 → ∀ᶠ w in 𝓝 a, ψ w = 0) ∧
      ∀ D : Derivation ℚ ℂ ℂ, (∀ t ∈ K, D t = 0) → D (ψ a) = fderiv ℂ ψ a fun i => D (a i)
def noetherian_implies_factorization : Prop := nonsingular_extension_property → noetherian_operators_existence
def transcendence_degree_bound_good_uniformization_hypotheses_3 : Prop := ∀ (ι₁ ι₂ κ : Type) [Fintype ι₁] [Fintype ι₂] [Fintype κ] (K : Subfield ℂ) (x₁ : ι₁ → ℂ) (x₂ : ι₂ → ℂ)
  (y : κ → ℂ), ∃ (n₁ n₂ : ℕ) (a : Fin n₁ ⊕ Fin n₂ → ℂ), AlgebraicIndependent K a ∧ n₁ ≤ algebraic_independence_degree K x₁ + algebraic_independence_degree K x₂ ∧
    (∀ t, IsAlgebraic ↥(K ⊔ Subfield.closure (Set.range x₁ ∪ Set.range x₂)) t → is_over_subfield_at_point K (a ∘ .inl) t) ∧ ∀ k, is_over_subfield_at_point K a (y k)
def analytic_zero_set_algebraicity : Prop := ∀ (κ : Type) [Fintype κ] (K : Subfield ℂ) (x : (κ → ℂ) → κ → ℂ) (φ : (κ → ℂ) → ℂ) (v : κ → ℂ)
  (P : Polynomial (MvPolynomial κ ℂ)), AnalyticAt ℂ x v → Function.Injective (fderiv ℂ x v) → ContinuousAt φ v → P ≠ 0 →
    all_coeffs_over_subfield K P → (∀ᶠ y in 𝓝 v, eval_mod_p P (x y) (φ y) = 0) → IsAlgebraic ↥(K ⊔ Subfield.closure (Set.range (x v))) (φ v)
def analytic_inverse_implies_zero_set_algebraicity : Prop := analytic_inverse_function_theorem_symmetric_matrix_foundation_3 → analytic_zero_set_algebraicity
def local_analytic_inverse_existence_good_uniformization_hypotheses : Prop := ∀ (G : ℕ) (m : Type) [Fintype m] (U : proper_analytic_action_data G m) (f : finset_inr_univ G → m), good_element_structure_valuation_integral_closure_convergence U → ∀ v ∈ U.Ω,
  Function.Injective (fderiv ℂ (fun y p => U.x y (f p)) v) → ∃ ψ : upper_triangle_function G → upper_triangle_function G, AnalyticAt ℂ ψ (U.x v ∘ f) ∧
    ψ (U.x v ∘ f) = v ∧ ∀ᶠ z in 𝓝 (U.x v), z ∈ U.x '' U.Ω → U.x (ψ (z ∘ f)) = z
def hypotheses_imply_local_inverse : Prop := group_action_analytic_cocycle → analytic_inverse_function_theorem_symmetric_matrix_foundation_3 → local_analytic_inverse_existence_good_uniformization_hypotheses
def matrix_connection_existence : Prop := ∀ (d n : Type) [Fintype d] [Fintype n] (K : Subfield ℂ) (a : d → ℂ) (ω : d → (d → ℂ) → Matrix n n ℂ),
  AlgebraicIndependent K a → (∀ i p q, analytic_over_subfield K a fun w => ω i w p q) → ∃ s μ, finite_generation_bound ω a s μ ∧ ∀ i k, analytic_over_subfield K a (μ i k)
def noetherian_implies_matrix_connection_good_uniformization_hypotheses : Prop := noetherian_operators_existence → matrix_connection_existence
def witt_vector_subring_of_subring : Prop := ∀ (d ι : Type) [Fintype d] (K : Subfield ℂ) (a : d → ℂ) (ξ : ι → (d → ℂ) → d → ℂ),
  AlgebraicIndependent K a → (∀ l i, analytic_over_subfield K a fun w => ξ l w i) →
    (∀ ψ, analytic_over_subfield K a ψ → (∀ l, fderiv ℂ ψ a (ξ l a) = 0) → ψ a ∈ K) → ∀ ψ, AnalyticAt ℂ ψ a → (∃ D ∈ 𝓝 a, algebraic_dependence_identity D ψ) →
      (∀ l, ∀ᶠ w in 𝓝 a, fderiv ℂ ψ w (ξ l w) = 0) → ∀ᶠ w in 𝓝 a, ψ w = ψ a
def noetherian_implies_local_constancy_good_uniformization_hypotheses : Prop := noetherian_operators_existence → witt_vector_subring_of_subring
def density_of_submonoid_orbit : Prop := ∀ (d n ι : Type) [Fintype d] [DecidableEq d] [Fintype n] [DecidableEq n] (K : Subfield ℂ) (a : d → ℂ)
  (c : (d → ℂ) → Matrix n n ℂ) (D : ι → Derivation ℚ ℂ ℂ) s μ, AlgebraicIndependent K a → (∀ t, t ∈ K ↔ ∀ j, D j t = 0) →
    matrix_analytic_on ℂ c {a} → (c a).det ≠ 0 → finite_generation_bound (alternating_bilinear_form_siegel_parabolic_covering c) a s μ → (∀ i k, analytic_over_subfield K a (μ i k)) →
    (∀ j, matrix_fderiv ℂ c a (fun i => D j (a i)) = 0) → good_subalgebra_structure c a
def implies_density_from_prior : Prop := beta_representation_prop → noetherian_operators_existence → witt_vector_subring_of_subring → density_of_submonoid_orbit
def norm_completeness_condition : Prop := ∀ (d n : Type) [Fintype d] [DecidableEq d] [Fintype n] [DecidableEq n]
  (c : (d → ℂ) → Matrix n n ℂ) (D : Set (d → ℂ)) a s μ, IsOpen D → IsPreconnected D → a ∈ D → matrix_analytic_on ℂ c D →
    (∀ w ∈ D, (c w).det ≠ 0) → (∀ i p q, ∃ D' ∈ 𝓝 a, algebraic_dependence_identity D' fun w => alternating_bilinear_form_siegel_parabolic_covering c i w p q) → finite_generation_bound (alternating_bilinear_form_siegel_parabolic_covering c) a s μ →
    (∀ i k, AnalyticAt ℂ (μ i k) a) → good_subalgebra_structure c a → submodule_is_closed_under_commutator (Submodule.span ℂ (Set.range fun i => alternating_bilinear_form_siegel_parabolic_covering c i a)) ∧
      ∀ w ∈ D, ∀ j, alternating_bilinear_form_siegel_parabolic_covering c j w ∈ Submodule.span ℂ (Set.range fun i => alternating_bilinear_form_siegel_parabolic_covering c i a)
def analytic_span_implication : Prop := beta_representation_prop → derivation_integrality → triangular_action_conditions → norm_is_seminorm → norm_completeness_condition
def linear_independence_and_eigenvalue_property_good_uniformization_hypotheses_3 : Prop := ∀ G : ℕ, (∀ (d1 d2 : Type) [Fintype d1] [Fintype d2] (z : ℕ) (τ : triplet_structure G) (ω : d1 ⊕ d2 → matrix_over G ℂ)
    (t : Fin z → d1 ⊕ d2 → ℂ), (∀ i, ev τ (ω (.inr i)) = 0) → (∀ j, ∑ i, t j i • ω i = 0) →
    LinearIndependent ℂ (fun j => t j ∘ Sum.inl) → ∃ E : Submodule ℂ (triplet_structure G), Module.finrank ℂ E + z ≤ Fintype.card d1 ∧
      ∀ b ∈ Submodule.span ℂ (Set.range ω), ev τ b ∈ E) ∧
  ∀ (σ τ : triplet_structure G) (A y x : matrix_over G ℂ), (A * y).det ≠ 0 → y.toBlocks₁₂ = σ * y.toBlocks₂₂ →
    (A * y).toBlocks₁₂ = τ * (A * y).toBlocks₂₂ → ev σ x = 0 → ev τ (A * x * A⁻¹) = 0
def algebraic_independence_transfer_property : Prop := ∀ (G : ℕ) (m d1 d2 : Type) [Fintype m] [Fintype d1] [Fintype d2] [DecidableEq d1] [DecidableEq d2]
  (U : proper_analytic_action_data G m) v1 (C : analytic_connection_data U v1) (K : Subfield ℂ) (𝒢 : Set (MvPolynomial m ℂ)) (a : d1 ⊕ d2 → ℂ) (σ : upper_triangle_function G)
  (y : matrix_over G ℂ), ∀ v ∈ U.Ω, good_element_structure_valuation_integral_closure_convergence U → normalization_structure U C → 𝒢.Finite → (∀ P ∈ 𝒢, Over K P) → ideal_is_prime_zero_locus U (Ideal.span 𝒢) →
    AlgebraicIndependent K a → (∀ p, is_over_subfield_at_point K (a ∘ .inl) (σ p)) → (∀ j, is_over_subfield_at_point K (a ∘ .inl) (U.x v j)) →
    (∀ i j, is_over_subfield_at_point K a (y i j)) → y.det ≠ 0 → y.toBlocks₁₂ = sym σ * y.toBlocks₂₂ →
    ∃ Q D s gl_int_to_matrix_R, analytic_solution_data U C.tower_fixed_subgroup Q D a s gl_int_to_matrix_R (C.tower_fixed_subgroup v * y⁻¹) ∧ s a = v ∧ gl_int_to_matrix_R a = y ∧ (∀ j, all_coeffs_over_subfield K (Q.P j)) ∧
      (∀ j, analytic_over_subfield K a fun w => U.x (s w) j) ∧ (∀ z, (∀ i, z (.inl i) = 0) → fderiv ℂ s a z = 0) ∧
      (∀ i p q, analytic_over_subfield K a fun w => alternating_bilinear_form_siegel_parabolic_covering (fun w => gl_int_to_matrix_R w * (C.tower_fixed_subgroup (s w))⁻¹) i w p q) ∧
      (∀ i, ev (sym σ) (alternating_bilinear_form_siegel_parabolic_covering (fun w => gl_int_to_matrix_R w * (C.tower_fixed_subgroup (s w))⁻¹) (.inr i) a) = 0) ∧
      ∀ δ : Derivation ℚ ℂ ℂ, (∀ t ∈ K, δ t = 0) → y.map δ = y * ∑ k, δ (U.x v (C.f k)) • C.B k v →
        matrix_fderiv ℂ (fun w => gl_int_to_matrix_R w * (C.tower_fixed_subgroup (s w))⁻¹) a (fun i => δ (a i)) = 0
def algebraic_transfer_implication : Prop := beta_representation_prop → derivation_integrality → matrix_quadratic_form_bounds.good_uniformization_hypotheses.eigenvalue_bound_set → bilinear_trace_bound → analytic_derivative_vanishing → nonsingular_extension_property → noetherian_operators_existence → local_analytic_inverse_existence_good_uniformization_hypotheses → algebraic_independence_transfer_property
def main_theorem_hypothesis_chain_good_uniformization_hypotheses : Prop := symplectic_action_axiom → axiom_equivariance → symplectic_embedding_axioms → orbit_stabilizer_axioms → symplectic_action_axioms_theta_series_lie_algebra → orbit_topology_axioms → analytic_range_containment → frame_orthogonality_property → base_data_existence_prop → measurable_bounded_measurable_bounded_integrability → triangular_action_conditions → germ_existence_statement → auxiliary_condition_b → minimality_of_lie_algebra → finite_cover_existence_good_uniformization_hypotheses → uniqueness_claim →
  noetherian_operators_existence → transcendence_degree_bound_good_uniformization_hypotheses_3 → analytic_zero_set_algebraicity → matrix_connection_existence → density_of_submonoid_orbit → norm_completeness_condition → linear_independence_and_eigenvalue_property_good_uniformization_hypotheses_3 → algebraic_independence_transfer_property → finite_chart_cover

end theta_series_lie_algebra.good_uniformization_hypotheses
