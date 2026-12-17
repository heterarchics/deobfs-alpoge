import Mathlib
import Proofs.analytic_growth_lattice
set_option autoImplicit false
noncomputable section
namespace matrix_quadratic_form_bounds.good_uniformization_hypotheses
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def algebraically_independent_symmetric_matrix_foundation {E d : Type} (D : Set E) (a : E → d → ℂ) : Prop :=
  ∀ P : MvPolynomial d ℂ, (∀ w ∈ D, MvPolynomial.eval (a w) P = 0) → P = 0
structure good_analytic_map_structure {d : Type} [Fintype d] (a : ℂ → d → ℂ) (Δ : Set ℂ) (D : Set (d → ℂ)) : Prop where
  h_domain_open : IsOpen D
  conv : Convex ℝ D
  isOpen : IsOpen Δ
  ne : Δ.Nonempty
  analytic : AnalyticOnNhd ℂ a Δ
  maps : Set.MapsTo a Δ D
  ind : ∀ u ∈ Δ, generic_point_condition_symmetric_matrix_foundation u a
def submodule_is_closed_under_commutator {n : Type} [Fintype n] (𝔥 : Submodule ℂ (Matrix n n ℂ)) : Prop := ∀ a ∈ 𝔥, ∀ b ∈ 𝔥, a * b - b * a ∈ 𝔥
section
variable {g : ℕ} {m d1 d2 : Type} [Fintype m] [Fintype d1] [Fintype d2] {U : proper_analytic_action_data g m} {v1 : upper_triangle_function g}
def analytic_connection_data.G (C : analytic_connection_data U v1) (v : upper_triangle_function g) : matrix_over g ℂ := (C.μ v)⁻¹ • C.tower_fixed_subgroup v
structure main_hypothesis_bundle_derivation_property_equivalence (C : analytic_connection_data U v1) (α : ℂ → upper_triangle_function g) (ρ : ℝ) (a : ℂ → d1 ⊕ d2 → ℂ) : Prop where
  pos : 0 < ρ
  analytic_on_ball : AnalyticOnNhd ℂ α (ball 0 ρ)
  mem : Set.MapsTo α (ball 0 ρ) C.W
  analytic_at_coefficient : AnalyticOnNhd ℂ a (ball 0 ρ)
  ind : algebraically_independent_symmetric_matrix_foundation (ball 0 ρ) a
  ne : Nonempty d1
  alg_dependence_2 : ∀ p, algebraic_dependence_symmetric_matrix_foundation (ball 0 ρ) (fun u i => a u (.inl i)) (fun u => α u p)
  etale_nonvanishing_coefficient : ∀ j, algebraic_dependence_symmetric_matrix_foundation (ball 0 ρ) (fun u i => a u (.inl i)) (fun u => U.x (α u) j)
  algebraic_dependence_g : ∀ i j, algebraic_dependence_symmetric_matrix_foundation (ball 0 ρ) a (fun u => C.G (α u) i j)
structure local_solution_data_group_action_analytic_solution (C : analytic_connection_data U v1) (α : ℂ → upper_triangle_function g) (ρ : ℝ) (a : ℂ → d1 ⊕ d2 → ℂ) where
  Δ : Set ℂ
  D : Set (d1 ⊕ d2 → ℂ)
  Q : bezout_coprime_data (d1 ⊕ d2) (m ⊕ topologically_generates g × topologically_generates g)
  σ : (d1 ⊕ d2 → ℂ) → upper_triangle_function g
  ξ : (d1 ⊕ d2 → ℂ) → m → ℂ
  gl_int_to_matrix_R : (d1 ⊕ d2 → ℂ) → matrix_over g ℂ
  perturbed_matrix : good_analytic_map_structure a Δ D
  sub : Δ ⊆ ball 0 ρ
  co_exp_ad_eq_xi : ∀ u ∈ Δ, ∃ i, deriv (fun t => a t (.inl i)) u ≠ 0
  analytic_on_domain_2 : AnalyticOnNhd ℂ σ D
  analytic_on_domain : AnalyticOnNhd ℂ ξ D
  triple_near_orthogonality_bound : matrix_analytic_on ℂ gl_int_to_matrix_R D
  alg_dep_id : ∀ p, algebraic_dependence_identity D fun w => σ w p
  lt_def_2 : ∀ w ∈ D, MvPolynomial.eval w Q.h ≠ 0 ∧
    ∀ j, eval_mod_p (Q.P j) w (Sum.elim (ξ w) (fun e : topologically_generates g × topologically_generates g => gl_int_to_matrix_R w e.1 e.2) j) = 0
  val : ∀ u ∈ Δ, σ (a u) = α u ∧ ξ (a u) = U.x (α u) ∧ gl_int_to_matrix_R (a u) = C.G (α u)
structure refined_local_solution_data (C : analytic_connection_data U v1) (α : ℂ → upper_triangle_function g) (ρ : ℝ) (a : ℂ → d1 ⊕ d2 → ℂ) extends local_solution_data_group_action_analytic_solution C α ρ a where
  s : (d1 ⊕ d2 → ℂ) → upper_triangle_function g
  integer_nullstellensatz_bound : AnalyticOnNhd ℂ s D
  eventually_finite_set_in_reduction : ∀ w ∈ D, s w ∈ C.W ∧ (gl_int_to_matrix_R w).det ≠ 0 ∧ ∀ p, U.x (s w) (C.f p) = ξ w (C.f p)
  fiber_image_set_finite_branch_covering : ∀ u ∈ Δ, s (a u) = α u
def refined_local_solution_data.c {C : analytic_connection_data U v1} {α : ℂ → upper_triangle_function g} {ρ : ℝ} {a : ℂ → d1 ⊕ d2 → ℂ} (X : refined_local_solution_data C α ρ a)
    (w : d1 ⊕ d2 → ℂ) : matrix_over g ℂ := X.gl_int_to_matrix_R w * (C.G (X.s w))⁻¹
end

def triangular_action_conditions : Prop := ∀ (E d : Type) (D : Set E) (a : E → d → ℂ),
  (∀ (κ : Type) (φ : E → κ → ℂ) (R : MvPolynomial κ ℂ), (∀ k, algebraic_dependence_symmetric_matrix_foundation D a fun w => φ w k) →
    algebraic_dependence_symmetric_matrix_foundation D a fun w => MvPolynomial.eval (φ w) R) ∧
  (∀ R : MvPolynomial d ℂ, algebraic_dependence_symmetric_matrix_foundation D a fun w => MvPolynomial.eval (a w) R) ∧
  (∀ φ ψ, algebraic_dependence_symmetric_matrix_foundation D a φ → algebraic_dependence_symmetric_matrix_foundation D a ψ → algebraic_dependence_symmetric_matrix_foundation D a (fun w => φ w + ψ w) ∧ algebraic_dependence_symmetric_matrix_foundation D a (fun w => φ w * ψ w)) ∧
  (∀ φ, algebraic_dependence_symmetric_matrix_foundation D a φ → (∀ w ∈ D, φ w ≠ 0) → algebraic_dependence_symmetric_matrix_foundation D a fun w => (φ w)⁻¹) ∧
  (∀ φ (h : MvPolynomial d ℂ), h ≠ 0 → algebraic_dependence_symmetric_matrix_foundation D a (fun w => MvPolynomial.eval (a w) h * φ w) → algebraic_dependence_symmetric_matrix_foundation D a φ) ∧
  ∀ (κ : Type) (ξ : E → κ → ℂ) (φ : E → ℂ) (R : Polynomial (MvPolynomial κ ℂ)), (∀ k, algebraic_dependence_symmetric_matrix_foundation D a fun w => ξ w k) →
    algebraic_dependence_symmetric_matrix_foundation D a φ → algebraic_dependence_symmetric_matrix_foundation D a fun w => eval_mod_p R (ξ w) (φ w)
def height_bound_implications : Prop := ∀ (d : Type) [Fintype d],
  (∀ (D : Set (d → ℂ)) (δ : (d → ℂ) → ℂ) (a : ℂ → d → ℂ) (u0 : ℂ), IsOpen D → IsPreconnected D →
    AnalyticOnNhd ℂ δ D → algebraic_dependence_identity D δ → generic_point_condition_symmetric_matrix_foundation u0 a → (∀ᶠ u in 𝓝 u0, a u ∈ D ∧ δ (a u) = 0) → ∀ w ∈ D, δ w = 0) ∧
  ∀ (Δ : Set ℂ) (a : ℂ → d → ℂ), IsPreconnected Δ → AnalyticOnNhd ℂ a Δ → algebraically_independent_symmetric_matrix_foundation Δ a → ∀ u ∈ Δ, generic_point_condition_symmetric_matrix_foundation u a
def poincare_function_statement : Prop := ∀ (κ : Type) [Fintype κ] (W T : Set (κ → ℂ)) (x : (κ → ℂ) → κ → ℂ) (φ : (κ → ℂ) → ℂ),
  IsOpen W → AnalyticOnNhd ℂ x W → (∀ v ∈ W, Function.Injective (fderiv ℂ x v)) → ContinuousOn φ W →
    algebraic_dependence_symmetric_matrix_foundation W x φ → T ⊆ W → T.Nonempty → ∃ R : Polynomial (MvPolynomial κ ℂ),
      (∃ v ∈ T, R.map (MvPolynomial.eval (x v)) ≠ 0) ∧ ∀ v ∈ T, eval_mod_p R (x v) (φ v) = 0
def poincare_implication : Prop := analytic_inverse_function_theorem_symmetric_matrix_foundation_3 → poincare_function_statement
def algebraic_dependence_criterion_symmetric_matrix_foundation : Prop := ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] (d κ : Type) (D : Set E)
  (a : E → d → ℂ) (ξ : E → κ → ℂ) (φ : E → ℂ) (R : Polynomial (MvPolynomial κ ℂ)), IsOpen D → IsPreconnected D →
    (∀ i, AnalyticOnNhd ℂ (fun w => a w i) D) → (∀ k, AnalyticOnNhd ℂ (fun w => ξ w k) D ∧ algebraic_dependence_symmetric_matrix_foundation D a fun w => ξ w k) →
    (∃ w ∈ D, R.map (MvPolynomial.eval (ξ w)) ≠ 0) → (∀ w ∈ D, eval_mod_p R (ξ w) (φ w) = 0) → algebraic_dependence_symmetric_matrix_foundation D a φ
def dependence_from_independence_axioms_symmetric_matrix_foundation_2 : Prop := triangular_action_conditions → algebraic_dependence_criterion_symmetric_matrix_foundation
def finite_algebraic_independence_extraction_symmetric_matrix_foundation_2 : Prop := ∀ (E ι : Type) [Fintype ι] (D : Set E) (f : E → ι → ℂ),
  (D.Nonempty → ∃ s : Finset ι, algebraically_independent_symmetric_matrix_foundation D (fun w (i : s) => f w i.1) ∧
    ∀ j, algebraic_dependence_symmetric_matrix_foundation D (fun w (i : s) => f w i.1) fun w => f w j) ∧
  ∀ (d : Type) (a : E → d → ℂ), algebraically_independent_symmetric_matrix_foundation D a → ∃ s : Finset ι,
    algebraically_independent_symmetric_matrix_foundation D (fun w => Sum.elim (a w) fun i : s => f w i.1) ∧
      ∀ j, algebraic_dependence_symmetric_matrix_foundation D (fun w => Sum.elim (a w) fun i : s => f w i.1) fun w => f w j
def common_multiple_existence_symmetric_matrix_foundation_3 : Prop := ∀ (d ι : Type) [Fintype ι] (P : ι → Polynomial (MvPolynomial d ℂ)), (∀ j, P j ≠ 0) →
  ∃ Q : bezout_coprime_data d ι, ∀ j, ∃ n, 0 < n ∧ P j ∣ Q.P j ^ n
def bilinear_trace_bound : Prop := (∀ (d : Type) [Fintype d] (D : Set (d → ℂ)) (φ : (d → ℂ) → ℂ) (z : d → ℂ), IsOpen D →
    AnalyticOnNhd ℂ φ D → algebraic_dependence_identity D φ → algebraic_dependence_identity D fun w => fderiv ℂ φ w z) ∧
  ∀ (d1 d2 : Type) [Fintype d1] [Fintype d2] (D : Set (d1 ⊕ d2 → ℂ)) (φ : (d1 ⊕ d2 → ℂ) → ℂ), IsOpen D →
    AnalyticOnNhd ℂ φ D → algebraic_dependence_symmetric_matrix_foundation D (fun w i => w (.inl i)) φ →
      ∀ w ∈ D, ∀ z : d1 ⊕ d2 → ℂ, (∀ i, z (.inl i) = 0) → fderiv ℂ φ w z = 0
def derivative_from_independence_axioms : Prop := triangular_action_conditions → common_multiple_existence_symmetric_matrix_foundation_3 → bilinear_trace_bound
def prime_ideal_divisibility_tools : Prop := ∀ (g : ℕ) (m : Type) [Fintype m] (U : proper_analytic_action_data g m) (α : ℂ → upper_triangle_function g) (C : analytic_connection_data U (α 0)),
  AnalyticAt ℂ α 0 → ¬ (∀ᶠ u in 𝓝 (0 : ℂ), α u = α 0) →
    ∃ (s : Finset (finset_inr_univ g ⊕ finset_inr_univ g)) (t : Finset (topologically_generates g × topologically_generates g)) (ρ : ℝ) (a : ℂ → s ⊕ t → ℂ), main_hypothesis_bundle_derivation_property_equivalence C α ρ a ∧
      generic_point_condition_symmetric_matrix_foundation 0 fun u (i : s) => Sum.elim (α u) (fun p => U.x (α u) (C.f p)) i.1
def hypotheses_implies_blowup_group_action_analytic_solution : Prop := height_bound_implications → poincare_function_statement → algebraic_dependence_criterion_symmetric_matrix_foundation → finite_algebraic_independence_extraction_symmetric_matrix_foundation_2 → prime_ideal_divisibility_tools
def nonempty_extension_existence_symmetric_matrix_foundation : Prop := ∀ (g : ℕ) (m d1 d2 : Type) [Fintype m] [Fintype d1] [Fintype d2] (U : proper_analytic_action_data g m) (v1 : upper_triangle_function g)
  (C : analytic_connection_data U v1) (α : ℂ → upper_triangle_function g) (ρ : ℝ) (a : ℂ → d1 ⊕ d2 → ℂ), main_hypothesis_bundle_derivation_property_equivalence C α ρ a → Nonempty (local_solution_data_group_action_analytic_solution C α ρ a)
def hypotheses_implies_blowup_nonempty : Prop := eigenvalue_bound_set → height_bound_implications → common_multiple_existence_symmetric_matrix_foundation_3 → nonempty_extension_existence_symmetric_matrix_foundation
def nonempty_second_extension_existence : Prop := ∀ (g : ℕ) (m d1 d2 : Type) [Fintype m] [Fintype d1] [Fintype d2] (U : proper_analytic_action_data g m) (v1 : upper_triangle_function g)
  (C : analytic_connection_data U v1) (α : ℂ → upper_triangle_function g) (ρ : ℝ) (a : ℂ → d1 ⊕ d2 → ℂ), main_hypothesis_bundle_derivation_property_equivalence C α ρ a → local_solution_data_group_action_analytic_solution C α ρ a → Nonempty (refined_local_solution_data C α ρ a)
def base_hypotheses_a : Prop := beta_representation_prop → analytic_inverse_function_theorem_symmetric_matrix_foundation_3 → nonempty_second_extension_existence
def solution_properties : Prop := ∀ (g : ℕ) (m d1 d2 : Type) [Fintype m] [Fintype d1] [Fintype d2] (U : proper_analytic_action_data g m) (v1 : upper_triangle_function g)
  (C : analytic_connection_data U v1) (α : ℂ → upper_triangle_function g) (ρ : ℝ) (a : ℂ → d1 ⊕ d2 → ℂ), main_hypothesis_bundle_derivation_property_equivalence C α ρ a → ∀ X : refined_local_solution_data C α ρ a, ∀ w ∈ X.D,
    U.x (X.s w) = X.ξ w ∧ (X.gl_int_to_matrix_R w).toBlocks₁₂ = sym (X.σ w) * (X.gl_int_to_matrix_R w).toBlocks₂₂ ∧
    ∀ z : d1 ⊕ d2 → ℂ, (∀ i, z (.inl i) = 0) → fderiv ℂ X.σ w z = 0 ∧ fderiv ℂ X.s w z = 0
def main_hypotheses_a : Prop := triangular_action_conditions → height_bound_implications → poincare_function_statement → algebraic_dependence_criterion_symmetric_matrix_foundation → bilinear_trace_bound → solution_properties
def field_extension_ideal_transfer : Prop := ∀ (g : ℕ) (m d1 d2 : Type) [Fintype m] [Fintype d1] [Fintype d2] [DecidableEq d1] [DecidableEq d2]
  (U : proper_analytic_action_data g m) (v1 : upper_triangle_function g) (C : analytic_connection_data U v1) (α : ℂ → upper_triangle_function g) (ρ : ℝ) (a : ℂ → d1 ⊕ d2 → ℂ) (X : refined_local_solution_data C α ρ a),
    matrix_analytic_on ℂ X.c X.D ∧ (∀ w ∈ X.D, (X.c w).det ≠ 0) ∧ (∀ u ∈ X.Δ, X.c (a u) = 1) ∧
    (∀ i p q, algebraic_dependence_identity X.D fun w => alternating_bilinear_form_siegel_parabolic_covering X.c i w p q) ∧ ∀ w ∈ X.D, ∀ i, fderiv ℂ X.s w (Pi.single i 1) = 0 →
      alternating_bilinear_form_siegel_parabolic_covering X.c i w = matrix_fderiv ℂ X.gl_int_to_matrix_R w (Pi.single i 1) * (X.gl_int_to_matrix_R w)⁻¹
def main_hypotheses_chain_one : Prop := beta_representation_prop → derivation_integrality → triangular_action_conditions → poincare_function_statement → algebraic_dependence_criterion_symmetric_matrix_foundation → bilinear_trace_bound → field_extension_ideal_transfer
end matrix_quadratic_form_bounds.good_uniformization_hypotheses
