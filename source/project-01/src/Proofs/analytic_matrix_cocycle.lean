import Mathlib
import Proofs.symmetric_matrix_foundation
set_option autoImplicit false
noncomputable section
namespace matrix_quadratic_form_bounds.good_uniformization_hypotheses
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def subfield_containment_prop : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] (E : Type) [NormedAddCommGroup E] [NormedSpace 𝕜 E] (s : Set E),
  (∀ (l m n : Type) [Fintype m] (f : E → Matrix l m 𝕜) (f' : E → Matrix m n 𝕜), matrix_analytic_on 𝕜 f s → matrix_analytic_on 𝕜 f' s →
    matrix_analytic_on 𝕜 (fun x => f x * f' x) s ∧
      ∀ x ∈ s, ∀ v, matrix_fderiv 𝕜 (fun y => f y * f' y) x v = matrix_fderiv 𝕜 f x v * f' x + f x * matrix_fderiv 𝕜 f' x v) ∧
  (∀ (m n : Type) (f : E → Matrix m n 𝕜), matrix_analytic_on 𝕜 f s → ∀ v, matrix_analytic_on 𝕜 (fun x => matrix_fderiv 𝕜 f x v) s ∧
    ∀ x ∈ s, ∀ v', matrix_fderiv 𝕜 (fun y => matrix_fderiv 𝕜 f y v) x v' = matrix_fderiv 𝕜 (fun y => matrix_fderiv 𝕜 f y v') x v) ∧
  ∀ (n : Type) [Fintype n] [DecidableEq n] (f : E → Matrix n n 𝕜), matrix_analytic_on 𝕜 f s →
    AnalyticOnNhd 𝕜 (fun x => (f x).det) s ∧ matrix_analytic_on 𝕜 (fun x => (f x).adjugate) s ∧
      ((∀ x ∈ s, (f x).det ≠ 0) → matrix_analytic_on 𝕜 (fun x => (f x)⁻¹) s)
def derivation_integrality : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] (E : Type) [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  (n : Type) [Fintype n] [DecidableEq n] (f : E → Matrix n n 𝕜) (x v : E), matrix_analytic_on 𝕜 f {x} → (f x).det ≠ 0 →
    matrix_fderiv 𝕜 (fun y => (f y)⁻¹) x v = -((f x)⁻¹ * matrix_fderiv 𝕜 f x v * (f x)⁻¹) ∧
    fderiv 𝕜 (fun y => (f y).det) x v = (f x).det * ((f x)⁻¹ * matrix_fderiv 𝕜 f x v).trace
def analytic_implies_inverse_det_formula : Prop := subfield_containment_prop → derivation_integrality

def galois_sum_bound : Prop := ∀ (g : ℕ), ∀ τ ∈ symm_implies g, is_eigenvalue_condition τ (complex_structure_I τ) ∧ complex_structure_condition_symmetric_matrix_foundation (complex_structure_I τ) ∧
  ∀ a : real_matrix g ℝ, a.map ofReal * fromRows τ (1 : valuation_ring_structure g) = 0 → a = 0
def s_unit_equation_bound : Prop := ∀ (g : ℕ), (∀ τ ∈ symm_implies g, sym (main_result_3_2 τ) = τ) ∧ (∀ v : upper_triangle_function g, main_result_3_2 (sym v) = v ∧ (sym v).IsSymm) ∧
  (∀ v ∈ transcendence_flatness_framework g, extend_action 1 v = v) ∧ ∀ (γ : multiplicative_submultiplicative g), ∀ v ∈ transcendence_flatness_framework g, (den γ.1 (sym v)).det ≠ 0 ∧ extend_action γ v ∈ transcendence_flatness_framework g ∧
    gamma_matrix_over_ring ℂ γ * fromRows (sym v) (1 : valuation_ring_structure g) = fromRows (sym (extend_action γ v)) (1 : valuation_ring_structure g) * den γ.1 (sym v) ∧
    ∀ γ' : multiplicative_submultiplicative g, extend_action (γ' * γ) v = extend_action γ' (extend_action γ v)
def group_action_analytic_cocycle : Prop := ∀ (g : ℕ) (v : upper_triangle_function g), extend_action 1 v = v ∧ ∀ γ : multiplicative_submultiplicative g, (den γ.1 (sym v)).det ≠ 0 →
  AnalyticAt ℂ (extend_action γ) v ∧ sym (extend_action γ v) = H_det_one γ.1 (sym v) ∧
    gamma_matrix_over_ring ℂ γ * fromRows (sym v) (1 : valuation_ring_structure g) = fromRows (sym (extend_action γ v)) (1 : valuation_ring_structure g) * den γ.1 (sym v) ∧
    ∀ γ' : multiplicative_submultiplicative g, den (γ' * γ).1 (sym v) = den γ'.1 (sym (extend_action γ v)) * den γ.1 (sym v) ∧
      extend_action (γ' * γ) v = extend_action γ' (extend_action γ v)
def analytic_implies_group_action_cocycle : Prop := subfield_containment_prop → group_action_analytic_cocycle
def strip_domain_existence : Prop := ∀ (g : ℕ), IsOpen (transcendence_flatness_framework g) ∧ matrix_analytic_on ℝ (upper_to_real_block (g := g)) (transcendence_flatness_framework g) ∧
  ∀ γ : multiplicative_submultiplicative g, AnalyticOnNhd ℂ (extend_action γ) (transcendence_flatness_framework g) ∧ ∀ v ∈ transcendence_flatness_framework g, upper_to_real_block (extend_action γ v) = conjugate_by_gamma_group_action_analytic_solution ℝ γ (upper_to_real_block v)
def main_implication_chain_lift_frame_transfer_2 : Prop := subfield_containment_prop → galois_sum_bound → s_unit_equation_bound → strip_domain_existence
def conjecture_main : Prop := ∀ (g : ℕ), ∀ v ∈ transcendence_flatness_framework g, ∀ w : upper_triangle_function g,
  matrix_fderiv ℝ upper_to_real_block v (I • w) = -(upper_to_real_block v * matrix_fderiv ℝ upper_to_real_block v w) ∧ matrix_fderiv ℝ upper_to_real_block v w ∈ pp (upper_to_real_block v)
def commutator_prop_implication : Prop := subfield_containment_prop → galois_sum_bound → strip_domain_existence → conjecture_main
def exists_representations_on_product : Prop := ∀ (g : ℕ), ∃ R : positive_definite_rep_data g (dimension_type g × dimension_type g),
  (∀ γ (b : real_matrix g ℤ), R.ρ γ *ᵥ (fun e => b e.1 e.2) = fun e => (γ.1 * b * (γ⁻¹).1) e.1 e.2) ∧
  ∀ a b : real_matrix g ℝ, R.to_matrix_map a *ᵥ (fun e => b e.1 e.2) = fun e => (a * b - b * a) e.1 e.2
def product_representation_implication : Prop := subfield_containment_prop → galois_sum_bound → s_unit_equation_bound → strip_domain_existence → conjecture_main → exists_representations_on_product
def block_diagonal_representation_extension : Prop := ∀ (g : ℕ) (p q : Type) [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q]
  (R : positive_definite_rep_data g p), ∃ R' : positive_definite_rep_data g (p × q), (∀ γ, R'.ρ γ = blockDiagonal fun _ => R.ρ γ) ∧
    ∀ a, R'.to_matrix_map a = blockDiagonal fun _ => R.to_matrix_map a

def proj_comp_distrib {p r : Type} [Fintype p] [Fintype r] [DecidableEq r] (H : Matrix p p ℝ) (B : Matrix p r ℝ) :
    Matrix p p ℝ := B * (Bᵀ * H * B)⁻¹ * Bᵀ * H
def log_det_of_gram_matrix {p r : Type} [Fintype p] [Fintype r] [DecidableEq r] (H : Matrix p p ℝ) (B : Matrix p r ℝ) : ℝ :=
  Real.log (Bᵀ * H * B).det
def trace_nonneg_with_commutator_condition_symmetric_matrix_foundation_3 : Prop := ∀ (p r : Type) [Fintype p] [DecidableEq p] [Fintype r] [DecidableEq r]
  (H A : Matrix p p ℝ) (B : Matrix p r ℝ), H.PosDef → (H * A).IsSymm → Function.Injective B.mulVec →
    0 ≤ (proj_comp_distrib H B * A * (1 - proj_comp_distrib H B) * A).trace ∧
    ((proj_comp_distrib H B * A * (1 - proj_comp_distrib H B) * A).trace = 0 → ∃ C : Matrix r r ℝ, A * B = B * C)
def threshold_at_least_one_diophantine_approximation : Prop := ∀ (p r : Type) [Fintype p] [DecidableEq p] [Fintype r] [DecidableEq r]
  (H K : ℂ → Matrix p p ℝ) (B : Matrix p r ℝ) (u0 : ℂ), matrix_analytic_on ℝ H {u0} → matrix_analytic_on ℝ K {u0} →
    (∀ᶠ u in 𝓝 u0, (H u).PosDef ∧ ∀ w : ℂ, matrix_fderiv ℝ H u w = H u * matrix_fderiv ℝ K u (I * w)) →
    Function.Injective B.mulVec → 0 ≤ real_laplacian_complex (fun u => log_det_of_gram_matrix (H u) B) u0 ∧
    (real_laplacian_complex (fun u => log_det_of_gram_matrix (H u) B) u0 = 0 → ∃ C : Matrix r r ℝ, matrix_fderiv ℝ K u0 1 * B = B * C)
def main_result_transcendence : Prop := subfield_containment_prop → derivation_integrality → trace_nonneg_with_commutator_condition_symmetric_matrix_foundation_3 → threshold_at_least_one_diophantine_approximation
def zero_bound_transfer : Prop := (∀ (f : ℂ → ℝ) (u : ℂ), AnalyticAt ℝ f u → IsLocalMax f u → real_laplacian_complex f u ≤ 0) ∧
  (∀ (f f' : ℂ → ℝ) (c : ℝ) (u : ℂ), AnalyticAt ℝ f u → AnalyticAt ℝ f' u →
    real_laplacian_complex (fun z => f z + c * f' z) u = real_laplacian_complex f u + c * real_laplacian_complex f' u) ∧
  ∀ a u : ℂ, u ≠ a → AnalyticAt ℝ (fun t => Real.log ‖t - a‖) u ∧ real_laplacian_complex (fun t => Real.log ‖t - a‖) u = 0 ∧
    AnalyticAt ℝ (fun t => (‖t - a‖ ^ 2)⁻¹) u ∧ 0 < real_laplacian_complex (fun t => (‖t - a‖ ^ 2)⁻¹) u
def subharmonic_constancy : Prop := ∀ (S : Finset ℂ) (ψ : ℂ → ℝ),
  (∀ t0, t0 ∉ S → ∃ r > 0, ∃ 𝓕 : Set (ℂ → ℝ), 𝓕.Finite ∧
    (∀ f ∈ 𝓕, ∀ t ∈ ball t0 r, AnalyticAt ℝ f t ∧ 0 ≤ real_laplacian_complex f t ∧ f t ≤ ψ t) ∧
    ∀ t ∈ ball t0 r, ∃ f ∈ 𝓕, f t = ψ t) →
  (∀ a ∈ S, ∀ ε > 0, ∀ᶠ t in 𝓝[≠] a, ψ t ≤ ε * -Real.log ‖t - a‖) →
  (∀ ε > 0, ∀ᶠ t in Bornology.cobounded ℂ, ψ t ≤ ε * Real.log ‖t‖) →
  ∀ t, t ∉ S → ∀ t', t' ∉ S → ψ t = ψ t'
def laplacian_implies_constancy : Prop := zero_bound_transfer → subharmonic_constancy
def analytic_image_bound : Prop := ∀ f : ℂ → ℂ, DifferentiableOn ℂ f upper_half_plane_abc_analytic_foundation → Set.MapsTo f upper_half_plane_abc_analytic_foundation upper_half_plane_abc_analytic_foundation → ∀ u ∈ upper_half_plane_abc_analytic_foundation,
  (f I).im / sum_lo_sq_times u ≤ (f u).im ∧ ‖f u - (starRingEnd ℂ) (f I)‖ ≤ sum_lo_sq_times u * (f I).im
def base_case_prop : Prop := ∀ (g : ℕ), ∀ v0 ∈ transcendence_flatness_framework g, ∃ C : ℝ, ∀ β : ℂ → upper_triangle_function g, AnalyticOnNhd ℂ β upper_half_plane_abc_analytic_foundation →
  Set.MapsTo β upper_half_plane_abc_analytic_foundation (transcendence_flatness_framework g) → β I = v0 → ∀ u ∈ upper_half_plane_abc_analytic_foundation, ∀ i j, |upper_to_real_block (β u) i j| ≤ C * sum_lo_sq_times u ^ 3
def image_bound_implies_coefficient_bound : Prop := analytic_image_bound → base_case_prop

def valuation_etale_compatibility : Prop := ∀ (d : Type) [Fintype d] (P : Polynomial (MvPolynomial d ℂ)) (kronecker_delta_index : d → ℂ) (residual_vector : ℂ),
  eval_mod_p P kronecker_delta_index residual_vector = 0 → eval_mod_p (Polynomial.derivative P) kronecker_delta_index residual_vector ≠ 0 → ∃ y : (d → ℂ) → ℂ, AnalyticAt ℂ y kronecker_delta_index ∧
    y kronecker_delta_index = residual_vector ∧ (∀ᶠ w in 𝓝 kronecker_delta_index, eval_mod_p P w (y w) = 0) ∧ ∀ᶠ q in 𝓝 (kronecker_delta_index, residual_vector), eval_mod_p P q.1 q.2 = 0 → q.2 = y q.1
def analytic_inverse_function_theorem_symmetric_matrix_foundation_3 : Prop := ∀ (κ : Type) [Fintype κ] (φ : (κ → ℂ) → κ → ℂ) (v : κ → ℂ), AnalyticAt ℂ φ v →
  Function.Injective (fderiv ℂ φ v) → ∃ ψ : (κ → ℂ) → κ → ℂ, AnalyticAt ℂ ψ (φ v) ∧
    (∀ᶠ y in 𝓝 v, ψ (φ y) = y) ∧ ∀ᶠ z in 𝓝 (φ v), φ (ψ z) = z
def field_ring_hom_injective_nonsingular_lift : Prop := ∀ (g : ℕ) (m d e : Type) [Fintype m] [Fintype d] [Fintype e] (U : proper_analytic_action_data g m)
  (Q : bezout_coprime_data d (m ⊕ e)) (kronecker_delta_index : d → ℂ) (q0 : approximation_structure_probabilistic_independence_bounds g e), relation_system_structure U Q kronecker_delta_index q0 → ∃ σ : (d → ℂ) → approximation_structure_probabilistic_independence_bounds g e,
    AnalyticAt ℂ σ kronecker_delta_index ∧ σ kronecker_delta_index = q0 ∧ ∀ᶠ p in 𝓝 (kronecker_delta_index, q0), relation_system_structure U Q p.1 p.2 → p.2 = σ p.1
def local_solution_from_hypotheses : Prop := valuation_etale_compatibility → analytic_inverse_function_theorem_symmetric_matrix_foundation_3 → field_ring_hom_injective_nonsingular_lift
def compact_solution_covering : Prop := ∀ (g : ℕ) (m d e : Type) [Fintype m] [Fintype d] [Fintype e] (U : proper_analytic_action_data g m)
  (Q : bezout_coprime_data d (m ⊕ e)) (kronecker_delta_index : d → ℂ), MvPolynomial.eval kronecker_delta_index Q.h ≠ 0 → ∃ K : Set (approximation_structure_probabilistic_independence_bounds g e), IsCompact K ∧
    (∀ q ∈ K, q.1 ∈ U.Ω) ∧ ∀ᶠ w in 𝓝 kronecker_delta_index, ∀ q, relation_system_structure U Q w q → ∃ γ ∈ U.Γ, fiber_action_on_point γ q ∈ K
def finite_analytic_covering : Prop := ∀ (g : ℕ) (m d e : Type) [Fintype m] [Fintype d] [Fintype e] (U : proper_analytic_action_data g m)
  (Q : bezout_coprime_data d (m ⊕ e)) (kronecker_delta_index : d → ℂ), MvPolynomial.eval kronecker_delta_index Q.h ≠ 0 → ∃ r > 0,
    ∃ 𝓑 : Set (((d → ℂ) → approximation_structure_probabilistic_independence_bounds g e) × Set (approximation_structure_probabilistic_independence_bounds g e)), 𝓑.Finite ∧
      (∀ w ∈ ball kronecker_delta_index r, MvPolynomial.eval w Q.h ≠ 0) ∧
      (∀ b ∈ 𝓑, AnalyticOnNhd ℂ b.1 (ball kronecker_delta_index r) ∧ IsOpen b.2 ∧
        ∀ w ∈ ball kronecker_delta_index r, (b.1 w).1 ∈ U.Ω ∧ ∀ q ∈ b.2, relation_system_structure U Q w q → q = b.1 w) ∧
      ∀ w ∈ ball kronecker_delta_index r, ∀ q, relation_system_structure U Q w q → ∃ γ ∈ U.Γ, ∃ b ∈ 𝓑, fiber_action_on_point γ q ∈ b.2
def branch_covering_from_local_solution : Prop := field_ring_hom_injective_nonsingular_lift → compact_solution_covering → finite_analytic_covering
def zero_sum_existence : Prop := ∀ (g : ℕ) (m d e : Type) [Fintype m] [Fintype d] [Fintype e] (U : proper_analytic_action_data g m)
  (Q : bezout_coprime_data d (m ⊕ e)), good_set_conditions Q.h (analytic_solution_set U Q) U.Γ
def irreducibility_from_hypotheses_group_action_analytic_solution_2 : Prop := group_action_analytic_cocycle → field_ring_hom_injective_nonsingular_lift → finite_analytic_covering → zero_sum_existence
def nonvanishing_set_connected_symmetric_matrix_foundation : Prop := ∀ (d : Type) [Fintype d] (h : MvPolynomial d ℂ), h ≠ 0 →
  IsConnected {w : d → ℂ | MvPolynomial.eval w h ≠ 0}
def connected_component_subgroup : Prop := ∀ (g : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ)
  (S : Set (product_formula_admissible g d e)) (Γ : Subgroup (multiplicative_submultiplicative g)), good_set_conditions h S Γ → ∀ p ∈ S,
    ∃ h_adjoin_result ≤ Γ, good_set_conditions h (connectedComponentIn S p) h_adjoin_result
def connected_component_from_hypothesis_group_action_analytic_solution : Prop := group_action_analytic_cocycle → connected_component_subgroup
def galois_module_decomposition : Prop := ∀ (g : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ)
  (S : Set (product_formula_admissible g d e)) (Γ : Subgroup (multiplicative_submultiplicative g)), good_set_conditions h S Γ → S.Nonempty →
    ∀ w, MvPolynomial.eval w h ≠ 0 → ∃ q, (w, q) ∈ S
def fiber_nonempty_from_hypothesis_group_action_analytic_solution : Prop := nonvanishing_set_connected_symmetric_matrix_foundation → galois_module_decomposition
def lattice_fundamental_domain_bound : Prop := ∀ (g : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ)
  (S : Set (product_formula_admissible g d e)) (Γ : Subgroup (multiplicative_submultiplicative g)), good_set_conditions h S Γ → IsPreconnected S → ∀ F : product_formula_admissible g d e → ℂ,
    (∀ p ∈ S, AnalyticAt ℝ F p) →
    (∃ kronecker_delta_index σ, ContinuousAt σ kronecker_delta_index ∧ ∀ᶠ w in 𝓝 kronecker_delta_index, (w, σ w) ∈ S ∧ F (w, σ w) = 0) → ∀ p ∈ S, F p = 0
def main_hypothesis_implies_covering_group_action_analytic_solution : Prop := group_action_analytic_cocycle → lattice_fundamental_domain_bound
def projection_is_covering_map : Prop := ∀ (g : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ)
  (S : Set (product_formula_admissible g d e)) (Γ : Subgroup (multiplicative_submultiplicative g)), good_set_conditions h S Γ →
    IsCoveringMapOn (fun p : S => p.1.1) {w | MvPolynomial.eval w h ≠ 0}
def hypothesis_implies_covering_group_action_analytic_solution : Prop := group_action_analytic_cocycle → projection_is_covering_map
def analytic_lift_along_path : Prop := ∀ (g : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ)
  (S : Set (product_formula_admissible g d e)) (Γ : Subgroup (multiplicative_submultiplicative g)), good_set_conditions h S Γ → ∀ f : ℂ → d → ℂ, AnalyticOnNhd ℂ f upper_half_plane_abc_analytic_foundation →
    (∀ u ∈ upper_half_plane_abc_analytic_foundation, MvPolynomial.eval (f u) h ≠ 0) → ∀ u0 ∈ upper_half_plane_abc_analytic_foundation, ∀ q, (f u0, q) ∈ S →
      ∃ β : ℂ → approximation_structure_probabilistic_independence_bounds g e, AnalyticOnNhd ℂ β upper_half_plane_abc_analytic_foundation ∧ β u0 = q ∧ ∀ u ∈ upper_half_plane_abc_analytic_foundation, (f u, β u) ∈ S
def hypotheses_implies_analytic_extension : Prop := group_action_analytic_cocycle → projection_is_covering_map → analytic_lift_along_path
end matrix_quadratic_form_bounds.good_uniformization_hypotheses
