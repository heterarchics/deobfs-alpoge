import Mathlib
import Proofs.immersion_fibering_measurable
import Proofs.path_lift_concatenation
import Proofs.taylor_approximation_shift

set_option autoImplicit false

namespace approximation_growth_bounds.smooth_fiber_analysis

open bounded_height_finiteness.K bounded_height_finiteness.K.smoothness_algebra bounded_height_finiteness.K.bounded_function_algebra bounded_height_finiteness.K.approximation_transfer_2 Set Module MeasureTheory Filter Topology Function
open scoped ENNReal

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {κ kappa_witness μ ι : Type} [Fintype κ] [Fintype kappa_witness] [Fintype μ]
  {U : Set X} {N : ℕ} {x : X}

theorem fderiv_parametric_family {Φ : X → κ → ℝ} (h : DifferentiableAt ℝ Φ x) (ζ : X) (i : κ) :
    fderiv ℝ Φ x ζ i = fderiv ℝ (fun y => Φ y i) x ζ := by rw [fderiv_apply h]; rfl

theorem smooth_family_from_pointwise {X : Type} {C : matrix_inverse_data X} {d : ℕ} {F : X → κ → ℝ} (h : ∀ i, hermitian_complex_structure C d fun x => F x i) : weakly_constructible C d F := fun l => by
  classical
  exact .congr (fun x _ => (l.toLinearMap.pi_apply_eq_sum_univ (F x)).trans (Finset.sum_congr rfl fun i _ => mul_comm _ _))
    (poly_eval_coeff_decomposition Finset.univ fun i => bounded_scalar_mult_bounded_function_algebra (h i) _)

theorem cont_diff_sum_elim {H : X → kappa_witness → ℝ} {l : X → μ → ℝ} (h : ContDiffOn ℝ 1 H U) (h' : ContDiffOn ℝ 1 l U) :
    ContDiffOn ℝ 1 (fun x => Sum.elim (H x) (l x)) U :=
  contDiffOn_pi.2 (by rintro (i | i); exacts [contDiffOn_pi.1 h i, contDiffOn_pi.1 h' i])

theorem fderiv_sum_elim {H : X → kappa_witness → ℝ} {l : X → μ → ℝ} (h : DifferentiableAt ℝ H x) (h' : DifferentiableAt ℝ l x) (ζ : X) :
    fderiv ℝ (fun x => Sum.elim (H x) (l x)) x ζ = Sum.elim (fderiv ℝ H x ζ) (fderiv ℝ l x ζ) := funext fun i => by
  rw [fderiv_parametric_family (differentiableAt_pi.2 (by rintro (i | i); exacts [differentiableAt_pi.1 h i, differentiableAt_pi.1 h' i]))]
  rcases i with i | i
  exacts [(fderiv_parametric_family h ζ i).symm, (fderiv_parametric_family h' ζ i).symm]

structure triple_complementary_flag (C : matrix_inverse_data X) (M : ℕ) (ξ : X → X →L[ℝ] X) (l : X → μ → ℝ) (B : Set (μ → ℝ)) (ψ : ι → X → ℝ) (K : ℕ) : Prop where
  cd : ContDiffOn ℝ 1 l C.U
  proper_subgroup_existence : ∃ m : X → (μ → ℝ) →L[ℝ] μ → ℝ, (∀ x ∈ C.U, Injective (m x)) ∧ ∀ e, weakly_constructible C M fun x => m x (fderiv ℝ l x (ξ x e))
  to_mvpolynomial : ∀ j, hermitian_complex_structure C M (ψ j)
  extract_witness_from_existential_bounded_field_degree_framework : ∀ x ∈ C.U, l x ∈ B → (∀ j, |ψ j x| ≤ K) ∧
    ∀ a ζ, ∃ j, |fderiv ℝ (fun y => l y a) x ζ| ≤ K * |fderiv ℝ (ψ j) x ζ|

end approximation_growth_bounds.smooth_fiber_analysis
