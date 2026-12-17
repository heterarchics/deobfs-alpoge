module
public import Proofs.bivariate_series_derivatives
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Complex.TaylorSeries

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.main_result_and_hypothesis_chain
open MvPowerSeries
open scoped ContDiff

namespace entire_function_subalgebra_derivations

variable {f g : (Fin 2 → ℂ) → ℂ}

theorem schwarzlemma_class_differentiable_at (hf : f ∈ entire_function_subalgebra) (z : Fin 2 → ℂ) : DifferentiableAt ℂ f z :=
  (hf z (Set.mem_univ _)).differentiableAt

theorem schwarzlemma_class_fderiv_in_class (hf : f ∈ entire_function_subalgebra) (e : Fin 2 → ℂ) : (fun z => fderiv ℂ f z e) ∈ entire_function_subalgebra := fun z _ =>
  (ContinuousLinearMap.apply ℂ ℂ e).analyticAt _ |>.comp ((AnalyticOnNhd.fderiv hf) z (Set.mem_univ _))

theorem schwarzlemma_class_partial_derivative_in_class (hf : f ∈ entire_function_subalgebra) (i : Fin 2) : partial_fderiv i f ∈ entire_function_subalgebra := schwarzlemma_class_fderiv_in_class hf _

theorem schwarzlemma_class_iterated_partial_derivative (hf : f ∈ entire_function_subalgebra) (i : Fin 2) (n : ℕ) : (partial_fderiv i)^[n] f ∈ entire_function_subalgebra := by
  induction n generalizing f with
  | zero => exact hf
  | succ n ih => exact Function.iterate_succ_apply _ _ _ ▸ ih (schwarzlemma_class_partial_derivative_in_class hf i)

theorem derivative_add_entire_function_subalgebra_derivations (hf : f ∈ entire_function_subalgebra) (hg : g ∈ entire_function_subalgebra) (i : Fin 2) :
    partial_fderiv i (f + g) = partial_fderiv i f + partial_fderiv i g := funext fun z => by
  simp [partial_fderiv, fderiv_add (schwarzlemma_class_differentiable_at hf z) (schwarzlemma_class_differentiable_at hg z)]

theorem derivative_smul_entire_function_subalgebra_derivations (hf : f ∈ entire_function_subalgebra) (c : ℂ) (i : Fin 2) : partial_fderiv i (c • f) = c • partial_fderiv i f :=
  funext fun z => by simp [partial_fderiv, fderiv_const_smul (schwarzlemma_class_differentiable_at hf z)]

theorem derivative_mul_entire_function_subalgebra_derivations (hf : f ∈ entire_function_subalgebra) (hg : g ∈ entire_function_subalgebra) (i : Fin 2) :
    partial_fderiv i (f * g) = partial_fderiv i f * g + f * partial_fderiv i g := funext fun z => by
  change fderiv ℂ (f * g) z _ = _
  rw [fderiv_mul (schwarzlemma_class_differentiable_at hf z) (schwarzlemma_class_differentiable_at hg z)]
  simp [partial_fderiv]
  ring

theorem derivative_const_entire_function_subalgebra_derivations (c : ℂ) (i : Fin 2) : partial_fderiv i (fun _ => c) = 0 := funext fun z => by
  simp [partial_fderiv]

theorem derivative_commute (hf : f ∈ entire_function_subalgebra) : partial_fderiv 0 (partial_fderiv 1 f) = partial_fderiv 1 (partial_fderiv 0 f) := by
  have second : ∀ (z : Fin 2 → ℂ) (e e' : Fin 2 → ℂ), fderiv ℂ (fun w => fderiv ℂ f w e) z e' = fderiv ℂ (fderiv ℂ f) z e' e :=
    fun z e e' => by
      rw [fderiv_clm_apply ((AnalyticOnNhd.fderiv hf z (Set.mem_univ _)).differentiableAt)
        (differentiableAt_const e)]
      simp
  funext z
  change fderiv ℂ (fun w => fderiv ℂ f w (Pi.single 1 1)) z (Pi.single 0 1) =
    fderiv ℂ (fun w => fderiv ℂ f w (Pi.single 0 1)) z (Pi.single 1 1)
  rw [second, second]
  exact ((hf z (Set.mem_univ _)).contDiffAt (n := ω)).isSymmSndFDerivAt_of_omega _ _

theorem derivative_iterate_commute (hf : f ∈ entire_function_subalgebra) (n : ℕ) :
    (partial_fderiv 1)^[n] (partial_fderiv 0 f) = partial_fderiv 0 ((partial_fderiv 1)^[n] f) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, ← derivative_commute hf, ih (schwarzlemma_class_partial_derivative_in_class hf 1),
      Function.iterate_succ_apply]

theorem derivative_iterate_add (hf : f ∈ entire_function_subalgebra) (hg : g ∈ entire_function_subalgebra) (i : Fin 2) (n : ℕ) :
    (partial_fderiv i)^[n] (f + g) = (partial_fderiv i)^[n] f + (partial_fderiv i)^[n] g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, derivative_add_entire_function_subalgebra_derivations hf hg,
      ih (schwarzlemma_class_partial_derivative_in_class hf i) (schwarzlemma_class_partial_derivative_in_class hg i), Function.iterate_succ_apply, Function.iterate_succ_apply]

theorem derivative_iterate_smul (hf : f ∈ entire_function_subalgebra) (c : ℂ) (i : Fin 2) (n : ℕ) :
    (partial_fderiv i)^[n] (c • f) = c • (partial_fderiv i)^[n] f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, derivative_smul_entire_function_subalgebra_derivations hf, ih (schwarzlemma_class_partial_derivative_in_class hf i),
      Function.iterate_succ_apply]

theorem derivative_iterate_translation (y : Fin 2 → ℂ) (i : Fin 2) (n : ℕ) (f : (Fin 2 → ℂ) → ℂ) :
    (partial_fderiv i)^[n] (fun z => f (z + y)) = fun z => (partial_fderiv i)^[n] f (z + y) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ← ih]
    congr 1
    funext z
    simp [partial_fderiv, fderiv_comp_add_right]

end entire_function_subalgebra_derivations

end valuation_height_bounds_4.main_result_and_hypothesis_chain
