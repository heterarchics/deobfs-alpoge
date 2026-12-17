module

public import Proofs.modular_lattice_metric

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
universe u

@[ext] structure step_function_structure_entropy_decomposition_determinant (L : Type*) [valued_complete_lattice L] where
  step : ℝ → L
  anti : Antitone step
  left : ∀ a, step a = ⨅ b ∈ Set.Iio a, step b
  top : ⨆ a, step a = ⊤
  bot : ⨅ a, step a = ⊥
  h_integrable_on : IntegrableOn (fun a => a * val (step a)) (Set.Ioi 0)
  h_integrable_4 : IntegrableOn (fun a => a * (lift_sum_formula L - val (step a))) (Set.Iio 0)

structure step_function_props {L : Type*} [valued_complete_lattice L] (step : ℝ → L) : Prop where
  anti : Antitone step
  left : ∀ a, step a = ⨅ b ∈ Set.Iio a, step b
  top : ⨆ a, step a = ⊤
  bot : ⨅ a, step a = ⊥
  h_integrable_on : IntegrableOn (fun a => a * val (step a)) (Set.Ioi 0)
  h_integrable_4 : IntegrableOn (fun a => a * (lift_sum_formula L - val (step a))) (Set.Iio 0)

namespace step_function_structure_entropy_decomposition_determinant
variable {L : Type*} [valued_complete_lattice L]
@[reducible] def of_exists_and_bound (s : ℝ → L) (h : step_function_props s) : step_function_structure_entropy_decomposition_determinant L :=
  ⟨s, h.anti, h.left, h.top, h.bot, h.h_integrable_on, h.h_integrable_4⟩
theorem step_preserves_path_property (x : step_function_structure_entropy_decomposition_determinant L) : step_function_props x.step :=
  ⟨x.anti, x.left, x.top, x.bot, x.h_integrable_on, x.h_integrable_4⟩
def cross_rel (x y : step_function_structure_entropy_decomposition_determinant L) (r : ℝ) : ℝ := ∫ a, valued_lattice.rel (x.step a) (y.step (a - r))
def symmetric_distance_orthogonal_pair_lattice_steps (x y : step_function_structure_entropy_decomposition_determinant L) : ℝ := √(2 * ∫ r in Set.Ioi (0:ℝ), (cross_rel x y r + cross_rel y x r))
end step_function_structure_entropy_decomposition_determinant

end entropy_decomposition_determinant
