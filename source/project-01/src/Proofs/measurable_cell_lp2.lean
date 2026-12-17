module

public import Proofs.measure_cell_lattice

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.measurable_filtration_measure
variable {Ω : Type*} [MeasurableSpace Ω] {L : Type*} [valued_complete_lattice L]

theorem measurable_cell_determines_Lp2 (C : measure_cell_structure Ω L) {g : Ω → ℝ} (hg : Measurable g) {x : step_function_structure_entropy_decomposition_determinant L}
    (h : ∀ a, C.cell {ω | a ≤ g ω} = x.step a) : MemLp g 2 C.ν := by
  have law : x.ad_equiv_t_scalar_action = C.ν.map g := step_function_structure_entropy_decomposition_determinant.unique_by_step x fun a => by
    rw [map_measureReal_apply hg measurableSet_Ici, ← h]
    exact (C.cell_measure_eq _ (hg measurableSet_Ici)).symm
  exact (law ▸ step_function_structure_entropy_decomposition_determinant.identity_memLp2 x : MemLp (fun a : ℝ => a) 2 (C.ν.map g)).comp_of_map hg.aemeasurable

theorem exists_Lp2_function_matching_cells (C : measure_cell_structure Ω L) {g : Ω → ℝ} (hg : Measurable g) {x x' : step_function_structure_entropy_decomposition_determinant L}
    (h : ∀ a, C.cell {ω | a ≤ g ω} = x.step a ∧ C.cell {ω | a ≤ -g ω} = x'.step a) :
    ∃ f : Lp ℝ 2 C.ν, f =ᵐ[C.ν] g ∧ C.tag_of f = x ∧ C.tag_of (-f) = x' := by
  have mem := measurable_cell_determines_Lp2 C hg fun a => (h a).1
  refine ⟨mem.toLp g, mem.coeFn_toLp, step_function_structure_entropy_decomposition_determinant.ext (funext fun a => ?_), step_function_structure_entropy_decomposition_determinant.ext (funext fun a => ?_)⟩
  · exact (C.to_stepFunction_ae_eq _ hg mem.coeFn_toLp a).trans (h a).1
  · exact (C.to_stepFunction_ae_eq _ hg.neg ((Lp.coeFn_neg _).trans mem.coeFn_toLp.neg) a).trans (h a).2

end entropy_decomposition_determinant.measurable_filtration_measure
