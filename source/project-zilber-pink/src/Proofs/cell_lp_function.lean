module

public import Proofs.measure_cell_lattice

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.measurable_filtration_measure
variable {Ω : Type*} [MeasurableSpace Ω] {L : Type*} [valued_complete_lattice L]

theorem cell_indicator_is_Lp2 (C : measure_cell_structure Ω L) {g : Ω → ℝ} (hg : Measurable g) {x : step_function_structure_entropy_decomposition_determinant L}
    (h : ∀ a, C.cell {ω | a ≤ g ω} = x.step a) : MemLp g 2 C.ν := by
  have e : C.ν.map g = x.measure_m_equals_opaque_constant := by
    refine (Measure.ext_of_Ici _ _ fun a => ?_)
    rw [Measure.map_apply hg measurableSet_Ici]
    have h1 := C.cell_measure_eq {ω | a ≤ g ω} (measurableSet_le measurable_const hg)
    rw [h a, ← step_function_structure_entropy_decomposition_determinant.real_icI_eq_val_step] at h1
    have h2 : g ⁻¹' Set.Ici a = {ω | a ≤ g ω} := rfl
    rw [h2]
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 h1.symm
  have hm := step_function_structure_entropy_decomposition_determinant.identity_memLp_two x
  rw [← e] at hm
  exact (memLp_map_measure_iff (g := fun a : ℝ => a) aestronglyMeasurable_id hg.aemeasurable).1 hm

theorem exists_lp_function_matching_cell_decomposition (C : measure_cell_structure Ω L) {g : Ω → ℝ} (hg : Measurable g) {x x' : step_function_structure_entropy_decomposition_determinant L}
    (h : ∀ a, C.cell {ω | a ≤ g ω} = x.step a ∧ C.cell {ω | a ≤ -g ω} = x'.step a) :
    ∃ f : Lp ℝ 2 C.ν, f =ᵐ[C.ν] g ∧ C.tag_of f = x ∧ C.tag_of (-f) = x' := by
  have hL := cell_indicator_is_Lp2 C hg fun a => (h a).1
  refine ⟨hL.toLp g, hL.coeFn_toLp, ?_, ?_⟩
  · exact step_function_structure_entropy_decomposition_determinant.ext (funext fun a => (C.step_function_eq_cell_ae _ hg hL.coeFn_toLp a).trans (h a).1)
  · have hn : (-hL.toLp g : Lp ℝ 2 C.ν) =ᵐ[C.ν] fun ω => -g ω :=
      (Lp.coeFn_neg _).trans (hL.coeFn_toLp.mono fun ω hω => by simp [hω])
    exact step_function_structure_entropy_decomposition_determinant.ext (funext fun a => (C.step_function_eq_cell_ae _ hg.neg hn a).trans (h a).2)

end entropy_decomposition_determinant.measurable_filtration_measure
