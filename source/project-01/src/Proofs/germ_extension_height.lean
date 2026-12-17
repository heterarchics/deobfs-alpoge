import Proofs.germ_extension_height_bounds_2

noncomputable section
namespace bounded_height_framework_2.V.height_bound_roth_theorem.germ_extension_height_bounds.germ_extension_and_height_bounds

namespace germ_linear_independence

theorem val_preserves_ite_one_zero {K F : Type} [Field K] [Field F] (z : bounded_height_framework_2.V.pointed_stalk_hom K F) (p : Prop) [Decidable p] :
    z.val (if p then (1 : K) else 0) = if p then 1 else 0 := by
  split_ifs
  · simp only [bounded_height_framework_2.V.pointed_stalk_hom.val, z.A.one_mem, ↓reduceDIte]
    exact z.φ.map_one
  · simp only [bounded_height_framework_2.V.pointed_stalk_hom.val, z.A.zero_mem, ↓reduceDIte]
    exact z.φ.map_zero

end germ_linear_independence

theorem instance_germ_extension_and_height_bounds : germ_linear_independence := by
  intro F _ 𝒢 κ γ e y he hy
  classical
  rw [linearIndependent_iff']
  intro s g hg i hi
  obtain ⟨l, hl⟩ := hy i
  have h := congrFun hg l
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Matrix.row, Germ.row_at_label,
    Matrix.of_apply, Function.comp_apply, hl, 𝒢.dual, he.eq_iff, germ_linear_independence.val_preserves_ite_one_zero] at h
  simpa [he.eq_iff, hi] using h

end bounded_height_framework_2.V.height_bound_roth_theorem.germ_extension_height_bounds.germ_extension_and_height_bounds
