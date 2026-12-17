module

public import Proofs.shift_measure_integrability
import Proofs.step_function_copair_integral

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
namespace step_function_structure_entropy_decomposition_determinant
open normed_smul_metric_space
variable {L : Type*} [valued_complete_lattice L]

theorem stepwise_le_implies_pairwise_le {x y : step_function_structure_entropy_decomposition_determinant L} (h : ∀ a, x.step a ≤ y.step a) : ∀ᵐ p ∂joint_step_measure x y, p.1 ≤ p.2 := by
  have null : ∀ a : ℚ, ∀ᵐ p ∂joint_step_measure x y, p ∉ Ici (a : ℝ) ×ˢ univ \ Ici (a : ℝ) ×ˢ Ici (a : ℝ) := fun a => by
    refine measure_eq_zero_iff_ae_notMem.1 ((measureReal_eq_zero_iff).1 ?_)
    rw [measureReal_sdiff (prod_mono le_rfl (subset_univ _)) (measurableSet_Ici.prod measurableSet_Ici),
      pair_measure_half_line, pair_measure_quadrant_formula, inf_eq_left.2 (h _), sub_self]
  filter_upwards [ae_all_iff.2 null] with p hp
  by_contra hlt
  obtain ⟨a, h₂, h₁⟩ := exists_rat_btwn (not_le.1 hlt)
  exact hp a ⟨⟨h₁.le, mem_univ _⟩, fun hmem => h₂.not_ge hmem.2⟩

theorem stepwise_le_equal_total_mass {x y : step_function_structure_entropy_decomposition_determinant L} (h : ∀ a, x.step a ≤ y.step a) (hm : y.step_mean ≤ x.step_mean) : x.ad_equiv_t_scalar_action = y.ad_equiv_t_scalar_action := by
  have eq : (fun p : ℝ × ℝ => p.1) =ᵐ[joint_step_measure x y] fun p => p.2 := by
    rw [← integral_eq_iff_of_ae_le (pair_fst_integrable x y) (pair_snd_integrable x y) (stepwise_le_implies_pairwise_le h)]
    refine le_antisymm (integral_mono_ae (pair_fst_integrable x y) (pair_snd_integrable x y) (stepwise_le_implies_pairwise_le h)) ?_
    rwa [← x_mean_via_measure, ← y_mean_via_measure]
  rw [← coupling_fst_map_eq x y, ← coupling_snd_map_eq x y]
  exact Measure.map_congr eq

theorem inf_step_le_z_step {x y z : step_function_structure_entropy_decomposition_determinant L} (h : ∀ a b, x.step a ⊓ y.step b ≤ z.step (a + b)) (c : ℝ) :
    (x ⊞₂ y).step c ≤ z.step c := by
  rw [add_step, z.left c]
  refine iInf₂_mono fun c' _ => iSup_le fun a => ?_
  simpa using h a (c' - a)

theorem inf_step_eq_convolution_mass {x y z : step_function_structure_entropy_decomposition_determinant L} (h : ∀ a b, x.step a ⊓ y.step b ≤ z.step (a + b))
    (hm : z.step_mean ≤ x.step_mean + y.step_mean) : z.ad_equiv_t_scalar_action = (joint_step_measure x y).map fun p => p.1 + p.2 := by
  rw [← sup_convolution_vdistribution_formula, stepwise_le_equal_total_mass (inf_step_le_z_step h) (by rwa [sup_additivity_of_v])]

end step_function_structure_entropy_decomposition_determinant
end entropy_decomposition_determinant
