module

public import Proofs.joint_measure_shifts
import Proofs.step_function_integration_2

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
namespace step_function_structure_entropy_decomposition_determinant
open normed_smul_metric_space
variable {L : Type*} [valued_complete_lattice L]

theorem stepwise_le_implies_ae_le {x y : step_function_structure_entropy_decomposition_determinant L} (h : ∀ a, x.step a ≤ y.step a) : ∀ᵐ p ∂joint_step_measure x y, p.1 ≤ p.2 := by
  have hq : ∀ q : ℚ, joint_step_measure x y (Ici (q : ℝ) ×ˢ Iio (q : ℝ)) = 0 := fun q => by
    rw [← measureReal_eq_zero_iff (measure_ne_top _ _), product_measure_real_part_on_strip, valued_lattice.rel_zero_of_le (h q)]
  rw [ae_iff]
  refine measure_mono_null (fun p hp => ?_) (measure_iUnion_null hq)
  obtain ⟨q, h1, h2⟩ := exists_rat_btwn (not_le.1 hp)
  exact mem_iUnion.2 ⟨q, mem_prod.2 ⟨h2.le, h1⟩⟩

theorem equal_mass_from_step_and_reverse {x y : step_function_structure_entropy_decomposition_determinant L} (h : ∀ a, x.step a ≤ y.step a) (hm : y.step_mean ≤ x.step_mean) :
    x.measure_m_equals_opaque_constant = y.measure_m_equals_opaque_constant := by
  have hle : ∀ᵐ p ∂joint_step_measure x y, 0 ≤ p.2 - p.1 := (stepwise_le_implies_ae_le h).mono fun p hp => sub_nonneg.2 hp
  have hi : Integrable (fun p : ℝ × ℝ => p.2 - p.1) (joint_step_measure x y) :=
    (pair_snd_integrable x y).sub (pair_fst_integrable x y)
  have h0 : ∫ p, (p.2 - p.1) ∂joint_step_measure x y = 0 := by
    refine le_antisymm ?_ (integral_nonneg_of_ae hle)
    rw [integral_sub (pair_snd_integrable x y) (pair_fst_integrable x y), ← x_mean_via_measure, ← y_mean_via_measure]
    linarith
  have he := (integral_eq_zero_iff_of_nonneg_ae hle hi).1 h0
  rw [← joint_measure_fst_marginal_eq x y, ← product_measure_snd_eq_second x y]
  exact Measure.map_congr (he.mono fun p hp => by simpa [sub_eq_zero, eq_comm] using hp)

theorem inf_step_le_z_step {x y z : step_function_structure_entropy_decomposition_determinant L} (h : ∀ a b, x.step a ⊓ y.step b ≤ z.step (a + b)) (c : ℝ) :
    (x ⊞₂ y).step c ≤ z.step c := by
  rw [add_step_in_D, z.left c]
  refine iInf₂_mono fun c' _ => iSup_le fun a => ?_
  simpa using h a (c' - a)

theorem subadditive_step_coupling_identity {x y z : step_function_structure_entropy_decomposition_determinant L} (h : ∀ a b, x.step a ⊓ y.step b ≤ z.step (a + b))
    (hm : z.step_mean ≤ x.step_mean + y.step_mean) : z.measure_m_equals_opaque_constant = (joint_step_measure x y).map fun p => p.1 + p.2 := by
  rw [← sup_convolution_marginal_sum]
  exact (equal_mass_from_step_and_reverse (inf_step_le_z_step h) (by rwa [sup_additivity_of_v])).symm

end step_function_structure_entropy_decomposition_determinant
end entropy_decomposition_determinant
