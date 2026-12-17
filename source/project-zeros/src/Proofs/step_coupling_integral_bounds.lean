module

public import Proofs.step_indicator_integrals
public import Proofs.convex_projection_geometry_2

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.step_function_structure_entropy_decomposition_determinant.dual_step_coupling_integrals
open normed_smul_metric_space
variable {L : Type*} [valued_complete_lattice L]

theorem submodular_inequality_dual_step_coupling_integrals (x : step_function_structure_entropy_decomposition_determinant L) (S T : L) :
    inner_product_form (of_submodule S) x + inner_product_form (of_submodule T) x ≤ inner_product_form (of_submodule (S ⊔ T)) x + inner_product_form (of_submodule (S ⊓ T)) x := by
  have i := fun U : L => lattice_meet_integrable U x
  simp only [inner_product_step_of_set]
  rw [← integral_add (i S) (i T), ← integral_add (i _) (i _)]
  refine integral_mono ((i S).add (i T)) ((i _).add (i _)) fun a => ?_
  have h := valued_lattice.meet_sum_inequality (x.step a) S T
  simp only [inf_comm (x.step a)] at h
  split_ifs <;> linarith [valued_lattice.val_add_modular (L := L) S T]

theorem distance_equals_sqrt_product_poly_erase (S T : L) : dist (of_submodule S) (of_submodule T) = √(valued_lattice.D1_lt_d S T) := by
  rw [← dist_sq_eq_inner, Real.sqrt_sq dist_nonneg]

theorem lipschitz_bound_dual_step_coupling_integrals (S T : L) (x : step_function_structure_entropy_decomposition_determinant L) :
    |inner_product_form (of_submodule S) x - inner_product_form (of_submodule T) x| ≤ norm_from_origin x * √(valued_lattice.D1_lt_d S T) := by
  rw [inner_symm_normed_cone_structure (of_submodule S), inner_symm_normed_cone_structure (of_submodule T), ← distance_equals_sqrt_product_poly_erase]
  exact cross_inner_product_approx x _ _

theorem monotone_in_order (S : L) {x y : step_function_structure_entropy_decomposition_determinant L} (h : x ≤ y) : inner_product_form (of_submodule S) x ≤ inner_product_form (of_submodule S) y := by
  rw [inner_product_step_of_set, inner_product_step_of_set]
  exact integral_mono (lattice_meet_integrable S x) (lattice_meet_integrable S y) fun a =>
    sub_le_sub_right (valued_lattice.val_monotone_modular_lattice_metric_4 (inf_le_inf_left S (h a))) _

theorem antisymmetry_with {x y : step_function_structure_entropy_decomposition_determinant L} (h : x ≤ y) (hm : y.step_mean ≤ x.step_mean) : x = y := by
  have key := integrable_ae_eq_of_integral_le (lattice_meet_integrable ⊤ x) (lattice_meet_integrable ⊤ y)
    (Eventually.of_forall fun a => sub_le_sub_right (valued_lattice.val_monotone_modular_lattice_metric_4 (inf_le_inf_left ⊤ (h a))) _)
    (by rwa [← inner_product_step_of_set, ← inner_product_step_of_set, eval_top_equals_norm, eval_top_equals_norm])
  exact step_function_structure_entropy_decomposition_determinant.ext (funext fun a => valued_lattice.antisymmetry_of_val (h a) (ae_eq_of_left_continuous
    (key.mono fun a ha => by simpa using ha) (step_val_left_continuous_dual_step_coupling_integrals x a)
    (step_val_left_continuous_dual_step_coupling_integrals y a)).ge)

private theorem step_zero_galvo_connection (x : step_function_structure_entropy_decomposition_determinant L) (S : L) : inner_product_form (of_submodule S) x ≤ inner_product_form (of_submodule (x.step 0)) x ∧
    (inner_product_form (of_submodule (x.step 0)) x ≤ inner_product_form (of_submodule S) x → S ≤ x.step 0) := by
  have hle : ∀ b, (val (S ⊓ x.step b) - if b ≤ 0 then val S else 0) ≤
      val (x.step 0 ⊓ x.step b) - if b ≤ 0 then val (x.step 0) else 0 := fun b => by
    split_ifs with hb
    · simp [inf_eq_left.2 (x.anti hb), valued_lattice.val_monotone_modular_lattice_metric_4 inf_le_left]
    · simp [inf_eq_right.2 (x.anti (not_le.1 hb).le), valued_lattice.val_monotone_modular_lattice_metric_4 inf_le_right]
  rw [inner_product_step_of_set, inner_product_step_of_set]
  refine ⟨integral_mono (lattice_meet_integrable _ x) (lattice_meet_integrable _ x) hle,
    fun h => ?_⟩
  have hae := integrable_ae_eq_of_integral_le (lattice_meet_integrable S x) (lattice_meet_integrable _ x)
    (Eventually.of_forall hle) h
  exact inf_eq_left.1 (valued_lattice.antisymmetry_of_val inf_le_left (tendsto_le_of_ae_le_left
    (hae.mono fun b hb corollary_Q => by simpa [corollary_Q.le, inf_eq_left.2 (x.anti corollary_Q.le)] using hb.ge)
    tendsto_const_nhds (val_meet_step_left_continuous S x 0)))

theorem step_characterization (x : step_function_structure_entropy_decomposition_determinant L) (a : ℝ) (S : L) :
    inner_product_form (of_submodule S) x - a * val S ≤ inner_product_form (of_submodule (x.step a)) x - a * val (x.step a) ∧
    (inner_product_form (of_submodule (x.step a)) x - a * val (x.step a) ≤ inner_product_form (of_submodule S) x - a * val S → S ≤ x.step a) := by
  simpa [pairing_add_const_left, step_mean_eq_val, sub_eq_add_neg] using step_zero_galvo_connection (x.translate_step (-a)) S

theorem integral_inequality_midpoint {x y : step_function_structure_entropy_decomposition_determinant L} (h : ∀ a, 0 ≤ inner_product_form (of_submodule (x.step a)) y) (c : ℝ) :
    ∫ a, max (a - c) 0 ∂x.pushforward_measure ≤ ∫ a, max (a - c) 0 ∂(x ⊞₂ y).pushforward_measure := by
  have hc : Continuous fun a : ℝ => max (a - c) 0 := by fun_prop
  rw [sup_convolution_marginal_sum, ← joint_measure_fst_marginal_eq x y,
    integral_map measurable_fst.aemeasurable hc.aestronglyMeasurable,
    integral_map (by fun_prop : Measurable fun p : ℝ × ℝ => p.1 + p.2).aemeasurable
      hc.aestronglyMeasurable]
  have i_two_ge_one : Integrable (fun p : ℝ × ℝ => max (p.1 - c) 0) (joint_step_measure x y) :=
    ((pair_fst_integrable x y).sub (integrable_const c)).pos_part
  have alpha_plus_three_le_two_pow_i_two : Integrable (fun p : ℝ × ℝ => if c ≤ p.1 then p.2 else 0) (joint_step_measure x y) :=
    (pair_snd_integrable x y).indicator (measurableSet_le measurable_const measurable_fst)
  calc ∫ p, max (p.1 - c) 0 ∂joint_step_measure x y
      ≤ ∫ p, max (p.1 - c) 0 ∂joint_step_measure x y + ∫ p, (if c ≤ p.1 then p.2 else 0) ∂joint_step_measure x y :=
        le_add_of_nonneg_right (by rw [← pairing_step_integral_formula]; exact h c)
    _ = ∫ p, (max (p.1 - c) 0 + if c ≤ p.1 then p.2 else 0) ∂joint_step_measure x y :=
        (integral_add i_two_ge_one alpha_plus_three_le_two_pow_i_two).symm
    _ ≤ ∫ p, max (p.1 + p.2 - c) 0 ∂joint_step_measure x y := integral_mono (i_two_ge_one.add alpha_plus_three_le_two_pow_i_two)
        (((pair_fst_integrable x y).add (pair_snd_integrable x y)).sub (integrable_const c)).pos_part
        fun p => by grind

end entropy_decomposition_determinant.step_function_structure_entropy_decomposition_determinant.dual_step_coupling_integrals
