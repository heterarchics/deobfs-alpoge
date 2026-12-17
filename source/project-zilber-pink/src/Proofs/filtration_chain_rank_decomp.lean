module
public import Proofs.witt_submodule_lattice
public import Proofs.step_function_convolution_3
public import Proofs.weight_subadditivity_projection

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
universe u
open matroid_structure_entropy_decomposition_determinant_4 matroid_structure_entropy_decomposition_determinant_4.Sub normed_smul_metric_space

namespace finite_strict_complete_distance
variable {R : Type} [CommRing R] {M : finite_strict_complete_distance.{u} R} {ι : Type} [Fintype ι]
namespace filtration_x
variable (C : M.filtration_x)

theorem rank_decomposition_filtration_chain_constructions (S : Fin C.n → M.Sub ι) :
    theta_log_map (M := C.to_onnf_abbrev) (C.tensor_step_sup S) = ∑ j, (theta_log_map (S j ⊓ C.up ι j) - theta_log_map (S j ⊓ C.low ι j)) := by
  simp only [rank_interval_eq_sum_diff, cell_measure_eq_real_measure]

theorem rank_difference_bound_filtration_chain_constructions {S S' : Fin C.n → M.Sub ι} (h : ∀ j, S' j ≤ S j) :
    theta_log_map (M := C.to_onnf_abbrev) (C.tensor_step_sup S) - theta_log_map (M := C.to_onnf_abbrev) (C.tensor_step_sup S') ≤ ∑ j, (theta_log_map (S j) - theta_log_map (S' j)) := by
  rw [rank_decomposition_filtration_chain_constructions, rank_decomposition_filtration_chain_constructions, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  have m := rank_modular_law_matroid_filtration_valuation (S j ⊓ C.up ι j) (S' j)
  rw [inf_right_comm, inf_eq_right.2 (h j)] at m
  linarith [val_strictMono_x.monotone (sup_le (inf_le_left (b := C.up ι j)) (h j)),
    val_strictMono_x.monotone (inf_le_inf_right (C.low ι j) (h j))]

theorem step_function_measurable_filtration_chain_constructions (c : Fin C.n → ℝ) (y : M.F) :
    step_function_props (L := C.to_onnf_abbrev.Sub Unit) fun a => C.tensor_step_sup fun j => y.step (a + c j) := by
  refine step_function_structure_entropy_decomposition_determinant.antitone_decomposition_criterion (fun j => y.translate_step (-c j)) (fun a b hab => C.prod_mono_2 fun j =>
    C.cell_monotone_ae_subset j (y.anti (by linarith))) (fun a b hab => ?_) (fun a => ?_) (fun a => ?_) <;>
    simp only [step_function_structure_entropy_decomposition_determinant.shift_step_eq_translate, sub_neg_eq_add, val_unfold]
  · exact C.rank_difference_bound_filtration_chain_constructions fun j => y.anti (by linarith)
  · simpa [C.interval_eq_bot_of_below_low (S := fun _ => (⊥ : M.Sub Unit)) fun _ => bot_le, rank_bot_zero] using
      C.rank_difference_bound_filtration_chain_constructions (S' := fun _ => ⊥) (S := fun j => y.step (a + c j)) fun _ => bot_le
  · simpa [C.interval_eq_top_of_above_up (S := fun _ => (⊤ : M.Sub Unit)) fun _ => le_top, entropy_decomposition_determinant.lift_sum_formula,
      val_unfold] using
      C.rank_difference_bound_filtration_chain_constructions (S := fun _ => ⊤) (S' := fun j => y.step (a + c j)) fun _ => le_top

def coprimality_of_Z_up (c : Fin C.n → ℝ) (y : M.F) : C.to_onnf_abbrev.F := step_function_structure_entropy_decomposition_determinant.of_exists_and_bound _ (C.step_function_measurable_filtration_chain_constructions c y)
theorem shifted_flag_step_evaluation (c : Fin C.n → ℝ) (y : M.F) (a : ℝ) : (C.coprimality_of_Z_up c y).step a = C.tensor_step_sup fun j => y.step (a + c j) := rfl
theorem zero_shift_step_identity (y : M.F) (a : ℝ) : (C.chain_module_map y).step a = C.chain_order_hom Unit (y.step a) := rfl
theorem projection_zero_index (y : M.F) : C.coprimality_of_Z_up 0 y = C.chain_module_map y := step_function_structure_entropy_decomposition_determinant.ext (funext fun a => by
  simp only [shifted_flag_step_evaluation, zero_shift_step_identity, single_sub_interval_eq_interval_const, Pi.zero_apply, add_zero])
theorem projection_homogeneous (t : ℝ≥0) (y : M.F) : C.chain_module_map (t • y) = t • C.chain_module_map y :=
  step_function_structure_entropy_decomposition_determinant.map_smul_orthogonal_pair_lattice_steps _ _ _ t y
theorem contraction_preserves_first_component (y : M.F) : (C.chain_module_map y).step_mean = y.step_mean := step_function_structure_entropy_decomposition_determinant.map_preserves_mean _ _ _ y
theorem contraction_preserves_second_component (y : M.F) : (C.chain_module_map y).measure_m_equals_opaque_constant = y.measure_m_equals_opaque_constant := step_function_structure_entropy_decomposition_determinant.map_preserves_measure _ _ _ y
theorem projection_norm_preserving (y : M.F) : p_adic_norm_formula (C.chain_module_map y) = p_adic_norm_formula y := (sq_eq_sq₀ (norm_nonneg_normed_cone_structure_3 _) (norm_nonneg_normed_cone_structure_3 _)).1
  (by rw [step_function_structure_entropy_decomposition_determinant.second_moment_as_integral, step_function_structure_entropy_decomposition_determinant.second_moment_as_integral, contraction_preserves_second_component])
theorem projection_contraction (y y' : M.F) : dist (C.chain_module_map y) (C.chain_module_map y') ≤ dist y y' :=
  ((step_function_structure_entropy_decomposition_determinant.map_lipschitz_one _ _ _).dist_le_mul y y').trans (by simp)

def threshold_time (c : Fin C.n → ℝ) : ℝ := ∑ j, c j * (theta_log_map (C.up Unit j) - theta_log_map (C.low Unit j))

private theorem projection_component_formula (c : Fin C.n → ℝ) (y : M.F) : (C.coprimality_of_Z_up c y).step_mean = ∑ j,
    (fin_sum_inclusion (step_function_structure_entropy_decomposition_determinant.lift_equiv (C.c j.castSucc)) (y.translate_step (-c j)) - fin_sum_inclusion (step_function_structure_entropy_decomposition_determinant.lift_equiv (C.c j.succ)) (y.translate_step (-c j))) := by
  have hm : entropy_decomposition_determinant.lift_sum_formula (C.to_onnf_abbrev.Sub Unit) = ∑ j : Fin C.n, (theta_log_map (C.c j.castSucc) - theta_log_map (C.c j.succ)) := by
    rw [entropy_decomposition_determinant.lift_sum_formula, val_unfold, ← C.interval_eq_top_of_above_up (S := fun _ => ⊤) fun _ => le_top, rank_decomposition_filtration_chain_constructions]
    simp only [top_inf_eq, up, low, sub_pow_unit_eq_id]
  have i := fun U j => step_function_structure_entropy_decomposition_determinant.lattice_meet_integrable (L := M.Sub Unit) U (y.translate_step (-c j))
  simp only [step_function_structure_entropy_decomposition_determinant.inner_product_step_of_set]
  rw [Finset.sum_congr rfl fun j _ => (integral_sub (i _ j) (i _ j)).symm, ← integral_finsetSum,
    step_function_structure_entropy_decomposition_determinant.value_as_integral]
  · refine integral_congr_ae (.of_forall fun a => ?_)
    simp only [shifted_flag_step_evaluation, val_unfold, rank_decomposition_filtration_chain_constructions, hm, step_function_structure_entropy_decomposition_determinant.shift_step_eq_translate, sub_neg_eq_add, up, low,
      sub_pow_unit_eq_id, inf_comm (C.c _)]
    split_ifs <;> simp only [Finset.sum_sub_distrib, sub_zero]
    ring
  · exact fun j _ => (i _ j).sub (i _ j)

theorem shift_component_eq (c : Fin C.n → ℝ) (y : M.F) : (C.coprimality_of_Z_up c y).step_mean = y.step_mean - C.threshold_time c := by
  have t₁ := Fin.sum_univ_castSucc fun i => fin_sum_inclusion (step_function_structure_entropy_decomposition_determinant.lift_equiv (C.c i)) y
  have t₂ := Fin.sum_univ_succ fun i => fin_sum_inclusion (step_function_structure_entropy_decomposition_determinant.lift_equiv (C.c i)) y
  simp only [C.last, C.first, step_function_structure_entropy_decomposition_determinant.step_bot_eq_zero, zero_cone_shift_subtraction_properties, step_function_structure_entropy_decomposition_determinant.step_top_eq_const_one, step_function_structure_entropy_decomposition_determinant.pairing_const_left, one_mul,
    add_zero] at t₁ t₂
  simp only [projection_component_formula, step_function_structure_entropy_decomposition_determinant.pairing_add_const_left, step_function_structure_entropy_decomposition_determinant.step_mean_eq_val, threshold_time, up, low, sub_pow_unit_eq_id, val_unfold, mul_sub,
    neg_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_neg_distrib]
  linarith

theorem additive_pairing_compatibility (c c' : Fin C.n → ℝ) {y z : M.F}
    (h : ∀ j a b, C.div_nat_map j (y.step a) ⊓ C.div_nat_map j (z.step b) ≤ C.div_nat_map j (y.step a ⊓ z.step b)) :
    C.coprimality_of_Z_up c y ⊞₂ C.coprimality_of_Z_up c' z = C.coprimality_of_Z_up (c + c') (y ⊞₂ z) := by
  refine step_function_structure_entropy_decomposition_determinant.convolution_eq_of_step_bound (fun a b => ?_) (le_of_eq ?_)
  · rw [shifted_flag_step_evaluation, shifted_flag_step_evaluation, shifted_flag_step_evaluation, interval_inf_distributes]
    refine C.prod_mono_2 fun j =>
      (C.cell_monotone_ae_subset j ((h j _ _).trans (C.cell_monotone_ae_subset j (step_function_structure_entropy_decomposition_determinant.step_inf_le_join_step y z _ _)))).trans_eq ?_
    rw [clamp_idempotent, Pi.add_apply, add_add_add_comm]
  · simp only [shift_component_eq, step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, threshold_time, Pi.add_apply, add_mul, Finset.sum_add_distrib]; ring

theorem shift_zero_additive (c c' : Fin C.n → ℝ) (y : M.F) : C.coprimality_of_Z_up c 0 ⊞₂ C.coprimality_of_Z_up c' y = C.coprimality_of_Z_up (c + c') y := by
  rw [C.additive_pairing_compatibility c c' fun j a b => ?_, op_commutativity, op_zero_right]
  rw [step_function_structure_entropy_decomposition_determinant.zero_step_in_distinguished_subset]
  split_ifs <;> simp [C.clamp_above_gives_up, C.clamp_below_gives_low, C.chain_truncate_le_up, C.chain_truncate_ge_low]

private def coordinate_gap (j : Fin C.n) (S S' : M.Sub Unit) : ℝ :=
  theta_log_map (C.div_nat_map j S) - theta_log_map (C.div_nat_map j S ⊓ C.div_nat_map j S')
private theorem coordinate_gap_nonneg (j : Fin C.n) (S S' : M.Sub Unit) : 0 ≤ C.coordinate_gap j S S' :=
  sub_nonneg.2 (val_strictMono_x.monotone inf_le_left)
private theorem rel_equals_sum_gaps (S S' : Fin C.n → M.Sub Unit) :
    valued_lattice.rel (C.tensor_step_sup S) (C.tensor_step_sup S') = ∑ j, C.coordinate_gap j (S j) (S' j) := by
  rw [valued_lattice.rel, interval_inf_distributes, val_unfold, val_unfold, rank_interval_eq_sum_diff, rank_interval_eq_sum_diff, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [coordinate_gap, C.clamp_id_between (le_inf (C.chain_truncate_ge_low j _) (C.chain_truncate_ge_low j _))
    (inf_le_left.trans (C.chain_truncate_le_up j _))]
  ring
private theorem sum_gaps_le_rel (S S' : M.Sub Unit) : ∑ j, C.coordinate_gap j S S' ≤ valued_lattice.rel S S' := by
  have e := C.rel_equals_sum_gaps (fun _ => S) (fun _ => S')
  rw [← single_sub_interval_eq_interval_const, ← single_sub_interval_eq_interval_const] at e
  rw [← e, valued_lattice.rel, valued_lattice.rel, val_unfold, val_unfold, val_unfold, val_unfold, rank_diag_eq,
    ← C.rank_diag_eq (S ⊓ S')]
  exact sub_le_sub_left (val_strictMono_x.monotone (le_inf ((C.chain_order_hom Unit).mono inf_le_left)
    ((C.chain_order_hom Unit).mono inf_le_right))) _

private theorem shift_contractive_ball (c : Fin C.n → ℝ) (y y' : M.F) {r : ℝ} (hr : 0 ≤ r) :
    step_function_structure_entropy_decomposition_determinant.cross_rel (C.coprimality_of_Z_up c y) (C.coprimality_of_Z_up c y') r ≤ step_function_structure_entropy_decomposition_determinant.cross_rel y y' r := by
  have measurable_coe_x : ∀ j, Measurable fun b => C.coordinate_gap j (y.step b) (y'.step (b - r)) := fun j =>
    (Antitone.measurable fun a b h => val_strictMono_x.monotone (C.cell_monotone_ae_subset j (y.anti h))).sub
      (Antitone.measurable fun a b h => val_strictMono_x.monotone
        (inf_le_inf (C.cell_monotone_ae_subset j (y.anti h))
          (C.cell_monotone_ae_subset j (y'.anti (sub_le_sub_right h r)))))
  have int : ∀ j, Integrable fun b => C.coordinate_gap j (y.step b) (y'.step (b - r)) := fun j =>
    (step_function_structure_entropy_decomposition_determinant.integrable_rel_step y y' r hr).mono' (measurable_coe_x j).aestronglyMeasurable (.of_forall fun b =>
      (Real.norm_of_nonneg (C.coordinate_gap_nonneg _ _ _)).trans_le ((Finset.single_le_sum
        (fun i _ => C.coordinate_gap_nonneg i _ _) (Finset.mem_univ j)).trans (C.sum_gaps_le_rel _ _)))
  simp only [step_function_structure_entropy_decomposition_determinant.cross_rel, shifted_flag_step_evaluation, rel_equals_sum_gaps, sub_add_eq_add_sub]
  rw [integral_finsetSum, Finset.sum_congr rfl fun j _ => integral_add_right_eq_self
    (fun b => C.coordinate_gap j (y.step b) (y'.step (b - r))) (c j),
    ← integral_finsetSum _ fun j _ => int j]
  · exact integral_mono (integrable_finsetSum _ fun j _ => int j) (step_function_structure_entropy_decomposition_determinant.integrable_rel_step y y' r hr)
      fun b => C.sum_gaps_le_rel _ _
  · exact fun j _ => (int j).comp_add_right (c j)

theorem shift_nonexpansive (c : Fin C.n → ℝ) (y y' : M.F) : dist (C.coprimality_of_Z_up c y) (C.coprimality_of_Z_up c y') ≤ dist y y' := by
  rw [step_function_structure_entropy_decomposition_determinant.dist_eq_integral_sqrt, step_function_structure_entropy_decomposition_determinant.dist_eq_integral_sqrt]
  refine Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (setIntegral_mono_on
    ((step_function_structure_entropy_decomposition_determinant.integrable_on _ _).add (step_function_structure_entropy_decomposition_determinant.integrable_on _ _))
    ((step_function_structure_entropy_decomposition_determinant.integrable_on y y').add (step_function_structure_entropy_decomposition_determinant.integrable_on y' y)) measurableSet_Ioi
    fun r hr => add_le_add (C.shift_contractive_ball c y y' hr.le) (C.shift_contractive_ball c y' y hr.le)) zero_le_two)

theorem shift_vanishes {c : Fin C.n → ℝ} {z : M.F} (h : ∀ j a, a ≤ c j → C.c j.castSucc ≤ z.step a)
    (h' : ∀ j a, c j < a → z.step a ≤ C.c j.succ) : C.coprimality_of_Z_up c z = 0 := by
  refine step_function_structure_entropy_decomposition_determinant.ext (funext fun a => ?_)
  rw [shifted_flag_step_evaluation, step_function_structure_entropy_decomposition_determinant.zero_step_in_distinguished_subset]
  split_ifs with ha
  · exact C.interval_eq_top_of_above_up fun j => by rw [up, sub_pow_unit_eq_id]; exact h j _ (by linarith)
  · exact C.interval_eq_bot_of_below_low fun j => by rw [low, sub_pow_unit_eq_id]; exact h' j _ (by linarith)

end filtration_x

theorem approximation_existence_matroid_filtration_valuation_3 (V : M.F) {η : ℝ} (hη : 0 < η) : ∃ (C : M.filtration_x) (c : Fin C.n → ℝ),
    (∀ j, C.c j = ⊤ ∨ C.c j = ⊥ ∨ ∃ a, C.c j = V.step a) ∧ p_adic_norm_formula (C.coprimality_of_Z_up c V) ≤ η := by
  obtain ⟨W, fin, steps, Z_satisfies_relation⟩ := V.dense_step_approximation_step_function_convergence hη
  obtain ⟨n, β, mono, top, eq⟩ := step_function_structure_entropy_decomposition_determinant.finite_step_strictly_monic_decomposition fin
  let c : Fin (n + 2) → M.Sub Unit := fun i => if h : (i : ℕ) < n + 1 then W.step (β ⟨i, h⟩) else ⊥
  have anti : Antitone c := fun i j hij => by
    have := Fin.le_def.1 hij
    simp only [c]
    split_ifs <;> first | exact W.anti (mono.monotone hij) | exact bot_le | omega
  let C : M.filtration_x := ⟨n + 1, c, anti, by simpa [c] using top, by simp [c]⟩
  have h₁ : ∀ (j : Fin C.n) a, a ≤ β j → C.c j.castSucc ≤ W.step a := fun j a ha =>
    (dite_eq_left_of_eq_true (eq_true j.isLt)).trans_le (W.anti ha)
  have h₂ : ∀ (j : Fin C.n) a, β j < a → W.step a ≤ C.c j.succ := fun j a ha => by
    rw [eq a]
    refine iSup₂_le fun i hi => ?_
    have := Fin.lt_def.1 (mono.lt_iff_lt.1 (ha.trans_le hi))
    show _ ≤ c _
    simp only [c, Fin.val_succ]
    rw [dite_eq_left_of_eq_true (eq_true (by omega))]
    exact W.anti (mono.monotone (Fin.le_def.2 (by simp; omega)))
  refine ⟨C, β, fun j => ?_, ?_⟩
  · dsimp only [C, c]
    split_ifs
    exacts [steps _, .inr (.inl rfl)]
  · have := C.shift_nonexpansive β V W
    rw [C.shift_vanishes h₁ h₂] at this
    exact this.trans Z_satisfies_relation.le

end finite_strict_complete_distance
end entropy_decomposition_determinant
