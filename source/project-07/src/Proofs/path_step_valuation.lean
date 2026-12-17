module

public import Proofs.step_indicator_integral_2
public import Proofs.stepwise_coupling_mass

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
namespace step_function_structure_entropy_decomposition_determinant
open normed_smul_metric_space valued_lattice
variable {L : Type*} [valued_complete_lattice L]

private theorem step_val_ae_eq_with_strict_neg (x : step_function_structure_entropy_decomposition_determinant L) : (fun a => val (x.step a) - if a ≤ 0 then top_val L else 0) =ᵐ[volume]
    fun a => val (x.step a) - if a < 0 then top_val L else 0 := by
  filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with a ha
  simp only [le_iff_lt_or_eq, show ¬ a = 0 from ha, or_false]

theorem integrable_step_minus_threshold (x : step_function_structure_entropy_decomposition_determinant L) : Integrable fun a => val (x.step a) - if a < 0 then top_val L else 0 := by
  refine Integrable.congr ?_ (step_val_ae_eq_with_strict_neg x)
  simpa only [top_inf_eq, top_val] using meet_val_integrable ⊤ x

theorem value_equals_integral_of_step (x : step_function_structure_entropy_decomposition_determinant L) : x.step_mean = ∫ a, (val (x.step a) - if a < 0 then top_val L else 0) := by
  rw [← integral_congr_ae (step_val_ae_eq_with_strict_neg x)]
  simpa only [top_inf_eq, top_val, step_fun_top_equals_const_one, pairing_const_left, one_mul] using meet_val_integral_formula ⊤ x

theorem value_monotone_in_step {x y : step_function_structure_entropy_decomposition_determinant L} (h : ∀ a, x.step a ≤ y.step a) : x.step_mean ≤ y.step_mean := by
  rw [x_mean_via_measure x y, y_mean_via_measure x y]
  exact integral_mono_ae (pair_fst_integrable x y) (pair_snd_integrable x y) (stepwise_le_implies_pairwise_le h)

theorem integrable_rel_of_steps (x y : step_function_structure_entropy_decomposition_determinant L) : Integrable fun a => rel (x.step a) (y.step a) := by
  have m₁ : Antitone fun a => val (x.step a) := fun a b h => val_monotone_modular_lattice_metric_2 (x.anti h)
  have m₂ : Antitone fun a => val (x.step a ⊓ y.step a) := fun a b h => val_monotone_modular_lattice_metric_2 (inf_le_inf (x.anti h) (y.anti h))
  refine ((integrable_step_minus_threshold x).abs.add (integrable_step_minus_threshold y).abs).mono'
    (m₁.measurable.sub m₂.measurable).aestronglyMeasurable (.of_forall fun a => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (rel_nonneg_modular_lattice_metric_2 _ _), Pi.add_apply]
  split_ifs with h
  · have h₁ := rel_mono_left_modular_lattice_metric_2 (le_top : x.step a ≤ ⊤) (y.step a)
    rw [rel, rel, top_inf_eq] at h₁
    have h₂ := neg_le_abs (val (y.step a) - top_val L)
    rw [rel, top_val] at *
    linarith [abs_nonneg (val (x.step a) - val (⊤ : L))]
  · rw [rel, sub_zero, sub_zero]
    linarith [le_abs_self (val (x.step a)), abs_nonneg (val (y.step a)), val_nonneg_orthogonal_pair_lattice_steps_2 (x.step a ⊓ y.step a)]

theorem integral_rel_bounded_by_dist (hm : top_val L = 1) (x y : step_function_structure_entropy_decomposition_determinant L) : ∫ a, rel (x.step a) (y.step a) ≤ dist x y := by
  have : IsProbabilityMeasure (joint_step_measure x y) := isProbabilityMeasure_iff_real.2 (by rw [coupling_real_univ_eq_total, hm])
  have mem : MemLp (fun p : ℝ × ℝ => p.1 - p.2) 2 (joint_step_measure x y) := (fst_memLp2_coupling x y).sub (snd_memLp2_coupling x y)
  have var := ProbabilityTheory.variance_nonneg (fun p : ℝ × ℝ => |p.1 - p.2|) (joint_step_measure x y)
  rw [ProbabilityTheory.variance_eq_sub (show MemLp (fun p : ℝ × ℝ => |p.1 - p.2|) 2 _ from mem.abs)] at var
  simp only [Pi.pow_apply, sq_abs, ← rep_distance_squared] at var
  rw [← integral_max_copair_equals_rel_integral]
  calc ∫ p, max (p.1 - p.2) 0 ∂joint_step_measure x y ≤ ∫ p, |p.1 - p.2| ∂joint_step_measure x y :=
        integral_mono (mem.integrable one_le_two).pos_part (mem.integrable one_le_two).abs
          fun p => max_le (le_abs_self _) (abs_nonneg _)
    _ ≤ dist x y := (le_abs_self _).trans (abs_le_of_sq_le_sq (by linarith) dist_nonneg)

theorem continuous_at_step_when_no_atom (x : step_function_structure_entropy_decomposition_determinant L) {a : ℝ} (ha : x.C_measure_equals {a} = 0) :
    ContinuousAt (fun b => val (x.step b)) a := by
  refine continuousAt_iff_continuous_left'_right'.2 ⟨step_val_left_continuous_orthogonal_pair_lattice_steps_2 x a, ?_⟩
  have lim := tendsto_measure_biInter_gt (μ := x.C_measure_equals) (a := a) (s := fun r => Icc a r)
    (fun _ _ => measurableSet_Icc.nullMeasurableSet) (fun i j _ h => Icc_subset_Icc_right h)
    ⟨a + 1, by simp, measure_ne_top _ _⟩
  have e : ⋂ r > a, Icc a r = {a} := by
    ext s
    simp only [mem_iInter, mem_Icc, mem_singleton_iff]
    exact ⟨fun h => le_antisymm (le_of_forall_gt_imp_ge_of_dense fun b hb => (h b hb).2) (h (a + 1) (by simp)).1,
      fun h r hr => ⟨h.ge, h.le.trans hr.le⟩⟩
  rw [e, ha] at lim
  have lim' : Tendsto (fun r => val (x.step a) - x.C_measure_equals.real (Icc a r)) (𝓝[>] a) (𝓝 (val (x.step a))) := by
    simpa [Measure.real] using ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp lim).const_sub (val (x.step a))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lim' tendsto_const_nhds (.of_forall fun r => ?_) ?_
  · rw [← real_icI_eq_val_step, ← real_icI_eq_val_step, sub_le_iff_le_add]
    refine (measureReal_mono fun s hs => ?_).trans (measureReal_union_le _ _)
    exact (le_total r s).imp id fun h => ⟨hs, h⟩
  · filter_upwards [self_mem_nhdsWithin] with r hr using val_monotone_modular_lattice_metric_2 (x.anti (le_of_lt hr))

theorem step_val_tendsto_zero_at_infinity (y : step_function_structure_entropy_decomposition_determinant L) : Tendsto (fun n : ℕ => val (y.step n)) atTop (𝓝 0) := by
  have anti : Antitone fun n : ℕ => y.step n := fun m n h => y.anti (Nat.cast_le.2 h)
  obtain ⟨b, hb, lim⟩ := valued_lattice.down _ anti ⟨0, by rintro _ ⟨n, rfl⟩; exact val_nonneg_orthogonal_pair_lattice_steps_2 _⟩
  have bot : b = ⊥ := by
    refine le_bot_iff.1 (y.bot ▸ le_iInf fun a => ?_)
    obtain ⟨n, hn⟩ := exists_nat_ge a
    exact (hb n).trans (y.anti hn)
  rwa [bot, valued_complete_lattice.val_bot] at lim

theorem submodular_composition_integrable {L' : Type*} [valued_complete_lattice L'] {κ : Type*} [Fintype κ] {f : (κ → L) → L'} (mono : Monotone f)
    (top : f ⊤ = ⊤) (bot : f ⊥ = ⊥)
    (short : ∀ U V, V ≤ U → val (f U) - val (f V) ≤ ∑ i, (val (U i) - val (V i))) (y : κ → step_function_structure_entropy_decomposition_determinant L) :
    step_function_props fun a => f fun i => (y i).step a := by
  have anti : Antitone fun a => f fun i => (y i).step a := fun a b h => mono fun i => (y i).anti h
  have lp_element_measurable : Measurable fun a => val (f fun i => (y i).step a) :=
    Antitone.measurable fun a b h => val_monotone_modular_lattice_metric_2 (anti h)
  have high : ∀ a, val (f fun i => (y i).step a) ≤ ∑ i, val ((y i).step a) := fun a => by
    simpa [bot, valued_complete_lattice.val_bot] using short (fun i => (y i).step a) ⊥ bot_le
  have low : ∀ a, top_val L' - val (f fun i => (y i).step a) ≤ ∑ i, (top_val L - val ((y i).step a)) := fun a => by
    simpa only [top, top_val, Pi.top_apply] using short ⊤ (fun i => (y i).step a) le_top
  refine ⟨anti, fun a => val_antisymm (le_iInf₂ fun b hb => anti (le_of_lt hb)) ?_,
    valued_complete_lattice.val_ge_diameter_eq_top ?_, valued_complete_lattice.val_nonpos_eq_bot ?_, ?_, ?_⟩
  · have lim := (tendsto_finsetSum Finset.univ fun i _ =>
      (step_val_left_continuous_orthogonal_pair_lattice_steps_2 (y i) a).sub_const (val ((y i).step a))).const_add (val (f fun i => (y i).step a))
    simp only [sub_self, Finset.sum_const_zero, add_zero] at lim
    refine ge_of_tendsto lim ?_
    filter_upwards [self_mem_nhdsWithin] with b hb
    have h₁ := short (fun i => (y i).step b) (fun i => (y i).step a) fun i => (y i).anti (le_of_lt hb)
    have h₂ := val_monotone_modular_lattice_metric_2 (iInf₂_le (f := fun b (_ : b ∈ Iio a) => f fun i => (y i).step b) b hb)
    linarith
  · have lim := (tendsto_finsetSum Finset.univ fun i _ =>
      (val_step_neg_tendsto_top (y i)).const_sub (top_val L)).const_sub (top_val L')
    simp only [sub_self, Finset.sum_const_zero, sub_zero] at lim
    refine le_of_tendsto' lim fun n => ?_
    linarith [low (-n), val_monotone_modular_lattice_metric_2 (le_iSup (fun a => f fun i => (y i).step a) (-n))]
  · have lim := tendsto_finsetSum Finset.univ fun i _ => step_val_tendsto_zero_at_infinity (y i)
    rw [Finset.sum_const_zero] at lim
    exact ge_of_tendsto' lim fun n => (val_monotone_modular_lattice_metric_2 (iInf_le (fun a => f fun i => (y i).step a) n)).trans (high n)
  · refine Integrable.mono' (integrable_finsetSum Finset.univ fun i _ => (y i).h_integrable_on)
      (measurable_id.mul lp_element_measurable).aestronglyMeasurable (ae_restrict_of_forall_mem measurableSet_Ioi fun a ha => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (le_of_lt ha) (val_nonneg_orthogonal_pair_lattice_steps_2 _)), ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (high a) (le_of_lt ha)
  · refine Integrable.mono' (integrable_finsetSum Finset.univ fun i _ => (y i).h_integrable_2).neg
      (measurable_id.mul (lp_element_measurable.const_sub _)).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Iio fun a ha => ?_)
    rw [Real.norm_eq_abs, abs_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (le_of_lt ha)
      (sub_nonneg.2 (val_le_top _))), Pi.neg_apply, ← Finset.mul_sum]
    exact neg_le_neg (mul_le_mul_of_nonpos_left (low a) (le_of_lt ha))

end step_function_structure_entropy_decomposition_determinant
end entropy_decomposition_determinant
