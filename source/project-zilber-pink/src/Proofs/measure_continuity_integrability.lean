module

public import Proofs.lattice_eval_orthogonal
import Proofs.modular_lattice_metric_2

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.measurable_filtration_measure
variable {L : Type*} [valued_complete_lattice L]

section asymptotic_approximation
variable {ρ : Measure ℝ} [IsFiniteMeasure ρ]

private theorem measure_continuity_antitone_sets {s : ℕ → Set ℝ} (hs : ∀ n, MeasurableSet (s n))
    (anti : Antitone s) :
    Tendsto (fun n => ρ.real (s n)) atTop (𝓝 (ρ.real (⋂ n, s n))) :=
  (ENNReal.tendsto_toReal (measure_ne_top ρ _)).comp
    (tendsto_measure_iInter_atTop (fun n => (hs n).nullMeasurableSet) anti ⟨0, measure_ne_top ρ _⟩)

theorem measure_Ici_approximation (a : ℝ) :
    Tendsto (fun n : ℕ => ρ.real (Ici (a - 1 / (n + 1)))) atTop (𝓝 (ρ.real (Ici a))) := by
  have e : ⋂ n : ℕ, Ici (a - 1 / ((n : ℝ) + 1)) = Ici a := by
    ext x
    simp only [mem_iInter, mem_Ici]
    refine ⟨fun hx => not_lt.1 fun hlt => ?_,
      fun hx n => (sub_le_self a Nat.one_div_pos_of_nat.le).trans hx⟩
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hlt)
    linarith [hx n]
  have h := measure_continuity_antitone_sets (ρ := ρ) (fun _ => measurableSet_Ici) fun m n hmn =>
    Ici_subset_Ici.2 (sub_le_sub_left (Nat.one_div_le_one_div hmn) a)
  rwa [e] at h

theorem measure_Ici_n_tends_zero : Tendsto (fun n : ℕ => ρ.real (Ici (n : ℝ))) atTop (𝓝 0) := by
  have e : ⋂ n : ℕ, Ici (n : ℝ) = ∅ := eq_empty_of_forall_notMem fun x hx =>
    (exists_nat_gt x).elim fun n hn => (mem_iInter.1 hx n).not_gt hn
  have h := measure_continuity_antitone_sets (ρ := ρ) (fun _ => measurableSet_Ici) fun m n hmn =>
    Ici_subset_Ici.2 (Nat.cast_le.2 hmn)
  rwa [e, measureReal_empty] at h

theorem measure_Ici_neg_n_tends_univ :
    Tendsto (fun n : ℕ => ρ.real (Ici (-n : ℝ))) atTop (𝓝 (ρ.real univ)) :=
  (ENNReal.tendsto_toReal (measure_ne_top ρ _)).comp <| (tendsto_measure_Ici_atBot ρ).comp
    (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)

private theorem integrable_tail_moment (h : MemLp (fun a : ℝ => a) 2 ρ) :
    IntegrableOn (fun t => t * ρ.real {a | t ≤ |a|}) (Ioi 0) := by
  have fin : ∫⁻ a, ENNReal.ofReal (|a| ^ (2 : ℝ)) ∂ρ ≠ ∞ := by
    simpa only [Real.rpow_two, sq_abs] using h.integrable_sq.lintegral_lt_top.ne
  rw [lintegral_rpow_eq_lintegral_meas_le_mul ρ (.of_forall fun a => abs_nonneg a)
    measurable_abs.aemeasurable two_pos] at fin
  have measurable_coe_x : Measurable fun t => ρ {a | t ≤ |a|} :=
    Antitone.measurable fun s t hst => measure_mono fun a (ha : t ≤ |a|) => hst.trans ha
  refine (integrable_toReal_of_lintegral_ne_top (measurable_coe_x.mul (by fun_prop)).aemeasurable
    fun h' => fin (ENNReal.mul_eq_top.2 (.inl ⟨by simp, h'⟩))).congr
    ((ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun t (ht : 0 < t) => ?_))
  norm_num [ENNReal.toReal_mul, measureReal_def, ht.le, mul_comm]
end asymptotic_approximation

private theorem integrable_reflect_half_line {v : ℝ → ℝ} (h : IntegrableOn (fun t => v (-t)) (Ioi 0)) :
    IntegrableOn v (Iio 0) := by
  rw [← Measure.map_neg_eq_self (volume : Measure ℝ)]
  let m : MeasurableEmbedding fun x : ℝ => -x := (Homeomorph.neg ℝ).measurableEmbedding
  rw [m.integrableOn_map_iff]
  simp_rw [Function.comp_def, neg_preimage, neg_Iio, neg_zero]
  exact h

theorem antitone_val_converges {s : ℝ → L} (anti : Antitone s) (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    (hρ : MemLp (fun a : ℝ => a) 2 ρ) (boolean_component_weight : ∀ a, val (s a) = ρ.real (Ici a))
    (hm : lift_sum_formula L = ρ.real univ) :
    step_function_props s := by
  have hmeas : Measurable fun a => val (s a) :=
    Antitone.measurable fun a b hab => valued_lattice.val_monotone_orthogonal_pair_lattice_steps_3 (anti hab)
  have tail := integrable_tail_moment hρ
  refine ⟨anti, fun a => ?_, ?_, ?_, ?_, ?_⟩
  · refine valued_lattice.antisymmetry_of_val (le_iInf₂ fun b hb => anti hb.le) ?_
    rw [boolean_component_weight a]
    exact ge_of_tendsto' (measure_Ici_approximation a) fun n => (valued_lattice.val_monotone_orthogonal_pair_lattice_steps_3
      (iInf₂_le (a - 1 / ((n : ℝ) + 1)) (sub_lt_self a Nat.one_div_pos_of_nat))).trans (boolean_component_weight _).le
  · refine valued_complete_lattice.val_ge_diameter_eq_top ?_
    rw [hm]
    exact le_of_tendsto' measure_Ici_neg_n_tends_univ fun n =>
      (boolean_component_weight _).symm.le.trans (valued_lattice.val_monotone_orthogonal_pair_lattice_steps_3 (le_iSup s _))
  · exact valued_complete_lattice.nonpositive_implies_bot (ge_of_tendsto' measure_Ici_n_tends_zero fun n =>
      (valued_lattice.val_monotone_orthogonal_pair_lattice_steps_3 (iInf_le s _)).trans (boolean_component_weight _).le)
  ·
    refine Integrable.mono tail (measurable_id.mul hmeas).aestronglyMeasurable
      (.of_forall fun a => ?_)
    rw [boolean_component_weight, norm_mul, norm_mul, Real.norm_of_nonneg measureReal_nonneg,
      Real.norm_of_nonneg measureReal_nonneg]
    exact mul_le_mul_of_nonneg_left
      (measureReal_mono fun x (hx : a ≤ x) => hx.trans (le_abs_self x)) (norm_nonneg _)
  ·
    have hW : IntegrableOn (fun a => -a * ρ.real {x | -a ≤ |x|}) (Iio 0) :=
      integrable_reflect_half_line (by simpa only [neg_neg] using tail)
    refine Integrable.mono hW (measurable_id.mul (measurable_const.sub hmeas)).aestronglyMeasurable
      (.of_forall fun a => ?_)
    rw [hm, boolean_component_weight, ← measureReal_compl measurableSet_Ici, norm_mul, norm_mul, norm_neg,
      Real.norm_of_nonneg measureReal_nonneg, Real.norm_of_nonneg measureReal_nonneg]
    exact mul_le_mul_of_nonneg_left (measureReal_mono fun x (hx : ¬ a ≤ x) =>
      (neg_le_neg (not_le.1 hx).le).trans (neg_le_abs x)) (norm_nonneg _)

private theorem val_additive_disjoint {A B : L} (h : Disjoint A B) (S : L) :
    val (S ⊓ A ⊔ S ⊓ B) = val (S ⊓ A) + val (S ⊓ B) := by
  have := valued_lattice.val_add_modular (S ⊓ A) (S ⊓ B)
  rwa [(h.mono inf_le_right inf_le_right).eq_bot, valued_complete_lattice.val_bot, add_zero] at this

theorem inf_val_submodularity {A B : L} (h : Disjoint A B) (S : L) :
    val (S ⊓ A) + val (S ⊓ B) ≤ val (S ⊓ (A ⊔ B)) :=
  (val_additive_disjoint h S).symm.le.trans
    (valued_lattice.val_monotone_orthogonal_pair_lattice_steps_3 (sup_le (inf_le_inf_left S le_sup_left) (inf_le_inf_left S le_sup_right)))

theorem val_equality_iff_decomposition {A B : L} (h : Disjoint A B) (S : L) :
    S = S ⊓ A ⊔ S ⊓ B ↔ val S ≤ val (S ⊓ A) + val (S ⊓ B) :=
  ⟨fun e => (congrArg val e).le.trans (val_additive_disjoint h S).le, fun hle =>
    (valued_lattice.antisymmetry_of_val (sup_le inf_le_left inf_le_left) (by rwa [val_additive_disjoint h S])).symm⟩

theorem distributivity_of_meet_over_join_measurable_filtration_measure {A B S T : L} (h : Disjoint A B) (hS : S = S ⊓ A ⊔ S ⊓ B)
    (hT : T = T ⊓ A ⊔ T ⊓ B) :
    S ⊓ T = S ⊓ T ⊓ A ⊔ S ⊓ T ⊓ B := by
  rw [val_equality_iff_decomposition h]
  have h_meet_sum_ineq := valued_lattice.meet_sum_inequality A S T
  have main_axiom_transfer := valued_lattice.meet_sum_inequality B S T
  simp only [inf_comm A, inf_comm B] at h_meet_sum_ineq main_axiom_transfer
  linarith [(val_equality_iff_decomposition h S).1 hS, (val_equality_iff_decomposition h T).1 hT, inf_val_submodularity h (S ⊔ T),
    valued_lattice.val_monotone_orthogonal_pair_lattice_steps_3 (inf_le_left : (S ⊔ T) ⊓ (A ⊔ B) ≤ S ⊔ T), valued_lattice.val_add_modular S T]

end entropy_decomposition_determinant.measurable_filtration_measure
