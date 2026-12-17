module

public import Proofs.step_function_distance
import Proofs.measure_tail_function
import Proofs.modular_lattice_metric_2

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace entropy_decomposition_determinant.step_function_convergence
open valued_lattice valued_complete_lattice
variable {L : Type*} [valued_complete_lattice L]

theorem antitone_val_meet_step (S : L) (x : step_function_structure_entropy_decomposition_determinant L) : Antitone fun a => val (S ⊓ x.step a) :=
  fun _ _ h => valued_lattice.val_monotone_orthogonal_pair_lattice_steps_3 (inf_le_inf_left S (x.anti h))

theorem step_val_approximation_step_function_convergence (x : step_function_structure_entropy_decomposition_determinant L) (a : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ b < a, val (x.step b) < val (x.step a) + ε := by
  have : Nonempty (Iio a) := ⟨⟨a - 1, by simp⟩⟩
  have h := valued_complete_lattice.antitone_val_tendsto_iInf (a := fun b : Iio a => x.step b) fun _ _ h => x.anti h
  rw [iInf_subtype'', ← x.left] at h
  obtain ⟨b, hb⟩ := (h.eventually (gt_mem_nhds (lt_add_of_pos_right _ hε))).exists
  exact ⟨b, b.2, hb⟩

theorem continuous_within_at_meet_step (S : L) (x : step_function_structure_entropy_decomposition_determinant L) (a : ℝ) :
    ContinuousWithinAt (fun b => val (S ⊓ x.step b)) (Iic a) a := by
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨b, hb, boolean_component_weight⟩ := step_val_approximation_step_function_convergence x a hε
  refine ⟨a - b, sub_pos.2 hb, fun {c} hc hd => ?_⟩
  rw [Real.dist_eq, abs_lt] at hd ⊢
  have h2 := valued_lattice.inf_val_difference_bound S (x.anti (mem_Iic.1 hc))
  have h3 := valued_lattice.val_monotone_orthogonal_pair_lattice_steps_3 (x.anti (show b ≤ c by linarith))
  constructor <;> linarith [antitone_val_meet_step S x (mem_Iic.1 hc)]

theorem tendsto_meet_step_to_zero (S : L) (x : step_function_structure_entropy_decomposition_determinant L) :
    Tendsto (fun a => val (S ⊓ x.step a)) atTop (𝓝 0) := by
  have h := valued_complete_lattice.antitone_val_tendsto_iInf (a := fun a => S ⊓ x.step a)
    fun _ _ h => inf_le_inf_left S (x.anti h)
  rwa [le_bot_iff.1 ((iInf_mono fun a => inf_le_right).trans x.bot.le), valued_complete_lattice.val_bot] at h

theorem val_inf_step_tendsto_val (S : L) (x : step_function_structure_entropy_decomposition_determinant L) :
    Tendsto (fun a => val (S ⊓ x.step a)) atBot (𝓝 (val S)) := by
  have hl := valued_complete_lattice.val_iSup_isLUB
    (Antitone.directed_le fun _ _ h => inf_le_inf_left S (x.anti h))
  rw [← valued_complete_lattice.inf_distrib_iSup_directed x.anti.directed_le, x.top, inf_top_eq] at hl
  exact hl.ciSup_eq ▸ tendsto_atBot_ciSup (antitone_val_meet_step S x) hl.bddAbove

theorem slice_perm_surjective (x : step_function_structure_entropy_decomposition_determinant L) {S T : L} (h : T ≤ S) : ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧
    ∀ a, μ.real (Ici a) = val (S ⊓ x.step a) - val (T ⊓ x.step a) := by
  have anti : Antitone fun a => val (S ⊓ x.step a) - val (T ⊓ x.step a) := fun a b hab => by
    have := valued_lattice.inf_val_difference_bound T (inf_le_inf_left S (x.anti hab))
    rw [← inf_assoc, ← inf_assoc, inf_eq_left.2 h] at this
    linarith
  refine bounded_open_cover_existence (M := val S) anti
    (fun a => (continuous_within_at_meet_step S x a).sub (continuous_within_at_meet_step T x a))
    (by simpa using (tendsto_meet_step_to_zero S x).sub (tendsto_meet_step_to_zero T x)) fun a => ?_
  linarith [valued_complete_lattice.val_nonneg_orthogonal_pair_lattice_steps_3 (T ⊓ x.step a), valued_lattice.val_monotone_orthogonal_pair_lattice_steps_3 (inf_le_left : S ⊓ x.step a ≤ S)]

def slice (x : step_function_structure_entropy_decomposition_determinant L) (S : L) : Measure ℝ := (slice_perm_surjective x (bot_le : ⊥ ≤ S)).choose

instance (x : step_function_structure_entropy_decomposition_determinant L) (S : L) : IsFiniteMeasure (slice x S) :=
  (slice_perm_surjective x (bot_le : ⊥ ≤ S)).choose_spec.1

theorem slice_real_Ici_eq_val (x : step_function_structure_entropy_decomposition_determinant L) (S : L) (a : ℝ) : (slice x S).real (Ici a) = val (S ⊓ x.step a) := by
  have := (slice_perm_surjective x (bot_le : ⊥ ≤ S)).choose_spec.2 a
  rwa [bot_inf_eq, valued_complete_lattice.val_bot, sub_zero] at this

private theorem slice_ennreal_Ici_eq (x : step_function_structure_entropy_decomposition_determinant L) (S : L) (a : ℝ) :
    slice x S (Ici a) = ENNReal.ofReal (val (S ⊓ x.step a)) := by
  rw [← slice_real_Ici_eq_val, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]

theorem slice_monotone_step_function_convergence_3 (x : step_function_structure_entropy_decomposition_determinant L) {S T : L} (h : T ≤ S) : slice x T ≤ slice x S := by
  obtain ⟨ρ, hρ, h_tsupport_subset⟩ := slice_perm_surjective x h
  refine (Measure.le_add_right (ν' := ρ) le_rfl).trans_eq (Measure.ext_of_Ici _ _ fun a => ?_)
  rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _), Measure.add_apply,
    ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
  simp only [← measureReal_def, slice_real_Ici_eq_val, h_tsupport_subset]
  ring

theorem slice_univ_eq_val (x : step_function_structure_entropy_decomposition_determinant L) (S : L) : slice x S univ = ENNReal.ofReal (val S) := by
  refine tendsto_nhds_unique (tendsto_measure_Ici_atBot _) ?_
  simpa only [slice_ennreal_Ici_eq] using ENNReal.tendsto_ofReal (val_inf_step_tendsto_val S x)

theorem exists_product_measure_from_steps (x y : step_function_structure_entropy_decomposition_determinant L) : ∃ ν : Measure (ℝ × ℝ), IsFiniteMeasure ν ∧
    ∀ a b, ν.real (Ici a ×ˢ Ici b) = val (x.step a ⊓ y.step b) := by
  have top := val_inf_step_tendsto_val ⊤ y
  have zero := tendsto_meet_step_to_zero ⊤ y
  simp only [top_inf_eq] at top zero
  obtain ⟨ν, hν, analyticity_hyp_2⟩ := exists_valid_set_orthogonality (μ := slice x ⊤) (m := fun b => slice x (y.step b))
    (fun _ => slice_monotone_step_function_convergence_3 x le_top) (fun _ _ h => slice_monotone_step_function_convergence_3 x (y.anti h))
    (fun t ht => (slice_univ_eq_val x ⊤).trans_le <| le_of_tendsto' (ENNReal.tendsto_ofReal top)
      fun b => by simpa [slice_univ_eq_val] using ht b)
    fun t ht => le_zero_iff.1 <| by
      simpa using ge_of_tendsto' (ENNReal.tendsto_ofReal zero)
        fun b => by simpa [slice_univ_eq_val] using ht b
  refine ⟨ν, hν, fun a b => ?_⟩
  obtain ⟨h1, h2⟩ := analyticity_hyp_2 (Ici a) measurableSet_Ici b
  simp only [slice_ennreal_Ici_eq, inf_comm (y.step _)] at h1 h2
  have hc := (continuous_within_at_meet_step (x.step a) y b).mono Iio_subset_Iic_self
  rw [measureReal_def, le_antisymm (ge_of_tendsto (ENNReal.tendsto_ofReal hc)
    (eventually_nhdsWithin_of_forall h2)) h1, ENNReal.toReal_ofReal (valued_complete_lattice.val_nonneg_orthogonal_pair_lattice_steps_3 _)]

end entropy_decomposition_determinant.step_function_convergence
