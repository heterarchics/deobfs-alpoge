module

public import Proofs.step_function_cross_distance
import Proofs.measure_derivative_region
import Proofs.lattice_val_pair_ineq

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace entropy_decomposition_determinant.step_function_convergence
open valued_lattice valued_complete_lattice
variable {L : Type*} [valued_complete_lattice L]

theorem step_inf_antitone (S : L) (x : step_function_structure_entropy_decomposition_determinant L) : Antitone fun a => val (S ⊓ x.step a) :=
  fun _ _ h => val_monotone_modular_lattice_metric_2 (inf_le_inf_left S (x.anti h))

theorem step_inf_approximation (x : step_function_structure_entropy_decomposition_determinant L) (a : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ b < a, val (x.step b) < val (x.step a) + ε := by
  have : Nonempty (Iio a) := nonempty_Iio_subtype
  have dir : Directed (· ≥ ·) fun b : Iio a => x.step b :=
    Antitone.directed_ge fun b c h => x.anti (Subtype.coe_le_coe.2 h)
  have neighborhood_property_conclusion := val_iInf_is_glb dir
  rw [iInf_subtype'', ← x.left] at neighborhood_property_conclusion
  obtain ⟨_, ⟨b, rfl⟩, -, hb⟩ := neighborhood_property_conclusion.exists_between (lt_add_of_pos_right _ hε)
  exact ⟨b, b.2, hb⟩

theorem step_inf_continuous_within (S : L) (x : step_function_structure_entropy_decomposition_determinant L) (a : ℝ) :
    ContinuousWithinAt (fun b => val (S ⊓ x.step b)) (Iic a) a := by
  refine tendsto_order.2 ⟨fun t ht => ?_, fun t ht => ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with b hb using ht.trans_le (step_inf_antitone S x hb)
  · obtain ⟨c, hc, lt⟩ := step_inf_approximation x a (sub_pos.2 ht)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Ici_mem_nhds hc)] with b hb
    linarith [step_inf_antitone S x hb, val_meet_diff_le_val_diff S (x.anti hc.le)]

theorem step_inf_tendsto_zero (S : L) (x : step_function_structure_entropy_decomposition_determinant L) : Tendsto (fun a => val (S ⊓ x.step a)) atTop (𝓝 0) := by
  have lim := val_antitone_tendsto_iInf x.anti
  rw [x.bot, val_bot] at lim
  exact squeeze_zero (fun _ => val_nonneg_orthogonal_pair_lattice_steps_2 _) (fun _ => val_monotone_modular_lattice_metric_2 inf_le_right) lim

theorem step_inf_tendsto_val_S (S : L) (x : step_function_structure_entropy_decomposition_determinant L) : Tendsto (fun a => val (S ⊓ x.step a)) atBot (𝓝 (val S)) := by
  have lim := val_monotone_tendsto_iSup (a := fun a : ℝᵒᵈ => x.step (OrderDual.ofDual a)) fun _ _ h => x.anti h
  have lim' : Tendsto (fun a => val (x.step a)) atBot (𝓝 (val (⊤ : L))) := x.top ▸ lim
  have low : Tendsto (fun a => val S - (val (⊤ : L) - val (x.step a))) atBot (𝓝 (val S)) := by
    simpa using (lim'.const_sub (val (⊤ : L))).const_sub (val S)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le low tendsto_const_nhds (fun a => ?_) fun a => val_monotone_modular_lattice_metric_2 inf_le_left
  have := val_meet_diff_le_val_diff S (le_top : x.step a ≤ ⊤)
  rw [inf_top_eq] at this
  dsimp only
  linarith

theorem slice_surjective_onto (x : step_function_structure_entropy_decomposition_determinant L) {S T : L} (h : T ≤ S) : ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧
    ∀ a, μ.real (Ici a) = val (S ⊓ x.step a) - val (T ⊓ x.step a) := by
  refine finite_sub_has_small_neighborhood (M := top_val L) (fun a b hab => ?_)
    (fun a => (step_inf_continuous_within S x a).sub (step_inf_continuous_within T x a))
    (by simpa using (step_inf_tendsto_zero S x).sub (step_inf_tendsto_zero T x)) fun a => ?_
  · have mod := val_add_lattice (S ⊓ x.step b) (T ⊓ x.step a)
    have meet : S ⊓ x.step b ⊓ (T ⊓ x.step a) = T ⊓ x.step b := by
      rw [inf_inf_inf_comm, inf_eq_right.2 h, inf_eq_left.2 (x.anti hab)]
    have join : val (S ⊓ x.step b ⊔ T ⊓ x.step a) ≤ val (S ⊓ x.step a) :=
      val_monotone_modular_lattice_metric_2 (sup_le (inf_le_inf_left S (x.anti hab)) (inf_le_inf_right _ h))
    rw [meet] at mod
    linarith
  · linarith [val_le_top (S ⊓ x.step a), val_nonneg_orthogonal_pair_lattice_steps_2 (T ⊓ x.step a)]

def slice (x : step_function_structure_entropy_decomposition_determinant L) (S : L) : Measure ℝ := (slice_surjective_onto x (bot_le : ⊥ ≤ S)).choose

instance (x : step_function_structure_entropy_decomposition_determinant L) (S : L) : IsFiniteMeasure (slice x S) := (slice_surjective_onto x (bot_le : ⊥ ≤ S)).choose_spec.1

theorem slice_real_Ici_eq (x : step_function_structure_entropy_decomposition_determinant L) (S : L) (a : ℝ) : (slice x S).real (Ici a) = val (S ⊓ x.step a) := by
  rw [slice, (slice_surjective_onto x (bot_le : ⊥ ≤ S)).choose_spec.2, bot_inf_eq, val_bot, sub_zero]

theorem slice_monotone_step_function_convergence_2 (x : step_function_structure_entropy_decomposition_determinant L) {S T : L} (h : T ≤ S) : slice x T ≤ slice x S := by
  obtain ⟨ρ, _, hρ⟩ := slice_surjective_onto x h
  have : slice x S = slice x T + ρ := Measure.ext_of_Ici _ _ fun a => (measureReal_eq_measureReal_iff).1 <| by
    rw [measureReal_add_apply, hρ, slice_real_Ici_eq, slice_real_Ici_eq, add_sub_cancel]
  exact this ▸ Measure.le_add_right le_rfl

theorem slice_univ_eq_ennreal_of_val (x : step_function_structure_entropy_decomposition_determinant L) (S : L) : slice x S univ = ENNReal.ofReal (val S) := by
  have lim := tendsto_measure_Ici_atBot (slice x S)
  simp only [← ofReal_measureReal (measure_ne_top (slice x S) (Ici _)), slice_real_Ici_eq] at lim
  exact tendsto_nhds_unique lim (ENNReal.tendsto_ofReal (step_inf_tendsto_val_S S x))

theorem exists_measure_from_step (x y : step_function_structure_entropy_decomposition_determinant L) : ∃ ν : Measure (ℝ × ℝ), IsFiniteMeasure ν ∧
    ∀ a b, ν.real (Ici a ×ˢ Ici b) = val (x.step a ⊓ y.step b) := by
  obtain ⟨ν, _, hν⟩ := basis_change_preserves_F (μ := slice x ⊤) (m := fun b => slice x (y.step b))
    (fun b => slice_monotone_step_function_convergence_2 x le_top) (fun b c h => slice_monotone_step_function_convergence_2 x (y.anti h))
    (fun t ht => by
      simp only [slice_univ_eq_ennreal_of_val] at ht ⊢
      simpa only [top_inf_eq] using
        le_of_tendsto' (ENNReal.tendsto_ofReal (step_inf_tendsto_val_S ⊤ y)) (by simpa only [top_inf_eq] using ht))
    (fun t ht => by
      simp only [slice_univ_eq_ennreal_of_val] at ht
      simpa using
        ge_of_tendsto' (ENNReal.tendsto_ofReal (step_inf_tendsto_zero ⊤ y)) (by simpa only [top_inf_eq] using ht))
  refine ⟨ν, ‹_›, fun a b => ?_⟩
  obtain ⟨low, high⟩ := hν (Ici a) measurableSet_Ici b
  have read : ∀ c, (slice x (y.step c)).real (Ici a) = val (x.step a ⊓ y.step c) := fun c => by
    rw [slice_real_Ici_eq, inf_comm]
  refine le_antisymm ?_ ((read b).ge.trans (ENNReal.toReal_mono (measure_ne_top _ _) low))
  refine ge_of_tendsto ((step_inf_continuous_within (x.step a) y b).mono Iio_subset_Iic_self).tendsto ?_
  filter_upwards [self_mem_nhdsWithin] with c hc
  exact (ENNReal.toReal_mono (measure_ne_top _ _) (high c hc)).trans (read c).le

end entropy_decomposition_determinant.step_function_convergence
