module

public import Proofs.step_function_copair_integral

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
namespace step_integral_minimizer
open normed_smul_metric_space step_function_structure_entropy_decomposition_determinant
variable {L : Type*} [valued_complete_lattice L]

structure lower_semicontinuous_envelope (ε : L → ℝ≥0∞) : Prop where
  bot : ε ⊥ = 0
  top : ε ⊤ = 0
  rank_lower_semi_continuous : @LowerSemicontinuous L _ (valued_lattice.metric_space_instance_modular_lattice_metric_2 (L := L)).toUniformSpace.toTopologicalSpace _ ε

def step_integral (ε : L → ℝ≥0∞) (x : step_function_structure_entropy_decomposition_determinant L) : ℝ≥0∞ := ∫⁻ a, ε (x.step a)

variable {ε : L → ℝ≥0∞}

private theorem lebesgue_integral_periodic_decomposition {δ : ℝ} (hδ : 0 < δ) (θ : ℝ) (f : ℝ → ℝ≥0∞) :
    ∫⁻ a, f a = ∑' k : ℤ, ∫⁻ a in Ioc (θ + k • δ) (θ + (k + 1) • δ), f a := by
  rw [← lintegral_iUnion (fun _ => measurableSet_Ioc) (pairwise_disjoint_Ioc_add_zsmul θ δ),
    iUnion_Ioc_add_zsmul hδ θ, Measure.restrict_univ]

theorem exists_shift_reduces_integral_step_integral_minimizer {F : ℝ → ℝ≥0∞} (hF : Measurable F) {δ : ℝ} (hδ : 0 < δ) :
    ∃ θ, ∫⁻ a, F (θ + δ * ⌈(a - θ) / δ⌉) ≤ ∫⁻ a, F a := by
  have clamped_quantized_step : ∀ θ, ∫⁻ a, F (θ + δ * ⌈(a - θ) / δ⌉) = (∑' k : ℤ, F (θ + (k + 1) • δ)) * ENNReal.ofReal δ := fun θ => by
    rw [lebesgue_integral_periodic_decomposition hδ θ, ← ENNReal.tsum_mul_right]
    refine tsum_congr fun k => ?_
    rw [setLIntegral_congr_fun (g := fun _ => F (θ + (k + 1) • δ)) measurableSet_Ioc fun a ha => ?_,
      setLIntegral_const, Real.volume_Ioc]
    · congr 2
      rw [add_smul]; ring
    · have : ⌈(a - θ) / δ⌉ = k + 1 := by
        simp only [mem_Ioc, zsmul_eq_mul] at ha
        rw [Int.ceil_eq_iff, lt_div_iff₀ hδ, div_le_iff₀ hδ]
        push_cast at ha ⊢
        constructor <;> linarith [ha.1, ha.2]
      simp only [this, zsmul_eq_mul, mul_comm]
  have lp_element_measurable : ∀ k : ℤ, Measurable fun θ => F (θ + (k + 1) • δ) := fun k => hF.comp (measurable_add_const _)
  have mean : ∫⁻ θ in Ioc (-δ) 0, ∑' k : ℤ, F (θ + (k + 1) • δ) = ∫⁻ a, F a := by
    rw [lintegral_tsum fun k => (lp_element_measurable k).aemeasurable, lebesgue_integral_periodic_decomposition hδ 0]
    refine tsum_congr fun k => ?_
    rw [← lintegral_indicator measurableSet_Ioc, ← lintegral_indicator measurableSet_Ioc,
      ← lintegral_add_right_eq_self ((Ioc (0 + k • δ) (0 + (k + 1) • δ)).indicator F) ((k + 1) • δ)]
    refine lintegral_congr fun θ => ?_
    have : θ + (k + 1) • δ ∈ Ioc (0 + k • δ) (0 + (k + 1) • δ) ↔ θ ∈ Ioc (-δ) 0 := by
      simp only [mem_Ioc, add_smul, one_smul]
      constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
    simp only [indicator, this]
  have atom_2 : volume (Ioc (-δ) 0) = ENNReal.ofReal δ := by simp
  have pos : ENNReal.ofReal δ ≠ 0 := by simpa using hδ
  obtain ⟨θ, -, hθ⟩ := exists_le_setLAverage (μ := volume) (s := Ioc (-δ) 0) (atom_2 ▸ pos) measure_Ioc_lt_top.ne
    (f := fun θ => ∑' k : ℤ, F (θ + (k + 1) • δ)) (Measurable.tsum lp_element_measurable).aemeasurable
  rw [setLAverage_eq, mean, atom_2, ENNReal.le_div_iff_mul_le (.inl pos) (.inl ENNReal.ofReal_ne_top)] at hθ
  exact ⟨θ, (clamped_quantized_step θ).trans_le hθ⟩

namespace lower_semicontinuous_envelope
variable (h : lower_semicontinuous_envelope ε)
include h

theorem epsilon_lower_semicontinuous_limit_step_integral_lower_semicontinuity_2 {ι : Type*} {l : Filter ι} {S : ι → L} {T : L}
    (lim : Tendsto (fun i => valued_lattice.join_meet_val_diff (S i) T) l (𝓝 0)) : ε T ≤ liminf (fun i => ε (S i)) l := by
  let _ := valued_lattice.metric_space_instance_modular_lattice_metric_2 (L := L)
  have lim' : Tendsto S l (𝓝 T) := tendsto_iff_dist_tendsto_zero.2 lim
  exact le_of_forall_lt_imp_le_of_dense fun c hc =>
    le_liminf_of_le (h := (lim'.eventually (h.rank_lower_semi_continuous T c hc)).mono fun _ => le_of_lt)

theorem step_function_measurable_step_integral_lower_semicontinuity (x : step_function_structure_entropy_decomposition_determinant L) : Measurable fun a => ε (x.step a) := by
  let _ := valued_lattice.metric_space_instance_modular_lattice_metric_2 (L := L)
  borelize L
  have anti : Antitone fun a => val (x.step a) := fun a b e => val_monotone_modular_lattice_metric_2 (x.anti e)
  refine h.rank_lower_semi_continuous.measurable.comp (measurable_of_countable_not_continuousAt
    (anti.countable_not_continuousAt.mono fun a ha (cont : ContinuousAt _ a) => ha ?_))
  refine tendsto_iff_dist_tendsto_zero.2 ((tendsto_iff_dist_tendsto_zero.1 cont).congr fun b => ?_)
  change |val (x.step b) - val (x.step a)| = valued_lattice.join_meet_val_diff _ _
  rcases le_total a b with e | e
  · rw [valued_lattice.dist_eq_rank_sub (x.anti e), abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (anti e))]
  · rw [valued_lattice.dist_comm_modular_lattice_metric_2, valued_lattice.dist_eq_rank_sub (x.anti e), abs_of_nonneg (sub_nonneg.2 (anti e))]

theorem step_integral_lower_semicontinuous : LowerSemicontinuous (step_integral ε : step_function_structure_entropy_decomposition_determinant L → ℝ≥0∞) := by
  refine lowerSemicontinuous_iff_isClosed_preimage.2 fun c => IsSeqClosed.isClosed fun x y hx lim => ?_
  obtain ⟨k, -, ae⟩ := convergence_subsequence_step_values lim
  calc step_integral ε y ≤ ∫⁻ a, liminf (fun n => ε ((x (k n)).step a)) atTop :=
        lintegral_mono_ae (ae.mono fun a ha => h.epsilon_lower_semicontinuous_limit_step_integral_lower_semicontinuity_2 ha)
    _ ≤ liminf (fun n => step_integral ε (x (k n))) atTop := lintegral_liminf_le fun n => h.step_function_measurable_step_integral_lower_semicontinuity _
    _ ≤ c := liminf_le_of_frequently_le' (.of_forall fun n => hx (k n))

theorem step_integral_truncation_bound (A : ℝ≥0) (x : step_function_structure_entropy_decomposition_determinant L) : step_integral ε (is_unit_dilation A x) ≤ step_integral ε x := lintegral_mono fun a => by
  simp only [restrict_step_eq_ite]
  split_ifs <;> simp [h.bot, h.top]

theorem approx_by_finite_steps (x : step_function_structure_entropy_decomposition_determinant L) {η : ℝ} (hη : 0 < η) :
    ∃ y : step_function_structure_entropy_decomposition_determinant L, (range y.step).Finite ∧ (∀ a, y.step a = ⊤ ∨ y.step a = ⊥ ∨ ∃ b, y.step a = x.step b) ∧
      dist x y < η ∧ step_integral ε y ≤ step_integral ε x := by
  obtain ⟨n, hn⟩ := ((truncation_converges_orthogonal_pair_lattice_steps x).eventually_lt_const (half_pos hη)).exists
  have hm : 0 < √(top_val L) + 1 := by positivity
  have hδ : 0 < η / 2 / (√(top_val L) + 1) := by positivity
  obtain ⟨θ, hθ⟩ := exists_shift_reduces_integral_step_integral_minimizer (h.step_function_measurable_step_integral_lower_semicontinuity x) hδ
  refine ⟨(x.is_unit_modulation _ θ hδ).is_unit_dilation n, perturbation_has_finite_range x θ hδ n, fun a => ?_, ?_, (h.step_integral_truncation_bound _ _).trans hθ⟩
  · rw [restrict_step_eq_ite]
    split_ifs
    exacts [.inl rfl, .inr (.inr ⟨_, rfl⟩), .inr (.inl rfl)]
  have h₁ := dist_triangle x (x.is_unit_dilation n) ((x.is_unit_modulation _ θ hδ).is_unit_dilation n)
  have h₂ := (clamp_operator_lipschitz (L := L) n).dist_le_mul x (x.is_unit_modulation _ θ hδ)
  have h₃ := floor_shift_dist_bound (θ := θ) hδ x
  have h₄ : η / 2 / (√(top_val L) + 1) * √(top_val L) ≤ η / 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hm]
    exact mul_le_mul_of_nonneg_left (by linarith) (half_pos hη).le
  rw [NNReal.coe_one, one_mul] at h₂
  linarith

end lower_semicontinuous_envelope
end step_integral_minimizer
end entropy_decomposition_determinant
