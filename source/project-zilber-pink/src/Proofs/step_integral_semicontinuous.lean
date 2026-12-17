module

public import Proofs.step_function_integration_2

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
namespace step_integral_minimizer
open normed_smul_metric_space step_function_structure_entropy_decomposition_determinant valued_lattice
variable {L : Type*} [valued_complete_lattice L]

structure lower_semicontinuous_envelope (ε : L → ℝ≥0∞) : Prop where
  bot : ε ⊥ = 0
  top : ε ⊤ = 0
  rank_lower_semi_continuous : @LowerSemicontinuous L _ (valued_lattice.metric_space_instance_modular_lattice_metric_3 (L := L)).toUniformSpace.toTopologicalSpace _ ε

def step_integral (ε : L → ℝ≥0∞) (x : step_function_structure_entropy_decomposition_determinant L) : ℝ≥0∞ := ∫⁻ a, ε (x.step a)

variable {ε : L → ℝ≥0∞}

private theorem lebesgue_integral_periodic_decomposition {δ : ℝ} (hδ : 0 < δ) (θ : ℝ) (f : ℝ → ℝ≥0∞) :
    ∫⁻ a, f a = ∑' k : ℤ, ∫⁻ a in Ioc (θ + k • δ) (θ + (k + 1) • δ), f a := by
  rw [← lintegral_iUnion (fun _ => measurableSet_Ioc) (pairwise_disjoint_Ioc_add_zsmul θ δ),
    iUnion_Ioc_add_zsmul hδ θ, Measure.restrict_univ]

private theorem step_function_integral_series (F : ℝ → ℝ≥0∞) {δ : ℝ} (hδ : 0 < δ) (θ : ℝ) :
    ∫⁻ a, F (θ + δ * ⌈(a - θ) / δ⌉) = ∑' k : ℤ, ENNReal.ofReal δ * F (θ + (δ + k • δ)) := by
  rw [lebesgue_integral_periodic_decomposition hδ θ]
  congr 1
  ext k
  rw [setLIntegral_congr_fun measurableSet_Ioc (g := fun _ => F (θ + (δ + k • δ))),
    setLIntegral_const, Real.volume_Ioc,
    show θ + (k + 1) • δ - (θ + k • δ) = δ by simp; ring, mul_comm]
  intro a ha
  have hc : ⌈(a - θ) / δ⌉ = k + 1 := by
    rw [Int.ceil_eq_iff, lt_div_iff₀ hδ, div_le_iff₀ hδ]
    push_cast [zsmul_eq_mul] at ha ⊢
    constructor <;> linarith [ha.1, ha.2]
  simp [hc, zsmul_eq_mul]
  ring_nf

theorem step_function_integral_bound {F : ℝ → ℝ≥0∞} (hF : Measurable F) {δ : ℝ} (hδ : 0 < δ) :
    ∃ θ, ∫⁻ a, F (θ + δ * ⌈(a - θ) / δ⌉) ≤ ∫⁻ a, F a := by
  by_cases hI : ∫⁻ a, F a = ∞
  · exact ⟨0, hI ▸ le_top⟩
  by_contra! cubic_diophantine_bound_for_helper_fn
  set g : ℝ → ℝ≥0∞ := fun θ => ∑' k : ℤ, ENNReal.ofReal δ * F (θ + (δ + k • δ))
  have hg : Measurable g :=
    Measurable.tsum fun k => measurable_const.mul (hF.comp (measurable_add_const _))
  have h_sieve_weight_2 : ∫⁻ θ in Ioc 0 δ, g θ = ENNReal.ofReal δ * ∫⁻ a, F a := by
    simp only [g, ENNReal.tsum_mul_left]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_tsum (f := fun (k : ℤ) θ => F (θ + (δ + k • δ))) fun k =>
        (hF.comp (measurable_add_const _)).aemeasurable, lebesgue_integral_periodic_decomposition hδ δ]
    congr 2
    ext k
    rw [show δ + (k + 1) • δ = δ + k • δ + δ by simp; ring]
    simpa [preimage_add_const_Ioc] using (measurePreserving_add_right volume (δ + k • δ))
      |>.setLIntegral_comp_preimage_emb (measurableEmbedding_addRight _) F
        (Ioc (δ + k • δ) (δ + k • δ + δ))
  have hμ : volume.restrict (Ioc 0 δ) ≠ 0 := by simp [hδ]
  have := lintegral_strict_mono hμ hg.aemeasurable (by simp [ENNReal.mul_eq_top, hI])
    (ae_of_all _ fun θ => (cubic_diophantine_bound_for_helper_fn θ).trans_eq (step_function_integral_series F hδ θ))
  simp [h_sieve_weight_2, mul_comm] at this

namespace lower_semicontinuous_envelope
variable (h : lower_semicontinuous_envelope ε)
include h

theorem epsilon_lower_semicontinuous_limit_step_integral_lower_semicontinuity_3 {ι : Type*} {l : Filter ι} {S : ι → L} {T : L}
    (lim : Tendsto (fun i => valued_lattice.D1_lt_d (S i) T) l (𝓝 0)) : ε T ≤ liminf (fun i => ε (S i)) l := by
  let _ := valued_lattice.metric_space_instance_modular_lattice_metric_3 (L := L)
  exact (h.rank_lower_semi_continuous.le_liminf T).trans (tendsto_iff_dist_tendsto_zero.2 lim).liminf_le_liminf_comp

theorem epsilon_step_measurable (x : step_function_structure_entropy_decomposition_determinant L) : Measurable fun a => ε (x.step a) := by
  let _ := valued_lattice.metric_space_instance_modular_lattice_metric_3 (L := L)
  refine measurable_of_Ioi fun c => ?_
  set S := (fun a => ε (x.step a)) ⁻¹' Ioi c
  set D := {a | ¬ContinuousAt (fun a => val (x.step a)) a}
  have hD : D.Countable :=
    Antitone.countable_not_continuousAt fun _ _ hab => valued_lattice.val_monotone_orthogonal_pair_lattice_steps_3 (x.anti hab)
  have key : S ⊆ interior S ∪ (S ∩ D) := by
    intro a ha
    by_cases hc : a ∈ D
    · exact Or.inr ⟨ha, hc⟩
    left
    obtain ⟨r, hr, hT⟩ := Metric.eventually_nhds_iff.1 (h.rank_lower_semi_continuous (x.step a) c ha)
    rw [mem_interior_iff_mem_nhds]
    filter_upwards [Metric.tendsto_nhds.1 (not_not.1 hc) r hr] with b hb
    apply hT
    show D1_lt_d _ _ < r
    rw [Real.dist_eq, abs_lt] at hb
    rcases le_total a b with hab | hab
    · rw [dist_of_le (x.anti hab)]; linarith [hb.1]
    · rw [dist_comm_modular_lattice_metric_3, dist_of_le (x.anti hab)]; linarith [hb.2]
  rw [key.antisymm (union_subset interior_subset inter_subset_left)]
  exact isOpen_interior.measurableSet.union (hD.mono inter_subset_right).measurableSet

theorem epsilon_induced_lower_semicontinuous : LowerSemicontinuous (step_integral ε : step_function_structure_entropy_decomposition_determinant L → ℝ≥0∞) := by
  intro x c hc
  by_contra! kernel_nonzero
  obtain ⟨y, hy, hyc⟩ := Filter.exists_seq_forall_of_frequently kernel_nonzero
  obtain ⟨k, -, hk⟩ := step_function_structure_entropy_decomposition_determinant.subsequence_convergence_ae hy
  exact not_le.2 hc ((lintegral_mono_ae (hk.mono fun _ ha => h.epsilon_lower_semicontinuous_limit_step_integral_lower_semicontinuity_3 ha)).trans
    ((lintegral_liminf_le fun n => h.epsilon_step_measurable (y (k n))).trans
      (liminf_le_of_frequently_le' (.of_forall fun n => hyc (k n)))))

theorem epsilon_truncation_monotone (A : ℝ≥0) (x : step_function_structure_entropy_decomposition_determinant L) : step_integral ε (is_rat_trunc A x) ≤ step_integral ε x := by
  refine lintegral_mono fun a => ?_
  rw [restrict_step_eq_ite]
  split_ifs <;> simp [h.top, h.bot]

theorem step_approximation_dense (x : step_function_structure_entropy_decomposition_determinant L) {η : ℝ} (hη : 0 < η) :
    ∃ y : step_function_structure_entropy_decomposition_determinant L, (range y.step).Finite ∧
      (∀ a, y.step a = ⊤ ∨ y.step a = ⊥ ∨ ∃ b, y.step a = x.step b) ∧
      dist x y < η ∧ step_integral ε y ≤ step_integral ε x := by
  obtain ⟨n, hn⟩ := ((shift_approximates_x x).eventually (gt_mem_nhds (half_pos hη))).exists
  set s := √(lift_sum_formula L)
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  set δ := η / (2 * (s + 1))
  have hδ : 0 < δ := by positivity
  obtain ⟨θ, hθ⟩ := step_function_integral_bound (h.epsilon_step_measurable x) hδ
  refine ⟨(x.quantize_step δ θ hδ).is_rat_trunc n, has_finite_step_range x θ hδ n, fun a => ?_, ?_, ?_⟩
  · rw [restrict_step_eq_ite]
    split_ifs <;> simp [ceil_shift_step_eq]
  · have hlip : dist (x.is_rat_trunc n) ((x.quantize_step δ θ hδ).is_rat_trunc n) ≤ dist x (x.quantize_step δ θ hδ) := by
      simpa using (clamp_operator_lipschitz (L := L) n).dist_le_mul x (x.quantize_step δ θ hδ)
    have : δ * (s + 1) = η / 2 := by simp only [δ]; field_simp
    linarith [dist_triangle x (x.is_rat_trunc n) ((x.quantize_step δ θ hδ).is_rat_trunc n), approx_point_within_delta (θ := θ) hδ x]
  · exact (h.epsilon_truncation_monotone _ _).trans (by simpa only [step_integral, ceil_shift_step_eq] using hθ)

end lower_semicontinuous_envelope
end step_integral_minimizer
end entropy_decomposition_determinant
