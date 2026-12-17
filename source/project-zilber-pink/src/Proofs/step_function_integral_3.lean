module

public import Proofs.sign_function_integral
public import Proofs.step_coupling_identity

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
namespace step_function_structure_entropy_decomposition_determinant
open normed_smul_metric_space valued_lattice
variable {L : Type*} [valued_complete_lattice L]

private theorem step_ae_equal_nonpositive (x : step_function_structure_entropy_decomposition_determinant L) :
    (fun a => val (x.step a) - if a ≤ 0 then lift_sum_formula L else 0) =ᵐ[volume]
    fun a => val (x.step a) - if a < 0 then lift_sum_formula L else 0 := by
  filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with a (ha : a ≠ 0)
  simp only [ha.le_iff_lt]

theorem step_function_integrable_orthogonal_pair_lattice_steps_3 (x : step_function_structure_entropy_decomposition_determinant L) :
    Integrable fun a => val (x.step a) - if a < 0 then lift_sum_formula L else 0 := by
  have h := lattice_meet_integrable (⊤ : L) x
  simp only [top_inf_eq] at h
  exact h.congr (step_ae_equal_nonpositive x)

theorem as_integral_orthogonal_pair_lattice_steps (x : step_function_structure_entropy_decomposition_determinant L) :
    x.step_mean = ∫ a, (val (x.step a) - if a < 0 then lift_sum_formula L else 0) := by
  have h := inner_product_step_of_set (⊤ : L) x
  rw [step_top_eq_const_one, pairing_const_left, one_mul] at h
  rw [h, ← integral_congr_ae (step_ae_equal_nonpositive x)]
  simp only [top_inf_eq, lift_sum_formula]

theorem monotone_in_step_orthogonal_pair_lattice_steps {x y : step_function_structure_entropy_decomposition_determinant L} (h : ∀ a, x.step a ≤ y.step a) : x.step_mean ≤ y.step_mean := by
  rw [as_integral_orthogonal_pair_lattice_steps, as_integral_orthogonal_pair_lattice_steps]
  exact integral_mono (step_function_integrable_orthogonal_pair_lattice_steps_3 x) (step_function_integrable_orthogonal_pair_lattice_steps_3 y) fun a =>
    sub_le_sub_right (step_function_structure_entropy_decomposition_determinant.val_monotone_orthogonal_pair_lattice_steps_3 (h a)) _

theorem rel_integrable (x y : step_function_structure_entropy_decomposition_determinant L) : Integrable fun a => rel (x.step a) (y.step a) := by
  refine ((step_function_integrable_orthogonal_pair_lattice_steps_3 x).norm.add (step_function_integrable_orthogonal_pair_lattice_steps_3 y).norm).mono'
    ((Antitone.measurable fun _ _ h => step_function_structure_entropy_decomposition_determinant.val_monotone_orthogonal_pair_lattice_steps_3 (x.anti h)).sub (Antitone.measurable
      fun _ _ h => step_function_structure_entropy_decomposition_determinant.val_monotone_orthogonal_pair_lattice_steps_3 (inf_le_inf (x.anti h) (y.anti h)))).aestronglyMeasurable
    (Eventually.of_forall fun a => ?_)
  simp only [Pi.add_apply, Real.norm_eq_abs]
  rw [abs_of_nonneg (rel_nonneg_modular_lattice_metric_3 _ _)]
  split_ifs
  · rw [rel_eq_val_join_sub_val_modular_lattice_metric_3]
    linarith [neg_abs_le (val (y.step a) - lift_sum_formula L), abs_nonneg (val (x.step a) - lift_sum_formula L),
      step_function_structure_entropy_decomposition_determinant.val_le_diameter (x.step a ⊔ y.step a)]
  · unfold valued_lattice.rel
    linarith [le_abs_self (val (x.step a) - 0), abs_nonneg (val (y.step a) - 0),
      step_function_structure_entropy_decomposition_determinant.val_nonneg_orthogonal_pair_lattice_steps_3 (x.step a ⊓ y.step a)]

theorem rel_integral_bounded_by_dist (hm : lift_sum_formula L = 1) (x y : step_function_structure_entropy_decomposition_determinant L) :
    ∫ a, rel (x.step a) (y.step a) ≤ dist x y := by
  rw [← integral_max_difference_equals_integral_relative]
  have hf2 : Integrable (fun p : ℝ × ℝ => (p.1 - p.2) ^ 2) (joint_step_measure x y) :=
    ((fst_memLp_two_product_measure x y).sub (snd_memLp_two_product_measure x y)).integrable_sq
  have bound : ∀ t > 0, ∫ p, max (p.1 - p.2) 0 ∂joint_step_measure x y ≤ (dist x y ^ 2 / t + t) / 2 := by
    intro t ht
    have hg : Integrable (fun p : ℝ × ℝ => ((p.1 - p.2) ^ 2 / t + t) / 2) (joint_step_measure x y) :=
      ((hf2.div_const t).add (integrable_const t)).div_const 2
    calc ∫ p, max (p.1 - p.2) 0 ∂joint_step_measure x y ≤ ∫ p, ((p.1 - p.2) ^ 2 / t + t) / 2 ∂joint_step_measure x y := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun p => le_max_right _ _) hg
            (Eventually.of_forall fun p => ?_)
          refine max_le ?_ (by positivity)
          rw [le_div_iff₀ two_pos, div_add' _ _ _ ht.ne', le_div_iff₀ ht]
          nlinarith [sq_nonneg (p.1 - p.2 - t)]
      _ = (dist x y ^ 2 / t + t) / 2 := by
          rw [integral_div, integral_add (hf2.div_const t) (integrable_const t), integral_div,
            integral_const, ← integral_distance_squared_formula, product_measure_real_univ_eq_base, hm, one_smul]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hd : 0 ≤ dist x y := dist_nonneg
  have : dist x y ^ 2 / (dist x y + ε) ≤ dist x y := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  linarith [bound (dist x y + ε) (by positivity)]

theorem step_continuous_at_nonjump (x : step_function_structure_entropy_decomposition_determinant L) {a : ℝ} (ha : x.measure_m_equals_opaque_constant {a} = 0) :
    ContinuousAt (fun b => val (x.step b)) a := by
  rw [continuousAt_iff_continuous_left_right]
  refine ⟨continuousWithinAt_Iio_iff_Iic.mp (step_val_left_continuous_dual_step_coupling_integrals x a), ?_⟩
  rw [← continuousWithinAt_Ioi_iff_Ici]
  have hI : (⋂ r > a, Iio r) = Iic a := by ext; simp [forall_gt_iff_le]
  have key := tendsto_measure_biInter_gt (μ := x.measure_m_equals_opaque_constant) (s := Iio) (a := a)
    (fun r _ => measurableSet_Iio.nullMeasurableSet) (fun i j _ hij => Iio_subset_Iio hij)
    ⟨a + 1, by linarith, measure_ne_top _ _⟩
  rw [hI, ← measure_congr (Iio_ae_eq_Iic' ha)] at key
  simpa only [ContinuousWithinAt, Function.comp_def, ← measureReal_def, real_iio_eq_total_minus_step, sub_sub_cancel]
    using (tendsto_const_nhds (x := lift_sum_formula L)).sub
    ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp key)

theorem step_tendsto_zero_orthogonal_pair_lattice_steps_5 (y : step_function_structure_entropy_decomposition_determinant L) : Tendsto (fun n : ℕ => val (y.step n)) atTop (𝓝 0) := by
  obtain ⟨b, hb, lim⟩ :=
    valued_lattice.down (fun n : ℕ => y.step n) (fun m n h => y.anti (Nat.cast_le.mpr h))
    ⟨0, by rintro _ ⟨n, rfl⟩; exact step_function_structure_entropy_decomposition_determinant.val_nonneg_orthogonal_pair_lattice_steps_3 _⟩
  have : b = ⊥ := by
    rw [eq_bot_iff, ← y.bot]
    exact le_iInf fun a => (hb ⌈a⌉₊).trans (y.anti (Nat.le_ceil a))
  rwa [this, valued_complete_lattice.val_bot] at lim

private theorem eq_of_val_gap_tendsto_zero {M : Type*} [Lattice M] [valued_lattice M] {P Q : M} (h : P ≤ Q) {ι : Type*}
    {l : Filter ι} [l.NeBot] {u : ι → ℝ} (hu : Tendsto u l (𝓝 0))
    (hb : ∀ᶠ i in l, val Q - val P ≤ u i) : P = Q :=
  valued_lattice.antisymmetry_of_val h (by linarith [ge_of_tendsto hu hb])

theorem monotone_map_preserves_continuity {L' : Type*} [valued_complete_lattice L'] {κ : Type*} [Fintype κ] {f : (κ → L) → L'}
    (mono : Monotone f)
    (top : f ⊤ = ⊤) (bot : f ⊥ = ⊥)
    (short : ∀ U V, V ≤ U → val (f U) - val (f V) ≤ ∑ i, (val (U i) - val (V i))) (y : κ → step_function_structure_entropy_decomposition_determinant L) :
    step_function_props fun a => f fun i => (y i).step a := by
  have hs : Antitone fun a => f fun i => (y i).step a := fun a b hab => mono fun i => (y i).anti hab
  have P_holds_for_algebra_map : Measurable fun a => val (f fun i => (y i).step a) :=
    Antitone.measurable fun _ _ hab => step_function_structure_entropy_decomposition_determinant.val_monotone_orthogonal_pair_lattice_steps_3 (hs hab)
  have hlo : ∀ U, val (f U) ≤ ∑ i, val (U i) := fun U => by
    simpa only [bot, Pi.bot_apply, valued_complete_lattice.val_bot, sub_zero] using short U ⊥ bot_le
  have hhi : ∀ U, lift_sum_formula L' - val (f U) ≤ ∑ i, (lift_sum_formula L - val (U i)) := fun U => by
    simpa only [top, Pi.top_apply, lift_sum_formula] using short ⊤ U le_top
  refine ⟨hs, fun a => ?_, ?_, ?_, ?_, ?_⟩
  · refine eq_of_val_gap_tendsto_zero (le_iInf₂ fun b hb => hs (le_of_lt hb)) (l := 𝓝[<] a)
      (u := fun b => ∑ i, (val ((y i).step b) - val ((y i).step a))) ?_
      (eventually_nhdsWithin_of_forall fun b hb => ?_)
    · simpa using tendsto_finsetSum Finset.univ fun i _ =>
        (step_val_left_continuous_dual_step_coupling_integrals (y i) a).sub_const (val ((y i).step a))
    · linarith [step_function_structure_entropy_decomposition_determinant.val_monotone_orthogonal_pair_lattice_steps_3 (iInf₂_le b hb : (⨅ c ∈ Iio a, f fun i => (y i).step c) ≤ _),
        short (fun i => (y i).step b) (fun i => (y i).step a) fun i => (y i).anti (le_of_lt hb)]
  · refine eq_of_val_gap_tendsto_zero le_top (l := atTop)
      (u := fun n : ℕ => ∑ i, (lift_sum_formula L - val ((y i).step (-n)))) ?_
      (Eventually.of_forall fun n => ?_)
    · simpa using tendsto_finsetSum Finset.univ fun i _ =>
        (tendsto_const_nhds (x := lift_sum_formula L)).sub (step_neg_n_tends_to_total (y i))
    · have := hhi fun i => (y i).step (-n)
      unfold lift_sum_formula at *
      linarith [step_function_structure_entropy_decomposition_determinant.val_monotone_orthogonal_pair_lattice_steps_3 (le_iSup (fun a => f fun i => (y i).step a) (-n))]
  · refine (eq_of_val_gap_tendsto_zero bot_le (l := atTop)
      (u := fun n : ℕ => ∑ i, val ((y i).step n)) ?_ (Eventually.of_forall fun n => ?_)).symm
    · simpa using tendsto_finsetSum Finset.univ fun i _ => step_tendsto_zero_orthogonal_pair_lattice_steps_5 (y i)
    · rw [valued_complete_lattice.val_bot]
      linarith [step_function_structure_entropy_decomposition_determinant.val_monotone_orthogonal_pair_lattice_steps_3 (iInf_le (fun a => f fun i => (y i).step a) n),
        hlo fun i => (y i).step n]
  · refine Integrable.mono' (integrable_finsetSum Finset.univ fun i _ => (y i).h_integrable_on.norm)
      (measurable_id'.mul P_holds_for_algebra_map).aestronglyMeasurable (Eventually.of_forall fun a => ?_)
    simp only [norm_mul, ← Finset.mul_sum]
    rw [Real.norm_of_nonneg (step_function_structure_entropy_decomposition_determinant.val_nonneg_orthogonal_pair_lattice_steps_3 _)]
    exact mul_le_mul_of_nonneg_left ((hlo _).trans (by gcongr; exact Real.le_norm_self _))
      (norm_nonneg a)
  · refine Integrable.mono' (integrable_finsetSum Finset.univ fun i _ => (y i).h_integrable_4.norm)
      (measurable_id'.mul (measurable_const.sub P_holds_for_algebra_map)).aestronglyMeasurable
      (Eventually.of_forall fun a => ?_)
    simp only [norm_mul, ← Finset.mul_sum]
    rw [Real.norm_of_nonneg (sub_nonneg.mpr (step_function_structure_entropy_decomposition_determinant.val_le_diameter _))]
    exact mul_le_mul_of_nonneg_left ((hhi _).trans (by gcongr; exact Real.le_norm_self _))
      (norm_nonneg a)

end step_function_structure_entropy_decomposition_determinant
end entropy_decomposition_determinant
