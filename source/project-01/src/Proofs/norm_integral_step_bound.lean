module

public import Proofs.ultrafilter_bounded_approximation
public import Proofs.measure_tail_integrability

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.ultrafilter_limit_structure
universe u
open normed_smul_metric_space step_function_structure_entropy_decomposition_determinant

section One
variable {L : Type*} [valued_complete_lattice L]

theorem norm_sq_le_coord_sq_sum (p : ℝ × ℝ) : ‖p‖ ^ 2 ≤ p.1 ^ 2 + p.2 ^ 2 := by
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  rcases le_total |p.1| |p.2| with h | h
  · rw [max_eq_right h, sq_abs]; linarith [sq_nonneg p.1]
  · rw [max_eq_left h, sq_abs]; linarith [sq_nonneg p.2]

theorem norm_sum_ineq_nonpos_inner (p : ℝ × ℝ) : p.1 ^ 2 + p.2 ^ 2 ≤ 2 * ‖p‖ ^ 2 := by
  have h₁ := pow_le_pow_left₀ (norm_nonneg _) (norm_fst_le p) 2
  have h₂ := pow_le_pow_left₀ (norm_nonneg _) (norm_snd_le p) 2
  rw [Real.norm_eq_abs, sq_abs] at h₁ h₂
  linarith

theorem norm_sq_integrable_wrt_measure_ultrafilter_limit_structure_3_2 (x y : step_function_structure_entropy_decomposition_determinant L) : Integrable (fun p : ℝ × ℝ => ‖p‖ ^ 2) (joint_step_measure x y) :=
  ((fst_memLp2_coupling x y).integrable_sq.add (snd_memLp2_coupling x y).integrable_sq).mono' (by fun_prop)
    (ae_of_all _ fun p => (Real.norm_of_nonneg (sq_nonneg _)).trans_le (norm_sq_le_coord_sq_sum p))

theorem integral_weighted_bound_ultrafilter_limit_structure_3 (x y : step_function_structure_entropy_decomposition_determinant L) (A : ℝ≥0) :
    ∫ p, precompose_injective A p ∂joint_step_measure x y ≤ dist x (x.is_unit_dilation A) ^ 2 + dist y (y.is_unit_dilation A) ^ 2 := by
  have cont := tail_distance_squared_continuous (E := ℝ) A
  have is_step_fn_2 := tail_distance_integrable (norm_sq_integrable x) A
  have h_integrable_sq_error := tail_distance_integrable (norm_sq_integrable y) A
  rw [dist_to_truncation_sq_integral, dist_to_truncation_sq_integral]
  rw [← coupling_fst_map_eq x y] at is_step_fn_2 ⊢
  rw [← coupling_snd_map_eq x y] at h_integrable_sq_error ⊢
  have h_comp_measurable := is_step_fn_2.comp_measurable measurable_fst
  have h_comp_measurable_2 := h_integrable_sq_error.comp_measurable measurable_snd
  rw [integral_map measurable_fst.aemeasurable cont.aestronglyMeasurable,
    integral_map measurable_snd.aemeasurable cont.aestronglyMeasurable]
  refine (integral_mono (tail_distance_integrable (norm_sq_integrable_wrt_measure_ultrafilter_limit_structure_3_2 x y) A) (h_comp_measurable.add h_comp_measurable_2) fun p => ?_).trans_eq
    (integral_add h_comp_measurable h_comp_measurable_2)
  simp only [precompose_injective, Pi.add_apply, Function.comp_apply, Prod.norm_def]
  rcases le_total ‖p.1‖ ‖p.2‖ with h | h
  · rw [max_eq_right h]; linarith [sq_nonneg (max (‖p.1‖ - A) 0)]
  · rw [max_eq_left h]; linarith [sq_nonneg (max (‖p.2‖ - A) 0)]
end One

variable {I : Type} {𝒰 : Ultrafilter I} {L : I → Type u} [∀ i, valued_complete_lattice (L i)] {N : Type u} [valued_complete_lattice N]
  (U : valued_complete_lattice.ultrafilter_limit_structure_matroid_filtration_valuation 𝒰 L N) {x y : ∀ i, step_function_structure_entropy_decomposition_determinant (L i)}

theorem ultrafilter_approximable.integral_converges_to_zero (hx : ultrafilter_approximable 𝒰 x) (hy : ultrafilter_approximable 𝒰 y) (ε : ℝ) (hε : 0 < ε) :
    ∃ A, ∀ᶠ i in (𝒰 : Filter I), ∫ p, precompose_injective A p ∂joint_step_measure (x i) (y i) ≤ ε := by
  obtain ⟨A, hA⟩ := hx.computable_pair_computable_function_closure_5_2 hy (Real.sqrt_pos.2 (half_pos hε))
  refine ⟨A, hA.mono fun i hi => (integral_weighted_bound_ultrafilter_limit_structure_3 _ _ A).trans ?_⟩
  linarith [pow_le_pow_left₀ dist_nonneg hi.1 2, pow_le_pow_left₀ dist_nonneg hi.2 2, Real.sq_sqrt (half_pos hε).le]

def step_bound_ultrafilter_limit_structure_3 (x : ∀ i, step_function_structure_entropy_decomposition_determinant (L i)) (a : ℝ) : N := U.cls fun i => (x i).step a

def continuous_step_bound (x : ∀ i, step_function_structure_entropy_decomposition_determinant (L i)) (a : ℝ) : N := ⨅ b ∈ Iio a, step_bound_ultrafilter_limit_structure_3 U x b

theorem step_bound_antitone (x : ∀ i, step_function_structure_entropy_decomposition_determinant (L i)) : Antitone (step_bound_ultrafilter_limit_structure_3 U x) :=
  fun _ _ h => OrderHomClass.mono U.cls fun i => (x i).anti h

theorem continuous_step_bound_antitone (x : ∀ i, step_function_structure_entropy_decomposition_determinant (L i)) : Antitone (continuous_step_bound U x) :=
  fun _ _ h => biInf_mono (Iio_subset_Iio h)

theorem continuous_le_step (x : ∀ i, step_function_structure_entropy_decomposition_determinant (L i)) {a b : ℝ} (h : b < a) : continuous_step_bound U x a ≤ step_bound_ultrafilter_limit_structure_3 U x b :=
  biInf_le _ (mem_Iio.2 h)

theorem tendsto_measure_quadrant (x y : ∀ i, step_function_structure_entropy_decomposition_determinant (L i)) (a b : ℝ) :
    Tendsto (fun i => (joint_step_measure (x i) (y i)).real (Ici a ×ˢ Ici b)) 𝒰 (𝓝 (val (step_bound_ultrafilter_limit_structure_3 U x a ⊓ step_bound_ultrafilter_limit_structure_3 U y b))) := by
  simp only [pair_measure_quadrant_formula, step_bound_ultrafilter_limit_structure_3, ← map_inf U.cls]
  exact U.tendsto_val _

theorem limit_measure_quadrant_value {γ : Measure (ℝ × ℝ)} [IsFiniteMeasure γ] (h : weak_convergence_of_measures_entropy_decomposition_determinant (fun i => joint_step_measure (x i) (y i)) 𝒰 γ)
    (a b : ℝ) : γ.real (Ici a ×ˢ Ici b) = val (continuous_step_bound U x a ⊓ continuous_step_bound U y b) := by
  have pos : ∀ n : ℕ, (0 : ℝ) < 1 / (n + 1) := fun n => Nat.one_div_pos_of_nat
  have h_degree_bound_41 : ∀ c : ℝ, Monotone fun n : ℕ => c - 1 / ((n : ℝ) + 1) := fun c m n hmn =>
    sub_le_sub_left (Nat.one_div_le_one_div hmn) c
  have step : ∀ {a b a' b' : ℝ}, a' < a → b' < b → val (step_bound_ultrafilter_limit_structure_3 U x a ⊓ step_bound_ultrafilter_limit_structure_3 U y b) ≤ γ.real (Ici a' ×ˢ Ici b') ∧
      γ.real (Ici a ×ˢ Ici b) ≤ val (step_bound_ultrafilter_limit_structure_3 U x a' ⊓ step_bound_ultrafilter_limit_structure_3 U y b') := fun {a b a' b'} ha hb => by
    have sub : Ioi a' ×ˢ Ioi b' ⊆ Ici a' ×ˢ Ici b' := prod_mono Ioi_subset_Ici_self Ioi_subset_Ici_self
    have key := h.measure_limit_bounds_closed_open_sets (F := Ici a ×ˢ Ici b) (G := Ioi a' ×ˢ Ioi b') (isClosed_Ici.prod isClosed_Ici)
      (isOpen_Ioi.prod isOpen_Ioi) (prod_mono (Ici_subset_Ioi.2 ha) (Ici_subset_Ioi.2 hb))
    refine ⟨(key.1 _ (tendsto_measure_quadrant U x y a b)).trans (measureReal_mono sub), ?_⟩
    exact key.2 _ _ (tendsto_measure_quadrant U x y a' b') fun i => measureReal_mono sub
  refine le_antisymm ?_ ?_
  · have lim := valued_complete_lattice.val_antitone_tendsto_iInf (a := fun n : ℕ => step_bound_ultrafilter_limit_structure_3 U x (a - 1 / (n + 1)) ⊓ step_bound_ultrafilter_limit_structure_3 U y (b - 1 / (n + 1)))
      fun m n hmn => inf_le_inf (step_bound_antitone U x (h_degree_bound_41 a hmn)) (step_bound_antitone U y (h_degree_bound_41 b hmn))
    rw [iInf_inf_eq, ← infimum_sequential_approximation (step_bound_antitone U x), ← infimum_sequential_approximation (step_bound_antitone U y)] at lim
    exact ge_of_tendsto' lim fun n => (step (sub_lt_self a (pos n)) (sub_lt_self b (pos n))).2
  · have lim := tendsto_measure_iInter_atTop (μ := γ)
      (s := fun n : ℕ => Ici (a - 1 / ((n : ℝ) + 1)) ×ˢ Ici (b - 1 / ((n : ℝ) + 1)))
      (fun n => (measurableSet_Ici.prod measurableSet_Ici).nullMeasurableSet)
      (fun m n hmn => prod_mono (Ici_subset_Ici.2 (h_degree_bound_41 a hmn)) (Ici_subset_Ici.2 (h_degree_bound_41 b hmn))) ⟨0, measure_ne_top _ _⟩
    have meet : ∀ c : ℝ, ⋂ n : ℕ, Ici (c - 1 / ((n : ℝ) + 1)) = Ici c := fun c =>
      (infimum_sequential_approximation (s := fun c : ℝ => Ici c) (fun _ _ => Ici_subset_Ici.2) c).symm.trans <| by
        ext t; simpa using ⟨fun h => le_of_forall_lt_imp_le_of_dense h, fun h b hb => hb.le.trans h⟩
    have both : ⋂ n : ℕ, Ici (a - 1 / ((n : ℝ) + 1)) ×ˢ Ici (b - 1 / ((n : ℝ) + 1)) = Ici a ×ˢ Ici b := by
      simp only [Set.prod_eq, iInter_inter_distrib, ← preimage_iInter, meet]
    rw [both] at lim
    refine ge_of_tendsto' ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp lim) fun n => ?_
    obtain ⟨a', h₁, h₂⟩ := exists_between (sub_lt_self a (pos n))
    obtain ⟨b', h₃, h₄⟩ := exists_between (sub_lt_self b (pos n))
    exact (valued_lattice.val_monotone_modular_lattice_metric_2 (inf_le_inf (continuous_le_step U x h₂) (continuous_le_step U y h₄))).trans (step h₁ h₃).1

include U in
theorem exists_limit_measure_integrable (hx : ultrafilter_approximable 𝒰 x) (hy : ultrafilter_approximable 𝒰 y) : ∃ γ : Measure (ℝ × ℝ), ∃ _ : IsFiniteMeasure γ,
    weak_convergence_of_measures_entropy_decomposition_determinant (fun i => joint_step_measure (x i) (y i)) 𝒰 γ ∧ Integrable (fun p => ‖p‖ ^ 2) γ := by
  obtain ⟨C, hC⟩ := U.bdd
  obtain ⟨A, hA⟩ := hx.integral_converges_to_zero hy 1 one_pos
  have hM : ∀ᶠ i in (𝒰 : Filter I), ∫ p, ‖p‖ ^ 2 ∂joint_step_measure (x i) (y i) ≤ 2 * A ^ 2 * C + 2 := by
    filter_upwards [hC, hA] with i h₁ h₂
    have := norm_sq_integral_bound_by_tail (norm_sq_integrable_wrt_measure_ultrafilter_limit_structure_3_2 (x i) (y i)) A
    rw [coupling_real_univ_eq_total] at this
    nlinarith [sq_nonneg A]
  obtain ⟨γ, fin, hγ⟩ := ultrafilter_limit_measure_exists_entropy_decomposition_determinant_2 𝒰 (fun i => joint_step_measure (x i) (y i)) (fun i => norm_sq_integrable_wrt_measure_ultrafilter_limit_structure_3_2 _ _)
    (hC.mono fun i hi => (coupling_real_univ_eq_total _ _).trans_le hi) hM
  exact ⟨γ, fin, hγ, (hγ.integral_bound_by_range (by fun_prop) (fun p => sq_nonneg _)
    (fun i => norm_sq_integrable_wrt_measure_ultrafilter_limit_structure_3_2 _ _) hM).1⟩

theorem continuous_step_bound_is_cauchy (hx : ultrafilter_approximable 𝒰 x) : step_function_props (continuous_step_bound U x) := by
  obtain ⟨γ, _, hγ, int⟩ := exists_limit_measure_integrable U hx hx
  have hm : Measurable fun p : ℝ × ℝ => min p.1 p.2 := by fun_prop
  refine antitone_measure_continuity (continuous_step_bound_antitone U x) (infimum_idempotent _) (μ := γ.map fun p => min p.1 p.2) (fun a => ?_) ?_ ?_
  · rw [map_measureReal_apply hm measurableSet_Ici, ← inf_idem (continuous_step_bound U x a), ← limit_measure_quadrant_value U hγ]
    congr 1
    ext p
    simp [Prod.le_def]
  · have lim := hγ (fun _ => 1) continuous_const 1 fun _ => abs_one.le
    simp only [integral_const, coupling_real_univ_eq_total, smul_eq_mul, mul_one] at lim
    rw [map_measureReal_apply hm MeasurableSet.univ, preimage_univ]
    exact tendsto_nhds_unique lim U.rank_tendsto_limit
  · refine (integrable_map_measure (by fun_prop) hm.aemeasurable).2 (integrable_with_quadratic_growth_bound int (K := 0) (K' := 2)
      (by fun_prop) fun p => ?_)
    rw [Function.comp_apply, abs_of_nonneg (sq_nonneg _), zero_add]
    refine le_trans ?_ (norm_sum_ineq_nonpos_inner p)
    rcases min_choice p.1 p.2 with h | h <;> rw [h] <;> linarith [sq_nonneg p.1, sq_nonneg p.2]

structure limit_structure (x : ∀ i, step_function_structure_entropy_decomposition_determinant (L i)) (z : step_function_structure_entropy_decomposition_determinant N) : Prop where
  membership_implies_cauchy : ultrafilter_approximable 𝒰 x
  step : ∀ a, z.step a = continuous_step_bound U x a

theorem exists_limit_point (hx : ultrafilter_approximable 𝒰 x) : ∃ z, limit_structure U x z := ⟨.of_le_pow_two _ (continuous_step_bound_is_cauchy U hx), hx, fun _ => rfl⟩

variable {U} {z w : step_function_structure_entropy_decomposition_determinant N}

theorem limit_structure.unique_2 (h : limit_structure U x z) (h' : limit_structure U x w) : z = w :=
  step_function_structure_entropy_decomposition_determinant.ext (funext fun a => (h.step a).trans (h'.step a).symm)

theorem limit_structure.tendsto_integral_filter (hx : limit_structure U x z) (hy : limit_structure U y w) {f : ℝ × ℝ → ℝ} (hf : Continuous f) {C : ℝ}
    (hC : ∀ p, |f p| ≤ C * (1 + p.1 ^ 2 + p.2 ^ 2)) :
    Tendsto (fun i => ∫ p, f p ∂joint_step_measure (x i) (y i)) 𝒰 (𝓝 (∫ p, f p ∂joint_step_measure z w)) := by
  obtain ⟨γ, _, hγ, int⟩ := exists_limit_measure_integrable U hx.membership_implies_cauchy hy.membership_implies_cauchy
  have valuation_compat_3 : 0 ≤ C := by simpa using (abs_nonneg _).trans (hC 0)
  rw [pair_measure_unique z w fun a b => by rw [limit_measure_quadrant_value U hγ, hx.step, hy.step]]
  refine hγ.convergence_of_integrals_under_growth_bound (fun i => norm_sq_integrable_wrt_measure_ultrafilter_limit_structure_3_2 _ _) int (hx.membership_implies_cauchy.integral_converges_to_zero hy.membership_implies_cauchy) hf (K := 2 * C)
    fun p => (hC p).trans ?_
  nlinarith [mul_le_mul_of_nonneg_left (norm_sum_ineq_nonpos_inner p) valuation_compat_3]

end entropy_decomposition_determinant.ultrafilter_limit_structure
