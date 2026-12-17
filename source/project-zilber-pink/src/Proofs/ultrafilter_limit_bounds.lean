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

theorem norm_sq_le_sum_sq (p : ℝ × ℝ) : ‖p‖ ^ 2 ≤ p.1 ^ 2 + p.2 ^ 2 := by
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  rcases max_choice |p.1| |p.2| with h | h <;> rw [h, sq_abs] <;>
    nlinarith [sq_nonneg p.1, sq_nonneg p.2]

theorem sum_sq_le_two_norm_sq (p : ℝ × ℝ) : p.1 ^ 2 + p.2 ^ 2 ≤ 2 * ‖p‖ ^ 2 := by
  have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_fst_le p) 2
  have h2 := pow_le_pow_left₀ (norm_nonneg _) (norm_snd_le p) 2
  rw [Real.norm_eq_abs, sq_abs] at h1 h2
  linarith

theorem norm_sq_integrable_wrt_measure_ultrafilter_limit_structure_3_3 (x y : step_function_structure_entropy_decomposition_determinant L) :
    Integrable (fun p : ℝ × ℝ => ‖p‖ ^ 2) (joint_step_measure x y) := by
  exact ((fst_memLp_two_product_measure x y).integrable_sq.add (snd_memLp_two_product_measure x y).integrable_sq).mono'
    (continuous_norm.pow 2).aestronglyMeasurable
    (ae_of_all _ fun p => by simpa using norm_sq_le_sum_sq p)

theorem integral_cost_bound_by_squared_dists (x y : step_function_structure_entropy_decomposition_determinant L) (A : ℝ≥0) :
    ∫ p, energy_minus_max_def A p ∂joint_step_measure x y ≤ dist x (x.is_rat_trunc A) ^ 2 + dist y (y.is_rat_trunc A) ^ 2 := by
  have key (p : ℝ × ℝ) : energy_minus_max_def (A : ℝ) p ≤ energy_minus_max_def (A : ℝ) p.1 + energy_minus_max_def (A : ℝ) p.2 := by
    rcases max_choice ‖p.1‖ ‖p.2‖ with h | h <;>
      simp only [energy_minus_max_def, Prod.norm_def, h, le_add_iff_nonneg_right, le_add_iff_nonneg_left] <;>
      positivity
  have m1 : Integrable (fun p : ℝ × ℝ => energy_minus_max_def (A : ℝ) p.1) (joint_step_measure x y) :=
    ((joint_measure_fst_marginal_eq x y).symm ▸ truncation_integrable (integrable_sq_norm x) (A : ℝ) :
      Integrable _ _).comp_measurable measurable_fst
  have double_poly_map : Integrable (fun p : ℝ × ℝ => energy_minus_max_def (A : ℝ) p.2) (joint_step_measure x y) :=
    ((product_measure_snd_eq_second x y).symm ▸ truncation_integrable (integrable_sq_norm y) (A : ℝ) :
      Integrable _ _).comp_measurable measurable_snd
  rw [dist_sq_eq_integral_truncation, dist_sq_eq_integral_truncation, ← joint_measure_fst_marginal_eq x y, ← product_measure_snd_eq_second x y,
    integral_map measurable_fst.aemeasurable (truncation_continuous _).aestronglyMeasurable,
    integral_map measurable_snd.aemeasurable (truncation_continuous _).aestronglyMeasurable,
    ← integral_add m1 double_poly_map]
  exact integral_mono (truncation_integrable (norm_sq_integrable_wrt_measure_ultrafilter_limit_structure_3_3 x y) _) (m1.add double_poly_map) key
end One

variable {I : Type} {𝒰 : Ultrafilter I} {L : I → Type u} [∀ i, valued_complete_lattice (L i)] {N : Type u} [valued_complete_lattice N]
  (U : valued_complete_lattice.ultraproduct_module_structure_matroid_filtration_valuation 𝒰 L N) {x y : ∀ i, step_function_structure_entropy_decomposition_determinant (L i)}

theorem ultrafilter_approximable.exists_A_small_integral_along_filter (hx : ultrafilter_approximable 𝒰 x) (hy : ultrafilter_approximable 𝒰 y) (ε : ℝ) (hε : 0 < ε) :
    ∃ A, ∀ᶠ i in (𝒰 : Filter I), ∫ p, energy_minus_max_def A p ∂joint_step_measure (x i) (y i) ≤ ε := by
  obtain ⟨A, hA⟩ := hx.pair_height_add hy (Real.sqrt_pos.2 (half_pos hε))
  refine ⟨A, hA.mono fun i ⟨h1, h2⟩ => (integral_cost_bound_by_squared_dists _ _ A).trans ?_⟩
  calc _ ≤ √(ε / 2) ^ 2 + √(ε / 2) ^ 2 := by gcongr
    _ = ε := by rw [Real.sq_sqrt (by positivity)]; ring

def step_bound_ultrafilter_limit_structure_3 (x : ∀ i, step_function_structure_entropy_decomposition_determinant (L i)) (a : ℝ) : N := U.cls fun i => (x i).step a

def continuous_step_bound (x : ∀ i, step_function_structure_entropy_decomposition_determinant (L i)) (a : ℝ) : N := ⨅ b ∈ Iio a, step_bound_ultrafilter_limit_structure_3 U x b

theorem is_antitone_ultrafilter_limit_structure_3_2 (x : ∀ i, step_function_structure_entropy_decomposition_determinant (L i)) : Antitone (step_bound_ultrafilter_limit_structure_3 U x) := fun _ _ h =>
  OrderHomClass.mono U.cls fun i => (x i).anti h

theorem is_antitone_ultrafilter_limit_structure_3_3 (x : ∀ i, step_function_structure_entropy_decomposition_determinant (L i)) : Antitone (continuous_step_bound U x) := fun _ _ h =>
  biInf_mono fun _ hb => lt_of_lt_of_le hb h

theorem le_when_reversed (x : ∀ i, step_function_structure_entropy_decomposition_determinant (L i)) {a b : ℝ} (h : b < a) :
    continuous_step_bound U x a ≤ step_bound_ultrafilter_limit_structure_3 U x b :=
  biInf_le _ h

theorem tendsto_measure_Ici_product (x y : ∀ i, step_function_structure_entropy_decomposition_determinant (L i)) (a b : ℝ) :
    Tendsto (fun i => (joint_step_measure (x i) (y i)).real (Ici a ×ˢ Ici b)) 𝒰
      (𝓝 (val (step_bound_ultrafilter_limit_structure_3 U x a ⊓ step_bound_ultrafilter_limit_structure_3 U y b))) := by
  have e : U.cls (fun i => (x i).step a ⊓ (y i).step b) = step_bound_ultrafilter_limit_structure_3 U x a ⊓ step_bound_ultrafilter_limit_structure_3 U y b :=
    map_inf U.cls (fun i => (x i).step a) fun i => (y i).step b
  simpa only [joint_cdf_quadrant_formula, e] using U.tendsto_val_of_rep fun i => (x i).step a ⊓ (y i).step b

omit [∀ i, valued_complete_lattice (L i)] in
private theorem intersection_of_shifting_Ici_products (a b : ℝ) :
    ⋂ n : ℕ, Ici (a - 1 / ((n : ℝ) + 1)) ×ˢ Ici (b - 1 / ((n : ℝ) + 1)) = Ici a ×ˢ Ici b := by
  ext p
  simp only [mem_iInter, mem_prod, mem_Ici]
  refine ⟨fun h => ⟨?_, ?_⟩, fun h n => ?_⟩
  iterate 2
    refine le_of_forall_pos_lt_add fun ε hε => ?_
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    linarith [(h n).1, (h n).2]
  · have : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := Nat.one_div_pos_of_nat.le
    constructor <;> linarith [h.1, h.2]

theorem limit_measure_Ici_product_equals_val {γ : Measure (ℝ × ℝ)} [IsFiniteMeasure γ]
    (h : weak_convergence_measures (fun i => joint_step_measure (x i) (y i)) 𝒰 γ)
    (a b : ℝ) : γ.real (Ici a ×ˢ Ici b) = val (continuous_step_bound U x a ⊓ continuous_step_bound U y b) := by
  have closed : ∀ c d : ℝ, IsClosed (Ici c ×ˢ Ici d) := fun c d => isClosed_Ici.prod isClosed_Ici
  have open_quadrant : ∀ c d : ℝ, IsOpen (Ioi c ×ˢ Ioi d) := fun c d => isOpen_Ioi.prod isOpen_Ioi
  have sub : ∀ {c d c' d' : ℝ}, c < c' → d < d' → Ici c' ×ˢ Ici d' ⊆ Ioi c ×ˢ Ioi d :=
    fun hc hd => prod_mono (Ici_subset_Ioi.2 hc) (Ici_subset_Ioi.2 hd)
  have sub' : ∀ c d : ℝ, Ioi c ×ˢ Ioi d ⊆ Ici c ×ˢ Ici d :=
    fun _ _ => prod_mono Ioi_subset_Ici_self Ioi_subset_Ici_self
  have up : ∀ c d, c < a → d < b →
      γ.real (Ici a ×ˢ Ici b) ≤ val (step_bound_ultrafilter_limit_structure_3 U x c ⊓ step_bound_ultrafilter_limit_structure_3 U y d) :=
    fun c d hc hd => (h.tendsto_measure_closed_open_bounds (closed a b) (open_quadrant c d) (sub hc hd)).2 _ _
      (tendsto_measure_Ici_product U x y c d) fun _ => measureReal_mono (sub' c d)
  have lo : ∀ c d, c < a → d < b →
      val (continuous_step_bound U x a ⊓ continuous_step_bound U y b) ≤ γ.real (Ici c ×ˢ Ici d) := fun c d hc hd => by
    obtain ⟨⟨c', h1, h2⟩, ⟨d', h3, h4⟩⟩ := And.intro (exists_between hc) (exists_between hd)
    exact (val_monotone_orthogonal_pair_lattice_steps_3 (inf_le_inf (le_when_reversed U x h2) (le_when_reversed U y h4))).trans
      (((h.tendsto_measure_closed_open_bounds (closed _ _) (open_quadrant c d) (sub h1 h3)).1 _
        (tendsto_measure_Ici_product U x y _ _)).trans (measureReal_mono (sub' c d)))
  have anti : Antitone fun n : ℕ =>
      step_bound_ultrafilter_limit_structure_3 U x (a - 1 / ((n : ℝ) + 1)) ⊓ step_bound_ultrafilter_limit_structure_3 U y (b - 1 / ((n : ℝ) + 1)) := fun m n hmn =>
    inf_le_inf (is_antitone_ultrafilter_limit_structure_3_2 U x (by gcongr)) (is_antitone_ultrafilter_limit_structure_3_2 U y (by gcongr))
  have e : (⨅ n : ℕ, step_bound_ultrafilter_limit_structure_3 U x (a - 1 / ((n : ℝ) + 1)) ⊓ step_bound_ultrafilter_limit_structure_3 U y (b - 1 / ((n : ℝ) + 1))) =
      continuous_step_bound U x a ⊓ continuous_step_bound U y b := by
    simp only [continuous_step_bound, infimum_over_Iio_via_sequential_approximation (is_antitone_ultrafilter_limit_structure_3_2 U _), iInf_inf_eq]
  refine le_antisymm ?_ ?_
  · exact ge_of_tendsto' (e ▸ valued_complete_lattice.antitone_val_tendsto_iInf anti) fun n =>
      up _ _ (sub_lt_self _ Nat.one_div_pos_of_nat) (sub_lt_self _ Nat.one_div_pos_of_nat)
  · have hm : Antitone fun n : ℕ => Ici (a - 1 / ((n : ℝ) + 1)) ×ˢ Ici (b - 1 / ((n : ℝ) + 1)) :=
      fun m n hmn => by dsimp only; gcongr
    have t := tendsto_measure_iInter_atTop (μ := γ)
      (fun n => ((closed _ _).measurableSet).nullMeasurableSet) hm ⟨0, measure_ne_top _ _⟩
    exact ge_of_tendsto'
      ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp (intersection_of_shifting_Ici_products a b ▸ t))
      fun n => lo _ _ (sub_lt_self _ Nat.one_div_pos_of_nat) (sub_lt_self _ Nat.one_div_pos_of_nat)

include U in
theorem exists_limit_measure_with_integrable_norm_sq (hx : ultrafilter_approximable 𝒰 x) (hy : ultrafilter_approximable 𝒰 y) : ∃ γ : Measure (ℝ × ℝ), ∃ _ : IsFiniteMeasure γ,
    weak_convergence_measures (fun i => joint_step_measure (x i) (y i)) 𝒰 γ ∧ Integrable (fun p => ‖p‖ ^ 2) γ := by
  obtain ⟨C, hC⟩ := U.bdd
  obtain ⟨A, hA⟩ := ultrafilter_approximable.exists_A_small_integral_along_filter hx hy 1 one_pos
  have hM : ∀ᶠ i in (𝒰 : Filter I), ∫ p, ‖p‖ ^ 2 ∂joint_step_measure (x i) (y i) ≤ 2 * A ^ 2 * C + 2 * 1 := by
    filter_upwards [hC, hA] with i h_coeff_bound_12 coeff_is_algebraic
    refine (norm_sq_bound_via_truncation (norm_sq_integrable_wrt_measure_ultrafilter_limit_structure_3_3 _ _) A).trans ?_
    rw [product_measure_real_univ_eq_base]
    gcongr
  obtain ⟨γ, hγ, hw⟩ := ultrafilter_limit_measure_exists_entropy_decomposition_determinant_3 𝒰 (fun i => joint_step_measure (x i) (y i))
    (fun i => norm_sq_integrable_wrt_measure_ultrafilter_limit_structure_3_3 _ _) (hC.mono fun i h => (product_measure_real_univ_eq_base _ _).trans_le h) hM
  exact ⟨γ, hγ, hw, (hw.integral_bound_by_relation (continuous_norm.pow 2) (fun _ => sq_nonneg _)
    (fun i => norm_sq_integrable_wrt_measure_ultrafilter_limit_structure_3_3 _ _) hM).1⟩

theorem satisfies_property_ultrafilter_limit_structure_3 (hx : ultrafilter_approximable 𝒰 x) : step_function_props (continuous_step_bound U x) := by
  obtain ⟨γ, hγ, hw, hint⟩ := exists_limit_measure_with_integrable_norm_sq U hx hx
  have top_val_eq : γ.real univ = lift_sum_formula N := by
    have h1 := hw (fun _ => 1) continuous_const 1 fun _ => by simp
    simp only [integral_const, smul_eq_mul, mul_one] at h1
    exact tendsto_nhds_unique h1 (U.ultraproduct_tendsto.congr fun _ => (product_measure_real_univ_eq_base _ _).symm)
  have hm := (continuous_fst.min continuous_snd).measurable (α := ℝ × ℝ)
  refine antitone_val_converges (μ := γ.map fun p => min p.1 p.2) (is_antitone_ultrafilter_limit_structure_3_3 U x)
    (fun a => infimum_Iio_idempotent (step_bound_ultrafilter_limit_structure_3 U x) a) (fun a => ?_) ?_ ?_
  · rw [map_measureReal_apply hm measurableSet_Ici, ← inf_idem (continuous_step_bound U x a),
      ← limit_measure_Ici_product_equals_val U hw]
    congr 1
    ext p
    simp [Prod.le_def]
  · rw [map_measureReal_apply hm MeasurableSet.univ, preimage_univ, top_val_eq]
  · refine (integrable_map_measure (continuous_pow 2).aestronglyMeasurable hm.aemeasurable).2
      (hint.mono' ((continuous_fst.min continuous_snd).pow 2).aestronglyMeasurable
      (ae_of_all _ fun p => ?_))
    simpa [Real.norm_eq_abs, Prod.norm_def] using
      pow_le_pow_left₀ (abs_nonneg _) (abs_min_le_max_abs_abs (a := p.1) (b := p.2)) 2

structure limit_structure (x : ∀ i, step_function_structure_entropy_decomposition_determinant (L i)) (z : step_function_structure_entropy_decomposition_determinant N) : Prop where
  scaled_sequence_is_cauchy : ultrafilter_approximable 𝒰 x
  step : ∀ a, z.step a = continuous_step_bound U x a

theorem convergent_has_limit (hx : ultrafilter_approximable 𝒰 x) : ∃ z, limit_structure U x z :=
  ⟨step_function_structure_entropy_decomposition_determinant.of_exists_and_bound (continuous_step_bound U x) (satisfies_property_ultrafilter_limit_structure_3 U hx), hx, fun _ => rfl⟩

variable {U} {z w : step_function_structure_entropy_decomposition_determinant N}

theorem limit_structure.lift_ae_eq_implies_eq (h : limit_structure U x z) (h' : limit_structure U x w) : z = w :=
  step_function_structure_entropy_decomposition_determinant.ext (funext fun a => (h.step a).trans (h'.step a).symm)

theorem limit_structure.tendsto_integral_under_convergence (hx : limit_structure U x z) (hy : limit_structure U y w) {f : ℝ × ℝ → ℝ} (hf : Continuous f)
    {C : ℝ}
    (hC : ∀ p, |f p| ≤ C * (1 + p.1 ^ 2 + p.2 ^ 2)) :
    Tendsto (fun i => ∫ p, f p ∂joint_step_measure (x i) (y i)) 𝒰 (𝓝 (∫ p, f p ∂joint_step_measure z w)) := by
  obtain ⟨γ, hγ, hw, hint⟩ := exists_limit_measure_with_integrable_norm_sq U hx.scaled_sequence_is_cauchy hy.scaled_sequence_is_cauchy
  have e : joint_step_measure z w = γ := joint_measure_uniqueness z w fun a b => by
    rw [limit_measure_Ici_product_equals_val U hw, hx.step, hy.step]
  have valuation_compat_2 : 0 ≤ C := by simpa using (abs_nonneg _).trans (hC 0)
  have hK : ∀ p, |f p| ≤ 2 * C * (1 + ‖p‖ ^ 2) := fun p => by
    nlinarith [hC p, mul_le_mul_of_nonneg_left (sum_sq_le_two_norm_sq p) valuation_compat_2]
  rw [e]
  exact hw.tendsto_integral_continuous_growth (fun _ => norm_sq_integrable_wrt_measure_ultrafilter_limit_structure_3_3 _ _) hint
    (fun ε hε => ultrafilter_approximable.exists_A_small_integral_along_filter hx.scaled_sequence_is_cauchy hy.scaled_sequence_is_cauchy ε hε) hf hK

end entropy_decomposition_determinant.ultrafilter_limit_structure
