module

public import Proofs.coprime_fixed_points

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace entropy_decomposition_determinant.measure_minkowski_constructions.shifted_lattice_and_kernel_approximation
open log_growth_and_coprime_approximation
variable {R : ultrafilter_growth_data} {σ : Type} [Fintype σ]

theorem move_continuity (W : cone_framework R) {Z : σ → indexed_integer_family_abbrev} (h : cone_framework.compatible_family_truncated_gauge_approximation R Z) :
    ∃ C : ℝ, ∀ a a' : σ × Fin R.n → ℝ≥0, (∀ p, |(a p : ℝ) - a' p| ≤ 1) →
      dist (W.K Z a) (W.K Z a') ≤ C := by
  refine ⟨1 + ∑ α : σ, ∑ j : Fin R.n, ∑ j' : Fin R.n, ((min (j : ℕ) j' + 1) * W.κ : ℝ),
    fun a a' ha => ?_⟩
  nlinarith [sq_nonneg (dist (W.K Z a) (W.K Z a') - 1), (W.kernel_distance_formula h a a').trans_le
    (Finset.sum_le_sum fun α _ => Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun j' _ =>
      mul_le_of_le_one_left (mul_nonneg (by positivity) W.kappa_pos_2.le)
        (by nlinarith [abs_le.1 (ha (α, j)), abs_le.1 (ha (α, j'))]))]

omit [Fintype σ] in
theorem floor_scaling_approx_error (o : σ → Fin R.n) (t : σ → ℝ≥0) (r : ℕ) (p : σ × Fin R.n) :
    |(indicator_offset_lift o (fun α => (⌊(r : ℝ) * t α⌋₊ : ℝ≥0)) p : ℝ) - ((r : ℝ≥0) • indicator_offset_lift o t) p| ≤ 1 := by
  simp only [indicator_offset_lift, character_existence_on_fiber, Pi.smul_apply, smul_eq_mul]
  split_ifs
  · push_cast
    have := Nat.lt_floor_add_one ((r : ℝ) * t p.1)
    have := Nat.floor_le (by positivity : (0 : ℝ) ≤ r * t p.1)
    rw [abs_le]; constructor <;> linarith
  · simp

theorem exists_small_tail_bound (W : cone_framework R) {Z : σ → indexed_integer_family_abbrev} {z} (h : R.indexed_family_independence Z z) (o : σ → Fin R.n)
    {t : σ → ℝ≥0} (ht : ∀ α, 0 < t α) {e : ℝ} (he : 0 < e) :
    ∃ (r : ℕ) (k : σ → ℕ), 0 < r ∧ (∀ α, 0 < k α ∧ (k α : ℝ) ≤ r * t α) ∧
      filter_structure_shift_lift_convexity W Z z k (indicator_offset_lift o fun α => k α) (e * r) ∧
      dist (W.K Z (indicator_offset_lift o fun α => k α)) ((r : ℝ≥0) • W.K Z (indicator_offset_lift o t)) ≤ e * r := by
  have hF := cone_framework.compatible_family_truncated_gauge_approximation.locally_orthogonal_of_pointwise h
  obtain ⟨C, hC⟩ := move_continuity W hF
  have hN := tendsto_natCast_atTop_atTop (R := ℝ)
  have ev : ∀ᶠ r : ℕ in atTop, (∀ α, 1 ≤ (r : ℝ) * t α) ∧ C ≤ e * r ∧ 0 < r := by
    refine (eventually_all.2 fun α => (hN.eventually_ge_atTop (1 / t α)).mono fun r hr => ?_).and
      (((hN.eventually_ge_atTop (C / e)).mono fun r hr => ?_).and (eventually_gt_atTop 0))
    · rwa [div_le_iff₀ (NNReal.coe_pos.2 (ht α))] at hr
    · rw [div_le_iff₀ he] at hr; linarith
  obtain ⟨r, hr, hr1, norm_inv_two_real_le_one, hr0⟩ := ((W.dist_bound_eventually_indexed_family_kernel (σ := σ) _ he).and ev).exists
  have hk : ∀ α, (⌊(r : ℝ) * t α⌋₊ : ℝ) ≤ r * t α := fun α => Nat.floor_le (by positivity)
  refine ⟨r, fun α => ⌊(r : ℝ) * t α⌋₊, hr0, fun α => ⟨Nat.floor_pos.2 (hr1 α), hk α⟩,
    fun P Z₂ hP hG hc => hr o _ (fun α => (hk α).trans (by
      gcongr; exact Finset.single_le_sum (fun β _ => (t β).2) (Finset.mem_univ α))) hP hG
      (shifted_sequence_hyperfilter_limit_structure z) h hc, ?_⟩
  rw [← W.kernel_smul hF]
  exact (hC _ _ (floor_scaling_approx_error o t r)).trans norm_inv_two_real_le_one

theorem tower_cover_bound {a b c : ℕ → ℕ} (W : main_structure_measure_minkowski_constructions R a b c) {Z : σ → indexed_integer_family_abbrev} {z} (h : R.indexed_family_independence Z z)
    (o : σ → Fin R.n) {t : σ → ℝ≥0} (ht : ∀ α, 0 < t α ∧ t α ≤ R.weight_function_sieve_bilinear_intersection_axioms (z α)) {e v : ℝ} (he : 0 < e)
    (boolean_component_weight : 0 < v) :
    ∃ τ : W.tocone_framework.geometric_data, τ.m * v ≤ 1 ∧ τ.𝔞 = v * (p_adic_norm_formula (W.K Z (indicator_offset_lift o t)) + 2 * e) ∧
      ∀ x, fin_sum_inclusion x (W.K Z (indicator_offset_lift o t)) - (v * p_adic_norm_formula (W.K Z (indicator_offset_lift o t)) + 2 * e) * p_adic_norm_formula x ≤ τ.power_param x := by
  set ω := W.K Z (indicator_offset_lift o t)
  obtain ⟨r, k, hr0, hk, st, hd⟩ := exists_small_tail_bound W.tocone_framework h o (fun α => (ht α).1) he
  set m := ⌈1 / v - 1⌉₊
  have h1 : 1 - v ≤ m * v := by
    have := Nat.le_ceil (1 / v - 1); rw [sub_le_iff_le_add, div_le_iff₀ boolean_component_weight] at this; nlinarith
  have h2 : (m : ℝ) * v < 1 := by
    rcases le_or_gt (1 / v - 1) 0 with h0 | h0
    · simp [m, Nat.ceil_eq_zero.2 h0]
    · have := Nat.ceil_lt_add_one h0.le; rwa [sub_add_cancel, lt_div_iff₀ boolean_component_weight] at this
  have hr : (0 : ℝ) < r := Nat.cast_pos.2 hr0
  set w := v / r
  have hw : 0 < w := div_pos boolean_component_weight hr
  have hwr : w * r = v := div_mul_cancel₀ _ hr.ne'
  obtain ⟨u, pt, intertwining_structured_decomposition_partition_3, hcop, hsq, hfix, box_extension_bound⟩ :=
    exists_small_generators W h st (fun α => (hk α).1) m hw fun α =>
    calc (m : ℝ) * (k α * w) ≤ m * (r * t α * w) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hk α).2 hw.le) m.cast_nonneg
      _ = t α * (m * v) := by linear_combination (m * t α : ℝ) * hwr
      _ < t α * 1 := mul_lt_mul_of_pos_left h2 (NNReal.coe_pos.2 (ht α).1)
      _ ≤ _ := by rw [mul_one]; exact (ht α).2
  have Z_satisfies_relation : ∀ β, dist (pt β) (W.ν _ ((r : ℝ≥0) • ω)) ≤ e * r + e * r := fun β =>
    (dist_triangle _ _ _).trans (add_le_add (box_extension_bound β) ((W.lipschitz_2 _ _ _ (intertwining_structured_decomposition_partition_3 β).1).trans hd))
  refine ⟨⟨m, u, pt, fun β => (intertwining_structured_decomposition_partition_3 β).1, fun β β' kernel_nonzero => ?_, hsq, hfix, v * (p_adic_norm_formula ω + 2 * e),
    fun β => ?_⟩, h2.le, rfl, fun x => ?_⟩
  · simp only [transcendental_witness.places_are_coprime]; exact Eventually.of_forall fun i => hcop i kernel_nonzero
  · rw [(intertwining_structured_decomposition_partition_3 β).2]
    have hb := triangle_inequality_distance_bound_log_growth_and_coprime_approximation W.tocone_framework (intertwining_structured_decomposition_partition_3 β).1 ω (r : ℝ≥0) (Z_satisfies_relation β)
    push_cast at hb
    linear_combination mul_le_mul_of_nonneg_left hb hw.le + (p_adic_norm_formula ω + 2 * e) * hwr
  have hb : ∀ β, w * (r * fin_sum_inclusion x ω - p_adic_norm_formula x * (e * r + e * r)) ≤
      (transcendental_witness.fin (u β)).depth R * W.eval_right_branch _ x (pt β) := fun β => by
    rw [(intertwining_structured_decomposition_partition_3 β).2]
    have := lower_bound_weighted_distance W.tocone_framework (intertwining_structured_decomposition_partition_3 β).1 x ω (r : ℝ≥0) (Z_satisfies_relation β)
    push_cast at this
    exact mul_le_mul_of_nonneg_left this hw.le
  refine le_trans ?_ (Finset.sum_le_sum fun β _ => hb β)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hI := (le_abs_self _).trans (normed_lattice_class.inner_le_norm_mul_norm_normed_cone_structure_3 x ω)
  have h0 : 0 ≤ p_adic_norm_formula x := dist_nonneg
  have h3 : (0 : ℝ) ≤ 1 - m * v := by linarith
  linear_combination mul_le_mul_of_nonneg_left hI h3 + mul_le_mul_of_nonneg_right
    (by linarith : 1 - m * v ≤ v) (mul_nonneg h0 (dist_nonneg : 0 ≤ p_adic_norm_formula ω)) +
    mul_nonneg h3 (mul_nonneg (mul_nonneg zero_le_two he.le) h0) -
    (m * (fin_sum_inclusion x ω - 2 * e * p_adic_norm_formula x)) * hwr

theorem small_positive_scalar_existence (M A : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ v : ℝ, 0 < v ∧ v * M ≤ ε ∧ A * v ^ (1 / 4 : ℝ) ≤ ε := by
  have h := (((continuous_id.mul continuous_const : Continuous fun v : ℝ => v * M).tendsto' 0 0
    (zero_mul M)).eventually (ge_mem_nhds hε)).and
    (((continuous_const.mul (Real.continuous_rpow_const (by norm_num)) :
      Continuous fun v : ℝ => A * v ^ (1 / 4 : ℝ)).tendsto' 0 0 (by norm_num)).eventually
        (ge_mem_nhds hε))
  obtain ⟨v, ⟨h1, h2⟩, boolean_component_weight⟩ := ((h.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : Set.Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
  exact ⟨v, boolean_component_weight, h1, h2⟩

theorem power_interpolation_inequality {m v : ℝ} (hm : 0 ≤ m) (boolean_component_weight : 0 < v) (h : m * v ≤ 1) :
    m ^ (3 / 4 : ℝ) * v ≤ v ^ (1 / 4 : ℝ) := by
  calc m ^ (3 / 4 : ℝ) * v = (m * v) ^ (3 / 4 : ℝ) * v ^ (1 / 4 : ℝ) := by
        rw [Real.mul_rpow hm boolean_component_weight.le, mul_assoc, ← Real.rpow_add boolean_component_weight]; norm_num
    _ ≤ _ := mul_le_of_le_one_left (by positivity)
      (Real.rpow_le_one (by positivity) h (by norm_num))

end entropy_decomposition_determinant.measure_minkowski_constructions.shifted_lattice_and_kernel_approximation
