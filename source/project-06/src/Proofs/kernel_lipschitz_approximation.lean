module

public import Proofs.shifted_lattice_fixed_points

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace entropy_decomposition_determinant.measure_minkowski_constructions.shifted_lattice_and_kernel_approximation
open log_growth_and_coprime_approximation
variable {R : ultrafilter_growth_data} {σ : Type} [Fintype σ]

theorem kernel_lipschitz (W : cone_framework R) {Z : σ → indexed_integer_family_abbrev} (h : cone_framework.good_tuple_structure_truncated_gauge_approximation R Z) :
    ∃ C : ℝ, ∀ a a' : σ × Fin R.n → ℝ≥0, (∀ p, |(a p : ℝ) - a' p| ≤ 1) → dist (W.K Z a) (W.K Z a') ≤ C := by
  refine ⟨√(∑ _α : σ, ∑ j : Fin R.n, ∑ j' : Fin R.n, (min (j : ℕ) j' + 1) * W.κ), fun a a' ha => ?_⟩
  refine Real.le_sqrt_of_sq_le ?_
  rw [W.K_distance_formula h]
  refine Finset.sum_le_sum fun α _ => Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun j' _ => ?_
  refine mul_le_of_le_one_left (mul_nonneg (by positivity) W.kappa_pos_2.le) ((le_abs_self _).trans ?_)
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (ha _)).trans (ha _)

omit [Fintype σ] in
theorem floor_scaling_approximation (o : σ → Fin R.n) (t : σ → ℝ≥0) (r : ℕ) (p : σ × Fin R.n) :
    |(lifted_indicator o (fun α => (⌊(r : ℝ) * t α⌋₊ : ℝ≥0)) p : ℝ) - ((r : ℝ≥0) • lifted_indicator o t) p| ≤ 1 := by
  simp only [lifted_indicator, transformed_vector_eisenstein_series_modular_forms, Pi.smul_apply, smul_eq_mul]
  split_ifs
  · push_cast
    have h₁ := Nat.floor_le (show (0 : ℝ) ≤ r * t p.1 by positivity)
    have h₂ := Nat.lt_floor_add_one ((r : ℝ) * t p.1)
    exact abs_le.2 ⟨by linarith, by linarith⟩
  · simp

theorem exists_small_positive_r (W : cone_framework R) {Z : σ → indexed_integer_family_abbrev} {z} (h : R.indexed_family_independence Z z) (o : σ → Fin R.n) {t : σ → ℝ≥0}
    (ht : ∀ α, 0 < t α) {e : ℝ} (he : 0 < e) :
    ∃ (r : ℕ) (k : σ → ℕ), 0 < r ∧ (∀ α, 0 < k α ∧ (k α : ℝ) ≤ r * t α) ∧
      filter_structure_shift_lift_convexity W Z z k (lifted_indicator o fun α => k α) (e * r) ∧
      dist (W.K Z (lifted_indicator o fun α => k α)) ((r : ℝ≥0) • W.K Z (lifted_indicator o t)) ≤ e * r := by
  have flat_case_split := cone_framework.good_tuple_structure_truncated_gauge_approximation.is_good_family_intro h
  obtain ⟨C, hC⟩ := kernel_lipschitz W flat_case_split
  have sigma_tendsto_at_top : ∀ {s : ℝ}, 0 < s → ∀ c : ℝ, ∀ᶠ r : ℕ in atTop, c ≤ r * s := fun hs c =>
    (tendsto_natCast_atTop_atTop.atTop_mul_const hs).eventually_ge_atTop c
  obtain ⟨r, hr, one, tail_span, step⟩ := ((eventually_gt_atTop 0).and ((eventually_all.2 fun α =>
    sigma_tendsto_at_top (NNReal.coe_pos.2 (ht α)) 1).and ((sigma_tendsto_at_top he C).and (W.distance_bound_for_approximants_indexed_family_kernel (σ := σ) (∑ α, t α) he)))).exists
  have hk : ∀ α, (⌊(r : ℝ) * t α⌋₊ : ℝ) ≤ r * t α := fun α => Nat.floor_le (by positivity)
  refine ⟨r, fun α => ⌊(r : ℝ) * t α⌋₊, hr, fun α => ⟨Nat.floor_pos.2 (one α), hk α⟩,
    fun P Z₂ hP hg h₂ hc => step o _ (fun α => (hk α).trans ?_) hP hg (log_shifted_set_membership z) h h₂ hc, ?_⟩
  · exact mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (f := fun α => (t α : ℝ)) (fun α _ => (t α).coe_nonneg) (Finset.mem_univ α))
      r.cast_nonneg
  · rw [← W.K_smul flat_case_split, mul_comm e]
    exact (hC _ _ (floor_scaling_approximation o t r)).trans tail_span

theorem dual_element_existence {a b c : ℕ → ℕ} (W : main_structure_measure_minkowski_constructions R a b c) {Z : σ → indexed_integer_family_abbrev} {z} (h : R.indexed_family_independence Z z)
    (o : σ → Fin R.n) {t : σ → ℝ≥0} (ht : ∀ α, 0 < t α ∧ t α ≤ R.weight_function_sieve_bilinear_intersection_axioms (z α)) {e v : ℝ} (he : 0 < e) (boolean_component_weight : 0 < v) :
    ∃ τ : W.tocone_framework.geometric_data, τ.m * v ≤ 1 ∧ τ.𝔞 = v * (poly_resultant (W.K Z (lifted_indicator o t)) + 2 * e) ∧
      ∀ x, inner_product_form x (W.K Z (lifted_indicator o t)) - (v * poly_resultant (W.K Z (lifted_indicator o t)) + 2 * e) * poly_resultant x ≤ τ.power_param x := by
  set ω := W.K Z (lifted_indicator o t)
  obtain ⟨r, k, hr, hk, st, close⟩ := exists_small_positive_r W.tocone_framework h o (fun α => (ht α).1) he
  obtain ⟨m, hm, hm'⟩ := floor_multiple_existence one_pos boolean_component_weight
  have hr' : (0 : ℝ) < r := Nat.cast_pos.2 hr
  have error_bound_expression_approximation_error_bounds_3_3 : ∀ α, m * (k α * (v / r)) < R.weight_function_sieve_bilinear_intersection_axioms (z α) := fun α => by
    have hα : (0 : ℝ) < t α := (ht α).1
    calc m * (k α * (v / r)) ≤ m * (r * t α * (v / r)) := by gcongr; exact (hk α).2
      _ = m * v * t α := by field_simp
      _ < 1 * t α := by gcongr
      _ ≤ R.weight_function_sieve_bilinear_intersection_axioms (z α) := (one_mul _).trans_le (ht α).2
  obtain ⟨u, pt, ok, frobenius_composition, nonsingular_derivative_elliptic, fixed, of_target⟩ := squarefree_coprime_fixed_points_existence W h st (fun α => (hk α).1) m (div_pos boolean_component_weight hr') error_bound_expression_approximation_error_bounds_3_3
  have valuation_inequality_via_constant_substitution : ∀ β, dist (pt β) (W.ν _ ((r : ℝ≥0) • ω)) ≤ r * (2 * e) := fun β => by
    have := (dist_triangle _ _ _).trans (add_le_add (of_target β) ((W.lipschitz_2 _ _ _ (ok β).1).trans close))
    linarith
  have depth_dist_bound : ∀ β, (place_type_measure_minkowski_constructions.fin (u β)).depth R * dist (pt β) (W.ν _ 0) ≤ v * (poly_resultant ω + 2 * e) := fun β => by
    have h₁ := triangle_inequality_distance_to_origin W.tocone_framework (ok β).1 _ _ (valuation_inequality_via_constant_substitution β)
    rw [(ok β).2, div_mul_eq_mul_div, div_le_iff₀ hr', mul_assoc]
    refine mul_le_mul_of_nonneg_left (h₁.trans_eq ?_) boolean_component_weight.le
    rw [NNReal.coe_natCast, ← mul_add, mul_comm]
  refine ⟨⟨m, u, pt, fun β => (ok β).1, fun β β' h => Eventually.of_forall fun i => frobenius_composition i h, nonsingular_derivative_elliptic, fixed, _, depth_dist_bound⟩,
    hm.le, rfl, fun x => ?_⟩
  have one : ∀ β, v * (inner_product_form x ω - 2 * e * poly_resultant x) ≤ (place_type_measure_minkowski_constructions.fin (u β)).depth R * W.eval_right_branch _ x (pt β) := fun β => by
    rw [(ok β).2]
    refine le_trans (le_of_eq ?_)
      (mul_le_mul_of_nonneg_left (lower_bound_weighted_height W.tocone_framework (ok β).1 x _ _ (valuation_inequality_via_constant_substitution β)) (div_pos boolean_component_weight hr').le)
    rw [NNReal.coe_natCast]
    field_simp
  have total := Finset.sum_le_sum fun β (_ : β ∈ Finset.univ) => one β
  rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← mul_assoc, mul_sub] at total
  refine le_trans ?_ total
  have round : (1 - m * v) * inner_product_form x ω ≤ v * (poly_resultant x * poly_resultant ω) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul (abs_le.2 ⟨by linarith, by linarith⟩) (normed_lattice_class.inner_le_norm_mul_norm_normed_cone_structure_2 x ω) (abs_nonneg _) boolean_component_weight.le
  have tail : m * v * (2 * e * poly_resultant x) ≤ 2 * e * poly_resultant x :=
    mul_le_of_le_one_left (mul_nonneg (by positivity) dist_nonneg) hm.le
  linarith

theorem exists_small_positive_v_measure_minkowski_constructions (M A : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ v : ℝ, 0 < v ∧ v * M ≤ ε ∧ A * v ^ (1 / 4 : ℝ) ≤ ε := by
  have h₁ : Tendsto (fun v : ℝ => v * M) (𝓝 0) (𝓝 0) :=
    (by fun_prop : Continuous fun v : ℝ => v * M).tendsto' 0 0 (by simp)
  have h₂ : Tendsto (fun v : ℝ => A * v ^ (1 / 4 : ℝ)) (𝓝 0) (𝓝 0) :=
    (by fun_prop (disch := norm_num) : Continuous fun v : ℝ => A * v ^ (1 / 4 : ℝ)).tendsto' 0 0 (by simp)
  have h := ((h₁.eventually_le_const hε).and (h₂.eventually_le_const hε)).filter_mono
    (nhdsWithin_le_nhds (s := Set.Ioi 0))
  exact (eventually_mem_nhdsWithin.and h).exists

theorem power_inequality_m_v {m v : ℝ} (hm : 0 ≤ m) (boolean_component_weight : 0 < v) (h : m * v ≤ 1) : m ^ (3 / 4 : ℝ) * v ≤ v ^ (1 / 4 : ℝ) := by
  have split : v = v ^ (3 / 4 : ℝ) * v ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_add boolean_component_weight]
    norm_num
  conv_lhs => rw [split, ← mul_assoc, ← Real.mul_rpow hm boolean_component_weight.le]
  exact mul_le_of_le_one_left (by positivity) (Real.rpow_le_one (by positivity) h (by norm_num))

end entropy_decomposition_determinant.measure_minkowski_constructions.shifted_lattice_and_kernel_approximation
