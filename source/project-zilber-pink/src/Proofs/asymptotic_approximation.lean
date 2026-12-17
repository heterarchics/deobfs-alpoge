module

public import Proofs.step_function_components
import Proofs.step_function_lipschitz_2
import Proofs.asymptotic_big_o_bounds

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace entropy_decomposition_determinant.measure_minkowski_constructions.parameter_conditions
open normed_smul_metric_space step_function_structure_entropy_decomposition_determinant mirror_pair_structure
variable {R : ultrafilter_growth_data} {S : mirror_pair_structure R} {x x' z : S.X} {y y' : ℕ → S.A.M.F}

def asymptotic_approximation (S : mirror_pair_structure R) (y : ℕ → S.A.M.F) : Prop := ∀ ε > 0, ∃ c : ℝ≥0, ∀ᶠ i in (R.U : Filter ℕ),
  ∃ v : S.A.M.F, v.bounded_support_step (c * S.lam i) ∧ dist (y i) v ≤ ε * S.lam i

theorem approximation_implies_limit_point (h : S.structure_lt_m y x.1) : asymptotic_approximation S y := by
  intro ε hε
  obtain ⟨x', hx', hd⟩ := Metric.mem_closure_iff.1 x.2.2 ε hε
  obtain ⟨a, y', h', almost_every⟩ := Set.mem_iUnion.1 hx'
  have hlim := (mirror_pair_structure.structure_lt_m.lift_distance_convergence h h').eventually (gt_mem_nhds hd)
  refine ⟨a + 1, ?_⟩
  filter_upwards [hlim, almost_every, asymptotic_bounds_and_scaling.lam_ge_one_parameter_bounds_inequalities S] with i hi hl h1
  refine ⟨y' i, hl.scaled_component_has.mono ?_, ?_⟩
  · have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ a * S.lam i by positivity)
    push_cast
    nlinarith
  · rw [div_lt_iff₀ (by linarith)] at hi
    exact hi.le

theorem endo_factors_through_coeff (h : S.good_sequence_properties y) (ht : asymptotic_approximation S y) : ∃ x : S.X, S.structure_lt_m y x.1 := by
  obtain ⟨c, hc⟩ := ht 1 one_pos
  obtain ⟨x, hx⟩ := mirror_pair_structure.good_sequence_properties.tov_nonempty h ⟨(c : ℝ) + 1, by
    filter_upwards [hc] with i ⟨v, boolean_component_weight, hd⟩
    have e : normed_smul_metric_space.p_adic_norm_formula (y i) ≤ dist (y i) v + normed_smul_metric_space.p_adic_norm_formula v := dist_triangle _ _ _
    have := boolean_component_weight.ball_bounds (by positivity) (asymptotic_bounds_and_scaling.sub_unit_trivial S.A).le
    nlinarith⟩
  refine ⟨(⟨x, mirror_pair_structure.structure_lt_m.to_witness hx fun ε hε => ?_⟩ : S.chain_and_tails_property), hx⟩
  obtain ⟨c, hc⟩ := ht (ε / 2) (by positivity)
  refine ⟨c, ?_⟩
  filter_upwards [hc] with i ⟨v, boolean_component_weight, hd⟩
  have := gaussian_quantile_distance_bound (r := c * (S.lam i : ℝ≥0)) (by push_cast; exact boolean_component_weight) (y i)
  linarith

theorem approximation_uniqueness_step_function_components (h : S.structure_lt_m y x.1) (h' : S.structure_lt_m y x'.1) : x = x' := by
  obtain ⟨-, p, hp⟩ := h
  obtain ⟨-, p', hp'⟩ := h'
  exact Subtype.ext (hp.trans hp'.symm)

theorem scaled_distance_tendsto (h : S.structure_lt_m y x.1) (h' : S.structure_lt_m y' x'.1) (t : ℝ≥0) :
    Tendsto (fun i => dist (y i).is_rat_of (t • (y' i).is_rat_of) / S.lam i) (R.U : Filter ℕ)
      (𝓝 (dist x (t • x'))) := by
  obtain ⟨z, hz, -, hd, -⟩ := h'.smul t
  have e₀ : Tendsto (fun i => dist (y i) (z i) / S.lam i) (R.U : Filter ℕ)
      (𝓝 (dist x (t • x'))) := h.lift_distance_convergence hz
  have e₃ : Tendsto (fun i => (2 : ℝ) / S.lam i) (R.U : Filter ℕ) (𝓝 0) :=
    asymptotic_bounds_and_scaling.bounded_over_lam_tendsto_zero S (c := 2) (Eventually.of_forall fun _ => by norm_num)
  have e : Tendsto (fun i => (dist (y i) (y i).is_rat_of + t * dist (y' i) (y' i).is_rat_of + 2) / S.lam i)
      (R.U : Filter ℕ) (𝓝 0) := by
    have := (h.tendsto_norm_smul_seq.2.2.add (h'.tendsto_norm_smul_seq.2.2.const_mul (t : ℝ))).add e₃
    simp only [mul_zero, add_zero] at this
    refine this.congr fun i => ?_
    ring
  have key : ∀ i, |dist (y i).is_rat_of (t • (y' i).is_rat_of) - dist (y i) (z i)| ≤
      dist (y i) (y i).is_rat_of + t * dist (y' i) (y' i).is_rat_of + 2 := fun i => by
    have h₁ := dist_dist_dist_le (y i).is_rat_of (t • (y' i).is_rat_of) (y i) (z i)
    have h₂ := dist_triangle (t • (y' i).is_rat_of) (t • y' i) (z i)
    rw [normed_smul_metric_space.dist_smul_eq_mul_dist_v2, dist_comm (y' i).is_rat_of] at h₂
    rw [Real.dist_eq] at h₁
    linarith [hd i, dist_comm (y i).is_rat_of (y i), dist_comm (y' i).is_rat_of (y' i),
      dist_comm (t • y' i) (z i)]
  have d : Tendsto (fun i => (dist (y i).is_rat_of (t • (y' i).is_rat_of) - dist (y i) (z i)) / S.lam i)
      (R.U : Filter ℕ) (𝓝 0) := by
    refine squeeze_zero_norm (fun i => ?_) e
    rw [Real.norm_eq_abs, abs_div, Nat.abs_cast]
    exact div_le_div_of_nonneg_right (key i) (Nat.cast_nonneg _)
  simpa [sub_div] using e₀.add d

variable {a : ℕ → ℤ} {k : ℕ → ℕ} {c : ℝ≥0}

private theorem odd_integer_big_o_bound (hk : ∀ᶠ i in (R.U : Filter ℕ), 2 * (k i : ℝ) + 1 ≤ c * S.lam i) :
    (fun i => ((2 * k i + 1 : ℕ) : ℝ)) =O[(R.U : Filter ℕ)] fun i => R.J i ^ (1 / 10 : ℝ) := by
  refine (Asymptotics.IsBigO.of_bound (c : ℝ) (hk.mono fun i hi => ?_)).trans
    (asymptotic_bounds_and_scaling.lam_big_o_J_pow_one_tenth S)
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  push_cast
  exact hi

private theorem dimension_big_o_bound (h : S.good_sequence_properties y) (fin : ∀ i, S.A.finite_step_range_condition (y' i))
    (le : ∀ i, S.d.D (y' i) ≤ S.d.D (y i)) :
    (fun i => S.d.D (y' i)) =O[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) ^ 2 * R.J i := by
  refine (Asymptotics.isBigO_of_le _ fun i => ?_).trans h.height
  rw [Real.norm_of_nonneg (S.d.D_nonneg_witness_weighted_valuation (fin i)), Real.norm_of_nonneg (S.d.D_nonneg_witness_weighted_valuation (h.fin i))]
  exact le i

private theorem error_term_is_small_o (y : ℕ → S.A.M.F) :
    (fun i => (lower_component (a i) (k i) (y i)).step_mean) =o[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) := by
  refine asymptotic_bounds_and_scaling.ratio_tendsto_zero_implies_little_o S (asymptotic_bounds_and_scaling.bounded_over_lam_tendsto_zero S (c := 1)
    (Eventually.of_forall fun i => ?_))
  exact bound_first_component _ _ _ (asymptotic_bounds_and_scaling.sub_unit_trivial S.A)

theorem approximation_from_step_function_components_2 (h : S.good_sequence_properties y)
    (hk : ∀ᶠ i in (R.U : Filter ℕ), 2 * (k i : ℝ) + 1 ≤ c * S.lam i) :
    ∃ witt_index_inl : S.X, S.structure_lt_m (fun i => lower_component (a i) (k i) (y i)) witt_index_inl.1 := by
  have hm := asymptotic_bounds_and_scaling.sub_unit_trivial S.A
  obtain ⟨ρ, hρ, -⟩ := h.range
  have fin := fun i => first_element_in_set_A (S := S) (a i) (k i) (h.fin i)
  refine endo_factors_through_coeff ⟨fin, ⟨fun i => 2 * k i + 1, fun i => first_element_condition_at_2k1 _ _ hm (hρ i),
    odd_integer_big_o_bound hk⟩, error_term_is_small_o y, dimension_big_o_bound h fin fun i => ?_⟩ fun ε hε => ?_
  · have := degree_additivity_step_function_components (S := S) (a i) (k i) (hρ i)
    have := S.d.D_nonneg_witness_weighted_valuation (second_element_in_set_A (S := S) (a i) (k i) (h.fin i))
    linarith
  · refine ⟨c, hk.mono fun i hi => ⟨lower_component (a i) (k i) (y i),
      (first_element_satisfies_condition (a i) (k i) (y i) hm).mono ?_, ?_⟩⟩
    · push_cast at hi ⊢
      linarith
    · rw [dist_self]
      exact mul_nonneg hε.le (by positivity)

theorem approximation_from_step_function_components_3 (h : S.structure_lt_m y x.1)
    (hk : ∀ᶠ i in (R.U : Filter ℕ), 2 * (k i : ℝ) + 1 ≤ c * S.lam i) :
    ∃ neg_twice_imag_part : S.X, S.structure_lt_m (fun i => upper_component (a i) (k i) (y i)) neg_twice_imag_part.1 := by
  have hm := asymptotic_bounds_and_scaling.sub_unit_trivial S.A
  obtain ⟨ρ, hρ, h_valuation_5⟩ := h.1.range
  have fin := fun i => second_element_in_set_A (S := S) (a i) (k i) (h.1.fin i)
  refine endo_factors_through_coeff ⟨fin, ⟨fun i => ρ i + (2 * k i + 1), fun i => second_element_condition_at_rho_plus_2k1 _ _ hm (hρ i),
    (h_valuation_5.add (odd_integer_big_o_bound hk)).congr_left fun i => by push_cast; ring⟩,
    (h.1.mean.sub (error_term_is_small_o (a := a) (k := k) y)).congr_left fun i => ?_,
    dimension_big_o_bound h.1 fin fun i => ?_⟩
    fun ε hε => ?_
  · have := sup_additivity_of_v (upper_component (a i) (k i) (y i)) (lower_component (a i) (k i) (y i))
    rw [binary_op_inverse] at this
    linarith
  · have := degree_additivity_step_function_components (S := S) (a i) (k i) (hρ i)
    have := S.d.D_nonneg_witness_weighted_valuation (first_element_in_set_A (S := S) (a i) (k i) (h.1.fin i))
    linarith
  · obtain ⟨c', hc'⟩ := approximation_implies_limit_point h ε hε
    refine ⟨c' + c, (hc'.and hk).mono fun i ⟨⟨v, boolean_component_weight, hd⟩, hi⟩ => ?_⟩
    obtain ⟨w, hw, h_wd_eq⟩ := second_element_approximation (a i) (k i) (y i) hm boolean_component_weight
    refine ⟨w, hw.mono ?_, h_wd_eq.trans hd⟩
    push_cast at hi ⊢
    linarith

theorem existence_minimal_bound (h : S.structure_lt_m y x.1) (least : S.ht y = S.D x) (a : ℕ → ℤ)
    (hk : ∀ᶠ i in (R.U : Filter ℕ), 2 * (k i : ℝ) + 1 ≤ c * S.lam i) :
    ∃ witt_index_inl : S.X, S.structure_lt_m (fun i => lower_component (a i) (k i) (y i)) witt_index_inl.1 ∧
      ∀ z, S.choose_bounded_ideal_data.Top (P₀ R) z → S.pairing_with_nu x z = S.D x →
      S.ht (fun i => lower_component (a i) (k i) (y i)) ≤ S.pairing_with_nu witt_index_inl z := by
  obtain ⟨witt_index_inl, hm⟩ := approximation_from_step_function_components_2 (a := a) h.1 hk
  obtain ⟨neg_twice_imag_part, hr⟩ := approximation_from_step_function_components_3 (a := a) h hk
  have hc : ∀ᶠ i in (R.U : Filter ℕ), step_comparability (upper_component (a i) (k i) (y i)) (lower_component (a i) (k i) (y i)) :=
    Eventually.of_forall fun i => components_satisfy_relation _ _ _
  have height_product_bound_height_invariance_and_dependence : (fun i => upper_component (a i) (k i) (y i) ⊞₂ lower_component (a i) (k i) (y i)) = y :=
    funext fun i => binary_op_inverse _ _ _
  have hx : normed_lattice_class.box neg_twice_imag_part witt_index_inl = x := by
    have hs := (hr.box hm).1
    rw [height_product_bound_height_invariance_and_dependence] at hs
    exact approximation_uniqueness_step_function_components hs h
  refine ⟨witt_index_inl, hm, fun z hz hb => ?_⟩
  have h_approx_bound_22 := hr.height_additivity_for_asymptotically_equal_sequences hm hc
  rw [height_product_bound_height_invariance_and_dependence] at h_approx_bound_22
  have tsub_add_cancel_of_le_2 := hr.height_additivity_limit hm hc z
  rw [hx] at tsub_add_cancel_of_le_2
  have h₁ : S.pairing_with_nu neg_twice_imag_part z ≤ S.D neg_twice_imag_part := hz neg_twice_imag_part
  have h₂ := S.height_bound_by_D hr
  linarith

end entropy_decomposition_determinant.measure_minkowski_constructions.parameter_conditions
