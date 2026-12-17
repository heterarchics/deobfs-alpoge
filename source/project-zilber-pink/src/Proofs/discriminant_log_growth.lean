module
public import Proofs.ultrafilter_limit_independence

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace entropy_decomposition_determinant.measure_minkowski_constructions
open normed_smul_metric_space

theorem discriminant_bound_inequality {D δ c l L : ℝ} (hl : 0 < l) (hδ : 0 ≤ δ) (hL : L ≤ c * l)
    (h : D ^ 2 ≤ 12 * δ * √(9 / 2 * (l ^ 2 * L)) + 9 * δ ^ 2) :
    D ≤ √(12 * δ * √(9 / 2 * (c / l)) + 9 * (δ / l) ^ 2) * l := by
  have e : √(9 / 2 * (c / l)) * l ^ 2 = √(9 / 2 * (c / l) * (l ^ 2) ^ 2) := by
    rw [Real.sqrt_mul' (9 / 2 * (c / l)) (by positivity : (0 : ℝ) ≤ (l ^ 2) ^ 2),
      Real.sqrt_sq (by positivity : (0 : ℝ) ≤ l ^ 2)]
  have key : √(9 / 2 * (l ^ 2 * L)) ≤ √(9 / 2 * (c / l)) * l ^ 2 := by
    rw [e]
    refine Real.sqrt_le_sqrt ?_
    have : 9 / 2 * (c / l) * (l ^ 2) ^ 2 = 9 / 2 * (l ^ 2 * (c * l)) := by field_simp
    rw [this]
    gcongr
  have sq : D ^ 2 ≤ (12 * δ * √(9 / 2 * (c / l)) + 9 * (δ / l) ^ 2) * l ^ 2 := by
    have : (12 * δ * √(9 / 2 * (c / l)) + 9 * (δ / l) ^ 2) * l ^ 2 =
        12 * δ * (√(9 / 2 * (c / l)) * l ^ 2) + 9 * δ ^ 2 := by field_simp
    rw [this]
    nlinarith [mul_le_mul_of_nonneg_left key (by positivity : (0 : ℝ) ≤ 12 * δ)]
  calc D ≤ |D| := le_abs_self D
    _ ≤ _ := Real.abs_le_sqrt sq
    _ = _ := by rw [Real.sqrt_mul' _ (sq_nonneg l), Real.sqrt_sq hl.le]

namespace mirror_pair_structure
variable {R : ultrafilter_growth_data} (S : mirror_pair_structure R) (q l₁ l₂ : ℕ → ℕ)
def cell_lifting_data (c : ℝ) : Prop := 0 ≤ c ∧
  ∀ᶠ i in (R.U : Filter ℕ), 3 ≤ q i ∧ Odd (q i) ∧ l₁ i ≠ l₂ i ∧ Real.log (q i) ≤ c * S.lam i
abbrev mf_construction (v : Fin 3) (i : ℕ) : S.A.M.F := amf_construction S.A (S.lam i) (q i) (l₁ i) (l₂ i) (R.t_pow_r_eq i) v
variable {S q l₁ l₂} {c : ℝ}

theorem cell_lifting_data.uniform_ball (h : S.cell_lifting_data q l₁ l₂ c) : ∀ᶠ i in (R.U : Filter ℕ),
    ((S.lam i : ℝ≥0) : ℝ) ^ 2 * Real.log (q i) ≤ c * R.trace_norm_weight i ^ 3 := by
  filter_upwards [h.2, S.eventually_log_J_sandwich] with i hi hb
  obtain ⟨-, -, -, hq⟩ := hi
  obtain ⟨-, hlt⟩ := hb
  have h0 : (0 : ℝ) ≤ S.lam i := Nat.cast_nonneg _
  push_cast
  calc (S.lam i : ℝ) ^ 2 * Real.log (q i) ≤ (S.lam i : ℝ) ^ 2 * (c * S.lam i) := by gcongr
    _ = c * (S.lam i : ℝ) ^ 3 := by ring
    _ ≤ c * R.trace_norm_weight i ^ 3 := by
      have := h.1
      gcongr

theorem cell_lifting_data.delta (h : S.cell_lifting_data q l₁ l₂ c) : ∀ᶠ i in (R.U : Filter ℕ), 0 < R.t_pow_r_eq i ∧
    2 + 2 * (((S.lam i : ℝ≥0) : ℝ) ^ 2 * Real.log (q i)) / R.t_pow_r_eq i ≤ 2 + 2 * c := by
  filter_upwards [h.uniform_ball, R.eventually_cubic_bounds] with i hc hb
  obtain ⟨h1, h3, -⟩ := hb
  have hr : (0 : ℝ) < R.t_pow_r_eq i := by exact_mod_cast h1
  refine ⟨by exact_mod_cast hr, ?_⟩
  have : ((S.lam i : ℝ≥0) : ℝ) ^ 2 * Real.log (q i) / R.t_pow_r_eq i ≤ c := by
    rw [div_le_iff₀ hr]
    exact hc.trans (mul_le_mul_of_nonneg_left h3 h.1)
  rw [mul_div_assoc]
  linarith

theorem cell_lifting_data.step_property_for_components (h : S.cell_lifting_data q l₁ l₂ c) (v : Fin 3) : S.good_sequence_condition_witness_weighted_valuation 1 (S.mf_construction q l₁ l₂ v) ∧
    ∀ᶠ i in (R.U : Filter ℕ),
    ∀ a, matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive (step_function_set path_x.exact_normal_structure S.A.F (pair_finset (q i) (l₁ i) (l₂ i))) Unit ((S.mf_construction q l₁ l₂ v i).step
        a) := by
  have key : ∀ᶠ i in (R.U : Filter ℕ), (S.A.finite_step_range_condition (S.mf_construction q l₁ l₂ v i) ∧
      matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (S.mf_construction q l₁ l₂ v i) (1 * R.t_pow_r_eq i) ∧
      S.d.D (S.mf_construction q l₁ l₂ v i) ≤ R.trace_norm_weight i ^ (22 + 1)) ∧
      ∀ a, matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive (step_function_set path_x.exact_normal_structure S.A.F (pair_finset (q i) (l₁ i) (l₂ i))) Unit ((S.mf_construction q l₁ l₂ v
          i).step a) := by
    filter_upwards [h.2, h.uniform_ball, S.tendsto_lam_atTop.eventually_ge_atTop 1, R.eventually_c_le (S.c₀ * (c + 2)),
        R.eventually_c_le 1]
      with i hi h_poly_ineq_2 l_ne_one h_det_norm_lower_bound h1
    obtain ⟨hq, -, kernel_nonzero, -⟩ := hi
    have hl : ((S.lam i : ℕ) : ℝ≥0) ≠ 0 := by
      have : S.lam i ≠ 0 := fun e => by norm_num [e] at l_ne_one
      exact_mod_cast this
    obtain ⟨fin, hD, word⟩ := dependent_set_bound_triple (ρ := R.t_pow_r_eq i) S.hA hl (eval_depends_on (q := q i) (l₁ :=
        l₁ i) (l₂ := l₂ i) v)
    have p_adic_norm_formula := ((construction_squared_norm_and_inner_product S.A.toadmissible_structure_entropy_decomposition_determinant (S.lam i) (q := q i) (l₁ := l₁ i) (l₂ :=
        l₂ i) (by omega) kernel_nonzero).2 v).1
    rw [eval_commutes_with_reduction_measure_minkowski_constructions] at p_adic_norm_formula
    simp only [mirror_pair_structure.mf_construction, amf_construction, eval_commutes_with_reduction_measure_minkowski_constructions]
    refine ⟨⟨fin, by rw [one_mul]; exact exists_rho_for_element _ _, ?_⟩, word⟩
    set N := normed_smul_metric_space.p_adic_norm_formula (scaled_ker_projection S.A.toadmissible_structure_entropy_decomposition_determinant (S.lam i) (triple_index_function (q i) (l₁ i) (l₂ i) v))
    have C0 := S.hA.nonneg
    have sum_bounded_by_next_growth : 1 ≤ R.trace_norm_weight i ^ 3 := one_le_pow₀ h1
    have hN : N + 1 ≤ (c + 2) * R.trace_norm_weight i ^ 3 := by nlinarith [sq_nonneg (N - 1 / 2), h.1, p_adic_norm_formula, h_poly_ineq_2,
        sum_bounded_by_next_growth]
    calc _ ≤ S.c₀ * (N + 1) := hD
      _ ≤ S.c₀ * ((c + 2) * R.trace_norm_weight i ^ 3) := by gcongr
      _ = S.c₀ * (c + 2) * R.trace_norm_weight i ^ 3 := by ring
      _ ≤ R.trace_norm_weight i ^ (22 + 1) := power_bound_cs h_det_norm_lower_bound h1 (by norm_num)
  exact ⟨key.mono fun _ h => h.1, key.mono fun _ h => h.2⟩

theorem cell_lifting_data.distance_is_o_lam (h : S.cell_lifting_data q l₁ l₂ c) : (fun i => dist (mass_construction S.A (S.mf_construction q l₁ l₂ · i))
    (combined_index_element S.A.toadmissible_structure_entropy_decomposition_determinant (S.lam i) (q i) (l₁ i) (l₂ i))) =o[(R.U : Filter ℕ)] fun i => (S.lam i :
        ℝ) := by
  set δ := 2 + 2 * c
  have t0 : Tendsto (fun i => (S.lam i : ℝ)⁻¹) (R.U : Filter ℕ) (𝓝 0) :=
      tendsto_inv_atTop_zero.comp S.tendsto_lam_atTop
  have lim : Tendsto (fun i => √(12 * δ * √(9 / 2 * (c / S.lam i)) + 9 * (δ /
      S.lam i) ^ 2)) (R.U : Filter ℕ) (𝓝 0) := by
    have := ((((t0.const_mul c).const_mul (9 / 2)).sqrt.const_mul (12 * δ)).add
      (((t0.const_mul δ).pow 2).const_mul 9)).sqrt
    simpa [div_eq_mul_inv] using this
  rw [isLittleO_iff]
  intro ε hε
  filter_upwards [h.delta, h.2, S.tendsto_lam_atTop.eventually_gt_atTop 0,
      lim.eventually (eventually_le_nhds hε)]
    with i hd hi hl hφ
  obtain ⟨hq, ho, kernel_nonzero, hL⟩ := hi
  have d := squared_distance_bound_measure_minkowski_constructions S.hA hq ho kernel_nonzero hd.1 hd.2
  have b := discriminant_bound_inequality (by exact_mod_cast hl) (by linarith [h.1] : (0 : ℝ) ≤
      δ) (by push_cast; exact hL) d
  push_cast at b
  rw [Real.norm_of_nonneg dist_nonneg, Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact b.trans (mul_le_mul_of_nonneg_right hφ (Nat.cast_nonneg _))

theorem cell_lifting_data.scaled_cardinality (h : S.cell_lifting_data q l₁ l₂ c) {y : Fin 3 → ℕ → S.A.M.F} (hy : ∀ v, S.good_sequence_properties (y v)) {I : ℕ →
    Finset pair_index_type_entropy_decomposition_determinant}
    (hI : ∀ i, Disjoint (I i) (pair_finset (q i) (l₁ i) (l₂ i)))
    (rotated_exponential : ∀ i v a, matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive (step_function_set path_x.exact_normal_structure S.A.F (I i)) Unit ((y v i).step a)) {w : Fin 3 →
                         S.bounded_lattice_approximation}
    (hw : ∀ v, S.witt_congruence_pair (fun p => S.A.field_map p.2 (y v p.1)) (w v)) :
    S.witt_congruence_pair (fun p => reduction_mod_p_construction S.A p.2 fun v => w v p ⊞₂ shifted_value (S.A.res p.2) (S.lam p.1) (q p.1) (l₁ p.1)
        (l₂ p.1) v)
      fun p => reduction_mod_p_construction S.A p.2 (w · p) ⊞₂ combined_index_element (S.A.res p.2) (S.lam p.1) (q p.1) (l₁ p.1) (l₂ p.1) :=
          by
  have my := fun v => implies_one (hy v)
  have auxiliary_complex_matrix_G_result := fun v => (h.step_property_for_components v).1
  have hw' : ∀ v, (fun p => dist (S.A.field_map p.2 (y v p.1)) (w v p)) =o[R.density_zero_filter_primes] fun p => (S.lam p.1 :
      ℝ) := hw
  have he := ((IsLittleO.sum fun v (_ : v ∈ Finset.univ) => hw' v).const_mul_left 2).add
    ((S.constant_is_o_lambda_witness_weighted_valuation_2 (6 + 3 * (2 + 2 * c))).add (h.distance_is_o_lam.comp_tendsto R.fst_tendsto_ultrafilter_limit_independence_3))
  have ty := almost_everywhere_approximation_and_distance_bound (by norm_num) my
  have list_to_fin_function := almost_everywhere_approximation_and_distance_bound (by norm_num) auxiliary_complex_matrix_G_result
  have one : ∀ {z : ℕ → S.A.M.F}, (∀ᶠ i in (R.U : Filter ℕ), S.A.finite_step_range_condition (z i) ∧ matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (z i) (3 *
      (1 * R.t_pow_r_eq i)) ∧
      S.d.D (z i) ≤ R.trace_norm_weight i ^ 60) → ∀ᶠ i in (R.U : Filter ℕ), S.A.finite_step_range_condition (z i) ∧ matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (z i) (3 *
          R.t_pow_r_eq i) ∧
      S.d.D (z i) ≤ R.trace_norm_weight i ^ 60 := fun hz => hz.mono fun _ hi => by rwa [one_mul] at hi
  have bound : ∀ᶠ p in R.density_zero_filter_primes, dist (reduction_mod_p_construction S.A p.2 fun v => w v p ⊞₂ shifted_value (S.A.res p.2) (S.lam p.1) (q
      p.1) (l₁ p.1) (l₂ p.1) v)
      (reduction_mod_p_construction S.A p.2 (w · p) ⊞₂ combined_index_element (S.A.res p.2) (S.lam p.1) (q p.1) (l₁ p.1) (l₂ p.1)) ≤
      2 * ∑ v, dist (S.A.field_map p.2 (y v p.1)) (w v p) + ((6 + 3 * (2 + 2 * c)) +
        dist (mass_construction S.A (S.mf_construction q l₁ l₂ · p.1)) (combined_index_element S.A.toadmissible_structure_entropy_decomposition_determinant (S.lam p.1) (q p.1) (l₁ p.1)
            (l₂ p.1))) := by
    filter_upwards [R.fst_tendsto_ultrafilter_limit_independence_3.eventually h.delta, R.fst_tendsto_ultrafilter_limit_independence_3.eventually h.2,
      R.fst_tendsto_ultrafilter_limit_independence_3.eventually (eventually_all.2 my),
          R.fst_tendsto_ultrafilter_limit_independence_3.eventually (eventually_all.2 fun v => (h.step_property_for_components v).2),
      eventually_all.2 fun v => eventually_dist_additive_approx (my v).one_implies_eventual_conditions (auxiliary_complex_matrix_G_result v).one_implies_eventual_conditions, ty.2,
      (almost_everywhere_approximation_and_distance_bound (le_refl 2) fun v => (my v).box (auxiliary_complex_matrix_G_result v)).2, eventually_dist_additive_approx (one ty.1) (one list_to_fin_function.1)]
      with p hd hi hyi hfw h₁ h₄ h₂ h₃
    obtain ⟨hq, -, kernel_nonzero, -⟩ := hi
    have add := diagonal_additivity_disjoint (ρ := R.t_pow_r_eq p.1) (fun v => by simpa using (hyi v).2.1) (fun v => exists_rho_for_element
        _ _) (hI p.1)
      (rotated_exponential p.1) hfw
    have := reduction_distance_inequality p.2 (y := (y · p.1)) (f := (S.mf_construction q l₁ l₂ · p.1))
      (u := combined_index_element S.A.toadmissible_structure_entropy_decomposition_determinant (S.lam p.1) (q p.1) (l₁ p.1) (l₂ p.1)) (f' :=
          shifted_value S.A.toadmissible_structure_entropy_decomposition_determinant (S.lam p.1) (q p.1) (l₁ p.1) (l₂ p.1)) (w := (w · p)) add
      (fun v => (tower_approximation_distance_bound_measure_minkowski_constructions (by omega) kernel_nonzero hd.1 v).trans hd.2) h₁ h₂ h₃ h₄
    simpa only [eval_commutes_with_reduce, commutes_with_reduce] using this
  exact IsBigO.trans_isLittleO (.of_bound' (bound.mono fun p hp =>
    (Real.norm_of_nonneg dist_nonneg).trans_le (hp.trans (le_abs_self _)))) he
end mirror_pair_structure

end entropy_decomposition_determinant.measure_minkowski_constructions
