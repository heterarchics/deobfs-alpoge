module

public import Proofs.height_additivity_limit
import Proofs.lipschitz_height_step_bounds
import Proofs.asymptotic_big_o_bounds

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace entropy_decomposition_determinant.measure_minkowski_constructions
open normed_smul_metric_space valued_lattice parameter_conditions

namespace mirror_pair_structure
variable {R : ultrafilter_growth_data} {S : mirror_pair_structure R} {x x' z : S.X} {y y' : ℕ → S.A.M.F} {T T' T'' : S.neighborhood_structure}

theorem step_function_approximation (x : S.X) (β : ℝ) {ϱ : ℝ} (h_kernel_cond : 0 < ϱ) : ∃ T, S.bounded_degree_condition_witness_weighted_valuation T ∧
    (S.pair_shift x).step (β + 2 * ϱ) ≤ S.zmod_char_group_homomorphism T ∧ S.zmod_char_group_homomorphism T ≤ (S.pair_shift x).step (β - ϱ) ∧
    ∀ z, S.choose_bounded_ideal_data.Top (P₀ R) z → S.pairing_with_nu x z = S.D x →
      -(p_adic_norm_formula z * √(val ((S.pair_shift x).step (β - ϱ)) - val ((S.pair_shift x).step (β + 2 * ϱ)))) ≤
        S.pairing_with_nu_definition z T := by
  lift ϱ to ℝ≥0 using h_kernel_cond.le
  obtain ⟨y, rep, least⟩ := S.D_achieved_by_witness x
  obtain ⟨ρ, scaled_ker_projection, -⟩ := rep.1.range
  set a : ℕ → ℤ := fun i => ⌈β * S.lam i⌉
  have ha : ∀ i, |(a i : ℝ) - β * S.lam i| ≤ 1 := fun i => abs_le.2
    ⟨by linarith [Int.le_ceil (β * S.lam i)], by linarith [Int.ceil_lt_add_one (β * S.lam i)]⟩
  set k : ℕ → ℕ := fun i => ⌊(ϱ : ℝ) * S.lam i⌋₊ + 1
  have h_rho_lam_bound : ∀ i, ϱ * S.lam i ≤ (k i : ℝ) := fun i => by
    simpa [k] using (Nat.lt_floor_add_one ((ϱ : ℝ) * S.lam i)).le
  have nat_linear_bound : ∀ i, (k i : ℝ) ≤ ϱ * S.lam i + 1 := fun i => by
    simpa [k] using Nat.floor_le (by positivity : (0 : ℝ) ≤ ϱ * S.lam i)
  have hk : ∀ i, |(k i : ℝ) - ϱ * S.lam i| ≤ 1 := fun i =>
    abs_le.2 ⟨by linarith [h_rho_lam_bound i], by linarith [nat_linear_bound i]⟩
  have up := rep.step_upper_bound (ratio_tendsto_b ha) (sub_le_self β h_kernel_cond.le)
  have down := rep.step_bound_ge_case (β := β + 2 * ϱ) (b := fun i => a i + k i)
    (by simpa only [add_div] using (ratio_tendsto_b ha).add (ratio_tendsto_b hk)) (by linarith)
  obtain ⟨witt_index_inl, hm, exists_intermediate_set⟩ := existence_minimal_bound (k := k) (c := 2 * ϱ + 3) rep least a
    (S.lam_ge_one_parameter_bounds_inequalities.mono fun i hi => by push_cast; linarith [nat_linear_bound i])
  choose j hj hj' exists_integral_point_in_submodule using fun i =>
    existence_of_step_bound (a i) (k i) (rep.1.fin i) (scaled_ker_projection i) (Nat.succ_pos _)
  have word := fun i => (rep.1.fin i).2 (j i)
  obtain ⟨tm, height⟩ := height_bound_from_degree_step_function_components hm.1 h_kernel_cond word fun i =>
    (mul_le_mul_of_nonneg_right (h_rho_lam_bound i) (neg_nonneg.2 (S.d.nonpos _ (word i)))).trans (exists_integral_point_in_submodule i)
  refine ⟨_, tm, down.trans (OrderHomClass.mono S.zmod_char_group_homomorphism fun i =>
      (y i).anti (by exact_mod_cast hj' i)),
    (OrderHomClass.mono S.zmod_char_group_homomorphism fun i => (y i).anti (by exact_mod_cast (hj i).le)).trans up,
    fun z top e => ?_⟩
  have close := (distance_val_bound hm (fun i => ⟨hj i, hj' i⟩) hk tm).trans (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (sub_le_sub (val_monotone_orthogonal_pair_lattice_steps_3 up) (val_monotone_orthogonal_pair_lattice_steps_3 down))) h_kernel_cond.le)
  have minimizer_stability := (lipschitz_bound_step_function_components witt_index_inl _ z).trans (mul_le_mul_of_nonneg_right close dist_nonneg)
  rw [homogeneity_step_function_components] at minimizer_stability
  exact le_of_mul_le_mul_left (by rw [pairing_with_nu_definition]; linarith [exists_intermediate_set z top e]) h_kernel_cond

private theorem bounded_degree_condition_witness_weighted_valuation.weighted_value_nonpositive (h : S.bounded_degree_condition_witness_weighted_valuation T) (top : S.choose_bounded_ideal_data.Top (P₀ R) z) : S.pairing_with_nu_definition z T ≤ 0 := by
  unfold pairing_with_nu_definition pairing_with_nu; linarith [top (S.definable_x T), h.D_bound_le_neg]

private theorem bounded_degree_condition_witness_weighted_valuation.bound_on_difference_under_relation (h : S.bounded_degree_condition_witness_weighted_valuation T) (z : S.X) : S.pairing_with_nu_definition z T - p_adic_norm_formula z ≤ S.digit_weighted_with_piecewise_gamma T := by
  have hd : dist (S.definable_x T) 0 ≤ 1 := by
    refine (map_is.p_adic_norm_formula _).ge.trans (h.of_image_eq_x ▸ (step_function_structure_entropy_decomposition_determinant.le_R opaque_product_equals_one _).trans ?_)
    exact (sq_le_one_iff₀ (norm_nonneg_normed_cone_structure_3 _)).1
      ((step_function_structure_entropy_decomposition_determinant.step_second_moment_eq_val _).trans_le ((step_function_structure_entropy_decomposition_determinant.val_le_diameter _).trans_eq opaque_product_equals_one))
  have h0 : S.pairing_with_nu 0 z = 0 := by
    simpa only [normed_lattice_class.zero_smul', NNReal.coe_zero, zero_mul] using homogeneity_step_function_components 0 0 z
  have h1 := (lipschitz_bound_step_function_components (S.definable_x T) 0 z).trans (mul_le_of_le_one_left dist_nonneg hd)
  rw [pairing_with_nu_definition]; linarith

private theorem ultraproduct_seq_convergence_bound {T : ℕ → S.neighborhood_structure} (tm : ∀ n, S.bounded_degree_condition_witness_weighted_valuation (T n)) {s : S.target_type_from_choose_construction}
    (lim : Tendsto (fun n => D1_lt_d (S.zmod_char_group_homomorphism (T n)) s) atTop (𝓝 0)) {C : ℝ} (bdd : ∀ n, -C ≤ S.digit_weighted_with_piecewise_gamma (T n)) :
    ∃ V, S.bounded_degree_condition_witness_weighted_valuation V ∧ S.zmod_char_group_homomorphism V = s ∧ ∀ δ, Tendsto (fun n => S.digit_weighted_with_piecewise_gamma (T n)) atTop (𝓝 δ) → S.digit_weighted_with_piecewise_gamma V = δ := by
  set e : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have he : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨m, h_m_exists, hm⟩ := decomposition_below_low R.U R.hU (fun n i =>
      dist (S.digit_weighted_with_piecewise_gamma (T n)) (S.d.deg (T n i) / (S.lam i * R.J i)) ≤ e n ∧
      D1_lt_d (T n i) (S.bound_witness s i) ≤ D1_lt_d (S.zmod_char_group_homomorphism (T n)) s + e n) fun n => by
    have pos : 0 < e n := by positivity
    have conv := S.choose_sub_module_element.dist_continuous (T n) (S.bound_witness s)
    rw [S.map_left_inverse] at conv
    exact ((Metric.tendsto_nhds.1 (tm n).deg_ratio_converges_witness_weighted_valuation_3 _ pos).mono fun i hi =>
      (dist_comm _ _).trans_le hi.le).and (conv.eventually_le_const (lt_add_of_pos_right _ pos))
  replace hm := hm.mono fun i hi => hi _ le_rfl
  have bounded_degree_witness_2 : S.bounded_degree_condition_witness_weighted_valuation fun i => T (m i) i := by
    refine ⟨fun i => (tm _).word i, C + 1, ?_⟩
    filter_upwards [hm, S.lam_ge_one_parameter_bounds_inequalities, asymptotic_bounds_and_scaling.j_at_least_one R] with i hi h₁ h₂
    have : e (m i) ≤ 1 := div_le_one_of_le₀ (by simp) (by positivity)
    rw [← neg_mul, ← le_div_iff₀ (by positivity)]
    linarith [(abs_le.1 hi.1).2, bdd (m i)]
  refine ⟨_, bounded_degree_witness_2, ?_, fun δ hδ =>
    tendsto_nhds_unique bounded_degree_witness_2.deg_ratio_converges_witness_weighted_valuation_3 ((hδ.comp h_m_exists).congr_dist ?_)⟩
  · refine (edist_eq_zero_implies_eq (tendsto_nhds_unique (S.choose_sub_module_element.dist_continuous _ (S.bound_witness s)) ?_)).trans (S.map_left_inverse s)
    exact squeeze_zero' (.of_forall fun _ => dist_nonneg_modular_lattice_metric _ _) (hm.mono fun _ hi => hi.2)
      (by simpa only [add_zero, Function.comp_def] using (lim.add he).comp h_m_exists)
  · exact squeeze_zero' (.of_forall fun _ => dist_nonneg) (hm.mono fun _ hi => hi.1) (he.comp h_m_exists)

theorem exists_lift_extension (x : S.X) {β : ℝ} (hc : ContinuousAt (fun c => val ((S.pair_shift x).step c)) β)
    {z₀ : S.X} (h₀ : S.choose_bounded_ideal_data.Top (P₀ R) z₀) (e₀ : S.pairing_with_nu x z₀ = S.D x) :
    ∃ T, S.zmod_char_group_homomorphism T = (S.pair_shift x).step β ∧
    ∀ z, S.choose_bounded_ideal_data.Top (P₀ R) z → S.pairing_with_nu x z = S.D x → S.stewart_theorem_identity z T := by
  set e : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have he : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have pos : ∀ n, 0 < e n := fun n => by positivity
  choose T tm low high bound using fun n => step_function_approximation x β (pos n)
  set ε : ℕ → ℝ := fun n => val ((S.pair_shift x).step (β - e n)) - val ((S.pair_shift x).step (β + 2 * e n))
  have hε : Tendsto ε atTop (𝓝 0) := by
    have l := hc.tendsto.comp (by simpa only [sub_zero] using he.const_sub β)
    have r := hc.tendsto.comp
      (by simpa only [mul_zero, add_zero] using (he.const_mul 2).const_add β)
    simpa only [sub_self, Function.comp_def] using l.sub r
  have Z_satisfies_relation : ∀ n, D1_lt_d (S.zmod_char_group_homomorphism (T n)) ((S.pair_shift x).step β) ≤ ε n := fun n =>
    sub_le_sub (val_monotone_orthogonal_pair_lattice_steps_3 (sup_le (high n) ((S.pair_shift x).anti (by linarith [pos n]))))
      (val_monotone_orthogonal_pair_lattice_steps_3 (le_inf (low n) ((S.pair_shift x).anti (by linarith [pos n]))))
  have one : ∀ n, √(ε n) ≤ 1 := fun n => Real.sqrt_le_one.2
    ((sub_le_self _ (step_function_structure_entropy_decomposition_determinant.val_nonneg_orthogonal_pair_lattice_steps_3 _)).trans ((step_function_structure_entropy_decomposition_determinant.val_le_diameter _).trans_eq opaque_product_equals_one))
  obtain ⟨V, bounded_degree_witness_2, cls, deg⟩ := ultraproduct_seq_convergence_bound tm (squeeze_zero (fun _ => dist_nonneg_modular_lattice_metric _ _) Z_satisfies_relation hε)
    (C := 2 * p_adic_norm_formula z₀) fun n => by
      linarith [(tm n).bound_on_difference_under_relation z₀, bound n z₀ h₀ e₀,
        mul_le_of_le_one_right (dist_nonneg : 0 ≤ p_adic_norm_formula z₀) (one n)]
  refine ⟨V, cls, fun z top e' => ⟨bounded_degree_witness_2, ?_⟩⟩
  have root : Tendsto (fun n => √(ε n)) atTop (𝓝 0) := by simpa only [Real.sqrt_zero] using hε.sqrt
  have psi : Tendsto (fun n => S.pairing_with_nu_definition z (T n)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le
      (by simpa only [mul_zero, neg_zero] using (root.const_mul (p_adic_norm_formula z)).neg)
      tendsto_const_nhds (fun n => bound n z top e') fun n => (tm n).weighted_value_nonpositive top
  have eval_right_branch : Tendsto (fun n => S.pairing_with_nu (S.definable_x (T n)) z) atTop (𝓝 (S.pairing_with_nu (S.definable_x V) z)) := by
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_)
      (by simpa only [zero_mul] using root.mul_const (p_adic_norm_formula z)))
    have close : dist (S.definable_x (T n)) (S.definable_x V) ≤ √(ε n) :=
      Real.le_sqrt_of_sq_le (((tm n).dist_squared_bound_witness_weighted_valuation bounded_degree_witness_2).trans (cls ▸ Z_satisfies_relation n))
    have := mul_le_mul_of_nonneg_right close (dist_nonneg : 0 ≤ p_adic_norm_formula z)
    exact abs_sub_le_iff.2 ⟨(lipschitz_bound_step_function_components _ _ z).trans this,
      (lipschitz_bound_step_function_components _ _ z).trans (dist_comm (S.definable_x V) _ ▸ this)⟩
  rw [pairing_with_nu_definition, deg _ (by simpa only [pairing_with_nu_definition, add_sub_cancel_right] using psi.sub eval_right_branch), zero_sub,
    neg_add_cancel]

end mirror_pair_structure
end entropy_decomposition_determinant.measure_minkowski_constructions
