module

public import Proofs.height_density_additivity
import Proofs.lipschitz_pairing_bound
import Proofs.ultrafilter_asymptotic_scaling

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace entropy_decomposition_determinant.measure_minkowski_constructions
open normed_smul_metric_space valued_lattice parameter_conditions

namespace ramification_data_hahn_series_order_ramification
variable {R : ultrafilter_growth_data} {S : ramification_data_hahn_series_order_ramification R} {x x' z : S.X} {y y' : ℕ → S.A.M.F} {T T' T'' : S.degree_bound_structure}

theorem exists_step_bound (x : S.X) (β : ℝ) {ϱ : ℝ} (h_kernel_cond : 0 < ϱ) : ∃ T, S.bounded_degree_condition_witness_weighted_valuation T ∧
    (S.pair_shift x).step (β + 2 * ϱ) ≤ S.mk_word T ∧ S.mk_word T ≤ (S.pair_shift x).step (β - ϱ) ∧
    ∀ z, S.local_form_existence.Top (P₀ R) z → S.pairing_with_nu x z = S.D x →
      -(norm_from_origin z * √(val ((S.pair_shift x).step (β - ϱ)) - val ((S.pair_shift x).step (β + 2 * ϱ)))) ≤ S.pairing_with_nu_definition z T := by
  lift ϱ to ℝ≥0 using h_kernel_cond.le
  obtain ⟨y, rep, least⟩ := S.depth_achieved_by_height x
  obtain ⟨ρ, approximation_step_frobenius_approximation_convergence, -⟩ := rep.1.range
  obtain ⟨a, ha⟩ : ∃ a : ℕ → ℤ, ∀ i, |(a i : ℝ) - β * S.lam i| ≤ 1 :=
    ⟨fun i => ⌈β * S.lam i⌉, fun i => abs_le.2 ⟨by linarith [Int.le_ceil (β * S.lam i)],
      by linarith [Int.ceil_lt_add_one (β * S.lam i)]⟩⟩
  obtain ⟨k, pos, hk⟩ : ∃ k : ℕ → ℕ, (∀ i, 0 < k i) ∧ ∀ i, ϱ * S.lam i ≤ (k i : ℝ) ∧ (k i : ℝ) ≤ ϱ * S.lam i + 1 :=
    ⟨fun i => ⌊(ϱ : ℝ) * S.lam i⌋₊ + 1, fun _ => Nat.succ_pos _, fun i => by
      push_cast
      exact ⟨(Nat.lt_floor_add_one _).le, add_le_add (Nat.floor_le (by positivity)) le_rfl⟩⟩
  have hk' : ∀ i, |(k i : ℝ) - ϱ * S.lam i| ≤ 1 := fun i => abs_le.2 ⟨by linarith [(hk i).1], by linarith [(hk i).2]⟩
  have high := rep.step_le_of_ratio_limit_le (add_const_tendsto_atTop ha) (sub_le_self β h_kernel_cond.le)
  have low := rep.step_ge_of_ratio_limit_lt (β := β + 2 * ϱ) (b := fun i => a i + k i)
    (by simpa only [add_div] using (add_const_tendsto_atTop ha).add (add_const_tendsto_atTop hk')) (by linarith)
  obtain ⟨witt_index_inl, hm, kernel_trivial_on_subspace⟩ := minimal_witness_for (k := k) (c := 2 * ϱ + 3) rep least a
    (S.lam_ge_one_parameter_bounds_inequalities.mono fun i hi => by push_cast; linarith [(hk i).2])
  choose j hj hj' uniform_valuation_bound_valuation_bound_construction using fun i => degree_bound_right_step (a i) (k i) (rep.1.fin i) (approximation_step_frobenius_approximation_convergence i) (pos i)
  have word := fun i => (rep.1.fin i).2 (j i)
  obtain ⟨tm, height⟩ := height_degree_bound_step_function_components hm.1 h_kernel_cond word fun i =>
    (mul_le_mul_of_nonneg_right (hk i).1 (neg_nonneg.2 (S.d.nonpos _ (word i)))).trans (uniform_valuation_bound_valuation_bound_construction i)
  refine ⟨_, tm, low.trans (OrderHomClass.mono S.mk_word fun i => (y i).anti (by exact_mod_cast hj' i)),
    (OrderHomClass.mono S.mk_word fun i => (y i).anti (by exact_mod_cast (hj i).le)).trans high, fun z top e => ?_⟩
  have of_target := (distance_approximation_bound_step_function_components hm (fun i => ⟨hj i, hj' i⟩) hk' tm).trans (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (sub_le_sub (val_monotone_modular_lattice_metric_2 high) (val_monotone_modular_lattice_metric_2 low))) h_kernel_cond.le)
  have realized_L_lipschitz := (lipschitz_distance_bound witt_index_inl _ z).trans (mul_le_mul_of_nonneg_right of_target dist_nonneg)
  rw [homogeneity_scalar_mult] at realized_L_lipschitz
  refine le_of_mul_le_mul_left ?_ h_kernel_cond
  rw [pairing_with_nu_definition]
  linarith [kernel_trivial_on_subspace z top e]

private theorem bounded_degree_condition_witness_weighted_valuation.signed_quantity_nonpositive (h : S.bounded_degree_condition_witness_weighted_valuation T) (top : S.local_form_existence.Top (P₀ R) z) : S.pairing_with_nu_definition z T ≤ 0 := by
  have le : S.pairing_with_nu (S.norm_of_finset T) z ≤ S.D (S.norm_of_finset T) := top _
  rw [pairing_with_nu_definition]
  linarith [h.degree_bound_under_embedding]

private theorem bounded_degree_condition_witness_weighted_valuation.signed_quantity_minus_weight_bound (h : S.bounded_degree_condition_witness_weighted_valuation T) (z : S.X) : S.pairing_with_nu_definition z T - norm_from_origin z ≤ S.sup_value T := by
  have one : dist (S.norm_of_finset T) 0 ≤ 1 := by
    refine (limit_map_well_defined.norm_from_origin _).ge.trans (h.embedding_second_projection_identity ▸ (step_function_structure_entropy_decomposition_determinant.projective_height_bound lam_zero_one _).trans ?_)
    exact (sq_le_one_iff₀ (norm_nonneg_normed_cone_structure_2 _)).1 ((step_function_structure_entropy_decomposition_determinant.norm_sq_of_L_eq_val _).trans_le ((step_function_structure_entropy_decomposition_determinant.val_le_top _).trans_eq lam_zero_one))
  have zero : S.pairing_with_nu 0 z = 0 := by simpa only [normed_lattice_class.zero_smul', NNReal.coe_zero, zero_mul] using homogeneity_scalar_mult 0 0 z
  have realized_L_lipschitz := (lipschitz_distance_bound (S.norm_of_finset T) 0 z).trans (mul_le_of_le_one_left dist_nonneg one)
  rw [pairing_with_nu_definition]
  linarith

private theorem exists_limit_point_with_unique_value {T : ℕ → S.degree_bound_structure} (tm : ∀ n, S.bounded_degree_condition_witness_weighted_valuation (T n)) {s : S.target_type_from_choose_construction}
    (lim : Tendsto (fun n => join_meet_val_diff (S.mk_word (T n)) s) atTop (𝓝 0)) {C : ℝ} (bdd : ∀ n, -C ≤ S.sup_value (T n)) :
    ∃ V, S.bounded_degree_condition_witness_weighted_valuation V ∧ S.mk_word V = s ∧ ∀ δ, Tendsto (fun n => S.sup_value (T n)) atTop (𝓝 δ) → S.sup_value V = δ := by
  have small : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨m, top, hm⟩ := height_equality_existence R.U R.hU (fun n i =>
      dist (S.sup_value (T n)) (S.d.deg (T n i) / (S.lam i * R.J i)) ≤ 1 / ((n : ℝ) + 1) ∧
      join_meet_val_diff (T n i) (S.preimage_2 s i) ≤ join_meet_val_diff (S.mk_word (T n)) s + 1 / ((n : ℝ) + 1)) fun n => by
    have pos : 0 < 1 / ((n : ℝ) + 1) := by positivity
    have of_target := S.lattice_hom_data.tendsto_val_of_ultraproduct (T n) (S.preimage_2 s)
    rw [S.lattice_hom_section] at of_target
    exact ((Metric.tendsto_nhds.1 (tm n).deg_ratio_converges_witness_weighted_valuation_2 _ pos).mono fun i hi => (dist_comm _ _).trans_le hi.le).and
      (of_target.eventually_le_const (lt_add_of_pos_right _ pos))
  replace hm := hm.mono fun i hi => hi _ le_rfl
  have bounded_degree_witness_2 : S.bounded_degree_condition_witness_weighted_valuation fun i => T (m i) i := by
    refine ⟨fun i => (tm _).word i, C + 1, ?_⟩
    filter_upwards [hm, S.lam_ge_one_parameter_bounds_inequalities, asymptotic_bounds_and_scaling.j_at_least_one R] with i hi h₁ h₂
    have one : 1 / ((m i : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by simp) (by positivity)
    rw [← neg_mul, ← le_div_iff₀ (by positivity)]
    linarith [(abs_le.1 hi.1).2, bdd (m i)]
  refine ⟨_, bounded_degree_witness_2, ?_, fun δ hδ => tendsto_nhds_unique bounded_degree_witness_2.deg_ratio_converges_witness_weighted_valuation_2 ((hδ.comp top).congr_dist ?_)⟩
  · refine (eq_of_rel_sum_zero (tendsto_nhds_unique (S.lattice_hom_data.tendsto_val_of_ultraproduct _ (S.preimage_2 s)) ?_)).trans (S.lattice_hom_section s)
    exact squeeze_zero' (.of_forall fun _ => symmetric_rel_nonneg _ _) (hm.mono fun _ hi => hi.2)
      (by simpa only [add_zero, Function.comp_def] using (lim.add small).comp top)
  · exact squeeze_zero' (.of_forall fun _ => dist_nonneg) (hm.mono fun _ hi => hi.1) (small.comp top)

theorem exists_good_step (x : S.X) {β : ℝ} (hc : ContinuousAt (fun c => val ((S.pair_shift x).step c)) β) {z₀ : S.X}
    (h₀ : S.local_form_existence.Top (P₀ R) z₀) (e₀ : S.pairing_with_nu x z₀ = S.D x) : ∃ T, S.mk_word T = (S.pair_shift x).step β ∧
    ∀ z, S.local_form_existence.Top (P₀ R) z → S.pairing_with_nu x z = S.D x → S.stewart_theorem_identity z T := by
  have small : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have pos : ∀ n : ℕ, 0 < 1 / ((n : ℝ) + 1) := fun n => by positivity
  choose T tm low high bound using fun n => exists_step_bound x β (pos n)
  set ε : ℕ → ℝ := fun n =>
    val ((S.pair_shift x).step (β - 1 / ((n : ℝ) + 1))) - val ((S.pair_shift x).step (β + 2 * (1 / ((n : ℝ) + 1))))
  have hε : Tendsto ε atTop (𝓝 0) := by
    have left := hc.tendsto.comp (by simpa only [sub_zero] using small.const_sub β)
    have right := hc.tendsto.comp (by simpa only [mul_zero, add_zero] using (small.const_mul 2).const_add β)
    simpa only [sub_self, Function.comp_def] using left.sub right
  have of_target : ∀ n, join_meet_val_diff (S.mk_word (T n)) ((S.pair_shift x).step β) ≤ ε n := fun n =>
    sub_le_sub (val_monotone_modular_lattice_metric_2 (sup_le (high n) ((S.pair_shift x).anti (by linarith [pos n]))))
      (val_monotone_modular_lattice_metric_2 (le_inf (low n) ((S.pair_shift x).anti (by linarith [pos n]))))
  have one : ∀ n, √(ε n) ≤ 1 := fun n => Real.sqrt_le_one.2
    ((sub_le_self _ (step_function_structure_entropy_decomposition_determinant.padic_val_nonneg_from_norm_bound _)).trans ((step_function_structure_entropy_decomposition_determinant.val_le_top _).trans_eq lam_zero_one))
  obtain ⟨V, bounded_degree_witness_2, cls, deg⟩ := exists_limit_point_with_unique_value tm (squeeze_zero (fun _ => symmetric_rel_nonneg _ _) of_target hε)
    (C := 2 * norm_from_origin z₀) fun n => by
      linarith [(tm n).signed_quantity_minus_weight_bound z₀, bound n z₀ h₀ e₀, mul_le_of_le_one_right (dist_nonneg : 0 ≤ norm_from_origin z₀) (one n)]
  refine ⟨V, cls, fun z top e => ⟨bounded_degree_witness_2, ?_⟩⟩
  have root : Tendsto (fun n => √(ε n)) atTop (𝓝 0) := by simpa only [Real.sqrt_zero] using hε.sqrt
  have psi : Tendsto (fun n => S.pairing_with_nu_definition z (T n)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa only [mul_zero, neg_zero] using (root.const_mul (norm_from_origin z)).neg)
      tendsto_const_nhds (fun n => bound n z top e) fun n => (tm n).signed_quantity_nonpositive top
  have eval_right_branch : Tendsto (fun n => S.pairing_with_nu (S.norm_of_finset (T n)) z) atTop (𝓝 (S.pairing_with_nu (S.norm_of_finset V) z)) := by
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_)
      (by simpa only [zero_mul] using root.mul_const (norm_from_origin z)))
    have close : dist (S.norm_of_finset (T n)) (S.norm_of_finset V) ≤ √(ε n) :=
      Real.le_sqrt_of_sq_le (((tm n).distance_squared_bound_witness_weighted_valuation bounded_degree_witness_2).trans (cls ▸ of_target n))
    have := mul_le_mul_of_nonneg_right close (dist_nonneg : 0 ≤ norm_from_origin z)
    exact abs_sub_le_iff.2 ⟨(lipschitz_distance_bound _ _ z).trans this, (lipschitz_distance_bound _ _ z).trans (dist_comm (S.norm_of_finset V) _ ▸ this)⟩
  rw [pairing_with_nu_definition, deg _ (by simpa only [pairing_with_nu_definition, add_sub_cancel_right] using psi.sub eval_right_branch), zero_sub, neg_add_cancel]

end ramification_data_hahn_series_order_ramification
end entropy_decomposition_determinant.measure_minkowski_constructions
