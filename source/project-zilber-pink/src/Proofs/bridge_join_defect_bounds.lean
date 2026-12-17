module

public import Proofs.prime_log_defect_sum
public import Proofs.asymptotic_low_rank_witness
import Proofs.permutation_matrix_submodule_eval
import Proofs.gaussian_measure_convergence
import Proofs.asymptotic_big_o_bounds
import Proofs.distinguished_subset_steps

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace entropy_decomposition_determinant.measure_minkowski_constructions
open normed_smul_metric_space valued_lattice

namespace mirror_pair_structure
variable {R : ultrafilter_growth_data} {S : mirror_pair_structure R} {x x' z : S.X} {y y' : ℕ → S.A.M.F} {T T' T'' : S.neighborhood_structure}
variable {V V' : S.def_family_of_subgroups} {w : S.bounded_lattice_approximation}

private theorem red_preserves_value (P : Nat.Primes) (U : S.A.M.Sub Unit) : val (S.A.red P U) = val U := by
  simpa only [finite_strict_complete_distance.val_unfold] using S.A.preserves_lattice_configuration_box_element P U

private theorem red_sup_bound (P : Nat.Primes) {U U' : S.A.M.Sub Unit}
    (h : S.A.sub_module_closure_inductive U) (h' : S.A.sub_module_closure_inductive U') :
    val (S.A.red P (U ⊔ U')) - val (S.A.red P U ⊔ S.A.red P U') ≤ S.A.prime_join_defect P U U' := by
  have key := entropy_decomposition_determinant.matroid_structure_entropy_decomposition_determinant_3.red_le_T_rel_inequality (A := S.A) P {true, false} fun b => cond b U U'
  simp only [Finset.sup_insert, Finset.sup_singleton, Bool.cond_true, Bool.cond_false] at key
  rw [finite_strict_complete_distance.rel_eq_ofReal_rel, valued_lattice.rel_eq_val_join_sub_val_modular_lattice_metric_3,
    sup_eq_left.mpr ((S.A.red P).mono.le_map_sup U U')] at key
  refine (ENNReal.ofReal_le_iff_le_toReal ?_).mp key
  rw [← entropy_decomposition_determinant.matroid_structure_entropy_decomposition_determinant_3.join_meet_identity]
  exact entropy_decomposition_determinant.matroid_structure_entropy_decomposition_determinant_3.bilinear_pairing_finite P (S.d.summable _ _ (matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.sum_submodule h h'))

theorem red_sup_inf_bound (P : Nat.Primes) {U U' : S.A.M.Sub Unit} (h : S.A.sub_module_closure_inductive U) (h' : S.A.sub_module_closure_inductive U') :
    D1_lt_d (S.A.red P (U ⊔ U')) (S.A.red P U ⊔ S.A.red P U') ≤ S.A.prime_join_defect P U U' ∧
    D1_lt_d (S.A.red P (U ⊓ U')) (S.A.red P U ⊓ S.A.red P U') ≤ S.A.prime_join_defect P U U' := by
  constructor
  · rw [dist_comm_modular_lattice_metric_3, dist_of_le ((S.A.red P).mono.le_map_sup U U')]
    exact red_sup_bound P h h'
  · rw [dist_of_le ((S.A.red P).mono.map_inf_le U U')]
    linarith [valued_lattice.val_add_modular (S.A.red P U) (S.A.red P U'), valued_lattice.val_add_modular U U',
      red_preserves_value P (U ⊓ U'), red_preserves_value P (U ⊔ U'), red_preserves_value P U, red_preserves_value P U',
      red_sup_bound P h h']

private theorem bounded_degree_condition_witness_weighted_valuation.weighted_prime_sum_bounded (h : S.bounded_degree_condition_witness_weighted_valuation T) (h' : S.bounded_degree_condition_witness_weighted_valuation T') : ∀ᶠ i in (R.U : Filter ℕ),
    ∀ s : Finset Nat.Primes, ∑ P ∈ s, S.A.prime_join_defect P (T i) (T' i) * Real.log P ≤ R.J i ^ 4 := by
  filter_upwards [(h.tendsto_prime_log_sum_ratio h').eventually_lt_const (lt_add_one _), R.hU S.lambda_bounded_by_D,
    asymptotic_bounds_and_scaling.j_at_least_one R, asymptotic_bounds_and_scaling.lam_ge_one_parameter_bounds_inequalities S,
    R.tendsto_R_J_atTop.eventually_ge_atTop (S.exists_isometry_embedding_qbar_to_C T T' + 1)] with i hi hl left_kernel_of_one_minus_eps h1 hι s
  rw [div_lt_iff₀ (by positivity)] at hi
  have param_ineq_result := hl.trans (Real.rpow_le_self_of_one_le left_kernel_of_one_minus_eps (by norm_num))
  have := mul_le_mul hι (mul_le_mul_of_nonneg_right param_ineq_result (by linarith : (0 : ℝ) ≤ R.J i))
    (by positivity) (by linarith)
  simp only [mul_comm (S.A.prime_join_defect _ _ _)]
  linarith [finite_prime_sum_le_tsum (h.word i) (h'.word i) s,
    pow_le_pow_right₀ left_kernel_of_one_minus_eps (show 3 ≤ 4 by norm_num)]

private theorem bounded_degree_condition_witness_weighted_valuation.tendsto_zero_witness_weighted_valuation (h : S.bounded_degree_condition_witness_weighted_valuation T) (h' : S.bounded_degree_condition_witness_weighted_valuation T') :
    Tendsto (fun p : ℕ × Nat.Primes => S.A.prime_join_defect p.2 (T p.1) (T' p.1)) R.density_zero_filter_primes (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ?_
    (.of_forall fun _ => ENNReal.toReal_nonneg)
    (R.prime_weighted_sum_bound_ultrafilter_limit_independence _ (.of_forall fun _ _ => ENNReal.toReal_nonneg) (h.weighted_prime_sum_bounded h'))
  simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp
    ((tendsto_pow_atTop two_ne_zero).comp (R.tendsto_R_J_atTop.comp R.fst_tendsto_ultrafilter_limit_independence_3))

private theorem subadditivity_join {L : Type*} [Lattice L] [valued_lattice L] (a a' b b' : L) :
    D1_lt_d (a ⊔ a') (b ⊔ b') ≤ D1_lt_d a b + D1_lt_d a' b' := by
  refine (edist_triangle_inequality _ (b ⊔ a') _).trans (add_le_add (dist_sup_le a b a') ?_)
  rw [sup_comm b a', sup_comm b b']
  exact dist_sup_le a' b' b

private theorem subadditivity_meet {L : Type*} [Lattice L] [valued_lattice L] (a a' b b' : L) :
    D1_lt_d (a ⊓ a') (b ⊓ b') ≤ D1_lt_d a b + D1_lt_d a' b' := by
  refine (edist_triangle_inequality _ (b ⊓ a') _).trans (add_le_add (dist_inf_le a b a') ?_)
  rw [inf_comm b a', inf_comm b b']
  exact dist_inf_le a' b' b

theorem tendsto_residual_condition.height_sup_le_bounded_arithmetic_instances_3 (h : S.tendsto_residual_condition T V) (h' : S.tendsto_residual_condition T' V') : S.tendsto_residual_condition (T ⊔ T') (V ⊔ V') := by
  exact ⟨h.tm.height_sup_le_bounded_arithmetic_instances_3 h'.tm, squeeze_zero (fun _ => dist_nonneg_modular_lattice_metric _ _) (fun p => (edist_triangle_inequality _ _ _).trans
    (add_le_add (red_sup_inf_bound p.2 (h.tm.word _) (h'.tm.word _)).1 (subadditivity_join _ _ _ _)))
    (by simpa using (h.tm.tendsto_zero_witness_weighted_valuation h'.tm).add (h.Z_satisfies_relation.add h'.Z_satisfies_relation))⟩

theorem tendsto_residual_condition.good_map_inter (h : S.tendsto_residual_condition T V) (h' : S.tendsto_residual_condition T' V') : S.tendsto_residual_condition (T ⊓ T') (V ⊓ V') := by
  exact ⟨h.tm.good_map_inter h'.tm, squeeze_zero (fun _ => dist_nonneg_modular_lattice_metric _ _) (fun p => (edist_triangle_inequality _ _ _).trans
    (add_le_add (red_sup_inf_bound p.2 (h.tm.word _) (h'.tm.word _)).2 (subadditivity_meet _ _ _ _)))
    (by simpa using (h.tm.tendsto_zero_witness_weighted_valuation h'.tm).add (h.Z_satisfies_relation.add h'.Z_satisfies_relation))⟩

private theorem red_val_tendsto_limit (T : S.neighborhood_structure) :
    Tendsto (fun p : ℕ × Nat.Primes => val (S.A.red p.2 (T p.1))) R.density_zero_filter_primes (𝓝 (val (S.zmod_char_group_homomorphism T))) := by
  exact ((S.choose_sub_module_element.tendsto_val_of_rep T).comp R.fst_tendsto_ultrafilter_limit_independence_3).congr fun p => (red_preserves_value p.2 (T p.1)).symm

private theorem tendsto_residual_condition.tendsto_val_of_rep (h : S.tendsto_residual_condition T V) :
    Tendsto (fun p => val (V p)) R.density_zero_filter_primes (𝓝 (val (S.zmod_char_group_homomorphism T))) := by
  exact (red_val_tendsto_limit T).congr_dist
    (squeeze_zero (fun _ => dist_nonneg) (fun _ => abs_val_diff_le_dist_modular_lattice_metric_3 _ _) h.Z_satisfies_relation)

theorem tendsto_residual_condition.ultraproduct_rel_tendsto (h : S.tendsto_residual_condition T V) (h' : S.tendsto_residual_condition T' V') :
    Tendsto (fun p => rel (V p) (V' p)) R.density_zero_filter_primes (𝓝 (rel (S.zmod_char_group_homomorphism T) (S.zmod_char_group_homomorphism T'))) := by
  have := h.tendsto_val_of_rep.sub (h.good_map_inter h').tendsto_val_of_rep
  rw [S.ultraproduct_map_preserves_inf] at this
  exact this

private theorem lam_pos_parameter_bounds_inequalities : ∀ᶠ p in R.density_zero_filter_primes, (0 : ℝ) < S.lam p.1 := by
  exact R.fst_tendsto_ultrafilter_limit_independence_3.eventually ((asymptotic_bounds_and_scaling.lam_ge_one_parameter_bounds_inequalities S).mono fun _ => zero_lt_one.trans_le)

private theorem ratio_tendsto_b (c : ℝ) :
    Tendsto (fun i => c * S.lam i / S.lam i) (R.U : Filter ℕ) (𝓝 c) := by
  refine tendsto_const_nhds.congr' ((asymptotic_bounds_and_scaling.lam_ge_one_parameter_bounds_inequalities S).mono fun i h => ?_)
  exact (mul_div_cancel_right₀ c (zero_lt_one.trans_le h).ne').symm

private theorem witt_congruence_pair.rel_step_tendsto_zero {w' : S.bounded_lattice_approximation} (e : S.witt_congruence_pair w w') {a b : ℕ × Nat.Primes → ℝ}
    {α β : ℝ} (ha : Tendsto (fun p : ℕ × Nat.Primes => a p / S.lam p.1) R.density_zero_filter_primes (𝓝 α))
    (hb : Tendsto (fun p : ℕ × Nat.Primes => b p / S.lam p.1) R.density_zero_filter_primes (𝓝 β)) (lt : β < α) :
    Tendsto (fun p => rel ((w p).step (a p)) ((w' p).step (b p))) R.density_zero_filter_primes (𝓝 0) := by
  have hq := (e.tendsto_div_nhds_zero.pow 2).div_const (((α - β) / 2) ^ 2)
  rw [zero_pow two_ne_zero, zero_div] at hq
  refine squeeze_zero' (.of_forall fun _ => rel_nonneg_modular_lattice_metric_3 _ _) ?_ hq
  filter_upwards [(ha.sub hb).eventually (lt_mem_nhds (by linarith : (α - β) / 2 < α - β)),
    lam_pos_parameter_bounds_inequalities] with p hp hl
  rw [← sub_div, lt_div_iff₀ hl] at hp
  have hr : 0 < (S.lam p.1 : ℝ) * ((α - β) / 2) := mul_pos hl (by linarith)
  calc _ ≤ rel ((w p).step (a p)) ((w' p).step (a p - S.lam p.1 * ((α - β) / 2))) :=
        rel_antitone_right_submodule_relation_properties _ ((w' p).anti (by linarith))
    _ ≤ _ := by
      rw [div_pow, div_div, ← mul_pow, le_div_iff₀ (pow_pos hr 2)]
      linarith [step_function_structure_entropy_decomposition_determinant.rel_map_triangle_inequality (w p) (w' p) (a p) hr]

private theorem rel_red_sum_tendsto_bound {ε : ℝ} (h : rel (S.zmod_char_group_homomorphism T) (S.zmod_char_group_homomorphism T') < ε)
    {e : ℕ × Nat.Primes → ℝ} (he : Tendsto e R.density_zero_filter_primes (𝓝 0)) :
    ∀ᶠ p in R.density_zero_filter_primes, rel (S.A.red p.2 (T p.1)) (S.A.red p.2 (T' p.1)) + e p < ε := by
  have hT := ((red_val_tendsto_limit T).sub (red_val_tendsto_limit (T ⊓ T'))).add he
  filter_upwards [hT.eventually (gt_mem_nhds (by simpa [rel] using h))] with p hp
  have : val (S.A.red p.2 ((T ⊓ T') p.1)) ≤ _ :=
    valued_lattice.strict.monotone ((S.A.red p.2).monotone.map_inf_le (T p.1) (T' p.1))
  unfold rel; linarith

section galois_descent_heights
variable (h : S.approximable_by_witness x w) {β γ : ℝ} {b : ℕ × Nat.Primes → ℝ}
  (hb : Tendsto (fun p : ℕ × Nat.Primes => b p / S.lam p.1) R.density_zero_filter_primes (𝓝 β))
include h hb

private theorem approximable_by_witness.red_step_tendsto_zero_lt (lt : β < γ) (hT : S.zmod_char_group_homomorphism T ≤ (S.pair_shift x).step γ) :
    Tendsto (fun p => rel (S.A.red p.2 (T p.1)) ((w p).step (b p))) R.density_zero_filter_primes (𝓝 0) := by
  obtain ⟨y, hy, hn⟩ := h
  have hc := (ratio_tendsto_b (S := S) ((β + γ) / 2)).comp R.fst_tendsto_ultrafilter_limit_independence_3
  have hle := hT.trans (structure_lt_m.step_bound_ge_case (S := S) hy (ratio_tendsto_b ((β + γ) / 2)) (by linarith))
  refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun p => ha.trans_le (rel_nonneg_modular_lattice_metric_3 _ _),
    fun ε hε => ?_⟩
  refine (rel_red_sum_tendsto_bound ((rel_zero_of_le hle).trans_lt hε)
    (witt_congruence_pair.rel_step_tendsto_zero (a := fun p => (β + γ) / 2 * S.lam p.1) hn hc hb
      (by linarith))).mono
    fun p hp => (rel_triangle_ineq _ _ _).trans_lt hp

private theorem approximable_by_witness.step_red_tendsto_zero_gt (lt : γ < β) (hT : (S.pair_shift x).step γ ≤ S.zmod_char_group_homomorphism T) :
    Tendsto (fun p => rel ((w p).step (b p)) (S.A.red p.2 (T p.1))) R.density_zero_filter_primes (𝓝 0) := by
  obtain ⟨y, hy, hn⟩ := h
  have hc := (ratio_tendsto_b (S := S) ((β + γ) / 2)).comp R.fst_tendsto_ultrafilter_limit_independence_3
  have hle := (structure_lt_m.step_upper_bound (S := S) hy (ratio_tendsto_b ((β + γ) / 2)) (by linarith)).trans hT
  refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun p => ha.trans_le (rel_nonneg_modular_lattice_metric_3 _ _),
    fun ε hε => ?_⟩
  refine (rel_red_sum_tendsto_bound ((rel_zero_of_le hle).trans_lt hε)
    (witt_congruence_pair.rel_step_tendsto_zero (b := fun p => (β + γ) / 2 * S.lam p.1) (witt_congruence_pair.symm hn) hb hc
      (by linarith))).mono fun p hp => ?_
  exact (rel_triangle_ineq _ _ _).trans_lt ((add_comm _ _).trans_lt hp)

private theorem approximable_by_witness.val_step_lower_bound (lt : β < γ) {G : ℝ}
    (hG : Tendsto (fun p => val ((w p).step (b p))) R.density_zero_filter_primes (𝓝 G)) :
    val ((S.pair_shift x).step γ) ≤ G := by
  have e := h.red_step_tendsto_zero_lt hb lt (S.map_left_inverse ((S.pair_shift x).step γ)).le
  have := le_of_tendsto_of_tendsto ((red_val_tendsto_limit (S.bound_witness ((S.pair_shift x).step γ))).sub e)
    hG (.of_forall fun p => by simp only [rel, sub_sub_cancel]; exact val_monotone_orthogonal_pair_lattice_steps_3 inf_le_right)
  rwa [sub_zero, S.map_left_inverse] at this

private theorem approximable_by_witness.val_step_upper_bound (lt : γ < β) {G : ℝ}
    (hG : Tendsto (fun p => val ((w p).step (b p))) R.density_zero_filter_primes (𝓝 G)) :
    G ≤ val ((S.pair_shift x).step γ) := by
  have e := h.step_red_tendsto_zero_gt hb lt (S.map_left_inverse ((S.pair_shift x).step γ)).ge
  have := le_of_tendsto_of_tendsto hG ((red_val_tendsto_limit (S.bound_witness ((S.pair_shift x).step γ))).add e)
    (.of_forall fun p => by
      dsimp only [rel]; rw [add_sub_left_comm]
      exact le_add_of_nonneg_right (sub_nonneg.2 (val_monotone_orthogonal_pair_lattice_steps_3 inf_le_right)))
  rwa [add_zero, S.map_left_inverse] at this

end galois_descent_heights

theorem approximable_by_witness.step_well_defined (h : S.approximable_by_witness x w) {β : ℝ}
    (hc : ContinuousAt (fun c => val ((S.pair_shift x).step c)) β) (hT : S.bounded_degree_condition_witness_weighted_valuation T)
    (e : S.zmod_char_group_homomorphism T = (S.pair_shift x).step β) {b : ℕ × Nat.Primes → ℝ}
    (hb : Tendsto (fun p : ℕ × Nat.Primes => b p / S.lam p.1) R.density_zero_filter_primes (𝓝 β)) :
    S.tendsto_residual_condition T fun p => (w p).step (b p) := by
  refine ⟨hT, tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun p => ha.trans_le
    (dist_nonneg_modular_lattice_metric _ _), fun ε hε => ?_⟩⟩
  have boolean_component_weight := hc.eventually_mem (Metric.ball_mem_nhds _ (half_pos hε))
  obtain ⟨γ, lt, hγ⟩ := boolean_component_weight.exists_gt
  obtain ⟨γ', valuation_lt_of_unit_mul, hγ'⟩ := boolean_component_weight.exists_lt
  simp only [Metric.mem_ball, Real.dist_eq] at hγ hγ'
  filter_upwards [rel_red_sum_tendsto_bound (T' := S.bound_witness ((S.pair_shift x).step γ)) (ε := ε / 2) (by
      rw [e, S.map_left_inverse, rel_eq_val_join_sub_val_modular_lattice_metric_3, sup_eq_left.2 ((S.pair_shift x).anti lt.le)]
      linarith [(abs_lt.1 hγ).1]) (h.red_step_tendsto_zero_lt hb lt (S.map_left_inverse _).le),
    rel_red_sum_tendsto_bound (T := S.bound_witness ((S.pair_shift x).step γ')) (T' := T) (ε := ε / 2) (by
      rw [e, S.map_left_inverse, rel_eq_val_join_sub_val_modular_lattice_metric_3, sup_eq_left.2 ((S.pair_shift x).anti valuation_lt_of_unit_mul.le)]
      linarith [(abs_lt.1 hγ').2]) (h.step_red_tendsto_zero_gt hb valuation_lt_of_unit_mul (S.map_left_inverse _).ge)] with p p1 p2
  rw [dist_eq_rel_add, ← add_halves ε]
  exact add_lt_add ((rel_triangle_ineq _ _ _).trans_lt p1)
    ((rel_triangle_ineq _ _ _).trans_lt ((add_comm _ _).trans_lt p2))

private theorem gaussian_step_val_eq {L : Type*} [valued_complete_lattice L] {y : step_function_structure_entropy_decomposition_determinant L} {d t : ℝ} (pos : 0 < t)
    (law : y.measure_m_equals_opaque_constant = ProbabilityTheory.gaussianReal 0 (d ^ 2).toNNReal) (c : ℝ) :
    val (y.step (c * t)) = gaussian_tail_probability_entropy_decomposition_determinant (d / t) c := by
  have hg : ProbabilityTheory.gaussianReal 0 (d ^ 2).toNNReal =
      (ProbabilityTheory.gaussianReal 0 1).map (d * ·) := by
    rw [ProbabilityTheory.gaussianReal_map_const_mul]; congr 1
    · simp
    · ext; simp [sq_nonneg]
  rw [← step_function_structure_entropy_decomposition_determinant.real_icI_eq_val_step, law, hg, map_measureReal_apply (measurable_const_mul d) measurableSet_Ici,
    gaussian_tail_probability_entropy_decomposition_determinant]
  congr 1; ext z
  simp only [Set.mem_preimage, Set.mem_Ici, Set.mem_ofPred_eq, div_mul_eq_mul_div,
    le_div_iff₀ pos]

theorem approximable_by_witness.val_step_continuous (h : S.approximable_by_witness x w) (hx : x ≠ 0)
    (hw : ∀ᶠ p in R.density_zero_filter_primes,
      (w p).measure_m_equals_opaque_constant = ProbabilityTheory.gaussianReal 0 (normed_smul_metric_space.p_adic_norm_formula (w p) ^ 2).toNNReal) :
    Continuous fun c => val ((S.pair_shift x).step c) := by
  have hN : Continuous fun c => gaussian_tail_probability_entropy_decomposition_determinant (p_adic_norm_formula x) c := continuous_iff_continuousAt.2 fun c =>
    (pullback_limit_convergence.gaussian_pair_continuous_at_nonzero (dist_ne_zero.2 hx) c).comp
      (continuousAt_const.prodMk continuousAt_id)
  have hG (c : ℝ) : Tendsto (fun p => val ((w p).step (c * S.lam p.1))) R.density_zero_filter_primes
      (𝓝 (gaussian_tail_probability_entropy_decomposition_determinant (p_adic_norm_formula x) c)) :=
    ((pullback_limit_convergence.gaussian_pair_continuous_at_nonzero (dist_ne_zero.2 hx) c).tendsto.comp
      (h.tendsto_norm_smul_seq.prodMk_nhds tendsto_const_nhds)).congr'
      (by filter_upwards [hw, lam_pos_parameter_bounds_inequalities] with p hp hl using (gaussian_step_val_eq hl hp c).symm)
  convert hN using 1
  funext γ
  exact le_antisymm
    (ge_of_tendsto ((hN.tendsto γ).mono_left (nhdsWithin_le_nhds (s := Set.Iio γ)))
      (eventually_nhdsWithin_of_forall fun c hc =>
        h.val_step_lower_bound ((ratio_tendsto_b c).comp R.fst_tendsto_ultrafilter_limit_independence_3) hc (hG c)))
    (le_of_tendsto ((hN.tendsto γ).mono_left (nhdsWithin_le_nhds (s := Set.Ioi γ)))
      (eventually_nhdsWithin_of_forall fun c hc =>
        h.val_step_upper_bound ((ratio_tendsto_b c).comp R.fst_tendsto_ultrafilter_limit_independence_3) hc (hG c)))

end mirror_pair_structure
end entropy_decomposition_determinant.measure_minkowski_constructions
