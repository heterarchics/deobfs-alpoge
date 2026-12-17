module

public import Proofs.prime_log_defect_sum
public import Proofs.asymptotic_closeness_valuation
import Proofs.matrix_det_submodule_weight
import Proofs.gaussian_measure_props
import Proofs.ultrafilter_asymptotic_scaling
import Proofs.distinguished_subset

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace entropy_decomposition_determinant.measure_minkowski_constructions
open normed_smul_metric_space valued_lattice

namespace ramification_data_hahn_series_order_ramification
variable {R : ultrafilter_growth_data} {S : ramification_data_hahn_series_order_ramification R} {x x' z : S.X} {y y' : ℕ → S.A.M.F} {T T' T'' : S.degree_bound_structure}
variable {V V' : S.def_family_of_subgroups} {w : S.bounded_lattice_approximation}

private theorem zmod_lift_val_is_mod (P : Nat.Primes) (U : S.A.M.Sub Unit) : val (S.A.red P U) = val U := S.A.preserves_lattice_configuration_box_element P U

private theorem reduction_join_subadditivity (P : Nat.Primes) {U U' : S.A.M.Sub Unit} (h : S.A.sub_module_closure_inductive U) (h' : S.A.sub_module_closure_inductive U') :
    val (S.A.red P (U ⊔ U')) - val (S.A.red P U ⊔ S.A.red P U') ≤ S.A.prime_join_defect P U U' := by
  have fin := adelic_structure.bilinear_pairing_finite P
    (S.d.summable (Matrix.fromCols (1 : Matrix Unit Unit ℤ) 1) _ (adelic_structure.vanishing_product h h'))
  have cast : ∀ (K : Type) [CommRing K],
      matrix_map_int_to_ring K (Matrix.fromCols (1 : Matrix Unit Unit ℤ) (1 : Matrix Unit Unit ℤ)) = Matrix.fromCols 1 1 :=
    fun K _ => by ext i (j | j) <;> simp
  obtain ⟨le, index⟩ := S.A.transfer_map_matrix_compatibility P (Matrix.fromCols (1 : Matrix Unit Unit ℤ) 1) (adelic_structure.sub_equiv_congr U U')
  have bound := ENNReal.toReal_mono fin index
  rw [finite_strict_complete_distance.rel_toReal_eq_rank_sub le, ← adelic_structure.smith_invariant_to_real, ← adelic_structure.adic_val_eq_smith_invariant_identity] at bound
  simpa only [adelic_structure.sub_equiv_congr, cast, S.A.transfer_map_commutes_with_sup, matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_fromCols, matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_one, finite_strict_complete_distance.val_unfold] using bound

theorem reduction_lattice_error_bound (P : Nat.Primes) {U U' : S.A.M.Sub Unit} (h : S.A.sub_module_closure_inductive U) (h' : S.A.sub_module_closure_inductive U') :
    join_meet_val_diff (S.A.red P (U ⊔ U')) (S.A.red P U ⊔ S.A.red P U') ≤ S.A.prime_join_defect P U U' ∧
    join_meet_val_diff (S.A.red P (U ⊓ U')) (S.A.red P U ⊓ S.A.red P U') ≤ S.A.prime_join_defect P U U' := by
  have bound := reduction_join_subadditivity P h h'
  rw [dist_comm_modular_lattice_metric_2, dist_eq_rank_sub ((S.A.red P).mono.le_map_sup U U'), dist_eq_rank_sub ((S.A.red P).mono.map_inf_le U U')]
  refine ⟨bound, ?_⟩
  have above := val_add_lattice U U'
  have below := val_add_lattice (S.A.red P U) (S.A.red P U')
  simp only [zmod_lift_val_is_mod] at bound below ⊢
  linarith

private theorem bounded_degree_condition_witness_weighted_valuation.log_sum_bounded_by_fourth_power (h : S.bounded_degree_condition_witness_weighted_valuation T) (h' : S.bounded_degree_condition_witness_weighted_valuation T') : ∀ᶠ i in (R.U : Filter ℕ),
    ∀ s : Finset Nat.Primes, ∑ P ∈ s, S.A.prime_join_defect P (T i) (T' i) * Real.log P ≤ R.J i ^ 4 := by
  filter_upwards [(h.prime_sum_limit_formula h').eventually_le_const (lt_add_one _), asymptotic_bounds_and_scaling.lam_ge_one_parameter_bounds_inequalities S, asymptotic_bounds_and_scaling.j_at_least_one R,
    R.hU S.lam_bound_exp, (R.left_kernel_of_one_minus_eps.mono_left R.hU).eventually_ge_atTop (S.integral_closure_inclusion_hom T T' + 1)] with i hi one left_kernel_of_one_minus_eps range sigma_tendsto_at_top s
  have lam : (S.lam i : ℝ) ≤ R.J i :=
    le_trans range ((Real.rpow_le_rpow_of_exponent_le left_kernel_of_one_minus_eps (by norm_num)).trans_eq (Real.rpow_one _))
  rw [div_le_iff₀ (by positivity)] at hi
  calc ∑ P ∈ s, S.A.prime_join_defect P (T i) (T' i) * Real.log P
      = ∑ P ∈ s, Real.log P * S.A.prime_join_defect P (T i) (T' i) := Finset.sum_congr rfl fun _ _ => mul_comm _ _
    _ ≤ (S.integral_closure_inclusion_hom T T' + 1) * (S.lam i * R.J i) := (finite_sum_le_tsum (h.word i) (h'.word i) s).trans hi
    _ ≤ R.J i * (R.J i * R.J i) := by gcongr
    _ = R.J i ^ 3 := by ring
    _ ≤ R.J i ^ 4 := pow_le_pow_right₀ left_kernel_of_one_minus_eps (by norm_num)

private theorem bounded_degree_condition_witness_weighted_valuation.weight_ratio_tends_to_zero (h : S.bounded_degree_condition_witness_weighted_valuation T) (h' : S.bounded_degree_condition_witness_weighted_valuation T') :
    Tendsto (fun p : ℕ × Nat.Primes => S.A.prime_join_defect p.2 (T p.1) (T' p.1)) R.density_zero_filter_primes (𝓝 0) := by
  have nonneg : ∀ i P, 0 ≤ S.A.prime_join_defect P (T i) (T' i) := fun _ _ => ENNReal.toReal_nonneg
  have top := (tendsto_pow_atTop two_ne_zero).comp ((R.left_kernel_of_one_minus_eps.mono_left R.hU).comp R.fst_tendsto_ultrafilter_nat)
  exact squeeze_zero' (.of_forall fun _ => nonneg _ _)
    (R.log_sum_bound_prime_subtype _ (.of_forall nonneg) (h.log_sum_bounded_by_fourth_power h')) (tendsto_const_nhds.div_atTop top)

private theorem subadditivity_join {L : Type*} [Lattice L] [valued_lattice L] (a a' b b' : L) :
    join_meet_val_diff (a ⊔ a') (b ⊔ b') ≤ join_meet_val_diff a b + join_meet_val_diff a' b' := by
  have right := dist_sup_le_dist a' b' b
  rw [sup_comm a', sup_comm b'] at right
  linarith [triangle_inequality_relation (a ⊔ a') (b ⊔ a') (b ⊔ b'), dist_sup_le_dist a b a']

private theorem subadditivity_meet {L : Type*} [Lattice L] [valued_lattice L] (a a' b b' : L) :
    join_meet_val_diff (a ⊓ a') (b ⊓ b') ≤ join_meet_val_diff a b + join_meet_val_diff a' b' := by
  have right := dist_inf_le_dist a' b' b
  rw [inf_comm a', inf_comm b'] at right
  linarith [triangle_inequality_relation (a ⊓ a') (b ⊓ a') (b ⊓ b'), dist_inf_le_dist a b a']

theorem structure_T_V_tendsto_convergence.sup_2 (h : S.structure_T_V_tendsto_convergence T V) (h' : S.structure_T_V_tendsto_convergence T' V') : S.structure_T_V_tendsto_convergence (T ⊔ T') (V ⊔ V') := by
  refine ⟨h.tm.sup_2 h'.tm, squeeze_zero (fun _ => symmetric_rel_nonneg _ _) (fun p => ?_)
    (by simpa using (h.tm.weight_ratio_tends_to_zero h'.tm).add (h.of_target.add h'.of_target))⟩
  exact (triangle_inequality_relation _ _ _).trans
    (add_le_add (reduction_lattice_error_bound p.2 (h.tm.word p.1) (h'.tm.word p.1)).1 (subadditivity_join _ _ _ _))

theorem structure_T_V_tendsto_convergence.combine_2 (h : S.structure_T_V_tendsto_convergence T V) (h' : S.structure_T_V_tendsto_convergence T' V') : S.structure_T_V_tendsto_convergence (T ⊓ T') (V ⊓ V') := by
  refine ⟨h.tm.combine_2 h'.tm, squeeze_zero (fun _ => symmetric_rel_nonneg _ _) (fun p => ?_)
    (by simpa using (h.tm.weight_ratio_tends_to_zero h'.tm).add (h.of_target.add h'.of_target))⟩
  exact (triangle_inequality_relation _ _ _).trans
    (add_le_add (reduction_lattice_error_bound p.2 (h.tm.word p.1) (h'.tm.word p.1)).2 (subadditivity_meet _ _ _ _))

private theorem red_val_tends_to_limit (T : S.degree_bound_structure) :
    Tendsto (fun p : ℕ × Nat.Primes => val (S.A.red p.2 (T p.1))) R.density_zero_filter_primes (𝓝 (val (S.mk_word T))) :=
  ((S.lattice_hom_data.tendsto_val T).comp R.fst_tendsto_ultrafilter_nat).congr fun p => (zmod_lift_val_is_mod p.2 _).symm

private theorem structure_T_V_tendsto_convergence.tendsto_val (h : S.structure_T_V_tendsto_convergence T V) : Tendsto (fun p => val (V p)) R.density_zero_filter_primes (𝓝 (val (S.mk_word T))) :=
  (red_val_tends_to_limit T).congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun _ => abs_val_diff_le_dist_modular_lattice_metric_2 _ _) h.of_target)

theorem structure_T_V_tendsto_convergence.tendsto_rel_of_tendsto_submodule_emetric_space_2 (h : S.structure_T_V_tendsto_convergence T V) (h' : S.structure_T_V_tendsto_convergence T' V') :
    Tendsto (fun p => rel (V p) (V' p)) R.density_zero_filter_primes (𝓝 (rel (S.mk_word T) (S.mk_word T'))) := by
  simp only [rel_eq_val_join_sub_val_modular_lattice_metric_2, ← lattice_hom_map_sup]
  exact (h.sup_2 h').tendsto_val.sub h'.tendsto_val

private theorem lam_pos_parameter_bounds_inequalities : ∀ᶠ p in R.density_zero_filter_primes, (0 : ℝ) < S.lam p.1 :=
  R.fst_tendsto_ultrafilter_nat.eventually ((asymptotic_bounds_and_scaling.lam_tendsto_at_top_asymptotic_bounds_and_scaling S).eventually_gt_atTop 0)

private theorem add_const_tendsto_atTop (c : ℝ) : Tendsto (fun i => c * S.lam i / S.lam i) (R.U : Filter ℕ) (𝓝 c) :=
  tendsto_const_nhds.congr' (((asymptotic_bounds_and_scaling.lam_tendsto_at_top_asymptotic_bounds_and_scaling S).eventually_gt_atTop 0).mono fun _ pos =>
    (mul_div_cancel_right₀ c pos.ne').symm)

private theorem witt_congruence_pair.step_rel_tends_to_zero_when_beta_lt_alpha {w' : S.bounded_lattice_approximation} (e : S.witt_congruence_pair w w') {a b : ℕ × Nat.Primes → ℝ} {α β : ℝ}
    (ha : Tendsto (fun p : ℕ × Nat.Primes => a p / S.lam p.1) R.density_zero_filter_primes (𝓝 α))
    (hb : Tendsto (fun p : ℕ × Nat.Primes => b p / S.lam p.1) R.density_zero_filter_primes (𝓝 β)) (lt : β < α) :
    Tendsto (fun p => rel ((w p).step (a p)) ((w' p).step (b p))) R.density_zero_filter_primes (𝓝 0) := by
  have distance_p1X_2L := ha.sub hb
  have lim := (e.tendsto_div_nhds_zero.div distance_p1X_2L (sub_pos.2 lt).ne').pow 2
  rw [zero_div, zero_pow two_ne_zero] at lim
  refine squeeze_zero' (.of_forall fun _ => rel_nonneg_modular_lattice_metric_2 _ _) ?_ lim
  filter_upwards [distance_p1X_2L.eventually_const_lt (sub_pos.2 lt), lam_pos_parameter_bounds_inequalities (S := S)] with p hp pos
  rw [← sub_div, div_pos_iff_of_pos_right pos] at hp
  have trace_inequality_monotone := step_function_structure_entropy_decomposition_determinant.step_distance_lower_bound (w p) (w' p) (a p) hp
  rw [sub_sub_cancel, ← le_div_iff₀' (by positivity), ← div_pow] at trace_inequality_monotone
  rwa [Pi.div_apply, ← sub_div, div_div_div_cancel_right₀ pos.ne']

section galois_descent_heights
variable (h : S.valuation_compatibility_lattice_reduction_main x w) {β γ : ℝ} {b : ℕ × Nat.Primes → ℝ}
  (hb : Tendsto (fun p : ℕ × Nat.Primes => b p / S.lam p.1) R.density_zero_filter_primes (𝓝 β))
include h hb

private theorem valuation_compatibility_lattice_reduction_main.red_step_rel_tends_to_zero_beta_lt_gamma (lt : β < γ) (hT : S.mk_word T ≤ (S.pair_shift x).step γ) :
    Tendsto (fun p => rel (S.A.red p.2 (T p.1)) ((w p).step (b p))) R.density_zero_filter_primes (𝓝 0) := by
  obtain ⟨y, hy, e⟩ := h
  obtain ⟨c, low, high⟩ := exists_between lt
  have first := (S.lattice_hom_data.cls_le_iff_tendsto_rel_zero.1 (hT.trans (homogeneous_eval_membership_relation.step_ge_of_ratio_limit_lt hy (add_const_tendsto_atTop c) high))).comp R.fst_tendsto_ultrafilter_nat
  have second := witt_congruence_pair.step_rel_tends_to_zero_when_beta_lt_alpha e ((add_const_tendsto_atTop c).comp R.fst_tendsto_ultrafilter_nat) hb low
  refine squeeze_zero (fun _ => rel_nonneg_modular_lattice_metric_2 _ _) (fun p => ?_) (by simpa using first.add second)
  exact (rel_triangle_inequality_modular_lattice_metric_3 _ _ _).trans (add_le_add (rel_le_of_monotone_val_preserving (S.A.red p.2).mono (zmod_lift_val_is_mod p.2) _ _) le_rfl)

private theorem valuation_compatibility_lattice_reduction_main.step_red_rel_tends_to_zero_gamma_lt_beta (lt : γ < β) (hT : (S.pair_shift x).step γ ≤ S.mk_word T) :
    Tendsto (fun p => rel ((w p).step (b p)) (S.A.red p.2 (T p.1))) R.density_zero_filter_primes (𝓝 0) := by
  obtain ⟨y, hy, e⟩ := h
  have first := witt_congruence_pair.step_rel_tends_to_zero_when_beta_lt_alpha (witt_congruence_pair.symm e) hb ((add_const_tendsto_atTop γ).comp R.fst_tendsto_ultrafilter_nat) lt
  have second := (S.lattice_hom_data.cls_le_iff_tendsto_rel_zero.1 ((homogeneous_eval_membership_relation.step_le_of_ratio_limit_le hy (add_const_tendsto_atTop γ) le_rfl).trans hT)).comp R.fst_tendsto_ultrafilter_nat
  refine squeeze_zero (fun _ => rel_nonneg_modular_lattice_metric_2 _ _) (fun p => ?_) (by simpa using first.add second)
  exact (rel_triangle_inequality_modular_lattice_metric_3 _ _ _).trans (add_le_add le_rfl (rel_le_of_monotone_val_preserving (S.A.red p.2).mono (zmod_lift_val_is_mod p.2) _ _))

private theorem valuation_compatibility_lattice_reduction_main.step_val_lower_bound_beta_lt_gamma (lt : β < γ) {G : ℝ}
    (hG : Tendsto (fun p => val ((w p).step (b p))) R.density_zero_filter_primes (𝓝 G)) : val ((S.pair_shift x).step γ) ≤ G := by
  have lim := hG.add (h.red_step_rel_tends_to_zero_beta_lt_gamma hb lt (S.lattice_hom_section _).le)
  rw [add_zero] at lim
  rw [← S.lattice_hom_section ((S.pair_shift x).step γ)]
  refine le_of_tendsto_of_tendsto' (red_val_tends_to_limit _) lim fun p => ?_
  exact sub_le_iff_le_add'.1 ((val_diff_eq_rel_diff _ _).trans_le (sub_le_self _ (rel_nonneg_modular_lattice_metric_2 _ _)))

private theorem valuation_compatibility_lattice_reduction_main.step_val_upper_bound_gamma_lt_beta (lt : γ < β) {G : ℝ}
    (hG : Tendsto (fun p => val ((w p).step (b p))) R.density_zero_filter_primes (𝓝 G)) : G ≤ val ((S.pair_shift x).step γ) := by
  have lim := (red_val_tends_to_limit (S.preimage_2 ((S.pair_shift x).step γ))).add (h.step_red_rel_tends_to_zero_gamma_lt_beta hb lt (S.lattice_hom_section _).ge)
  rw [add_zero, S.lattice_hom_section] at lim
  refine le_of_tendsto_of_tendsto' hG lim fun p => ?_
  exact sub_le_iff_le_add'.1 ((val_diff_eq_rel_diff _ _).trans_le (sub_le_self _ (rel_nonneg_modular_lattice_metric_2 _ _)))

end galois_descent_heights

private theorem red_rel_plus_error_lt_epsilon {ε : ℝ} (h : rel (S.mk_word T) (S.mk_word T') < ε) {e : ℕ × Nat.Primes → ℝ}
    (he : Tendsto e R.density_zero_filter_primes (𝓝 0)) :
    ∀ᶠ p in R.density_zero_filter_primes, rel (S.A.red p.2 (T p.1)) (S.A.red p.2 (T' p.1)) + e p < ε := by
  have lim := ((S.lattice_hom_data.tendsto_rel_of_tendsto_submodule_emetric_space_2 T T').comp R.fst_tendsto_ultrafilter_nat).add he
  rw [add_zero] at lim
  exact (lim.eventually_lt_const h).mono fun p hp =>
    (add_le_add (rel_le_of_monotone_val_preserving (S.A.red p.2).mono (zmod_lift_val_is_mod p.2) _ _) le_rfl).trans_lt hp

theorem valuation_compatibility_lattice_reduction_main.from_step_convergence (h : S.valuation_compatibility_lattice_reduction_main x w) {β : ℝ} (hc : ContinuousAt (fun c => val ((S.pair_shift x).step c)) β) (hT : S.bounded_degree_condition_witness_weighted_valuation T)
    (e : S.mk_word T = (S.pair_shift x).step β) {b : ℕ × Nat.Primes → ℝ}
    (hb : Tendsto (fun p : ℕ × Nat.Primes => b p / S.lam p.1) R.density_zero_filter_primes (𝓝 β)) :
    S.structure_T_V_tendsto_convergence T fun p => (w p).step (b p) := by
  have drop : ∀ {a c : ℝ}, c ≤ a → rel ((S.pair_shift x).step c) ((S.pair_shift x).step a) =
      val ((S.pair_shift x).step c) - val ((S.pair_shift x).step a) := fun le => by
    rw [rel, inf_eq_right.2 ((S.pair_shift x).anti le)]
  refine ⟨hT, ?_⟩
  simp only [symmetric_rel_decomposition]
  rw [← add_zero 0]
  refine Tendsto.add (tendsto_order.2 ⟨fun ε hε => .of_forall fun _ => hε.trans_le (rel_nonneg_modular_lattice_metric_2 _ _), fun ε hε => ?_⟩)
    (tendsto_order.2 ⟨fun ε hε => .of_forall fun _ => hε.trans_le (rel_nonneg_modular_lattice_metric_2 _ _), fun ε hε => ?_⟩)
  ·
    obtain ⟨γ, of_target, lt⟩ := (((hc.eventually (lt_mem_nhds (sub_lt_self _ hε))).filter_mono
      nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Set.Ioi β))).exists
    have small : rel (S.mk_word T) (S.mk_word (S.preimage_2 ((S.pair_shift x).step γ))) < ε := by
      rw [e, S.lattice_hom_section, drop (le_of_lt lt)]
      linarith
    filter_upwards [red_rel_plus_error_lt_epsilon small (h.red_step_rel_tends_to_zero_beta_lt_gamma hb lt (S.lattice_hom_section _).le)] with p hp
    exact (rel_triangle_inequality_modular_lattice_metric_3 _ _ _).trans_lt hp
  ·
    obtain ⟨γ, of_target, lt⟩ := (((hc.eventually (gt_mem_nhds (lt_add_of_pos_right _ hε))).filter_mono
      nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Set.Iio β))).exists
    have small : rel (S.mk_word (S.preimage_2 ((S.pair_shift x).step γ))) (S.mk_word T) < ε := by
      rw [e, S.lattice_hom_section, drop (le_of_lt lt)]
      linarith
    filter_upwards [red_rel_plus_error_lt_epsilon small (h.step_red_rel_tends_to_zero_gamma_lt_beta hb lt (S.lattice_hom_section _).ge)] with p hp
    exact (rel_triangle_inequality_modular_lattice_metric_3 _ _ _).trans_lt ((add_comm _ _).trans_lt hp)

private theorem gaussian_step_value_rational_projection_lattice_bounds {L : Type*} [valued_complete_lattice L] {y : step_function_structure_entropy_decomposition_determinant L} {d t : ℝ} (pos : 0 < t)
    (law : y.C_measure_equals = ProbabilityTheory.gaussianReal 0 (d ^ 2).toNNReal) (c : ℝ) :
    val (y.step (c * t)) = gaussian_tail_probability_entropy_decomposition_determinant (d / t) c := by
  have scale := ProbabilityTheory.gaussianReal_map_const_mul (μ := 0) (v := 1) d
  rw [mul_zero, mul_one, ← Real.toNNReal_of_nonneg (sq_nonneg d)] at scale
  rw [← step_function_structure_entropy_decomposition_determinant.real_icI_eq_val_step, law, ← scale, map_measureReal_apply (by fun_prop) measurableSet_Ici, gaussian_tail_probability_entropy_decomposition_determinant]
  congr 1
  ext a
  simp only [Set.mem_preimage, Set.mem_Ici, Set.mem_ofPred_eq, div_mul_eq_mul_div, le_div_iff₀ pos]

theorem valuation_compatibility_lattice_reduction_main.continuous_step_function_of_gaussian_process (h : S.valuation_compatibility_lattice_reduction_main x w) (hx : x ≠ 0)
    (hw : ∀ᶠ p in R.density_zero_filter_primes, (w p).C_measure_equals = ProbabilityTheory.gaussianReal 0 (normed_smul_metric_space.norm_from_origin (w p) ^ 2).toNNReal) :
    Continuous fun c => val ((S.pair_shift x).step c) := by
  have ne : norm_from_origin x ≠ 0 := fun e => hx (dist_eq_zero.1 e)
  have cont : Continuous (gaussian_tail_probability_entropy_decomposition_determinant (norm_from_origin x)) := continuous_iff_continuousAt.2 fun c =>
    (pullback_limit_convergence.continuous_at_parametrized_function ne c).comp (f := fun c => (norm_from_origin x, c)) (by fun_prop)
  have level : ∀ c : ℝ, Tendsto (fun p : ℕ × Nat.Primes => c * S.lam p.1 / S.lam p.1) R.density_zero_filter_primes (𝓝 c) :=
    fun c => (add_const_tendsto_atTop c).comp R.fst_tendsto_ultrafilter_nat
  have lim : ∀ c, Tendsto (fun p => val ((w p).step (c * S.lam p.1))) R.density_zero_filter_primes (𝓝 (gaussian_tail_probability_entropy_decomposition_determinant (norm_from_origin x) c)) := fun c => by
    refine ((pullback_limit_convergence.continuous_at_parametrized_function ne c).tendsto.comp (h.tendsto_evaluation_at_limit.prodMk_nhds tendsto_const_nhds)).congr' ?_
    filter_upwards [hw, lam_pos_parameter_bounds_inequalities (S := S)] with p law pos
    exact (gaussian_step_value_rational_projection_lattice_bounds pos law c).symm
  refine cont.congr fun γ => le_antisymm
    (le_of_tendsto ((cont.tendsto γ).mono_left (nhdsWithin_le_nhds (s := Set.Ioi γ))) ?_)
    (ge_of_tendsto ((cont.tendsto γ).mono_left (nhdsWithin_le_nhds (s := Set.Iio γ))) ?_)
  · filter_upwards [self_mem_nhdsWithin] with c hc
    exact h.step_val_upper_bound_gamma_lt_beta (level c) hc (lim c)
  · filter_upwards [self_mem_nhdsWithin] with c hc
    exact h.step_val_lower_bound_beta_lt_gamma (level c) hc (lim c)

end ramification_data_hahn_series_order_ramification
end entropy_decomposition_determinant.measure_minkowski_constructions
