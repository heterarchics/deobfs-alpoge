module

public import Proofs.gaction_filtration_linear_map
public import Proofs.submodule_index_structure
public import Proofs.gauss_sum_embedding
import Proofs.one_point_embedding_data
import Proofs.distinguished_subset_steps
import Proofs.step_function_convolution_2

@[expose] public section

open Filter Topology
open scoped BigOperators NNReal
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.frobenius_manin_step_functions
open matrix_step_filtration_foundations finite_strict_complete_distance normed_smul_metric_space entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.probabilistic_independence_bounds.filtration_bounds_and_binomial_weights

section Limits
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K}

theorem relation_limit_preservation {A : M.Sub Unit} {x : ℕ → M.F} {x₀ : M.F} (hx : Tendsto x atTop (𝓝 x₀))
    {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0)) {a : ℝ}
    (h : ∀ᶠ n in atTop, valued_lattice.rel A ((x n).step a) ≤ ε n) : A ≤ x₀.step a := by
  rw [x₀.left a]
  refine le_iInf₂ fun c hc => valued_lattice.le_of_rel_nonpos_modular_lattice_metric_3 ?_
  have lim : Tendsto (fun n => ε n + dist (x n) x₀ ^ 2 / (a - c) ^ 2) atTop (𝓝 0) := by
    simpa using hε.add (((tendsto_iff_dist_tendsto_zero.1 hx).pow 2).div_const _)
  refine ge_of_tendsto lim (h.mono fun n hn => ?_)
  have hs := step_function_structure_entropy_decomposition_determinant.rel_map_triangle_inequality (x n) x₀ a (sub_pos.2 hc)
  rw [sub_sub_cancel, ← le_div_iff₀' (pow_pos (sub_pos.2 hc) 2)] at hs
  linarith [valued_lattice.rel_triangle_ineq A ((x n).step a) (x₀.step c)]

theorem tendsto_scaled_to_x_teichmuller_eval_continuity_3 {z : M.F} (hz : ∀ a, z.step a = z.step (⌈a⌉ : ℤ)) :
    Tendsto (fun R : ℕ => dist (trunc_id_of_bounded R z) z) atTop (𝓝 0) := by
  have e (R : ℕ) : trunc_id_of_bounded R z = z.is_rat_trunc R := step_function_structure_entropy_decomposition_determinant.ext (funext fun a => by
    have k (m : ℤ) : ((⌈a⌉ : ℤ) : ℝ) ≤ m ↔ a ≤ m := by rw [Int.cast_le, Int.ceil_le]
    simp only [trunc_id_of_bounded, step_function_structure_entropy_decomposition_determinant.ceil_shift_step_eq, step_function_structure_entropy_decomposition_determinant.restrict_step_eq_ite, sub_zero, div_one, one_mul, zero_add,
      NNReal.coe_natCast, ← hz a, ← Int.cast_natCast (R := ℝ), ← Int.cast_neg, k])
  simpa only [e, dist_comm] using step_function_structure_entropy_decomposition_determinant.shift_approximates_x z

theorem measure_tail_tendsto_zero (G : orthogonal_decomposition_probabilistic_independence_bounds M) :
    Tendsto (fun R : ℕ => finite_strict_complete_distance.rank_in_subset (1 - G.probability_x (Set.Icc (-R : ℤ) R))) atTop (𝓝 0) := by
  have e (R : ℕ) : G.probability_x (Set.Icc (-R : ℤ) R) = ∑ i ∈ Finset.Icc (-R : ℤ) R, G.π i :=
    G.right_cancellation_generators fun l => by simp only [G.indicator_pi_mul_pi, sum_projection_times_single, Finset.mem_Icc, Set.mem_Icc]
  simp only [e]
  exact G.trace_complement_tendsto_zero.comp (tendsto_atTop_finset_of_monotone
    (fun R S h => Finset.Icc_subset_Icc (by omega) (by omega)) fun i =>
      ⟨i.natAbs, by simp only [Finset.mem_Icc]; omega⟩)

theorem relation_bound_by_complement_measure {u e : M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra} {P B : M.Sub Unit}
    (h : ∀ v ∈ submodule_of_sub P, e.1 v = v → u.1 v ∈ submodule_of_sub B) :
    valued_lattice.rel (P.sub_map_by_endomorphism u : M.Sub Unit) B ≤ finite_strict_complete_distance.rank_in_subset (1 - e) := by
  have h₁ := pairing_bound_by_card_norm u (inf_le_left (b := matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_by_endomorphism (1 - e) ⊥)) (P' := B) (B := ⊥) <| by
    rintro _ ⟨x, ⟨hxP, hx⟩, rfl⟩
    have h0 := congrFun ((Submodule.mem_bot K).1 hx) ()
    simp [sub_eq_zero] at h0
    exact le_sup_left (a := B) (submodule_unit_apply.2 (h _ (submodule_unit_apply.1 hxP) h0.symm))
  have h₃ : is_pow_of_succ (P.sub_map_by_endomorphism (1 - e) : M.Sub Unit) ≤ finite_strict_complete_distance.rank_in_subset (1 - e) :=
    rank_monotone_in_naturals (matroid_structure_entropy_decomposition_determinant_4.Sub.monotone_in_sub_submodule_rank_support _ le_top)
  linarith [rank_decompose_via_hom (1 - e) P, rank_bot_zero (M := M) (ι := Unit)]
end Limits

variable {p : ℕ} [Fact p.Prime] {M : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)}

@[simp] theorem moeb_at_zero (a b c : M.F) : three_branch_moment_function a b c ((0 : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) = a := by
  simp [three_branch_moment_function]
@[simp] theorem moeb_at_one (a b c : M.F) : three_branch_moment_function a b c ((1 : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) = b := by
  simp [three_branch_moment_function]
@[simp] theorem moeb_at_infinity (a b c : M.F) : three_branch_moment_function a b c OnePoint.infty = c := by
  simp [three_branch_moment_function]

theorem mem_finset_iff_eq_zero_one_infty {v : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)} :
    v ∈ three_point_finset p ↔ v = (0 : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) ∨ v = (1 : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) ∨ v = OnePoint.infty := by
  simp [three_point_finset]

theorem onepoint_sum_expansion (f : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) → ℝ) :
    ∑ v ∈ three_point_finset p, f v = f (0 : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) + f (1 : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) + f OnePoint.infty := by
  simp [three_point_finset, add_assoc]

theorem eval_triv_three_eq_pair (T : triple_complementary_flag M) (t : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) :
    limit_of_frobenius_twists p (three_point_finset p) (three_branch_moment_function T.x₀ T.x₁ T.x') t = T.choose_bounded_ideal_data.mk_step_function_data.support_pair (t, 1) := by
  refine zeta_equals_divisor_eval_general p _ _ _ T.choose_bounded_ideal_data ![(0 : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p), OnePoint.infty, (1 : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)] (fun v => ?_)
    (fun v => ?_) fun v => ?_
  · simp [mem_finset_iff_eq_zero_one_infty, Fin.exists_fin_succ, eq_comm, or_assoc, or_comm, or_left_comm]
  · fin_cases v <;> simp [matrix_step_function_data_structure.integral_step_def, triple_complementary_flag.choose_bounded_ideal_data, triple_complementary_flag.threshold_Y_S, def_height_bounds_and_constructions_3]
  · fin_cases v <;> simp [triple_complementary_flag.choose_bounded_ideal_data]

theorem eval_triv_three_lipschitz (a b c a' b' c' : M.F) (s : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) :
    dist (limit_of_frobenius_twists p (three_point_finset p) (three_branch_moment_function a b c) s) (limit_of_frobenius_twists p (three_point_finset p) (three_branch_moment_function a' b' c') s) ≤
      dist a a' + dist b b' + dist c c' := by
  exact (sum_dist_le_sum_dist p _ _ _ s).trans_eq (by simp [onepoint_sum_expansion])

theorem eval_triv_three_step_shift {a b c a' b' c' : M.F} {α β γ : ℝ} (ha : ∀ r, a.step r ≤ a'.step (r - α))
    (hb : ∀ r, b.step r ≤ b'.step (r - β)) (hc : ∀ r, c.step r ≤ c'.step (r - γ))
    (s : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) (r : ℝ) :
    (limit_of_frobenius_twists p (three_point_finset p) (three_branch_moment_function a b c) s).step r ≤
      (limit_of_frobenius_twists p (three_point_finset p) (three_branch_moment_function a' b' c') s).step (r - (α + β + γ)) := by
  classical
  let w : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) → ℝ := fun v =>
    if v = (0 : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) then α else if v = (1 : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) then β else γ
  rw [show α + β + γ = ∑ v ∈ three_point_finset p, w v by simp [onepoint_sum_expansion, w], ← step_function_structure_entropy_decomposition_determinant.shift_step_eq_translate,
    ← sum_linear_map]
  refine sum_step_monotone _ _ _ _ _ (fun v boolean_component_weight a => ?_) r
  rcases mem_finset_iff_eq_zero_one_infty.1 boolean_component_weight with rfl | rfl | rfl <;> simp [w, ha, hb, hc]

theorem eval_triv_three_frobenius (a b c : M.F) (e : ℕ) (t : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) :
    limit_of_frobenius_twists p (three_point_finset p) (three_branch_moment_function ((p : ℝ≥0) ^ e • a) ((p : ℝ≥0) ^ e • b) ((p : ℝ≥0) ^ e • c)) t =
      (p : ℝ≥0) ^ e • limit_of_frobenius_twists p (three_point_finset p) (three_branch_moment_function a b c) (t ^ p ^ e : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) := by
  classical
  refine (sum_congr_probabilistic_independence_bounds _ _ _ (fun v => (p : ℝ≥0) ^ e • three_branch_moment_function a b c v) _ fun v _ => ?_).trans ?_
  · unfold three_branch_moment_function; split_ifs <;> rfl
  rw [show three_point_finset p = Finset.map (onepoint_embedding_zmodp_to_k p) {↑(0 : ZMod p), ↑(1 : ZMod p), OnePoint.infty} by
    ext v; simp [mem_finset_iff_eq_zero_one_infty, onepoint_embedding_zmodp_to_k], ← embedding_weighted_sum_approximation.frobenius_up_frobenius_power p e t, ← sum_scaling_zmod]
  exact congrArg (limit_of_frobenius_twists p _ _) (chain_threshold_structure.down_then_up_is_id _ e _).symm

variable (G : orthogonal_decomposition_probabilistic_independence_bounds M) {b : M.F} (int : ∀ a, b.step a = b.step (⌈a⌉ : ℤ))
include int

theorem tendsto_eval_triv_three_approximation (t : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) :
    Tendsto (fun R => (approximation_step_frobenius_approximation_convergence G b R).choose_bounded_ideal_data.mk_step_function_data.support_pair (t, 1)) atTop
      (𝓝 (limit_of_frobenius_twists p (three_point_finset p) (three_branch_moment_function (step_function_neg_half G) b (step_function_half G)) t)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (.of_forall fun _ => dist_nonneg) (.of_forall fun R => ?_) (by
    simpa using ((tendsto_scaled_to_x_teichmuller_eval_continuity_3 (z := step_function_neg_half G) fun a => by simp [forward_step_eq_ceil]).add
      (tendsto_scaled_to_x_teichmuller_eval_continuity_3 int)).add
      (tendsto_scaled_to_x_teichmuller_eval_continuity_3 (z := step_function_half G) fun a => by simp [backward_step_eq_one_minus_ceil]))
  rw [← eval_triv_three_eq_pair]
  exact eval_triv_three_lipschitz ..

theorem eval_triv_three_eq_torsion
    (low : ∀ n, shifted_antitone_bound (fun l : ℤ => b.step l) n (G.of_Over_pair (binomial_coefficient_seq (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) (-1) (-1) n))) {t : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p}
    (h₀ : t ≠ 0) (h₁ : t ≠ 1) {u : M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebraˣ} (hu : u.1 = G.of_Over_pair fun H => t⁻¹ ^ H) :
    limit_of_frobenius_twists p (three_point_finset p) (three_branch_moment_function (step_function_neg_half G) b (step_function_half G)) t = unit_action_on_F u b := by
  refine (step_function_structure_entropy_decomposition_determinant.step_determines_element_orthogonal_pair_lattice_steps_3 (fun a => ?_) ?_).symm
  · rw [equiv_step_commutes, int a]
    refine (relation_limit_preservation (tendsto_eval_triv_three_approximation G int t) (measure_tail_tendsto_zero G) ?_).trans
      ((limit_of_frobenius_twists ..).anti (Int.le_ceil a))
    filter_upwards [eventually_ge_atTop ⌈a⌉.toNat] with R hR
    refine relation_bound_by_complement_measure fun v boolean_component_weight hpr => ?_
    rw [hu]
    exact eigenvector_step_membership G low hpr ((Int.self_le_toNat _).trans (by exact_mod_cast hR)) boolean_component_weight h₀ h₁
  · simp only [sum_component, onepoint_sum_expansion, moeb_at_zero, moeb_at_one, moeb_at_infinity]
    unfold unit_action_on_F finite_strict_complete_distance.lift_filter_from_submodule
    rw [step_function_structure_entropy_decomposition_determinant.map_preserves_mean]
    linarith [forward_backward_sum_zero G]

end entropy_decomposition_determinant.module_map_teichmuller.frobenius_manin_step_functions
