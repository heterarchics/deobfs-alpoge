module

public import Proofs.antitone_translation_bound
public import Proofs.compatible_subgroup
public import Proofs.weighted_sum_tendsto

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.fibre_parallel_approximation
open normed_smul_metric_space katet_metric_space matrix_step_filtration_foundations
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K]
  [IsAlgClosed K]

section indexing_map_density_and_fiber_bounds
omit [CharP K p] [IsAlgClosed K]
theorem ring_hom_preserves_zero_in_zmod : onepoint_embedding_zmodp_to_k (K := K) p (0 : ZMod p) = (0 : K) := congrArg OnePoint.some (map_zero (algebraMap (ZMod p) K))
theorem ring_hom_preserves_one_in_zmod : onepoint_embedding_zmodp_to_k (K := K) p (1 : ZMod p) = (1 : K) := congrArg OnePoint.some (map_one (algebraMap (ZMod p) K))
theorem ring_hom_preserves_infinity : onepoint_embedding_zmodp_to_k (K := K) p OnePoint.infty = OnePoint.infty := rfl

open Classical in
def sl3_generators : Finset (OnePoint (ZMod p)) := {((0 : ZMod p) : OnePoint _), ((1 : ZMod p) : OnePoint _), OnePoint.infty}

theorem three_point_set_card : (sl3_generators p).card = 3 := by
  classical
  exact Finset.card_eq_three.2 ⟨(0 : ZMod p), (1 : ZMod p), _, by simp, OnePoint.coe_ne_infty _,
    OnePoint.coe_ne_infty _, by unfold sl3_generators; congr⟩

open Classical in
theorem three_point_set_map_preserved : (sl3_generators p).map (onepoint_embedding_zmodp_to_k (K := K) p) =
    {((0 : K) : OnePoint K), ((1 : K) : OnePoint K), OnePoint.infty} := by
  ext v
  simp only [sl3_generators, Finset.mem_map, Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left,
    ring_hom_preserves_zero_in_zmod, ring_hom_preserves_one_in_zmod, ring_hom_preserves_infinity, eq_comm]
end indexing_map_density_and_fiber_bounds

theorem exists_approximating_lattice {L : OnePoint K → weight_support_and_adic_conditions M} (hL : separated_frobenius_compatible p L) (ha : vanishing_on_special_points p L) (j : ℕ) :
    ∃ S : sl2_compatible_structure M, (∀ y, triple_collinearity L y → ∀ a, S.filter_structure_shift_lift_convexity (y.step a)) ∧
      (∀ i : ℤ, S.toorthogonal_decomposition_probabilistic_independence_bounds.upper_tail_sup i = (L (0 : K)).step (i / p ^ j)) ∧
      (∀ i : ℤ, (S.toorthogonal_decomposition_probabilistic_independence_bounds.upper_tail_sup i).map_algEndo (S.u 1) = (L (1 : K)).step (i / p ^ j)) ∧
      ∀ i : ℤ, S.toorthogonal_decomposition_probabilistic_independence_bounds.lower_tail_sup i = (L OnePoint.infty).step (-(i / p ^ j)) := by
  have pos : (0 : ℝ) < p ^ j := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) j
  have orthogonal_pair_l : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (L (0 : K)) (L OnePoint.infty) :=
    ring_hom_preserves_zero_in_zmod (K := K) p ▸ hL.H_dominates_image (0 : ZMod p) OnePoint.infty (OnePoint.coe_ne_infty _)
  have o₁ : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (L (1 : K)) (L OnePoint.infty) :=
    ring_hom_preserves_one_in_zmod (K := K) p ▸ hL.H_dominates_image (1 : ZMod p) OnePoint.infty (OnePoint.coe_ne_infty _)
  have o₂ : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (L (1 : K)) (L (0 : K)) :=
    ring_hom_preserves_one_in_zmod (K := K) p ▸ ring_hom_preserves_zero_in_zmod (K := K) p ▸ hL.H_dominates_image (1 : ZMod p) (0 : ZMod p) (by simp)
  have a₀ : ∀ a, (L (0 : K)).C_measure_equals {a} = 0 := ring_hom_preserves_zero_in_zmod (K := K) p ▸ ha (0 : ZMod p)
  have a₁ : ∀ a, (L (1 : K)).C_measure_equals {a} = 0 := ring_hom_preserves_one_in_zmod (K := K) p ▸ ha (1 : ZMod p)
  obtain ⟨G, ge, lt, stab_u⟩ := filtration_from_filtration_pair orthogonal_pair_l (inv_pos.2 pos)
  simp only [← div_eq_mul_inv, a₀, forall_const] at ge lt
  have ge' : ∀ i : ℤ, G.upper_tail_sup (-i) = (L (0 : K)).step (-(i / p ^ j)) := fun i => by rw [ge, Int.cast_neg, neg_div]
  let P : ℤ → matrix_over_unit M := fun i => (L (1 : K)).step (i / p ^ j)
  have anti : Antitone P := fun i i' h => (L (1 : K)).anti (div_le_div_of_nonneg_right (Int.cast_le.2 h) pos.le)
  obtain ⟨k₁, k₂⟩ := antitone_P_translation_inequality G P anti fun n i => by
    simpa only [P, Int.cast_sub, Int.cast_natCast, sub_div] using
      hL.local_contribution p ha j G (fun i => ⟨ge i, lt i⟩) n (i / p ^ j)
  obtain ⟨S, rfl, flag, upper_range_set_is_closed⟩ := exists_compatible_subgroup G P anti (fun i => lt i ▸ o₁.ker_range_is_compl (a₁ _))
    (fun i => ge' i ▸ o₂.ker_range_is_compl (a₁ _)) k₁ k₂
  obtain ⟨S, rfl⟩ := S.exists_extension_of_finite_sub
  refine ⟨S, fun y hy a => upper_range_set_is_closed _ (stab_u _ (hy.2.1 a)) (fun i => ?_) fun i => ?_, ge, flag, lt⟩
  · rw [lt]
    exact (o₁.stab_iff_stabilizes_all_pi _).1 (hy.2.2 a) _ (a₁ _)
  · rw [ge']
    exact (o₂.stab_iff_stabilizes_all_pi _).1 (hy.1 a).symm _ (a₁ _)

theorem dist_scaled_bound_fibre_parallel_approximation_2 {L : Type*} [valued_complete_lattice L] {x w : step_function_structure_entropy_decomposition_determinant L} {Q : ℝ≥0} (hQ : 0 < Q)
    (h : ∀ a, w.step a = x.step ((⌈a - 1 / 2⌉ : ℤ) / Q)) : dist (Q⁻¹ • w) x ≤ 1 / 2 * √(top_val L) / Q := by
  have pos : (0 : ℝ) < Q := hQ
  have step : ∀ a, (Q⁻¹ • w).step a = x.step ((⌈a * Q - 1 / 2⌉ : ℤ) / Q) := fun a => by
    rw [step_function_structure_entropy_decomposition_determinant.smul_step_eq_step_div (inv_ne_zero hQ.ne'), h, NNReal.coe_inv, div_inv_eq_mul]
  rw [mul_div_right_comm]
  refine step_function_structure_entropy_decomposition_determinant.dist_bound_via_shift (by positivity) (fun a => ?_) fun a => ?_
  · rw [step, step_function_structure_entropy_decomposition_determinant.shift_step_eq_translate]
    refine x.anti ?_
    rw [le_div_iff₀ pos, sub_mul, div_mul_cancel₀ _ pos.ne']
    exact Int.le_ceil _
  · rw [step_function_structure_entropy_decomposition_determinant.shift_step_eq_translate, step]
    refine x.anti ?_
    rw [div_le_iff₀ pos, sub_mul, div_mul_cancel₀ _ pos.ne']
    linarith [Int.ceil_lt_add_one (a * Q - 1 / 2 - 1 / 2)]

omit [IsAlgClosed K] in
theorem lattice_contains_zero_step (S : graded_ring_structure_probabilistic_independence_bounds M) (a : ℝ) : S.filter_structure_shift_lift_convexity ((0 : weight_support_and_adic_conditions M).step a) := by
  rw [step_function_structure_entropy_decomposition_determinant.zero_step_eq_ite]
  split_ifs
  · exact ⟨fun _ => le_top, fun _ => ⟨le_top, le_top⟩⟩
  · exact ⟨fun _ => (matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_bot_submodule_lattice_operations_2 _).le, fun _ => ⟨(matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_bot_submodule_lattice_operations_2 _).le, (matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_bot_submodule_lattice_operations_2 _).le⟩⟩

theorem scaling_id_on_three_point (S : sl2_compatible_structure M) (s : OnePoint (ZMod p)) :
    limit_of_frobenius_twists p ((sl3_generators p).map (onepoint_embedding_zmodp_to_k p)) S.one_point_to_flag (onepoint_embedding_zmodp_to_k p s) = S.one_point_to_flag (onepoint_embedding_zmodp_to_k p s) := by
  obtain ⟨distance_p1X_2L, line⟩ := formula_for_large_card (sl3_generators p) 1 (by norm_num [three_point_set_card]) le_rfl
  have one : limit_delta_constant_weight (sl3_generators p) 1 = 1 := NNReal.eq (by rw [distance_p1X_2L, three_point_set_card]; norm_num)
  have := S.wick_reindex_composition p (sl3_generators p) (fun _ => 0) (fun _ _ => lattice_contains_zero_step _) (fun _ => 1) (fun _ => 1) (fun _ _ => rfl) s
  rw [show limit_delta _ _ = 1 from one, show stabilization_map_probabilistic_independence_bounds_2 _ _ = id from line (one_pos.trans_eq one.symm), agg_zero_eq_zero] at this
  simpa using this

theorem scaling_commutes_with_p_power (S : sl2_compatible_structure M) (j : ℕ) (s : OnePoint (ZMod p)) :
    limit_of_frobenius_twists p ((sl3_generators p).map (onepoint_embedding_zmodp_to_k p)) (fun v => ((p : ℝ≥0) ^ j)⁻¹ • S.one_point_to_flag v) (onepoint_embedding_zmodp_to_k p s) =
      ((p : ℝ≥0) ^ j)⁻¹ • S.one_point_to_flag (onepoint_embedding_zmodp_to_k p s) := by
  have ne : (p : ℝ≥0) ^ j ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  have := agg_scaled_by_prime_power_zmod p (fun v => ((p : ℝ≥0) ^ j)⁻¹ • S.one_point_to_flag v) (onepoint_embedding_zmodp_to_k p s) (sl3_generators p) j
  simp only [(frobenius_fixed_point_probabilistic_independence_bounds p j s).1, smul_smul, mul_inv_cancel₀ ne, one_smul] at this
  rw [← scaling_id_on_three_point p S s, this, smul_smul, inv_mul_cancel₀ ne, one_smul]

theorem exists_extension_of_finite_sub {L : OnePoint K → weight_support_and_adic_conditions M} (hL : separated_frobenius_compatible p L) (ha : vanishing_on_special_points p L) (j : ℕ) :
    ∃ S : sl2_compatible_structure M, (∀ y, triple_collinearity L y → ∀ a, S.filter_structure_shift_lift_convexity (y.step a)) ∧
      ∀ s, dist (((p : ℝ≥0) ^ j)⁻¹ • S.one_point_to_flag (onepoint_embedding_zmodp_to_k p s)) (L (onepoint_embedding_zmodp_to_k p s)) ≤ 3 / 2 * √M.top_val / p ^ j := by
  obtain ⟨S, upper_range_set_is_closed, f₀, f₁, f₂⟩ := exists_approximating_lattice p hL ha j
  have pos : (0 : ℝ≥0) < p ^ j := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) j
  have of_target : ∀ v ∈ (sl3_generators p).map (onepoint_embedding_zmodp_to_k (K := K) p),
      dist (((p : ℝ≥0) ^ j)⁻¹ • S.one_point_to_flag v) (L v) ≤ 1 / 2 * √M.top_val / p ^ j := fun v boolean_component_weight => by
    refine (dist_scaled_bound_fibre_parallel_approximation_2 pos fun a => ?_).trans_eq (by simp [finite_strict_complete_distance.val_eq_M_val])
    simp only [three_point_set_map_preserved, Finset.mem_insert, Finset.mem_singleton] at boolean_component_weight
    push_cast
    rcases boolean_component_weight with rfl | rfl | rfl
    · rw [S.map_of_zero, orthogonal_decomposition_probabilistic_independence_bounds.upper_step_eval, f₀]
    · rw [S.map_of_one_step_formula, f₁]
    · rw [S.map_of_infinity, orthogonal_decomposition_probabilistic_independence_bounds.lower_step_eval, f₂, Int.cast_neg, neg_div, neg_neg]
  refine ⟨S, upper_range_set_is_closed, fun s => ?_⟩
  rw [← scaling_commutes_with_p_power, ← hL.lift_to_non_T_sigma s, ← three_point_set_map_preserved p]
  refine (dist_agg_le_sum_dist p _ _ _ _).trans ((Finset.sum_le_card_nsmul _ _ _ of_target).trans_eq ?_)
  rw [Finset.card_map, three_point_set_card, nsmul_eq_mul]
  push_cast
  ring
end entropy_decomposition_determinant.probabilistic_independence_bounds.fibre_parallel_approximation
