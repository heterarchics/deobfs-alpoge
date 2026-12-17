module
public import Proofs.coprime_shift_decomposition
public import Proofs.separated_section
import Proofs.scaled_family_decomposition

@[expose] public section

open Filter Topology Polynomial
open scoped NNReal
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.scaled_weighted_decomposition
open normed_smul_metric_space matrix_step_filtration_foundations
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K}

theorem add_left_lipschitz (x y y' : weight_support_and_adic_conditions M) : dist (x ⊞₂ y) (x ⊞₂ y') ≤ dist y y' := by
  simpa using normed_smul_metric_space.op_lipschitz x y x y'

theorem step_preserved_under_scaling_scaled_weighted_decomposition_3 {S : filtered_module_structure M} {y : weight_support_and_adic_conditions M} (hy : ∀ a, S.descent_target_property (y.step a)) {c : ℝ≥0}
    (hc : c ≠ 0) (R : ℕ)
    (a : ℝ) : S.descent_target_property ((trunc_id_of_bounded R (c • y)).step a) := by
  have top : S.descent_target_property ⊤ := ⟨fun _ => le_top, fun _ => ⟨le_top, le_top⟩⟩
  have bot : S.descent_target_property ⊥ :=
    ⟨fun _ => (matroid_structure_entropy_decomposition_determinant_4.Sub.submodule_map_bot_is_bot _).le, fun _ =>
        ⟨(matroid_structure_entropy_decomposition_determinant_4.Sub.submodule_map_bot_is_bot _).le, (matroid_structure_entropy_decomposition_determinant_4.Sub.submodule_map_bot_is_bot _).le⟩⟩
  simp only [matrix_step_filtration_foundations.trunc_id_of_bounded, step_function_structure_entropy_decomposition_determinant.ceil_shift_step_eq, step_function_structure_entropy_decomposition_determinant.restrict_step_eq_ite]
  split_ifs
  · exact top
  · rw [step_function_structure_entropy_decomposition_determinant.smul_step_eq_apply hc]
    exact hy _
  · exact bot

theorem dist_approx_eventually_bounded (z : weight_support_and_adic_conditions M) : ∀ᶠ R : ℕ in atTop, dist z (trunc_id_of_bounded R z) ≤
    1 + √M.top_val := by
  have Z_satisfies_relation := ((step_function_structure_entropy_decomposition_determinant.scale_tendsto_identity z).comp tendsto_natCast_atTop_atTop).eventually
      (Metric.ball_mem_nhds z one_pos)
  filter_upwards [Z_satisfies_relation] with R hR
  have clip : dist z (step_function_structure_entropy_decomposition_determinant.is_rat_trunc (R : ℝ≥0) z) ≤ 1 := by
    rw [dist_comm]
    exact (Metric.mem_ball.1 hR).le
  have round := step_function_structure_entropy_decomposition_determinant.approx_point_within_delta (θ := 0) one_pos (step_function_structure_entropy_decomposition_determinant.is_rat_trunc (R : ℝ≥0) z)
  rw [one_mul, finite_strict_complete_distance.val_eq_M_val] at round
  exact (dist_triangle _ _ _).trans (add_le_add clip round)

variable (p : ℕ) [Fact p.Prime]

omit [Fact p.Prime] in
theorem weight_approximation_error (ω : OnePoint (ZMod p) → ℝ≥0) (e : ℕ) (v : OnePoint (ZMod p)) :
    |(((p : ℝ≥0) ^ e * ω v : ℝ≥0) : ℝ) - (wt p ω e v : ℝ≥0)| ≤ 2 := by
  have lo := NNReal.coe_le_coe.2 (Nat.floor_le (zero_le : (0 : ℝ≥0) ≤ (p : ℝ≥0) ^ e * ω v / 2))
  have hi := NNReal.coe_lt_coe.2 (Nat.lt_floor_add_one ((p : ℝ≥0) ^ e * ω v / 2))
  have hw : ((wt p ω e v : ℝ≥0) : ℝ) = 2 * ((⌊(p : ℝ≥0) ^ e * ω v / 2⌋₊ : ℝ≥0) : ℝ) := by simp [wt]
  rw [hw, abs_le]
  push_cast at lo hi ⊢
  constructor <;> linarith

theorem tendsto_scaled_weighted_sum_scaled_weighted_decomposition_3 {X : Type*} [MetricSpace X] [normed_smul_metric_space X] (x : OnePoint (ZMod p) → X) {r : ℝ}
    (hx : ∀ l, norm_from_origin (x l) = r) (C : Finset (OnePoint (ZMod p))) (ω : OnePoint (ZMod p) → ℝ≥0)
    {f g : ℕ → (ZMod p)[X]} (uniform_valuation_bound_valuation_bound_construction : ∀ e, optimal_coprime_pair (wt p ω e) C (f e) (g e)) (s : OnePoint (ZMod p)) :
    Tendsto (fun e => (((p : ℝ≥0) ^ e)⁻¹ * ((global_weighted_sum (wt p ω e) C (f e) (g e)).toNat : ℝ≥0)) •
      x (reduce_modulo_place (f e) (g e) s)) atTop (𝓝 (limiting_density C ω • x (stabilization_map_probabilistic_independence_bounds_3 C ω s))) := by
  obtain ⟨distance_p1X_2L, val⟩ := tendsto_weighted_ratio_and_equality C ω f g uniform_valuation_bound_valuation_bound_construction
  have cut : ∀ e, ((((p : ℝ≥0) ^ e)⁻¹ *
      ((global_weighted_sum (wt p ω e) C (f e) (g e)).toNat : ℝ≥0) : ℝ≥0) : ℝ) =
      max ((global_weighted_sum (wt p ω e) C (f e) (g e) : ℝ) / p ^ e) 0 := by
    intro e
    have hp : (0 : ℝ) < (p : ℝ) ^ e := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) e
    rcases le_total (global_weighted_sum (wt p ω e) C (f e) (g e)) 0 with h | h
    · rw [Int.toNat_of_nonpos h, max_eq_right
        (div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast h) hp.le)]
      simp
    · have hn : (((global_weighted_sum (wt p ω e) C (f e) (g e)).toNat : ℕ) : ℝ) =
        (global_weighted_sum (wt p ω e) C (f e) (g e) : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg h
      rw [max_eq_left (div_nonneg (by exact_mod_cast h) hp.le)]
      push_cast
      rw [hn, div_eq_inv_mul]
  have indexed_family_evaluation : Tendsto (fun e =>
      ((p : ℝ≥0) ^ e)⁻¹ * ((global_weighted_sum (wt p ω e) C (f e) (g e)).toNat : ℝ≥0)) atTop
      (𝓝 (limiting_density C ω)) := by
    have := distance_p1X_2L.max (tendsto_const_nhds (x := (0 : ℝ)))
    rw [max_eq_left (limiting_density C ω).coe_nonneg] at this
    exact NNReal.tendsto_coe.1 (this.congr fun e => (cut e).symm)
  rcases (zero_le : (0 : ℝ≥0) ≤ limiting_density C ω).eq_or_lt with h0 | h0
  ·
    rw [← h0, normed_smul_metric_space.zero_smul_eq_zero_normed_cone_structure_3, tendsto_iff_dist_tendsto_zero]
    rw [← h0] at indexed_family_evaluation
    have := (NNReal.tendsto_coe.2 indexed_family_evaluation).mul_const r
    rw [NNReal.coe_zero, zero_mul] at this
    refine this.congr fun e => ?_
    show _ = norm_from_origin _
    rw [normed_smul_metric_space.norm_smul_nnreal, hx]
  ·
    refine ((normed_smul_metric_space.smul_continuous_nnreal_normed_cone_structure.tendsto _).comp
        (indexed_family_evaluation.prodMk_nhds tendsto_const_nhds)).congr' ?_
    filter_upwards [val h0] with e he
    simp only [Function.comp_apply, he]

variable [CharP K p] [Algebra (ZMod p) K] [IsAlgClosed K] {S : sl2f_structure M} {m : ℕ} (hS : S.toorthogonal_decomposition_probabilistic_independence_bounds.pi_vanishes_outside_range_filtration_shift_and_stabilization m)
  (C : Finset (OnePoint (ZMod p))) {y : OnePoint K → weight_support_and_adic_conditions M}
      (hy : ∀ v ∈ C, ∀ a, S.descent_target_property ((y (onepoint_embedding_zmodp_to_k p v)).step a))
  {ω : OnePoint (ZMod p) → ℝ≥0} {w : OnePoint K → ℝ≥0} (hw : ∀ v ∈ C, w (onepoint_embedding_zmodp_to_k p v) = ω v)
      (s : OnePoint (ZMod p))
include hS hy hw

theorem distance_bound_card_times_const (e : ℕ) {f g : (ZMod p)[X]} (uniform_valuation_bound_valuation_bound_construction : optimal_coprime_pair (wt p ω e) C f g) :
    dist ((p : ℝ≥0) ^ e • limit_of_frobenius_twists p (C.map (onepoint_embedding_zmodp_to_k p)) (fun v => w v • S.sl2f_apply_one_point v ⊞₂ y v) (onepoint_embedding_zmodp_to_k p s))
      (((global_weighted_sum (wt p ω e) C f g).toNat : ℝ≥0) • S.sl2f_apply_one_point (onepoint_embedding_zmodp_to_k p (reduce_modulo_place f g s)) ⊞₂
        (p : ℝ≥0) ^ e • limit_of_frobenius_twists p (C.map (onepoint_embedding_zmodp_to_k p)) y (onepoint_embedding_zmodp_to_k p s)) ≤
      C.card * (2 * norm_from_origin S.toorthogonal_decomposition_probabilistic_independence_bounds.step_filtration_upper + 2 * (1 + √M.top_val)) := by
  have hq : ((p : ℝ≥0) ^ e) ≠ 0 := pow_ne_zero e (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  have char_coeff_map_range : ∀ x : OnePoint K → weight_support_and_adic_conditions M, (p : ℝ≥0) ^ e • limit_of_frobenius_twists p (C.map (onepoint_embedding_zmodp_to_k p)) x (onepoint_embedding_zmodp_to_k p s) =
      limit_of_frobenius_twists p (C.map (onepoint_embedding_zmodp_to_k p)) (fun u => (p : ℝ≥0) ^ e • x u) (onepoint_embedding_zmodp_to_k p s) := fun x => by
    rw [← sum_scaling_zmod p x (onepoint_embedding_zmodp_to_k p s) C e, (frobenius_lift_fixed_point (K := K) p e s).1]
  have Z_satisfies_relation : ∀ v ∈ C, ∀ᶠ R : ℕ in atTop, dist ((p : ℝ≥0) ^ e • y (onepoint_embedding_zmodp_to_k p v))
      (trunc_id_of_bounded R ((p : ℝ≥0) ^ e • y (onepoint_embedding_zmodp_to_k p v))) ≤ 1 + √M.top_val := fun v _ =>
          dist_approx_eventually_bounded _
  obtain ⟨R, hR⟩ := ((Filter.eventually_all_finset C).2 Z_satisfies_relation).exists
  obtain ⟨z', hz'⟩ : ∃ z' : OnePoint K → weight_support_and_adic_conditions M, ∀ v, z' (onepoint_embedding_zmodp_to_k p v) =
      ((2 * ⌊(p : ℝ≥0) ^ e * ω v / 2⌋₊ : ℕ) : ℝ≥0) • S.sl2f_apply_one_point (onepoint_embedding_zmodp_to_k p v) ⊞₂ trunc_id_of_bounded R
          ((p : ℝ≥0) ^ e • y (onepoint_embedding_zmodp_to_k p v)) :=
    ⟨Function.extend (onepoint_embedding_zmodp_to_k p) _ 0, fun v => (onepoint_embedding_zmodp_to_k p).injective.extend_apply _ _ v⟩
  have tag_of := scalar_shift_of_aggregated_point p hS C (n := fun v => ⌊(p : ℝ≥0) ^ e * ω v / 2⌋₊) uniform_valuation_bound_valuation_bound_construction
    (z := fun u => trunc_id_of_bounded R ((p : ℝ≥0) ^ e • y u)) (z' := z')
        (fun v _ => ⟨R, matrix_step_filtration_foundations.trunc_satisfies_bound R _⟩)
    (fun v boolean_component_weight a => step_preserved_under_scaling_scaled_weighted_decomposition_3 (hy v boolean_component_weight) hq R a) (fun v _ => hz' v) s
  have tail_span : dist (limit_of_frobenius_twists p (C.map (onepoint_embedding_zmodp_to_k p))
      (fun u => (p : ℝ≥0) ^ e • (w u • S.sl2f_apply_one_point u ⊞₂ y u)) (onepoint_embedding_zmodp_to_k p s))
      (limit_of_frobenius_twists p (C.map (onepoint_embedding_zmodp_to_k p)) z' (onepoint_embedding_zmodp_to_k p s)) ≤ C.card * (2 * norm_from_origin S.toorthogonal_decomposition_probabilistic_independence_bounds.step_filtration_upper + (1 + √M.top_val)) := by
    refine (sum_dist_le_sum_dist p _ _ _ _).trans ?_
    rw [Finset.sum_map]
    refine (Finset.sum_le_card_nsmul _ _ _ fun v boolean_component_weight => ?_).trans_eq (nsmul_eq_mul _ _)
    show dist ((p : ℝ≥0) ^ e • (w (onepoint_embedding_zmodp_to_k p v) • S.sl2f_apply_one_point (onepoint_embedding_zmodp_to_k p v) ⊞₂ y (onepoint_embedding_zmodp_to_k p v))) (z' (onepoint_embedding_zmodp_to_k p v)) ≤ _
    rw [hz', normed_smul_metric_space.smul_dist_add, ← mul_smul, hw v boolean_component_weight]
    refine (normed_smul_metric_space.op_lipschitz _ _ _ _).trans (add_le_add ?_ (hR v boolean_component_weight))
    have index_map_fin2_to_fin7 : |(((p : ℝ≥0) ^ e * ω v : ℝ≥0) : ℝ)
        - (((2 * ⌊(p : ℝ≥0) ^ e * ω v / 2⌋₊ : ℕ) : ℝ≥0) : ℝ)| ≤ 2 :=
      weight_approximation_error p ω e v
    rw [normed_smul_metric_space.dist_smul_eq, ← eval_of_scaled_equals_eval_of_original S (onepoint_embedding_zmodp_to_k p v)]
    exact mul_le_mul_of_nonneg_right index_map_fin2_to_fin7 dist_nonneg
  have round : dist (limit_of_frobenius_twists p (C.map (onepoint_embedding_zmodp_to_k p)) (fun u => trunc_id_of_bounded R ((p : ℝ≥0) ^ e • y u)) (onepoint_embedding_zmodp_to_k p s))
      (limit_of_frobenius_twists p (C.map (onepoint_embedding_zmodp_to_k p)) (fun u => (p : ℝ≥0) ^ e • y u) (onepoint_embedding_zmodp_to_k p s)) ≤
          C.card * (1 + √M.top_val) := by
    refine (sum_dist_le_sum_dist p _ _ _ _).trans ?_
    rw [Finset.sum_map]
    refine (Finset.sum_le_card_nsmul _ _ _ fun v boolean_component_weight => ?_).trans_eq (nsmul_eq_mul _ _)
    rw [dist_comm]
    exact hR v boolean_component_weight
  have mid : dist (limit_of_frobenius_twists p (C.map (onepoint_embedding_zmodp_to_k p)) z' (onepoint_embedding_zmodp_to_k p s))
      (((global_weighted_sum (wt p ω e) C f g).toNat : ℝ≥0) • S.sl2f_apply_one_point (onepoint_embedding_zmodp_to_k p (reduce_modulo_place f g s)) ⊞₂
        limit_of_frobenius_twists p (C.map (onepoint_embedding_zmodp_to_k p)) (fun u => (p : ℝ≥0) ^ e • y u) (onepoint_embedding_zmodp_to_k p s)) ≤
            C.card * (1 + √M.top_val) := by
    rw [tag_of]
    exact (add_left_lipschitz _ _ _).trans round
  rw [char_coeff_map_range, char_coeff_map_range]
  exact (dist_triangle _ _ _).trans ((add_le_add tail_span mid).trans_eq (by ring))

theorem equiv_point_decomposition : limit_of_frobenius_twists p (C.map (onepoint_embedding_zmodp_to_k p)) (fun v => w v • S.sl2f_apply_one_point v ⊞₂ y v) (onepoint_embedding_zmodp_to_k p s) =
    limiting_density C ω • S.sl2f_apply_one_point (onepoint_embedding_zmodp_to_k p (stabilization_map_probabilistic_independence_bounds_3 C ω s)) ⊞₂ limit_of_frobenius_twists p (C.map (onepoint_embedding_zmodp_to_k p)) y (onepoint_embedding_zmodp_to_k p s) := by
  choose f g uniform_valuation_bound_valuation_bound_construction _ using fun e => exists_coprime_pair_nonneg (wt p ω e) (fun v => even_two_mul _) C
  have hq : ∀ e : ℕ, ((p : ℝ≥0) ^ e) ≠ 0 := fun e =>
      pow_ne_zero e (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  have star := tendsto_scaled_weighted_sum_scaled_weighted_decomposition_3 p (fun l => S.sl2f_apply_one_point (onepoint_embedding_zmodp_to_k p l)) (fun l => eval_of_scaled_equals_eval_of_original S (onepoint_embedding_zmodp_to_k p l)) C ω uniform_valuation_bound_valuation_bound_construction s
  have lim := (normed_smul_metric_space.op_continuous.tendsto _).comp
    (star.prodMk_nhds (tendsto_const_nhds (x := limit_of_frobenius_twists p (C.map (onepoint_embedding_zmodp_to_k p)) y (onepoint_embedding_zmodp_to_k p s))))
  have small : Tendsto (fun e : ℕ => ((((p : ℝ≥0) ^ e)⁻¹ : ℝ≥0) : ℝ) *
      (C.card * (2 * norm_from_origin S.toorthogonal_decomposition_probabilistic_independence_bounds.step_filtration_upper + 2 * (1 + √M.top_val)))) atTop (𝓝 0) := by
    have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
    have := (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt hp)).mul_const
      ((C.card : ℝ) * (2 * norm_from_origin S.toorthogonal_decomposition_probabilistic_independence_bounds.step_filtration_upper + 2 * (1 + √M.top_val)))
    rw [zero_mul] at this
    exact this.congr fun e => by simp
  refine tendsto_nhds_unique (tendsto_iff_dist_tendsto_zero.2
      (squeeze_zero (fun _ => dist_nonneg) (fun e => ?_) small)) lim
  dsimp only [Function.comp_apply]
  rw [dist_comm, ← one_smul ℝ≥0 (limit_of_frobenius_twists p (C.map (onepoint_embedding_zmodp_to_k p)) (fun v => w v • S.sl2f_apply_one_point v ⊞₂ y v) (onepoint_embedding_zmodp_to_k p s)),
    ← one_smul ℝ≥0 (limit_of_frobenius_twists p (C.map (onepoint_embedding_zmodp_to_k p)) y (onepoint_embedding_zmodp_to_k p s)), ← inv_mul_cancel₀ (hq e), mul_smul,
        mul_smul, mul_smul,
    ← normed_smul_metric_space.smul_dist_add, normed_smul_metric_space.dist_smul_nnreal]
  exact mul_le_mul_of_nonneg_left (distance_bound_card_times_const p hS C hy hw s e (uniform_valuation_bound_valuation_bound_construction e)) (NNReal.coe_nonneg _)

end entropy_decomposition_determinant.probabilistic_independence_bounds.scaled_weighted_decomposition
