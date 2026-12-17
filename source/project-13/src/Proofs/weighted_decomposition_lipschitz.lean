module

public import Proofs.coprime_valuation_identity
public import Proofs.frobenius_collinearity
import Proofs.diagonal_matrix_evaluation

@[expose] public section

open Filter Topology Polynomial
open scoped NNReal
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.scaled_weighted_decomposition
open normed_smul_metric_space matrix_step_filtration_foundations
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K}

theorem boxop_contractive_right (x y y' : weight_support_and_adic_conditions M) : dist (x ⊞₂ y) (x ⊞₂ y') ≤ dist y y' := by simpa using shift_isometry x y x y'

theorem step_preserved_under_scaling_scaled_weighted_decomposition_2 {S : graded_ring_structure_probabilistic_independence_bounds M} {y : weight_support_and_adic_conditions M} (hy : ∀ a, S.filter_structure_shift_lift_convexity (y.step a)) {c : ℝ≥0} (hc : c ≠ 0) (R : ℕ)
    (a : ℝ) : S.filter_structure_shift_lift_convexity ((step_function_truncate R (c • y)).step a) := by
  rw [step_function_truncate, step_function_structure_entropy_decomposition_determinant.ceil_shift_step_eq, step_function_structure_entropy_decomposition_determinant.restrict_step_eq_ite, step_function_structure_entropy_decomposition_determinant.smul_step_eq_step_div hc]
  split_ifs
  · exact ⟨fun _ => le_top, fun _ => ⟨le_top, le_top⟩⟩
  · exact hy _
  · exact ⟨fun _ => (matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_bot_submodule_lattice_operations_2 _).le, fun _ => ⟨(matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_bot_submodule_lattice_operations_2 _).le, (matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_bot_submodule_lattice_operations_2 _).le⟩⟩

theorem approx_eventually_close (z : weight_support_and_adic_conditions M) : ∀ᶠ R : ℕ in atTop, dist z (step_function_truncate R z) ≤ 1 + √M.top_val := by
  have lim := (z.truncation_tendsto_self.comp tendsto_natCast_atTop_atTop).eventually (Metric.closedBall_mem_nhds z one_pos)
  filter_upwards [lim] with R hR
  refine (dist_triangle _ (z.is_unit_dilation R) _).trans (add_le_add (dist_comm z _ ▸ hR) ?_)
  exact (step_function_structure_entropy_decomposition_determinant.floor_shift_dist_bound one_pos _).trans_eq (one_mul _)

variable (p : ℕ) [Fact p.Prime]

omit [Fact p.Prime] in
theorem weight_power_bound_scaled_weighted_decomposition (ω : OnePoint (ZMod p) → ℝ≥0) (e : ℕ) (v : OnePoint (ZMod p)) :
    |(((p : ℝ≥0) ^ e * ω v : ℝ≥0) : ℝ) - (wt p ω e v : ℝ≥0)| ≤ 2 := by
  obtain ⟨t, ht⟩ : ∃ t, t = (p : ℝ≥0) ^ e * ω v := ⟨_, rfl⟩
  have h₁ : ((⌊t / 2⌋₊ : ℝ≥0) : ℝ) ≤ (t / 2 : ℝ≥0) := NNReal.coe_le_coe.2 (Nat.floor_le zero_le)
  have h₂ : ((t / 2 : ℝ≥0) : ℝ) < (⌊t / 2⌋₊ + 1 : ℝ≥0) := NNReal.coe_lt_coe.2 (Nat.lt_floor_add_one _)
  rw [wt, ← ht, abs_le]
  push_cast at h₁ h₂ ⊢
  constructor <;> linarith

theorem tendsto_scaled_weighted_sum_scaled_weighted_decomposition_2 {X : Type*} [MetricSpace X] [normed_smul_metric_space X] (x : OnePoint (ZMod p) → X) {r : ℝ}
    (hx : ∀ l, norm_from_origin (x l) = r) (C : Finset (OnePoint (ZMod p))) (ω : OnePoint (ZMod p) → ℝ≥0)
    {f g : ℕ → (ZMod p)[X]} (uniform_valuation_bound_valuation_bound_construction : ∀ e, optimal_coprime_pair (wt p ω e) C (f e) (g e)) (s : OnePoint (ZMod p)) :
    Tendsto (fun e => (((p : ℝ≥0) ^ e)⁻¹ * ((global_weighted_sum (wt p ω e) C (f e) (g e)).toNat : ℝ≥0)) •
      x (reduce_modulo_place (f e) (g e) s)) atTop (𝓝 (limit_delta C ω • x (stabilization_map_probabilistic_independence_bounds_2 C ω s))) := by
  obtain ⟨distance_p1X_2L, val⟩ := tendsto_weighted_ratio_and_equality C ω f g uniform_valuation_bound_valuation_bound_construction
  have coef : Tendsto (fun e => ((p : ℝ≥0) ^ e)⁻¹ * ((global_weighted_sum (wt p ω e) C (f e) (g e)).toNat : ℝ≥0)) atTop
      (𝓝 (limit_delta C ω)) := by
    refine NNReal.tendsto_coe.1 (distance_p1X_2L.congr fun e => ?_)
    obtain ⟨f₀, g₀, nonneg_invariant_result, nonneg⟩ := nonneg_invariant_for_even_multiplicity (wt p ω e) (fun v => even_two_mul _) C
    have cast : ((global_weighted_sum (wt p ω e) C (f e) (g e)).toNat : ℝ) = global_weighted_sum (wt p ω e) C (f e) (g e) := by
      exact_mod_cast Int.toNat_of_nonneg (nonneg.trans ((uniform_valuation_bound_valuation_bound_construction e).2 f₀ g₀ nonneg_invariant_result.1))
    push_cast
    rw [cast, div_eq_inv_mul]
  rcases (zero_le (a := limit_delta C ω)).eq_or_lt with zero | pos
  · rw [← zero, normed_smul_metric_space.zero_smul_eq_zero_normed_cone_structure_2, tendsto_iff_dist_tendsto_zero]
    have := (NNReal.tendsto_coe.2 coef).mul_const r
    rw [← zero, NNReal.coe_zero, zero_mul] at this
    exact this.congr fun e => by rw [← hx (reduce_modulo_place (f e) (g e) s), ← norm_smul_normed_cone_structure, norm_from_origin]
  · have := (normed_smul_metric_space.continuous_nnreal_smul.tendsto (limit_delta C ω, x (stabilization_map_probabilistic_independence_bounds_2 C ω s))).comp (coef.prodMk_nhds tendsto_const_nhds)
    exact this.congr' ((val pos).mono fun e he => by simp only [he, Function.comp_apply])

variable [CharP K p] [Algebra (ZMod p) K] [IsAlgClosed K] {S : sl2_compatible_structure M} {m : ℕ} (hS : S.toorthogonal_decomposition_probabilistic_independence_bounds.specialized_witness_weighted_valuation_3 m)
  (C : Finset (OnePoint (ZMod p))) {y : OnePoint K → weight_support_and_adic_conditions M} (hy : ∀ v ∈ C, ∀ a, S.filter_structure_shift_lift_convexity ((y (onepoint_embedding_zmodp_to_k p v)).step a))
  {ω : OnePoint (ZMod p) → ℝ≥0} {w : OnePoint K → ℝ≥0} (hw : ∀ v ∈ C, w (onepoint_embedding_zmodp_to_k p v) = ω v) (s : OnePoint (ZMod p))
include hS hy hw

theorem distance_bound_finite_set (e : ℕ) {f g : (ZMod p)[X]} (uniform_valuation_bound_valuation_bound_construction : optimal_coprime_pair (wt p ω e) C f g) :
    dist ((p : ℝ≥0) ^ e • limit_of_frobenius_twists p (C.map (onepoint_embedding_zmodp_to_k p)) (fun v => w v • S.one_point_to_flag v ⊞₂ y v) (onepoint_embedding_zmodp_to_k p s))
      (((global_weighted_sum (wt p ω e) C f g).toNat : ℝ≥0) • S.one_point_to_flag (onepoint_embedding_zmodp_to_k p (reduce_modulo_place f g s)) ⊞₂
        (p : ℝ≥0) ^ e • limit_of_frobenius_twists p (C.map (onepoint_embedding_zmodp_to_k p)) y (onepoint_embedding_zmodp_to_k p s)) ≤
      C.card * (2 * norm_from_origin S.toorthogonal_decomposition_probabilistic_independence_bounds.step_filtration_upper + 2 * (1 + √M.top_val)) := by
  have vandermonde_and_nonvanishing : (p : ℝ≥0) ^ e ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  obtain ⟨R, hR⟩ := (((C.map (onepoint_embedding_zmodp_to_k p)).eventually_all).2 fun v _ =>
    approx_eventually_close ((p : ℝ≥0) ^ e • y v)).exists
  obtain ⟨z, hz⟩ : ∃ z : OnePoint K → weight_support_and_adic_conditions M, z = fun v => step_function_truncate R ((p : ℝ≥0) ^ e • y v) := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a : OnePoint K → ℕ, ∀ v, a (onepoint_embedding_zmodp_to_k p v) = wt p ω e v :=
    ⟨Function.extend (onepoint_embedding_zmodp_to_k p) (wt p ω e) 0, (onepoint_embedding_zmodp_to_k p).injective.extend_apply _ _⟩
  have exact := scalar_shift_of_aggregated_point p hS C uniform_valuation_bound_valuation_bound_construction (z := z) (z' := fun v => (a v : ℝ≥0) • S.one_point_to_flag v ⊞₂ z v)
    (fun v _ => ⟨R, hz ▸ exists_bounded_of_nat R _⟩) (fun v boolean_component_weight => hz ▸ step_preserved_under_scaling_scaled_weighted_decomposition_2 (hy v boolean_component_weight) vandermonde_and_nonvanishing R)
    (fun v _ => by rw [ha, wt]) s
  have scale : ∀ x : OnePoint K → weight_support_and_adic_conditions M, (p : ℝ≥0) ^ e • limit_of_frobenius_twists p (C.map (onepoint_embedding_zmodp_to_k p)) x (onepoint_embedding_zmodp_to_k p s) =
      limit_of_frobenius_twists p (C.map (onepoint_embedding_zmodp_to_k p)) (fun v => (p : ℝ≥0) ^ e • x v) (onepoint_embedding_zmodp_to_k p s) := fun x => by
    rw [← agg_scaled_by_prime_power_zmod, (frobenius_fixed_point_probabilistic_independence_bounds p e s).1]
  have of_target : ∀ v ∈ C, dist ((p : ℝ≥0) ^ e • y (onepoint_embedding_zmodp_to_k p v)) (z (onepoint_embedding_zmodp_to_k p v)) ≤ 1 + √M.top_val := fun v boolean_component_weight =>
    hz ▸ hR _ (Finset.mem_map_of_mem _ boolean_component_weight)
  have h₁ := dist_agg_le_sum_dist p (C.map (onepoint_embedding_zmodp_to_k p)) (fun v => (p : ℝ≥0) ^ e • (w v • S.one_point_to_flag v ⊞₂ y v))
    (fun v => (a v : ℝ≥0) • S.one_point_to_flag v ⊞₂ z v) (onepoint_embedding_zmodp_to_k p s)
  have h₂ := dist_agg_le_sum_dist p (C.map (onepoint_embedding_zmodp_to_k p)) (fun v => (p : ℝ≥0) ^ e • y v) z (onepoint_embedding_zmodp_to_k p s)
  rw [Finset.sum_map] at h₁ h₂
  replace h₂ := h₂.trans (Finset.sum_le_card_nsmul C _ _ of_target)
  replace h₁ := h₁.trans (Finset.sum_le_card_nsmul C _ (2 * norm_from_origin S.toorthogonal_decomposition_probabilistic_independence_bounds.step_filtration_upper + (1 + √M.top_val)) fun v boolean_component_weight => by
    rw [smul_sup_2, ← mul_smul, hw v boolean_component_weight, ha]
    refine (shift_isometry _ _ _ _).trans (add_le_add ?_ (of_target v boolean_component_weight))
    rw [dist_smul_eq, ← norm_from_origin, norm_preserved_by_construction]
    exact mul_le_mul_of_nonneg_right (weight_power_bound_scaled_weighted_decomposition p ω e v) (norm_nonneg_normed_cone_structure_2 _))
  rw [exact, nsmul_eq_mul] at h₁
  rw [scale, scale]
  refine (dist_triangle _ _ _).trans ((add_le_add h₁ (boxop_contractive_right _ _ _)).trans ?_)
  rw [nsmul_eq_mul, dist_comm] at h₂
  linarith

theorem exact_decomposition_identity : limit_of_frobenius_twists p (C.map (onepoint_embedding_zmodp_to_k p)) (fun v => w v • S.one_point_to_flag v ⊞₂ y v) (onepoint_embedding_zmodp_to_k p s) =
    limit_delta C ω • S.one_point_to_flag (onepoint_embedding_zmodp_to_k p (stabilization_map_probabilistic_independence_bounds_2 C ω s)) ⊞₂ limit_of_frobenius_twists p (C.map (onepoint_embedding_zmodp_to_k p)) y (onepoint_embedding_zmodp_to_k p s) := by
  choose f g uniform_valuation_bound_valuation_bound_construction _ using fun e => nonneg_invariant_for_even_multiplicity (wt p ω e) (fun v => even_two_mul _) C
  have star := tendsto_scaled_weighted_sum_scaled_weighted_decomposition_2 p (fun l => S.one_point_to_flag (onepoint_embedding_zmodp_to_k p l)) (fun l => norm_preserved_by_construction S _) C ω uniform_valuation_bound_valuation_bound_construction s
  have sum := (infop_continuous.tendsto (_, limit_of_frobenius_twists p (C.map (onepoint_embedding_zmodp_to_k p)) y (onepoint_embedding_zmodp_to_k p s))).comp
    (star.prodMk_nhds tendsto_const_nhds)
  have small : Tendsto (fun e : ℕ => ((p : ℝ) ^ e)⁻¹ * (C.card * (2 * norm_from_origin S.toorthogonal_decomposition_probabilistic_independence_bounds.step_filtration_upper + 2 * (1 + √M.top_val)))) atTop
      (𝓝 0) := by
    have one : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
    simpa using (tendsto_pow_atTop_atTop_of_one_lt one).inv_tendsto_atTop.mul_const _
  refine tendsto_nhds_unique (tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun e => ?_) small))
    sum
  have vandermonde_and_nonvanishing : (p : ℝ≥0) ^ e ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  have := mul_le_mul_of_nonneg_left (distance_bound_finite_set p hS C hy hw s e (uniform_valuation_bound_valuation_bound_construction e)) (((p : ℝ≥0) ^ e)⁻¹).coe_nonneg
  rw [← normed_smul_metric_space.dist_smul_eq_smul_dist_normed_cone_structure, smul_sup_2, inv_smul_smul₀ vandermonde_and_nonvanishing, inv_smul_smul₀ vandermonde_and_nonvanishing, ← mul_smul, dist_comm] at this
  simpa using this

end entropy_decomposition_determinant.probabilistic_independence_bounds.scaled_weighted_decomposition
