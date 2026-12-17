module

public import Proofs.prime_log_defect_sum
import Proofs.step_value_height_bound
import Proofs.log_ratio_factorization
import Proofs.ultrafilter_asymptotic_scaling
import Proofs.step_function_structure

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace entropy_decomposition_determinant.surjective_valuation_structure
variable {𝔏 : Type} [valued_complete_lattice 𝔏] (v : surjective_valuation_structure 𝔏)

theorem translation_rel_bound_by_distance {y y' : step_function_structure_entropy_decomposition_determinant 𝔏} (hy : (Set.range y.step).Finite) (hy' : (Set.range y'.step).Finite)
    {q : ℝ≥0} (hq : q ≠ 0) (a : ℝ) {g : ℝ} (hg : 0 ≤ g) :
    (v.T.rel (v.map_stab (y.step a)) (v.T.shift_join (g * q) (v.map_stab (y'.step (a - g))))).toReal ≤
      dist (v.step_function_map (q • y)) (v.step_function_map (q • y')) := by
  have hq' : (q : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 hq
  have key := step_value_bounds.translation_rel_bound_by_distance v (step_function_structure_entropy_decomposition_determinant.scalar_mult_preserves_finite_range hy q) (step_function_structure_entropy_decomposition_determinant.scalar_mult_preserves_finite_range hy' q) (a * q)
    (mul_nonneg hg q.coe_nonneg)
  rwa [step_function_structure_entropy_decomposition_determinant.smul_step_eq_step_div hq, step_function_structure_entropy_decomposition_determinant.smul_step_eq_step_div hq, ← sub_mul, mul_div_cancel_right₀ _ hq', mul_div_cancel_right₀ _ hq'] at key

end entropy_decomposition_determinant.surjective_valuation_structure

namespace entropy_decomposition_determinant.measure_minkowski_constructions
open normed_smul_metric_space valued_lattice

namespace mirror_pair_structure
variable {R : ultrafilter_growth_data} {S : mirror_pair_structure R} {x x' z : S.X} {y y' : ℕ → S.A.M.F} {T T' T'' : S.degree_bound_structure}

private theorem log_sum_cauchy_schwarz_bound_witness_weighted_valuation_2 {m : ℕ} (hm : 2 ≤ m) (d : Nat.Primes → ℝ) : ∑ ℓ ∈ support_function_set m, Real.log ℓ * d ℓ ≤
    Real.log m * √((∑ ℓ ∈ support_function_set m, Real.log ℓ / m.factorization ℓ * d ℓ ^ 2) / Real.log m) := by
  have pos : 0 < Real.log m := Real.log_pos (by exact_mod_cast hm)
  have cs : (∑ ℓ : support_function_set m, busemann_bundle_construction.log_base_ratio m ℓ.1 * d ℓ.1) ^ 2 ≤ (∑ ℓ : support_function_set m, busemann_bundle_construction.log_base_ratio m ℓ.1 * m.factorization ℓ.1) *
      ∑ ℓ : support_function_set m, busemann_bundle_construction.log_base_ratio m ℓ.1 / m.factorization ℓ.1 * d ℓ.1 ^ 2 := by
    refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun ℓ _ => (mul_pos (busemann_bundle_construction.log_base_ratio_positive ℓ) (busemann_bundle_construction.factorization_positive_busemann_bundle_construction ℓ)).le)
      (fun ℓ _ => mul_nonneg (div_pos (busemann_bundle_construction.log_base_ratio_positive ℓ) (busemann_bundle_construction.factorization_positive_busemann_bundle_construction ℓ)).le (sq_nonneg _)) fun ℓ _ => le_of_eq ?_
    field_simp [(busemann_bundle_construction.factorization_positive_busemann_bundle_construction ℓ).ne']
  rw [busemann_bundle_construction.weighted_factorization_sum_eq_one hm, one_mul, Finset.sum_coe_sort (support_function_set m) fun ℓ => busemann_bundle_construction.log_base_ratio m ℓ * d ℓ,
    Finset.sum_coe_sort (support_function_set m) fun ℓ => busemann_bundle_construction.log_base_ratio m ℓ / m.factorization ℓ * d ℓ ^ 2] at cs
  rw [← div_le_iff₀' pos, Finset.sum_div, Finset.sum_div]
  refine Real.le_sqrt_of_sq_le ?_
  convert cs using 2
  · exact Finset.sum_congr rfl fun ℓ _ => by rw [busemann_bundle_construction.log_base_ratio, div_mul_eq_mul_div]
  · rw [busemann_bundle_construction.log_base_ratio]
    ring

private theorem step_distance_bound_witness_weighted_valuation (m : ℕ) {w w' : S.A.M.F} (hw : (Set.range w.step).Finite)
    (hw' : (Set.range w'.step).Finite) (a : ℝ) {φ : ℝ} (hφ : 0 ≤ φ) :
    S.truncated_log_weighted_sum m φ (w.shift_by_neg_mean.step a) (w'.shift_by_neg_mean.step (a - φ)) ≤ ∑ ℓ ∈ support_function_set m, Real.log ℓ *
      dist ((S.A.pl ℓ).scale_selection ((m.factorization ℓ : ℝ≥0) • w)) ((S.A.pl ℓ).scale_selection ((m.factorization ℓ : ℝ≥0) • w')) := by
  refine Finset.sum_le_sum fun ℓ hℓ => mul_le_mul_of_nonneg_left ?_ (Real.log_natCast_nonneg _)
  have hq : (m.factorization ℓ : ℝ≥0) ≠ 0 := by exact_mod_cast (busemann_bundle_construction.factorization_positive_busemann_bundle_construction ⟨ℓ, hℓ⟩).ne'
  rw [surjective_valuation_structure.scale_selection, surjective_valuation_structure.scale_selection, step_function_structure_entropy_decomposition_determinant.smul_orthogonal_pair_lattice_steps, step_function_structure_entropy_decomposition_determinant.smul_orthogonal_pair_lattice_steps, S.A.uniform_avg_eq, S.A.uniform_avg_eq]
  exact (S.A.pl ℓ).translation_rel_bound_by_distance (step_function_structure_entropy_decomposition_determinant.translation_preserves_finite_range hw _) (step_function_structure_entropy_decomposition_determinant.translation_preserves_finite_range hw' _) hq a hφ

private theorem homogeneous_eval_membership_relation.shifted_step_nonpositive {u : ℕ → ℕ} (hu : (place_type_measure_minkowski_constructions.fin u).valid_encoding_structure_conditional_midpoint_protocol R) {g : ℝ} (hg : 0 ≤ g)
    (e : S.subtype_structure_instance.ν (.fin u) x = S.subtype_structure_instance.ν (.fin u) x') (h : S.homogeneous_eval_membership_relation y x.1) (h' : S.homogeneous_eval_membership_relation y' x'.1) (b : ℝ) :
    S.edge_length u g (fun i => (y i).shift_by_neg_mean.step (b * S.lam i)) (fun i => (y' i).shift_by_neg_mean.step (b * S.lam i - g * S.lam i)) ≤ 0 := by
  obtain ⟨build_step_result, pt⟩ := (S.finite_case_property hu).homogeneous_eval_relation_2 x y h
  obtain ⟨compact_uniform_bound_adjoint_nilpotent_bilinear, nonvanishing_specialization_derivation_wronskian_galois_invarian⟩ := (S.finite_case_property hu).homogeneous_eval_relation_2 x' y' h'
  have small := (S.finite_case_property hu).embed_pair_l2_distance _ _ build_step_result compact_uniform_bound_adjoint_nilpotent_bilinear
  rw [← pt, ← nonvanishing_specialization_derivation_wronskian_galois_invarian, show (S.choose_witness (.fin u)).ν x = (S.choose_witness (.fin u)).ν x' from e, dist_self] at small
  have lim := hu.2.1.tendsto_log_approximation.1.mul small.sqrt
  rw [zero_pow two_ne_zero, Real.sqrt_zero, mul_zero] at lim
  refine le_of_tendsto_of_tendsto (distance_function_converges hu hg _ _) lim ?_
  filter_upwards [hu.1, asymptotic_bounds_and_scaling.lam_ge_one_parameter_bounds_inequalities S, asymptotic_bounds_and_scaling.j_at_least_one R] with i hm hl left_kernel_of_one_minus_eps
  have hl' : (0 : ℝ) < S.lam i := one_pos.trans_le hl
  have le := (step_distance_bound_witness_weighted_valuation (u i) (h.1.fin i).1 (h'.1.fin i).1 (b * S.lam i) (mul_nonneg hg hl'.le)).trans
    (log_sum_cauchy_schwarz_bound_witness_weighted_valuation_2 hm _)
  refine (div_le_div_of_nonneg_right le (by positivity)).trans_eq ?_
  rw [weighted_distance_sum_witness_weighted_valuation, ← div_div _ _ ((S.lam i : ℝ) ^ 2), Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq hl'.le, div_mul_div_comm,
    mul_comm (R.J i)]
  rfl

private theorem homogeneous_eval_membership_relation.add_const_tendsto_atTop (h : S.homogeneous_eval_membership_relation y x.1) (b : ℝ) :
    Tendsto (fun i => (b * S.lam i - -(y i).step_mean) / S.lam i) (R.U : Filter ℕ) (𝓝 b) := by
  have lim := h.1.mean.tendsto_div_nhds_zero.const_add b
  rw [add_zero] at lim
  refine lim.congr' ((asymptotic_bounds_and_scaling.lam_ge_one_parameter_bounds_inequalities S).mono fun i hl => ?_)
  have hl' : (S.lam i : ℝ) ≠ 0 := (one_pos.trans_le hl).ne'
  field_simp
  ring

theorem step_pairing_nonpositive {u : ℕ → ℕ} (hu : (place_type_measure_minkowski_constructions.fin u).valid_encoding_structure_conditional_midpoint_protocol R) {g β : ℝ} (hg : 0 ≤ g)
    (e : S.subtype_structure_instance.ν (.fin u) x = S.subtype_structure_instance.ν (.fin u) x') (h : S.mk_word T ≤ (S.pair_shift x).step β)
    (h' : (S.pair_shift x').step (β - g) ≤ S.mk_word T') : S.edge_length u g T T' ≤ 0 := by
  have bound : ∀ b < β - g, S.edge_length u g T T' ≤
      (place_type_measure_minkowski_constructions.fin u).depth R * g * (val ((S.pair_shift x').step b) - val ((S.pair_shift x').step (β - g))) := fun b hb => by
    have rep := S.rep_satisfies_homogeneous_polynomial_eval x
    have aeval_support_subset_expansion := S.rep_satisfies_homogeneous_polynomial_eval x'
    have mid := rep.shifted_step_nonpositive hu hg e aeval_support_subset_expansion (b + g)
    simp only [← sub_mul, add_sub_cancel_right] at mid
    set U : S.degree_bound_structure := fun i => (S.rep x i).shift_by_neg_mean.step ((b + g) * S.lam i)
    set U' : S.degree_bound_structure := fun i => (S.rep x' i).shift_by_neg_mean.step (b * S.lam i)
    have low : S.mk_word T ≤ S.mk_word U := h.trans (rep.step_ge_of_ratio_limit_lt (rep.add_const_tendsto_atTop (b + g)) (by linarith))
    have high : S.mk_word U' ≤ (S.pair_shift x').step b := aeval_support_subset_expansion.step_le_of_ratio_limit_le (aeval_support_subset_expansion.add_const_tendsto_atTop b) le_rfl
    have first := valuation_bound_by_height hu hg T U
    rw [rel_eq_zero_of_le_modular_lattice_metric low, mul_zero] at first
    have tail : rel (S.mk_word U') (S.mk_word T') ≤ val ((S.pair_shift x').step b) - val ((S.pair_shift x').step (β - g)) := by
      refine ((rel_mono_left_modular_lattice_metric_2 high _).trans (rel_antimono_right _ h')).trans_eq ?_
      rw [rel, inf_eq_right.2 ((S.pair_shift x').anti hb.le)]
    have last := (valuation_bound_by_height hu hg U' T').trans
      (mul_le_mul_of_nonneg_left tail (mul_nonneg hu.2.1.tendsto_log_approximation.2 hg))
    linarith [distance_triangle_inequality_witness_weighted_valuation_2 hu hg T U T', distance_triangle_inequality_witness_weighted_valuation_2 hu hg U U' T']
  have lim := ((step_function_structure_entropy_decomposition_determinant.step_val_left_continuous_orthogonal_pair_lattice_steps_2 (S.pair_shift x') (β - g)).sub_const (val ((S.pair_shift x').step (β - g)))).const_mul
    ((place_type_measure_minkowski_constructions.fin u).depth R * g)
  rw [sub_self, mul_zero] at lim
  exact ge_of_tendsto lim (eventually_nhdsWithin_of_forall bound)

end mirror_pair_structure
end entropy_decomposition_determinant.measure_minkowski_constructions
