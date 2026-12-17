module

public import Proofs.tangent_cover_integrability
import Proofs.gaussian_truncated_expectation
import Proofs.artin_hasse_coefficients
import Proofs.tube_containment_relations

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space
set_option warn.classDefReducibility false
set_option linter.unusedSectionVars false
universe u

variable {N : Type} [class_with_size_at_least_two N] [DecidableEq N] {Q : path_2 N → Prop} {J f : functional_on_states_type N} {Δ : ℕ → functional_on_states_type N}

namespace valuation_data_entropy_decomposition_determinant_2
variable (R : valuation_data_entropy_decomposition_determinant_2 Q f)
variable (hQ : closed_property Q) (hf : entropy_admissibility Q f) (hp : additive_on_segments Q f) {x : path_2 N}

include hQ in
private theorem T_o_in_C_unit : R.T.o ∈ R.T.C Unit := R.U_zero ▸ R.mem _ hQ.zero
include hQ in
private theorem in_C_unit (hx : Q x) (β t : ℝ) : R.valuation_sub_level_set x β t ∈ R.T.C Unit :=
  (R.T.C Unit).inf_mem (R.T_o_in_C_unit hQ) (R.T.power_in_span _ _ (R.mem _ (hQ.scale hx (Real.exp_pos t))))

include hQ hf hp
theorem antitone_tangent_valuation_rate_functionals_3 (hx : Q x) (β : ℝ) : Antitone (R.valuation_sub_level_set x β) := fun t _ h =>
  le_inf inf_le_left (R.monotone_tube_containment hQ hf hp hx (Real.exp_pos t) (Real.exp_le_exp.2 h) β)
private theorem range_bound (hx : Q x) (β : ℝ) : R.T.is_supremum_in_C (Set.range (R.valuation_sub_level_set x β)) (R.upper_set x β) :=
  (ring_like_structure_on_relation.antitone_family_converges_to_sup (R.in_C_unit hQ hx β) (R.antitone_tangent_valuation_rate_functionals_3 hQ hf hp hx β)).1
private theorem rate_function_in_unit_ball (hx : Q x) (β : ℝ) : R.upper_set x β ∈ R.T.C Unit := (R.range_bound hQ hf hp hx β).1
private theorem rate_le_approximation (hx : Q x) (β t : ℝ) : R.upper_set x β ≤ R.valuation_sub_level_set x β t := (R.range_bound hQ hf hp hx β).2.1 _ ⟨t, rfl⟩
private theorem d_rt_to_at_top (hx : Q x) (β φ : ℝ) :
    R.T.todistance_structure_entropy_decomposition_determinant.witt_congruence_pair atTop (R.valuation_sub_level_set x β) fun _ => R.T.shift_join φ (R.upper_set x β) :=
  (ring_like_structure_on_relation.antitone_family_converges_to_sup (R.in_C_unit hQ hx β) (R.antitone_tangent_valuation_rate_functionals_3 hQ hf hp hx β)).2 φ
private theorem support_of_rate_scaled (hx : Q x) (β : ℝ) {φ : ℝ} (hφ : 0 ≤ φ) :
    R.T.cross_rel (R.upper_set x β) φ = φ * gaussian_tail_probability_entropy_decomposition_determinant x.norm β := by
  refine tendsto_nhds_unique
    (ring_like_structure_on_relation.tendsto_shift_lift_convexity (R.rate_function_in_unit_ball hQ hf hp hx β) (R.rate_le_approximation hQ hf hp hx β) (R.d_rt_to_at_top hQ hf hp hx β φ))
    (((limit_difference x.norm β hφ).comp Real.tendsto_exp_atTop).congr fun t => ?_)
  rw [valuation_sub_level_set, R.tube_difference_identity hQ hf hp (hQ.scale hx (Real.exp_pos t)) _ hφ, (hQ.plus hx).norm_smul_admissible_path_inner_product_2 (Real.exp_pos t),
    Function.comp_apply]
theorem transform_holds (hx : Q x) (β : ℝ) :
    R.T.is_admissible_sub (R.upper_set x β) ∧ R.T.rank_in_subset (R.upper_set x β) = gaussian_tail_probability_entropy_decomposition_determinant x.norm β := by
  have rk : R.T.rank_in_subset (R.upper_set x β) = gaussian_tail_probability_entropy_decomposition_determinant x.norm β := (R.support_of_rate_scaled hQ hf hp hx β zero_le_one).trans (one_mul _)
  have ho : R.upper_set x β ≤ R.T.o.pow Unit := (R.rate_le_approximation hQ hf hp hx β 0).trans (inf_le_left.trans (matroid_structure_entropy_decomposition_determinant_2.Sub.sub_pow_unit_eq_id _).ge)
  exact ⟨(ring_like_structure_on_relation.linear_iff_weight_is_linear (R.rate_function_in_unit_ball hQ hf hp hx β) ho).2 fun φ hφ => rk ▸ R.support_of_rate_scaled hQ hf hp hx β hφ, rk⟩
theorem rate_antitone (hx : Q x) : Antitone (R.upper_set x) := fun β β' h => by
  refine (R.range_bound hQ hf hp hx β).2.2 _ (R.rate_function_in_unit_ball hQ hf hp hx β') ?_
  rintro _ ⟨t, rfl⟩
  exact (R.rate_le_approximation hQ hf hp hx β' t).trans (inf_le_inf_left _ (ring_like_structure_on_relation.shift_antitone_in_t
    (mul_le_mul_of_nonneg_left h (Real.exp_pos t).le) (R.mem _ (hQ.scale hx (Real.exp_pos t)))))
set_option linter.unusedVariables false in
theorem rate_scaling_invariance (hx : Q x) {ξ : ℝ} (hξ : 0 < ξ) (β : ℝ) : R.upper_set (x.loc_scale ξ) (ξ * β) = R.upper_set x β := by
  have e : R.valuation_sub_level_set (x.loc_scale ξ) (ξ * β) = R.valuation_sub_level_set x β ∘ fun t => t + Real.log ξ := by
    funext t
    simp only [valuation_sub_level_set, Function.comp_apply, Real.exp_add, Real.exp_log hξ, path_2.scale_scale_mul, mul_assoc]
  rw [upper_set, upper_set, e, (add_right_surjective _).range_comp]
theorem rate_of_zero_element (β : ℝ) : R.upper_set path_2.zero_2 β = if β ≤ 0 then R.T.o else ⊥ := by
  obtain ⟨pure, rk⟩ := R.transform_holds hQ hf hp hQ.zero β
  rw [(hQ.plus hQ.zero).val_norm_eq_zero_iff.2 rfl, at_zero_entropy_decomposition_determinant_2] at rk
  split_ifs with h
  · rw [ite_eq_left h] at rk
    refine (pure.eq_of_le_and_rev_le ring_like_structure_on_relation.top_submodule_is_full_rank.1 pure.2.1 ?_).trans (matroid_structure_entropy_decomposition_determinant_2.Sub.sub_pow_unit_eq_id _)
    rw [ring_like_structure_on_relation.top_submodule_is_full_rank.2, rk, Fintype.card_unit, Nat.cast_one]
  · rw [ite_eq_right h] at rk
    exact (ring_like_structure_on_relation.bot_is_linear_with_zero.1.eq_of_le_and_rev_le pure bot_le (rk.trans ring_like_structure_on_relation.bot_is_linear_with_zero.2.symm).le).symm
theorem rate_range_dense_in_dual (hx : Q x) : R.T.is_infimum_in_C (Set.range fun β => R.T.power_sum_product_bound (-β) (R.upper_set x β)) (R.U x) := by
  have hC := R.mem x hx
  have rk := fun β => (R.transform_holds hQ hf hp hx β).2
  obtain ⟨n, hn, sup, atom_2⟩ := ring_like_structure_on_relation.exists_lub_full_integral (fun β => (R.transform_holds hQ hf hp hx β).1)
    (R.rate_antitone hQ hf hp hx) (by simpa only [rk, Fintype.card_unit, Nat.cast_one] using minus_step_integrable _)
  simp only [rk, Fintype.card_unit, Nat.cast_one, integral_shifted_step_function_zero] at atom_2
  obtain ⟨-, -, h_zero_tangent⟩ := R.existence_of_zero_tangent_under_bound hQ hf (fun I x x' ϑ a b c => (hp I x x' ϑ a b c).le) hx
  have le : n ≤ R.U x := sup.2.2 _ hC <| by
    rintro _ ⟨β, rfl⟩
    have h : R.upper_set x β ≤ R.T.power_sum_product_bound β (R.U x) := by
      simpa only [Real.exp_zero, one_mul, path_2.scalar_one_action_id] using (R.rate_le_approximation hQ hf hp hx β 0).trans inf_le_right
    have := (ring_like_structure_on_relation.shift_le_iff (-β) (R.rate_function_in_unit_ball hQ hf hp hx β) (R.T.power_in_span _ _ hC)).2 h
    rwa [← ring_like_structure_on_relation.sum_le_exp_ge_two _ _ hC, neg_add_cancel, ring_like_structure_on_relation.shift_zero_eq_id_shift_lift_convexity hC] at this
  exact ring_like_structure_on_relation.eq_of_le_and_rank_le_shift_lift_convexity hn (R.unit_in_M hx) le (h_zero_tangent.trans atom_2.symm).le ▸ sup
theorem rate_equivariance_under_group_action (a : R.T.group_action_on_matroid (exists_renaming_subgroup N)) (ha : ∀ (g : exists_renaming_subgroup N) x, Q x → a.app g (R.U x) = R.U (x.move g.1))
    (g : exists_renaming_subgroup N) (hx : Q x) (β : ℝ) : a.app g (R.upper_set x β) = R.upper_set (x.move g.1) β := by
  have e : ∀ t, a.app g (R.valuation_sub_level_set x β t) = R.valuation_sub_level_set (x.move g.1) β t := fun t => by
    have hs := hQ.scale hx (Real.exp_pos t)
    have ho := a.o g Unit
    rw [matroid_structure_entropy_decomposition_determinant_2.Sub.sub_pow_unit_eq_id] at ho
    rw [valuation_sub_level_set, a.combine_x g (R.T_o_in_C_unit hQ) (R.T.power_in_span _ _ (R.mem _ hs)), ho, a.power_sum_product_bound g _ _ (R.mem _ hs), ha g _ hs,
      path_2.move_commutes_with_scaling, valuation_sub_level_set]
  have := a.app_preserves_sup g (Set.forall_mem_range.2 (R.in_C_unit hQ hx β)) (R.range_bound hQ hf hp hx β)
  rw [← Set.range_comp, show a.app g ∘ R.valuation_sub_level_set x β = _ from funext e] at this
  exact this.unique_2 (R.range_bound hQ hf hp (hQ.move hx g.2) β)
private theorem tendsto_matrix_rate_support {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) {y : κ → path_2 N}
    (hy : ∀ i, Q (y i)) (b : κ → ℝ) (φ : ℝ) :
    Tendsto (fun t => R.T.cross_rel (matroid_structure_entropy_decomposition_determinant_2.Sub.matrix_image v fun i => R.valuation_sub_level_set (y i) (b i) t) φ) atTop
      (𝓝 (R.T.cross_rel (matroid_structure_entropy_decomposition_determinant_2.Sub.matrix_image v fun i => R.upper_set (y i) (b i)) φ)) :=
  ring_like_structure_on_relation.tendsto_shift_lift_convexity (ring_like_structure_on_relation.matrix_sub_cone_member_in_cone v fun i => R.rate_function_in_unit_ball hQ hf hp (hy i) _)
    (fun t => Finset.sup_mono_fun fun i _ => matroid_structure_entropy_decomposition_determinant_2.Sub.valuation_mono_sub _ (R.rate_le_approximation hQ hf hp (hy i) _ t))
    (ring_like_structure_on_relation.matrix_linear_comb_tendsto v fun i => R.d_rt_to_at_top hQ hf hp (hy i) _ φ)
set_option linter.unusedVariables false in
theorem rate_matrix_scaling_homogeneity {infinite_place_coefficient_data : Type} (x x' : infinite_place_coefficient_data → path_2 N) (hx : ∀ a, Q (x a)) (hx' : ∀ a, Q (x' a))
    (z : ∃ a, x a = path_2.zero_2 ∧ x' a = path_2.zero_2) (c : ℝ) (hc : 0 < c)
    (e : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (a : κ → infinite_place_coefficient_data) (ξ β : κ → ℝ),
      (∀ i, 0 < ξ i) → has_standard_column_property v → f ⟨v, fun i => (x' (a i)).loc_scale (ξ i), fun i => c * β i⟩ =
        c * f ⟨v, fun i => (x (a i)).loc_scale (ξ i), β⟩)
    {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (a : κ → infinite_place_coefficient_data) (b : κ → ℝ) {φ : ℝ} (hφ : 0 ≤ φ) :
    R.T.cross_rel (matroid_structure_entropy_decomposition_determinant_2.Sub.matrix_image v fun i => R.upper_set (x' (a i)) (c * b i)) (c * φ) =
      c * R.T.cross_rel (matroid_structure_entropy_decomposition_determinant_2.Sub.matrix_image v fun i => R.upper_set (x (a i)) (b i)) φ := by
  obtain ⟨a₀, h₀, h₀'⟩ := z
  refine tendsto_nhds_unique (R.tendsto_matrix_rate_support hQ hf hp v (fun i => hx' (a i)) _ _)
    (((R.tendsto_matrix_rate_support hQ hf hp v (fun i => hx (a i)) _ _).const_mul c).congr fun t => ?_)
  let y (x : infinite_place_coefficient_data → path_2 N) (p : infinite_place_coefficient_data × Set.Ioi (0 : ℝ)) : path_2 N := (x p.1).loc_scale p.2
  let U (p : (infinite_place_coefficient_data × Set.Ioi (0 : ℝ)) × ℝ) := R.T.power_sum_product_bound p.2 (R.U (y x p.1))
  let U' (p : (infinite_place_coefficient_data × Set.Ioi (0 : ℝ)) × ℝ) := R.T.power_sum_product_bound (c * p.2) (R.U (y x' p.1))
  have hy : ∀ p, Q (y x p) := fun p => hQ.scale (hx _) p.2.2
  have hy' : ∀ p, Q (y x' p) := fun p => hQ.scale (hx' _) p.2.2
  let p₀ : infinite_place_coefficient_data × Set.Ioi (0 : ℝ) := (a₀, ⟨1, one_pos⟩)
  have z : y x p₀ = path_2.zero_2 ∧ y x' p₀ = path_2.zero_2 := by simp only [y, p₀, path_2.scalar_one_action_id, h₀, h₀', and_self]
  have ho := R.T_o_in_C_unit hQ
  obtain ⟨B, hB⟩ := FullRankSubmoduleExpression.hensel_derivative_val_one_power_divisibility.{0} (R := ℤ) (p₀, φ) ρ
  obtain ⟨E, hE⟩ := FullRankSubmoduleExpression.exists_eval_join_bound.{0} v (fun i => (FullRankSubmoduleExpression.gen (p₀, 0)).mixed_transform 1
    (.gen ((a i, ⟨Real.exp t, Real.exp_pos t⟩), Real.exp t * b i))) B
  have key := (FullRankSubmoduleExpression.eval_weight_scaling R.T.tonorm_structure_entropy_decomposition_determinant R.T.tonorm_structure_entropy_decomposition_determinant U U' (fun p => ring_like_structure_on_relation.eval_of_le_member_in_le _ (R.unit_in_M (hy _)))
    (fun p => ring_like_structure_on_relation.eval_of_le_member_in_le _ (R.unit_in_M (hy' _))) ⟨c, hc.le⟩
    (fun v α ratio_le_sum_cross => R.scaling_preserves_tangent_sup hQ (y x) (y x') hy hy' ⟨p₀, z⟩ c
      (fun v a β ratio_le_sum_cross => e v (fun i => (a i).1) (fun i => (a i).2) β (fun i => (a i).2.2) ratio_le_sum_cross) hc v ratio_le_sum_cross
      (fun i => (α i).1) fun i => (α i).2) E B).2
  simp only [hE, hB, FullRankSubmoduleExpression.eval, distance_structure_entropy_decomposition_determinant.rel_sup_right, U, U', z.1, z.2, R.U_zero, mul_zero, ring_like_structure_on_relation.shift_zero_eq_id_shift_lift_convexity ho,
    matroid_structure_entropy_decomposition_determinant_2.Sub.sub_comap_one, ← ring_like_structure_on_relation.power_le_exp_ge_two _ ho, mul_left_comm c] at key
  simp only [ring_like_structure_on_relation.cross_rel, valuation_sub_level_set]
  rw [key, ENNReal.toReal_mul]
  rfl
end valuation_data_entropy_decomposition_determinant_2

end entropy_decomposition_determinant
