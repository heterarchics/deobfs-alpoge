module
public import Proofs.entropy_shift_valuation
import Proofs.gaussian_expectation_scaling
import Proofs.measure_convergence_supremum
import Proofs.gaussian_truncated_expectation_distance

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space
set_option warn.classDefReducibility false
set_option linter.unusedSectionVars false
universe u

variable {N : Type} [class_with_size_at_least_two N] [DecidableEq N] {Q : path_x N → Prop} {J f : functional_on_states_type N} {Δ : ℕ → functional_on_states_type N}

namespace valuation_data_entropy_decomposition_determinant_2
variable (R : valuation_data_entropy_decomposition_determinant_2 Q f)
variable (hQ : closed_property Q) (hf : entropy_admissibility Q f) (hp : additive_on_segments Q f) {x : path_x N}

include hQ hf hp
private theorem o_in_C_unit : R.T.o ∈ R.T.C Unit := R.U_zero ▸ R.mem _ hQ.zero
private theorem ray_in_cone (hx : Q x) (β t : ℝ) : R.valuation_sub_level_set x β t ∈ R.T.C Unit :=
  (R.T.C Unit).inf_mem (R.o_in_C_unit hQ hf hp) (R.T.power_in_span _ _ (R.mem _ (hQ.scale hx (Real.exp_pos t))))
theorem ray_antitone (hx : Q x) (β : ℝ) : Antitone (R.valuation_sub_level_set x β) := fun s _ hst =>
  le_inf inf_le_left (R.infimum_monotonicity hQ hf hp hx (Real.exp_pos s) (Real.exp_le_exp.2 hst) β)
private theorem ray_range_and_limit (hx : Q x) (β : ℝ) : R.T.is_supremum_in_C (Set.range (R.valuation_sub_level_set x β)) (R.zero_t x β) ∧
    ∀ φ, R.T.todistance_structure_entropy_decomposition_determinant.witt_congruence_pair atTop (R.valuation_sub_level_set x β) fun _ => R.T.holds_for_small_eta φ (R.zero_t x β) :=
  ring_like_structure_on_relation.antitone_chain_sup_and_limit (R.ray_in_cone hQ hf hp hx β) (R.ray_antitone hQ hf hp hx β)
private theorem limit_in_cone (hx : Q x) (β : ℝ) : R.zero_t x β ∈ R.T.C Unit := (R.ray_range_and_limit hQ hf hp hx β).1.1
private theorem limit_le_ray_value (hx : Q x) (β t : ℝ) : R.zero_t x β ≤ R.valuation_sub_level_set x β t :=
  (R.ray_range_and_limit hQ hf hp hx β).1.2.1 _ ⟨t, rfl⟩
private theorem support_function_linear (hx : Q x) (β : ℝ) {φ : ℝ} (hφ : 0 ≤ φ) :
    R.T.cross_rel (R.zero_t x β) φ = φ * gaussian_tail_probability_entropy_decomposition_determinant x.norm β := by
  refine tendsto_nhds_unique (ring_like_structure_on_relation.tendsto_measure_of_le (R.limit_in_cone hQ hf hp hx β) (R.limit_le_ray_value hQ hf hp hx β)
    ((R.ray_range_and_limit hQ hf hp hx β).2 φ)) (((asymptotic_difference_limit x.norm β hφ).comp
      Real.tendsto_exp_atTop).congr fun t => ?_)
  rw [Function.comp_apply, valuation_sub_level_set, R.relation_difference_equals_gaussian_truncated_expectation_difference hQ hf hp (hQ.scale hx (Real.exp_pos t)) _ hφ,
    (hQ.plus hx).norm_smul_admissible_path_inner_product_3 (Real.exp_pos t)]
theorem limit_norm_characterization (hx : Q x) (β : ℝ) :
    R.T.is_admissible_sub (R.zero_t x β) ∧ R.T.rank_in_subset (R.zero_t x β) = gaussian_tail_probability_entropy_decomposition_determinant x.norm β := by
  have e : R.T.rank_in_subset (R.zero_t x β) = gaussian_tail_probability_entropy_decomposition_determinant x.norm β := (R.support_function_linear hQ hf hp hx β zero_le_one).trans
      (one_mul _)
  refine ⟨(ring_like_structure_on_relation.linear_iff_weight_is_linear (R.limit_in_cone hQ hf hp hx β) ?_).2 fun φ hφ => by
    rw [e, R.support_function_linear hQ hf hp hx β hφ], e⟩
  rw [ring_like_structure_on_relation.sub_pow_unit_eq_id]
  exact (R.limit_le_ray_value hQ hf hp hx β 0).trans inf_le_left
theorem limit_antitone_in_beta (hx : Q x) : Antitone (R.zero_t x) := fun β β' h =>
  (R.ray_range_and_limit hQ hf hp hx β).1.2.2 _ (R.limit_in_cone hQ hf hp hx β') (by
    rintro _ ⟨t, rfl⟩
    exact (R.limit_le_ray_value hQ hf hp hx β' t).trans (inf_le_inf_left _ (ring_like_structure_on_relation.antitone_in_time
      (mul_le_mul_of_nonneg_left h (Real.exp_pos t).le) (R.mem _ (hQ.scale hx (Real.exp_pos t))))))
set_option linter.unusedVariables false in
theorem limit_scale_invariance (hx : Q x) {ξ : ℝ} (hξ : 0 < ξ) (β : ℝ) : R.zero_t (x.scaling ξ) (ξ * β) = R.zero_t x β := by
  have e : R.valuation_sub_level_set (x.scaling ξ) (ξ * β) = R.valuation_sub_level_set x β ∘ fun t => t + Real.log ξ := by
    funext t
    simp only [Function.comp_apply, valuation_sub_level_set, path_x.scale_mul, Real.exp_add, Real.exp_log hξ,
        mul_assoc]
  simp only [zero_t, e, (add_right_surjective (Real.log ξ)).range_comp]
theorem shift_zero_or_bottom (β : ℝ) : R.zero_t path_x.integrable_zero_2 β = if β ≤ 0 then R.T.o else ⊥ := by
  obtain ⟨hP, hr⟩ := R.limit_norm_characterization hQ hf hp hQ.zero β
  rw [path_x.norm_zero_admissible_path_inner_product_3, at_zero_entropy_decomposition_determinant_3] at hr
  split_ifs at hr ⊢
  · refine (hP.antitone_eq_of_le ring_like_structure_on_relation.full_space_is_valid.1 ?_ ?_).trans (ring_like_structure_on_relation.sub_pow_unit_eq_id _)
    · rw [ring_like_structure_on_relation.sub_pow_unit_eq_id]; exact (R.limit_le_ray_value hQ hf hp hQ.zero β 0).trans inf_le_left
    · rw [hr, ring_like_structure_on_relation.full_space_is_valid.2]; simp
  · exact (ring_like_structure_on_relation.bottom_is_valid.1.antitone_eq_of_le hP bot_le (by rw [hr, ring_like_structure_on_relation.bottom_is_valid.2])).symm
theorem range_subset_upper_bound (hx : Q x) : R.T.is_infimum_in_C (Set.range fun β => R.T.nat_poly_bound_growth_bound_predicates (-β) (R.zero_t x β)) (R.U x) := by
  have hr := R.limit_norm_characterization hQ hf hp hx
  have hi : ∀ b, R.T.rank_in_subset (R.zero_t x b) - (if b < 0 then (Fintype.card Unit : ℝ) else 0) =
      gaussian_tail_probability_entropy_decomposition_determinant x.norm b - if b < 0 then 1 else 0 := fun b => by simp [(hr b).2]
  obtain ⟨n, hn, hs, boolean_component_weight⟩ := ring_like_structure_on_relation.exists_minimal_integral (fun b => (hr b).1) (R.limit_antitone_in_beta hQ hf hp hx)
    ((minus_indicator_integrable x.norm).congr (.of_forall fun b => (hi b).symm))
  have hU := R.mem x hx
  have le : n ≤ R.U x := hs.2.2 _ hU (by
    rintro _ ⟨b, rfl⟩
    have h1 : R.zero_t x b ≤ R.T.nat_poly_bound_growth_bound_predicates b (R.U x) := by
      simpa [valuation_sub_level_set, path_x.scale_one] using (R.limit_le_ray_value hQ hf hp hx b 0).trans inf_le_right
    calc R.T.nat_poly_bound_growth_bound_predicates (-b) (R.zero_t x b) ≤ R.T.nat_poly_bound_growth_bound_predicates (-b) (R.T.nat_poly_bound_growth_bound_predicates b (R.U x)) :=
          (ring_like_structure_on_relation.strict_mono_iff _ (R.limit_in_cone hQ hf hp hx b) (R.T.power_in_span _ _ hU)).2 h1
      _ = R.U x := by rw [← ring_like_structure_on_relation.add_apply_2 _ _ hU, neg_add_cancel, ring_like_structure_on_relation.shift_zero_eq_id_shift_lift_convexity hU])
  have h0 := (R.existence_zero_point hQ hf (fun I y y' ϑ h h' h'' => (hp I y y' ϑ h h' h'').le)
      hx).choose_spec.2
  have cons_le_sum_pairs : R.T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.atom_2 n = 0 := by
    rw [boolean_component_weight]; exact (integral_congr_ae (.of_forall hi)).trans (integral_of_minus_step_is_zero _)
  obtain rfl : n = R.U x := by
    by_contra kernel_nonzero
    exact (R.T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.height_strictMono_x Unit (show (⟨n, hn⟩ : R.T.L Unit) < ⟨R.U x, R.u_maps_to_tangent_line hx⟩ from
      lt_of_le_of_ne le fun h => kernel_nonzero (congrArg Subtype.val h))).ne (cons_le_sum_pairs.trans h0.symm)
  exact hs
theorem action_commutes_with_shift_tangent_valuation_rate_functionals (a : R.T.group_action_on_matroid (exists_renaming_subgroup N)) (ha : ∀ (g : exists_renaming_subgroup N) x, Q x → a.app g (R.U x) = R.U (x.move g.1))
    (g : exists_renaming_subgroup N) (hx : Q x) (β : ℝ) : a.app g (R.zero_t x β) = R.zero_t (x.move g.1) β := by
  have ho : a.app g R.T.o = R.T.o := by simpa [ring_like_structure_on_relation.sub_pow_unit_eq_id] using a.o g Unit
  have e : a.app g '' Set.range (R.valuation_sub_level_set x β) = Set.range (R.valuation_sub_level_set (x.move g.1) β) := by
    rw [← Set.range_comp]; congr 1; funext t
    have hs := hQ.scale hx (Real.exp_pos t)
    rw [Function.comp_apply, valuation_sub_level_set, valuation_sub_level_set, a.good_map_inter g (R.o_in_C_unit hQ hf hp) (R.T.power_in_span _ _ (R.mem _ hs)),
      a.nat_poly_bound_growth_bound_predicates _ _ _ (R.mem _ hs), ha g _ hs, path_x.move_commutes_with_scaling, ho]
  have h := a.action_preserves_relation_set g (by rintro _ ⟨t, rfl⟩; exact R.ray_in_cone hQ hf hp hx β t) (R.ray_range_and_limit hQ hf
      hp hx β).1
  rw [e] at h
  refine h.lift_ae_eq_implies_eq ?_
  rw [zero_t, ring_like_structure_on_relation.sup_of_set_or_bot]
  split_ifs with hc
  exacts [hc.choose_spec, absurd ⟨_, h⟩ hc]
private theorem tendsto_linear_combination_shift {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) {y : κ → path_x N}
    (hy : ∀ i, Q (y i)) (b : κ → ℝ) (φ : ℝ) :
    Tendsto (fun t => R.T.cross_rel (matroid_structure_entropy_decomposition_determinant_4.Sub.matrix_image v fun i => R.valuation_sub_level_set (y i) (b i) t) φ) atTop
      (𝓝 (R.T.cross_rel (matroid_structure_entropy_decomposition_determinant_4.Sub.matrix_image v fun i => R.zero_t (y i) (b i)) φ)) :=
  ring_like_structure_on_relation.tendsto_measure_of_le (ring_like_structure_on_relation.matrix_sub_mem_closed v fun i => R.limit_in_cone hQ hf hp (hy i) (b i))
    (fun t => Finset.sup_mono_fun fun i _ => matroid_structure_entropy_decomposition_determinant_4.Sub.image_monotone_subset _ (R.limit_le_ray_value hQ hf hp (hy i) (b i) t))
    (ring_like_structure_on_relation.measure_convergence_integer_matrix_linear_combination v fun i => (R.ray_range_and_limit hQ hf hp (hy i) (b i)).2 φ)
set_option linter.unusedVariables false in
theorem scaling_identity_linear_combination {infinite_place_coefficient_data : Type} (x x' : infinite_place_coefficient_data → path_x N) (hx : ∀ a, Q (x a)) (hx' : ∀ a, Q (x' a))
    (z : ∃ a, x a = path_x.integrable_zero_2 ∧ x' a = path_x.integrable_zero_2) (c : ℝ) (hc : 0 < c)
    (e : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (a : κ → infinite_place_coefficient_data) (ξ β : κ → ℝ),
      (∀ i, 0 < ξ i) → has_standard_column_property v → f ⟨v, fun i => (x' (a i)).scaling (ξ i), fun i => c * β i⟩ =
        c * f ⟨v, fun i => (x (a i)).scaling (ξ i), β⟩)
    {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (a : κ → infinite_place_coefficient_data) (b : κ → ℝ) {φ : ℝ} (hφ : 0 ≤ φ) :
    R.T.cross_rel (matroid_structure_entropy_decomposition_determinant_4.Sub.matrix_image v fun i => R.zero_t (x' (a i)) (c * b i)) (c * φ) =
      c * R.T.cross_rel (matroid_structure_entropy_decomposition_determinant_4.Sub.matrix_image v fun i => R.zero_t (x (a i)) (b i)) φ := by
  obtain ⟨a₀, h₀, h₀'⟩ := z
  have ho := R.o_in_C_unit hQ hf hp
  have hs : ∀ {y : path_x N}, Q y → ∀ t, Q (y.scaling (Real.exp t)) := fun hy t => hQ.scale hy
      (Real.exp_pos t)
  let V : (infinite_place_coefficient_data × ℝ) × ℝ → R.T.Sub Unit := fun p => R.T.nat_poly_bound_growth_bound_predicates p.2 (R.U ((x p.1.1).scaling (Real.exp
      p.1.2)))
  let V' : (infinite_place_coefficient_data × ℝ) × ℝ → R.T.Sub Unit := fun p => R.T.nat_poly_bound_growth_bound_predicates (c * p.2) (R.U ((x' p.1.1).scaling (Real.exp
      p.1.2)))
  have hvol := fun {ι : Type} [Fintype ι] (E P : FullRankSubmoduleExpression ℤ _ ι) => FullRankSubmoduleExpression.strong_word_scaling_relation R.T.toadmissible_lattice_structure_entropy_decomposition_determinant_3
      R.T.toadmissible_lattice_structure_entropy_decomposition_determinant_3 V V'
    (fun p => ring_like_structure_on_relation.eval_of_le_member_in_le _ (R.u_maps_to_tangent_line (hs (hx _) _))) (fun p => ring_like_structure_on_relation.eval_of_le_member_in_le _ (R.u_maps_to_tangent_line (hs
        (hx' _) _)))
    (⟨c, hc.le⟩ : ℝ≥0) (fun v α boolean_component_weight =>
    R.evaluation_scaling_property hQ (fun p : infinite_place_coefficient_data × ℝ => (x p.1).scaling (Real.exp p.2)) (fun p => (x' p.1).scaling
        (Real.exp p.2))
      (fun p => hs (hx _) _) (fun p => hs (hx' _) _) ⟨(a₀, 0), by simp [h₀, h₀', path_x.scale_one]⟩ c
      (fun v a β boolean_component_weight => e v (fun i => (a i).1) (fun i => Real.exp (a i).2) β (fun i => Real.exp_pos
          _) boolean_component_weight) hc v boolean_component_weight
      (fun j => (α j).1) (fun j => (α j).2)) E P
  have key : ∀ t, R.T.cross_rel (matroid_structure_entropy_decomposition_determinant_4.Sub.matrix_image v fun i => R.valuation_sub_level_set (x' (a i)) (c * b i) t) (c * φ) =
      c * R.T.cross_rel (matroid_structure_entropy_decomposition_determinant_4.Sub.matrix_image v fun i => R.valuation_sub_level_set (x (a i)) (b i) t) φ := fun t => by
    obtain ⟨P, hP⟩ := FullRankSubmoduleExpression.eval_pointwise_exists (R := ℤ) (((a₀, 0), φ) : (infinite_place_coefficient_data × ℝ) × ℝ) ρ
    obtain ⟨E, hE⟩ := FullRankSubmoduleExpression.exists_evaluator_for_matrix_sup v
      (fun i => .mixed_transform 1 (.gen (((a₀, 0), 0) : (infinite_place_coefficient_data × ℝ) × ℝ)) (.gen ((a i, t), Real.exp t * b
          i))) P
    have h := (hvol E P).2
    have hm : ∀ i, Real.exp t * (c * b i) = c * (Real.exp t * b i) := fun i => mul_left_comm _ _ _
    rw [hE, hE, hP, hP] at h
    simp only [V, V', FullRankSubmoduleExpression.eval, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_one_eq_self_matrix_split_and_selection, h₀, h₀', Real.exp_zero, path_x.scale_one, R.U_zero,
      mul_zero, ring_like_structure_on_relation.shift_zero_eq_id_shift_lift_convexity ho, distance_structure_entropy_decomposition_determinant.rel_sup_right_eq_submodule_relation_properties] at h
    simp only [ring_like_structure_on_relation.cross_rel, valuation_sub_level_set, hm, ring_like_structure_on_relation.power_le_exp_ge_two _ ho]
    rw [h, ENNReal.toReal_mul]
    exact congrArg (· * _) (ENNReal.coe_toReal _)
  exact tendsto_nhds_unique (R.tendsto_linear_combination_shift hQ hf hp v (fun i => hx' (a i)) (fun i => c * b i)
      (c * φ))
    (((R.tendsto_linear_combination_shift hQ hf hp v (fun i => hx (a i)) b φ).const_mul c).congr fun t => (key
        t).symm)
end valuation_data_entropy_decomposition_determinant_2

end entropy_decomposition_determinant
