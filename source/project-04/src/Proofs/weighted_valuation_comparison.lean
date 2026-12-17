module

public import Proofs.sequence_independence_log

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace entropy_decomposition_determinant.measure_minkowski_constructions
open normed_smul_metric_space

theorem discriminant_bound_measure_minkowski_constructions {D δ c l L : ℝ} (hl : 0 < l) (hδ : 0 ≤ δ) (hL : L ≤ c * l)
    (h : D ^ 2 ≤ 12 * δ * √(9 / 2 * (l ^ 2 * L)) + 9 * δ ^ 2) :
    D ≤ √(12 * δ * √(9 / 2 * (c / l)) + 9 * (δ / l) ^ 2) * l := by
  have s : √(9 / 2 * (l ^ 2 * L)) ≤ √(9 / 2 * (c / l)) * l ^ 2 := by
    rw [← Real.sqrt_sq (sq_nonneg l), ← Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq (sq_nonneg l)]
    refine Real.sqrt_le_sqrt ?_
    calc 9 / 2 * (l ^ 2 * L) ≤ 9 / 2 * (l ^ 2 * (c * l)) := by gcongr
      _ = _ := by field_simp
  calc D ≤ √((12 * δ * √(9 / 2 * (c / l)) + 9 * (δ / l) ^ 2) * l ^ 2) := by
        refine Real.le_sqrt_of_sq_le (h.trans ?_)
        have : 9 * (δ / l) ^ 2 * l ^ 2 = 9 * δ ^ 2 := by field_simp
        nlinarith [mul_le_mul_of_nonneg_left s hδ]
    _ = _ := by rw [Real.sqrt_mul' _ (sq_nonneg l), Real.sqrt_sq hl.le]

namespace mirror_pair_structure
variable {R : ultrafilter_growth_data} (S : mirror_pair_structure R) (q l₁ l₂ : ℕ → ℕ)
def valuation_data_structure_bounded_ackermann_dependence_framework (c : ℝ) : Prop := 0 ≤ c ∧
  ∀ᶠ i in (R.U : Filter ℕ), 3 ≤ q i ∧ Odd (q i) ∧ l₁ i ≠ l₂ i ∧ Real.log (q i) ≤ c * S.lam i
abbrev mf_construction (v : Fin 3) (i : ℕ) : S.A.M.F := amf_construction S.A (S.lam i) (q i) (l₁ i) (l₂ i) (R.sq_2 i) v
variable {S q l₁ l₂} {c : ℝ}

theorem valuation_data_structure_bounded_ackermann_dependence_framework.box_set (h : S.valuation_data_structure_bounded_ackermann_dependence_framework q l₁ l₂ c) : ∀ᶠ i in (R.U : Filter ℕ),
    ((S.lam i : ℝ≥0) : ℝ) ^ 2 * Real.log (q i) ≤ c * R.scale_param i ^ 3 := by
  filter_upwards [h.2, S.log_J_sandwiched_by_lambda] with i ⟨_, _, _, hq⟩ ⟨_, hl⟩
  have := h.1
  rw [NNReal.coe_natCast]
  calc (S.lam i : ℝ) ^ 2 * Real.log (q i) ≤ S.lam i ^ 2 * (c * S.lam i) := by gcongr
    _ = c * S.lam i ^ 3 := by ring
    _ ≤ _ := by gcongr

theorem valuation_data_structure_bounded_ackermann_dependence_framework.delta (h : S.valuation_data_structure_bounded_ackermann_dependence_framework q l₁ l₂ c) : ∀ᶠ i in (R.U : Filter ℕ), 0 < R.sq_2 i ∧
    2 + 2 * (((S.lam i : ℝ≥0) : ℝ) ^ 2 * Real.log (q i)) / R.sq_2 i ≤ 2 + 2 * c := by
  filter_upwards [h.box_set, R.ceiling_cube_bounds] with i hc ⟨r₁, r₂, _⟩
  have := mul_le_mul_of_nonneg_left r₂ h.1
  refine ⟨r₁, add_le_add le_rfl ?_⟩
  rw [div_le_iff₀ (by exact_mod_cast r₁)]
  linarith

theorem valuation_data_structure_bounded_ackermann_dependence_framework.step_property_witness_weighted_valuation (h : S.valuation_data_structure_bounded_ackermann_dependence_framework q l₁ l₂ c) (v : Fin 3) : S.good_sequence_condition_witness_weighted_valuation 1 (S.mf_construction q l₁ l₂ v) ∧ ∀ᶠ i in (R.U : Filter ℕ),
    ∀ a, matroid_structure_entropy_decomposition_determinant_2.sub_module_closure_inductive (step_function_set path_x.exact_normal_structure S.A.F (pair_finset (q i) (l₁ i) (l₂ i))) Unit ((S.mf_construction q l₁ l₂ v i).step a) := by
  refine (eventually_and.1 ?_ :)
  filter_upwards [h.2, h.box_set, S.lambda_tends_to_infinity.eventually_gt_atTop 0, R.eventually_exceeds_constant c, R.eventually_exceeds_constant (2 * S.c₀), R.eventually_exceeds_constant 1] with
    i ⟨ev_negation_identity, _, hl, _⟩ hc le_E_j matrix_product_identity_implication h_matrix_product t1
  obtain ⟨f, hD, w⟩ := depends_on_bound_and_step_property (ρ := R.sq_2 i) (l := S.lam i) S.hA (by exact_mod_cast le_E_j.ne')
    (depends_on_vector_component (q := q i) (l₁ := l₁ i) (l₂ := l₂ i) v)
  rw [← triple_index_construction_eq] at f hD w
  refine ⟨⟨f, by rw [one_mul]; exact exists_rho_for_element _ _, hD.trans ?_⟩, w⟩
  have galois_topology_filter : normed_smul_metric_space.norm_from_origin (triple_index_construction S.A.toadmissible_structure_entropy_decomposition_determinant (S.lam i) (q i) (l₁ i) (l₂ i) v) ≤ R.scale_param i ^ 2 := by
    refine (pow_le_pow_iff_left₀ (norm_nonneg_normed_cone_structure_2 _) (by positivity) two_ne_zero).1 ?_
    rw [((norm_and_inner_product_identities _ _ (by omega) hl).2 v).1, ← pow_mul]
    exact hc.trans (power_inequality_with_constant matrix_product_identity_implication t1 (by norm_num))
  have c0 := S.hA.nonneg
  calc _ ≤ S.c₀ * (R.scale_param i ^ 2 + R.scale_param i ^ 2) := by gcongr; exact one_le_pow₀ t1
    _ = 2 * S.c₀ * R.scale_param i ^ 2 := by ring
    _ ≤ _ := power_inequality_with_constant h_matrix_product t1 (by norm_num)

theorem valuation_data_structure_bounded_ackermann_dependence_framework.dist_asymptotic_small_o (h : S.valuation_data_structure_bounded_ackermann_dependence_framework q l₁ l₂ c) : (fun i => dist (mass_construction S.A (S.mf_construction q l₁ l₂ · i))
    (combined_index_element S.A.toadmissible_structure_entropy_decomposition_determinant (S.lam i) (q i) (l₁ i) (l₂ i))) =o[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) := by
  have lim : Tendsto (fun i => √(12 * (2 + 2 * c) * √(9 / 2 * (c / S.lam i)) + 9 * ((2 + 2 * c) / S.lam i) ^ 2))
      (R.U : Filter ℕ) (𝓝 0) := by
    have h₁ := S.lambda_tends_to_infinity.const_div_atTop c
    have h₂ := S.lambda_tends_to_infinity.const_div_atTop (2 + 2 * c)
    simpa using ((((h₁.const_mul (9 / 2)).sqrt.const_mul (12 * (2 + 2 * c))).add ((h₂.pow 2).const_mul 9)).sqrt)
  refine isLittleO_iff.2 fun ε hε => ?_
  filter_upwards [h.2, h.delta, S.lambda_tends_to_infinity.eventually_gt_atTop 0, lim.eventually_le_const hε] with
    i ⟨ev_negation_identity, odd, hl, hq⟩ ⟨r, hδ⟩ le_E_j small
  rw [Real.norm_of_nonneg dist_nonneg, Real.norm_natCast]
  exact (discriminant_bound_measure_minkowski_constructions le_E_j (by linarith [h.1]) hq (squared_dist_bound S.hA ev_negation_identity odd hl r hδ)).trans (by gcongr)

theorem valuation_data_structure_bounded_ackermann_dependence_framework.main_comparison (h : S.valuation_data_structure_bounded_ackermann_dependence_framework q l₁ l₂ c) {y : Fin 3 → ℕ → S.A.M.F} (hy : ∀ v, S.good_sequence_properties (y v)) {I : ℕ → Finset pair_index_type_entropy_decomposition_determinant}
    (hI : ∀ i, Disjoint (I i) (pair_finset (q i) (l₁ i) (l₂ i)))
    (weight_value_nonzero_at : ∀ i v a, matroid_structure_entropy_decomposition_determinant_2.sub_module_closure_inductive (step_function_set path_x.exact_normal_structure S.A.F (I i)) Unit ((y v i).step a)) {w : Fin 3 → S.proper_valuation_subring}
    (hw : ∀ v, S.witt_congruence_pair (fun p => S.A.res_functorial_map p.2 (y v p.1)) (w v)) :
    S.witt_congruence_pair (fun p => reduction_mod_p_construction S.A p.2 fun v => w v p ⊞₂ triple_index_construction (S.A.res p.2) (S.lam p.1) (q p.1) (l₁ p.1) (l₂ p.1) v)
      fun p => reduction_mod_p_construction S.A p.2 (w · p) ⊞₂ combined_index_element (S.A.res p.2) (S.lam p.1) (q p.1) (l₁ p.1) (l₂ p.1) := by
  have my := fun v => base_case_good_sequence (hy v)
  have coeff_lift_surjective := fun v => (h.step_property_witness_weighted_valuation v).1
  have add : ∀ᶠ i in (R.U : Filter ℕ), mass_construction S.A (fun v => y v i ⊞₂ S.mf_construction q l₁ l₂ v i) =
      mass_construction S.A (y · i) ⊞₂ mass_construction S.A (S.mf_construction q l₁ l₂ · i) := by
    filter_upwards [eventually_all.2 my, eventually_all.2 coeff_lift_surjective, eventually_all.2 fun v => (h.step_property_witness_weighted_valuation v).2] with i my coeff_lift_surjective wf
    exact distributes_over_componentwise_op (fun v => (my v).2.1) (fun v => (coeff_lift_surjective v).2.1) (hI i) (weight_value_nonzero_at i) wf
  have h₁ := eventually_all.2 fun v => approximation_additivity_error (my v).delta_valuation_bound (coeff_lift_surjective v).delta_valuation_bound
  have h₂ := (eventually_combined_bound_for_k_at_most_two le_rfl fun v => (my v).box (coeff_lift_surjective v)).2
  obtain ⟨ty, h₄⟩ := eventually_combined_bound_for_k_at_most_two one_le_two my
  have V_property_from_conditions := (eventually_combined_bound_for_k_at_most_two one_le_two coeff_lift_surjective).1
  simp only [one_mul] at ty V_property_from_conditions
  have h₃ := approximation_additivity_error ty V_property_from_conditions
  have small : (fun p : ℕ × Nat.Primes => 2 * ∑ v, dist (S.A.res_functorial_map p.2 (y v p.1)) (w v p) + (6 + 3 * (2 + 2 * c) +
      dist (mass_construction S.A (S.mf_construction q l₁ l₂ · p.1)) (combined_index_element S.A.toadmissible_structure_entropy_decomposition_determinant (S.lam p.1) (q p.1) (l₁ p.1) (l₂ p.1))))
      =o[R.density_zero_filter_primes] fun p => (S.lam p.1 : ℝ) :=
    ((IsLittleO.fun_sum fun v _ => hw v).const_mul_left 2).add
      ((S.constant_is_o_lambda_witness_weighted_valuation_2 _).add (h.dist_asymptotic_small_o.comp_tendsto R.fst_tendsto_ultrafilter_nat))
  refine IsBigO.trans_isLittleO (IsBigO.of_bound 1 ?_) small
  filter_upwards [h₁, h₂, h₃, h₄, R.fst_tendsto_ultrafilter_nat.eventually (add.and (h.2.and h.delta))] with
    p h₁ h₂ h₃ h₄ ⟨add, ⟨ev_negation_identity, _, hl, _⟩, r, hδ⟩
  rw [one_mul, Real.norm_of_nonneg dist_nonneg, ← res_commutes_with_difference]
  simp only [← res_commutes_with_component]
  exact (dist_sum_approximation_bound p.2 add (fun v => (dist_bound_two_plus_log (by omega) hl r v).trans hδ) h₁ h₂ h₃ h₄).trans (le_abs_self _)
end mirror_pair_structure

end entropy_decomposition_determinant.measure_minkowski_constructions
