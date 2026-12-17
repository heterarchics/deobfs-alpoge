module

public import Proofs.weighted_sum_remainder
public import Proofs.combinatorial_variance_structure
import Proofs.product_distribution_properties

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space katet_metric_space cone_pairing_decomposition
variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {D : dense_data_structure W} {n : ℕ} {η : ℝ} {Λ : Finset ℝ}

variable [W.IsDense] (h : ∀ l ∈ Λ, sieve_parameter_conditions p η l) (hd : ∀ l ∈ Λ, ∀ l' ∈ Λ, l < l' → hi_embedding η l ≤ lo η l')
  (T : ∀ l : Λ, algebraic_cocycle_data D n η l)
include h hd

omit h hd in
private def construct_jacket_instance [NeZero p] (h : valid_partition_condition_cone_pairing_decomposition p η Λ) (hp : 3 ≤ p) : combinatorial_structure_probabilistic_independence_bounds_2 W n η Λ where
  comb := weighted_sum_of_generators T
  construction_additive _ a b hE := product_distribution_additive T h hE a b
  construction_scalar_mul E t a _ := by
    rw [weighted_sum_of_generators, weighted_sum_of_generators, finsum_smul_distrib_probabilistic_independence_bounds]
    exact finsum_congr_probabilistic_independence_bounds fun α _ => construction_scalar_mul T t _ _
  gram _ a b hE := inner_product_expansion_cone_pairing_decomposition T h hE a b
  sub _ i _ hE ha := product_distribution_embedding T h hE i ha
  r_equivariance_under_sl2z E a g hE := by
    rw [weighted_sum_of_generators, smul_finsum_x]
    exact finsum_congr_probabilistic_independence_bounds fun α _ => (construction_is_equivalence T h _).eqv g _ ((indep_pi_family_iff.1 hE).1 α)
  span_extension_criterion_span_transcendence_basis_valuation _ _ _ _ _ e := finsum_congr_probabilistic_independence_bounds fun α _ => construction_congruence T _ (e α)
  upper_unipotent_3x3 _ a _ _ β χ i e hE ha := product_distribution_invariance_under_update T h hE a β χ i e ha
  indep_zmod_bound E Z κ a ϱ hE ind ha := by
    rw [weighted_sum_unit_index, weighted_sum_unit_index]
    exact equiv_independent_smoothing_identity (construction_is_equivalence T h _).eqv (monomial_sum_bound T h _ ha) hE ind κ
  mass E a hE := by rw [weighted_sum_unit_index, pairing_with_reference_element T hE h]
  independence_bound E Z a hE ind := by
    have x := cone_element_properties_cone_pairing_decomposition hE h (convex_combination_in_unit_interval T E fun q => a ((), q))
    have prod := pythagorean_independent_families ind x.1 (loc_implies_of_map hE.1) (cone_element_properties_cone_pairing_decomposition hE h ((cone_is_closed_cone_pairing_decomposition T hE h).box _ (convex_combination_in_unit_interval T E _) _
      (top_mem_D T E))).1 x.2 (satisfies_probabilistic_independence_bounds_2 hE.1) (config_range_nonempty_closed Z).1.zero (satisfies_probabilistic_independence_bounds_2 ind.2.1)
    rw [weighted_sum_unit_index, (independent_gaussian_additivity ind).1, ← pairing_with_reference_element T hE h fun q => a ((), q)]
    simpa using prod.2.1
  relation_implies_domain_membership _ _ _ _ := admissible_structure_entropy_decomposition_determinant.IsDense.dense (W := W) Unit ▸ Set.mem_univ _
  prod _ _ a b _ _ hE ind hy hy' := distance_pythagorean_with_independent T h hE ind a b hy.2 hy'.2
  pos E Z a y hE morphism_evaluation_at_points hy := by
    rw [weighted_sum_unit_index]
    exact nonneg_pairing_probabilistic_independence_bounds_2 (construction_is_equivalence T h _) (monomial_le_refl T h _) hE (hy.2.satisfies_loc_implies_periodic morphism_evaluation_at_points)
  moment _ a k hE := product_distribution_smooth T h hE hp a k
  coprime_cube_multiple_existence E E' a ϱ hE h_k_exists_2 ha := by
    rw [weighted_sum_unit_index, weighted_sum_unit_index]
    simpa using valuation_data_structure_bounded_ackermann_dependence_framework (construction_is_equivalence T h _).eqv (correlated_preserves_order.1 (monomial_sum_bound T h _ ha)) hE h_k_exists_2
  mean _ a hE := (product_distribution_satisfies_properties T h hE a).1.step_mean
  unit _ _ β hE := finsum_congr_probabilistic_independence_bounds fun α _ => construction_unit_invariance T _ (β α) ((indep_pi_family_iff.1 hE).1 α)

omit h hd in
private theorem jacket_transition_equality [NeZero p] (h : valid_partition_condition_cone_pairing_decomposition p η Λ) (hp : 3 ≤ p) (l : Λ) (j : Fin n) {E₁ E₂ : product_finite_type → ZMod (p ^ n)}
    (hE : uniform_random_variable (shifted_pair E₁ E₂)) (s : OnePoint (ZMod p)) :
    (construct_jacket_instance T h hp).product_over_j l j E₁ E₂ s = approximation_step_frobenius_approximation_convergence ((T l).G (j + 1)) ((T l).G j) E₁ E₂ s := by
  classical
  have line := (single_row_update_preserves_independence hE s).1
  obtain ⟨h₁, h₂, -⟩ := indep_pair_iff_probabilistic_independence_bounds_2.1 line
  have two : uniform_random_variable fun ω α => ![one_point_linear_combination E₁ E₂ s, one_point_swap_projection E₁ E₂ s] α ω := by
    convert line.comp (equiv_preserves_independence_probabilistic_independence_bounds (finTwoArrowEquiv _).symm) using 3 with ω α
    fin_cases α <;> rfl
  have e : (construct_jacket_instance T h hp).product_over_j l j E₁ E₂ s = weighted_sum_of_generators T ![one_point_linear_combination E₁ E₂ s, one_point_swap_projection E₁ E₂ s]
      fun q => if q.2.1 = l ∧ (q.2.2 : ℕ) + q.1 = j then 1 else 0 := by cases s <;> rfl
  rw [e, product_distribution_split_two T h two zero_ne_one, show (Finset.univ.erase (0 : Fin 2)).erase 1 = ∅ by decide, finsum_empty_is_zero,
    infop_zero_right, approximation_step_frobenius_approximation_convergence, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_zero]
  congr 1
  · rw [fst_divisor_height_single T h₁ h (l, j) fun q hq => ite_eq_right fun e => hq (Prod.ext e.1 (Fin.ext e.2))]
    simp
  · obtain ⟨_ | m, hm⟩ := j
    · rw [(T l).S_G_at_zero_is_zero, ← comb_zero_eq_zero T]
      simp only [Fin.val_one, Nat.succ_ne_zero, and_false, ite_false]
      rfl
    · rw [fst_divisor_height_single T h₂ h (l, ⟨m, by omega⟩) fun q hq => ite_eq_right fun e =>
        hq (Prod.ext e.1 (Fin.ext (Nat.succ_injective e.2)))]
      simp

omit h hd in
private theorem jacket_main_property [NeZero p] (h : valid_partition_condition_cone_pairing_decomposition p η Λ) (hp : 3 ≤ p) : (construct_jacket_instance T h hp).variance_and_distance_property := by
  intro l j E₁ E₂ N s hE hN
  have par := h.par l l.2
  have extend_char_hom_integral : 0 ≤ lo η l := mul_nonneg (by linarith [par.q_times_H1_times_exp_le_H1_pi]) (by linarith [par.eta_lt_quarter])
  have card : (3 : ℝ) ≤ N.card := by exact_mod_cast hN
  have h_lift_sum_bound := (T l).lift_sum_approximation_bound j j.2 1 le_rfl N E₁ E₂ s hE (by
    rw [NNReal.coe_one]; linarith [par.le_eta.2.2, par.eta_lt_quarter])
  have one : matrix_patch ((T l).G j) ((T l).G (j + 1)) 1 = (T l).G (j + 1) := funext fun E => by simp [matrix_patch]
  obtain ⟨h₁, h₂, ind⟩ := indep_pair_iff_probabilistic_independence_bounds_2.1 (single_row_update_preserves_independence hE s).1
  have top := (T l).S_G_is (j + 1) j.2
  have low := (T l).S_G_is j j.2.le
  have norm : norm_from_origin (approximation_step_frobenius_approximation_convergence ((T l).G (j + 1)) ((T l).G j) E₁ E₂ s) ^ 2 = (2 * j + 1) * eval_option_pl_u η := by
    rw [approximation_step_frobenius_approximation_convergence, norm_add_sq_x, inner_prod_independent_families ind (top.phi_satisfies_property _ h₁) (top.eqv.holds_operator_norm_indicator_properties h₁) (low.eqv.holds_operator_norm_indicator_properties h₂),
      ((T l).S_G_dense_approximation_value _ j.2 _ h₁).2, ((T l).S_G_dense_approximation_value _ j.2.le _ h₂).2]
    push_cast
    ring
  simp only [one, gauss_valuation_smul, mul_pow, norm, Real.coe_toNNReal _ extend_char_hom_integral, NNReal.coe_one, mul_one, smul_smul] at h_lift_sum_bound
  simp only [jacket_transition_equality T h hp l j hE]
  exact ⟨h_lift_sum_bound.1.trans (by ring), h_lift_sum_bound.2.1⟩

set_option linter.unusedVariables false in
open Classical in
theorem jacket_existence_for_large_prime [NeZero p] (hp : 7 ≤ p) (hη : 0 < η ∧ η < 1 / 4) : ∃ 𝒥 : combinatorial_structure_probabilistic_independence_bounds_2 W n η Λ, 𝒥.variance_and_distance_property ∧
    ∀ (l : Λ) (j : Fin n) E, uniform_random_variable E →
      𝒥.comb (fun _ : Unit => E) (fun q => if q.2 = (l, j) then 1 else 0) = (T l).G (j + 1) E := by
  refine ⟨construct_jacket_instance T ⟨h, hd⟩ (by omega), jacket_main_property T _ _, fun l j E hE => ?_⟩
  simp only [construct_jacket_instance]
  rw [weighted_sum_unit_index, fst_divisor_height_single T hE ⟨h, hd⟩ (l, j) fun q hq => ite_eq_right hq, ite_eq_left rfl, one_smul]

end entropy_decomposition_determinant.probabilistic_independence_bounds
