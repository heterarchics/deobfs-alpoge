module

public import Proofs.coloring_weight_symmetry
import Proofs.group_action_covering
import Proofs.linear_increment_bounds
import Proofs.val_bound_indicator
import Proofs.coloring_weight_averaging
import Proofs.convex_valuation_bounds

@[expose] public section

open Finset
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.group_action_coloring_valuation
variable {V X I G : Type} [Fintype V] [DecidableEq V] [Fintype X] [Fintype I] [DecidableEq I]
  [Nonempty I] [Group G] [MulAction G I] [MulAction.IsPretransitive G I]
variable (F : Flat) {T : (V → X) → ℚ} {u : V} {c : X → I} {y : V → grid_pair} {a p b : grid_pair}

theorem logarithmic_gap_bound (hG : row_op_closed_property G T u c) (h0 : T ≠ 0) (ha : a ∈ segment ℝ (y u) p)
    (hp : p ∈ segment ℝ (y u) b) (mid : p = (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b) {R : ℕ}
    (hR : Fintype.card I < 2 ^ R) :
    (F.g (option_elim_p_y p y) - F.g (option_elim_p_y a y)) * Real.log (Fintype.card I) -
        (F.g (option_elim_p_y p y) * Real.log 2 + 2 * F.g (option_elim_p_y p y) * Real.log R) ≤
      F.val (approx_of_leq_R (conditional_rational_weight_group_action_coloring_valuation T u c) (option_elim_p_y b y)) -
        F.val (approx_of_leq_R (conditional_rational_weight_group_action_coloring_valuation T u c) (option_elim_p_y p y)) := by
  obtain ⟨m, w, A, module_hom, h_def_5, hA, hinj⟩ := exists_covering_with_disjoint_actions G I
  have hm : 0 < m := by have := Fintype.card_pos (α := I); omega
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have h_s_c_ne_zero := (convex_on_valuation F (twisted_gl_map w T u c) (option_elim_p_y p y)).2 (Set.mem_univ a)
    (Set.mem_univ b) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [← mid, smul_eq_mul] at h_s_c_ne_zero
  have hmid := averaging_bound_over_index_set F.tovaluation_class_entropy_decomposition_determinant_3 w u c y p A hinj fun j =>
    pretransitive_action_bound F.tovaluation_class_entropy_decomposition_determinant_3 u c hG h0 (hA j) hR (option_elim_p_y p y)
  have h1 := val_bound_special_case F.tovaluation_class_entropy_decomposition_determinant_3 w T u c y a p
  have h2 := val_bound_under_hypothesis F.tovaluation_class_entropy_decomposition_determinant_3 w T u c y b p hG
  have h3 := prime_at_least_two T u c F ha
  have h4 := val_swap_inequality T u c F.tovaluation_class_entropy_decomposition_determinant_3 y b p
  have h5 := prime_at_least_two T u c F hp
  rw [Fintype.card_fin] at h1 h2 hmid
  have l1 : Real.log m ≤ Real.log (Fintype.card I) :=
    Real.log_le_log (by exact_mod_cast hm) (by exact_mod_cast h_def_5)
  have choice_q_H_pi_bound : Real.log (Fintype.card I) ≤ Real.log 2 + Real.log m := by
    rw [← Real.log_mul (by norm_num) (by positivity)]
    exact Real.log_le_log (by exact_mod_cast Fintype.card_pos) (by exact_mod_cast module_hom)
  nlinarith [mul_le_mul_of_nonneg_left l1 (F.g_is_nonneg (option_elim_p_y a y)),
    mul_le_mul_of_nonneg_left choice_q_H_pi_bound (F.g_is_nonneg (option_elim_p_y p y))]

omit [Fintype V] [DecidableEq V] [Fintype X] [Fintype I] [DecidableEq I] [Nonempty I]
  [MulAction.IsPretransitive G I] in
theorem row_op_closed_property.nat_poly_bound_growth_bound_predicates (hG : row_op_closed_property G T u c) (k : ℕ) :
    row_op_closed_property (Fin k → G) (nat_poly_bound_growth_bound_predicates k T) u fun (x : Fin k → X) n => c (x n) := by
  intro g
  choose r hr hc using fun n => hG (g n)
  exact ⟨fun v x n => r n v (x n), fun x => Fintype.prod_congr _ _ fun n => hr n _,
    fun x => funext fun n => hc n (x n)⟩

omit [Nonempty I] in
theorem valuation_scales_linearly (T : (V → X) → ℚ) (u : V) (c : X → I) (y' : Option V → grid_pair) (k : ℕ) :
    F.val (approx_of_leq_R (conditional_rational_weight_group_action_coloring_valuation (nat_poly_bound_growth_bound_predicates k T) u fun (x : Fin k → X) n => c (x n)) y') =
      k * F.val (approx_of_leq_R (conditional_rational_weight_group_action_coloring_valuation T u c) y') := by
  rw [← F.pow]
  refine (F.congr (equiv_relation_entropy_decomposition_determinant.equiv_of_pointwise_equiv (fun _ => Equiv.arrowProdEquivProdArrow _ _ _)
    fun x => ?_) y').symm
  simp [nat_poly_bound_growth_bound_predicates, conditional_rational_weight_group_action_coloring_valuation, Finset.prod_ite_zero, funext_iff]

theorem approximate_function (hG : row_op_closed_property G T u c) (h0 : T ≠ 0) (ha : a ∈ segment ℝ (y u) p)
    (hp : p ∈ segment ℝ (y u) b) (mid : p = (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b) :
    (F.g (option_elim_p_y p y) - F.g (option_elim_p_y a y)) * Real.log (Fintype.card I) ≤
      F.val (approx_of_leq_R (conditional_rational_weight_group_action_coloring_valuation T u c) (option_elim_p_y b y)) -
        F.val (approx_of_leq_R (conditional_rational_weight_group_action_coloring_valuation T u c) (option_elim_p_y p y)) := by
  have gp := F.g_is_nonneg (option_elim_p_y p y)
  suffices h : (F.g (option_elim_p_y p y) - F.g (option_elim_p_y a y)) * Real.log (Fintype.card I) -
      (F.val (approx_of_leq_R (conditional_rational_weight_group_action_coloring_valuation T u c) (option_elim_p_y b y)) -
        F.val (approx_of_leq_R (conditional_rational_weight_group_action_coloring_valuation T u c) (option_elim_p_y p y))) ≤ 0 by linarith
  refine linear_bound_implies_nonpositive_group_action_coloring_valuation (C := F.g (option_elim_p_y p y) * (Real.log 2 + 2 * Real.log (Fintype.card I)))
    (D := 2 * F.g (option_elim_p_y p y)) fun k hk => ?_
  have : MulAction.IsPretransitive (Fin k → G) (Fin k → I) :=
    ⟨fun x z => ⟨fun n => (MulAction.exists_smul_eq G (x n) (z n)).choose,
      funext fun n => (MulAction.exists_smul_eq G (x n) (z n)).choose_spec⟩⟩
  have hR : Fintype.card (Fin k → I) < 2 ^ (Fintype.card I * k) := by
    rw [Fintype.card_fun, Fintype.card_fin, pow_mul]
    exact Nat.pow_lt_pow_left Nat.lt_two_pow_self (by omega)
  have := logarithmic_gap_bound F (hG.nat_poly_bound_growth_bound_predicates k) (tensor_power_nonzero h0 k) ha hp mid hR
  rw [valuation_scales_linearly, valuation_scales_linearly, Fintype.card_fun, Fintype.card_fin] at this
  push_cast at this
  rw [Real.log_pow, Real.log_mul (by positivity) (by positivity)] at this
  nlinarith

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.group_action_coloring_valuation
