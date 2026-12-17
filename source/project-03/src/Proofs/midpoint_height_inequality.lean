module

public import Proofs.coloring_weight_defs
import Proofs.group_action_covering
import Proofs.telescope_log_growth_bound
import Proofs.entropy_valuation_bound
import Proofs.coloring_weight_averaging
import Proofs.valuation_convexity_bound

@[expose] public section

open Finset
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.group_action_coloring_valuation
variable {V X I G : Type} [Fintype V] [DecidableEq V] [Fintype X] [Fintype I] [DecidableEq I] [Nonempty I]
  [Group G] [MulAction G I] [MulAction.IsPretransitive G I]
variable (F : Flat) {T : (V → X) → ℚ} {u : V} {c : X → I} {y : V → euclidean_plane} {a p b : euclidean_plane}

theorem midpoint_log_inequality (hG : row_op_closed_property G T u c) (h0 : T ≠ 0) (ha : a ∈ segment ℝ (y u) p) (hp : p ∈ segment ℝ (y u) b)
    (mid : p = (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b) {R : ℕ} (hR : Fintype.card I < 2 ^ R) :
    (F.g (option_elim_p_y p y) - F.g (option_elim_p_y a y)) * Real.log (Fintype.card I) -
        (F.g (option_elim_p_y p y) * Real.log 2 + 2 * F.g (option_elim_p_y p y) * Real.log R) ≤
      F.val (mk_valuation_data_entropy_decomposition_determinant (single_level_coloring_weight T u c) (option_elim_p_y b y)) - F.val (mk_valuation_data_entropy_decomposition_determinant (single_level_coloring_weight T u c) (option_elim_p_y p y)) := by
  obtain ⟨m, w, A, hm, hm', hA, hinj⟩ := exists_covering_with_disjoint_actions G I
  have hN : 0 < Fintype.card I := Fintype.card_pos
  have m0 : 0 < m := by omega
  have : Nonempty (Fin m) := ⟨⟨0, m0⟩⟩
  have start := (val_bound_simplified F.tovaluation_class_entropy_decomposition_determinant_2 w T u c y a p).trans (add_le_add_left (prime_at_least_two T u c F ha) _)
  have stop := (entropy_bound_with_log_card_group_action_coloring_valuation F.tovaluation_class_entropy_decomposition_determinant_2 w T u c y b p hG).trans
    (add_le_add_left ((pair_function_symmetry T u c F.tovaluation_class_entropy_decomposition_determinant_2 y b p).trans (prime_at_least_two T u c F hp)) _)
  have middle := averaging_bound_over_index_set F.tovaluation_class_entropy_decomposition_determinant_2 w u c y p A hinj fun j => pretransitive_action_bound F.tovaluation_class_entropy_decomposition_determinant_2 u c hG h0 (hA j) hR (option_elim_p_y p y)
  have conv := (convex_on_composed_function F (scale_lattice_mod_M w T u c) (option_elim_p_y p y)).2 (Set.mem_univ a) (Set.mem_univ b)
    one_half_pos.le one_half_pos.le (add_halves 1)
  simp only [← mid, smul_eq_mul] at conv
  rw [Fintype.card_fin] at start stop middle
  have m0' : (0 : ℝ) < m := by exact_mod_cast m0
  have up : Real.log m ≤ Real.log (Fintype.card I) := Real.log_le_log m0' (by exact_mod_cast hm')
  have down : Real.log (Fintype.card I) ≤ Real.log 2 + Real.log m := by
    rw [← Real.log_mul two_ne_zero m0'.ne']
    exact Real.log_le_log (by exact_mod_cast hN) (by exact_mod_cast hm)
  have h₁ := mul_le_mul_of_nonneg_left up (F.g_nonneg_cone_color_count (option_elim_p_y a y))
  have h₂ := mul_le_mul_of_nonneg_left down (F.g_nonneg_cone_color_count (option_elim_p_y p y))
  simp only [double_option_elim_q_p_y] at start stop middle
  linarith

omit [Fintype I] [DecidableEq I] [Nonempty I] in
theorem fin_function_pretransitive_action (k : ℕ) : MulAction.IsPretransitive (Fin k → G) (Fin k → I) := ⟨fun i z => by
  choose g hg using fun n => MulAction.exists_smul_eq G (i n) (z n)
  exact ⟨g, funext hg⟩⟩

omit [Fintype V] [DecidableEq V] [Fintype X] [Fintype I] [DecidableEq I] [Nonempty I]
  [MulAction.IsPretransitive G I] in
theorem row_op_closed_property.power_2 (hG : row_op_closed_property G T u c) (k : ℕ) : row_op_closed_property (Fin k → G) (power_2 k T) u fun (x : Fin k → X) n => c (x n) := by
  choose r hT hc using hG
  refine fun g => ⟨fun v x n => r (g n) v (x n), fun x => ?_, fun x => funext fun n => hc ..⟩
  exact prod_congr rfl fun n _ => hT (g n) fun v => x v n

omit [Nonempty I] in
theorem val_additive_under_product (T : (V → X) → ℚ) (u : V) (c : X → I) (y' : Option V → euclidean_plane) (k : ℕ) :
    F.val (mk_valuation_data_entropy_decomposition_determinant (single_level_coloring_weight (power_2 k T) u fun (x : Fin k → X) n => c (x n)) y') =
      k * F.val (mk_valuation_data_entropy_decomposition_determinant (single_level_coloring_weight T u c) y') := by
  rw [← F.pow]
  refine F.congr (equiv_relation_entropy_decomposition_determinant.equiv_of_pointwise_equiv (fun _ => (Equiv.arrowProdEquivProdArrow ..).symm) fun z => ?_) y'
  simp [single_level_coloring_weight, entropy_decomposition_determinant.power_2, prod_ite_zero, funext_iff]

theorem hensel_derivative_val_one_factorization (hG : row_op_closed_property G T u c) (h0 : T ≠ 0) (ha : a ∈ segment ℝ (y u) p) (hp : p ∈ segment ℝ (y u) b)
    (mid : p = (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b) :
    (F.g (option_elim_p_y p y) - F.g (option_elim_p_y a y)) * Real.log (Fintype.card I) ≤
      F.val (mk_valuation_data_entropy_decomposition_determinant (single_level_coloring_weight T u c) (option_elim_p_y b y)) - F.val (mk_valuation_data_entropy_decomposition_determinant (single_level_coloring_weight T u c) (option_elim_p_y p y)) := by
  have hN : (0 : ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
  rw [← sub_nonpos]
  refine log_growth_forces_nonpositive_coefficient (C := F.g (option_elim_p_y p y) * Real.log 2 + 2 * F.g (option_elim_p_y p y) * Real.log (Fintype.card I))
    (D := 2 * F.g (option_elim_p_y p y)) fun k hk => ?_
  have hR : Fintype.card (Fin k → I) < 2 ^ (Fintype.card I * k) := by
    rw [Fintype.card_fun, Fintype.card_fin, pow_mul]
    exact Nat.pow_lt_pow_left Nat.lt_two_pow_self (by omega)
  have := fin_function_pretransitive_action (G := G) (I := I) k
  have h := midpoint_log_inequality F (hG.power_2 k) (tensor_power_nonzero_in_good_family h0 k) ha hp mid hR
  have hk' : (k : ℝ) ≠ 0 := by positivity
  rw [val_additive_under_product, val_additive_under_product, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow,
    Nat.cast_mul, Real.log_mul hN.ne' hk'] at h
  linarith

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.group_action_coloring_valuation
