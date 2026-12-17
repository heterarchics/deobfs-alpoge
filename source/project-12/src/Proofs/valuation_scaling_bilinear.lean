import Proofs.graph_valuation_weight_bounds

noncomputable section
namespace bounded_height_framework.valuation_geometric_conditions
open Classical bounded_height_framework.derivation_valuation_complex bounded_height_framework.valuation_derivation_framework bounded_height_framework.valuation_dichotomy_main

variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F}
  {B : Set F} {T : (F → F) → (F → F) → Set F} {C : search_tree_structure D B T}
local notation "ι" => algebraMap K F
def sc_nnreal (a b : K) : Fin 4 → K := ![a - b, a, b, 0]
def cylinder_indicator (δ : F → F) (r : K) (i : Fin 4) : F := sc_nnreal (δ (ι 1)) (δ (ι r)) i
variable (D u) in
def exceptional_set_union (a b : K) (δ : F → F) : Set F :=
  (⋃ m, Set.image2 (· / ·) {x | x ∈ candidate_list (a⁻¹ • D) (permute_fin4 m u) (permute_fin4 m fun i => ι (sc_nnreal 1 (b / a) i)) (permute_fin4 m (cylinder_indicator δ (b / a))) δ}
    {x | x ∈ candidate_list (a⁻¹ • D) (permute_fin4 m u) (permute_fin4 m fun i => ι (sc_nnreal 1 (b / a) i)) (permute_fin4 m (cylinder_indicator δ (b / a))) δ}) ∪
  ⋃ q : Fin 4 × Fin 4, {difference_minus_theta_gap D u (fun i => ι (sc_nnreal a b i)) q.1 q.2, u q.1 / u q.2, ι 2, ι (sc_nnreal a b q.1 - sc_nnreal a b q.2)}
theorem exceptional_set_is_finite (a b : K) (δ : F → F) : (exceptional_set_union D u a b δ).Finite :=
  (Set.finite_iUnion fun _ => (List.finite_toSet _).image2 _ (List.finite_toSet _)).union
    (Set.finite_iUnion fun _ => Set.toFinite _)
theorem valuation_scaling_by_scalar (c : K) (g : F) : derivative_ratio_valuation_dichotomy_main (c • D) g = ι c * derivative_ratio_valuation_dichotomy_main D g := by
  rw [derivative_ratio_valuation_dichotomy_main, derivative_ratio_valuation_dichotomy_main, Derivation.smul_apply, Algebra.smul_def, mul_div_assoc]
theorem bilinear_form_scaling_by_scalar (c : K) (δ q : F → F) (g h : F) : submodule_x (c • D) δ q g h = ι c ^ 2 * submodule_x D δ q g h := by
  simp only [submodule_x, valuation_scaling_by_scalar, delta_symbol_half, symbol, Derivation.smul_apply, Algebra.smul_def]; ring
theorem four_tuple_commutes_with_embedding (a b : K) : ∀ i, sc_nnreal (ι a) (ι b) i = ι (sc_nnreal a b i) :=
  all_four_holds (map_sub _ _ _).symm rfl rfl (map_zero _).symm
theorem equals_valuation_of_ratio (hu : ∀ i, u i ≠ 0) (i j : Fin 4) : difference_of_coordinate_projections D u i j = derivative_ratio_valuation_dichotomy_main D (u i / u j) := (valuation_quotient_rule_pairing_valuation_bounds (hu i) (hu j)).symm
theorem edge_or_valuation_bound_valuation_geometric_conditions (N : ∀ i, u i ≠ 0) (hB : ∀ i, u i ∈ B) (alg_closed_sqrt : ∀ e i j, u i / u j ∈ bounded_degree_condition_witness_weighted_valuation C e) (e : residue_ball_data C) {i j : Fin 4} (c : K)
    (hT : derivative_ratio_valuation_dichotomy_main D (u i / u j) - ι c ∈ bounded_degree_condition_witness_weighted_valuation C e) (a : W C e (u i) = W C e (u j)) :
    (∃ e', C.Edge e e') ∨ 0 ≤ valuation_int_part (W C e (derivative_ratio_valuation_dichotomy_main D (u i / u j) - ι c)) := by
  refine (C.kinds e.1 e.2).imp_right fun b => ?_
  rcases b with ⟨R, r1, r2⟩ | ⟨v, g23_has_valuation_one, -, card_le_two_pow_threshold, -, bound_le_two_pow_threshold⟩
  · have : ∀ i, D (u i) / u i ∈ R := fun i => by
      rw [div_eq_mul_inv]; exact mul_mem (r2 _ (r1 _ (hB i)).1).1 (r1 _ (hB i)).2
    rw [valuation_quotient_rule_pairing_valuation_bounds (N i) (N j)]
    exact (r2 _ (sub_mem (sub_mem (this i) (this j)) (R.algebraMap_mem c))).2.2.2
  · have k : v (u i / u j) = 1 := log_zero_implies_valuation_one g23_has_valuation_one (div_ne_zero (N i) (N j)) (by
      rw [← (bound_le_two_pow_threshold _ (alg_closed_sqrt e i j)).1, map_div₀, a, div_self (valuation_pos_nonzero _ (N j)).ne', one_valuation_int_part_algebraic_laws])
    have := scaled_deriv_in_valuation_subring g23_has_valuation_one card_le_two_pow_threshold 1 _ k.le
    rw [one_smul] at this
    rw [(bound_le_two_pow_threshold _ hT).1, derivative_ratio_valuation_dichotomy_main, div_eq_mul_inv (D _)]
    exact (valuation_le_one_iff_log_nonneg_valuation_geometric_conditions g23_has_valuation_one).1 (sub_mem (mul_mem this (unit_valuation_inverse_in_subring k)) (algebra_map_in_valuation_subring g23_has_valuation_one c))

theorem logHeight_ratio_bound_quadruple [IsAlgClosed K] [CharZero K] (s : valuation_dichotomy_main.sub_equiv_inductive D u) (f : valuation_divisibility_property_valuation_dichotomy_main K u fun _ e => e = 0 ∨ 7 ≤ e) {a b : K}
    (hB : ∀ m, u m ∈ B ∧ cross_diff_1_2 (a⁻¹ • D) (permute_fin4 m u) ∈ B) (hT : ∀ δ q, exceptional_set_union D u a b δ ⊆ T δ q) {l : K → K}
    (hl : ∀ x d c, (C.S x).δ d (ι c) = ι (l c)) (mv : ∃ e : residue_ball_data C, row_op_closed_property u (C.S e.1))
    (implies_E : ∀ e m, cost_structure u m (W C e) → valid_encoding_structure_conditional_midpoint_protocol u m (W C e)) {L : Γ} (h_zero_smul : L ≠ 0) (h_one_mem_l : valuation_int_part L = 0)
    (hL : ∀ x, all_valuations_equal u (C.S x).base_valuation → (∀ i j, i ≠ j → (C.S x).base_valuation (derivative_ratio_valuation_dichotomy_main D (u i / u j)) = L) ∧
      (C.S x).base_valuation (weight_function_sum_of_ratios D u) ≤ (C.S x).base_valuation 2 * L ∧ ∀ d i j k, i ≠ j → i ≠ k → j ≠ k →
        (C.S x).base_valuation (submodule_x D ((C.S x).δ d) (C.q x d) (-u i / u k) (-u j / u k)) < L ^ 2)
    {e0 : residue_ball_data C} {v : Valuation F Γ} (boolean_component_weight : valuation_admissibility_condition (C.S e0.1) (C.q e0.1 e0.2) (bounded_degree_condition_witness_weighted_valuation C e0) e0.2 v) (v0 : v (u 0) < norm_sup v u)
    (va : v (u 1) = v (u 3) → v (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3) - ι a) < 1) (vb : v (u 2) = v (u 3) → v (derivative_ratio_valuation_dichotomy_main D (u 2 / u 3) - ι b) < 1) :
    ∃ E θ η t, extended_structure_prop_valuation_geometric_conditions E u θ η C t := by
  haveI : CharZero F := (RingHom.charZero_iff (algebraMap K F).injective).1 inferInstance
  obtain ⟨p, hp⟩ : ∃ p : Fin 4 → Fin 4 → F, ∀ i j, p i j = derivative_ratio_valuation_dichotomy_main D (u i / u j) - ι (sc_nnreal a b i - sc_nnreal a b j) := ⟨_, fun _ _ => rfl⟩
  have hp' : ∀ i j, p i j = difference_minus_theta_gap D u (fun i => ι (sc_nnreal a b i)) i j := fun i j => by rw [hp, difference_minus_theta_gap, equals_valuation_of_ratio s.ne, map_sub]
  have tm : ∀ e i j, p i j ∈ bounded_degree_condition_witness_weighted_valuation C e ∧ u i / u j ∈ bounded_degree_condition_witness_weighted_valuation C e ∧ ι 2 ∈ bounded_degree_condition_witness_weighted_valuation C e ∧ ι (sc_nnreal a b i - sc_nnreal a b j) ∈ bounded_degree_condition_witness_weighted_valuation C e :=
    fun e i j => ⟨hT _ _ (Or.inr (Set.mem_iUnion.2 ⟨(i, j), Or.inl (hp' i j)⟩)),
      hT _ _ (Or.inr (Set.mem_iUnion.2 ⟨(i, j), Or.inr (Or.inl rfl)⟩)),
      hT _ _ (Or.inr (Set.mem_iUnion.2 ⟨(i, j), Or.inr (Or.inr (Or.inl rfl))⟩)),
      hT _ _ (Or.inr (Set.mem_iUnion.2 ⟨(i, j), Or.inr (Or.inr (Or.inr rfl))⟩))⟩
  have N : key_hypotheses_bundle u C := ⟨s.ne, fun e i j => (tm e i j).2.1, implies_E, mv⟩
  have two : ∀ x, (C.S x).base_valuation 2 = (C.S C.root).base_valuation 2 := fun x => by
    simpa only [map_ofNat] using valuation_of_algebra_map_eq C 2 (fun e => (tm e 0 0).2.2.1) C.root x
  have t0 := (valuation_pos_nonzero (C.S C.root).base_valuation (two_ne_zero (α := F))).ne'
  have option_elim_extend := fun j => min_index_valuation_eq (j := j) s.ne fun i j => (boolean_component_weight.2.2.2.2 _ (N.alg_closed_sqrt e0 i j)).2
  have s0 : cost_structure u 0 (W C e0) := (max_valuation_upper_bound _ _ _).lt_of_ne fun z => v0.ne (option_elim_extend 0 z)
  have approx_zero_diophantine_approximation_main_3 : valid_encoding_structure_conditional_midpoint_protocol u 0 v := fun i hi => option_elim_extend i (implies_E e0 0 s0 i hi)
  have co : ∀ i j k, p i k - p i j = p j k := fun i j k => by simp only [hp', difference_minus_theta_gap, difference_of_coordinate_projections]; ring
  have pa : ∀ I J : Fin 4 → Fin 4, (∀ m, I m ≠ m ∧ J m ≠ m) → v (p (I 0) (J 0)) < 1 →
      (∀ m, p (I m) (J m) = p (I 0) (J 0) ∨ p (I 0) (J 0) - p (I m) (J m) = weight_function_sum_of_ratios D u) →
      ∀ x m, valid_encoding_structure_conditional_midpoint_protocol u m (C.S x).base_valuation → (C.S x).base_valuation (p (I m) (J m)) ≤ (C.S C.root).base_valuation 2 * L := fun I J h1 h2 h3 => by
    have r : ∀ e m, valid_encoding_structure_conditional_midpoint_protocol u m (W C e) → (∃ e', C.Edge e e') ∨ 0 ≤ valuation_int_part (W C e (p (I m) (J m))) := fun e m o => by
      rw [hp]
      exact edge_or_valuation_bound_valuation_geometric_conditions s.ne (fun i => (hB i).1) N.alg_closed_sqrt e _ (hp _ _ ▸ (tm e _ _).1) ((o _ (h1 m).1).trans (o _ (h1 m).2).symm)
    refine ((N.meet_step_sub (fun m => p (I m) (J m)) (p (I 0) (J 0)) (mul_ne_zero t0 h_zero_smul)
      (by rw [second_component_multiplicative t0 h_zero_smul, h_one_mem_l, (C.S _).valuation_int_zero, add_zero]) (fun e m => ⟨(tm e _ _).1, (tm e _ _).1⟩) (fun x m c k => ?_)
      (fun e m c => r e m (implies_E e m c)) fun e c => r e 0 (c.all_equal_implies_nondegenerate 0)).resolve_right fun k => ?_).2
    · rcases h3 m with z | z
      · simp only [z] at k ⊢; exact T_r_determine_point (k.elim id id)
      · have g := (hL x c).2.1
        rw [two, ← z] at g
        rw [Valuation.map_sub_swap]
        exact g.trans_lt (k.elim (fun y => y.trans_eq ((C.S x).base_valuation.map_eq_of_sub_lt (g.trans_lt y)).symm) id)
    · exact h2.ne (log_zero_implies_valuation_one boolean_component_weight.1 (k e0 0 s0).1 ((boolean_component_weight.2.2.2.2 _ (tm e0 _ _).1).1.symm.trans (k e0 0 s0).2))
  have v1 : v (p 1 3) < 1 := by
    rw [hp, show sc_nnreal a b 1 - sc_nnreal a b 3 = a from sub_zero a]; exact va ((approx_zero_diophantine_approximation_main_3 1 (by decide)).trans (approx_zero_diophantine_approximation_main_3 3 (by decide)).symm)
  have v2 : v (p 2 3) < 1 := by
    rw [hp, show sc_nnreal a b 2 - sc_nnreal a b 3 = b from sub_zero b]; exact vb ((approx_zero_diophantine_approximation_main_3 2 (by decide)).trans (approx_zero_diophantine_approximation_main_3 3 (by decide)).symm)
  have eg : p 2 3 - p 1 0 = weight_function_sum_of_ratios D u := by
    simp only [hp', difference_minus_theta_gap, weight_function_sum_of_ratios, ← equals_valuation_of_ratio s.ne, difference_of_coordinate_projections, map_sub, map_zero, sc_nnreal,
      Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have h_teichmuller_eq : p 2 1 - p 3 0 = weight_function_sum_of_ratios D u := by linear_combination eg - co 2 1 3 + co 1 3 0
  have q_bracket_bound := pa ![2, 2, 1, 1] ![3, 3, 0, 0] (by decide) v2 (all_four_holds (Or.inl rfl) (Or.inl rfl) (Or.inr eg) (Or.inr eg))
  have pm_identity := pa ![2, 3, 3, 2] ![1, 0, 0, 1] (by decide) ((congrArg v (show p 2 1 = p 2 3 - p 1 3 by
    linear_combination -co 2 1 3)).trans_lt
    (v.map_sub_lt v2 v1)) (all_four_holds (Or.inl rfl) (Or.inr h_teichmuller_eq) (Or.inr h_teichmuller_eq) (Or.inl rfl))
  have pp : ∀ x i j, (C.S x).base_valuation (u i) = norm_sup (C.S x).base_valuation u → (C.S x).base_valuation (u j) = norm_sup (C.S x).base_valuation u →
      (C.S x).base_valuation (p i j) ≤ (C.S C.root).base_valuation 2 * L := fun x i j hi hj => by
    obtain ⟨m, o, m1, max_val_second_pair⟩ : ∃ m, valid_encoding_structure_conditional_midpoint_protocol u m (C.S x).base_valuation ∧ i ≠ m ∧ j ≠ m := by
      rcases equal_or_strict_dom (C.S x).base_valuation u with c | ⟨m, c⟩
      · exact ((by decide : ∀ i j : Fin 4, ∃ m, i ≠ m ∧ j ≠ m) i j).imp fun m z => ⟨c.all_equal_implies_nondegenerate m, z⟩
      · exact ⟨m, (implies_E ⟨x, (N.star_nonempty_dirs x).some⟩ m (c.make_residue_ball_data _)).up, fun z => c.ne (z ▸ hi), fun z => c.ne (z ▸ hj)⟩
    have sum_three_permuted_u_equals_one : ∀ i, (C.S x).base_valuation (p i i) ≤ (C.S C.root).base_valuation 2 * L := fun i => by rw [← co i i i, sub_self, map_zero]; exact zero_le'
    have tr : ∀ {i j k}, (C.S x).base_valuation (p i j) ≤ (C.S C.root).base_valuation 2 * L → (C.S x).base_valuation (p i k) ≤ (C.S C.root).base_valuation 2 * L →
        (C.S x).base_valuation (p j k) ≤ (C.S C.root).base_valuation 2 * L := fun {i j k} c c' => by
      rw [← co i j k]; exact (C.S x).base_valuation.map_sub_le c' c
    have key : ∀ m, valid_encoding_structure_conditional_midpoint_protocol u m (C.S x).base_valuation → ∀ i, i ≠ m → (C.S x).base_valuation (p (permute_fin4 m id 2) i) ≤ (C.S C.root).base_valuation 2 * L :=
      all_four_holds (fun o => all_four_holds (fun z => (z rfl).elim) (fun _ => pm_identity x 0 o) (fun _ => sum_three_permuted_u_equals_one 2) fun _ => q_bracket_bound x 0 o)
        (fun o => all_four_holds (fun _ => pm_identity x 1 o) (fun z => (z rfl).elim) (fun _ => tr (q_bracket_bound x 1 o) (sum_three_permuted_u_equals_one 2)) fun _ => sum_three_permuted_u_equals_one 3)
        (fun o => all_four_holds (fun _ => sum_three_permuted_u_equals_one 0) (fun _ => tr (q_bracket_bound x 2 o) (sum_three_permuted_u_equals_one 1)) (fun z => (z rfl).elim)
          fun _ => tr (pm_identity x 2 o) (sum_three_permuted_u_equals_one 3))
        fun o => all_four_holds (fun _ => q_bracket_bound x 3 o) (fun _ => sum_three_permuted_u_equals_one 1) (fun _ => tr (pm_identity x 3 o) (sum_three_permuted_u_equals_one 2)) fun z => (z rfl).elim
    exact tr (key m o i m1) (key m o j max_val_second_pair)
  have sz : ∀ x i j, i ≠ j → (C.S x).base_valuation (ι (sc_nnreal a b i - sc_nnreal a b j)) = L := fun x i j c => by
    obtain ⟨e, m⟩ := mv
    have k := (hL _ (N.constant_color_count m)).1 i j c
    have k' := (pp _ i j (N.constant_color_count m i) (N.constant_color_count m j)).trans_lt (mul_lt_of_lt_one_left (zero_lt_iff.2 h_zero_smul) valuation_derivation_core.two_has_norm_lt_one)
    rw [hp, Valuation.map_sub_swap, ← k] at k'
    rw [valuation_of_algebra_map_eq C _ (fun e => (tm e i j).2.2.2) e.1 x, (C.S e.1).base_valuation.map_eq_of_sub_lt k', k]
  have property_B_monotone_in_R : ∀ x, (C.S x).base_valuation (ι a⁻¹) = L⁻¹ := fun x => by
    rw [map_inv₀, map_inv₀, ← sz x 1 3 (by decide), show sc_nnreal a b 1 - sc_nnreal a b 3 = a from sub_zero a]
  have a0 : a ≠ 0 := fun z => inv_ne_zero h_zero_smul (by rw [← property_B_monotone_in_R C.root, z]; simp)
  have ta : ∀ i, ι (sc_nnreal 1 (b / a) i) = ι a⁻¹ * ι (sc_nnreal a b i) := fun i => by
    rw [← map_mul]
    exact congrArg ι (all_four_holds (P := fun i => sc_nnreal 1 (b / a) i = a⁻¹ * sc_nnreal a b i) (show 1 - b / a = a⁻¹ * (a - b) by field_simp)
      (inv_mul_cancel₀ a0).symm (div_eq_inv_mul b a) (mul_zero _).symm i)
  have un : ∀ x i j, i ≠ j → (C.S x).base_valuation (ι (sc_nnreal 1 (b / a) i) - ι (sc_nnreal 1 (b / a) j)) = 1 := fun x i j c => by
    rw [ta, ta, ← mul_sub, ← map_sub, map_mul, property_B_monotone_in_R, sz x i j c, inv_mul_cancel₀ h_zero_smul]
  have sum : ∀ x y : K, ι (sc_nnreal x y 0) + ι (sc_nnreal x y 2) = ι (sc_nnreal x y 1) + ι (sc_nnreal x y 3) := fun x y => by
    rw [← map_add, ← map_add]; exact congrArg ι (show x - y + y = x + 0 by ring)
  refine ⟨a⁻¹ • D, fun i => ι (sc_nnreal 1 (b / a) i), fun i => ι (sc_nnreal (l 1) (l (b / a)) i), _, N,
    ⟨(Fin.sum_univ_four u).symm.trans s.eq, s.ne, sum _ _, sum _ _, fun i => Derivation.map_algebraMap _ _⟩,
    ⟨_, inv_ne_zero a0, rfl⟩, f, hB, fun i => ⟨⟨_, rfl⟩, _, rfl⟩, fun e m x hx y hy => ?_, two, un, fun x i j hi hj => ?_,
    fun x i j => ?_, fun x c d i j k c1 c2 matrix_divisibility_implies_subspace_preservation => ?_⟩
  · rw [show (fun i => ι (sc_nnreal (l 1) (l (b / a)) i)) = cylinder_indicator (frobenius_lift_quotient_rule C e) (b / a) from funext fun i => by
      rw [cylinder_indicator, frobenius_lift_quotient_rule, hl, hl, four_tuple_commutes_with_embedding]] at hx hy
    exact hT _ _ (Or.inl (Set.mem_iUnion.2 ⟨m, x, hx, y, hy, rfl⟩))
  · rw [show difference_minus_theta_gap (a⁻¹ • D) u (fun i => ι (sc_nnreal 1 (b / a) i)) i j = p i j * ι a⁻¹ by
      simp only [hp', difference_minus_theta_gap, difference_of_coordinate_projections, valuation_scaling_by_scalar, ta]; ring, map_mul, property_B_monotone_in_R, mul_inv_le_iff₀ (zero_lt_iff.2 h_zero_smul), two]
    exact pp x i j hi hj
  · obtain ⟨r, hr⟩ := IsAlgClosed.exists_eq_mul_self (sc_nnreal 1 (b / a) i - sc_nnreal 1 (b / a) j)
    have e1 : ι r * ι r = ι (sc_nnreal 1 (b / a) i) - ι (sc_nnreal 1 (b / a) j) := by rw [← map_mul, ← hr, map_sub]
    refine ⟨ι r, r * l r - (sc_nnreal (l 1) (l (b / a)) i - sc_nnreal (l 1) (l (b / a)) j) / 2, fun d => ⟨e1, ?_, ?_⟩⟩
    · rw [hl, map_sub, map_div₀, map_mul, map_sub, map_ofNat]; ring
    have ap := delta_weight_additive (C.S x) d
    have o : ∀ i, (C.S x).base_valuation (ι (sc_nnreal 1 (b / a) i)) ≤ (C.S x).base_valuation 1 := fun i => by
      rcases eq_or_ne i 3 with rfl | c
      · simp [sc_nnreal]
      · have := un x i 3 c
        rw [show sc_nnreal 1 (b / a) 3 = 0 from rfl, map_zero, sub_zero] at this
        rw [this, map_one]
    have k : ∀ i, ∃ y ∈ (C.S x).base_valuation.valuationSubring,
        (C.S x).δ d (ι (sc_nnreal 1 (b / a) i)) = ι (sc_nnreal (l 1) (l (b / a)) i) + 2 * 1 * y := by
      refine all_four_holds ?_ ⟨0, zero_mem _, by rw [hl, mul_zero, add_zero]; rfl⟩ ⟨0, zero_mem _, by rw [hl, mul_zero, add_zero]; rfl⟩
        ⟨0, zero_mem _, by simp [sc_nnreal, delta_zero_at_zero ap]⟩
      have := delta_sub_mod_valuation_subring ap (o 1) (o 2)
      rwa [hl x d (sc_nnreal 1 (b / a) 1), hl x d (sc_nnreal 1 (b / a) 2), ← map_sub, ← map_sub] at this
    obtain ⟨parameter_y_at_least_one, _, product_le_c_m_sq_both_le_m⟩ := k i
    obtain ⟨y2, _, product_le_c_m_sq_one_le_cm⟩ := k j
    obtain ⟨h_zero_set_cover, _, product_le_c_m_sq_one_le_cm_sym⟩ := delta_sub_mod_valuation_subring ap (o i) (o j)
    obtain ⟨def_delta_weighted_term, _, scaled_product_le_c_m_sq_c_le_one⟩ := delta_mul_levniz_rule ap (ι r) (ι r)
    have : ι r * ι r ∈ (C.S x).base_valuation.valuationSubring :=
      (congrArg (C.S x).base_valuation e1).trans_le (((C.S x).base_valuation.map_sub_le (o i) (o j)).trans_eq (map_one _))
    rw [← e1] at product_le_c_m_sq_one_le_cm_sym
    rw [hl x d r] at scaled_product_le_c_m_sq_c_le_one
    rw [show ι (r * l r - (sc_nnreal (l 1) (l (b / a)) i - sc_nnreal (l 1) (l (b / a)) j) / 2) = parameter_y_at_least_one - y2 + h_zero_set_cover - ι r * ι r * def_delta_weighted_term by
      rw [map_sub, map_div₀, map_mul, map_sub, map_ofNat]; linear_combination (product_le_c_m_sq_one_le_cm_sym - scaled_product_le_c_m_sq_c_le_one + product_le_c_m_sq_both_le_m - product_le_c_m_sq_one_le_cm) / 2]
    vr
  · rw [bilinear_form_scaling_by_scalar, map_mul, map_pow, property_B_monotone_in_R, inv_pow, inv_mul_lt_iff₀ (pow_pos (zero_lt_iff.2 h_zero_smul) 2), mul_one]
    exact (hL x c).2.2 d i j k c1 c2 matrix_divisibility_implies_subspace_preservation

end bounded_height_framework.valuation_geometric_conditions
