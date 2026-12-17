module

public import Proofs.fiber_equiv_energy_shift
public import Proofs.entropy_partition_bounds
public import Proofs.validity_preservation

@[expose] public section

open Finset
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.embedding_scheme_construction
variable {ρ κ : Type} {E : Finset ℝ} {I I' J : Finset Nat_index_type} {j : ℕ} {L : ℝ}

private theorem perm_action_eval_equiv (Y : tree_node_tree_pullback_submodule Nat_index_type) (g : Equiv.Perm (Fin (2 ^ j))) (ω ω' : evaluation_continuity_factorization I j) :
    (g • ω).scaled_ker_projection Y = (g • ω').scaled_ker_projection Y ↔ ω.scaled_ker_projection Y = ω'.scaled_ker_projection Y := by
  simp only [evaluation_continuity_factorization.perm_smul_eval, funext_iff]
  exact ⟨fun e i => by simpa using e (g i), fun e i => e _⟩

private theorem split_index_perm_equiv (h : I ⊆ J) (h' : I' ⊆ J) (left_kernel_of_one_minus_eps : J ⊆ I ∪ I')
    (hE : ∀ a ∈ E, 0 < a)
    {x : κ → path_x Nat_index_type} {x' : path_x Nat_index_type} (hx : ∀ i, (x i).is_valid_path I) (hx' : x'.is_valid_path I')
    (g g' : Equiv.Perm (Fin (2 ^ j))) (q : Option (κ × E)) (a b : evaluation_continuity_factorization J j) :
    lift_map_to_product_space (fiber_equiv_of_constant_function x I E j) x' I' j q (g • a.lift_zmod_equidistribution_approximation h, g' • a.lift_zmod_equidistribution_approximation h') (g • b.lift_zmod_equidistribution_approximation h, g' • b.lift_zmod_equidistribution_approximation h') ↔
      fiber_equiv_of_constant_function (fun i => (x i).add x') J E j q a b := by
  rcases q with _ | ⟨i, t⟩
  · exact ⟨fun e => evaluation_continuity_factorization.split_map_injective h h' left_kernel_of_one_minus_eps
      (Prod.ext (smul_left_cancel _ e.1) (smul_left_cancel _ e.2)),
      fun e => Prod.ext_iff.1 (congrArg (fun ω => (g • ω.lift_zmod_equidistribution_approximation h, g' • ω.lift_zmod_equidistribution_approximation h')) e)⟩
  · have ht : 0 < (t : ℝ) := hE t t.2
    show ((g • a.lift_zmod_equidistribution_approximation h).scaled_ker_projection (x i t) = (g • b.lift_zmod_equidistribution_approximation h).scaled_ker_projection (x i t) ∧
        (g' • a.lift_zmod_equidistribution_approximation h').scaled_ker_projection (x' t) = (g' • b.lift_zmod_equidistribution_approximation h').scaled_ker_projection (x' t)) ↔
      a.scaled_ker_projection ((x i).add x' t) = b.scaled_ker_projection ((x i).add x' t)
    rw [perm_action_eval_equiv, perm_action_eval_equiv, show (x i).add x' t = x i t ⊓ x' t from if_neg ht.not_ge,
      evaluation_continuity_factorization.eval_inf_decomposition_indexed_norm_entropy_fiber_3 h h' ((hx i).pos t ht) (hx'.pos t ht)]

private theorem log_ratio_bounds_embedding_scheme_construction {k m lo hi A B : ℝ} (hk : 2 ≤ k) (hm : 0 < m) (hhi : 0 < hi)
    (hA : 0 < A) (hB : 0 < B)
    (h1 : (1 - 1 / k) * m * A ≤ lo * B) (h2 : hi * B ≤ (1 + 1 / k) * m * A) :
    Real.log m + Real.log A - 2 / k ≤ Real.log lo + Real.log B ∧
      Real.log hi + Real.log B ≤ Real.log m + Real.log A + 2 / k := by
  have hu : 1 / k ≤ 1 / 2 := one_div_le_one_div_of_le two_pos hk
  have hu0 : 0 < 1 / k := one_div_pos.2 (by linarith)
  have cons_le_sum_pairs : 0 < 1 - 1 / k := by linarith
  have hw0 : 0 < 1 + 1 / k := by linarith
  have hlo : 0 < lo * B := (mul_pos (mul_pos cons_le_sum_pairs hm) hA).trans_le h1
  have boolean_component_weight : (1 - 1 / k)⁻¹ ≤ 1 + 2 * (1 / k) := by
    rw [← one_div, div_le_iff₀ cons_le_sum_pairs]
    nlinarith [mul_nonneg hu0.le (sub_nonneg.2 hu)]
  have l1 := Real.one_sub_inv_le_log_of_pos cons_le_sum_pairs
  have choice_q_H_pi_bound := Real.log_le_sub_one_of_pos hw0
  have a1 := Real.log_le_log (mul_pos (mul_pos cons_le_sum_pairs hm) hA) h1
  have a2 := Real.log_le_log (mul_pos hhi hB) h2
  rw [Real.log_mul (by rintro rfl; simp at hlo) hB.ne', Real.log_mul (mul_pos cons_le_sum_pairs hm).ne' hA.ne',
    Real.log_mul cons_le_sum_pairs.ne' hm.ne'] at a1
  rw [Real.log_mul hhi.ne' hB.ne', Real.log_mul (mul_pos hw0 hm).ne' hA.ne',
    Real.log_mul hw0.ne' hm.ne'] at a2
  have e2 : (2 : ℝ) / k = 2 * (1 / k) := by ring
  constructor <;> linarith

private theorem seminorm_add_error_bound (hd : Disjoint I I') {n : ℕ} {e : Fin (n + 1) → ℝ} (he : iterative_sequence_structure E n e) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ j, #(I ∪ I') ≤ j → ∀ x x' : path_x Nat_index_type, modular_action_structure (I ∪ I') E x →
      modular_action_structure (I ∪ I') E x' → x.is_valid_path I → x'.is_valid_path I' →
        weighted_integral (x.add x') (I ∪ I') j ≤ weighted_integral x I j + weighted_integral x' I' j ∧
        weighted_integral x I j + weighted_integral x' I' j ≤ weighted_integral (x.add x') (I ∪ I') j + K * (log_ratio_expr j * (j + 1)) := by
  obtain ⟨C, hC⟩ := entropy_union_disjoint_bounds I I' hd
  refine ⟨e (Fin.last n) * |C| / 2, by have := he.s_nonneg (Fin.last n); positivity,
    fun j hj x x' hx hx' hxI h_x_in_icc => ?_⟩
  have hS (y) (hy : modular_action_structure (I ∪ I') E y) :=
    partition_sum_formula hy.1.1 e he.mono he.zero (he.image ▸ hy.2.2)
  have hs (α : Fin n) := he.mono (Fin.castSucc_lt_succ (i := α))
  have hpos (α : Fin n) : 0 < e α.succ := (he.s_nonneg _).trans_lt (hs α)
  have := nonneg_on_zero_three j
  have bound_add_diophantine_approximation_bounds_7 (α : Fin n) : x.add x' (e α.succ) = x (e α.succ) ⊓ x' (e α.succ) :=
    if_neg (hpos α).not_ge
  have degree_property (α : Fin n) := hC j hj _ _ (hxI.pos _ (hpos α)) (h_x_in_icc.pos _ (hpos α))
  rw [hS x hx, hS x' hx', hS _ (addition_preserves_validity hx hx'), ← mul_add, ← sum_add_distrib]
  constructor
  · refine mul_le_mul_of_nonneg_left (sum_le_sum fun α _ => ?_) (by positivity)
    rw [← mul_add, bound_add_diophantine_approximation_bounds_7 α]
    exact mul_le_mul_of_nonneg_left (degree_property α).1 (sub_nonneg.2 (hs α).le)
  · have h3 : e (Fin.last n) * |C| / 2 * (log_ratio_expr j * (j + 1)) =
        log_ratio_expr j / 2 * ∑ α : Fin n, (e α.succ - e α.castSucc) * (|C| * (j + 1)) := by
      rw [← sum_mul, he.step_rank_sum_pair_formula]; ring
    rw [h3, ← mul_add, ← sum_add_distrib]
    refine mul_le_mul_of_nonneg_left (sum_le_sum fun α _ => ?_) (by positivity)
    rw [← mul_add, ← mul_add, bound_add_diophantine_approximation_bounds_7 α]
    refine mul_le_mul_of_nonneg_left ?_ (sub_nonneg.2 (hs α).le)
    have := mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity : (0 : ℝ) ≤ j + 1)
    linarith [(degree_property α).2]

theorem add_complexity_approximation_error [Fintype ρ] [Fintype κ] (hd : Disjoint I I') {x : κ → path_x Nat_index_type}
    {x' : path_x Nat_index_type} (hx : ∀ i, modular_action_structure (I ∪ I') E (x i)) (hx' : modular_action_structure (I ∪ I') E x')
    (h : ∀ i, (x i).is_valid_path I) (h' : x'.is_valid_path I') :
    ∃ K K' : ℝ, ∀ (j : ℕ) (L : ℝ) (C : growth_data_sorting_network_permutation_bounds ρ κ E) (β : κ → ℝ), #(I ∪ I') + 1 ≤ j → 0 < L →
      g_function_property C.φ j L →
      |(C.evaluated_function (fiber_equiv_of_constant_function (fun i => (x i).add x') (I ∪ I') E j) fun i =>
          β i - weighted_integral ((x i).add x') (I ∪ I') j) -
        C.evaluated_function (fiber_equiv_of_constant_function x I E j) fun i => β i - weighted_integral (x i) I j + L * (transfer_structure_linear_algebra_transfer (I ∪ I') j - transfer_structure_linear_algebra_transfer I j)| ≤
      L * (2 / 2 ^ j) + K * (log_ratio_expr j * (j + 1)) + K' / L := by
  obtain ⟨n, e, he⟩ := nonempty_lift_structure hx'.2.2.1
  obtain ⟨K, hK0, hK⟩ := seminorm_add_error_bound hd he
  obtain ⟨c, hc⟩ := balanced_group_action_existence subset_union_left subset_union_right hd Subset.rfl
  refine ⟨K + e (Fin.last n) * c, e (Fin.last n) ^ 2 * Real.log (Fintype.card (indexed_fin_tuple I')),
    fun j L C β hj hL hC => ?_⟩
  have hj' : #(I ∪ I') ≤ j := by omega
  have card_i_le_j := (card_le_card subset_union_right).trans hj'
  haveI := evaluation_continuity_factorization.omega_S_nonempty ((card_le_card subset_union_left).trans hj')
  haveI := evaluation_continuity_factorization.omega_S_nonempty card_i_le_j
  haveI := evaluation_continuity_factorization.omega_S_nonempty hj'
  obtain ⟨m, lo, hi, g, h_lo_nonneg_2, h_pos_expr, h1, h2, fiber_count_indexed⟩ := hc j hj
  have hc0 := fiber_count_indexed (Classical.arbitrary _) (Classical.arbitrary _)
  have hm : 0 < m := h_lo_nonneg_2.trans_le (hc0.1.trans ((card_filter_le _ _).trans_eq (by simp)))
  haveI := Fin.pos_iff_nonempty.1 hm
  let τ := fun c (ω : evaluation_continuity_factorization (I ∪ I') j) =>
    ((g c).1 • ω.lift_zmod_equidistribution_approximation subset_union_left, (g c).2 • ω.lift_zmod_equidistribution_approximation subset_union_right)
  have hτ := fun c =>
    split_index_perm_equiv subset_union_left subset_union_right Subset.rfl hx'.2.2.1 h h' (g c).1 (g c).2
  obtain ⟨γ, hγ, gamma_bound_2, h_gamma_bound_3⟩ := C.shift_invariance_of_energy_functional (fiber_equiv_of_constant_function x I E j) hC he hL hx'.1 hx'.2.2 card_i_le_j
  have lc := log_ratio_bounds_embedding_scheme_construction (le_self_pow₀ (by norm_num) (by omega)) (by exact_mod_cast hm)
    (by exact_mod_cast h_lo_nonneg_2.trans_le (hc0.1.trans hc0.2)) (by positivity) (by positivity) h1 h2
  rw [Real.log_mul (by positivity) (by positivity)] at lc
  have h_log_decomposition : Real.log m ≤ c * (j + 1) := by
    have := Real.log_le_log (by exact_mod_cast hm) (Nat.cast_le.2 h_pos_expr)
    push_cast [← pow_mul, Real.log_pow] at this
    nlinarith [Real.log_two_lt_d9, (by positivity : (0 : ℝ) ≤ j * c), (by positivity : (0 : ℝ) ≤ c)]
  have hY := he.s_nonneg (Fin.last n)
  have := nonneg_on_zero_three j
  have := Real.log_natCast_nonneg (Fintype.card (indexed_fin_tuple I'))
  have hKj := fun i => hK j hj' (x i) x' (hx i) hx' (h i) h'
  rw [abs_sub_le_iff]
  constructor
  · have up := C.entropy_upper_bound_relation_covering_entropy τ hτ (fun _ _ => id) (fun _ _ => Prod.ext_iff.2)
      (fun ⟨a, a'⟩ => by convert (fiber_count_indexed a a').2)
      (fun i => β i - weighted_integral ((x i).add x') (I ∪ I') j - L * Real.log m)
    simp only [hC.g_on_positive_set_eq_L he hL, sub_add_cancel, hγ] at up
    refine sub_le_iff_le_add'.2 (up.trans (C.potential_monotone_shift _ (by positivity) fun i => ?_))
    have := mul_le_mul (hC.g_on_full_set_upper_bound he) h_log_decomposition (Real.log_natCast_nonneg m) (by positivity)
    simp only [transfer_structure_linear_algebra_transfer] at *
    linarith [(hKj i).2, mul_le_mul_of_nonneg_left lc.2 hL.le]
  · have bounded_of_succ := C.entropy_lower_bound_relation_covering_entropy τ hτ (fun _ _ => Prod.ext_iff.2) h_lo_nonneg_2
      (fun ⟨a, a'⟩ => by convert (fiber_count_indexed a a').1)
      (fun i => β i - weighted_integral (x i) I j + L * (transfer_structure_linear_algebra_transfer (I ∪ I') j - transfer_structure_linear_algebra_transfer I j) - γ - L * Real.log lo)
    simp only [hC.g_on_positive_set_eq_L he hL, sub_add_cancel, hγ] at bounded_of_succ
    refine sub_le_iff_le_add'.2 (bounded_of_succ.trans (C.potential_monotone_shift _ (by positivity) fun i => ?_))
    have := mul_le_mul_of_nonneg_right (hC.g_on_univ_upper_bound he hL) (Real.log_natCast_nonneg m)
    have : 0 ≤ K * (log_ratio_expr j * (j + 1)) + e (Fin.last n) ^ 2 * Real.log (Fintype.card (indexed_fin_tuple I')) / L :=
      by positivity
    simp only [transfer_structure_linear_algebra_transfer] at *
    linarith [(hKj i).1, mul_le_mul_of_nonneg_left lc.1 hL.le,
      mul_le_mul_of_nonneg_left h_log_decomposition (by positivity : 0 ≤ e (Fin.last n) * log_ratio_expr j)]

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.embedding_scheme_construction
