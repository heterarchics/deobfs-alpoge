module

public import Proofs.fiber_decomposition_entropy
public import Proofs.entropy_partition_subadditivity
public import Proofs.renaming_fiber_properties

@[expose] public section

open Finset
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.embedding_scheme_construction
variable {ρ κ : Type} {E : Finset ℝ} {I I' J : Finset Nat_index_type} {j : ℕ} {L : ℝ}

private theorem perm_eval_eq_iff (Y : tree_node_tree_pullback_submodule Nat_index_type) (g : Equiv.Perm (Fin (2 ^ j))) (ω ω' : hypothesis_bundle_cocycle_weight_difference I j) :
    (g • ω).approximation_step_frobenius_approximation_convergence Y = (g • ω').approximation_step_frobenius_approximation_convergence Y ↔ ω.approximation_step_frobenius_approximation_convergence Y = ω'.approximation_step_frobenius_approximation_convergence Y := by
  rw [hypothesis_bundle_cocycle_weight_difference.perm_smul_eval, hypothesis_bundle_cocycle_weight_difference.perm_smul_eval]
  exact ⟨fun h => funext fun i => by simpa using congrFun h (g i), fun h => by rw [h]⟩

private theorem split_eval_additivity (h : I ⊆ J) (h' : I' ⊆ J) (left_kernel_of_one_minus_eps : J ⊆ I ∪ I') (hE : ∀ a ∈ E, 0 < a)
    {x : κ → path_2 Nat_index_type} {x' : path_2 Nat_index_type} (hx : ∀ i, (x i).is_valid_path I) (hx' : x'.is_valid_path I')
    (g g' : Equiv.Perm (Fin (2 ^ j))) (q : Option (κ × E)) (a b : hypothesis_bundle_cocycle_weight_difference J j) :
    product_relation_with_fiber (fiber_equiv_of_constant_function x I E j) x' I' j q (g • a.residue_map_abbrev h, g' • a.residue_map_abbrev h') (g • b.residue_map_abbrev h, g' • b.residue_map_abbrev h') ↔
      fiber_equiv_of_constant_function (fun i => (x i).add x') J E j q a b := by
  rcases q with _ | ⟨i, t, ht⟩
  · refine ⟨fun ⟨h1, h2⟩ => hypothesis_bundle_cocycle_weight_difference.split_function_injective h h' left_kernel_of_one_minus_eps (Prod.ext ?_ ?_), fun hab => ?_⟩
    · exact MulAction.injective g h1
    · exact MulAction.injective g' h2
    · rw [show a = b from hab]
  · have h0 := hE t ht
    refine ((perm_eval_eq_iff ..).and (perm_eval_eq_iff ..)).trans
      ((hypothesis_bundle_cocycle_weight_difference.eval_inf_decomposition_indexed_norm_entropy_fiber_2 h h' ((hx i).pos t h0) (hx'.pos t h0) a b).symm.trans ?_)
    rw [← show (x i).add x' t = x i t ⊓ x' t from ite_eq_right h0.not_ge]
    rfl

private theorem log_ratio_bound_embedding_scheme_construction {k m lo hi A B : ℝ} (hk : 2 ≤ k) (hm : 0 < m) (hhi : 0 < hi) (hA : 0 < A) (hB : 0 < B)
    (h1 : (1 - 1 / k) * m * A ≤ lo * B) (h2 : hi * B ≤ (1 + 1 / k) * m * A) :
    Real.log m + Real.log A - 2 / k ≤ Real.log lo + Real.log B ∧
      Real.log hi + Real.log B ≤ Real.log m + Real.log A + 2 / k := by
  have hu : 0 < 1 / k := by positivity
  have hu' : 1 / k ≤ 1 / 2 := one_div_le_one_div_of_le two_pos hk
  have two_pow_k_bound : 2 / k = 2 * (1 / k) := by ring
  have hp : 0 < (1 - 1 / k) * m * A := mul_pos (mul_pos (by linarith) hm) hA
  have hlo : 0 < lo := (mul_pos_iff_of_pos_right hB).1 (hp.trans_le h1)
  have h3 := Real.log_le_log hp h1
  have h4 := Real.log_le_log (mul_pos hhi hB) h2
  rw [Real.log_mul (by positivity) hA.ne', Real.log_mul (by positivity) hm.ne', Real.log_mul hhi.ne' hB.ne'] at h4
  rw [Real.log_mul (left_ne_zero_of_mul hp.ne') hA.ne', Real.log_mul (by linarith) hm.ne',
    Real.log_mul hlo.ne' hB.ne'] at h3
  have h5 := Real.log_le_sub_one_of_pos (show 0 < 1 + 1 / k by positivity)
  have reduction_coordinate_height_dichotomy := Real.one_sub_inv_le_log_of_pos (show 0 < 1 - 1 / k by linarith)
  have h7 : (1 - 1 / k)⁻¹ ≤ 1 + 2 * (1 / k) := by
    rw [inv_le_iff_one_le_mul₀ (by linarith)]
    nlinarith
  constructor <;> linarith

private theorem subadditivity_error_bound (hd : Disjoint I I') {n : ℕ} {e : Fin (n + 1) → ℝ} (he : step_finite_decomposition E n e) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ j, #(I ∪ I') ≤ j → ∀ x x' : path_2 Nat_index_type, modular_action_structure (I ∪ I') E x → modular_action_structure (I ∪ I') E x' →
      x.is_valid_path I → x'.is_valid_path I' → scaled_entropy_integral (x.add x') (I ∪ I') j ≤ scaled_entropy_integral x I j + scaled_entropy_integral x' I' j ∧
        scaled_entropy_integral x I j + scaled_entropy_integral x' I' j ≤ scaled_entropy_integral (x.add x') (I ∪ I') j + K * (kernel_weight j * (j + 1)) := by
  obtain ⟨C, hC⟩ := subadditivity_bound_indexed_norm_entropy_fiber I I' hd
  refine ⟨e (Fin.last n) * |C| / 2, by have := he.nonneg_order_subring (Fin.last n); positivity, fun j hj x x' hx hx' h h' => ?_⟩
  have hsum {y : path_2 Nat_index_type} (hy : modular_action_structure (I ∪ I') E y) := partition_formula hy.1.1 e he.mono he.zero (he.image ▸ hy.2.2)
  have reduce_polynomial_identity_to_S (α : Fin n) : 0 ≤ e α.succ - e α.castSucc := sub_nonneg.2 (he.mono.monotone α.castSucc_le_succ)
  have hpos (α : Fin n) : 0 < e α.succ := he.zero ▸ he.mono (Fin.succ_pos α)
  have almost_every (α : Fin n) := hC j hj _ _ (h.pos _ (hpos α)) (h'.pos _ (hpos α))
  have bound_add_diophantine_approximation_bounds_7 (α : Fin n) : x.add x' (e α.succ) = x (e α.succ) ⊓ x' (e α.succ) := ite_eq_right (hpos α).not_ge
  have hw : 0 ≤ kernel_weight j / 2 := by have := nonneg_on_zero_three j; positivity
  have hK : e (Fin.last n) * |C| / 2 * (kernel_weight j * (j + 1)) =
      kernel_weight j / 2 * ∑ α : Fin n, (e α.succ - e α.castSucc) * (|C| * (j + 1)) := by
    rw [← sum_mul, he.filtration_step_sum_formulas]
    ring
  simp only [hsum (renaming_preserves_addition hx hx'), hsum hx, hsum hx', hK, bound_add_diophantine_approximation_bounds_7, ← mul_add, ← sum_add_distrib]
  refine ⟨mul_le_mul_of_nonneg_left (sum_le_sum fun α _ => mul_le_mul_of_nonneg_left (almost_every α).1 (reduce_polynomial_identity_to_S α)) hw,
    mul_le_mul_of_nonneg_left (sum_le_sum fun α _ => mul_le_mul_of_nonneg_left ((almost_every α).2.trans ?_) (reduce_polynomial_identity_to_S α)) hw⟩
  gcongr
  exact le_abs_self C

theorem combined_error_estimate [Fintype ρ] [Fintype κ] (hd : Disjoint I I') {x : κ → path_2 Nat_index_type} {x' : path_2 Nat_index_type}
    (hx : ∀ i, modular_action_structure (I ∪ I') E (x i)) (hx' : modular_action_structure (I ∪ I') E x') (h : ∀ i, (x i).is_valid_path I) (h' : x'.is_valid_path I') :
    ∃ K K' : ℝ, ∀ (j : ℕ) (L : ℝ) (C : valuation_system_axioms ρ κ E) (β : κ → ℝ), #(I ∪ I') + 1 ≤ j → 0 < L → g_function_property C.φ j L →
      |(C.evaluated_function (fiber_equiv_of_constant_function (fun i => (x i).add x') (I ∪ I') E j) fun i => β i - scaled_entropy_integral ((x i).add x') (I ∪ I') j) -
        C.evaluated_function (fiber_equiv_of_constant_function x I E j) fun i => β i - scaled_entropy_integral (x i) I j + L * (fiber_weighted_sum (I ∪ I') j - fiber_weighted_sum I j)| ≤
      L * (2 / 2 ^ j) + K * (kernel_weight j * (j + 1)) + K' / L := by
  classical
  obtain ⟨n, e, he⟩ := sorted_enumeration_exists hx'.2.2.1
  obtain ⟨K, hK, h_det_bound_2⟩ := subadditivity_error_bound hd he
  obtain ⟨c, hc⟩ := approximate_product_decomposition (subset_union_left (s₁ := I)) subset_union_right hd subset_rfl
  set Y := e (Fin.last n)
  have hY : 0 ≤ Y := he.nonneg_order_subring _
  refine ⟨K + Y * c, Y ^ 2 * Real.log (Fintype.card (indexed_fin_tuple I')), fun j L C β hj hL hC => ?_⟩
  obtain ⟨m, lo, hi, g, hlo, hm, h1, h2, h_factorization_11⟩ := hc j hj
  have hj' : #(I ∪ I') ≤ j := by omega
  have radical_mem : #I ≤ j := (card_le_card subset_union_left).trans hj'
  have card_i_le_j : #I' ≤ j := (card_le_card subset_union_right).trans hj'
  have := hypothesis_bundle_cocycle_weight_difference.tower_morphism_exists hj'
  have := hypothesis_bundle_cocycle_weight_difference.tower_morphism_exists radical_mem
  have := hypothesis_bundle_cocycle_weight_difference.tower_morphism_exists card_i_le_j
  have hw := nonneg_on_zero_three j
  have arbitrary_instance := h_factorization_11 (Classical.arbitrary _) (Classical.arbitrary _)
  have hm0 : 0 < m := (hlo.trans_le arbitrary_instance.1).trans_le ((card_filter_le ..).trans_eq (by simp))
  have hhi : 0 < hi := hlo.trans_le (arbitrary_instance.1.trans arbitrary_instance.2)
  have : Nonempty (Fin m) := ⟨⟨0, hm0⟩⟩
  have hcard (I : Finset Nat_index_type) [Nonempty (hypothesis_bundle_cocycle_weight_difference I j)] : (0 : ℝ) < Fintype.card (hypothesis_bundle_cocycle_weight_difference I j) := by
    exact_mod_cast Fintype.card_pos
  have hk : (2 : ℝ) ≤ 2 ^ j := le_self_pow₀ one_le_two (by omega)
  obtain ⟨h_log_ratio, log_ratio_bound_snd⟩ := log_ratio_bound_embedding_scheme_construction hk (by exact_mod_cast hm0) (by exact_mod_cast hhi) (hcard _)
    (mul_pos (hcard _) (hcard _)) h1 h2
  rw [Real.log_mul (hcard _).ne' (hcard _).ne', ← fiber_weighted_sum, ← fiber_weighted_sum, ← fiber_weighted_sum] at h_log_ratio log_ratio_bound_snd
  have log_nonneg_3 : 0 ≤ Real.log m := Real.log_natCast_nonneg m
  have h_log_decomposition : Real.log m ≤ c * (j + 1) := by
    refine (Real.log_le_log (by exact_mod_cast hm0) (Nat.cast_le.2 hm)).trans ?_
    rw [Nat.cast_pow, Nat.cast_pow, Real.log_pow, Real.log_pow, Nat.cast_ofNat]
    have : j * Real.log 2 ≤ j * 1 := by gcongr; linarith [Real.log_two_lt_d9]
    gcongr
    linarith
  have eval_option_bound : Y * kernel_weight j * Real.log m ≤ Y * c * (kernel_weight j * (j + 1)) :=
    (mul_le_mul_of_nonneg_left h_log_decomposition (by positivity)).trans_eq (by ring)
  have huniv := mul_le_mul_of_nonneg_right (hC.g_univ_upper_bound he hL) log_nonneg_3
  have hbase := mul_le_mul_of_nonneg_right (hC.g_upper_bound he) log_nonneg_3
  have h_mul_le_mul_6 := mul_le_mul_of_nonneg_left h_log_ratio hL.le
  have mul_le_mul_left_2 := mul_le_mul_of_nonneg_left log_ratio_bound_snd hL.le
  have hτ := fun c => split_eval_additivity subset_union_left subset_union_right subset_rfl he.to_nat_primrec h h' (g c).1 (g c).2
  have ht' (a b) (hab : product_relation_with_fiber (fiber_equiv_of_constant_function x I E j) x' I' j none a b) : a = b := Prod.ext hab.1 hab.2
  have ideal_restriction_norm_bound := C.entropy_bound_lower_card _ hτ ht' hlo (fun p => by convert (h_factorization_11 p.1 p.2).1)
    fun i => β i - scaled_entropy_integral ((x i).add x') (I ∪ I') j - C.φ.g univ * Real.log m
  have entropy_upper := C.entropy_bound_upper_card _ hτ (fun _ _ hab => hab) ht' (fun p => by convert (h_factorization_11 p.1 p.2).2)
    fun i => β i - scaled_entropy_integral ((x i).add x') (I ∪ I') j - C.φ.g (two_element_finset E) * Real.log m
  obtain ⟨γ, hγ, h_gamma_bound_6, bounded_shift_2⟩ := C.exists_gamma_bounded_shift (fiber_equiv_of_constant_function x I E j) hC he hL hx'.1 hx'.2.2 card_i_le_j
  simp only [sub_add_cancel, hγ, hC.g_empty_eq_L he hL] at ideal_restriction_norm_bound entropy_upper
  have e1 : 0 ≤ L * (2 / 2 ^ j) := by positivity
  have e2 : 0 ≤ K * (kernel_weight j * (j + 1)) := by positivity
  have eval_one_neg_three_sum_twelve : 0 ≤ Y * c * (kernel_weight j * (j + 1)) := by positivity
  have eval_one_plus_three_sum_twelve : 0 ≤ Y ^ 2 * Real.log (Fintype.card (indexed_fin_tuple I')) / L :=
    div_nonneg (mul_nonneg (sq_nonneg _) (Real.log_natCast_nonneg _)) hL.le
  rw [abs_sub_le_iff, sub_le_iff_le_add', sub_le_iff_le_add']
  refine ⟨entropy_upper.trans (C.relation_val_lipschitz _ (by linarith) fun i => ?_),
    (C.relation_val_lipschitz _ (by linarith) fun i => ?_).trans (add_le_add_left ideal_restriction_norm_bound _)⟩
  · linarith [(h_det_bound_2 j hj' _ _ (hx i) hx' (h i) h').2]
  · linarith [(h_det_bound_2 j hj' _ _ (hx i) hx' (h i) h').1]

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.embedding_scheme_construction
