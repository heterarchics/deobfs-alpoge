import Proofs.witt_frobenius_weighted
import Proofs.witt_vector_evaluation_2
import Proofs.witt_vector_valuation_rename

open MvPolynomial
open entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.matrix_witt_frobenius_action

namespace bounded_height_framework.witt_vector_weighted_frobenius

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {m : ℕ}

private theorem valuation_split_over_union (a : grid_index_type (const_fin_fun 2 (m + 1))) :
    max_fiber_cardinality p 1 a = max_fiber_cardinality p (indicator_function_graded_ideal_witt_constructions {0}) a + max_fiber_cardinality p (indicator_function_graded_ideal_witt_constructions {1}) a := by
  simp [weighted_sum_fintype_formula, indicator_function_graded_ideal_witt_constructions, Fin.sum_univ_two]

private theorem frobenius_zero_is_identity_witt_vector_weighted_frobenius_2 (P : computable_with_exp_bound K (const_fin_fun 2 (m + 1))) :
    pc_pr_decomposition p K m (matrix_family_A (WittVector p K) 0) P = P := by
  rw [pc_pr_decomposition, show matrix_family_A (WittVector p K) 0 = 1 from rfl, valuation_weight_filtration.mulVec_one_x, ev_teichmuller_id]

private def swap_fin_two_witt_vector_weighted_frobenius : Fin 2 → Fin 2 := ![1, 0]

private theorem swap_fin_two_injective : Function.Injective swap_fin_two_witt_vector_weighted_frobenius := by decide

private theorem frobenius_one_as_renamed_swap (P : computable_with_exp_bound K (const_fin_fun 2 (m + 1))) :
    pc_pr_decomposition p K m (matrix_family_A (WittVector p K) 1) P =
      rename (witt_filtration_valuation_bound.reindex_dependency_map (dep := const_fin_fun 2 (m + 1)) swap_fin_two_witt_vector_weighted_frobenius fun _ => rfl) P := by
  have huni : teichm_ller_lift p (const_fin_fun 2 (m + 1)) K = ![teichm_ller_lift p (const_fin_fun 2 (m + 1)) K 0, teichm_ller_lift p (const_fin_fun 2 (m + 1)) K 1] := by
    funext l; fin_cases l <;> rfl
  have hact : valuation_weight_filtration.base_tag_true (matrix_family_A (WittVector p K) 1) (teichm_ller_lift p (const_fin_fun 2 (m + 1)) K) =
      fun k => teichm_ller_lift p (const_fin_fun 2 (m + 1)) K (swap_fin_two_witt_vector_weighted_frobenius k) := by
    rw [huni, witt_vector_matrix_action]
    funext k; fin_cases k <;> rfl
  rw [pc_pr_decomposition, hact, witt_filtration_valuation_bound.evaluation_rename_compatibility_witt_filtration_valuation_bound]

private theorem valuation_bound_from_membership_witt_vector_weighted_frobenius {P : computable_with_exp_bound K (const_fin_fun 2 (m + 1))} {γ : ℝ}
    (h : pc_pr_decomposition p K m (matrix_family_A (WittVector p K) 1) P ∈ weight_ge_submodule_graded_ideal_witt_constructions_2 p _ K (indicator_function_graded_ideal_witt_constructions {0}) γ) {a : grid_index_type (const_fin_fun 2 (m + 1))}
    (ha : a ∈ P.support) : γ ≤ max_fiber_cardinality p (indicator_function_graded_ideal_witt_constructions {1}) a := by
  classical
  have hinj : Function.Injective (witt_filtration_valuation_bound.reindex_dependency_map (dep := const_fin_fun 2 (m + 1)) swap_fin_two_witt_vector_weighted_frobenius fun _ => rfl) := by
    intro v w hvw
    have h1 := congrArg (fun x : tree_node_tree_pullback_submodule (const_fin_fun 2 (m + 1)) => x.1) hvw
    simp only [witt_filtration_valuation_bound.reindex_dependency_map, Prod.mk.injEq] at h1
    exact Subtype.ext (Prod.ext (swap_fin_two_injective h1.1) h1.2)
  rw [frobenius_one_as_renamed_swap] at h
  have hmem := mem_closed_superlevel_iff.1 h _
    (by rw [support_rename_of_injective hinj]; exact Finset.mem_image_of_mem _ ha)
  rw [witt_filtration_valuation_bound.witt_vector_finsupp_map_domain_valuation] at hmem
  have hω : (fun k => indicator_function_graded_ideal_witt_constructions {(0 : Fin 2)} (swap_fin_two_witt_vector_weighted_frobenius k)) = indicator_function_graded_ideal_witt_constructions {1} := by
    funext k; fin_cases k <;> simp [indicator_function_graded_ideal_witt_constructions, swap_fin_two_witt_vector_weighted_frobenius]
  rwa [hω] at hmem

private theorem evaluation_commutes_with_matrix_action (B' : Matrix (Fin 2) (Fin 2) (WittVector p K)) (e : ℕ) (Q : computable_with_exp_bound K (const_fin_fun 2 (m + 1))) :
    ev K _ (frobenius_twisted_vector p K m e) (pc_pr_decomposition p K m B' Q) = ev K _ (valuation_weight_filtration.base_tag_true B' (frobenius_twisted_vector p K m e)) Q := by
  rw [pc_pr_decomposition, ev_map_commute (ev K _ (frobenius_twisted_vector p K m e))]
  refine DFunLike.congr_fun (ev_truncate_congruence fun l => ?_) Q
  rw [valuation_ring_structure.map, valuation_weight_filtration.matrix_apply_map_commute]
  exact valuation_weight_filtration.matrix_apply_truncate_congruence B' (fun i => truncate_map_ev_teichmuller (frobenius_twisted_vector p K m e) i) l

private theorem wit_vector_congruence_identity (v : Fin 3) (e : ℕ) :
    sig_pair_from_fin3 p K m v e = valuation_weight_filtration.base_tag_true (matrix_family_A (WittVector p K) v) (frobenius_twisted_vector p K m e) := by
  have fiber_product_construction : ∀ {ι : Type} (z : valuation_ring_structure p ι (computable_with_exp_bound K (const_fin_fun 3 (m + 1)))), valuation_ring_structure.map (RingHom.id _) z = z :=
    fun z => funext fun l => WittVector.ext fun j => by simp [valuation_ring_structure.map]
  have h := ring_hom_witt_map (p := p) (K := K) (m := m) (RingHom.id _) v e
  rw [fiber_product_construction, fiber_product_construction] at h
  exact h

private theorem mv_poly_X_pow_dvd_degree_bound {σ : Type} [DecidableEq σ] {R : MvPolynomial σ K} {u : σ} {g k : ℕ}
    (h : X u ^ g ∣ X u ^ k * R) {b : σ →₀ ℕ} (hb : b ∈ R.support) : g ≤ k + b u := by
  obtain ⟨S, hS⟩ := h
  have hc : (X u ^ k * R).coeff (Finsupp.single u k + b) = R.coeff b := by
    rw [X_pow_eq_monomial, coeff_monomial_mul', ite_eq_left le_self_add, add_tsub_cancel_left, one_mul]
  rw [hS, X_pow_eq_monomial, coeff_monomial_mul'] at hc
  split_ifs at hc with hle
  · simpa using Finsupp.single_le_iff.1 hle
  · exact absurd hc.symm (mem_support_iff.1 hb)

theorem chain_implication_second_step : chain_implication_second := by
  intro hex hloc homogeneous_poly_deriv_at_zero p _ K _ _ m D i N T hT hm hi sieve_card_bound
  obtain ⟨P, hP0, hPN, h_matrix_identity⟩ := hex p K m 3 D i N T (matrix_family_A (WittVector p K)) (by norm_num) hT hm hi sieve_card_bound
  refine ⟨P, hP0, hPN, fun j => mem_closed_sublevel_iff.2 fun a ha => ?_, fun v e hpe => ?_⟩
  ·
    have hsum := valuation_split_over_union (p := p) a
    rw [mem_valuation_set_iff_val_eq.1 hPN a ha] at hsum
    fin_cases j
    · have h1 := valuation_bound_from_membership_witt_vector_weighted_frobenius (h_matrix_identity 1).1 ha
      show max_fiber_cardinality p (indicator_function_graded_ideal_witt_constructions {0}) a ≤ _
      linarith
    · have h0 := mem_closed_superlevel_iff.1 (h_matrix_identity 0).1 a (by rwa [frobenius_zero_is_identity_witt_vector_weighted_frobenius_2])
      show max_fiber_cardinality p (indicator_function_graded_ideal_witt_constructions {1}) a ≤ _
      linarith
  ·
    have he : 1 ≤ e := Nat.one_le_iff_ne_zero.2 fun h => hpe (h ▸ dvd_zero p)
    have eventually_near_zero_2 := (h_matrix_identity v).2 e he
    have h_loc_bound := hloc p K m e _ _ hpe eventually_near_zero_2
    rw [evaluation_commutes_with_matrix_action] at h_loc_bound
    refine mem_derivative_constraint_iff.2 fun I b hb => ?_
    have hd := homogeneous_poly_deriv_at_zero p K m (extend_derivations_to_adjoin (WittVector p K) v) (matrix_family_A (WittVector p K) v) e _ P I
      (matrix_family_inverse _ v) h_loc_bound
    rw [wit_vector_congruence_identity] at hb
    have hle := mv_poly_X_pow_dvd_degree_bound hd hb
    have hle' := (Nat.cast_le (α := ℝ)).2 hle
    have hq : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
    have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
    have total_coeff_degree : max_fiber_cardinality p 1 I = ((predicate_closed_under_iterate p I 0 : ℝ) + predicate_closed_under_iterate p I 1) / (p : ℝ) ^ m := by
      rw [weighted_sum_fintype_formula, Fin.sum_univ_two]
      field_simp
      simp only [const_fin_fun, Pi.one_apply, pow_succ]
      ring
    have h_const_apply : (0 : ℝ) ≤ (predicate_closed_under_iterate p I 0 : ℝ) + predicate_closed_under_iterate p I 1 := by positivity
    show (_ : ℝ) ≤ _
    rw [le_div_iff₀ hq, sub_mul, total_coeff_degree, mul_assoc _ (_ / _), div_mul_cancel₀ _ hq.ne']
    push_cast [Nat.cast_sub he] at hle'
    nlinarith

end bounded_height_framework.witt_vector_weighted_frobenius
