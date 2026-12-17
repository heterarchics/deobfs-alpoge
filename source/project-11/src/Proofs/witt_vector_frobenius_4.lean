import Proofs.finsupp_weight_bound
import Proofs.witt_vector_valuation_rename

open MvPolynomial
open entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.matrix_witt_frobenius_action

namespace bounded_height_framework.witt_vector_weighted_frobenius

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {m : ℕ}

private theorem support_coeff_sum_equals_N {P : computable_with_exp_bound K (const_fin_fun 2 (m + 1))} {N : ℕ}
    (hPN : P ∈ weight_eq_submodule p _ K 1 N) {a : grid_index_type (const_fin_fun 2 (m + 1))} (ha : a ∈ P.support) :
    (N : ℝ) = field_extension_degree p (indicator_function_graded_ideal_witt_constructions {0}) a + field_extension_degree p (indicator_function_graded_ideal_witt_constructions {1}) a := by
  rw [← mem_valuation_set_iff_val_eq.1 hPN a ha]
  simp [weight_one_eval_formula, indicator_function_graded_ideal_witt_constructions, Fin.sum_univ_two]

private theorem frobenius_zero_is_identity_witt_vector_weighted_frobenius_3 (P : computable_with_exp_bound K (const_fin_fun 2 (m + 1))) :
    pc_pr_decomposition p K m (matrix_family_A (WittVector p K) 0) P = P := by
  rw [pc_pr_decomposition, show matrix_family_A (WittVector p K) 0 = 1 from rfl, valuation_weight_filtration.mulVec_one_x, ev_teichmuller_id]

private theorem frobenius_one_is_rename (P : computable_with_exp_bound K (const_fin_fun 2 (m + 1))) :
    pc_pr_decomposition p K m (matrix_family_A (WittVector p K) 1) P =
      rename (witt_filtration_valuation_bound.reindex_dependency_map (dep := const_fin_fun 2 (m + 1)) Fin.rev fun _ => rfl) P := by
  have huni : teichm_ller_lift p (const_fin_fun 2 (m + 1)) K =
      ![teichm_ller_lift p (const_fin_fun 2 (m + 1)) K 0, teichm_ller_lift p (const_fin_fun 2 (m + 1)) K 1] := by
    funext l; fin_cases l <;> rfl
  have hact : valuation_weight_filtration.base_tag_true (matrix_family_A (WittVector p K) 1) (teichm_ller_lift p (const_fin_fun 2 (m + 1)) K) =
      fun k => teichm_ller_lift p (const_fin_fun 2 (m + 1)) K (Fin.rev k) := by
    rw [huni, witt_vector_matrix_action]
    funext k; fin_cases k <;> rfl
  rw [pc_pr_decomposition, hact, witt_filtration_valuation_bound.ev_rename_map_commute]

private theorem frobenius_one_coeff_bound {P : computable_with_exp_bound K (const_fin_fun 2 (m + 1))} {γ : ℝ}
    (hP : pc_pr_decomposition p K m (matrix_family_A (WittVector p K) 1) P ∈ weight_ge_submodule_graded_ideal_witt_constructions_2 p _ K (indicator_function_graded_ideal_witt_constructions {0}) γ)
    {a : grid_index_type (const_fin_fun 2 (m + 1))} (ha : a ∈ P.support) : γ ≤ field_extension_degree p (indicator_function_graded_ideal_witt_constructions {1}) a := by
  have hinj :
      Function.Injective (witt_filtration_valuation_bound.reindex_dependency_map (dep := const_fin_fun 2 (m + 1)) Fin.rev fun _ => rfl) := by
    intro v w hvw
    have h1 := congrArg (fun x : tree_node_tree_pullback_submodule (const_fin_fun 2 (m + 1)) => x.1) hvw
    simp only [witt_filtration_valuation_bound.reindex_dependency_map, Prod.mk.injEq] at h1
    exact Subtype.ext (Prod.ext (Fin.rev_injective h1.1) h1.2)
  rw [frobenius_one_is_rename] at hP
  have hmem := mem_closed_superlevel_iff.1 hP _
    (by rw [support_rename_of_injective hinj]; exact Finset.mem_image_of_mem _ ha)
  rw [witt_filtration_valuation_bound.witt_vector_finsupp_map_domain_valuation] at hmem
  have hω : (fun k => indicator_function_graded_ideal_witt_constructions {(0 : Fin 2)} (Fin.rev k)) = indicator_function_graded_ideal_witt_constructions {1} := by
    funext k; fin_cases k <;> simp [indicator_function_graded_ideal_witt_constructions]
  rwa [hω] at hmem

private theorem eval_frobenius_matrix_commute (B' : Matrix (Fin 2) (Fin 2) (WittVector p K)) (e : ℕ)
    (Q : computable_with_exp_bound K (const_fin_fun 2 (m + 1))) :
    ev K _ (lifted_data_construction p K m e) (pc_pr_decomposition p K m B' Q) = ev K _ (valuation_weight_filtration.base_tag_true B' (lifted_data_construction p K m e)) Q := by
  rw [pc_pr_decomposition, ev_map_commute (ev K _ (lifted_data_construction p K m e))]
  refine DFunLike.congr_fun (ev_witt_truncation_invariant fun l => ?_) Q
  rw [witt_vector_family.map, valuation_weight_filtration.matrix_apply_map_commute]
  exact valuation_weight_filtration.matrix_apply_truncate_congruence B' (fun i => truncate_map_ev_teichmuller (lifted_data_construction p K m e) i) l

private theorem frobenius_component_as_matrix_eval (v : Fin 3) (e : ℕ) :
    sig_pair_from_fin3 p K m v e = valuation_weight_filtration.base_tag_true (matrix_family_A (WittVector p K) v) (lifted_data_construction p K m e) := by
  have fiber_product_construction : ∀ {ι : Type} (z : witt_vector_family p ι (computable_with_exp_bound K (const_fin_fun 3 (m + 1)))), witt_vector_family.map (RingHom.id _) z = z :=
    fun z => by funext l; simp [witt_vector_family.map, WittVector.map_id]
  have h := ring_hom_witt_map (p := p) (K := K) (m := m) (RingHom.id _) v e
  rwa [fiber_product_construction, fiber_product_construction] at h

private theorem monomial_divisibility_degree_bound {σ : Type} {R : MvPolynomial σ K} {u : σ} {g k : ℕ}
    (hdvd : X u ^ g ∣ X u ^ k * R) {b : σ →₀ ℕ} (hb : b ∈ R.support) : g ≤ k + b u := by
  obtain ⟨S, hS⟩ := hdvd
  have hc : (X u ^ k * R).coeff (Finsupp.single u k + b) = R.coeff b := by
    rw [X_pow_eq_monomial, coeff_monomial_mul', ite_eq_left le_self_add, add_tsub_cancel_left,
      one_mul]
  rw [hS, X_pow_eq_monomial, coeff_monomial_mul'] at hc
  split_ifs at hc with hle
  · simpa using Finsupp.single_le_iff.1 hle
  · exact absurd hc.symm (mem_support_iff.1 hb)

theorem chain_implication_second_proved : chain_implication_second := by
  intro hex hloc homogeneous_poly_deriv_at_zero p _ K _ _ m D i N T hT hm hi sieve_card_bound
  obtain ⟨P, hP0, hPN, h_matrix_identity⟩ :=
    hex p K m 3 D i N T (matrix_family_A (WittVector p K)) (by norm_num) hT hm hi sieve_card_bound
  refine ⟨P, hP0, hPN, Fin.forall_fin_two.2 ⟨mem_closed_sublevel_iff.2 fun a ha => ?_, mem_closed_sublevel_iff.2 fun a ha => ?_⟩,
    fun v e hpe => ?_⟩
  · linarith [support_coeff_sum_equals_N hPN ha, frobenius_one_coeff_bound (h_matrix_identity 1).1 ha]
  · linarith [support_coeff_sum_equals_N hPN ha,
      mem_closed_superlevel_iff.1 (h_matrix_identity 0).1 a (by rwa [frobenius_zero_is_identity_witt_vector_weighted_frobenius_3])]
  ·
    have he : 1 ≤ e := Nat.one_le_iff_ne_zero.2 fun h => hpe (h ▸ dvd_zero p)
    have h_loc_bound := hloc p K m e _ _ hpe ((h_matrix_identity v).2 e he)
    rw [eval_frobenius_matrix_commute] at h_loc_bound
    refine mem_derivative_constraint_iff.2 fun I b hb => ?_
    have hd := homogeneous_poly_deriv_at_zero p K m (promoted_Z (WittVector p K) v) (matrix_family_A (WittVector p K) v) e _ P I
      (matrix_family_inverse _ v) h_loc_bound
    rw [frobenius_component_as_matrix_eval] at hb
    have hle := (Nat.cast_le (α := ℝ)).2 (monomial_divisibility_degree_bound hd hb)
    have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
    have hq : (0 : ℝ) < (p : ℝ) ^ m := pow_pos hp m
    have total_coeff_degree : field_extension_degree p 1 I = ((level_weight p I 0 : ℝ) + level_weight p I 1) / (p : ℝ) ^ m := by
      rw [weight_formula_as_sum_over_p_power, ← binary_digit_weight_sum, Nat.cast_add]
    rw [Set.mem_ofPred_eq]
    show ((e : ℝ) - 1) * D - (e + m + 1) * field_extension_degree p 1 I ≤ (b (canonical_index_one_zero m) : ℝ) / (p : ℝ) ^ m
    rw [le_div_iff₀ hq, sub_mul, total_coeff_degree, mul_assoc _ (_ / _), div_mul_cancel₀ _ hq.ne']
    push_cast [Nat.cast_sub he] at hle
    nlinarith

end bounded_height_framework.witt_vector_weighted_frobenius
