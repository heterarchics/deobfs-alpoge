import Proofs.supported_ideal_elements
import Proofs.graded_ideal_witt_constructions
import Proofs.witt_filtration_frobenius
import Proofs.weighted_homogeneous_derivative
import Proofs.universal_sum_matrix_bound

section

open MvPolynomial Finsupp
noncomputable section
namespace bounded_height_framework.weighted_degree_support
open entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions

private theorem l_injective_map {d n : ℕ} (l : Fin d) :
    Function.Injective (lift_to_multivariate (n := n) l) := by
  rintro ⟨⟨i, j⟩, hj⟩ ⟨⟨i', j'⟩, hj'⟩ h
  have j_eq_j_prime : j = j' := congrArg (fun v : tree_node_tree_pullback_submodule (const_fin_fun d n) => v.1.2) h
  subst j_eq_j_prime
  have hii : i = i' := Subsingleton.elim _ _
  subst hii
  rfl

private theorem map_domain_component_extraction {d n : ℕ} (p : ℕ) (l l' : Fin d) (J : grid_index_type (const_fin_fun 1 n)) :
    level_weight p (mapDomain (lift_to_multivariate l) J) l' = if l' = l then level_weight p J 0 else 0 := by
  induction J using Finsupp.induction_linear with
  | zero => simp [level_weight]
  | add J J' left_kernel_of_one_minus_eps hJ' =>
    rw [mapDomain_add]
    simp only [level_weight, map_add] at left_kernel_of_one_minus_eps hJ' ⊢
    rw [left_kernel_of_one_minus_eps, hJ']
    split_ifs <;> simp
  | single v k =>
    rw [mapDomain_single, level_weight, level_weight, Finsupp.weight_single, Finsupp.weight_single]
    have boolean_component_weight : v.1.1 = 0 := Subsingleton.elim _ _
    by_cases h : l' = l
    · simp [lift_to_multivariate, h, boolean_component_weight]
    · simp [lift_to_multivariate, h, Ne.symm h]

private theorem valuation_zero_when_index_absent {d n : ℕ} (p : ℕ) (l : Fin d) (b : grid_index_type (const_fin_fun d n))
    (hb : ∀ v ∈ b.support, v.1.1 ≠ l) : level_weight p b l = 0 := by
  rw [level_weight, Finsupp.weight_apply, Finsupp.sum]
  exact Finset.sum_eq_zero fun v boolean_component_weight => by simp [hb v boolean_component_weight]

private theorem p_adic_valuation_sum_formula {d n : ℕ} (p : ℕ) [Fact p.Prime] (a : grid_index_type (const_fin_fun d n)) :
    degree_2 p 1 a = ∑ l, (level_weight p a l : ℝ) * p / (p : ℝ) ^ n := by
  rw [weight_one_eval_formula]
  simp

theorem degree_induction_step_result : degree_induction_step := by
  intro matrix_product_identity_implication g₁ d n M p _ hB K _ _ _ θ Q hθ hQ h_intro_var_19
  by_contra h_log_height_nonneg_2
  have total_coeff_degree : ∀ (z : Fin d → ℤ) a, a ∈ (sqrt_eight_lambda_eta _ K (int_to_witt_vector p K z) Q).support → degree_2 p 1 a ≤ M * θ := by
    intro z a ha
    obtain ⟨q, hq, hle, -⟩ := teichmuller_support_bound ha
    refine le_trans ?_ (mem_closed_sublevel_iff.1 hQ q hq)
    rw [p_adic_valuation_sum_formula, p_adic_valuation_sum_formula]
    gcongr with l
    exact_mod_cast hle l
  have h_filtered_seq_add : ∀ (x y : grid_index_type (const_fin_fun d n)) l, level_weight p (x + y) l = level_weight p x l + level_weight p y l :=
      fun _ _ _ => map_add _ _ _
  have key : ∀ S : Finset (Fin d), ∃ z : Fin d → ℤ, (∀ i, 0 ≤ z i ∧ z i ≤ bound_d_n_M d n M) ∧
      (∀ i ∉ S, z i = 0) ∧ ∃ a ∈ (sqrt_eight_lambda_eta _ K (int_to_witt_vector p K z) Q).support,
        ∀ l ∈ S, (level_weight p a l : ℝ) * p / (p : ℝ) ^ n ≤ θ / d := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      refine ⟨0, fun i => by simp, fun i _ => rfl, ?_⟩
      have h0 : int_to_witt_vector p K (0 : Fin d → ℤ) = 0 := funext fun l => by simp [int_to_witt_vector]
      rw [h0, teichmuller_zero_is_identity_graded_ideal_witt_constructions, AlgHom.id_apply]
      obtain ⟨a, ha⟩ := (MvPolynomial.ne_zero_iff).1 h_log_height_nonneg_2
      exact ⟨a, MvPolynomial.mem_support_iff.2 ha, by simp⟩
    | insert l S hl ih =>
      obtain ⟨z, h_indexed_eq, norm_nonneg_z, a, ha, haS⟩ := ih
      have hd : (0 : ℝ) < d := by exact_mod_cast l.pos
      set P := sqrt_eight_lambda_eta _ K (int_to_witt_vector p K z) Q with hP
      set b : grid_index_type (const_fin_fun d n) := a.filter (fun v => v.1.1 ≠ l) with hb
      set I : grid_index_type (const_fin_fun 1 n) := a.comapDomain (lift_to_multivariate l) (l_injective_map l).injOn with hI
      have hbl : ∀ v ∈ b.support, v.1.1 ≠ l := fun v boolean_component_weight => by
        rw [hb, Finsupp.support_filter] at boolean_component_weight
        exact (Finset.mem_filter.1 boolean_component_weight).2
      have hab : a = b + mapDomain (lift_to_multivariate l) I := by
        ext v
        by_cases boolean_component_weight : v.1.1 = l
        · obtain ⟨w, rfl⟩ : v ∈ Set.range (lift_to_multivariate l) :=
            ⟨⟨(0, v.1.2), v.2⟩, Subtype.ext (Prod.ext boolean_component_weight.symm rfl)⟩
          rw [Finsupp.add_apply, hb, Finsupp.filter_apply_neg
              (fun v : tree_node_tree_pullback_submodule (const_fin_fun d n) => v.1.1 ≠ l) a (not_not.2 boolean_component_weight),
            zero_add, mapDomain_apply_of_injective (l_injective_map l), hI, comapDomain_apply]
        · rw [Finsupp.add_apply, hb, Finsupp.filter_apply_pos
              (fun v : tree_node_tree_pullback_submodule (const_fin_fun d n) => v.1.1 ≠ l) a boolean_component_weight,
            mapDomain_of_notMem_range _ _ ?_, add_zero]
          rintro ⟨w, hw⟩
          exact boolean_component_weight (congrArg (fun v : tree_node_tree_pullback_submodule (const_fin_fun d n) => v.1.1) hw).symm
      obtain ⟨c, hc, pred_trace⟩ := matrix_product_identity_implication p K d n l b hbl
      have param_ineq_result : ∀ J : grid_index_type (const_fin_fun 1 n), level_weight p (mapDomain (lift_to_multivariate l) J) l = level_weight p J 0 := fun J => by
        rw [map_domain_component_extraction]
        simp
      have filtered_submodule_zero : ∀ (J : grid_index_type (const_fin_fun 1 n)) (l' : Fin d), l' ≠ l →
          level_weight p (mapDomain (lift_to_multivariate l) J) l' = 0 :=
        fun J l' h => by
          rw [map_domain_component_extraction]
          simp [h]
      have next_witness : c P ≠ 0 := by
        intro h
        refine (MvPolynomial.mem_support_iff.1 ha) ?_
        rw [hab, ← hc, h]
        simp
      have hcle : c P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 (((d * M : ℕ) : ℝ) * (θ / d)) := by
        refine mem_closed_sublevel_iff.2 fun J left_kernel_of_one_minus_eps => ?_
        have hJ' : b + mapDomain (lift_to_multivariate l) J ∈ P.support := by
          rw [MvPolynomial.mem_support_iff, ← hc]
          exact MvPolynomial.mem_support_iff.1 left_kernel_of_one_minus_eps
        have h1 := total_coeff_degree z _ hJ'
        rw [p_adic_valuation_sum_formula] at h1
        rw [p_adic_valuation_sum_formula, Fin.sum_univ_one]
        have h2 := Finset.single_le_sum
          (f := fun l' => (level_weight p (b + mapDomain (lift_to_multivariate l) J) l' : ℝ) * p / (p : ℝ) ^ n)
          (fun l' _ => by positivity) (Finset.mem_univ l)
        rw [h_filtered_seq_add, valuation_zero_when_index_absent p l b hbl, param_ineq_result, zero_add] at h2
        have e : ((d * M : ℕ) : ℝ) * (θ / d) = M * θ := by
          push_cast
          field_simp
        rw [e]
        exact h2.trans h1
      have hB₁ : bound_d_n_M 1 n (d * M) = bound_d_n_M d n M := by
        simp only [bound_d_n_M]
        ring_nf
      obtain ⟨ω, hω, hnot⟩ : ∃ ω : Fin 1 → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ bound_d_n_M 1 n (d * M)) ∧
          c P ∉ comap_submodule_graded_ideal_witt_constructions _ K (int_to_witt_vector p K ω) 1 (θ / d) := by
        by_contra h
        push Not at h
        exact next_witness (g₁ n (d * M) p (hB₁ ▸ hB) K (θ / d) (c P) (div_pos hθ hd) hcle h)
      have h_orthogonal_nilpotent : ω = fun _ => ω 0 := funext fun i => by rw [Subsingleton.elim i 0]
      rw [h_orthogonal_nilpotent, comap_submodule_graded_ideal_witt_constructions, Submodule.mem_comap, AlgHom.toLinearMap_apply, mem_open_superlevel_iff, ← pred_trace] at hnot
      push Not at hnot
      obtain ⟨J, left_kernel_of_one_minus_eps, h_right⟩ := hnot
      refine ⟨z + Pi.single l (ω 0), fun i => ?_, fun i hi => ?_, b + mapDomain (lift_to_multivariate l) J, ?_,
        fun l' hl' => ?_⟩
      · by_cases zero_set_degree_bound_degree_bounds_and_linear_dependence : i = l
        · rw [zero_set_degree_bound_degree_bounds_and_linear_dependence, Pi.add_apply, Pi.single_eq_same, norm_nonneg_z l hl, zero_add, ← hB₁]
          exact hω 0
        · rw [Pi.add_apply, Pi.single_eq_of_ne zero_set_degree_bound_degree_bounds_and_linear_dependence, add_zero]
          exact h_indexed_eq i
      · rw [Finset.mem_insert, not_or] at hi
        rw [Pi.add_apply, Pi.single_eq_of_ne hi.1, add_zero, norm_nonneg_z i hi.2]
      · have e : int_to_witt_vector p K (z + Pi.single l (ω 0)) = int_to_witt_vector p K (Pi.single l (ω 0)) + int_to_witt_vector p K z := by
          funext i
          simp [int_to_witt_vector, add_comm]
        rw [e, teichmuller_add_composition, ← hP, MvPolynomial.mem_support_iff, ← hc]
        exact MvPolynomial.mem_support_iff.1 left_kernel_of_one_minus_eps
      · rw [h_filtered_seq_add]
        rcases Finset.mem_insert.1 hl' with h | h
        · rw [h, valuation_zero_when_index_absent p l b hbl, zero_add, param_ineq_result]
          rw [p_adic_valuation_sum_formula, Fin.sum_univ_one] at h_right
          exact h_right
        · have kernel_nonzero : l' ≠ l := fun e => hl (e ▸ h)
          have e := congrArg (fun x => level_weight p x l') hab
          simp only [h_filtered_seq_add, filtered_submodule_zero _ l' kernel_nonzero, add_zero] at e
          rw [filtered_submodule_zero _ l' kernel_nonzero, add_zero, ← e]
          exact haS l' h
  obtain ⟨z, h_indexed_eq, -, a, ha, haS⟩ := key Finset.univ
  have h2 : θ < degree_2 p 1 a := mem_open_superlevel_iff.1 (h_intro_var_19 z h_indexed_eq) a ha
  rw [p_adic_valuation_sum_formula] at h2
  have h3 : ∑ l, (level_weight p a l : ℝ) * p / (p : ℝ) ^ n ≤ ∑ _l : Fin d, θ / d :=
    Finset.sum_le_sum fun l _ => haS l (Finset.mem_univ l)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h3
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp at h3
    linarith
  · rw [mul_div_cancel₀ _ (by positivity)] at h3
    linarith

end bounded_height_framework.weighted_degree_support

end

end

section

open MvPolynomial Finsupp
noncomputable section
namespace bounded_height_framework.weighted_degree_support
open entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions

theorem all_degree_implies_main_result_weighted_degree_support_3 : all_degree_implies_main_result_weighted_degree_support_2 := by
  intro h_intro_var_19 d n M p _ hp K _ _ _ ι _ _ dep Ξ e₀ T N θ θ' Q hn h_stabilizer_3 hθ hN hQ hω z
  refine ideal_membership_iff_vanishing_derivatives.2 fun I hI => ?_
  have total_coeff_degree : D p K I Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 N := mem_closed_sublevel_iff.2 fun a ha =>
    (mem_closed_sublevel_iff.1 (derivative_mem_valuation_set_graded_ideal_witt_constructions_2 I hQ) a ha).trans (sub_le_self _ (weighted_sum_nonneg_graded_ideal_witt_constructions (fun _ => zero_le_one) I))
  have hind : ∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ bound_d_n_M d n M) →
      D p K I Q ∈ comap_submodule_graded_ideal_witt_constructions dep K (int_to_witt_vector p K fun l => eval ω (Ξ l)) 1 θ :=
          fun ω h => mem_open_superlevel_iff.2 fun a ha => by
    have h1 := mem_open_superlevel_iff.1 (derivative_reduces_weight I (hω ω h)) a ha
    have h2 : degree_2 p (indicator_function_graded_ideal_witt_constructions T) a ≤ degree_2 p 1 a :=
        weighted_sum_monotone_in_weights (fun l => by unfold indicator_function_graded_ideal_witt_constructions; split_ifs <;> simp) a
    linarith
  have hsub : ev K dep (frobenius_twist_weight_rename.frobenius_twist_def p n K dep Ξ) (D p K I Q) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (const_fin_fun d n) K 1 (M * θ) :=
    mem_closed_sublevel_iff.2 fun a ha => (mem_closed_sublevel_iff.1 (frobenius_twist_weight_rename.evaluation_filtration_bound_frobenius_twist_weight_rename hn h_stabilizer_3 total_coeff_degree) a ha).trans hN
  have h0 := h_intro_var_19 d n M p hp K θ _ hθ hsub fun ω h => frobenius_twist_weight_rename.eval_preserves_membership_under_dep_bound hn ω (hind ω h)
  rw [← frobenius_twist_weight_rename.ev_of_frobenius_twist hn z, h0, map_zero]

end bounded_height_framework.weighted_degree_support

end

end

section

open MvPolynomial Finsupp
noncomputable section
namespace bounded_height_framework.weighted_degree_support
open entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions

private theorem card_coordinate_setoid_eq_r_mul_n (r n : ℕ) : Fintype.card (tree_node_tree_pullback_submodule (const_fin_fun r n)) = r * n := by
  let e : tree_node_tree_pullback_submodule (const_fin_fun r n) ≃ Fin r × Fin n :=
    { toFun := fun v => (v.1.1, ⟨v.1.2, v.2⟩)
      invFun := fun x => ⟨(x.1, x.2.1), x.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

private theorem weight_p_pow_formula (p : ℕ) [Fact p.Prime] {r m : ℕ} (a : grid_index_type (const_fin_fun r (m + 1))) :
    (weight (fun v : tree_node_tree_pullback_submodule (const_fin_fun r (m + 1)) => p ^ v.1.2) a : ℝ) = degree_2 p 1 a * (p : ℝ) ^ m := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp only [degree_2, Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, Finset.sum_mul, smul_eq_mul,
    nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow, monomial_weight, Pi.one_apply, one_mul, const_fin_fun]
  refine Finset.sum_congr rfl fun v _ => ?_
  field_simp
  ring

theorem low_degree_to_alg_closed_field : low_degree_to_alg_closed_weighted_degree_support_2 := by
  intro zero_set_of_polynomial_number_theoretic_transfer sigma_is_unit low p _ K _ _ _ r m N Q γ hN hp hQ hγ h_log_deriv_mem
  have hp0 : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  have v_le_bound_expr : (r * m).factorial * (N + 1) ^ (r * m) ≤ p := by
    refine le_of_lt (lt_of_le_of_lt ?_ hp)
    unfold bound_r_m_N
    have h1 : 1 ≤ (r * (m + 1) + 2) * N := Nat.one_le_iff_ne_zero.2 (by positivity)
    calc (r * m).factorial * (N + 1) ^ (r * m) = 1 * ((r * m).factorial * (N + 1) ^ (r * m)) :=
          (one_mul _).symm
      _ ≤ (r * (m + 1) + 2) * N * ((r * m).factorial * (N + 1) ^ (r * m)) :=
          Nat.mul_le_mul_right _ h1
      _ = _ := by ring
  have prime_le_pb : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 (N : ℕ) := mem_closed_sublevel_iff.2 fun a ha => (mem_valuation_set_iff_val_eq.1 hγ a ha).le.trans h_log_deriv_mem
  obtain ⟨ρ, R, hρ, r_nonneg, hRs, leading_coeff_in_ideal, h_eventually_bound⟩ :=
    zero_set_of_polynomial_number_theoretic_transfer p K r m Q N 1 (N + 1) hQ prime_le_pb Nat.one_pos hN (by rw [mul_one]) v_le_bound_expr
  set w : tree_node_tree_pullback_submodule (const_fin_fun r (m + 1)) → ℕ := fun v => p ^ v.1.2 with hw
  set c : ℕ := N * (r * m).factorial * (N + 1) ^ (r * m) * p ^ m with hc
  have h_choose_r : mv_poly_weight_bounded w R (c * ρ) := by
    intro a ha
    have h1 := mem_closed_sublevel_iff.1 h_eventually_bound a ha
    have h2 := weight_p_pow_formula p a
    have h3 : (weight w a : ℝ) ≤ ((c * ρ : ℕ) : ℝ) := by
      rw [h2, hc]
      push_cast at h1 ⊢
      nlinarith
    exact_mod_cast h3
  obtain ⟨G, h_min_spec, h_q_2, h_in_vanishing_ideal, h_poly_weight_bounded⟩ := sigma_is_unit p (tree_node_tree_pullback_submodule (const_fin_fun r (m + 1))) K w _ _ R ρ c hρ r_nonneg hRs leading_coeff_in_ideal h_choose_r
  have find_spec_prop : ∀ a ∈ G.support, degree_2 p 1 a ≤ bound_r_m_N r m N := by
    intro a ha
    have h1 : (weight w a : ℝ) ≤ (((Fintype.card (tree_node_tree_pullback_submodule (const_fin_fun r (m + 1))) + 2) * c : ℕ) : ℝ) :=
      Nat.cast_le.2 (h_poly_weight_bounded a ha)
    rw [weight_p_pow_formula p a, card_coordinate_setoid_eq_r_mul_n, hc] at h1
    unfold bound_r_m_N
    push_cast at h1 ⊢
    have h2 : degree_2 p 1 a * (p : ℝ) ^ m ≤
        ((r * (m + 1) + 2) * N * (r * m).factorial * (N + 1) ^ (r * m)) * (p : ℝ) ^ m := by
      linarith
    exact le_of_mul_le_mul_right h2 hp0
  obtain ⟨a₀, ha₀⟩ := MvPolynomial.support_nonempty.2 h_min_spec
  set G' := weighted_degree_support.comp p _ K (degree_2 p 1 a₀) G with hG'
  have hcoeff : ∀ a, G'.coeff a = if degree_2 p 1 a = degree_2 p 1 a₀ then G.coeff a else 0 := fun a => by
    rw [hG', weighted_degree_support.comp, coeff_weightedHomogeneousComponent]
    rfl
  have h_pow_nonneg : G' ≠ 0 := by
    intro h
    have h1 : G'.coeff a₀ = G.coeff a₀ := by simp [hcoeff]
    rw [h] at h1
    exact MvPolynomial.mem_support_iff.1 ha₀ (by simpa using h1.symm)
  have h_in_weight_submodule : G' ∈ weight_eq_submodule p _ K 1 (degree_2 p 1 a₀) := by
    refine mem_valuation_set_iff_val_eq.2 fun a ha => ?_
    have := MvPolynomial.mem_support_iff.1 ha
    rw [hcoeff] at this
    by_contra h
    exact this (by simp [h])
  have hsupp : G'.support ⊆ G.support := fun a ha => by
    have := MvPolynomial.mem_support_iff.1 ha
    rw [hcoeff] at this
    split_ifs at this
    · exact MvPolynomial.mem_support_iff.2 this
    · exact absurd rfl this
  have h_supported : G' ∈ supported K {v : tree_node_tree_pullback_submodule (const_fin_fun r (m + 1)) | v.1.2 = 0} := by
    rw [MvPolynomial.mem_supported] at h_q_2 ⊢
    intro v boolean_component_weight
    obtain ⟨d, hd, h_val_lt_one_4⟩ := (mem_vars_iff_mem_support v).1 boolean_component_weight
    exact h_q_2 ((mem_vars_iff_mem_support v).2 ⟨d, hsupp hd, h_val_lt_one_4⟩)
  have h_ideal_membership : G' ∈ ideal_from_degree_bound p ((2 * (r * m) + 1) * (1 : ℕ)) Q := by
    have h := weighted_degree_support.comp_mul_decomposition (δ := degree_2 p 1 a₀) hγ h_in_vanishing_ideal 1
    rw [mul_one] at h
    refine (Submodule.span_le (p := (ideal_from_degree_bound p _ Q).restrictScalars K)).2 ?_ h
    rintro _ ⟨I, hI, A, -, rfl⟩
    exact Ideal.mul_mem_right _ _ (weighted_degree_support.D_in hI Q)
  obtain ⟨I, h, δ, hI, hh, hhom, hδ, scaled_eval_bound⟩ := low p K r m G' (degree_2 p 1 a₀) h_pow_nonneg h_supported h_in_weight_submodule
  refine ⟨h, δ, hh, hhom, ?_, ?_⟩
  · exact_mod_cast hδ.trans (find_spec_prop a₀ ha₀)
  · rw [scaled_eval_bound]
    refine weighted_degree_support.monotone_in_c_weighted_homogeneous_derivative_embedding ?_ Q (weighted_degree_support.derivative_shifts_weighted_homogeneous h_ideal_membership I)
    push_cast
    linarith

end bounded_height_framework.weighted_degree_support

end

end

section

open MvPolynomial Finsupp
noncomputable section
namespace bounded_height_framework.weighted_degree_support
open entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions

section map_coeff_linear_weighted_degree_support
variable {σ K L : Type} [CommRing K] [CommRing L] [Algebra K L]

private def map_coeff_linear_weighted_degree_support (ℓ : L →ₗ[K] K) (F : MvPolynomial σ L) : MvPolynomial σ K :=
  ∑ a ∈ F.support, monomial a (ℓ (F.coeff a))

private theorem map_coeff_coeff (ℓ : L →ₗ[K] K) (F : MvPolynomial σ L) (b : σ →₀ ℕ) :
    (map_coeff_linear_weighted_degree_support ℓ F).coeff b = ℓ (F.coeff b) := by
  classical
  simp only [map_coeff_linear_weighted_degree_support, coeff_sum, coeff_monomial, Finset.sum_ite_eq', MvPolynomial.mem_support_iff]
  split_ifs with h
  · rfl
  · rw [not_not.1 h, map_zero]

private theorem map_coeff_add (ℓ : L →ₗ[K] K) (F G : MvPolynomial σ L) :
    map_coeff_linear_weighted_degree_support ℓ (F + G) = map_coeff_linear_weighted_degree_support ℓ F + map_coeff_linear_weighted_degree_support ℓ G := by
  ext b
  simp [map_coeff_coeff]

private theorem map_coeff_monomial (ℓ : L →ₗ[K] K) (a : σ →₀ ℕ) (c : L) :
    map_coeff_linear_weighted_degree_support ℓ (monomial a c) = monomial a (ℓ c) := by
  classical
  ext b
  rw [map_coeff_coeff, coeff_monomial, coeff_monomial]
  split_ifs
  · rfl
  · exact map_zero ℓ

private theorem linear_map_mul_commute (ℓ : L →ₗ[K] K) (F : MvPolynomial σ K) (G : MvPolynomial σ L) :
    map_coeff_linear_weighted_degree_support ℓ (map (algebraMap K L) F * G) = F * map_coeff_linear_weighted_degree_support ℓ G := by
  classical
  ext b
  rw [map_coeff_coeff, coeff_mul, coeff_mul, map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [coeff_map, map_coeff_coeff, ← Algebra.smul_def, map_smul, smul_eq_mul]

end map_coeff_linear_weighted_degree_support

variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K L : Type} [Field K] [Field L]
  [Algebra K L]

omit [Fact p.Prime] in
private theorem derivation_constant_zero (R : Type) [Field R] (c : R) : map_stab p dep R (C c) = C c := by
  rw [map_stab, aeval_C, algebraMap_eq]

omit [Fact p.Prime] in
private theorem derivation_coeff_zero_map_compat (l : ι) :
    map (algebraMap K L) ((teichm_ller_lift p dep K l).coeff 0) = (teichm_ller_lift p dep L l).coeff 0 := by
  simp only [teichm_ller_lift, WittVector.coeff_mk]
  split_ifs
  · exact map_X _ _
  · exact map_zero _

omit [Fact p.Prime] in
private theorem derivation_map_commute_weighted_degree_support (g : MvPolynomial ι K) :
    map (algebraMap K L) (map_stab p dep K g) = map_stab p dep L (map (algebraMap K L) g) := by
  induction g using MvPolynomial.induction_on with
  | C c => simp [map_stab, algebraMap_eq]
  | add f g hf hg => rw [map_add, map_add, hf, hg, map_add, map_add]
  | mul_X g l ih =>
    rw [map_mul, map_mul, ih, map_mul, map_X, map_mul]
    simp only [map_stab, aeval_X, map_pow, derivation_coeff_zero_map_compat]

omit [Fact p.Prime] in
private theorem eval_commutes_with_linear_map (ℓ : L →ₗ[K] K) (h : MvPolynomial ι L) :
    map_coeff_linear_weighted_degree_support ℓ (map_stab p dep L h) = map_stab p dep K (map_coeff_linear_weighted_degree_support ℓ h) := by
  induction h using MvPolynomial.induction_on' with
  | monomial a c =>
    have e : ∀ (R : Type) [CommRing R] (c : R), (monomial a c : MvPolynomial ι R) =
        C c * monomial a 1 :=
      fun R _ c => by rw [C_mul_monomial, mul_one]
    rw [map_coeff_monomial, e L c, e K (ℓ c), map_mul, map_mul, derivation_constant_zero, derivation_constant_zero]
    have h1 : (monomial a 1 : MvPolynomial ι L) = map (algebraMap K L) (monomial a 1) := by
      rw [map_monomial, (algebraMap K L).map_one]
    rw [h1, ← derivation_map_commute_weighted_degree_support, mul_comm, linear_map_mul_commute, ← monomial_zero', map_coeff_monomial,
        monomial_zero', mul_comm]
  | add f g hf hg => rw [map_add, map_coeff_add, hf, hg, map_coeff_add, map_add]

private theorem linear_map_preserves_level_set (ℓ : L →ₗ[K] K) {c : ℝ} {Q : computable_with_exp_bound K dep} {x : computable_with_exp_bound L dep}
    (hx : x ∈ ideal_from_degree_bound p c (map (algebraMap K L) Q)) : map_coeff_linear_weighted_degree_support ℓ x ∈ ideal_from_degree_bound p c Q := by
  suffices h : ∀ G : computable_with_exp_bound L dep, map_coeff_linear_weighted_degree_support ℓ (G * x) ∈ ideal_from_degree_bound p c Q by simpa using h 1
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨I, hI, rfl⟩ := hy
    intro G
    rw [hasse_derivative_map_commutes, mul_comm, linear_map_mul_commute]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨I, hI, rfl⟩)
  | zero =>
    intro G
    rw [mul_zero, show map_coeff_linear_weighted_degree_support ℓ (0 : computable_with_exp_bound L dep) = 0 by ext b; simp [map_coeff_coeff]]
    exact zero_mem _
  | add y z _ _ hy hz => intro G; rw [mul_add, map_coeff_add]; exact add_mem (hy G) (hz G)
  | smul a y _ ih => intro G; rw [smul_eq_mul, ← mul_assoc]; exact ih _

theorem alg_closed_implies_el_main : alg_closed_implies_el_weighted_degree_support := by
  intro hc p _ K _ _ r m N Q γ hN hb hQ hγ h_log_deriv_mem
  let L := AlgebraicClosure K
  have : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
  have hQ' : map (algebraMap K L) Q ≠ 0 := by
    rw [Ne, ← map_zero (map (algebraMap K L) : MvPolynomial _ K →+* _)]
    exact (map_injective _ (algebraMap K L).injective).ne hQ
  have hγ' : map (algebraMap K L) Q ∈ weight_eq_submodule p _ L 1 γ := by
    rw [weight_eq_submodule, mem_restrictSupport_iff, support_map_of_injective _ (algebraMap K L).injective]
    exact (mem_restrictSupport_iff K).1 hγ
  obtain ⟨h, δ, h0, hh, hδ, hmem⟩ := hc p L r m N _ γ hN hb hQ' hγ' h_log_deriv_mem
  obtain ⟨a, ha⟩ := ne_zero_iff.1 h0
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : Module.Dual K L, ℓ (h.coeff a) ≠ 0 := by
    by_contra hn
    push Not at hn
    exact ha ((Module.forall_dual_apply_eq_zero_iff K _).1 hn)
  refine ⟨map_coeff_linear_weighted_degree_support ℓ h, δ, fun e => hℓ ?_, fun d hd => hh fun e => hd ?_, hδ, ?_⟩
  · rw [← map_coeff_coeff, e]
    rfl
  · rw [map_coeff_coeff, e, map_zero]
  · rw [← eval_commutes_with_linear_map]
    exact linear_map_preserves_level_set ℓ hmem

end bounded_height_framework.weighted_degree_support

end

end

section

open MvPolynomial Finsupp entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions
noncomputable section
namespace bounded_height_framework.weighted_degree_support

theorem el_implies_main_conjecture : homogeneous_component_existence_implies_main_conjecture := by
  intro hE s m l hs hC p _ K _ _ _ r hr hp
  obtain ⟨P, hP0, hP⟩ := hC p K r hr
  obtain ⟨P₁, γ, h0, h1, hγ⟩ := exists_nonzero_in_gamma_set hP hP0
  have h_log_deriv_mem : γ ≤ ((2 * ((8 * (m + 1) ^ 2 : ℕ) * (l + s)) : ℕ) : ℝ) := by
    obtain ⟨a, ha⟩ := support_nonempty.2 h0
    have := mem_closed_sublevel_iff.1 (polynomial_degree_bound_graded_ideal_witt_constructions h1) a ha
    rw [mem_valuation_set_iff_val_eq.1 hγ a ha] at this
    push_cast at this ⊢
    exact this
  have hN : 1 ≤ 2 * ((8 * (m + 1) ^ 2 : ℕ) * (l + s)) := by
    have : 0 < 8 * (m + 1) ^ 2 := by positivity
    have : 1 ≤ l + s := by omega
    nlinarith
  obtain ⟨h, δ, height_bound_with_discriminant_height_and_lattice_definitions, hh, hδ, hI⟩ := hE p K 2 m _ P₁ γ hN hp h0 hγ h_log_deriv_mem
  refine ⟨h, δ, height_bound_with_discriminant_height_and_lattice_definitions, hh, hδ, ?_⟩
  refine Submodule.span_mono ?_ (filtration_membership_span_decomposition hγ (algebra_map_homogeneous_degree_bound (fun _ => Nat.succ_pos m) hh) hI)
  rintro _ ⟨I, hI, A, hA, rfl⟩
  refine ⟨_, ?_, A, hA, rfl⟩
  have := mem_derivative_graded_ideal_witt_constructions_3 h1 (I := I) (by
    push_cast at hI ⊢
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    nlinarith)
  simpa using this

end bounded_height_framework.weighted_degree_support

end

end

section

open MvPolynomial Finsupp
noncomputable section
namespace bounded_height_framework.weighted_degree_support

theorem cc_implies_final_weighted_degree_support_3 : cc_implies_final_weighted_degree_support_2 := by
  intro hc l
  have hpc : E.witt_approximation_core.nonzero_polynomial_existence (E.witt_approximation_core.combined_param + 2) (E.witt_approximation_core.four_power_bound_at_base l) l :=
    E.witt_approximation_core.approximation_transfer_3.matrix_witt_vector_bound_implies_polynomial_existence _ _ _ (E.witt_approximation_core.approximation_transfer_3.sum_bound_implies_matrix_bound_witt_vector_polynomial_bounds_3 2 3 _ _ _ (E.witt_approximation_core.approximation_transfer_3.universal_sum_bound_result 2 4 E.witt_approximation_core.base_parameter_b E.witt_approximation_core.geometric_decay_term_power_sum_bounds
      (by norm_num [E.witt_approximation_core.base_parameter_b]) (by norm_num [E.witt_approximation_core.base_parameter_b, E.witt_approximation_core.geometric_decay_term_power_sum_bounds]) l))
  refine hc (E.witt_approximation_core.combined_param + 2) (E.witt_approximation_core.four_power_bound_at_base l) l (Nat.succ_pos _) fun p _ K _ _ _ r hr => ?_
  exact hpc p K r _ hr (by nlinarith)

end bounded_height_framework.weighted_degree_support

end

end
