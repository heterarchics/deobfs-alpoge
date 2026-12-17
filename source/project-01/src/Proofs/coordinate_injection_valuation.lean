import Proofs.graded_support_derivations
import Proofs.graded_ideal_witt_constructions

open MvPolynomial Finsupp
noncomputable section
namespace bounded_height_framework_2.weighted_degree_support
open entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions

private theorem l_injective_map {d n : ℕ} (l : Fin d) : Function.Injective (lift_to_multivariate (n := n) l) := by
  rintro ⟨⟨i, j⟩, hj⟩ ⟨⟨i', j'⟩, hj'⟩ h
  have j_eq_j_prime : j = j' := congrArg (fun v : tree_node_tree_pullback_submodule (const_fin_fun d n) => v.1.2) h
  subst j_eq_j_prime
  have hii : i = i' := Subsingleton.elim _ _
  subst hii
  rfl

private theorem map_domain_component_extraction {d n : ℕ} (p : ℕ) (l l' : Fin d) (J : spanning_communicator_condition (const_fin_fun 1 n)) :
    iterated_power_tower_bounded_height_finiteness p (mapDomain (lift_to_multivariate l) J) l' = if l' = l then iterated_power_tower_bounded_height_finiteness p J 0 else 0 := by
  induction J using Finsupp.induction_linear with
  | zero => simp [iterated_power_tower_bounded_height_finiteness]
  | add J J' left_kernel_of_one_minus_eps hJ' =>
    rw [mapDomain_add]
    simp only [iterated_power_tower_bounded_height_finiteness, map_add] at left_kernel_of_one_minus_eps hJ' ⊢
    rw [left_kernel_of_one_minus_eps, hJ']
    split_ifs <;> simp
  | single v k =>
    rw [mapDomain_single, iterated_power_tower_bounded_height_finiteness, iterated_power_tower_bounded_height_finiteness, Finsupp.weight_single, Finsupp.weight_single]
    have ratio_le_sum_cross : v.1.1 = 0 := Subsingleton.elim _ _
    by_cases h : l' = l
    · simp [lift_to_multivariate, h, ratio_le_sum_cross]
    · simp [lift_to_multivariate, h, Ne.symm h]

private theorem valuation_zero_when_index_absent {d n : ℕ} (p : ℕ) (l : Fin d) (b : spanning_communicator_condition (const_fin_fun d n))
    (hb : ∀ v ∈ b.support, v.1.1 ≠ l) : iterated_power_tower_bounded_height_finiteness p b l = 0 := by
  rw [iterated_power_tower_bounded_height_finiteness, Finsupp.weight_apply, Finsupp.sum]
  exact Finset.sum_eq_zero fun v ratio_le_sum_cross => by simp [hb v ratio_le_sum_cross]

private theorem p_adic_valuation_sum_formula {d n : ℕ} (p : ℕ) [Fact p.Prime] (a : spanning_communicator_condition (const_fin_fun d n)) :
    degree_2 p 1 a = ∑ l, (iterated_power_tower_bounded_height_finiteness p a l : ℝ) * p / (p : ℝ) ^ n := by
  rw [weight_one_eval_formula]
  simp

theorem degree_induction_step_holds : degree_induction_step := by
  intro matrix_product_identity_with_ratios g₁ d n M p _ hB K _ _ _ θ Q hθ hQ h_intro_var_43
  by_contra h_log_height_nonneg_2
  have total_coeff_degree : ∀ (z : Fin d → ℤ) a, a ∈ (sqrt_eight_lambda_eta _ K (int_to_witt_vector p K z) Q).support → degree_2 p 1 a ≤ M * θ := by
    intro z a ha
    obtain ⟨q, hq, hle, -⟩ := teichmuller_support_bound ha
    refine le_trans ?_ (mem_closed_sublevel_iff.1 hQ q hq)
    rw [p_adic_valuation_sum_formula, p_adic_valuation_sum_formula]
    gcongr with l
    exact_mod_cast hle l
  have h_filtered_seq_add : ∀ (x y : spanning_communicator_condition (const_fin_fun d n)) l, iterated_power_tower_bounded_height_finiteness p (x + y) l = iterated_power_tower_bounded_height_finiteness p x l + iterated_power_tower_bounded_height_finiteness p y l := fun _ _ _ => map_add _ _ _
  have key : ∀ S : Finset (Fin d), ∃ z : Fin d → ℤ, (∀ i, 0 ≤ z i ∧ z i ≤ bound_d_n_M d n M) ∧
      (∀ i ∉ S, z i = 0) ∧ ∃ a ∈ (sqrt_eight_lambda_eta _ K (int_to_witt_vector p K z) Q).support,
        ∀ l ∈ S, (iterated_power_tower_bounded_height_finiteness p a l : ℝ) * p / (p : ℝ) ^ n ≤ θ / d := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      refine ⟨0, fun i => by simp, fun i _ => rfl, ?_⟩
      have h0 : int_to_witt_vector p K (0 : Fin d → ℤ) = 0 := funext fun l => by simp [int_to_witt_vector]
      rw [h0, one_zero_id, AlgHom.id_apply]
      obtain ⟨a, ha⟩ := (MvPolynomial.ne_zero_iff).1 h_log_height_nonneg_2
      exact ⟨a, MvPolynomial.mem_support_iff.2 ha, by simp⟩
    | insert l S hl ih =>
      obtain ⟨z, h_indexed_eq, norm_nonneg_z, a, ha, haS⟩ := ih
      have hd : (0 : ℝ) < d := by exact_mod_cast l.pos
      set P := sqrt_eight_lambda_eta _ K (int_to_witt_vector p K z) Q with hP
      set b : spanning_communicator_condition (const_fin_fun d n) := a.filter (fun v => v.1.1 ≠ l) with hb
      set I : spanning_communicator_condition (const_fin_fun 1 n) := a.comapDomain (lift_to_multivariate l) (l_injective_map l).injOn with hI
      have hbl : ∀ v ∈ b.support, v.1.1 ≠ l := fun v ratio_le_sum_cross => by
        rw [hb, Finsupp.support_filter] at ratio_le_sum_cross
        exact (Finset.mem_filter.1 ratio_le_sum_cross).2
      have hab : a = b + mapDomain (lift_to_multivariate l) I := by
        ext v
        by_cases ratio_le_sum_cross : v.1.1 = l
        · obtain ⟨w, rfl⟩ : v ∈ Set.range (lift_to_multivariate l) :=
            ⟨⟨(0, v.1.2), v.2⟩, Subtype.ext (Prod.ext ratio_le_sum_cross.symm rfl)⟩
          rw [Finsupp.add_apply, hb, Finsupp.filter_apply_neg (fun v : tree_node_tree_pullback_submodule (const_fin_fun d n) => v.1.1 ≠ l) a (not_not.2 ratio_le_sum_cross),
            zero_add, mapDomain_apply_of_injective (l_injective_map l), hI, comapDomain_apply]
        · rw [Finsupp.add_apply, hb, Finsupp.filter_apply_pos (fun v : tree_node_tree_pullback_submodule (const_fin_fun d n) => v.1.1 ≠ l) a ratio_le_sum_cross,
            mapDomain_of_notMem_range _ _ ?_, add_zero]
          rintro ⟨w, hw⟩
          exact ratio_le_sum_cross (congrArg (fun v : tree_node_tree_pullback_submodule (const_fin_fun d n) => v.1.1) hw).symm
      obtain ⟨c, hc, pred_trace⟩ := matrix_product_identity_with_ratios p K d n l b hbl
      have param_ineq_result : ∀ J : spanning_communicator_condition (const_fin_fun 1 n), iterated_power_tower_bounded_height_finiteness p (mapDomain (lift_to_multivariate l) J) l = iterated_power_tower_bounded_height_finiteness p J 0 := fun J => by
        rw [map_domain_component_extraction]
        simp
      have filtered_submodule_zero_2 : ∀ (J : spanning_communicator_condition (const_fin_fun 1 n)) (l' : Fin d), l' ≠ l → iterated_power_tower_bounded_height_finiteness p (mapDomain (lift_to_multivariate l) J) l' = 0 :=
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
          (f := fun l' => (iterated_power_tower_bounded_height_finiteness p (b + mapDomain (lift_to_multivariate l) J) l' : ℝ) * p / (p : ℝ) ^ n)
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
        rw [e, trdeg_extension_additivity, ← hP, MvPolynomial.mem_support_iff, ← hc]
        exact MvPolynomial.mem_support_iff.1 left_kernel_of_one_minus_eps
      · rw [h_filtered_seq_add]
        rcases Finset.mem_insert.1 hl' with h | h
        · rw [h, valuation_zero_when_index_absent p l b hbl, zero_add, param_ineq_result]
          rw [p_adic_valuation_sum_formula, Fin.sum_univ_one] at h_right
          exact h_right
        · have kernel_nonzero : l' ≠ l := fun e => hl (e ▸ h)
          have e := congrArg (fun x => iterated_power_tower_bounded_height_finiteness p x l') hab
          simp only [h_filtered_seq_add, filtered_submodule_zero_2 _ l' kernel_nonzero, add_zero] at e
          rw [filtered_submodule_zero_2 _ l' kernel_nonzero, add_zero, ← e]
          exact haS l' h
  obtain ⟨z, h_indexed_eq, -, a, ha, haS⟩ := key Finset.univ
  have h2 : θ < degree_2 p 1 a := mem_open_superlevel_iff.1 (h_intro_var_43 z h_indexed_eq) a ha
  rw [p_adic_valuation_sum_formula] at h2
  have h3 : ∑ l, (iterated_power_tower_bounded_height_finiteness p a l : ℝ) * p / (p : ℝ) ^ n ≤ ∑ _l : Fin d, θ / d :=
    Finset.sum_le_sum fun l _ => haS l (Finset.mem_univ l)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h3
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp at h3
    linarith
  · rw [mul_div_cancel₀ _ (by positivity)] at h3
    linarith

end bounded_height_framework_2.weighted_degree_support
