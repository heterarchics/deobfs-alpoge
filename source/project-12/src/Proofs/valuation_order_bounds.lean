import Proofs.valuation_cross_product

noncomputable section
namespace bounded_height_framework.valuation_derivation_core
open Classical bounded_height_framework.derivation_valuation_complex bounded_height_framework.valuation_derivation_framework

theorem mul_le_mul_left_cancel_valuation_derivation_core {a b c : Γ} (ha : a ≠ 0) (h : a * b ≤ a * c) : b ≤ c := by
  have := mul_le_mul_of_nonneg_left h (zero_le : (0 : Γ) ≤ a⁻¹)
  rwa [inv_mul_cancel_left₀ ha, inv_mul_cancel_left₀ ha] at this

theorem mul_lt_mul_left_of_pos_valuation_derivation_core {a b c : Γ} (ha : a ≠ 0) (h : b < c) : a * b < a * c :=
  mul_lt_mul_of_pos_left h (zero_lt_iff.2 ha)

theorem mul_le_mul_left_2 {a b c : Γ} (h : b ≤ c) : a * b ≤ a * c := mul_le_mul_of_nonneg_left h (zero_le : (0 : Γ) ≤ a)

section
variable {F : Type} [Field F] (v : Valuation F Γ)

theorem max_of_four_vals (c : Fin 4 → F) : norm_sup v c = max (max (v (c 0)) (v (c 1))) (max (v (c 2)) (v (c 3))) := by
  apply le_antisymm
  · obtain ⟨i, hi⟩ := max_valuation_attained_valuation_derivation_core_3 v c
    rw [← hi]
    fin_cases i <;> simp
  · exact max_le (max_le (each_entry_le_max_valuation v c 0) (each_entry_le_max_valuation v c 1)) (max_le (each_entry_le_max_valuation v c 2) (each_entry_le_max_valuation v c 3))

theorem valuation_sum_lower_bound_x {x y : F} {T : Γ} (h : T ≤ v (x + y)) (hy : v y < T) : T ≤ v x := by
  rcases le_max_iff.1 (h.trans (v.map_add x y)) with h1 | h1
  · exact h1
  · exact absurd h1 (not_le.2 hy)

end


section
variable {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (v : Valuation F Γ) (δ : F → F)

theorem valuation_sum_lower_bound_y {x y : F} {T : Γ} (h : T ≤ v (x + y)) (hx : v x < T) : T ≤ v y := by
  rw [add_comm] at h; exact valuation_sum_lower_bound_x v h hx

theorem mul_lt_mul_left_cancel_strict {a b c : Γ} (h : a * b < a * c) : b < c :=
  not_le.1 fun h' => absurd h (not_lt.2 (mul_le_mul_left_2 h'))

theorem valuation_of_difference_key_inequality [CharZero F] {c : Fin 4 → F} (kernel_nonzero_3 : ∀ i, c i ≠ 0) (e : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8)
    (alg_hom_result : ∀ i j, i ≠ j → pairwise_wronskian D c i j ≠ 0) (hR : valuation_family_main_theorem.def_valuation_family_main_theorem_9 D v δ c) {i j : Fin 4} (hi : i = 0 ∨ i = 1)
    (hj : j = 2 ∨ j = 3) (hmi : v (c i) = max (v (c 0)) (v (c 1))) (h_m_le_j : v (c j) = max (v (c 2)) (v (c 3))) :
    v (pairwise_wronskian D c i j) = max_valuation_of_d D v c := by
  set E := max_valuation_of_d D v c with h_e_def
  set N := norm_sup v c with card_def_x
  have boolean_component_weight : ∀ k, v (c k) ≠ 0 := fun k => (Valuation.ne_zero_iff v).2 (kernel_nonzero_3 k)
  have hle := each_entry_le_max_valuation v c
  have hN : N ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 (boolean_component_weight 0)) (hle 0))
  have valuation_bound_submodule_2 : (0 : Γ) < N := zero_lt_iff.2 hN
  have hE : E ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 ((Valuation.ne_zero_iff v).2 (alg_hom_result 0 1 (by decide))))
    (d_valuation_bounded_by_max D v c 0 1))
  have h_comap_is_maximal : N = max (max (v (c 0)) (v (c 1))) (max (v (c 2)) (v (c 3))) := max_of_four_vals v c
  have e2 : c 2 ^ 8 - c 3 ^ 8 = c 0 ^ 8 - c 1 ^ 8 := by linear_combination -e
  have U : (∀ l, v (c l) * v (pairwise_wronskian D c 0 1) < v (c i) * E) ∧ v (c i) * v (pairwise_wronskian D c 2 3) < v (c j) * E ∧
      v (pairwise_wronskian D c 0 1) < E ∧ v (pairwise_wronskian D c 2 3) < E := by
    unfold valuation_family_main_theorem.def_valuation_family_main_theorem_9 at hR
    split_ifs at hR with hem
    · have h_max_eq_sup : max (v (c 0)) (v (c 1)) < N := (div_lt_one₀ valuation_bound_submodule_2).1 (by simpa [valuation_family_main_theorem.term_qmmesj] using hem)
      have h_pow_le_6 : max (v (c 2)) (v (c 3)) = N := by
        rw [h_comap_is_maximal] at h_max_eq_sup ⊢
        rcases max_choice (max (v (c 0)) (v (c 1))) (max (v (c 2)) (v (c 3))) with h | h
        · rw [h] at h_max_eq_sup; exact absurd h_max_eq_sup (lt_irrefl _)
        · rw [h]
      have hbe : v (c 2 ^ 8 - c 3 ^ 8) < N ^ 8 := by
        rw [e2]
        refine lt_of_le_of_lt (v.map_sub _ _) (max_lt ?_ ?_) <;> rw [map_pow] <;>
          exact pow_lt_pow_left₀ (lt_of_le_of_lt (by simp) h_max_eq_sup) zero_le (by norm_num)
      obtain ⟨p2, two_pow_le_ack_three⟩ := equal_valuations_from_eighth_power_diff v hN h_pow_le_6 hbe
      have hp := hR.1
      simp only [valuation_family_main_theorem.def_valuation_family_main_theorem_6, valuation_family_main_theorem.term_qmmesj, pair_sup, ← h_e_def, ← card_def_x] at hp
      have hp' : v (pairwise_wronskian D c 0 1) < max (v (c 0)) (v (c 1)) / N * E := by
        have := (div_lt_iff₀ (pow_pos valuation_bound_submodule_2 2)).1 hp
        rw [mul_assoc, div_mul_cancel₀ _ (pow_ne_zero 2 hN)] at this
        exact this
      have mem_adjoin_inverse_eval : N * (max (v (c 0)) (v (c 1)) / N * E) = max (v (c 0)) (v (c 1)) * E := by
        rw [div_eq_mul_inv]
        calc N * (max (v (c 0)) (v (c 1)) * N⁻¹ * E) = (N * N⁻¹) * (max (v (c 0)) (v (c 1)) * E) := by ac_rfl
          _ = _ := by rw [mul_inv_cancel₀ hN, one_mul]
      have h_int_rat_pair : v (pairwise_wronskian D c 0 1) < E := lt_of_lt_of_le hp'
        (mul_le_of_le_one_left zero_le ((div_le_one₀ valuation_bound_submodule_2).2 h_max_eq_sup.le))
      have h23 : N ^ 7 * v (pairwise_wronskian D c 2 3) ≤ max (v (c 0)) (v (c 1)) ^ 7 * E := by
        have hq := congrArg v (valuation_power_identity_valuation_derivation_core D c e)
        rw [map_mul, map_pow, p2] at hq
        rw [hq]
        refine (v.map_sub _ _).trans (max_le ?_ ?_) <;> rw [map_mul, map_pow] <;>
          exact mul_le_mul' (pow_le_pow_left₀ zero_le (by simp) 7) (d_valuation_bounded_by_max D v c _ _)
      have z_sub_x_ne_zero : max (v (c 0)) (v (c 1)) ^ 8 * E < N ^ 8 * E :=
        mul_lt_mul_of_pos_right (pow_lt_pow_left₀ h_max_eq_sup zero_le (by norm_num)) (zero_lt_iff.2 hE)
      refine ⟨fun l => ?_, ?_, h_int_rat_pair, ?_⟩
      · rw [hmi]
        calc v (c l) * v (pairwise_wronskian D c 0 1) ≤ N * v (pairwise_wronskian D c 0 1) := mul_le_mul_of_nonneg_right (hle l) zero_le
          _ < N * (max (v (c 0)) (v (c 1)) / N * E) := mul_lt_mul_left_of_pos_valuation_derivation_core hN hp'
          _ = _ := mem_adjoin_inverse_eval
      · rw [hmi, h_m_le_j, h_pow_le_6]
        apply mul_lt_mul_left_cancel_strict (a := N ^ 7)
        calc N ^ 7 * (max (v (c 0)) (v (c 1)) * v (pairwise_wronskian D c 2 3))
            = max (v (c 0)) (v (c 1)) * (N ^ 7 * v (pairwise_wronskian D c 2 3)) := mul_left_comm _ _ _
          _ ≤ max (v (c 0)) (v (c 1)) * (max (v (c 0)) (v (c 1)) ^ 7 * E) := mul_le_mul_left_2 h23
          _ = max (v (c 0)) (v (c 1)) ^ 8 * E := by rw [← mul_assoc, ← pow_succ']
          _ < N ^ 8 * E := z_sub_x_ne_zero
          _ = N ^ 7 * (N * E) := by rw [pow_succ, mul_assoc]
      · apply mul_lt_mul_left_cancel_strict (a := N ^ 7)
        calc N ^ 7 * v (pairwise_wronskian D c 2 3) ≤ max (v (c 0)) (v (c 1)) ^ 7 * E := h23
          _ < N ^ 7 * E := mul_lt_mul_of_pos_right (pow_lt_pow_left₀ h_max_eq_sup zero_le (by norm_num))
              (zero_lt_iff.2 hE)
    · obtain ⟨hac, hnb, hnn, -⟩ := hR
      have m_zero_one_eq_zero : max (v (c 0)) (v (c 1)) = N := le_antisymm (max_le (hle 0) (hle 1))
        ((one_le_div₀ valuation_bound_submodule_2).1 (not_lt.1 (by simpa [valuation_family_main_theorem.term_qmmesj] using hem)))
      have hA := max_valuation_invariant_under_perm v c
      have max_kronecker_eq_norm : max (v (c 2)) (v (c 3)) = N := by
        have := hac
        simp only [valuation_family_main_theorem.term_qmmesj, hA] at this
        have h' := (div_eq_one_iff_eq hN).1 this
        simpa [swap_last_two] using h'
      have hbe : v (c 0 ^ 8 - c 1 ^ 8) < N ^ 8 := by
        simp only [valuation_family_main_theorem.term_ajacic, valuation_family_main_theorem.diff_eighth_powers] at hnb
        exact (div_lt_one₀ (pow_pos valuation_bound_submodule_2 8)).1 hnb
      obtain ⟨p0, p1⟩ := equal_valuations_from_eighth_power_diff v hN m_zero_one_eq_zero hbe
      obtain ⟨p2, two_pow_le_ack_three⟩ := equal_valuations_from_eighth_power_diff v hN max_kronecker_eq_norm (by rw [e2]; exact hbe)
      simp only [cross_pair_norm, pair_sup, ← h_e_def, ← card_def_x] at hnn
      have hlt := (div_lt_div_iff_of_pos_right (pow_pos valuation_bound_submodule_2 2)).1 hnn
      have h_quadratic_identity : v (pairwise_wronskian D c 0 1) < E := lt_of_le_of_lt (le_max_left _ _) hlt
      have h_power_ineq : v (pairwise_wronskian D c 2 3) < E := lt_of_le_of_lt (le_max_right _ _) hlt
      have hci : v (c i) = N := by rw [hmi, m_zero_one_eq_zero]
      have hcj : v (c j) = N := by rw [h_m_le_j, max_kronecker_eq_norm]
      have cubic_diophantine_bound_for_helper_fn : ∀ l, v (c l) = N := fun l => by fin_cases l <;> assumption
      refine ⟨fun l => ?_, ?_, h_quadratic_identity, h_power_ineq⟩
      · rw [cubic_diophantine_bound_for_helper_fn l, hci]; exact mul_lt_mul_left_of_pos_valuation_derivation_core hN h_quadratic_identity
      · rw [hci, hcj]; exact mul_lt_mul_left_of_pos_valuation_derivation_core hN h_power_ineq
  obtain ⟨independent_set_extension_defect_element, derivation_integrality, h_quadratic_identity, h_power_ineq⟩ := U
  have fourier_parity : ∀ k l, v (pairwise_wronskian D c k l) ≤ E := fun k l => d_valuation_bounded_by_max D v c k l
  have hki : ∀ k, (k = 0 ∨ k = 1) → v (c k) ≤ v (c i) := fun k hk => by
    rw [hmi]; rcases hk with rfl | rfl; exacts [le_max_left _ _, le_max_right _ _]
  have hlj : ∀ l, (l = 2 ∨ l = 3) → v (c l) ≤ v (c j) := fun l hl => by
    rw [h_m_le_j]; rcases hl with rfl | rfl; exacts [le_max_left _ _, le_max_right _ _]
  have S1 : ∀ k l, (k = 0 ∨ k = 1) → v (pairwise_wronskian D c k l) = E → v (pairwise_wronskian D c i l) = E := by
    intro k l hk exists_compatible_beta
    by_cases hki' : k = i
    · rw [← hki']; exact exists_compatible_beta
    have hp : v (pairwise_wronskian D c k i) = v (pairwise_wronskian D c 0 1) := by
      rcases hk with rfl | rfl <;> rcases hi with rfl | rfl
      · exact absurd rfl hki'
      · rfl
      · exact valuation_symmetry_valuation_derivation_core D v c 1 0
      · exact absurd rfl hki'
    have h1 : v (c i) * E ≤ v (c k * pairwise_wronskian D c i l + c l * pairwise_wronskian D c k i) := by
      rw [← cross_product_identity_valuation_derivation_core D c k l i, map_mul, exists_compatible_beta]
    have h2 : v (c l * pairwise_wronskian D c k i) < v (c i) * E := by rw [map_mul, hp]; exact independent_set_extension_defect_element l
    have h3 := valuation_sum_lower_bound_x v h1 h2
    rw [map_mul] at h3
    have h4 : v (c i) * E ≤ v (c i) * v (pairwise_wronskian D c i l) :=
      h3.trans (mul_le_mul_of_nonneg_right (hki k hk) zero_le)
    exact le_antisymm (fourier_parity _ _) (mul_le_mul_left_cancel_valuation_derivation_core (boolean_component_weight i) h4)
  have kth_power_subalgebra_galois_action : ∀ l, (l = 2 ∨ l = 3) → v (pairwise_wronskian D c i l) = E → v (pairwise_wronskian D c i j) = E := by
    intro l hl zero_set_degree_bound_degree_bounds_and_linear_dependence
    by_cases h_l_eq_j : l = j
    · rw [← h_l_eq_j]; exact zero_set_degree_bound_degree_bounds_and_linear_dependence
    have hp : v (pairwise_wronskian D c j l) = v (pairwise_wronskian D c 2 3) := by
      rcases hl with rfl | rfl <;> rcases hj with rfl | rfl
      · exact absurd rfl h_l_eq_j
      · exact valuation_symmetry_valuation_derivation_core D v c 3 2
      · rfl
      · exact absurd rfl h_l_eq_j
    have h1 : v (c j) * E ≤ v (c i * pairwise_wronskian D c j l + c l * pairwise_wronskian D c i j) := by
      rw [← cross_product_identity_valuation_derivation_core D c i l j, map_mul, zero_set_degree_bound_degree_bounds_and_linear_dependence]
    have h2 : v (c i * pairwise_wronskian D c j l) < v (c j) * E := by rw [map_mul, hp]; exact derivation_integrality
    have h3 := valuation_sum_lower_bound_y v h1 h2
    rw [map_mul] at h3
    have h4 : v (c j) * E ≤ v (c j) * v (pairwise_wronskian D c i j) :=
      h3.trans (mul_le_mul_of_nonneg_right (hlj l hl) zero_le)
    exact le_antisymm (fourier_parity _ _) (mul_le_mul_left_cancel_valuation_derivation_core (boolean_component_weight j) h4)
  have key : ∀ k l, (k = 0 ∨ k = 1) → (l = 2 ∨ l = 3) → v (pairwise_wronskian D c k l) = E → v (pairwise_wronskian D c i j) = E :=
    fun k l hk hl h => kth_power_subalgebra_galois_action l hl (S1 k l hk h)
  have hdiag : ∀ k, v (pairwise_wronskian D c k k) = 0 := fun k => by simp [pairwise_wronskian]
  obtain ⟨k, l, exists_compatible_beta⟩ := max_valuation_attained_valuation_derivation_core_2 D v c
  have tk_plus_one_le : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by fin_cases k <;> simp
  have log_4_le_3 : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by fin_cases l <;> simp
  rcases tk_plus_one_le with rfl | rfl | rfl | rfl <;> rcases log_4_le_3 with rfl | rfl | rfl | rfl
  all_goals first
    | exact absurd (exists_compatible_beta.symm.trans (hdiag _)) hE
    | exact key _ _ (by decide) (by decide) exists_compatible_beta
    | exact key _ _ (by decide) (by decide) ((valuation_symmetry_valuation_derivation_core D v c _ _).symm.trans exists_compatible_beta)
    | exact absurd exists_compatible_beta (ne_of_lt h_quadratic_identity)
    | exact absurd exists_compatible_beta (ne_of_lt h_power_ineq)
    | exact absurd ((valuation_symmetry_valuation_derivation_core D v c _ _).symm.trans exists_compatible_beta) (ne_of_lt h_quadratic_identity)
    | exact absurd ((valuation_symmetry_valuation_derivation_core D v c _ _).symm.trans exists_compatible_beta) (ne_of_lt h_power_ineq)

end
end bounded_height_framework.valuation_derivation_core
