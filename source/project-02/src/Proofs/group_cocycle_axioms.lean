import Proofs.cocycle_artin_hasse

open Filter

namespace bounded_height_framework.height_bound_conjectures_2.group_cocycle_and_valuation_axioms
open bounded_height_framework.height_bound_conjectures_2.Order

section Orientation

variable {Γ : Type} [Group Γ] {W : Γ → ℤ} {δ : Γ}

private lemma diag_zero_group_cocycle_and_valuation_axioms (hW : weight_axioms W δ) (g : Γ) : group_weight_difference W g g = 0 := by
  have h1 := hW.inv 1
  simp only [inv_one] at h1
  simp only [group_weight_difference, inv_mul_cancel]
  omega

private lemma one_left_zero (hW : weight_axioms W δ) (g : Γ) : group_weight_difference W 1 g = 0 := by
  have h1 := hW.inv 1
  simp only [inv_one] at h1
  simp only [group_weight_difference, inv_one, one_mul]
  omega

private lemma one_right_zero (hW : weight_axioms W δ) (g : Γ) : group_weight_difference W g 1 = 0 := by
  have h1 := hW.inv 1
  have h2 := hW.inv g
  simp only [inv_one] at h1
  simp only [group_weight_difference, mul_one]
  omega

private lemma cocycle_antisymmetry_cocycle_weight_difference_3 (hW : weight_axioms W δ) (g h : Γ) : group_weight_difference W h g = -group_weight_difference W g h := by
  have h1 := hW.inv (g⁻¹ * h)
  simp only [mul_inv_rev, inv_inv] at h1
  simp only [group_weight_difference]
  omega

private lemma valuation_trivial_transitivity (hW : weight_axioms W δ) {a b c : Γ} (hab : group_weight_difference W a b = 1)
    (hbc : group_weight_difference W b c = 1) : group_weight_difference W a c = 1 := by
  have ha : a ≠ 1 := by rintro rfl; rw [one_left_zero hW] at hab; omega
  have hc : c ≠ 1 := by rintro rfl; rw [one_right_zero hW] at hbc; omega
  have hab' : a ≠ b := by rintro rfl; rw [diag_zero_group_cocycle_and_valuation_axioms hW] at hab; omega
  have hbc' : b ≠ c := by rintro rfl; rw [diag_zero_group_cocycle_and_valuation_axioms hW] at hbc; omega
  have e : (a⁻¹ * b)⁻¹ * (a⁻¹ * c) = b⁻¹ * c := by group
  have key : group_weight_difference W a c = group_weight_difference W a b + group_weight_difference W b c - group_weight_difference W (a⁻¹ * b) (a⁻¹ * c) := by
    simp only [group_weight_difference, e]
    ring
  by_cases hac : a = c
  · subst hac
    rw [diag_zero_group_cocycle_and_valuation_axioms hW, inv_mul_cancel, one_right_zero hW] at key
    omega
  · have hne1 : a⁻¹ * b ≠ 1 := fun h => hab' (inv_mul_eq_one.mp h)
    have hne2 : a⁻¹ * c ≠ 1 := fun h => hac (inv_mul_eq_one.mp h)
    have h_valid_configuration : a⁻¹ * b ≠ a⁻¹ * c := fun h => hbc' (mul_left_cancel h)
    rcases hW.unit a c ha hc hac with h | h
    · exact h
    · rcases hW.unit _ _ hne1 hne2 h_valid_configuration with h' | h' <;> omega

end Orientation

private lemma mem_cocycle_weight_difference_2 {d : ℕ} (S : Finset (Fin d)) : involution_of_finset S ∈ sub_2 S := by
  unfold involution_of_finset product_eval sub_2
  apply Subgroup.list_prod_mem
  intro x hx
  simp only [List.mem_map, List.mem_filter, decide_eq_true_eq] at hx
  obtain ⟨i, ⟨-, hi⟩, rfl⟩ := hx
  exact Subgroup.subset_closure ⟨i, hi, rfl⟩

theorem instance_group_cocycle_and_valuation_axioms : prop_chain_to_o := by
  intro h_deriv_bound_7 h_result_9 hchain d V _ _ ε S v h hS hoff r r' hr h_offset_bound
  have hW := h_deriv_bound_7 d
  obtain ⟨-, moller_column_decomposition, h_moller_decomp, -, hmul⟩ := h_result_9 d V ε v
  have imag_lower_bound := mem_cocycle_weight_difference_2 S
  obtain ⟨-, hch⟩ := hchain d V ε S v
  obtain ⟨hnc, -, h_tau_eq, homogeneous_form_eval_diophantine_approximation_main_2, -⟩ := hch h hS hoff
  have hD : ∀ g, minimal_poly_product ε v (involution_of_finset S ^ r * g) = minimal_poly_product ε v (involution_of_finset S ^ r) * minimal_poly_product ε v g := by
    intro g
    rw [(hmul _).1 g |>.2, h_offset_bound]
  have h_perm_cost_zero : ∀ k : ℕ, transport_vertex ε v (involution_of_finset S ^ (r * k)) = v := by
    intro k
    induction k with
    | zero => simpa using moller_column_decomposition
    | succ k ih => rw [Nat.mul_succ, pow_add, ((hmul _).1 _).1, ih, h_offset_bound]
  have hS' : involution_of_finset S ^ r * h ∈ sub_2 S := mul_mem (pow_mem imag_lower_bound r) hS
  have h_y_bound_2 : twisted_all_steps_in_complement ε S v (involution_of_finset S ^ r * h) := by
    intro n heq
    have e : involution_of_finset S ^ n = involution_of_finset S ^ r * involution_of_finset S ^ (n - r) := by
      rw [← zpow_natCast, ← zpow_add]
      congr 1
      ring
    rw [e, hD, hD] at heq
    exact hoff (n - r) (mul_left_cancel heq)
  obtain ⟨-, -, -, -, pred_trace⟩ := hch _ hS' h_y_bound_2
  have hx0 : minimal_poly_product ε v h ≠ 1 := by
    have := hoff 0
    rwa [zpow_zero, h_moller_decomp] at this
  have hx1 : minimal_poly_product ε v (involution_of_finset S ^ r * h) ≠ 1 := by
    have := h_y_bound_2 0
    rwa [zpow_zero, h_moller_decomp] at this
  have h_x_nonzero : minimal_poly_product ε v (involution_of_finset S ^ r * h) ≠ minimal_poly_product ε v h := by
    intro heq
    rw [hD] at heq
    exact hnc ⟨r, hr, by simpa using heq⟩
  have step : ∀ k : ℕ, group_weight_difference involution_weight (minimal_poly_product ε v (involution_of_finset S ^ (r * k) * h))
      (minimal_poly_product ε v (involution_of_finset S ^ (r * (k + 1)) * h)) = group_weight_difference involution_weight (minimal_poly_product ε v h) (minimal_poly_product ε v (involution_of_finset S ^ r * h)) := by
    intro k
    have := pred_trace h hS hoff ((r * k : ℕ) : ℤ) v (by rw [zpow_natCast]; exact h_perm_cost_zero k)
    rwa [zpow_natCast, ← mul_assoc, ← pow_add, ← Nat.mul_succ] at this
  have weight_diff_eq_one : group_weight_difference involution_weight (minimal_poly_product ε v (involution_of_finset S ^ r * h)) (minimal_poly_product ε v h) = 1 := by
    rcases hW.unit _ _ hx1 hx0 h_x_nonzero with h1 | h1
    · exact h1
    · exfalso
      have hlt : group_weight_difference involution_weight (minimal_poly_product ε v h) (minimal_poly_product ε v (involution_of_finset S ^ r * h)) = 1 := by
        rw [cocycle_antisymmetry_cocycle_weight_difference_3 hW] at h1; omega
      have cubic_diophantine_bound_for_helper_fn : ∀ k : ℕ, group_weight_difference involution_weight (minimal_poly_product ε v h) (minimal_poly_product ε v (involution_of_finset S ^ (r * (k + 1)) * h)) = 1 := by
        intro k
        induction k with
        | zero => simpa using hlt
        | succ k ih => exact valuation_trivial_transitivity hW ih ((step (k + 1)).trans hlt)
      obtain ⟨N, hN⟩ := eventually_atTop.mp (homogeneous_form_eval_diophantine_approximation_main_2 h)
      have h2 := hN (r * (N + 1)) (by nlinarith)
      have h3 := cubic_diophantine_bound_for_helper_fn N
      rw [cocycle_antisymmetry_cocycle_weight_difference_3 hW] at h2
      omega
  intro heq
  rcases Nat.eq_zero_or_pos r' with rfl | hr'
  · rw [pow_zero, mul_one] at heq
    rw [heq, diag_zero_group_cocycle_and_valuation_axioms hW] at weight_diff_eq_one
    omega
  · have h2 := (h_tau_eq r' hr').2
    rw [← heq, cocycle_antisymmetry_cocycle_weight_difference_3 hW] at h2
    omega

end bounded_height_framework.height_bound_conjectures_2.group_cocycle_and_valuation_axioms
