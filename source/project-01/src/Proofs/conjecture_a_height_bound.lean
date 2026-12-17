import Proofs.logheight_quotient_bound

noncomputable section
namespace bounded_height_framework_2.additive_point_functor
open diophantine_approximation_height_bounds NumberField Height MvPolynomial Module bounded_height_framework_2.V bounded_height_framework_2.V.primcodable_structure bounded_height_framework_2.algebraic_number_theory_minkowski
  bounded_height_framework_2.algebraic_number_theory_minkowski.approximation_teichmuller
open bounded_height_framework_2.additive_point_functor.polynomial_height_and_nat_abs_sum
open Fintype (card)

private theorem rational_inequality_bound_height_bound_conjectures_and_lattice_reduction {S U d : ℝ} {g : ℕ} (hS : 0 ≤ S) (hd : 0 ≤ d)
    (hU : U ≤ g * (g * S + g * d)) :
    1 / (((g + 1) ^ 3 : ℕ) + 1 : ℝ) * (S + U) ≤ 1 / (g + 1) * S + d := by
  push_cast
  set c : ℝ := (g : ℝ)
  have hc : 0 ≤ c := Nat.cast_nonneg g
  have hc1 : (0 : ℝ) < c + 1 := by linarith
  set T := S / (c + 1)
  have hT : 0 ≤ T := div_nonneg hS hc1.le
  have hST : S = T * (c + 1) := by simp only [T]; field_simp
  rw [one_div_mul_eq_div, div_le_iff₀ (by positivity), one_div_mul_eq_div]
  change S + U ≤ (T + d) * ((c + 1) ^ 3 + 1)
  rw [hST] at hU ⊢
  nlinarith [mul_nonneg hT hc, mul_nonneg (mul_nonneg hT hc) hc, mul_nonneg hc hc,
    mul_nonneg (mul_nonneg hc hc) hc, mul_nonneg hd hc, mul_nonneg (mul_nonneg hd hc) hc,
    mul_nonneg (mul_nonneg (mul_nonneg hd hc) hc) hc]

private theorem monotone_height_bound_conjectures_and_lattice_reduction (hL : degree_function_properties) (B : ℕ) (F : Type) [Field F] [NumberField F]
:
    auxiliary_bound_gaussian_theta_transformations B F + 1 ≤ auxiliary_bound_gaussian_theta_transformations (B + 1) F := by
  obtain ⟨-, h⟩ := hL F
  obtain ⟨h1, hB, hmono⟩ := h B
  obtain ⟨-, hB', -⟩ := h (B + 1)
  have hm := hmono (B + 1) (Nat.le_succ B)
  rw [hB, hB']
  push_cast
  nlinarith [(Nat.cast_nonneg B : (0 : ℝ) ≤ B)]

theorem conjecture_A_instance : conjecture_A := by
  intro hL E hF g σ ν κ _ _ _ _ _ ρ p q hcard hρ hpq F _ _ x v u v' hT hu hv'
  classical
  set n := (g + 1) ^ 3 with n_def
  clear_value n
  have hgn : g + 1 ≤ n := by
    rw [n_def]
    exact Nat.le_self_pow (by norm_num) _
  have hn : n ≤ 2 ^ 2 ^ n :=
    (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_right two_pos (Nat.lt_two_pow_self).le)
  have h_antidiag_card_bound : card (σ ⊕ (ν ⊕ κ)) ≤ n := by
    simp only [Fintype.card_sum] at hcard ⊢
    omega
  have h_one_le_rho : ∀ i, bounded_height_number_field_conditions (2 ^ 2 ^ n) (eliminate_kappa_vars ρ p q i) := by
    rintro (i | k)
    · exact poly_degree_monotone_algebraic_independence_bounding (Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos (by omega)))
        (height_rename_height_degree_bounds_2 sum_map_id_inl_injective (hρ i))
    · exact poly_degree_monotone_algebraic_independence_bounding (hgn.trans hn) (height_mul_X_sub
        (height_rename_height_degree_bounds_2 sum_map_id_inl_injective (hpq k).1) (height_rename_height_degree_bounds_2 sum_map_id_inl_injective (hpq k).2) _)
  rcases hF n σ (ν ⊕ κ) (eliminate_kappa_vars ρ p q) h_antidiag_card_bound h_one_le_rho F (embedding_difference_extension x u) _
    (elimination_preserves_jacobian_condition hT hu hv') with ⟨H, hH, hb, hz⟩ | hI
  · subst n_def
    exact .inl ⟨H, hH, poly_degree_monotone_algebraic_independence_bounding (Nat.le_succ _) hb, hz⟩
  refine .inr fun a b ha hb => (hI (fun w s => .inr (.inr (a w s)))
    (fun w s => .inr (.inr (b w s))) ha hb).trans ?_
  have hsum : ∑ l, logHeight₁ (embedding_difference_extension x u l) =
      ∑ l, logHeight₁ (x l) + ∑ k, logHeight₁ (u k) := by
    simp only [Fintype.sum_sum_type, embedding_difference_extension, Sum.elim_inl, Sum.elim_inr, Function.comp_apply]
    ring
  set S := ∑ l, logHeight₁ (x l)
  set d : ℝ := (finrank ℚ F : ℝ) with d_finrank
  have hd : 0 ≤ d := Nat.cast_nonneg _
  have hS : 0 ≤ S := Finset.sum_nonneg fun l _ => zero_le_logHeight₁ (x l)
  have h_log_two_nonneg : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hk : ∀ k, logHeight₁ (u k) ≤ g * S + g * d := by
    intro k
    have h := quotient_logheight_bound x (hpq k).1 (hpq k).2 (hu k).1 (hu k).2
    have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg g
    have h2 : d * (g * Real.log 2) ≤ g * d := by nlinarith [mul_le_mul_of_nonneg_left h_log_two_nonneg hg]
    linarith
  have hU : ∑ k, logHeight₁ (u k) ≤ g * (g * S + g * d) := by
    refine (Finset.sum_le_sum fun k _ => hk k).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
    have : (card κ : ℝ) ≤ g := by
      simp only [Fintype.card_sum] at hcard
      exact_mod_cast (by omega : card κ ≤ g)
    exact mul_le_mul_of_nonneg_right this (by positivity)
  rw [hsum]
  have key := rational_inequality_bound_height_bound_conjectures_and_lattice_reduction hS hd hU
  have h_log_height_bound_5 := mul_le_mul_of_nonneg_left (monotone_height_bound_conjectures_and_lattice_reduction hL (E n) F) hd
  subst n_def
  push_cast at key h_log_height_bound_5 ⊢
  linarith

end bounded_height_framework_2.additive_point_functor
