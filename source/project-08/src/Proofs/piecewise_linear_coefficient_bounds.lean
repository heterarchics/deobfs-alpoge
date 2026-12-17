module
public import Proofs.monjoe_height_bound

@[expose] public section

namespace valuation_height_bounds_4

open PowerSeries

private def piecewise_linear_weight_valuation_height_bounds_5 (N : ℕ) (e : ℤ) : ℤ :=
  if e ≤ 0 then 100 * e else if e ≤ (N : ℤ) - 2 then 100 * e - 50 else 100 * e - 100

private lemma piecewise_linear_weight_monotone (N : ℕ) {a b : ℤ} (h : a ≤ b) :
    piecewise_linear_weight_valuation_height_bounds_5 N a ≤ piecewise_linear_weight_valuation_height_bounds_5 N b := by
  unfold piecewise_linear_weight_valuation_height_bounds_5; split_ifs <;> omega

private lemma piecewise_linear_weight_subadditive (N : ℕ) (a b : ℤ) :
    piecewise_linear_weight_valuation_height_bounds_5 N a + piecewise_linear_weight_valuation_height_bounds_5 N b ≤ piecewise_linear_weight_valuation_height_bounds_5 N (a + b) := by
  unfold piecewise_linear_weight_valuation_height_bounds_5; split_ifs <;> omega

private def coefficient_bound_predicate (H N M : ℕ) (d c : ℤ) (A : (Polynomial ℚ)⟦X⟧) : Prop :=
  ∀ n ≤ M, h_height_condition H (piecewise_linear_weight_valuation_height_bounds_5 N ((n : ℤ) - d) + c) (coeff n A)

private noncomputable def predicated_of_integer (k : ℤ) : (Polynomial ℚ)⟦X⟧ :=
  C (Polynomial.C (k : ℚ))

section property_transfer_structure

variable {H N M : ℕ} (hW : height_condition_axioms) (hH : 2 ≤ H)
include hW hH

private lemma coefficient_bound_predicate.mono {d d' c c' : ℤ} {A : (Polynomial ℚ)⟦X⟧}
    (h : coefficient_bound_predicate H N M d c A) (hd : d' ≤ d) (hc : c ≤ c') :
    coefficient_bound_predicate H N M d' c' A := by
  obtain ⟨hmono, -⟩ := hW H hH
  intro n hn
  refine hmono _ _ _ ?_ (h n hn)
  have := piecewise_linear_weight_monotone N (show (n : ℤ) - d ≤ n - d' by omega)
  omega

private lemma coefficient_bound_predicate.mul (hM : M + 1 ≤ H) {d d' c c' : ℤ}
    {A B : (Polynomial ℚ)⟦X⟧} (hA : coefficient_bound_predicate H N M d c A)
    (hB : coefficient_bound_predicate H N M d' c' B) :
    coefficient_bound_predicate H N M (d + d') (c + c' + 1) (A * B) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, h_admissible_representability, -⟩ := hW H hH
  intro k hk
  have := h_admissible_representability A B (fun i => piecewise_linear_weight_valuation_height_bounds_5 N ((i : ℤ) - d) + c)
    (fun j => piecewise_linear_weight_valuation_height_bounds_5 N ((j : ℤ) - d') + c')
    (fun k => piecewise_linear_weight_valuation_height_bounds_5 N ((k : ℤ) - (d + d')) + (c + c')) M hM hA hB
    (fun i j _ => by
      have e : (((i + j : ℕ) : ℤ) - (d + d')) = ((i : ℤ) - d) + ((j : ℤ) - d') := by
        push_cast; ring
      simp only [e]
      have := piecewise_linear_weight_subadditive N ((i : ℤ) - d) ((j : ℤ) - d')
      omega) k hk
  simpa only [add_assoc] using this

private lemma coefficient_bound_predicate.add {dA d_a_param combined_param tower_height_base : ℤ} (d c : ℤ) {A B : (Polynomial ℚ)⟦X⟧}
    (hA : coefficient_bound_predicate H N M dA combined_param A) (hB : coefficient_bound_predicate H N M d_a_param tower_height_base B)
    (h_val_nonneg : d ≤ dA) (d_le_b : d ≤ d_a_param) (hermitian_matrix_eq : combined_param ≤ c) (h_nonvanishing_2 : tower_height_base ≤ c) :
    coefficient_bound_predicate H N M d (c + 1) (A + B) := by
  have hA' := hA.mono hW hH h_val_nonneg hermitian_matrix_eq
  have hB' := hB.mono hW hH d_le_b h_nonvanishing_2
  obtain ⟨-, -, -, -, -, bound_add_diophantine_approximation_bounds_7, -⟩ := hW H hH
  intro n hn
  rw [map_add, ← add_assoc]
  exact bound_add_diophantine_approximation_bounds_7 _ _ _ (hA' n hn) (hB' n hn)

private lemma coefficient_bound_predicate.sub_2 {dA d_a_param combined_param tower_height_base : ℤ} (d c : ℤ) {A B : (Polynomial ℚ)⟦X⟧}
    (hA : coefficient_bound_predicate H N M dA combined_param A) (hB : coefficient_bound_predicate H N M d_a_param tower_height_base B)
    (h_val_nonneg : d ≤ dA) (d_le_b : d ≤ d_a_param) (hermitian_matrix_eq : combined_param ≤ c) (h_nonvanishing_2 : tower_height_base ≤ c) :
    coefficient_bound_predicate H N M d (c + 1) (A - B) := by
  have hA' := hA.mono hW hH h_val_nonneg hermitian_matrix_eq
  have hB' := hB.mono hW hH d_le_b h_nonvanishing_2
  obtain ⟨-, -, -, -, -, bound_add_diophantine_approximation_bounds_7, hneg, -⟩ := hW H hH
  intro n hn
  rw [map_sub, sub_eq_add_neg, ← add_assoc]
  exact bound_add_diophantine_approximation_bounds_7 _ _ _ (hA' n hn) (hneg _ _ (hB' n hn))

private lemma coefficient_bound_predicate.predicated_of_integer {k : ℤ} (hk : k.natAbs ≤ H) :
    coefficient_bound_predicate H N M 0 1 (predicated_of_integer k) := by
  obtain ⟨-, house_zero_eq_zero_house_function_and_theta_polynomials, -, hconst, -⟩ := hW H hH
  intro n hn
  rw [valuation_height_bounds_4.predicated_of_integer, coeff_C]
  split_ifs with h
  · subst h
    simpa [piecewise_linear_weight_valuation_height_bounds_5] using hconst k hk
  · exact house_zero_eq_zero_house_function_and_theta_polynomials _

private lemma coefficient_bound_predicate.X : coefficient_bound_predicate H N M 1 1 (X : (Polynomial ℚ)⟦X⟧) := by
  obtain ⟨-, house_zero_eq_zero_house_function_and_theta_polynomials, -, hconst, -⟩ := hW H hH
  intro n hn
  rw [coeff_X]
  split_ifs with h
  · subst h
    simpa [piecewise_linear_weight_valuation_height_bounds_5] using hconst 1 (by omega)
  · exact house_zero_eq_zero_house_function_and_theta_polynomials _

private lemma coefficient_bound_predicate.predicated_derivative {d c : ℤ} {A : (Polynomial ℚ)⟦X⟧}
    (hA : coefficient_bound_predicate H N M d c A) (boolean_component_weight : ∀ n, N ≤ n → coeff n A = 0) (hNM : N ≤ M)
    (nat_le_mul_height : N ≤ H) :
    coefficient_bound_predicate H N M (d - 1) (c + 1) (derivative A) := by
  obtain ⟨-, house_zero_eq_zero_house_function_and_theta_polynomials, -, -, -, -, -, h_mul_le_mul_card, -⟩ := hW H hH
  intro n hn
  rw [coeff_derivative]
  by_cases h : N ≤ n + 1
  · rw [boolean_component_weight _ h, zero_mul]
    exact house_zero_eq_zero_house_function_and_theta_polynomials _
  · have hb := h_mul_le_mul_card _ ((n + 1 : ℕ) : ℤ) _ (by rw [Int.natAbs_natCast]; omega)
      (hA (n + 1) (by omega))
    have e : (((n + 1 : ℕ) : ℤ) - d) = ((n : ℤ) - (d - 1)) := by push_cast; ring
    rw [e] at hb
    rw [← add_assoc]
    convert hb using 1
    rw [mul_comm]
    congr 1
    simp

end property_transfer_structure

private lemma derivative_preserves_vanishing_above_N {N : ℕ} {A : (Polynomial ℚ)⟦X⟧}
    (boolean_component_weight : ∀ n, N ≤ n → coeff n A = 0) : ∀ n, N ≤ n → coeff n (derivative A) = 0 := by
  intro n hn
  rw [coeff_derivative, boolean_component_weight (n + 1) (by omega), zero_mul]

private lemma expansion_formula_valuation_height_bounds_5 (j₀ a b g : ℤ)
    (hj : (j₀ = 0 ∧ a = -1728 ∧ b = -1968 ∧ g = 1536) ∨
      (j₀ = 1728 ∧ a = 1728 ∧ b = 1488 ∧ g = 1296)) (ψ : (Polynomial ℚ)⟦X⟧) :
    monjoe_power_series_expression (j₀ : Polynomial ℚ) ψ =
      (predicated_of_integer 2 * (derivative ψ * derivative (derivative (derivative ψ))) -
          predicated_of_integer 3 * (derivative (derivative ψ) * derivative (derivative ψ))) *
          ((X * (predicated_of_integer a + X)) * (X * (predicated_of_integer a + X))) *
          ((ψ * (predicated_of_integer a + ψ)) * (ψ * (predicated_of_integer a + ψ))) +
        derivative ψ * derivative ψ * (derivative ψ * derivative ψ) *
          (predicated_of_integer 1728 * predicated_of_integer g + predicated_of_integer b * ψ + ψ * ψ) *
          ((X * (predicated_of_integer a + X)) * (X * (predicated_of_integer a + X))) -
        derivative ψ * derivative ψ *
          (predicated_of_integer 1728 * predicated_of_integer g + predicated_of_integer b * X + X * X) *
          ((ψ * (predicated_of_integer a + ψ)) * (ψ * (predicated_of_integer a + ψ))) := by
  rcases hj with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
    simp only [monjoe_power_series_expression, predicated_of_integer] <;> push_cast <;>
    simp only [map_ofNat, map_neg, map_zero, zero_add] <;> ring

theorem height_implies_monjoe_bound_instance : height_implies_monjoe_bound := by
  intro hW H N j₀ φ hj hN hH nat_le_mul_height h0 h1 hk
  have h_coeff_vanishes_3 : 2 ≤ H := by omega
  obtain ⟨hmono, house_zero_eq_zero_house_function_and_theta_polynomials, h_witness_36, -⟩ := hW H h_coeff_vanishes_3
  set ψ : (Polynomial ℚ)⟦X⟧ := (trunc N φ : (Polynomial ℚ)⟦X⟧) with h_cod_restrict
  have boolean_component_weight : ∀ n, N ≤ n → coeff n ψ = 0 := by
    intro n hn
    rw [h_cod_restrict, Polynomial.coeff_coe, coeff_trunc]
    split_ifs with h
    · omega
    · rfl
  have hψ : coefficient_bound_predicate H N (N + 1) 1 0 ψ := by
    intro n hn
    rw [h_cod_restrict, Polynomial.coeff_coe, coeff_trunc]
    split_ifs with hnN
    · rcases (show n = 0 ∨ n = 1 ∨ 2 ≤ n by omega) with rfl | rfl | h2
      · rw [coeff_zero_eq_constantCoeff_apply, h0]
        exact house_zero_eq_zero_house_function_and_theta_polynomials _
      · rw [h1]
        simpa [piecewise_linear_weight_valuation_height_bounds_5] using h_witness_36
      · have := hk n h2 hnN
        convert this using 2
        unfold piecewise_linear_weight_valuation_height_bounds_5
        split_ifs <;> omega
    · exact house_zero_eq_zero_house_function_and_theta_polynomials _
  have hM : N + 1 + 1 ≤ H := by omega
  have hNM : N ≤ N + 1 := by omega
  have h_support_comap : N ≤ H := by omega
  have h_deriv_ext_alg_closed := hψ.predicated_derivative hW h_coeff_vanishes_3 boolean_component_weight hNM h_support_comap
  have hv1 := derivative_preserves_vanishing_above_N boolean_component_weight
  have h_derivation_kernel := h_deriv_ext_alg_closed.predicated_derivative hW h_coeff_vanishes_3 hv1 hNM h_support_comap
  have term_ispfaj := h_derivation_kernel.predicated_derivative hW h_coeff_vanishes_3 (derivative_preserves_vanishing_above_N hv1) hNM h_support_comap
  obtain ⟨a, b, g, witness_exists⟩ : ∃ a b g : ℤ,
      (j₀ = 0 ∧ a = -1728 ∧ b = -1968 ∧ g = 1536) ∨
        (j₀ = 1728 ∧ a = 1728 ∧ b = 1488 ∧ g = 1296) := by
    rcases hj with rfl | rfl
    · exact ⟨_, _, _, Or.inl ⟨rfl, rfl, rfl, rfl⟩⟩
    · exact ⟨_, _, _, Or.inr ⟨rfl, rfl, rfl, rfl⟩⟩
  have ha : a.natAbs ≤ H := by
    rcases witness_exists with ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ <;> norm_num <;> omega
  have hb : b.natAbs ≤ H := by
    rcases witness_exists with ⟨-, -, rfl, -⟩ | ⟨-, -, rfl, -⟩ <;> norm_num <;> omega
  have hg : g.natAbs ≤ H := by
    rcases witness_exists with ⟨-, -, -, rfl⟩ | ⟨-, -, -, rfl⟩ <;> norm_num <;> omega
  have hXs : coefficient_bound_predicate H N (N + 1) 1 1 X := coefficient_bound_predicate.X hW h_coeff_vanishes_3
  have hA : coefficient_bound_predicate H N (N + 1) 0 1 (predicated_of_integer a) := coefficient_bound_predicate.predicated_of_integer hW h_coeff_vanishes_3 ha
  have hB : coefficient_bound_predicate H N (N + 1) 0 1 (predicated_of_integer b) := coefficient_bound_predicate.predicated_of_integer hW h_coeff_vanishes_3 hb
  have hG : coefficient_bound_predicate H N (N + 1) 0 1 (predicated_of_integer g) := coefficient_bound_predicate.predicated_of_integer hW h_coeff_vanishes_3 hg
  have h_1728_ne_zero : coefficient_bound_predicate H N (N + 1) 0 1 (predicated_of_integer 1728) :=
    coefficient_bound_predicate.predicated_of_integer hW h_coeff_vanishes_3 (by norm_num; omega)
  have h2 : coefficient_bound_predicate H N (N + 1) 0 1 (predicated_of_integer 2) :=
    coefficient_bound_predicate.predicated_of_integer hW h_coeff_vanishes_3 (by norm_num; omega)
  have h3 : coefficient_bound_predicate H N (N + 1) 0 1 (predicated_of_integer 3) :=
    coefficient_bound_predicate.predicated_of_integer hW h_coeff_vanishes_3 (by norm_num; omega)
  have hD := coefficient_bound_predicate.sub_2 hW h_coeff_vanishes_3 (-2) 7
    (h2.mul hW h_coeff_vanishes_3 hM (h_deriv_ext_alg_closed.mul hW h_coeff_vanishes_3 hM term_ispfaj))
    (h3.mul hW h_coeff_vanishes_3 hM (h_derivation_kernel.mul hW h_coeff_vanishes_3 hM h_derivation_kernel)) (by omega) (by omega) (by omega) (by omega)
  have gauss_theta_witness := hXs.mul hW h_coeff_vanishes_3 hM
    (coefficient_bound_predicate.add hW h_coeff_vanishes_3 0 1 hA hXs (by omega) (by omega) (by omega) (by omega))
  have h_diag := hψ.mul hW h_coeff_vanishes_3 hM
    (coefficient_bound_predicate.add hW h_coeff_vanishes_3 0 1 hA hψ (by omega) (by omega) (by omega) (by omega))
  have h_mul := gauss_theta_witness.mul hW h_coeff_vanishes_3 hM gauss_theta_witness
  have mul_height_bound := h_diag.mul hW h_coeff_vanishes_3 hM h_diag
  have analytic_approx := (hD.mul hW h_coeff_vanishes_3 hM h_mul).mul hW h_coeff_vanishes_3 hM mul_height_bound
  have h_continuous_on_2 := h_1728_ne_zero.mul hW h_coeff_vanishes_3 hM hG
  have q_in_witt_ideal := coefficient_bound_predicate.add hW h_coeff_vanishes_3 0 4
    (coefficient_bound_predicate.add hW h_coeff_vanishes_3 0 3 h_continuous_on_2 (hB.mul hW h_coeff_vanishes_3 hM hψ)
      (by omega) (by omega) (by omega) (by omega))
    (hψ.mul hW h_coeff_vanishes_3 hM hψ) (by omega) (by omega) (by omega) (by omega)
  have hQx := coefficient_bound_predicate.add hW h_coeff_vanishes_3 0 4
    (coefficient_bound_predicate.add hW h_coeff_vanishes_3 0 3 h_continuous_on_2 (hB.mul hW h_coeff_vanishes_3 hM hXs)
      (by omega) (by omega) (by omega) (by omega))
    (hXs.mul hW h_coeff_vanishes_3 hM hXs) (by omega) (by omega) (by omega) (by omega)
  have hd_one_one := h_deriv_ext_alg_closed.mul hW h_coeff_vanishes_3 hM h_deriv_ext_alg_closed
  have iterated_tower_bounds_2 := ((hd_one_one.mul hW h_coeff_vanishes_3 hM hd_one_one).mul hW h_coeff_vanishes_3 hM q_in_witt_ideal).mul hW h_coeff_vanishes_3 hM h_mul
  have implies_chain_step := (hd_one_one.mul hW h_coeff_vanishes_3 hM hQx).mul hW h_coeff_vanishes_3 hM mul_height_bound
  have cubic_diophantine_bound_for_helper_fn := coefficient_bound_predicate.sub_2 hW h_coeff_vanishes_3 2 27
    (coefficient_bound_predicate.add hW h_coeff_vanishes_3 2 26 analytic_approx iterated_tower_bounds_2 (by omega) (by omega) (by omega) (by omega))
    implies_chain_step (by omega) (by omega) (by omega) (by omega)
  rw [expansion_formula_valuation_height_bounds_5 j₀ a b g witness_exists ψ]
  refine hmono _ _ _ ?_ (cubic_diophantine_bound_for_helper_fn (N + 1) le_rfl)
  unfold piecewise_linear_weight_valuation_height_bounds_5
  split_ifs <;> omega

end valuation_height_bounds_4
