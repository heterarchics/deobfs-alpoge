import Proofs.support_weight_truncation

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.E.diophantine_approximation_main_4
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

section generic_matrix_determinant_polynomials_and_computability
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]

private theorem membership_monotone_in_upper_bound {Q : computable_with_exp_bound K dep} {γ γ' : ℝ} (h : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 γ) (hγ : γ ≤ γ') :
    Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 γ' :=
  mem_closed_sublevel_iff.2 fun a ha => (mem_closed_sublevel_iff.1 h a ha).trans hγ

private theorem one_in_valuation_ring : (1 : computable_with_exp_bound K dep) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 0 := by
  simpa using pow_mem_valuation_set_graded_ideal_witt_constructions_2 (p := p) (ω := 1) (γ := 0) (Q := (0 : computable_with_exp_bound K dep)) (zero_mem _) 0

private theorem power_decomposition_st_t_c_v {S T C V : computable_with_exp_bound K dep} (hS : S ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 1) (hT : T ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 1)
    (hC : C ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 1) (hV : V ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 1) :
    ∀ a G : ℕ, ∃ α β : computable_with_exp_bound K dep, α ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 (2 * ((a : ℝ) + G)) ∧ β ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 (2 * ((a : ℝ) + G)) ∧
      (S * T + C * V) ^ (a + G) = T ^ a * α + V ^ G * β := by
  have hST : S * T ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 2 := membership_monotone_in_upper_bound (mul_mem_valuation_set_graded_ideal_witt_constructions_2 hS hT) (by norm_num)
  have h_exists_8 : C * V ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 2 := membership_monotone_in_upper_bound (mul_mem_valuation_set_graded_ideal_witt_constructions_2 hC hV) (by norm_num)
  have hx : S * T + C * V ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 2 := Submodule.add_mem _ hST h_exists_8
  intro a
  induction a with
  | zero =>
    intro G
    refine ⟨(S * T + C * V) ^ G, 0, membership_monotone_in_upper_bound (pow_mem_valuation_set_graded_ideal_witt_constructions_2 hx G) (by push_cast; linarith), zero_mem _, by simp⟩
  | succ a iha =>
    intro G
    induction G with
    | zero =>
      refine ⟨0, (S * T + C * V) ^ (a + 1), zero_mem _,
        membership_monotone_in_upper_bound (pow_mem_valuation_set_graded_ideal_witt_constructions_2 hx (a + 1)) (by push_cast; linarith), by simp⟩
    | succ G h_decomposition_5 =>
      obtain ⟨α₁, β₁, hα₁, hβ₁, e₁⟩ := iha (G + 1)
      obtain ⟨α₂, β₂, hα₂, h_remaining_14, e₂⟩ := h_decomposition_5
      refine ⟨S * α₁ + C * V * α₂, S * T * β₁ + C * β₂, ?_, ?_, ?_⟩
      · refine Submodule.add_mem _ (membership_monotone_in_upper_bound (mul_mem_valuation_set_graded_ideal_witt_constructions_2 hS hα₁) ?_) (membership_monotone_in_upper_bound (mul_mem_valuation_set_graded_ideal_witt_constructions_2 h_exists_8 hα₂) ?_) <;>
          push_cast <;> linarith
      · refine Submodule.add_mem _ (membership_monotone_in_upper_bound (mul_mem_valuation_set_graded_ideal_witt_constructions_2 hST hβ₁) ?_) (membership_monotone_in_upper_bound (mul_mem_valuation_set_graded_ideal_witt_constructions_2 hC h_remaining_14) ?_) <;>
          push_cast <;> linarith
      · have h₁ : a + (G + 1) = a + G + 1 := by omega
        have h₂ : a + 1 + G = a + G + 1 := by omega
        have h₃ : a + 1 + (G + 1) = a + G + 1 + 1 := by omega
        rw [h₁] at e₁
        rw [h₂] at e₂
        rw [h₃]
        linear_combination (S * T) * e₁ + (C * V) * e₂

private theorem one_plus_b_power_factorization {B : computable_with_exp_bound K dep} (hB : B ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 2) (N : ℕ) :
    ∃ γ : computable_with_exp_bound K dep, γ ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 (2 * (N : ℝ)) ∧ (1 + B) ^ N = 1 + B * γ := by
  have h1B : 1 + B ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 2 :=
    Submodule.add_mem _ (membership_monotone_in_upper_bound one_in_valuation_ring (by norm_num)) hB
  induction N with
  | zero => exact ⟨0, zero_mem _, by simp⟩
  | succ N ih =>
    obtain ⟨γ, hγ, e⟩ := ih
    refine ⟨γ + (1 + B) ^ N, Submodule.add_mem _ (membership_monotone_in_upper_bound hγ (by push_cast; linarith))
      (membership_monotone_in_upper_bound (pow_mem_valuation_set_graded_ideal_witt_constructions_2 h1B N) (by push_cast; linarith)), ?_⟩
    linear_combination e

private theorem unit_ball_decomposition_with_remainder {S T C V B : computable_with_exp_bound K dep} (hS : S ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 1) (hT : T ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 1)
    (hC : C ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 1) (hV : V ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 1) (hB : B = S * T + C * V - 1) (a G : ℕ) :
    ∃ α β γ : computable_with_exp_bound K dep, α ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 (2 * ((a : ℝ) + G)) ∧ β ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 (2 * ((a : ℝ) + G)) ∧
      γ ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 (2 * ((a : ℝ) + G)) ∧ 1 = T ^ a * α + V ^ G * β + B * γ := by
  have hx : S * T + C * V ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 2 :=
    Submodule.add_mem _ (membership_monotone_in_upper_bound (mul_mem_valuation_set_graded_ideal_witt_constructions_2 hS hT) (by norm_num)) (membership_monotone_in_upper_bound (mul_mem_valuation_set_graded_ideal_witt_constructions_2 hC hV) (by norm_num))
  have hB' : B ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 2 := by
    rw [hB]
    exact Submodule.sub_mem _ hx (membership_monotone_in_upper_bound one_in_valuation_ring (by norm_num))
  obtain ⟨α, β, hα, hβ, e₁⟩ := power_decomposition_st_t_c_v hS hT hC hV a G
  obtain ⟨γ, hγ, e₂⟩ := one_plus_b_power_factorization hB' (a + G)
  refine ⟨α, β, -γ, hα, hβ, Submodule.neg_mem _ (membership_monotone_in_upper_bound hγ (by push_cast; linarith)), ?_⟩
  have e₃ : S * T + C * V = 1 + B := by rw [hB]; ring
  rw [e₃] at e₁
  linear_combination e₁ - e₂

private theorem x_pow_k_in_weight_one_submodule (v : tree_node_tree_pullback_submodule dep) (k : ℕ) (hk : (k : ℝ) * monomial_weight p v ≤ 1) :
    (X v ^ k : computable_with_exp_bound K dep) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 1 := by
  classical
  refine mem_closed_sublevel_iff.2 fun a ha => ?_
  rw [X_pow_eq_monomial] at ha
  rw [Finset.mem_singleton.1 (support_monomial_subset ha)]
  unfold dual_vector_sum_formula
  rw [Finsupp.weight_single, nsmul_eq_mul]
  simpa using hk

end generic_matrix_determinant_polynomials_and_computability

section place
variable {ι φ : Type} {s n : ℕ} (p : ℕ) [Fact p.Prime] (K : Type) [Field K]

private theorem coeff_zero_of_constant_polynomial (hn : 0 < n) (l : index_type_v1 ι φ s) :
    (teichm_ller_lift p (fun _ : index_type_v1 ι φ s => n) K l).coeff 0 = X (⟨(l, 0), hn⟩ : tree_node_tree_pullback_submodule fun _ : index_type_v1 ι φ s => n) := by
  simp only [teichm_ller_lift, WittVector.coeff_mk]
  exact dif_pos hn

private theorem x_pow_p_pow_n_minus_one_in_weight_one_submodule (hn : 0 < n) (l : index_type_v1 ι φ s) :
    (X (⟨(l, 0), hn⟩ : tree_node_tree_pullback_submodule fun _ : index_type_v1 ι φ s => n) ^ p ^ (n - 1) : computable_with_exp_bound K fun _ : index_type_v1 ι φ s => n) ∈
      weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : index_type_v1 ι φ s => n) K 1 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  refine x_pow_k_in_weight_one_submodule _ _ (le_of_eq ?_)
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  show ((p ^ (m + 1 - 1) : ℕ) : ℝ) * ((p : ℝ) ^ (0 + 1) / (p : ℝ) ^ (m + 1)) = 1
  rw [Nat.add_sub_cancel, zero_add, pow_one, pow_succ]
  push_cast
  field_simp

end place

theorem second_main_existence_of_decomposition : existence_of_coefficient_decomposition_witt_vector_weight_filtration := by
  intro ι κ φ _ _ _ n s k hn τ ρ u p _ j f a G
  haveI : CharP (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)).injective p
  haveI : CharP (computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : index_type_v1 ι φ s => n) p :=
    charP_of_injective_algebraMap (MvPolynomial.C_injective _ (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) p
  haveI : ExpChar (computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : index_type_v1 ι φ s => n) p := ExpChar.prime (Fact.out : p.Prime)
  let x : index_type_v1 ι φ s → computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : index_type_v1 ι φ s => n :=
    fun l => X (⟨(l, 0), hn⟩ : tree_node_tree_pullback_submodule fun _ : index_type_v1 ι φ s => n)
  have scaled_eval_bound : map_stab p _ (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X (nonzero_label j f 0)) = x (nonzero_label j f 0) ^ p ^ (n - 1) := by
    rw [map_stab, aeval_X, coeff_zero_of_constant_polynomial p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) hn]
    rfl
  have h_var_power : variable_power_element p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n hn = x zero_label ^ p ^ (n - 1) := rfl
  have h_preservation : system_polynomials_witt_vector_weight_filtration (s := s) n k τ ρ u (Sum.inr ((j, f), 1)) =
      X (nonzero_label j f 2) * X zero_label + X (nonzero_label j f 3) * X (nonzero_label j f 0) - 1 := rfl
  have hcoeff : (combined_aeval_witt (s := s) p n k τ ρ u (Sum.inr ((j, f), 1))).coeff 0 =
      x (nonzero_label j f 2) * x zero_label + x (nonzero_label j f 3) * x (nonzero_label j f 0) - 1 := by
    have e : (combined_aeval_witt (s := s) p n k τ ρ u (Sum.inr ((j, f), 1))).coeff 0 =
        WittVector.constantCoeff (aeval (teichm_ller_lift p (fun _ : index_type_v1 ι φ s => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))
          (X (nonzero_label j f 2) * X zero_label + X (nonzero_label j f 3) * X (nonzero_label j f 0) - 1 : MvPolynomial (index_type_v1 ι φ s) ℤ)) := by
      rw [combined_aeval_witt, h_preservation]
      rfl
    rw [e]
    simp only [map_sub, map_add, map_mul, map_one, aeval_X]
    have hc : ∀ l, WittVector.constantCoeff (teichm_ller_lift p (fun _ : index_type_v1 ι φ s => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) l) = x l :=
      fun l => coeff_zero_of_constant_polynomial p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) hn l
    rw [hc, hc, hc, hc]
  have hB : ((combined_aeval_witt (s := s) p n k τ ρ u (Sum.inr ((j, f), 1))).coeff 0) ^ p ^ (n - 1) =
      x (nonzero_label j f 2) ^ p ^ (n - 1) * variable_power_element p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n hn +
        x (nonzero_label j f 3) ^ p ^ (n - 1) * map_stab p _ (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X (nonzero_label j f 0)) - 1 := by
    rw [hcoeff, scaled_eval_bound, h_var_power, sub_pow_char_pow, add_pow_char_pow, mul_pow, mul_pow, one_pow]
  have hx : ∀ l, x l ^ p ^ (n - 1) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : index_type_v1 ι φ s => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 1 :=
    fun l => x_pow_p_pow_n_minus_one_in_weight_one_submodule p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) hn l
  have hT : variable_power_element p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n hn ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : index_type_v1 ι φ s => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 1 := hx zero_label
  have hV : map_stab p _ (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X (nonzero_label j f 0)) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : index_type_v1 ι φ s => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 1 := by
    rw [scaled_eval_bound]
    exact hx _
  exact unit_ball_decomposition_with_remainder (hx _) hT (hx _) hV hB a G

end bounded_height_framework.E.diophantine_approximation_main_4
