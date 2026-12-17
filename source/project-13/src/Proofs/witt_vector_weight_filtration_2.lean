import Proofs.witt_vector_frobenius_4

section

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.E.diophantine_approximation_main_5
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

section lift_poly_with_tau_coefficients
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]

private theorem poly_weight_monotone {Q : computable_with_exp_bound K dep} {γ γ' : ℝ} (h : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 γ) (hγ : γ ≤ γ') :
    Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 γ' :=
  mem_closed_sublevel_iff.2 fun a ha => (mem_closed_sublevel_iff.1 h a ha).trans hγ

private theorem one_in_valuation_ring : (1 : computable_with_exp_bound K dep) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 0 := by
  simpa using pow_mem_valuation_set_graded_ideal_witt_constructions_2 (p := p) (ω := 1) (γ := 0) (Q := (0 : computable_with_exp_bound K dep)) (zero_mem _) 0

private theorem linear_combination_power_decomposition {S T C V : computable_with_exp_bound K dep} (hS : S ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 1)
    (hT : T ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 1)
    (hC : C ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 1) (hV : V ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 1) :
    ∀ a G : ℕ, ∃ α β : computable_with_exp_bound K dep, α ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 (2 * ((a : ℝ) + G)) ∧
        β ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 (2 * ((a : ℝ) + G)) ∧
      (S * T + C * V) ^ (a + G) = T ^ a * α + V ^ G * β := by
  have hST : S * T ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 2 := poly_weight_monotone (mul_mem_valuation_set_graded_ideal_witt_constructions_2 hS hT) (by norm_num)
  have h_exists_4 : C * V ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 2 := poly_weight_monotone (mul_mem_valuation_set_graded_ideal_witt_constructions_2 hC hV) (by norm_num)
  have hx : S * T + C * V ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 2 := Submodule.add_mem _ hST h_exists_4
  intro a
  induction a with
  | zero =>
    intro G
    refine ⟨(S * T + C * V) ^ G, 0, poly_weight_monotone (pow_mem_valuation_set_graded_ideal_witt_constructions_2 hx G) (by push_cast; linarith),
        zero_mem _, by simp⟩
  | succ a iha =>
    intro G
    induction G with
    | zero =>
      refine ⟨0, (S * T + C * V) ^ (a + 1), zero_mem _,
        poly_weight_monotone (pow_mem_valuation_set_graded_ideal_witt_constructions_2 hx (a + 1)) (by push_cast; linarith), by simp⟩
    | succ G h_decomposition_2 =>
      obtain ⟨α₁, β₁, hα₁, hβ₁, e₁⟩ := iha (G + 1)
      obtain ⟨α₂, β₂, hα₂, h_remaining_11, e₂⟩ := h_decomposition_2
      refine ⟨S * α₁ + C * V * α₂, S * T * β₁ + C * β₂, ?_, ?_, ?_⟩
      · refine Submodule.add_mem _ (poly_weight_monotone (mul_mem_valuation_set_graded_ideal_witt_constructions_2 hS hα₁) ?_)
            (poly_weight_monotone (mul_mem_valuation_set_graded_ideal_witt_constructions_2 h_exists_4 hα₂) ?_) <;>
          push_cast <;> linarith
      · refine Submodule.add_mem _ (poly_weight_monotone (mul_mem_valuation_set_graded_ideal_witt_constructions_2 hST hβ₁) ?_)
            (poly_weight_monotone (mul_mem_valuation_set_graded_ideal_witt_constructions_2 hC h_remaining_11) ?_) <;>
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
    Submodule.add_mem _ (poly_weight_monotone one_in_valuation_ring (by norm_num)) hB
  induction N with
  | zero => exact ⟨0, zero_mem _, by simp⟩
  | succ N ih =>
    obtain ⟨γ, hγ, e⟩ := ih
    refine ⟨γ + (1 + B) ^ N, Submodule.add_mem _ (poly_weight_monotone hγ (by push_cast; linarith))
      (poly_weight_monotone (pow_mem_valuation_set_graded_ideal_witt_constructions_2 h1B N) (by push_cast; linarith)), ?_⟩
    linear_combination e

private theorem extended_decomposition_with_remainder {S T C V B : computable_with_exp_bound K dep} (hS : S ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 1)
    (hT : T ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 1)
    (hC : C ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 1) (hV : V ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 1) (hB : B = S * T + C * V - 1) (a G : ℕ) :
    ∃ α β γ : computable_with_exp_bound K dep, α ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 (2 * ((a : ℝ) + G)) ∧
        β ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 (2 * ((a : ℝ) + G)) ∧
      γ ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 (2 * ((a : ℝ) + G)) ∧ 1 = T ^ a * α + V ^ G * β + B * γ := by
  have hx : S * T + C * V ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 2 :=
    Submodule.add_mem _ (poly_weight_monotone (mul_mem_valuation_set_graded_ideal_witt_constructions_2 hS hT) (by norm_num))
        (poly_weight_monotone (mul_mem_valuation_set_graded_ideal_witt_constructions_2 hC hV) (by norm_num))
  have hB' : B ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 2 := by
    rw [hB]
    exact Submodule.sub_mem _ hx (poly_weight_monotone one_in_valuation_ring (by norm_num))
  obtain ⟨α, β, hα, hβ, e₁⟩ := linear_combination_power_decomposition hS hT hC hV a G
  obtain ⟨γ, hγ, e₂⟩ := one_plus_b_power_factorization hB' (a + G)
  refine ⟨α, β, -γ, hα, hβ, Submodule.neg_mem _ (poly_weight_monotone hγ (by push_cast; linarith)), ?_⟩
  have e₃ : S * T + C * V = 1 + B := by rw [hB]; ring
  rw [e₃] at e₁
  linear_combination e₁ - e₂

private theorem x_pow_k_in_weight_one_submodule (v : tree_node_tree_pullback_submodule dep) (k : ℕ) (hk : (k : ℝ) * monomial_weight p v ≤ 1) :
    (X v ^ k : computable_with_exp_bound K dep) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 1 := by
  classical
  refine mem_closed_sublevel_iff.2 fun a ha => ?_
  rw [X_pow_eq_monomial] at ha
  rw [Finset.mem_singleton.1 (support_monomial_subset ha)]
  unfold degree_2
  rw [Finsupp.weight_single, nsmul_eq_mul]
  simpa using hk

end lift_poly_with_tau_coefficients

section place
variable {ι φ : Type} {s n : ℕ} (p : ℕ) [Fact p.Prime] (K : Type) [Field K]

private theorem constant_poly_coeff_zero_witt_vector_weight_filtration (hn : 0 < n) (l : index_type_v1 ι φ s) :
    (teichm_ller_lift p (fun _ : index_type_v1 ι φ s => n) K l).coeff 0 =
        X (⟨(l, 0), hn⟩ : tree_node_tree_pullback_submodule fun _ : index_type_v1 ι φ s => n) := by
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

theorem witt_unit_decomposition_main : prop_witt_unit_decomposition := by
  intro ι κ φ _ _ _ n s k hn τ ρ u p _ j f a G
  haveI : CharP (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)).injective p
  haveI : CharP (computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : index_type_v1 ι φ s => n) p :=
    charP_of_injective_algebraMap (MvPolynomial.C_injective _ (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) p
  haveI : ExpChar (computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : index_type_v1 ι φ s => n) p :=
      ExpChar.prime (Fact.out : p.Prime)
  let x : index_type_v1 ι φ s → computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : index_type_v1 ι φ s => n :=
    fun l => X (⟨(l, 0), hn⟩ : tree_node_tree_pullback_submodule fun _ : index_type_v1 ι φ s => n)
  have scaled_eval_bound : map_stab p _ (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X (nonzero_label j f 0)) = x (nonzero_label j f 0) ^ p ^ (n - 1) := by
    rw [map_stab, aeval_X, constant_poly_coeff_zero_witt_vector_weight_filtration p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) hn]
    rfl
  have h_var_power : variable_power_element p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n hn = x zero_label ^ p ^ (n - 1) := rfl
  have h_preservation : generic_polynomial_assignment (s := s) n k τ ρ u (Sum.inr ((j, f), 1)) =
      X (nonzero_label j f 2) * X zero_label + X (nonzero_label j f 3) * X (nonzero_label j f 0) - 1 := rfl
  have hcoeff : (combined_aeval_witt (s := s) p n k τ ρ u (Sum.inr ((j, f), 1))).coeff 0 =
      x (nonzero_label j f 2) * x zero_label + x (nonzero_label j f 3) * x (nonzero_label j f 0) - 1 := by
    have e : (combined_aeval_witt (s := s) p n k τ ρ u (Sum.inr ((j, f), 1))).coeff 0 =
        WittVector.constantCoeff (aeval (teichm_ller_lift p (fun _ : index_type_v1 ι φ s => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))
          (X (nonzero_label j f 2) * X zero_label + X (nonzero_label j f 3) * X (nonzero_label j f 0) - 1 :
              MvPolynomial (index_type_v1 ι φ s) ℤ)) := by
      rw [combined_aeval_witt, h_preservation]
      rfl
    rw [e]
    simp only [map_sub, map_add, map_mul, map_one, aeval_X]
    have hc : ∀ l, WittVector.constantCoeff
        (teichm_ller_lift p (fun _ : index_type_v1 ι φ s => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) l) = x l :=
      fun l => constant_poly_coeff_zero_witt_vector_weight_filtration p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) hn l
    rw [hc, hc, hc, hc]
  have hB : ((combined_aeval_witt (s := s) p n k τ ρ u (Sum.inr ((j, f), 1))).coeff 0) ^ p ^ (n - 1) =
      x (nonzero_label j f 2) ^ p ^ (n - 1) * variable_power_element p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n hn +
        x (nonzero_label j f 3) ^ p ^ (n - 1) * map_stab p _ (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X (nonzero_label j f 0)) - 1 := by
    rw [hcoeff, scaled_eval_bound, h_var_power, sub_pow_char_pow, add_pow_char_pow, mul_pow, mul_pow, one_pow]
  have hx : ∀ l, x l ^ p ^ (n - 1) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : index_type_v1 ι φ s => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 1 :=
    fun l => x_pow_p_pow_n_minus_one_in_weight_one_submodule p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) hn l
  have hT : variable_power_element p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n hn ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : index_type_v1 ι φ s => n)
      (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 1 := hx zero_label
  have hV : map_stab p _ (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X (nonzero_label j f 0)) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : index_type_v1 ι φ s => n)
      (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 1 := by
    rw [scaled_eval_bound]
    exact hx _
  exact extended_decomposition_with_remainder (hx _) hT (hx _) hV hB a G

end bounded_height_framework.E.diophantine_approximation_main_5

end

end

section

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.E.diophantine_approximation_main_5
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

section
variable {ι φ : Type} {s : ℕ} (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n k : ℕ) (hn : 0 < n)
  (τ : ι → ℝ) (N : ℕ)

theorem weight_single_witt_vector_weight_filtration (m : ℕ) :
    indicator_at_offset (φ := φ) (s := s) p n k τ (Finsupp.single (constant_degree_element n hn) m) = m := by
  unfold indicator_at_offset
  rw [Finsupp.weight_apply, Finsupp.sum_single_index (by simp)]
  simp [constant_degree_element, zero_label, nat_weight_function]

theorem weight_additive_witt_vector_weight_filtration (a b : grid_index_type (fun _ : index_type_v1 ι φ s => n)) :
    indicator_at_offset p n k τ (a + b) = indicator_at_offset p n k τ a + indicator_at_offset p n k τ b := by
  unfold indicator_at_offset
  exact map_add _ a b

theorem operator_support_expansion (F : computable_with_exp_bound K (fun _ : index_type_v1 ι φ s => n))
    (S : Finset (grid_index_type (fun _ : index_type_v1 ι φ s => n)))
    (hS : F.support ⊆ S) :
    matrix_step_filtration_foundations p K n k hn τ N F = ∑ a ∈ S, monomial (a + Finsupp.single (constant_degree_element n hn) (N - indicator_at_offset p n k τ a))
        (F.coeff a) := by
  unfold matrix_step_filtration_foundations
  refine Finset.sum_subset hS fun a _ ha => ?_
  rw [notMem_support_iff.mp ha, monomial_zero]

theorem add_witt_vector_weight_filtration (F G : computable_with_exp_bound K (fun _ : index_type_v1 ι φ s => n)) :
    matrix_step_filtration_foundations p K n k hn τ N (F + G) = matrix_step_filtration_foundations p K n k hn τ N F + matrix_step_filtration_foundations p K n k hn τ N G := by
  classical
  have hS : (F + G).support ⊆ F.support ∪ G.support := by
    intro a ha
    rw [Finset.mem_union]
    by_contra h
    push_neg at h
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_add, notMem_support_iff.mp h.1,
        notMem_support_iff.mp h.2, add_zero] at ha
    exact ha rfl
  rw [operator_support_expansion p K n k hn τ N (F + G) (F.support ∪ G.support) hS,
    operator_support_expansion p K n k hn τ N F (F.support ∪ G.support) Finset.subset_union_left,
    operator_support_expansion p K n k hn τ N G (F.support ∪ G.support) Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [MvPolynomial.coeff_add, map_add]

theorem weighted_degree_smul (c : K) (F : computable_with_exp_bound K (fun _ : index_type_v1 ι φ s => n)) :
    matrix_step_filtration_foundations p K n k hn τ N (c • F) = c • matrix_step_filtration_foundations p K n k hn τ N F := by
  rw [operator_support_expansion p K n k hn τ N (c • F) F.support support_smul, matrix_step_filtration_foundations, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [MvPolynomial.coeff_smul, smul_monomial]

def matrix_step_filtration_foundations.weighted_degree_linear_map : computable_with_exp_bound K (fun _ : index_type_v1 ι φ s => n) →ₗ[K] computable_with_exp_bound K (fun _ : index_type_v1 ι φ s => n) where
  toFun := matrix_step_filtration_foundations p K n k hn τ N
  map_add' := add_witt_vector_weight_filtration p K n k hn τ N
  map_smul' := weighted_degree_smul p K n k hn τ N

theorem weighted_degree_finset_sum {α : Type*} (S : Finset α) (f : α → computable_with_exp_bound K (fun _ : index_type_v1 ι φ s => n)) :
    matrix_step_filtration_foundations p K n k hn τ N (∑ i ∈ S, f i) = ∑ i ∈ S, matrix_step_filtration_foundations p K n k hn τ N (f i) :=
  map_sum (matrix_step_filtration_foundations.weighted_degree_linear_map p K n k hn τ N) f S

theorem operator_monomial (b : grid_index_type (fun _ : index_type_v1 ι φ s => n)) (c : K) :
    matrix_step_filtration_foundations p K n k hn τ N (monomial b c) = monomial
        (b + Finsupp.single (constant_degree_element n hn) (N - indicator_at_offset p n k τ b)) c := by
  classical
  rw [operator_support_expansion p K n k hn τ N _ {b} support_monomial_subset, Finset.sum_singleton,
      MvPolynomial.coeff_monomial,
    if_pos rfl]

theorem map_support_membership (F : computable_with_exp_bound K (fun _ : index_type_v1 ι φ s => n))
    (S : Set (grid_index_type (fun _ : index_type_v1 ι φ s => n)))
    (h : ∀ a ∈ F.support, a + Finsupp.single (constant_degree_element n hn) (N - indicator_at_offset p n k τ a) ∈ S) :
    matrix_step_filtration_foundations p K n k hn τ N F ∈ restrictSupport K S := by
  unfold matrix_step_filtration_foundations
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [mem_restrictSupport_iff]
  intro x hx
  have hx' := support_monomial_subset (Finset.mem_coe.mp hx)
  rw [Finset.mem_singleton] at hx'
  rw [hx']
  exact h a ha

theorem weight_bounded_by_N {F : computable_with_exp_bound K (fun _ : index_type_v1 ι φ s => n)} (hF : F ∈ support_bounded_submodule p K n k τ N)
    {a : grid_index_type (fun _ : index_type_v1 ι φ s => n)} (ha : a ∈ F.support) : indicator_at_offset p n k τ a ≤ N := by
  unfold support_bounded_submodule at hF
  exact ((mem_restrictSupport_iff K).mp hF) (Finset.mem_coe.mpr ha)

theorem mul_witt_vector_weight_filtration (N' : ℕ) {F G : computable_with_exp_bound K (fun _ : index_type_v1 ι φ s => n)} (hF : F ∈ support_bounded_submodule p K n k τ N)
    (hG : G ∈ support_bounded_submodule p K n k τ N') :
    matrix_step_filtration_foundations p K n k hn τ (N + N') (F * G) = matrix_step_filtration_foundations p K n k hn τ N F * matrix_step_filtration_foundations p K n k hn τ N' G := by
  have hFG : F * G = ∑ a ∈ F.support, ∑ b ∈ G.support,
      monomial (a + b) (F.coeff a * G.coeff b) := by
    conv_lhs => rw [as_sum F, as_sum G]
    rw [Finset.sum_mul_sum]
    simp only [monomial_mul]
  rw [hFG, operator_support_expansion p K n k hn τ N F F.support subset_rfl,
    operator_support_expansion p K n k hn τ N' G G.support subset_rfl, Finset.sum_mul_sum]
  simp only [weighted_degree_finset_sum, operator_monomial]
  refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => ?_
  have h1 := weight_bounded_by_N p K n k τ N hF ha
  have h2 := weight_bounded_by_N p K n k τ N' hG hb
  rw [monomial_mul, weight_additive_witt_vector_weight_filtration,
    show N + N' - (indicator_at_offset p n k τ a + indicator_at_offset p n k τ b) =
        (N - indicator_at_offset p n k τ a) + (N' - indicator_at_offset p n k τ b) by omega,
    Finsupp.single_add]
  congr 1
  abel

theorem weighted_degree_one : matrix_step_filtration_foundations (ι := ι) (φ := φ) (s := s) p K n k hn τ N 1 = X (constant_degree_element n hn) ^ N := by
  rw [← C_1, C_apply, operator_monomial, X_pow_eq_monomial]
  congr 1
  simp [indicator_at_offset]

theorem weighted_degree_range {F : computable_with_exp_bound K (fun _ : index_type_v1 ι φ s => n)} (hF : F ∈ support_bounded_submodule p K n k τ N) :
    matrix_step_filtration_foundations p K n k hn τ N F ∈ support_exact_submodule p K n k τ N := by
  unfold support_exact_submodule
  refine map_support_membership p K n k hn τ N F _ fun a ha => ?_
  show indicator_at_offset p n k τ (a + Finsupp.single (constant_degree_element n hn) (N - indicator_at_offset p n k τ a)) = N
  rw [weight_additive_witt_vector_weight_filtration, weight_single_witt_vector_weight_filtration]
  have := weight_bounded_by_N p K n k τ N hF ha
  omega

theorem valuation_single_additivity (ω : index_type_v1 ι φ s → ℝ) (a : grid_index_type (fun _ : index_type_v1 ι φ s => n)) (m : ℕ) :
    degree_2 p ω (a + Finsupp.single (constant_degree_element n hn) m) =
             degree_2 p ω a + m * (ω zero_label * monomial_weight p (constant_degree_element (ι := ι) (φ := φ) (s := s) n hn)) := by
  unfold degree_2
  rw [map_add]
  congr 1
  rw [Finsupp.weight_apply, Finsupp.sum_single_index (by simp), nsmul_eq_mul]
  rfl

theorem weight_factor_formula : monomial_weight p (constant_degree_element (ι := ι) (φ := φ) (s := s) n hn) = 1 / (p : ℝ) ^ (n - 1) := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hpn : (p : ℝ) ^ n = (p : ℝ) ^ (n - 1) * p := by rw [← pow_succ, Nat.sub_add_cancel hn]
  simp only [monomial_weight, constant_degree_element, zero_add, pow_one]
  rw [hpn]
  field_simp

theorem operator_preserves_degree_bound {F : computable_with_exp_bound K (fun _ : index_type_v1 ι φ s => n)} (d : ℝ) (hF : F ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 d) :
    matrix_step_filtration_foundations p K n k hn τ N F ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 (d + N / (p : ℝ) ^ (n - 1)) := by
  unfold weight_le_submodule_graded_ideal_witt_constructions_2 at hF ⊢
  refine map_support_membership p K n k hn τ N F _ fun a ha => ?_
  have h1 : degree_2 p 1 a ≤ d := ((mem_restrictSupport_iff K).mp hF) (Finset.mem_coe.mpr ha)
  show degree_2 p 1 (a + Finsupp.single (constant_degree_element n hn) (N - indicator_at_offset p n k τ a)) ≤ d + N / (p : ℝ) ^ (n - 1)
  rw [valuation_single_additivity, weight_factor_formula p n hn, Pi.one_apply, one_mul, mul_one_div]
  have h2 : ((N - indicator_at_offset p n k τ a : ℕ) : ℝ) ≤ N := by exact_mod_cast Nat.sub_le _ _
  have h3 : ((N - indicator_at_offset p n k τ a : ℕ) : ℝ) / (p : ℝ) ^ (n - 1) ≤ N / (p : ℝ) ^ (n - 1) := by gcongr
  linarith

theorem trunc_preserves_weighted_bound {F : computable_with_exp_bound K (fun _ : index_type_v1 ι φ s => n)} (d : ℝ)
    (hF : F ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K (right_component_weight (ι := ι) (φ := φ) (s := s)) d) :
    matrix_step_filtration_foundations p K n k hn τ N F ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K (right_component_weight (ι := ι) (φ := φ) (s := s)) d := by
  unfold weight_le_submodule_graded_ideal_witt_constructions_2 at hF ⊢
  refine map_support_membership p K n k hn τ N F _ fun a ha => ?_
  have h1 : degree_2 p right_component_weight a ≤ d := ((mem_restrictSupport_iff K).mp hF) (Finset.mem_coe.mpr ha)
  show degree_2 p right_component_weight (a + Finsupp.single (constant_degree_element n hn) (N - indicator_at_offset p n k τ a)) ≤ d
  have h0 : right_component_weight (ι := ι) (φ := φ) (s := s) zero_label = 0 := rfl
  rw [valuation_single_additivity, h0, zero_mul, mul_zero, add_zero]
  exact h1

include hn in
theorem weight_of_special_weight_formula (a : grid_index_type (fun _ : index_type_v1 ι φ s => n)) :
    degree_2 p (real_weight_function_witt_vector_weight_filtration n k τ) a = (indicator_at_offset p n k τ a : ℝ) / (p : ℝ) ^ (n - 1) := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hpn : (p : ℝ) ^ n = (p : ℝ) ^ (n - 1) * p := by rw [← pow_succ, Nat.sub_add_cancel hn]
  simp only [degree_2, indicator_at_offset, Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  obtain ⟨⟨l, j⟩, hj⟩ := v
  have hom : real_weight_function_witt_vector_weight_filtration n k τ l = (nat_weight_function n k τ l : ℝ) := by rcases l with l | u | q <;> simp [real_weight_function_witt_vector_weight_filtration, nat_weight_function]
  simp only [monomial_weight, nsmul_eq_mul, smul_eq_mul, Nat.cast_mul, Nat.cast_pow, hom]
  rw [hpn, pow_succ]
  field_simp

include hn in
theorem weighted_set_equiv_scaled (F : computable_with_exp_bound K (fun _ : index_type_v1 ι φ s => n)) (E : ℕ) :
    F ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K (real_weight_function_witt_vector_weight_filtration n k τ) E ↔ F ∈ support_bounded_submodule p K n k τ (p ^ (n - 1) * E) := by
  have hp : (0 : ℝ) < (p : ℝ) ^ (n - 1) :=
    pow_pos (Nat.cast_pos.mpr (Fact.out : p.Prime).pos) _
  have h_set_eq_singleton : {a : grid_index_type (fun _ : index_type_v1 ι φ s => n) | degree_2 p (real_weight_function_witt_vector_weight_filtration n k τ) a ≤ (E : ℝ)} =
      {a | indicator_at_offset p n k τ a ≤ p ^ (n - 1) * E} := by
    ext a
    simp only [Set.mem_setOf_eq, weight_of_special_weight_formula p n k hn τ a]
    rw [div_le_iff₀ hp, ← Nat.cast_pow, ← Nat.cast_mul, Nat.cast_le, mul_comm]
  unfold weight_le_submodule_graded_ideal_witt_constructions_2 support_bounded_submodule
  rw [h_set_eq_singleton]

theorem monomial_zero_index_trivial (e : grid_index_type (fun _ : index_type_v1 ι φ s => n)) (he : e (constant_degree_element n hn) = 0) (m : ℕ)
    (c : K) :
    specialized_aeval K n hn (monomial (e + Finsupp.single (constant_degree_element n hn) m) c) = monomial e c := by
  have h1 : specialized_aeval K n hn (X (constant_degree_element (ι := ι) (φ := φ) (s := s) n hn)) = 1 := by simp [specialized_aeval]
  rw [monomial_add_single, map_mul, map_pow, h1, one_pow, mul_one]
  unfold specialized_aeval
  rw [aeval_monomial, monomial_eq, algebraMap_eq]
  congr 1
  refine Finsupp.prod_congr fun v boolean_component_weight => ?_
  have hv' : v ≠ constant_degree_element n hn := by
    rintro rfl
    exact (Finsupp.mem_support_iff.mp boolean_component_weight) he
  simp [hv']

theorem trunc_inverts_monomial_lift {G : computable_with_exp_bound K (fun _ : index_type_v1 ι φ s => n)} (hG : G ∈ support_exact_submodule p K n k τ N) :
    matrix_step_filtration_foundations p K n k hn τ N (specialized_aeval K n hn G) = G := by
  classical
  have hw : ∀ b ∈ G.support, indicator_at_offset p n k τ b = N := fun b hb => by
    unfold support_exact_submodule at hG
    exact ((mem_restrictSupport_iff K).mp hG) (Finset.mem_coe.mpr hb)
  conv_lhs => rw [as_sum G]
  conv_rhs => rw [as_sum G]
  rw [map_sum, weighted_degree_finset_sum]
  refine Finset.sum_congr rfl fun b hb => ?_
  have hwb := weight_additive_witt_vector_weight_filtration p n k τ (b.erase (constant_degree_element n hn)) (Finsupp.single (constant_degree_element n hn) (b (constant_degree_element n hn)))
  rw [Finsupp.erase_add_single, weight_single_witt_vector_weight_filtration, hw b hb] at hwb
  rw [show monomial b (G.coeff b) =
      monomial (b.erase (constant_degree_element n hn) + Finsupp.single (constant_degree_element n hn) (b (constant_degree_element n hn))) (G.coeff b) by
    rw [Finsupp.erase_add_single]]
  rw [monomial_zero_index_trivial K n hn _ Finsupp.erase_same, operator_monomial,
    show N - indicator_at_offset p n k τ (b.erase (constant_degree_element n hn)) = b (constant_degree_element n hn) by omega]

end

theorem witt_twist_properties_main : prop_witt_twist_properties := by
  intro ι φ _ _ n s k hn τ p _ K _ N N' F G
  refine ⟨fun hF hG => ?_, ?_, ?_, fun c => ?_, fun hF => ?_, fun d hF => ?_, fun d hF => ?_,
      fun E => ?_,
    fun hG => ?_⟩
  · exact mul_witt_vector_weight_filtration p K n k hn τ N N' hF hG
  · exact weighted_degree_one p K n k hn τ N'
  · exact add_witt_vector_weight_filtration p K n k hn τ N F G
  · exact weighted_degree_smul p K n k hn τ N c F
  · exact weighted_degree_range p K n k hn τ N hF
  · exact operator_preserves_degree_bound p K n k hn τ N d hF
  · exact trunc_preserves_weighted_bound p K n k hn τ N d hF
  · exact weighted_set_equiv_scaled p K n k hn τ F E
  · exact trunc_inverts_monomial_lift p K n k hn τ N hG

end bounded_height_framework.E.diophantine_approximation_main_5

end

end
