import Proofs.weighted_sum_witt_filtration
import Proofs.witt_vector_teichmuller_weight
import Proofs.witt_vector_evaluation

noncomputable section
namespace multivariate_polynomial_homogeneous.polynomial_system_degree_bounds.witt_vector_filtration_2
open bounded_height_framework bounded_height_framework.diophantine_approximation_bounds_2 bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework

variable {p : ℕ} [Fact p.Prime]
section section_kronecker
variable (N q d t u : ℕ) {R : Type} [CommRing R]

theorem evaluation_preserves_membership_witt_vector_filtration_2 (hL : witt_coeff_support_property) (i : Fin d)
    (a : Fin (N - 1) → WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))
    {P : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : Fin N => squared_base_times_linear_param N q t + 1} {γ : ℝ}
    (hP : P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 γ) :
    ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : Fin N => squared_base_times_linear_param N q t + 1) (witt_vector_linear_combination_witt_vector_filtration_2 p N q d (squared_base_times_linear_param N q t + 1) i a) P ∈
      weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 γ := by
  have h := evaluation_maps_upper_level_set (fun _ : Fin N => squared_base_times_linear_param N q t + 1)
      (fun _ : index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1)
    (witt_vector_linear_combination_witt_vector_filtration_2 p N q d (squared_base_times_linear_param N q t + 1) i a) zero_le_one (fun l j hj => mem_closed_sublevel_iff.2 fun a' ha' => by
      obtain ⟨_, hd⟩ := hL p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (squared_base_times_linear_param N q t + 1) (Fin (N - 1)) a
          (fun b => (index_type_injections.y b l, i)) j hj a' ha'
      rw [hd, one_mul]) hP
  rwa [one_mul] at h

theorem Fin_cases_const_one {N : ℕ} : (Fin.cases 1 (fun _ => 1) : Fin (N + 1) → ℝ) = 1 := by
  funext l
  rcases Fin.eq_zero_or_eq_succ l with rfl | ⟨k, rfl⟩ <;> simp

theorem main_inequality_witt_vector_bound (hL : witt_coeff_support_property) (hS : witt_coeff_valuation_pattern) (hF : wittr_matrix_inversion_evaluation)
    (σ : Fin d → (R →+* WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))) (B : Fin q → Matrix (Fin N) (Fin N) R)
    (h_lift_growth_bound : Fin d → Fin q)
    (M M₀ : ℤ) (pair_element : ℕ) (j₁ j₂ : Fin N) (i ρ₀ : Fin d) (cn : Fin d → ℕ) (W : ℕ)
    (a : Fin (N - 1) → WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))
    (P : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : Fin N => squared_base_times_linear_param N q t + 1) (γ : ℝ)
    (det_bound_divisibility : (σ i (B (h_lift_growth_bound ρ₀)).det).coeff 0 ≠ 0) (h_prime_bound : P ∈ weight_eq_submodule p _ (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 γ)
    (h_diag_bound : 0 ≤ γ)
    (hγ : γ ≤ triple_product_param N q d t) (h_w_eq_gamma : (W : ℝ) = γ * (p : ℝ) ^ squared_base_times_linear_param N q t)
    (hWs : ∀ (S : Type) [CommRing S] [Algebra (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S] (z : witt_vector_family p (Fin N) S) (x : S),
      ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : Fin N => squared_base_times_linear_param N q t + 1)
          (fun j => WittVector.teichmuller p x * z j) P =
        x ^ W * ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : Fin N => squared_base_times_linear_param N q t + 1) z P)
    (derivation_valuation_transfer_from_hypotheses : (squared_base_times_linear_param N q t + 1) * triple_product_param N q d t + cubic_expansion_param N q d t ≤ cn ρ₀)
    (hsum : ∑ ρ, cn ρ = scaled_product_param N q d t * cubic_expansion_param N q d t) :
    (∏ ρ, map_stab p (fun _ : index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
        (X (index_type_injections.case_2 ρ, i)) ^ cn ρ) *
        map_stab p (fun _ : index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
                 (X (index_type_injections.sc_nnreal, i)) ^ cubic_expansion_param N q d t *
        ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : Fin N => squared_base_times_linear_param N q t + 1) (witt_vector_linear_combination_witt_vector_filtration_2 p N q d (squared_base_times_linear_param N q t + 1) i a) P -
      constructed_polynomial_element p N q d t σ B h_lift_growth_bound M M₀ pair_element j₁ j₂ i ρ₀ cn W a P ∈
      evaluation_submodule_bounded_height_framework p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (squared_base_times_linear_param N q t + 1) (grand_bound_to_the_eight N q d t u)
          (eval_witt_vector_polynomial_map p N q d t σ B h_lift_growth_bound M M₀ pair_element j₁ j₂ (squared_base_times_linear_param N q t + 1)) *
        weight_le_submodule_graded_ideal_witt_constructions_2 p _ (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 (degree_bound_exponent_witt_vector_filtration_2 N q d t) := by
  classical
  have h_continuous : cubic_expansion_param N q d t ≤ cn ρ₀ := by omega
  have h_prod_bound_3 : (squared_base_times_linear_param N q t + 1) * W ≤ p ^ squared_base_times_linear_param N q t * (cn ρ₀ - cubic_expansion_param N q d t) := by
    have h1 : (W : ℝ) ≤ triple_product_param N q d t * (p : ℝ) ^ squared_base_times_linear_param N q t := by
      rw [h_w_eq_gamma]; exact mul_le_mul_of_nonneg_right hγ (by positivity)
    have h_coeff_eq_3 : W ≤ triple_product_param N q d t * p ^ squared_base_times_linear_param N q t := by exact_mod_cast h1
    have h2 : (squared_base_times_linear_param N q t + 1) * triple_product_param N q d t ≤ cn ρ₀ - cubic_expansion_param N q d t := by omega
    calc (squared_base_times_linear_param N q t + 1) * W ≤ (squared_base_times_linear_param N q t + 1) * (triple_product_param N q d t * p ^ squared_base_times_linear_param N q t) :=
          Nat.mul_le_mul_left _ h_coeff_eq_3
      _ = p ^ squared_base_times_linear_param N q t * ((squared_base_times_linear_param N q t + 1) * triple_product_param N q d t) := by ring
      _ ≤ p ^ squared_base_times_linear_param N q t * (cn ρ₀ - cubic_expansion_param N q d t) := Nat.mul_le_mul_left _ h2
  have h_witness_29 : map_stab p (fun _ : index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X (index_type_injections.case_2 ρ₀, i)) =
      X (variable_index_embedding_witt_vector_filtration_2 N q d t (index_type_injections.case_2 ρ₀, i)) ^ p ^ squared_base_times_linear_param N q t := frobenius_twist_of_variable_witt_vector_filtration_2 _ _
  have exp_nilpotent_intertiner : p ^ squared_base_times_linear_param N q t * cn ρ₀ = (p ^ squared_base_times_linear_param N q t * (cn ρ₀ - cubic_expansion_param N q d t) - (squared_base_times_linear_param N q t + 1) * W) +
      (squared_base_times_linear_param N q t + 1) * W + p ^ squared_base_times_linear_param N q t * cubic_expansion_param N q d t := by
    rw [Nat.sub_add_cancel h_prod_bound_3, ← Nat.mul_add, Nat.sub_add_cancel h_continuous]
  have hsplit : (∏ ρ, map_stab p (fun _ : index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
      (X (index_type_injections.case_2 ρ, i)) ^ cn ρ) *
        map_stab p (fun _ : index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
                 (X (index_type_injections.sc_nnreal, i)) ^ cubic_expansion_param N q d t *
        ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : Fin N => squared_base_times_linear_param N q t + 1) (witt_vector_linear_combination_witt_vector_filtration_2 p N q d (squared_base_times_linear_param N q t + 1) i a) P =
      ((∏ ρ ∈ Finset.univ.erase ρ₀, map_stab p (fun _ : index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1)
          (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
        (X (index_type_injections.case_2 ρ, i)) ^ cn ρ) *
        X (variable_index_embedding_witt_vector_filtration_2 N q d t (index_type_injections.case_2 ρ₀, i)) ^ (p ^ squared_base_times_linear_param N q
            t * (cn ρ₀ - cubic_expansion_param N q d t) - (squared_base_times_linear_param N q t + 1) * W)) *
      ((map_stab p (fun _ : index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X (index_type_injections.case_2 ρ₀, i)) *
        map_stab p (fun _ : index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
                 (X (index_type_injections.sc_nnreal, i))) ^ cubic_expansion_param N q d t *
      (X (variable_index_embedding_witt_vector_filtration_2 N q d t (index_type_injections.case_2 ρ₀, i)) ^ ((squared_base_times_linear_param N q t + 1) * W) *
        ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : Fin N => squared_base_times_linear_param N q t + 1)
            (witt_vector_linear_combination_witt_vector_filtration_2 p N q d (squared_base_times_linear_param N q t + 1) i a) P)) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ρ₀), mul_pow, h_witness_29, ← pow_mul,
        ← pow_mul, exp_nilpotent_intertiner,
      pow_add, pow_add]
    ring
  have hchain := teichmuller_ev_power_identity N q d t hF σ B h_lift_growth_bound M M₀ pair_element j₁ j₂ i ρ₀ det_bound_divisibility a P W hWs
  have h_comap_eq := evaluation_scales_bound hS (evaluation_preserves_module hL (inverse_matrix_witt_map p N q d σ B i (h_lift_growth_bound ρ₀)) h_prime_bound)
  have h_assumption : ((squared_base_times_linear_param N q t : ℝ) + 1) * γ ≤ grand_bound_to_the_eight N q d t u := by
    have h1 : (((squared_base_times_linear_param N q t + 1) * triple_product_param N q d t : ℕ) : ℝ) ≤ grand_bound_to_the_eight N q d t u := by
      exact_mod_cast weighted_counting_upper_bound N q d t u
    push_cast at h1
    nlinarith
  have h_log_height_nonneg_3 : ∀ j, ∀ l < squared_base_times_linear_param N q t + 1, (witt_vector_construction p N q d t i ρ₀ a j).coeff l ∈
      weight_le_submodule_graded_ideal_witt_constructions_2 p _ (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 (1 * ((p : ℝ) ^ (l + 1) / (p : ℝ) ^ (squared_base_times_linear_param N q t + 1))) := by
    intro j l hl
    have h := coefficient_membership_basic N q d t hL i ρ₀ a 1 1 (fun _ => 1) rfl (fun _ _ => rfl) j l hl
    rwa [Fin_cases_const_one] at h
  have hE : ∀ j, ∀ l < squared_base_times_linear_param N q t + 1, (witt_vector_construction_b p N q d t i ρ₀ a j).coeff l ∈
      weight_eq_submodule p _ (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 ((p : ℝ) ^ (l + 1) / (p : ℝ) ^ (squared_base_times_linear_param N q t + 1)) := by
    intro j l hl
    rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨k, rfl⟩
    · simp only [witt_vector_construction_b, Fin.cases_zero, WittVector.zero_coeff]
      exact Submodule.zero_mem _
    · simp only [witt_vector_construction_b, Fin.cases_succ]
      exact mem_valuation_set_iff_val_eq.2 fun a' ha' =>
        (hL p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (squared_base_times_linear_param N q t + 1) (Fin (N - 1)) (fun b => -a b)
          (fun b => ((.inl (ρ₀, k, b) : variable_type_height_and_lattice_definitions N q d), i)) l hl a' ha').2
  have pair_shift_succ : ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : Fin (N + 1) => squared_base_times_linear_param N q t + 1)
      (witt_vector_construction p N q d t i ρ₀ a + mapped_witt_vector p N q d t σ B h_lift_growth_bound M M₀ pair_element j₁ j₂ i ρ₀ a)
        (iterated_evaluation_map p N q d t σ B i (h_lift_growth_bound ρ₀) P) - define_witt_vector_sum_expression p N q d t σ B h_lift_growth_bound M M₀ pair_element j₁ j₂ i ρ₀ a P ∈
      evaluation_submodule_bounded_height_framework p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (squared_base_times_linear_param N q t + 1) (grand_bound_to_the_eight N q d t u)
          (eval_witt_vector_polynomial_map p N q d t σ B h_lift_growth_bound M M₀ pair_element j₁ j₂ (squared_base_times_linear_param N q t + 1)) *
        weight_le_submodule_graded_ideal_witt_constructions_2 p _ (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 (1 * (((squared_base_times_linear_param N q t : ℝ) + 1) * γ)) :=
    wit_polynomial_evaluation_bound (iterated_evaluation_map p N q d t σ B i (h_lift_growth_bound ρ₀) P) h_comap_eq h_assumption zero_le_one
      (witt_vector_construction p N q d t i ρ₀ a) (mapped_witt_vector p N q d t σ B h_lift_growth_bound M M₀ pair_element j₁ j₂ i ρ₀ a)
      (eval_witt_vector_polynomial_map p N q d t σ B h_lift_growth_bound M M₀ pair_element j₁ j₂ (squared_base_times_linear_param N q t + 1)) (witt_vector_construction_b p N q d t i ρ₀ a) h_log_height_nonneg_3 hE
          (fun _ => rfl)
  have fiber_product_construction : (∏ ρ, map_stab p (fun _ : index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
      (X (index_type_injections.case_2 ρ, i)) ^ cn ρ) *
        map_stab p (fun _ : index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
                 (X (index_type_injections.sc_nnreal, i)) ^ cubic_expansion_param N q d t *
        ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : Fin N => squared_base_times_linear_param N q t + 1) (witt_vector_linear_combination_witt_vector_filtration_2 p N q d (squared_base_times_linear_param N q t + 1) i a) P -
      constructed_polynomial_element p N q d t σ B h_lift_growth_bound M M₀ pair_element j₁ j₂ i ρ₀ cn W a P =
      ((∏ ρ ∈ Finset.univ.erase ρ₀, map_stab p (fun _ : index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1)
          (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
        (X (index_type_injections.case_2 ρ, i)) ^ cn ρ) *
        X (variable_index_embedding_witt_vector_filtration_2 N q d t (index_type_injections.case_2 ρ₀, i)) ^ (p ^ squared_base_times_linear_param N q
            t * (cn ρ₀ - cubic_expansion_param N q d t) - (squared_base_times_linear_param N q t + 1) * W)) *
      ((((map_stab p (fun _ : index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X (index_type_injections.case_2 ρ₀, i)) *
        map_stab p (fun _ : index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
                 (X (index_type_injections.sc_nnreal, i))) ^ cubic_expansion_param N q d t -
        map_stab p (fun _ : index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X (index_type_injections.n' ρ₀, i)) ^
          cubic_expansion_param N q d t)) *
      (X (variable_index_embedding_witt_vector_filtration_2 N q d t (index_type_injections.case_2 ρ₀, i)) ^ ((squared_base_times_linear_param N q t + 1) * W) *
        ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : Fin N => squared_base_times_linear_param N q t + 1)
            (witt_vector_linear_combination_witt_vector_filtration_2 p N q d (squared_base_times_linear_param N q t + 1) i a) P)) +
      (((∏ ρ ∈ Finset.univ.erase ρ₀, map_stab p (fun _ : index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1)
          (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
        (X (index_type_injections.case_2 ρ, i)) ^ cn ρ) *
        X (variable_index_embedding_witt_vector_filtration_2 N q d t (index_type_injections.case_2 ρ₀, i)) ^ (p ^ squared_base_times_linear_param N q
            t * (cn ρ₀ - cubic_expansion_param N q d t) - (squared_base_times_linear_param N q t + 1) * W)) *
        map_stab p (fun _ : index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X (index_type_injections.n' ρ₀, i)) ^
          cubic_expansion_param N q d t) *
      (ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : Fin (N + 1) => squared_base_times_linear_param N q t + 1)
        (witt_vector_construction p N q d t i ρ₀ a + mapped_witt_vector p N q d t σ B h_lift_growth_bound M M₀ pair_element j₁ j₂ i ρ₀ a)
          (iterated_evaluation_map p N q d t σ B i (h_lift_growth_bound ρ₀) P) - define_witt_vector_sum_expression p N q d t σ B h_lift_growth_bound M M₀ pair_element j₁ j₂ i ρ₀ a
              P) := by
    rw [hsplit, constructed_polynomial_element, ← hchain]
    ring
  rw [fiber_product_construction]
  have from_membership := arithmetic_identity_for_exponents h_w_eq_gamma h_continuous h_prod_bound_3
  have diophantine_approximation_property_main_result : (∏ ρ ∈ Finset.univ.erase ρ₀, map_stab p (fun _ : index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1)
      (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X (index_type_injections.case_2 ρ, i)) ^ cn ρ) *
      X (variable_index_embedding_witt_vector_filtration_2 N q d t (index_type_injections.case_2 ρ₀, i)) ^ (p ^ squared_base_times_linear_param N q t * (cn ρ₀ - cubic_expansion_param N q d t) - (squared_base_times_linear_param N q t + 1) * W) ∈
      weight_le_submodule_graded_ideal_witt_constructions_2 p _ (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 (((scaled_product_param N q d t * cubic_expansion_param N q d t : ℕ) : ℝ) - cubic_expansion_param N q d
                                                            t - ((squared_base_times_linear_param N q t : ℝ) + 1) * γ) := by
    have h1 := product_in_valuation_set (K := probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 (Finset.univ.erase ρ₀)
      (fun ρ => map_stab p (fun _ : index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
          (X (index_type_injections.case_2 ρ, i)))
      cn (fun _ => 1) (fun ρ _ => variable_in_weighted_set_height_and_lattice_definitions (squared_base_times_linear_param N q t) 1 _)
    have h2 := monomial_power_in_weighted_set (p := p) (K := probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (ι := index_type_injections N q d × Fin d)
        (squared_base_times_linear_param N q t) 1 (index_type_injections.case_2 ρ₀, i)
      (p ^ squared_base_times_linear_param N q t * (cn ρ₀ - cubic_expansion_param N q d t) - (squared_base_times_linear_param N q t + 1) * W)
    refine valuation_set_monotone_in_gamma (le_of_eq ?_) (mul_mem_valuation_set_graded_ideal_witt_constructions_2 h1 h2)
    have hs : (∑ ρ ∈ Finset.univ.erase ρ₀, (cn ρ : ℝ)) =
        ((scaled_product_param N q d t * cubic_expansion_param N q d t : ℕ) : ℝ) - cn ρ₀ := by
      have := Finset.sum_erase_add Finset.univ cn (Finset.mem_univ ρ₀)
      rw [hsum] at this
      have h' : ((∑ ρ ∈ Finset.univ.erase ρ₀, cn ρ : ℕ) : ℝ) + cn ρ₀ =
          ((scaled_product_param N q d t * cubic_expansion_param N q d t : ℕ) : ℝ) := by
        exact_mod_cast this
      push_cast at h' ⊢
      linarith
    have e1 : ((p ^ squared_base_times_linear_param N q t * (cn ρ₀ - cubic_expansion_param N q d t) - (squared_base_times_linear_param N q t + 1) * W : ℕ) : ℝ) *
        ((1 : index_type_injections N q d × Fin d → ℝ) (index_type_injections.case_2 ρ₀, i) / (p : ℝ) ^ squared_base_times_linear_param N q t) =
        (cn ρ₀ : ℝ) - cubic_expansion_param N q d t - ((squared_base_times_linear_param N q t : ℝ) + 1) * γ := by
      rw [Pi.one_apply, mul_one_div, from_membership]
    rw [e1]
    simp only [mul_one, hs]
    try push_cast
    try ring
  have h_product_bound := combined_counting_upper_bound N q d t
  have degree_bound_ineq_2 : (cubic_expansion_param N q d t : ℝ) * (scaled_product_param N q d t + 1) + triple_product_param N q d t + 1 ≤ degree_bound_exponent_witt_vector_filtration_2 N q d t := by
    exact_mod_cast h_product_bound
  have analytic_approx : (1 : ℝ) ≤ cubic_expansion_param N q d t := by
    have := counting_function_lower_bound_linear N q d t
    have h4 : 1 ≤ cubic_expansion_param N q d t := by omega
    exact_mod_cast h4
  have h_e_le_t : ((scaled_product_param N q d t * cubic_expansion_param N q d t : ℕ) : ℝ) = (scaled_product_param N q d t : ℝ) * cubic_expansion_param N q d t := by
    push_cast; ring
  refine add_mem ?_ ?_
  · have hx : map_stab p (fun _ : index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
        (X (index_type_injections.case_2 ρ₀, i)) *
        map_stab p (fun _ : index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X (index_type_injections.sc_nnreal, i)) ∈
        weight_le_submodule_graded_ideal_witt_constructions_2 p _ (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 2 := by
      have h := mul_mem_valuation_set_graded_ideal_witt_constructions_2 (variable_in_weighted_set_height_and_lattice_definitions (p := p) (K := probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
          (ι := index_type_injections N q d × Fin d) (squared_base_times_linear_param N q t) 1 (index_type_injections.case_2 ρ₀, i))
        (variable_in_weighted_set_height_and_lattice_definitions (p := p) (K := probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (ι := index_type_injections N q d × Fin d) (squared_base_times_linear_param N q t) 1
            (index_type_injections.sc_nnreal, i))
      refine valuation_set_monotone_in_gamma (le_of_eq ?_) h
      simp only [Pi.one_apply]; norm_num
    have hy : map_stab p (fun _ : index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
        (X (index_type_injections.n' ρ₀, i)) ∈
        weight_le_submodule_graded_ideal_witt_constructions_2 p _ (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 2 :=
      valuation_set_monotone_in_gamma (by simp only [Pi.one_apply]; norm_num)
          (variable_in_weighted_set_height_and_lattice_definitions (p := p) (K := probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (ι := index_type_injections N q d × Fin d)
              (squared_base_times_linear_param N q t) 1 _)
    have h_k_exists : X (variable_index_embedding_witt_vector_filtration_2 N q d t (index_type_injections.case_2 ρ₀, i)) ^ ((squared_base_times_linear_param N q t + 1) * W) *
        ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : Fin N => squared_base_times_linear_param N q t + 1) (witt_vector_linear_combination_witt_vector_filtration_2 p N q d (squared_base_times_linear_param N q t + 1) i a) P ∈
        weight_le_submodule_graded_ideal_witt_constructions_2 p _ (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 (((squared_base_times_linear_param N q t : ℝ) + 1) * γ + γ) := by
      refine valuation_set_monotone_in_gamma (le_of_eq ?_) (mul_mem_valuation_set_graded_ideal_witt_constructions_2
          (monomial_power_in_weighted_set (p := p) (K := probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (ι := index_type_injections N q d × Fin d) (squared_base_times_linear_param N q t) 1
        (index_type_injections.case_2 ρ₀, i) ((squared_base_times_linear_param N q t + 1) * W)) (evaluation_preserves_membership_witt_vector_filtration_2 N q d t hL i a
            (filter_bound_with_weight h_prime_bound)))
      have hp : (p : ℝ) ^ squared_base_times_linear_param N q t ≠ 0 := pow_ne_zero _
          (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
      rw [Pi.one_apply, Nat.cast_mul, h_w_eq_gamma]
      push_cast
      field_simp
    have hrel : map_stab p (fun _ : index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
        (X (index_type_injections.case_2 ρ₀, i)) *
        map_stab p (fun _ : index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X (index_type_injections.sc_nnreal, i)) -
        map_stab p (fun _ : index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X (index_type_injections.n' ρ₀, i)) ∈
        evaluation_submodule_bounded_height_framework p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (squared_base_times_linear_param N q t + 1) (grand_bound_to_the_eight N q d t u)
          (eval_witt_vector_polynomial_map p N q d t σ B h_lift_growth_bound M M₀ pair_element j₁ j₂ (squared_base_times_linear_param N q t + 1)) := by
      rw [← neg_sub]
      exact neg_mem (frobenius_n_difference_in_ideal N q d t u σ B h_lift_growth_bound M M₀ pair_element j₁ j₂ i ρ₀)
    have h := valuation_product_additive_threshold (diff_pow_mem_submodule_bound (by norm_num) hx hy h_k_exists hrel
        (cubic_expansion_param N q d t)) diophantine_approximation_property_main_result
    refine submodule_valuation_monotone_in_exponent ?_ h
    nlinarith [h_e_le_t, degree_bound_ineq_2, hγ, analytic_approx]
  · have pow_mem_result := pow_mem_valuation_set_graded_ideal_witt_constructions_2 (variable_in_weighted_set_height_and_lattice_definitions (p := p) (K := probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
        (ι := index_type_injections N q d × Fin d) (squared_base_times_linear_param N q t) 1 (index_type_injections.n' ρ₀, i)) (cubic_expansion_param N q d t)
    have h := valuation_product_additive_threshold pair_shift_succ (mul_mem_valuation_set_graded_ideal_witt_constructions_2 diophantine_approximation_property_main_result pow_mem_result)
    refine submodule_valuation_monotone_in_exponent ?_ h
    simp only [Pi.one_apply, mul_one, one_mul]
    nlinarith [h_e_le_t, degree_bound_ineq_2, hγ, analytic_approx]
end section_kronecker

section main

theorem polynomial_norm_ball_shift {m N : ℕ} {P' : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : Fin N => m + 1} {D L S0 w : ℝ}
    (c : Fin N → ℝ) (hP' : P' ∈ weight_eq_submodule p _ (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 D)
    (hfr : ∀ k, P' ∈ weight_ge_submodule_graded_ideal_witt_constructions_2 p _ (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (indicator_function_graded_ideal_witt_constructions {k}) L) (hD : D ≤ N * L + S0)
    (hc1 : ∀ k, c k ≤ 1) :
    P' ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun k => w + c k) (w * D + (L * ∑ k, c k + S0)) := by
  refine mem_closed_sublevel_iff.2 fun b hb => ?_
  have hd : ∀ k, L ≤ field_extension_degree p (indicator_function_graded_ideal_witt_constructions {k}) b := fun k => mem_closed_superlevel_iff.1 (hfr k) b hb
  have pairing_sum_eq_d : ∑ k, field_extension_degree p (indicator_function_graded_ideal_witt_constructions {k}) b = D := by
    rw [← mem_valuation_set_iff_val_eq.1 hP' b hb, weighted_sum_linearity_decomposition 1 b]
    simp
  rw [weighted_sum_linearity_decomposition]
  have hk : ∀ k, (w + c k) * field_extension_degree p (indicator_function_graded_ideal_witt_constructions {k}) b ≤
      w * field_extension_degree p (indicator_function_graded_ideal_witt_constructions {k}) b + (c k * L + (field_extension_degree p (indicator_function_graded_ideal_witt_constructions {k}) b - L)) :=
    fun k => by nlinarith [hd k, hc1 k]
  refine (Finset.sum_le_sum fun k _ => hk k).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, pairing_sum_eq_d, Finset.sum_add_distrib, ← Finset.sum_mul,
      Finset.sum_sub_distrib,
    pairing_sum_eq_d, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  nlinarith

theorem main_result_witt_vector (hL : witt_coeff_support_property) (hS : witt_coeff_valuation_pattern) (hR : wittr_vector_coefficient_support)
    (hT : teichmuller_ev_weighted_degree)
    (hF : wittr_matrix_inversion_evaluation) : approximation_existence_statement_witt_vector_filtration_2 := by
  intro N q d t u hN hd p _ hpk R _ σ B h_lift_growth_bound M M₀ pair_element j₁ j₂ det_bound_divisibility c h' hc hh' i a P γ hP hγ hfr
  classical
  by_cases hP0 : P = 0
  · refine ⟨0, Submodule.zero_mem _, Submodule.zero_mem _, ?_⟩
    rw [hP0, scaled_witt_vector_evaluation, map_zero, mul_zero, sub_zero]
    exact Submodule.zero_mem _
  obtain ⟨W, h_w_eq_gamma, hWs⟩ := hT p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) N (squared_base_times_linear_param N q t) P γ hP
  have h_w_eq_gamma := h_w_eq_gamma hP0
  have h_diag_bound : 0 ≤ γ := by
    obtain ⟨b, hb⟩ := Finset.nonempty_of_ne_empty (mt MvPolynomial.support_eq_empty.1 hP0)
    rw [← mem_valuation_set_iff_val_eq.1 hP b hb]
    exact finsupp_nonneg_degree_nonneg (fun _ => zero_le_one) b
  have fiber_count_indexed : ∀ f : Fin (scaled_product_param N q d t * cubic_expansion_param N q d t) → Fin d,
      ∑ ρ, (Finset.univ.filter fun k => f k = ρ).card = scaled_product_param N q d t * cubic_expansion_param N q d t := fun f => by
    rw [← Finset.card_eq_sum_card_fiberwise (fun k _ => Finset.mem_univ (f k))]
    simp
  have exists_rho_for_all_f : ∀ f : Fin (scaled_product_param N q d t * cubic_expansion_param N q d t) → Fin d, ∃ ρ,
      (squared_base_times_linear_param N q t + 1) * triple_product_param N q d t + cubic_expansion_param N q d t ≤ (Finset.univ.filter fun k => f k = ρ).card := by
    intro f
    by_contra hcon
    push_neg at hcon
    have h1 : ∑ ρ, (Finset.univ.filter fun k => f k = ρ).card <
        ∑ sum_bound_index : Fin d, ((squared_base_times_linear_param N q t + 1) * triple_product_param N q d t + cubic_expansion_param N q d t) :=
      Finset.sum_lt_sum_of_nonempty ⟨⟨0, hd⟩, Finset.mem_univ _⟩ fun ρ _ => hcon ρ
    rw [fiber_count_indexed f, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, counting_identity_product_expansion] at h1
    exact lt_irrefl _ h1
  choose ρ₀ h_q_pow_le_rho using exists_rho_for_all_f
  have he1 := counting_function_at_least_one N q t hd
  have heR : (0 : ℝ) < scaled_product_param N q d t := by exact_mod_cast he1
  have cumulative_implication : (4 : ℝ) + 4 * d * N ≤ cubic_expansion_param N q d t := by exact_mod_cast counting_function_lower_bound_linear N q d t
  have h_product_bound := combined_counting_upper_bound N q d t
  have degree_bound_ineq_2 : (cubic_expansion_param N q d t : ℝ) * (scaled_product_param N q d t + 1) + triple_product_param N q d t + 1 ≤ degree_bound_exponent_witt_vector_filtration_2 N q d t := by
    exact_mod_cast h_product_bound
  have gamma_bound : γ ≤ triple_product_param N q d t := hγ
  have h_scaled_cubic_eq : (triple_product_param N q d t : ℝ) = N * (scaled_offset N q t + offset_bound_height_and_lattice_definitions N q) * cubic_expansion_param N q d t := by
    unfold triple_product_param; push_cast; ring
  refine ⟨∑ f, constructed_polynomial_element p N q d t σ B h_lift_growth_bound M M₀ pair_element j₁ j₂ i (ρ₀ f)
    (fun ρ => (Finset.univ.filter fun k => f k = ρ).card) W a P, ?_, ?_, ?_⟩
  · refine Submodule.sum_mem _ fun f _ => ?_
    have ideal_restriction_norm_bound := module_membership_shift N q d t hL hR σ B h_lift_growth_bound M M₀ pair_element j₁ j₂ i (ρ₀ f) a P 1 1 (fun _ => 1) 2 1 1
      (((squared_base_times_linear_param N q t : ℝ) + 1) * γ) rfl (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => by norm_num)
          (by norm_num)
      (by norm_num) (fun l => by rw [Fin_cases_const_one]; simp) (by norm_num)
      (by rw [Fin_cases_const_one]; exact filter_bound_with_weight
            (evaluation_scales_bound hS (evaluation_preserves_module hL _ hP)))
    have h := weight_bound_of_constructed_element N q d t σ B h_lift_growth_bound M M₀ pair_element j₁ j₂ i (ρ₀ f) _ W a P 1 1 1 _
        (fun _ => rfl) rfl ideal_restriction_norm_bound (fiber_count_indexed f)
    refine valuation_set_monotone_in_gamma ?_ h
    have h_continuous : cubic_expansion_param N q d t ≤ (Finset.univ.filter fun k => f k = ρ₀ f).card := by have := h_q_pow_le_rho f; omega
    have h_prod_bound_3 : (squared_base_times_linear_param N q t + 1) * W ≤ p ^ squared_base_times_linear_param N q
        t * ((Finset.univ.filter fun k => f k = ρ₀ f).card - cubic_expansion_param N q d t) := by
      have h1 : (W : ℝ) ≤ triple_product_param N q d t * (p : ℝ) ^ squared_base_times_linear_param N q t := by
        rw [h_w_eq_gamma]; exact mul_le_mul_of_nonneg_right hγ (by positivity)
      have h_coeff_eq_3 : W ≤ triple_product_param N q d t * p ^ squared_base_times_linear_param N q t := by exact_mod_cast h1
      have h2 : (squared_base_times_linear_param N q t + 1) * triple_product_param N q d t ≤
          (Finset.univ.filter fun k => f k = ρ₀ f).card - cubic_expansion_param N q d t := by
        have := h_q_pow_le_rho f; omega
      calc (squared_base_times_linear_param N q t + 1) * W ≤ (squared_base_times_linear_param N q t + 1) * (triple_product_param N q d t * p ^ squared_base_times_linear_param N q t) :=
            Nat.mul_le_mul_left _ h_coeff_eq_3
        _ = p ^ squared_base_times_linear_param N q t * ((squared_base_times_linear_param N q t + 1) * triple_product_param N q d t) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ h2
    have from_membership := arithmetic_identity_for_exponents h_w_eq_gamma h_continuous h_prod_bound_3
    have e1 : ((p ^ squared_base_times_linear_param N q t * ((Finset.univ.filter fun k => f k = ρ₀ f).card - cubic_expansion_param N q d t) - (squared_base_times_linear_param N
        q t + 1) * W : ℕ) : ℝ) *
        (1 / (p : ℝ) ^ squared_base_times_linear_param N q t) = ((Finset.univ.filter fun k => f k = ρ₀ f).card : ℝ) - cubic_expansion_param
            N q d t -
          ((squared_base_times_linear_param N q t : ℝ) + 1) * γ := by rw [mul_one_div, from_membership]
    rw [e1]
    push_cast
    nlinarith [degree_bound_ineq_2, gamma_bound, h_diag_bound]
  · refine Submodule.sum_mem _ fun f _ => ?_
    set A : ℝ := ((quadratic_form_height_and_lattice_definitions N q d t : ℕ) : ℝ) with hA
    set t0 : ℝ := 1 / (2 * (scaled_product_param N q d t : ℝ)) with height_of_finite_family_nonneg
    have hA1 : (1 : ℝ) ≤ A := by
      have h : 1 ≤ quadratic_form_height_and_lattice_definitions N q d t := by unfold quadratic_form_height_and_lattice_definitions; omega
      rw [hA]; exact_mod_cast h
    have h_t0_linear_eq : t0 * scaled_product_param N q d t = 1 / 2 := by rw [height_of_finite_family_nonneg]; field_simp
    have h_t0_pos : 0 < t0 := by rw [height_of_finite_family_nonneg]; positivity
    set local_basis : ℝ := ((squared_base_times_linear_param N q t : ℝ) + 1) * (2 * A + t0) * γ +
      ((scaled_offset N q t : ℝ) * cubic_expansion_param N q d t * ∑ k, c (ρ₀ f) k + N * offset_bound_height_and_lattice_definitions N q * cubic_expansion_param N q d t) with h_common_denom
    have hP' := evaluation_preserves_module hL (inverse_matrix_witt_map p N q d σ B i (h_lift_growth_bound (ρ₀ f))) hP
    have h_lies_over : iterated_evaluation_map p N q d t σ B i (h_lift_growth_bound (ρ₀ f)) P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
        (Fin.cases (2 * A + t0) (fun k => 2 * A + c (ρ₀ f) k + t0) : Fin (N + 1) → ℝ) local_basis := by
      refine evaluation_with_finite_weight_transfer hS _ ?_
      have hw : (fun k : Fin N => (squared_base_times_linear_param N q t :
          ℝ) * (Fin.cases (2 * A + t0) (fun k => 2 * A + c (ρ₀ f) k + t0) :
          Fin (N + 1) → ℝ) 0 + (Fin.cases (2 * A + t0) (fun k => 2 * A + c (ρ₀ f) k + t0) :
              Fin (N + 1) → ℝ) k.succ) =
          fun k => ((squared_base_times_linear_param N q t : ℝ) + 1) * (2 * A + t0) + c (ρ₀ f) k := by
        funext k; simp only [Fin.cases_zero, Fin.cases_succ]; ring
      rw [hw]
      have h := polynomial_norm_ball_shift (w := ((squared_base_times_linear_param N q t : ℝ) + 1) * (2 * A + t0)) (c (ρ₀ f)) hP'
        (L := (scaled_offset N q t : ℝ) * cubic_expansion_param N q d t) (S0 := N * offset_bound_height_and_lattice_definitions N q * cubic_expansion_param N q d t)
        (fun k => by have := hfr (h_lift_growth_bound (ρ₀ f)) k; push_cast at this; exact this)
        (by rw [h_scaled_cubic_eq] at gamma_bound; nlinarith) (fun k => (hc (ρ₀ f) k).2)
      refine valuation_set_monotone_in_gamma (le_of_eq ?_) h
      rw [h_common_denom]
      try ring
    have ideal_restriction_norm_bound := module_membership_shift N q d t hL hR σ B h_lift_growth_bound M M₀ pair_element j₁ j₂ i (ρ₀ f) a P
      (fun x => node_weight_assignment N q d t c h' x.1) (2 * A + t0) (fun k => 2 * A + c (ρ₀ f) k + t0)
          (2 * A + t0 + 2) 2
      (2 * A + t0 - 2 * d * N) local_basis rfl (fun _ _ => rfl) (fun _ _ => rfl)
      (fun k => by linarith [(hc (ρ₀ f) k).2]) (le_refl _) (by linarith)
      (fun l => by
        rcases Fin.eq_zero_or_eq_succ l with rfl | ⟨k, rfl⟩
        · simp only [Fin.cases_zero]; nlinarith
              [Nat.cast_nonneg (α := ℝ) d, Nat.cast_nonneg (α := ℝ) N]
        · simp only [Fin.cases_succ]; linarith [(hc (ρ₀ f) k).1])
      (by nlinarith [Nat.cast_nonneg (α := ℝ) d, Nat.cast_nonneg (α := ℝ) N]) h_lies_over
    have h := weight_bound_of_constructed_element N q d t σ B h_lift_growth_bound M M₀ pair_element j₁ j₂ i (ρ₀ f) _ W a P
        (fun x => node_weight_assignment N q d t c h' x.1)
      (2 * A + t0) (3 * A - ((scaled_offset N q t : ℝ) * ∑ k, c (ρ₀ f) k + N * offset_bound_height_and_lattice_definitions N q) + t0) _
          (fun _ => rfl) rfl ideal_restriction_norm_bound (fiber_count_indexed f)
    refine valuation_set_monotone_in_gamma ?_ h
    rw [division_counting_identity N q t u hd h']
    have h_continuous : cubic_expansion_param N q d t ≤ (Finset.univ.filter fun k => f k = ρ₀ f).card := by have := h_q_pow_le_rho f; omega
    have h_prod_bound_3 : (squared_base_times_linear_param N q t + 1) * W ≤ p ^ squared_base_times_linear_param N q
        t * ((Finset.univ.filter fun k => f k = ρ₀ f).card - cubic_expansion_param N q d t) := by
      have h1 : (W : ℝ) ≤ triple_product_param N q d t * (p : ℝ) ^ squared_base_times_linear_param N q t := by
        rw [h_w_eq_gamma]; exact mul_le_mul_of_nonneg_right hγ (by positivity)
      have h_coeff_eq_3 : W ≤ triple_product_param N q d t * p ^ squared_base_times_linear_param N q t := by exact_mod_cast h1
      have h2 : (squared_base_times_linear_param N q t + 1) * triple_product_param N q d t ≤
          (Finset.univ.filter fun k => f k = ρ₀ f).card - cubic_expansion_param N q d t := by
        have := h_q_pow_le_rho f; omega
      calc (squared_base_times_linear_param N q t + 1) * W ≤ (squared_base_times_linear_param N q t + 1) * (triple_product_param N q d t * p ^ squared_base_times_linear_param N q t) :=
            Nat.mul_le_mul_left _ h_coeff_eq_3
        _ = p ^ squared_base_times_linear_param N q t * ((squared_base_times_linear_param N q t + 1) * triple_product_param N q d t) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ h2
    have from_membership := arithmetic_identity_for_exponents h_w_eq_gamma h_continuous h_prod_bound_3
    have e1 : ((p ^ squared_base_times_linear_param N q t * ((Finset.univ.filter fun k => f k = ρ₀ f).card - cubic_expansion_param N q d t) - (squared_base_times_linear_param N
        q t + 1) * W : ℕ) : ℝ) *
        ((2 * A + t0) / (p : ℝ) ^ squared_base_times_linear_param N q t) =
            (((Finset.univ.filter fun k => f k = ρ₀ f).card : ℝ) - cubic_expansion_param N q d t -
          ((squared_base_times_linear_param N q t : ℝ) + 1) * γ) * (2 * A + t0) := by rw [← from_membership]; ring
    rw [e1, h_common_denom, ← hA]
    push_cast
    have h_e_le_t : (scaled_product_param N q d t : ℝ) * cubic_expansion_param N q d t * t0 = cubic_expansion_param N q d t / 2 := by
      rw [mul_comm (scaled_product_param N q d t : ℝ), mul_assoc, mul_comm (scaled_product_param N q d t : ℝ) t0, h_t0_linear_eq]; ring
    linarith [h_e_le_t, cumulative_implication]
  · have morphism_evaluation_at_points : (∑ ρ, map_stab p (fun _ : index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
        (X (index_type_injections.case_2 ρ, i))) ^ (scaled_product_param N q d t * cubic_expansion_param N q d t) =
        ∑ f : Fin (scaled_product_param N q d t * cubic_expansion_param N q d t) → Fin d, ∏ ρ,
            map_stab p (fun _ : index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1)
          (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X (index_type_injections.case_2 ρ, i)) ^ (Finset.univ.filter fun k => f k = ρ).card := by
      rw [← Fin.prod_const, Finset.prod_univ_sum, Fintype.piFinset_univ]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [← Finset.prod_fiberwise Finset.univ f]
      refine Finset.prod_congr rfl fun ρ _ => ?_
      rw [Finset.prod_congr rfl (fun k hk => by rw [(Finset.mem_filter.1 hk).2]), Finset.prod_const]
    have fiber_product_construction : scaled_witt_vector_evaluation p N q d t (squared_base_times_linear_param N q t + 1) i a P - ∑ f,
        constructed_polynomial_element p N q d t σ B h_lift_growth_bound M M₀ pair_element j₁ j₂ i (ρ₀ f)
        (fun ρ => (Finset.univ.filter fun k => f k = ρ).card) W a P =
        (map_stab p (fun _ : index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
            (X (index_type_injections.constant_1, i)) ^ cubic_expansion_param N q d t -
          ((∑ ρ, map_stab p (fun _ : index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
              (X (index_type_injections.case_2 ρ, i))) ^
            scaled_product_param N q d t * map_stab p (fun _ : index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
              (X (index_type_injections.sc_nnreal, i))) ^ cubic_expansion_param N q d t) *
          ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : Fin N => squared_base_times_linear_param N q t + 1)
              (witt_vector_linear_combination_witt_vector_filtration_2 p N q d (squared_base_times_linear_param N q t + 1) i a) P +
        ∑ f : Fin (scaled_product_param N q d t * cubic_expansion_param N q d t) → Fin d,
          ((∏ ρ, map_stab p (fun _ : index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
            (X (index_type_injections.case_2 ρ, i)) ^ (Finset.univ.filter fun k => f k = ρ).card) *
            map_stab p (fun _ : index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X (index_type_injections.sc_nnreal, i)) ^
              cubic_expansion_param N q d t *
            ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : Fin N => squared_base_times_linear_param N q t + 1)
                (witt_vector_linear_combination_witt_vector_filtration_2 p N q d (squared_base_times_linear_param N q t + 1) i a) P -
          constructed_polynomial_element p N q d t σ B h_lift_growth_bound M M₀ pair_element j₁ j₂ i (ρ₀ f)
              (fun ρ => (Finset.univ.filter fun k => f k = ρ).card) W a P) := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul, ← morphism_evaluation_at_points, scaled_witt_vector_evaluation, mul_pow, ← pow_mul]
      ring
    rw [fiber_product_construction]
    refine add_mem ?_ (Submodule.sum_mem _ fun f _ =>
        main_inequality_witt_vector_bound N q d t u hL hS hF σ B h_lift_growth_bound M M₀ pair_element j₁ j₂ i
      (ρ₀ f) _ W a P γ (det_bound_divisibility i (h_lift_growth_bound (ρ₀ f))) hP h_diag_bound hγ h_w_eq_gamma hWs (h_q_pow_le_rho f) (fiber_count_indexed f))
    have hx : map_stab p (fun _ : index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X (index_type_injections.constant_1, i)) ∈
        weight_le_submodule_graded_ideal_witt_constructions_2 p _ (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 ((scaled_product_param N q d t : ℝ) + 1) :=
      valuation_set_monotone_in_gamma (by simp only [Pi.one_apply]; linarith)
          (variable_in_weighted_set_height_and_lattice_definitions (p := p) (K := probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (ι := index_type_injections N q d × Fin d)
              (squared_base_times_linear_param N q t) 1 _)
    have hs : ∑ ρ, map_stab p (fun _ : index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
        (X (index_type_injections.case_2 ρ, i)) ∈
        weight_le_submodule_graded_ideal_witt_constructions_2 p _ (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 1 := Submodule.sum_mem _ fun ρ _ =>
      valuation_set_monotone_in_gamma (by simp only [Pi.one_apply]; rfl)
          (variable_in_weighted_set_height_and_lattice_definitions (p := p) (K := probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (ι := index_type_injections N q d × Fin d)
              (squared_base_times_linear_param N q t) 1 _)
    have hy : (∑ ρ, map_stab p (fun _ : index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
        (X (index_type_injections.case_2 ρ, i))) ^ scaled_product_param N q d t *
          map_stab p (fun _ : index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X (index_type_injections.sc_nnreal, i)) ∈
        weight_le_submodule_graded_ideal_witt_constructions_2 p _ (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 ((scaled_product_param N q d t : ℝ) + 1) :=
      valuation_set_monotone_in_gamma (by simp only [Pi.one_apply, mul_one]; rfl)
        (mul_mem_valuation_set_graded_ideal_witt_constructions_2 (pow_mem_valuation_set_graded_ideal_witt_constructions_2 hs (scaled_product_param N q d t)) (variable_in_weighted_set_height_and_lattice_definitions (p := p) (K := probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
            (ι := index_type_injections N q d × Fin d) (squared_base_times_linear_param N q t) 1 (index_type_injections.sc_nnreal, i)))
    have h := diff_pow_mem_submodule_bound (by positivity) hx hy
        (evaluation_preserves_membership_witt_vector_filtration_2 N q d t hL i a (filter_bound_with_weight hP))
      (difference_in_ideal_membership N q d t u σ B h_lift_growth_bound M M₀ pair_element j₁ j₂ i) (cubic_expansion_param N q d t)
    refine submodule_valuation_monotone_in_exponent ?_ h
    nlinarith [degree_bound_ineq_2, gamma_bound, h_diag_bound]
end main

theorem main_result_witt_vector_unconditional : approximation_existence_statement_witt_vector_filtration_2 :=
  main_result_witt_vector main_result_27 main_approximation_theorem_polynomial_system_degree_bounds witt_vector_coefficient_support main_theorem_placeholder_polynomial_system_degree_bounds
      matrix_inverse_witt_evaluation_identity_height_and_lattice_definitions_3


end multivariate_polynomial_homogeneous.polynomial_system_degree_bounds.witt_vector_filtration_2
