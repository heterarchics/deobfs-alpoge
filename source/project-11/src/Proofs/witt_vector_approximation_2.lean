import Proofs.witt_vector_factorization_2
import Proofs.graded_ideal_witt_constructions
import Proofs.frobenius_lift_filtration
import Proofs.witt_vector_valuation_rename

section

noncomputable section
namespace multivariate_polynomial_homogeneous.liouville_witt_cardinality
open bounded_height_framework bounded_height_framework.diophantine_approximation_bounds_2
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

private theorem witt_vector_coeff_agrees_truncation {ι : Type} {p : ℕ} [Fact p.Prime] {K : Type} [Field K]
    {dep : ι → ℕ}
    {n : ℕ} {f g : WittVector p (computable_with_exp_bound K dep)} (h : ∀ j < n, f.coeff j = g.coeff j) (t : ℝ) :
    ideal_from_witt_vector_evaluation p K dep n f t = ideal_from_witt_vector_evaluation p K dep n g t := by
  have he : ev K (fun _ : Unit => n) (fun _ => f) = ev K (fun _ : Unit => n) (fun _ => g) :=
    MvPolynomial.algHom_ext fun v => by
      simp only [ev, aeval_X]
      exact h v.1.2 v.2
  rw [ideal_from_witt_vector_evaluation, ideal_from_witt_vector_evaluation, he]

private theorem ball_monotonicity {ι : Type} {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {dep : ι → ℕ}
    {ω : ι → ℝ} {γ γ' : ℝ} (h : γ ≤ γ') {Q : computable_with_exp_bound K dep}
        (hQ : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω γ) : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω γ' :=
  mem_closed_sublevel_iff.2 fun a ha => (mem_closed_sublevel_iff.1 hQ a ha).trans h

private theorem witt_norm_monotone_level {ι κ : Type} {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n k k' : ℕ}
    (r : witt_vector_family p κ (computable_with_exp_bound K fun _ : ι => n)) (h : k ≤ k') : evaluation_submodule_bounded_height_framework p K n k r ≤ evaluation_submodule_bounded_height_framework p K n k' r := by
  have hk : (k : ℝ) ≤ k' := by exact_mod_cast h
  exact Submodule.map_mono (inf_le_inf_left _ fun x hx => ball_monotonicity hk hx)

private theorem submodule_product_monotone_liouville_witt_cardinality {ι : Type} {K : Type} [Field K] {dep : ι → ℕ}
    {M N M' N' : Submodule K (computable_with_exp_bound K dep)}
    (hM : M ≤ M') (hN : N ≤ N') : M * N ≤ M' * N' :=
  Submodule.mul_le.2 fun m hm x hx => Submodule.mul_mem_mul (hM hm) (hN hx)

private theorem teichmuller_power_identity_liouville_witt_cardinality {p : ℕ} [Fact p.Prime] {n : ℕ} (K : ℕ) :
    rename_witt_vector_algebra_map p n (map_stab p (const_dep_two n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X 1) ^ K) =
      map_stab p (fun _ : Fin 3 => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X 1) ^ K := by
  have hu : rename_witt_vector_algebra_map p n ((teichm_ller_lift p (const_dep_two n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1).coeff 0) =
      (teichm_ller_lift p (fun _ : Fin 3 => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1).coeff 0 := by
    have := congrArg (fun w => WittVector.coeff w 0)
      (witt_filtration_valuation_bound.witt_vector_map_rename_coeff (p := p) (K := probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (φ := Fin.castSucc)
        (dep := fun _ : Fin 3 => n) (h_dep := const_dep_two n) (fun _ => rfl) 1)
    simp only [WittVector.map_coeff] at this
    exact this
  rw [map_pow, map_stab, map_stab, aeval_X, aeval_X, map_pow, hu]

theorem main_approximation_existence_liouville_witt_cardinality (hS : approximation_property_liouville_witt_cardinality) (reduction_coordinate_height_dichotomy : product_ideal_membership_liouville_witt_cardinality)
    (h5 : derivative_ideal_shift) {p : ℕ} [Fact p.Prime]
    {n d k K g e t₀ ν : ℕ} {κ lam s γ₁ : ℝ} {F : MvPolynomial (Fin 2) ℤ}
    {α β : Fin d → WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)} {Q : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (const_dep_two n)} {τ : Fin 3 → ℝ}
    (hn : 1 ≤ n) (hd : 1 ≤ d) (hF : F.IsHomogeneous d)
    (h_eval_factor : ∀ j < n, (aeval_witt_vector_polynomial p n F).coeff j = (∏ i, witt_vector_pair_product p n (α i) (β i)).coeff j)
    (hprim : ∀ i, (α i).coeff 0 ≠ 0 ∨ (β i).coeff 0 ≠ 0)
    (hind : ∀ i j, i ≠ j → (α i * β j - α j * β i).coeff 0 ≠ 0)
    (hQ : Q ∈ weight_eq_submodule p (const_dep_two n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 e)
    (nu_positive : ∀ i, Q ∈ ideal_from_witt_vector_evaluation p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (const_dep_two n) n (witt_vector_pair_product p n (α i) (β i)) ν)
    (hK : (d - 1) * (n + 2) * (t₀ + 1) ≤ K) (hk : K + e ≤ k) (hκ : 0 ≤ κ) (is_homogeneous_2 : 0 ≤ lam)
        (hs : 0 ≤ s)
    (g_nonzero_tau : 0 ≤ τ 0) (tau_nonneg : τ 0 ≤ (1 + s) * lam) (hτ1 : 0 ≤ τ 1) (h_tau_exists : τ 1 ≤ (1 + s) * lam)
    (hτ2 : 0 ≤ τ 2) (h_adjoin_ext : τ 2 ≤ (d * (1 + s) - κ) * lam)
    (I : grid_index_type (const_dep_two n)) (hI : (t₀ : ℝ) + field_extension_degree p 1 I ≤ ν) :
    ∃ P ∈ null p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n k (witt_vector_polynomial_from_integer_poly p n F) τ
        (gamma_sequence (lam * ((1 + s) * (K + e) - κ * ((t₀ : ℝ) - 1))) γ₁)
            (fun j f => map_stab p _ _ (MvPolynomial.map (Int.castRingHom _) (poly_shift_sequence j f)) ^ exponent_sequence K
            g j f) 1,
      rename_witt_vector_algebra_map p n
          (map_stab p (const_dep_two n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X 1) ^ K * D p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) I Q) - P ∈
        evaluation_submodule_bounded_height_framework p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n (K + e) (witt_vector_polynomial_from_integer_poly p n F) * weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : Fin 3 => n)
            (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 (K + e) := by
  have h0 : ∀ l, 1 ≤ const_dep_two n l := fun _ => hn
  have total_degree_nonneg : 0 ≤ field_extension_degree p 1 I := finsupp_nonneg_degree_nonneg (fun _ => zero_le_one) I
  have hk' : (K : ℝ) + e ≤ k := by exact_mod_cast hk
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have h_analytic_2 : ∀ i, D p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) I Q ∈
      ideal_from_witt_vector_evaluation p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (const_dep_two n) n (witt_vector_pair_product p n (α i) (β i)) (t₀ : ℝ) := by
    intro i
    have := h5 p n (α i) (β i) Q ν ((ν : ℝ) - t₀) I (nu_positive i) (by linarith)
    rwa [sub_sub_cancel] at this
  have h_sigma_eval_sub : D p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) I Q ∈ weight_eq_submodule p (const_dep_two n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 ((e : ℝ) - field_extension_degree p 1 I) :=
    derivative_mem_valuation_set_graded_ideal_witt_constructions_3 I hQ
  have hA : map_stab p (const_dep_two n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X 1) ^ K * D p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) I Q ∈
      ideal_from_witt_vector_evaluation p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (const_dep_two n) n (aeval_witt_vector_polynomial p n F) (t₀ : ℝ) := by
    rw [witt_vector_coeff_agrees_truncation h_eval_factor]
    have a6_ne_zero := reduction_coordinate_height_dichotomy p n d t₀ α β (D p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) I Q)
        ((e : ℝ) - field_extension_degree p 1 I) hn hd hprim hind h_sigma_eval_sub h_analytic_2
    rw [← Nat.sub_add_cancel hK, pow_add, mul_assoc]
    exact Ideal.mul_mem_left _ _ a6_ne_zero
  have y_hyp : map_stab p (const_dep_two n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X 1) ^ K ∈ weight_eq_submodule p (const_dep_two n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1
      (K : ℝ) := by
    rw [← map_pow]
    exact algebra_map_homogeneous_degree_bound h0 (isHomogeneous_X_pow _ _)
  have submatrix_from_rows := mul_mem_valuation_set_graded_ideal_witt_constructions_4 y_hyp h_sigma_eval_sub
  obtain ⟨P, hP, hR⟩ := hS p n d (K + e) t₀ F _ _ κ lam s τ hn hF submatrix_from_rows
      (by push_cast; linarith) hA hκ is_homogeneous_2 hs
    g_nonzero_tau tau_nonneg hτ1 h_tau_exists hτ2 h_adjoin_ext
  rw [Nat.cast_add] at hP
  have h_e_bounded : (K : ℝ) + ((e : ℝ) - field_extension_degree p 1 I) ≤ (K : ℝ) + e := by linarith
  refine ⟨P, ?_, submodule_product_monotone_liouville_witt_cardinality le_rfl (fun x hx => ball_monotonicity h_e_bounded hx) hR⟩
  have h_degree_bound_7 : P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : Fin 3 => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 (k : ℝ) :=
    ball_monotonicity hk' (Submodule.mem_inf.1 hP).1
  have hE : (1 + s) * ((K : ℝ) + ((e : ℝ) - field_extension_degree p 1 I)) ≤ (1 + s) * ((K : ℝ) + e) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have symplectic_period_result : P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : Fin 3 => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) τ
      (lam * ((1 + s) * ((K : ℝ) + e) - κ * ((t₀ : ℝ) - 1))) :=
    ball_monotonicity (mul_le_mul_of_nonneg_left (by linarith) is_homogeneous_2) (Submodule.mem_inf.1 hP).2
  have valuation_descend : rename_witt_vector_algebra_map p n (D p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) I Q) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : Fin 3 => n)
      (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 (k : ℝ) :=
    witt_filtration_valuation_bound.witt_vector_rename_preserves_valuation_bound (φ := Fin.castSucc) (fun _ => rfl)
      (ball_monotonicity (by linarith) (mem_closed_sublevel_iff.2 fun a ha => (mem_valuation_set_iff_val_eq.1 h_sigma_eval_sub a ha).le))
  have hcases : ∀ (M : Submodule (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : Fin 3 => n))
      (u : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : Fin 3 => n),
      (u = map_stab p (fun _ : Fin 3 => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X 1) ^ K ∨ u = 1) →
      P ∈ (Submodule.span (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) {u} ⊔ evaluation_submodule_bounded_height_framework p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n k
          (witt_vector_polynomial_from_integer_poly p n F) ⊔ M) *
        weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : Fin 3 => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 (k : ℝ) := by
    intro M u hu
    rcases hu with rfl | rfl
    · have h1 : rename_witt_vector_algebra_map p n
        (map_stab p (const_dep_two n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X 1) ^ K * D p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) I Q) ∈
          (Submodule.span (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) {map_stab p (fun _ : Fin 3 => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X 1) ^ K} ⊔
            evaluation_submodule_bounded_height_framework p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n k (witt_vector_polynomial_from_integer_poly p n F) ⊔ M) * weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : Fin 3 => n)
                (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 (k : ℝ) := by
        rw [map_mul, teichmuller_power_identity_liouville_witt_cardinality]
        exact submodule_product_monotone_liouville_witt_cardinality (le_sup_left.trans le_sup_left) le_rfl
          (Submodule.mul_mem_mul (Submodule.mem_span_singleton_self _) valuation_descend)
      have h2 : rename_witt_vector_algebra_map p n
          (map_stab p (const_dep_two n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X 1) ^ K * D p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) I Q) - P ∈
          (Submodule.span (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) {map_stab p (fun _ : Fin 3 => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X 1) ^ K} ⊔
            evaluation_submodule_bounded_height_framework p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n k (witt_vector_polynomial_from_integer_poly p n F) ⊔ M) * weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : Fin 3 => n)
                (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 (k : ℝ) :=
        submodule_product_monotone_liouville_witt_cardinality
            ((witt_norm_monotone_level (witt_vector_polynomial_from_integer_poly p n F) hk).trans (le_sup_right.trans le_sup_left))
          (fun x hx => ball_monotonicity (h_e_bounded.trans hk') hx) hR
      have h3 := sub_mem h1 h2
      rwa [sub_sub_cancel] at h3
    · have := Submodule.mul_mem_mul
        (Submodule.mem_span_singleton_self (1 : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : Fin 3 => n)) h_degree_bound_7
      rw [one_mul] at this
      exact submodule_product_monotone_liouville_witt_cardinality (le_sup_left.trans le_sup_left) le_rfl this
  first | simp only [null] | skip
  refine Submodule.mem_sup_right
      (Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨h_degree_bound_7, symplectic_period_result⟩, (Submodule.mem_iInf _).2 fun f => ?_⟩)
  refine hcases _ _ ?_
  fin_cases f <;> simp [poly_shift_sequence, exponent_sequence]

end multivariate_polynomial_homogeneous.liouville_witt_cardinality
