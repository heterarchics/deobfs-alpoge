module
public import Proofs.coprime_factorization_bounds
public import Proofs.witt_truncation_properties
import Proofs.degree_shift_injectivity

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds_2
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

private theorem submodule_product_monotone_diophantine_approximation_bounds_3_2 {ι : Type} {K : Type} [Field K] {dep : ι → ℕ} {M N M' N' : Submodule K (computable_with_exp_bound K dep)}
    (hM : M ≤ M') (hN : N ≤ N') : M * N ≤ M' * N' :=
  Submodule.mul_le.2 fun m hm x hx => Submodule.mul_mem_mul (hM hm) (hN hx)

theorem reduce_monomial_mul {p : ℕ} [Fact p.Prime] {n R : ℕ} (hn : 1 ≤ n) (K : ℕ)
    (B : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (const_dep_two n)) :
    rename_algebra_hom p n R (map_stab p (const_dep_two n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X 1) ^ K * B) =
      map_stab p _ _ (MvPolynomial.map (Int.castRingHom _) (X (Sum.inl 1) : MvPolynomial (index_type_a_diophantine_approximation_bounds_3 R) ℤ)) ^ K *
        rename_algebra_hom p n R B := by
  have quadratic_form_real_part_nonnegativity : 0 < n := hn
  have hu : rename_algebra_hom p n R (map_stab p (const_dep_two n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X 1)) =
      map_stab p (fun _ : index_type_a_diophantine_approximation_bounds_3 R => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X (Sum.inl 1)) := by
    rw [map_stab, map_stab, aeval_X, aeval_X, weighted_degree_support.witt_vector_X_coeff (p := p) (dep := const_dep_two n) ⟨((1 : Fin 2), 0), quadratic_form_real_part_nonnegativity⟩,
      weighted_degree_support.witt_vector_X_coeff (p := p) (dep := fun _ : index_type_a_diophantine_approximation_bounds_3 R => n) ⟨((Sum.inl 1 : index_type_a_diophantine_approximation_bounds_3 R), 0), quadratic_form_real_part_nonnegativity⟩]
    simp only [map_pow, rename_algebra_hom]
    exact congrArg (· ^ p ^ (n - 1)) (rename_X _ _)
  rw [map_mul, map_pow, hu, map_X]

theorem main_auxiliary_existence_diophantine_approximation_bounds_3 (hS : approximation_existence_diophantine_approximation_bounds_3) (hY : submodule_membership_power) (hE : graded_component_membership_diophantine_approximation_bounds_3) (reduction_coordinate_height_dichotomy : product_membership_prop) (h5 : differential_membership_prop)
    {p : ℕ} [Fact p.Prime] {n d k R K g e t₀ ν : ℕ} {lam s M γ₁ : ℝ} {F : MvPolynomial (Fin 2) ℤ}
    {α β : Fin d → WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)} {Q : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (const_dep_two n)} {τ : index_type_a_diophantine_approximation_bounds_3 R → ℝ}
    (hn : 1 ≤ n) (hd : 1 ≤ d) (hF : F.IsHomogeneous d)
    (h_eval_factor : ∀ j < n, (witt_aeval_polynomial p n F).coeff j = (∏ i, witt_lifted_pair_product p n (α i) (β i)).coeff j)
    (hprim : ∀ i, (α i).coeff 0 ≠ 0 ∨ (β i).coeff 0 ≠ 0)
    (hind : ∀ i j, i ≠ j → (α i * β j - α j * β i).coeff 0 ≠ 0)
    (hQ : Q ∈ weight_eq_submodule p (const_dep_two n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 e)
    (nu_positive : ∀ i, Q ∈ ideal_from_witt_eval p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (const_dep_two n) n (witt_lifted_pair_product p n (α i) (β i)) ν)
    (hK : (d - 1) * (n + 2) * (t₀ + 1) ≤ K) (hk : K + e ≤ k) (h_intro_var_54 : R * (K + e) ≤ k) (ht₀ : 3 ≤ t₀) (is_homogeneous_3 : 0 ≤ lam) (hs : 0 ≤ s)
    (hM : 0 ≤ M) (h_det_eq_3 : M ≤ d * (1 + s)) (hτ : ∀ l, 0 ≤ τ l) (g_nonzero_tau : τ (Sum.inl 0) ≤ (1 + s) * lam)
    (hτ1 : τ (Sum.inl 1) ≤ (1 + s) * lam) (hτ2 : τ (Sum.inl 2) ≤ M * lam)
    (I : grid_index_type (const_dep_two n)) (hI : (t₀ : ℝ) + field_extension_degree p 1 I ≤ ν) :
    ∃ P ∈ null p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n k (map_homogeneous_poly p n R F) τ
        (gamma_sequence (lam * ((1 + s) * (K + e) - ((t₀ : ℝ) - 1) * ((1 + s) * d - M))) γ₁)
        (fun j f => map_stab p _ _ (MvPolynomial.map (Int.castRingHom _) (weight_polynomials R j f)) ^
          exponent_function_diophantine_approximation_bounds_3 R (n - 1) K g t₀ j f) 1,
      rename_algebra_hom p n R (map_stab p (const_dep_two n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X 1) ^ K * D p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) I Q) - P ∈
        evaluation_submodule_bounded_height_framework p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n (K + e) (map_homogeneous_poly p n R F) *
          weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : index_type_a_diophantine_approximation_bounds_3 R => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 (K + e) := by
  have h0 : ∀ l, 1 ≤ const_dep_two n l := fun _ => hn
  have total_degree_nonneg : 0 ≤ field_extension_degree p 1 I := finsupp_nonneg_degree_nonneg (fun _ => zero_le_one) I
  have hk' : (K : ℝ) + e ≤ k := by exact_mod_cast hk
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have h_analytic_5 : ∀ i, D p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) I Q ∈
      ideal_from_witt_eval p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (const_dep_two n) n (witt_lifted_pair_product p n (α i) (β i)) (t₀ : ℝ) := by
    intro i
    have := h5 p n (α i) (β i) Q ν ((ν : ℝ) - t₀) I (nu_positive i) (by linarith)
    rwa [sub_sub_cancel] at this
  have h_sigma_eval_sub : D p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) I Q ∈ weight_eq_submodule p (const_dep_two n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 ((e : ℝ) - field_extension_degree p 1 I) :=
    derivative_mem_valuation_set_graded_ideal_witt_constructions_3 I hQ
  have hA : map_stab p (const_dep_two n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X 1) ^ K * D p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) I Q ∈
      ideal_from_witt_eval p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (const_dep_two n) n (witt_aeval_polynomial p n F) (t₀ : ℝ) := by
    rw [truncation_well_defined h_eval_factor]
    have a6_ne_zero := reduction_coordinate_height_dichotomy p n d t₀ α β (D p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) I Q) ((e : ℝ) - field_extension_degree p 1 I) hn hd hprim hind h_sigma_eval_sub h_analytic_5
    rw [← Nat.sub_add_cancel hK, pow_add, mul_assoc]
    exact Ideal.mul_mem_left _ _ a6_ne_zero
  have y_hyp : map_stab p (const_dep_two n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X 1) ^ K ∈ weight_eq_submodule p (const_dep_two n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 (K : ℝ) := by
    rw [← map_pow]
    exact algebra_map_homogeneous_degree_bound h0 (isHomogeneous_X_pow _ _)
  have submatrix_from_rows := mul_mem_valuation_set_graded_ideal_witt_constructions_4 y_hyp h_sigma_eval_sub
  obtain ⟨P, hP, hR⟩ := hS p n d (K + e) t₀ R F _ _ lam s M τ hn hd hF submatrix_from_rows (by push_cast; linarith) hA is_homogeneous_3 hs hM
    h_det_eq_3 hτ g_nonzero_tau hτ1 hτ2
  rw [Nat.cast_add] at hP hR
  obtain ⟨hP', p_eq_maximal_ideal⟩ := Submodule.mem_inf.1 hP
  obtain ⟨hP1, h_mem_inf_right⟩ := Submodule.mem_inf.1 hP'
  refine ⟨P, ?_, hR⟩
  have h_degree_bound_16 : P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : index_type_a_diophantine_approximation_bounds_3 R => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 (k : ℝ) :=
    mem_closed_sublevel_iff.2 fun a ha => (mem_closed_sublevel_iff.1 hP1 a ha).trans hk'
  have h_e_bounded : (K : ℝ) + ((e : ℝ) - field_extension_degree p 1 I) ≤ (K : ℝ) + e := by linarith
  have symplectic_period_result : P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : index_type_a_diophantine_approximation_bounds_3 R => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) τ
      (lam * ((1 + s) * ((K : ℝ) + e) - ((t₀ : ℝ) - 1) * ((1 + s) * d - M))) :=
    mem_closed_sublevel_iff.2 fun a ha => (mem_closed_sublevel_iff.1 h_mem_inf_right a ha).trans (mul_le_mul_of_nonneg_left
      (sub_le_sub_right (mul_le_mul_of_nonneg_left h_e_bounded (by linarith)) _) is_homogeneous_3)
  have intro_hypothesis_9 : rename_algebra_hom p n R (map_stab p (const_dep_two n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X 1) ^ K * D p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) I Q) - P ∈
      evaluation_submodule_bounded_height_framework p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n k (map_homogeneous_poly p n R F) * weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : index_type_a_diophantine_approximation_bounds_3 R => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 k :=
    submodule_product_monotone_diophantine_approximation_bounds_3_2 (witt_function_monotone_in_k _ hk) (fun x hx => mem_closed_sublevel_iff.2 fun a ha => (mem_closed_sublevel_iff.1 hx a ha).trans hk') hR
  have hB : rename_algebra_hom p n R (D p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) I Q) ∈
      weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : index_type_a_diophantine_approximation_bounds_3 R => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 ((k - K : ℕ) : ℝ) := by
    have hle : (e : ℝ) - field_extension_degree p 1 I ≤ ((k - K : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega)]
      linarith
    exact witt_filtration_valuation_bound.witt_vector_rename_preserves_valuation_bound (φ := embed_fin2 R) (fun _ => rfl)
      (mem_closed_sublevel_iff.2 fun a ha => (mem_valuation_set_iff_val_eq.1 h_sigma_eval_sub a ha).le.trans hle)
  have h_u0_le_u : P ∈ (Submodule.span (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
      {map_stab p _ _ (MvPolynomial.map (Int.castRingHom _) (X (Sum.inl 3) : MvPolynomial (index_type_a_diophantine_approximation_bounds_3 R) ℤ)) ^ K} ⊔
        evaluation_submodule_bounded_height_framework p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n k (map_homogeneous_poly p n R F)) * weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : index_type_a_diophantine_approximation_bounds_3 R => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 k := by
    have h1 := hY p n k R K F _ hn (by omega) hB
    rw [← reduce_monomial_mul hn] at h1
    have h2 := sub_mem h1 (submodule_product_monotone_diophantine_approximation_bounds_3_2 le_sup_right le_rfl intro_hypothesis_9)
    rwa [sub_sub_cancel] at h2
  have hg : ((t₀ - 2 : ℕ) : ℝ) + 1 = (t₀ : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  have h_deg_le : P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : index_type_a_diophantine_approximation_bounds_3 R => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 ((K : ℝ) + e) ⊓
      weight_ge_submodule_graded_ideal_witt_constructions_2 p (fun _ : index_type_a_diophantine_approximation_bounds_3 R => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (indicator_at_two R) (((t₀ - 2 : ℕ) : ℝ) + 1) := by
    rw [hg]
    exact Submodule.mem_inf.2 ⟨hP1, p_eq_maximal_ideal⟩
  have desc_factor : ∀ e' : Fin R, ((e' : ℕ) + 1 : ℝ) * ((K : ℝ) + e) ≤ k := fun e' => by
    have h1 : ((e' : ℕ) + 1) * (K + e) ≤ k := (Nat.mul_le_mul_right _ e'.isLt).trans h_intro_var_54
    exact_mod_cast h1
  refine Submodule.mem_sup_right (Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨h_degree_bound_16, symplectic_period_result⟩,
    (Submodule.mem_iInf _).2 (Sum.forall.2 ⟨Fin.forall_fin_two.2 ⟨?_, ?_⟩, fun e' => ?_⟩)⟩)
  · exact submodule_product_monotone_diophantine_approximation_bounds_3_2 le_sup_left le_rfl h_u0_le_u
  · have hU : map_stab p (fun _ : index_type_a_diophantine_approximation_bounds_3 R => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
        (MvPolynomial.map (Int.castRingHom _) (weight_polynomials R 0 (Sum.inl 1))) ^
          exponent_function_diophantine_approximation_bounds_3 R (n - 1) K g t₀ 0 (Sum.inl 1) = 1 := pow_zero _
    have h1 := Submodule.mul_mem_mul (Submodule.mem_span_singleton_self
      (1 : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : index_type_a_diophantine_approximation_bounds_3 R => n)) h_degree_bound_16
    rw [one_mul] at h1
    simp only [hU]
    exact submodule_product_monotone_diophantine_approximation_bounds_3_2 (le_sup_left.trans le_sup_left) le_rfl h1
  · exact submodule_product_monotone_diophantine_approximation_bounds_3_2 le_sup_left le_rfl (hE p n k R F (t₀ - 2) e' _ P hn (desc_factor e') h_deg_le)

end bounded_height_framework.diophantine_approximation_bounds_2
