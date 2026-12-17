module
public import Proofs.diophantine_approx_bounds_2
public import Proofs.diophantine_approx_monomial
public import Proofs.witt_vector_valuation_rename
import Proofs.degree_shift_injectivity

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds_2
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

private theorem witt_norm_monotone_level {ι κ : Type} {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n k k' : ℕ}
    (r : tree_truncation_data p κ (computable_with_exp_bound K fun _ : ι => n)) (h : k ≤ k') : evaluation_submodule_bounded_height_framework p K n k r ≤ evaluation_submodule_bounded_height_framework p K n k' r := by
  unfold evaluation_submodule_bounded_height_framework
  refine Submodule.map_mono (inf_le_inf_left _ fun Q hQ => mem_closed_sublevel_iff.2 fun a ha => (mem_closed_sublevel_iff.1 hQ a ha).trans ?_)
  exact_mod_cast h

private theorem filtration_monotone_in_bound {ι : Type} {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {dep : ι → ℕ} {ω : ι → ℝ}
    {γ γ' : ℝ} (h : γ ≤ γ') : weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω γ ≤ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω γ' :=
  fun _ hQ => mem_closed_sublevel_iff.2 fun a ha => (mem_closed_sublevel_iff.1 hQ a ha).trans h

private theorem submodule_product_monotone_valuation_set_filtration_properties {A : Type} [CommSemiring A] {R : Type} [Semiring R] [Algebra A R]
    {M M' N N' : Submodule A R} (hM : M ≤ M') (hN : N ≤ N') {x : R} (hx : x ∈ M * N) : x ∈ M' * N' :=
  have h : M * N ≤ M' * N' := mul_le_mul' hM hN
  h hx

private theorem homogeneous_poly_eval_root (hMin : coprime_divisibility_property) (h_intro_var_2 : factorization_coprime_decomposition_diophantine_approximation_bounds_3_2) (matrix_reduction : bounded_counting_property_diophantine_approximation_bounds_3_2) (computable_expression : pairwise_coprime_components)
    {d r : ℕ} {F : MvPolynomial (Fin 2) ℤ} {x y : ℤ} (hF : F.IsHomogeneous d) (hr : 2 ≤ r) (hy : 0 < y)
    (hxy : IsCoprime x y) (hm : eval_two_var F x y ≠ 0) (ha₀ : eval_two_var F 1 0 ≠ 0) (j : index_type_b_diophantine_approximation_bounds_3 (r ^ 2 + 1)) :
    eval (evaluation_point_diophantine_approximation_bounds_3 r F x y) (constraint_polynomials_diophantine_approximation_bounds_3 F (r ^ 2 + 1) j) = 0 := by
  rcases j with j | j
  · fin_cases j
    · show eval (evaluation_point_diophantine_approximation_bounds_3 r F x y) (X (Sum.inl 2) - rename (embed_fin2 (r ^ 2 + 1)) F) = 0
      rw [map_sub, eval_X, eval_rename]
      have hz : evaluation_point_diophantine_approximation_bounds_3 r F x y ∘ embed_fin2 (r ^ 2 + 1) = ![x, y] := by
        funext i
        fin_cases i <;> rfl
      rw [hz]
      exact sub_self (eval_two_var F x y)
    · show eval (evaluation_point_diophantine_approximation_bounds_3 r F x y) (X (Sum.inl 1) - X (Sum.inl 3) * X (Sum.inl 4)) = 0
      rw [map_sub, map_mul, eval_X, eval_X, eval_X]
      have hs := (h_intro_var_2 (eval_two_var F 1 0) y (eval_two_var F x y) ha₀ hy.ne' hm
        fun l k hl h1 h2 => hMin d F x y l k hF hxy hl h1 h2).1
      show y - (coprime_part (eval_two_var F 1 0) y (eval_two_var F x y) : ℤ) * (common_divisor_part (eval_two_var F 1 0) y (eval_two_var F x y) : ℤ) = 0
      rw [← Nat.cast_mul, hs, Int.natAbs_of_nonneg hy.le, sub_self]
  · show eval (evaluation_point_diophantine_approximation_bounds_3 r F x y) (X (Sum.inl 2) - X (Sum.inr (j, 0)) ^ (j : ℕ) * X (Sum.inr (j, 1))) = 0
    rw [map_sub, map_mul, map_pow, eval_X, eval_X, eval_X]
    have hd := (computable_expression matrix_reduction r (eval_two_var F 1 0) y (eval_two_var F x y) hr hm).1 j
    have hd' : ((filtered_prime_power r j (eval_two_var F 1 0) y (eval_two_var F x y) : ℤ) ^ (j : ℕ)) ∣ eval_two_var F x y := by
      rw [← Nat.cast_pow]
      exact Int.natCast_dvd.2 hd
    show eval_two_var F x y - (filtered_prime_power r j (eval_two_var F 1 0) y (eval_two_var F x y) : ℤ) ^ (j : ℕ) *
      (eval_two_var F x y / (filtered_prime_power r j (eval_two_var F 1 0) y (eval_two_var F x y) : ℤ) ^ (j : ℕ)) = 0
    rw [Int.mul_ediv_cancel' hd', sub_self]

private theorem nonzero_poly_lower_bound {F : MvPolynomial (Fin 2) ℤ} (hF : F ≠ 0) : 1 ≤ continuity_law_structure F := by
  obtain ⟨m, hm⟩ := MvPolynomial.ne_zero_iff.1 hF
  have h1 : (1 : ℝ) ≤ |(F.coeff m : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hm
  exact h1.trans (Finset.single_le_sum (f := fun m => |(F.coeff m : ℝ)|) (fun _ _ => abs_nonneg _)
    (mem_support_iff.2 hm))

theorem main_lemma_implication_conclusion : main_lemma_implication := by
  intro volume_zero log_height_bound_6 hS hY hE morphism_evaluation_at_points h_coeff_2 matrix_reduction h_intro_var_2 computable_expression hMin d k r ν e h hd hν h5 z_sub_x_ne_zero hr h_intro_var_54 he F hF ha₀
  have hW : diophantine_approximation_bounds_2.wt 1 1 = 1 := by
    funext i
    fin_cases i <;> rfl
  have matrix_step_data : matrix_step_function_data_structure 1 1 d F := ⟨one_pos, le_rfl, Nat.coprime_one_left 1, by omega, hW ▸ hF.1, hF.2, Or.inl ⟨rfl, rfl⟩⟩
  obtain ⟨D, hD0, h_analytic_5, h_valuation_bound_6⟩ := volume_zero 1 1 d F matrix_step_data
  refine ⟨D, hD0, ?_, ?_⟩
  · have hF0 : F ≠ 0 := by
      rintro rfl
      exact ha₀ (by simp [eval_two_var])
    have complexification_tensor_lift := nonzero_poly_lower_bound hF0
    have l_pos : 0 ≤ Real.log (continuity_law_structure F) := Real.log_nonneg complexification_tensor_lift
    rw [max_eq_right complexification_tensor_lift] at h_analytic_5
    have truncated_lemma : ((8 * d * (d + 1) : ℕ) : ℝ) ≤ k := by exact_mod_cast z_sub_x_ne_zero
    push_cast at truncated_lemma
    have moller_character_formula : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    refine h_analytic_5.trans ?_
    nlinarith [mul_le_mul_of_nonneg_right truncated_lemma (by linarith : (0 : ℝ) ≤ 1 + Real.log (continuity_law_structure F)), mul_nonneg moller_character_formula l_pos,
      mul_nonneg (mul_nonneg moller_character_formula moller_character_formula) l_pos]
  intro x y hx hy hxy hm p hpf hkp hpd lam s M τ is_homogeneous_3 hs hM h_det_eq_3 hτ g_nonzero_tau hτ1 hτ2
  have contrapositive_vanishing_witt_vector : (d + ν + 2) ^ 3 + e ≤ k := le_trans (Nat.le_mul_of_pos_left _ (by positivity)) h_intro_var_54
  have h_field_le : (d + ν + 2) ^ 3 ≤ k := by omega
  have k_plus_e_pos : (((d + ν + 2) ^ 3 + e : ℕ) : ℝ) ≤ k := by exact_mod_cast contrapositive_vanishing_witt_vector
  have p_ge_five : (d + ν + 2) ^ 5 < p := lt_of_le_of_lt h5 hkp
  have factorial_smul_divided_power : d < p := by nlinarith
  have h_dvd_discr : ¬ (p : ℤ) ∣ D := fun h' => hpd (dvd_mul_of_dvd_right h' _)
  have pm_intertwining : ¬ (p : ℤ) ∣ x * y * eval_two_var F x y := fun h' => hpd (dvd_mul_of_dvd_left h' _)
  obtain ⟨E, B, h_e_eq_zero, hB, h_a_2, a_pow_n_minus_one_bound, h_remainder_14⟩ :=
    log_height_bound_6 p d ν F x y hF (by omega) (by omega) p_ge_five (h_valuation_bound_6 p hpf h_dvd_discr factorial_smul_divided_power) pm_intertwining
  have energy_eq : E ≤ (((d + ν + 2) ^ 3 : ℕ) : ℝ) + e := by
    push_cast
    linarith
  have desc_factor : E ≤ (((d + ν + 2) ^ 3 + e : ℕ) : ℝ) := by
    push_cast at energy_eq ⊢
    linarith
  obtain ⟨P, hP, hR⟩ := hS p 2 d ((d + ν + 2) ^ 3 + e) ν (r ^ 2 + 1) F _ E lam s M τ (by norm_num) (by omega) hF.1 h_a_2
    desc_factor a_pow_n_minus_one_bound is_homogeneous_3 hs hM h_det_eq_3 hτ g_nonzero_tau hτ1 hτ2
  obtain ⟨hP', p_eq_maximal_ideal⟩ := Submodule.mem_inf.1 hP
  obtain ⟨hP1, h_mem_inf_right⟩ := Submodule.mem_inf.1 hP'
  have h_degree_bound_16 : P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : index_type_a_diophantine_approximation_bounds_3 (r ^ 2 + 1) => 2) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 (k : ℝ) := filtration_monotone_in_bound k_plus_e_pos hP1
  have symplectic_period_result : P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : index_type_a_diophantine_approximation_bounds_3 (r ^ 2 + 1) => 2) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) τ
      (lam * ((1 + s) * ((((d + ν + 2) ^ 3 : ℕ) : ℝ) + e) - ((ν : ℝ) - 1) * ((1 + s) * d - M))) :=
    filtration_monotone_in_bound (mul_le_mul_of_nonneg_left
      (sub_le_sub_right (mul_le_mul_of_nonneg_left energy_eq (by linarith)) _) is_homogeneous_3) h_mem_inf_right
  have rename_in_kernel : rename_algebra_hom p 2 (r ^ 2 + 1) (map_stab p (const_dep_two 2) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X 1) ^ ((d + ν + 2) ^ 3) * B) - P ∈
      evaluation_submodule_bounded_height_framework p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 2 k (map_homogeneous_poly p 2 (r ^ 2 + 1) F) *
        weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : index_type_a_diophantine_approximation_bounds_3 (r ^ 2 + 1) => 2) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 k :=
    submodule_product_monotone_valuation_set_filtration_properties (witt_norm_monotone_level _ contrapositive_vanishing_witt_vector) (filtration_monotone_in_bound k_plus_e_pos) hR
  have hb_cast_k : rename_algebra_hom p 2 (r ^ 2 + 1) B ∈
      weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : index_type_a_diophantine_approximation_bounds_3 (r ^ 2 + 1) => 2) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 ((k - (d + ν + 2) ^ 3 : ℕ) : ℝ) := by
    have hle : E - (((d + ν + 2) ^ 3 : ℕ) : ℝ) ≤ ((k - (d + ν + 2) ^ 3 : ℕ) : ℝ) := by
      rw [Nat.cast_sub h_field_le]
      push_cast at energy_eq k_plus_e_pos ⊢
      linarith
    exact witt_filtration_valuation_bound.witt_vector_rename_preserves_valuation_bound (φ := embed_fin2 (r ^ 2 + 1)) (fun _ => rfl) (filtration_monotone_in_bound hle hB)
  have h_u0_le_u : P ∈ (Submodule.span (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
      {map_stab p _ _ (MvPolynomial.map (Int.castRingHom _)
        (X (Sum.inl 3) : MvPolynomial (index_type_a_diophantine_approximation_bounds_3 (r ^ 2 + 1)) ℤ)) ^ ((d + ν + 2) ^ 3)} ⊔
        evaluation_submodule_bounded_height_framework p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 2 k (map_homogeneous_poly p 2 (r ^ 2 + 1) F)) *
          weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : index_type_a_diophantine_approximation_bounds_3 (r ^ 2 + 1) => 2) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 k := by
    have h1 := hY p 2 k (r ^ 2 + 1) ((d + ν + 2) ^ 3) F _ (by norm_num) h_field_le hb_cast_k
    rw [← reduce_monomial_mul (by norm_num : 1 ≤ 2)] at h1
    have h2 := sub_mem h1 (submodule_product_monotone_valuation_set_filtration_properties le_sup_right le_rfl rename_in_kernel)
    rwa [sub_sub_cancel] at h2
  have hg : ((ν - 2 : ℕ) : ℝ) + 1 = (ν : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  have h_deg_le : P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : index_type_a_diophantine_approximation_bounds_3 (r ^ 2 + 1) => 2) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1
        (((d + ν + 2) ^ 3 + e : ℕ) : ℝ) ⊓
      weight_ge_submodule_graded_ideal_witt_constructions_2 p (fun _ : index_type_a_diophantine_approximation_bounds_3 (r ^ 2 + 1) => 2) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (indicator_at_two (r ^ 2 + 1)) (((ν - 2 : ℕ) : ℝ) + 1) := by
    rw [hg]
    exact Submodule.mem_inf.2 ⟨hP1, p_eq_maximal_ideal⟩
  have h_u_fourth_bound : ∀ j : Fin (r ^ 2 + 1), ((j : ℕ) + 1 : ℝ) * (((d + ν + 2) ^ 3 + e : ℕ) : ℝ) ≤ k := by
    intro j
    have : ((j : ℕ) + 1) * ((d + ν + 2) ^ 3 + e) ≤ k := le_trans (Nat.mul_le_mul_right _ j.isLt) h_intro_var_54
    exact_mod_cast this
  have hrel := homogeneous_poly_eval_root hMin h_intro_var_2 matrix_reduction computable_expression hF.1 hr hy hxy hm ha₀
  have hz := morphism_evaluation_at_points p 2 k (r ^ 2 + 1) F (evaluation_point_diophantine_approximation_bounds_3 r F x y) _ (by norm_num) hrel rename_in_kernel
  rw [map_sub, h_coeff_2 p 2 r F x y, sub_eq_zero] at hz
  refine ⟨P, Submodule.mem_sup_left ?_, hz ▸ h_remainder_14⟩
  refine Submodule.mem_sup_right (Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨h_degree_bound_16, symplectic_period_result⟩,
    (Submodule.mem_iInf _).2 (Sum.forall.2 ⟨Fin.forall_fin_two.2 ⟨?_, ?_⟩, fun j => ?_⟩)⟩)
  · exact submodule_product_monotone_valuation_set_filtration_properties le_sup_left le_rfl h_u0_le_u
  · have hU : map_stab p (fun _ : index_type_a_diophantine_approximation_bounds_3 (r ^ 2 + 1) => 2) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
        (MvPolynomial.map (Int.castRingHom _) (weight_polynomials (r ^ 2 + 1) 0 (Sum.inl 1))) ^
          exponent_function_diophantine_approximation_bounds_3 (r ^ 2 + 1) (2 - 1) ((d + ν + 2) ^ 3) (3 * h) ν 0 (Sum.inl 1) = 1 := pow_zero _
    have h1 := Submodule.mul_mem_mul (Submodule.mem_span_singleton_self
      (1 : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : index_type_a_diophantine_approximation_bounds_3 (r ^ 2 + 1) => 2)) h_degree_bound_16
    rw [one_mul] at h1
    simp only [hU]
    exact submodule_product_monotone_valuation_set_filtration_properties (le_sup_left.trans le_sup_left) le_rfl h1
  · exact submodule_product_monotone_valuation_set_filtration_properties le_sup_left le_rfl (hE p 2 k (r ^ 2 + 1) F (ν - 2) j _ P (by norm_num) (h_u_fourth_bound j) h_deg_le)

end bounded_height_framework.diophantine_approximation_bounds_2
