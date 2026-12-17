module
public import Proofs.cyclotomic_twisted_eval

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open MvPolynomial

variable {g M : ℕ}

private def coefficients_in_subfield_subring (ι : Type*) (K : Subfield ℂ) : Subring (MvPolynomial ι ℂ) where
  carrier := {R | ∀ m, R.coeff m ∈ K}
  mul_mem' {a b} ha hb m := by
    classical
    rw [coeff_mul]
    exact K.sum_mem fun p _ => K.mul_mem (ha _) (hb _)
  one_mem' m := by
    classical
    rw [coeff_one]
    split_ifs
    · exact K.one_mem
    · exact K.zero_mem
  add_mem' {a b} ha hb m := by
    simpa using K.add_mem (ha m) (hb m)
  zero_mem' m := by
    simp
  neg_mem' {a} ha m := by
    rw [coeff_neg]
    exact K.neg_mem (ha m)

private lemma coefficients_in_subfield_iff {ι : Type*} {K : Subfield ℂ} {R : MvPolynomial ι ℂ} :
    R ∈ coefficients_in_subfield_subring ι K ↔ ∀ m, R.coeff m ∈ K :=
  Iff.rfl

private lemma constant_poly_in_subfield_subring {ι : Type*} {K : Subfield ℂ} {a : ℂ} (ha : a ∈ K) :
    (C a : MvPolynomial ι ℂ) ∈ coefficients_in_subfield_subring ι K := by
  classical
  intro m
  rw [coeff_C]
  split_ifs
  · exact ha
  · exact K.zero_mem

private lemma variable_poly_in_subfield_subring {ι : Type*} {K : Subfield ℂ} (i : ι) :
    (X i : MvPolynomial ι ℂ) ∈ coefficients_in_subfield_subring ι K := by
  classical
  intro m
  rw [coeff_X]
  split_ifs
  · exact K.one_mem
  · exact K.zero_mem

private lemma aeval_preserves_subfield_subring {ι : Type*} {K : Subfield ℂ}
    {s : ι → MvPolynomial ι ℂ} (hs : ∀ i, s i ∈ coefficients_in_subfield_subring ι K) {R : MvPolynomial ι ℂ}
    (hR : ∀ m, R.coeff m ∈ K) : aeval s R ∈ coefficients_in_subfield_subring ι K :=
  eval₂_mem (fun m _ => constant_poly_in_subfield_subring (hR m)) hs

private def sum_elim_polynomial_map (σ : derivation_rank_kernel_structure g M ≃ derivation_rank_kernel_structure g M)
    (ε : derivation_rank_kernel_structure g M → ℂ) :
    derivation_rank_kernel_structure g M ⊕ derivation_rank_kernel_structure g M →
      MvPolynomial (derivation_rank_kernel_structure g M ⊕ derivation_rank_kernel_structure g M) ℂ :=
  Sum.elim (fun c => C (ε (σ.symm c))⁻¹ * X (Sum.inl (σ.symm c)))
    (fun c => C (ε (σ.symm c))⁻¹ * X (Sum.inr (σ.symm c)))

private lemma aeval_sum_elim_inverse (σ : derivation_rank_kernel_structure g M ≃ derivation_rank_kernel_structure g M)
    (ε : derivation_rank_kernel_structure g M → ℂ) (hε : ∀ c, ε c ≠ 0)
    (R : MvPolynomial (derivation_rank_kernel_structure g M ⊕ derivation_rank_kernel_structure g M) ℂ) :
    permuted_aeval_hom σ ε (aeval (sum_elim_polynomial_map σ ε) R) = R := by
  have h : (permuted_aeval_hom σ ε).comp (aeval (sum_elim_polynomial_map σ ε)) = AlgHom.id ℂ _ := by
    rw [comp_aeval]
    ext i : 1
    rcases i with c | c <;>
    · simp only [sum_elim_polynomial_map, permuted_aeval_hom, Sum.elim_inl, Sum.elim_inr, map_mul,
        algHom_C, aeval_X, Equiv.apply_symm_apply, AlgHom.coe_id, id_eq, aeval_X]
      rw [← mul_assoc, algebraMap_eq, ← map_mul, inv_mul_cancel₀ (hε _), map_one, one_mul]
  exact AlgHom.congr_fun h R

private lemma power_map_nonzero (k : ℕ) (c : derivation_rank_kernel_structure g M) : twisting_factor M k c ≠ 0 :=
  Complex.exp_ne_zero _

private lemma eval_composition_identity_gaussian_theta_transformations (φ : ℂ ≃+* ℂ) (σ : derivation_rank_kernel_structure g M ≃ derivation_rank_kernel_structure g M)
    (ε : derivation_rank_kernel_structure g M → ℂ) (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ)
    (R : MvPolynomial (derivation_rank_kernel_structure g M ⊕ derivation_rank_kernel_structure g M) ℂ) :
    eval (φ ∘ Sum.elim (theta_series_zero_linear_term M τ) (fun c => theta_series_with_shift_gaussian_theta_transformations_3 M τ z c))
      (aeval (sum_elim_polynomial_map σ ε) R) = eval (twisted_evaluation_map_gaussian_theta_transformations_2 φ σ ε τ z) R := by
  have h : (aeval (φ ∘ Sum.elim (theta_series_zero_linear_term M τ) (fun c => theta_series_with_shift_gaussian_theta_transformations_3 M τ z c))).comp
      (aeval (sum_elim_polynomial_map σ ε)) = aeval (twisted_evaluation_map_gaussian_theta_transformations_2 φ σ ε τ z) := by
    rw [comp_aeval]
    congr 1
    funext i
    rcases i with c | c <;>
    · simp only [sum_elim_polynomial_map, twisted_evaluation_map_gaussian_theta_transformations_2, Sum.elim_inl, Sum.elim_inr, map_mul,
        aeval_C, aeval_X, Function.comp_apply]
      rw [div_eq_mul_inv, mul_comm]
      rfl
  exact AlgHom.congr_fun h R

private lemma eval_vanishing_under_coprime (hF : closure_under_ring_maps_and_twists_gaussian_theta_transformations_3) (hM : 0 < M)
    (hT : invariance_under_permuted_automorphism g M hM) (φ : ℂ ≃+* ℂ) (k : ℕ) (hk : Nat.Coprime k M)
    (hφ : φ (root_of_unity_gaussian_theta_transformations M 1) = root_of_unity_gaussian_theta_transformations M k)
    (σ : derivation_rank_kernel_structure g M ≃ derivation_rank_kernel_structure g M) (hσ : ∀ c, σ c = cone_element_scalar_mult hM k c)
    (τ : Matrix (Fin g) (Fin g) ℂ) (hτ : symmetric_positive_definite_complex_matrix τ) (z : Fin g → ℂ)
    (Q : MvPolynomial (derivation_rank_kernel_structure g M ⊕ derivation_rank_kernel_structure g M) ℂ)
    (hQ : Q ∈ vanishing_ideal_gaussian_theta_transformations_2 g M) (h_rat_in_o : ∀ m, Q.coeff m ∈ cyclotomic_subfield M) :
    eval (twisted_evaluation_map_gaussian_theta_transformations_2 φ σ (twisting_factor M k) τ z) Q = 0 := by
  set ε := twisting_factor M k with hε
  set K := cyclotomic_subfield M
  set U := aeval (sum_elim_polynomial_map σ ε) Q with hU
  set Q' := U.map (φ.symm : ℂ →+* ℂ) with hQ'
  have fiber_product_construction : (φ : ℂ →+* ℂ).comp (φ.symm : ℂ →+* ℂ) = RingHom.id ℂ := by
    ext x
    simp
  have hs : ∀ i, sum_elim_polynomial_map σ ε i ∈ coefficients_in_subfield_subring _ K := by
    intro i
    rcases i with c | c <;>
    · refine Subring.mul_mem _ (constant_poly_in_subfield_subring ?_) (variable_poly_in_subfield_subring _)
      exact K.inv_mem ((hF g M hM).2 k _)
  have hUK : U ∈ coefficients_in_subfield_subring _ K := aeval_preserves_subfield_subring hs h_rat_in_o
  have coeff_in_k : ∀ m, Q'.coeff m ∈ K := by
    intro m
    rw [hQ', coeff_map]
    exact (hF g M hM).1 _ _ (hUK m)
  have h_rk_apply : permuted_aeval_hom σ ε (Q'.map (φ : ℂ →+* ℂ)) = Q := by
    rw [hQ', map_map, fiber_product_construction, map_id]
    exact aeval_sum_elim_inverse σ ε (power_map_nonzero k) Q
  have h_q_prime_mem : Q' ∈ vanishing_ideal_gaussian_theta_transformations_2 g M := by
    rw [hT φ k hk hφ σ hσ Q' coeff_in_k, h_rk_apply]
    exact hQ
  have ratio_le_sum_cross : Sum.elim (theta_series_zero_linear_term M τ) (fun c => theta_series_with_shift_gaussian_theta_transformations_3 M τ z c) ∈ parametric_solution_set g M :=
    ⟨τ, hτ, z, 1, 1, by simp only [one_smul]; rfl⟩
  have h0 : eval (Sum.elim (theta_series_zero_linear_term M τ) (fun c => theta_series_with_shift_gaussian_theta_transformations_3 M τ z c)) Q' = 0 :=
    (mem_vanishingIdeal_iff.1 h_q_prime_mem) _ ratio_le_sum_cross
  have h1 : φ (eval (Sum.elim (theta_series_zero_linear_term M τ) (fun c => theta_series_with_shift_gaussian_theta_transformations_3 M τ z c)) Q') =
      eval (twisted_evaluation_map_gaussian_theta_transformations_2 φ σ ε τ z) Q := by
    rw [hQ', eval_map, ← RingEquiv.coe_toRingHom, eval₂_comp_left, fiber_product_construction,
      ← eval_composition_identity_gaussian_theta_transformations φ σ ε τ z Q]
    rfl
  rw [← h1, h0, map_zero]

theorem main_implication_vanishing_gaussian_theta_transformations_2 : main_implication_vanishing_gaussian_theta_transformations_3 := by
  intro hF g M hM hD hT φ k hk hφ σ hσ τ hτ z P hP
  have h_deformation := hD hM P hP
  have hle : Submodule.span ℂ {Q : MvPolynomial (derivation_rank_kernel_structure g M ⊕ derivation_rank_kernel_structure g M) ℂ |
      Q ∈ vanishing_ideal_gaussian_theta_transformations_2 g M ∧ ∀ m, Q.coeff m ∈ cyclotomic_subfield M} ≤
      LinearMap.ker (aeval (twisted_evaluation_map_gaussian_theta_transformations_2 φ σ (twisting_factor M k) τ z)).toLinearMap := by
    rw [Submodule.span_le]
    rintro Q ⟨hQ, h_rat_in_o⟩
    exact eval_vanishing_under_coprime hF hM hT φ k hk hφ σ hσ τ hτ z Q hQ h_rat_in_o
  exact hle h_deformation

end bounded_height_framework_2.gaussian_theta_transformations
