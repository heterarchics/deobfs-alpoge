import Proofs.witt_vector_filtration_5
import Proofs.poly_coeff_hasse_deriv

section

noncomputable section

namespace multivariate_polynomial_homogeneous.valuation_filtration_witt_vectors

open entropy_decomposition_determinant Polynomial NumberField

theorem aeval_alternating_assignment_gives_one {N E : ℕ} (hN : 0 < N) (hE : 0 < E)
    {τ : MvPolynomial (Fin N) ℤ} (hτ : power_sum_identity_valuation_filtration_witt_vectors E τ) (S : Type) [CommRing S] :
    MvPolynomial.aeval (fun j : Fin N => if (j : ℕ) + 1 = N then (-1 : S) else 0) τ = 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
  let ε : Fin (m + 1) → S := fun i => if i = 0 then 1 else 0
  have hP : ∏ i, (X - C (ε i)) = (X - C 1) * X ^ m := by
    simp [Fin.prod_univ_succ, ε, Fin.succ_ne_zero]
  have hc : (fun j : Fin (m + 1) => if (j : ℕ) + 1 = m + 1 then (-1 : S) else 0) =
      fun j => (∏ i, (X - C (ε i))).coeff j := by
    funext j
    rw [hP, multivariate_polynomial_homogeneous.hasse_derivative_coefficient_identities.coeff_X_minus_C_one_times_X_pow]
  have h0 : derivative_product_eval_times_element ε 0 = 1 := by
    rw [derivative_product_eval_times_element, hP]
    simp [ε, derivative_mul]
  have hs : ∀ i : Fin m, derivative_product_eval_times_element ε i.succ = 0 := fun i => by
    simp [derivative_product_eval_times_element, ε, Fin.succ_ne_zero]
  rw [hc, hτ S ε, Fin.sum_univ_succ, h0]
  simp [hs, zero_pow hE.ne']

theorem finite_place_integral_le_one_place_height_bounds {F ι : Type} [Field F] [NumberField F] (w : FinitePlace F)
    {y : F} {z : ι → F} (hz : ∀ i, w (z i) ≤ 1) (hy : y = 0 ∨ y = 1 ∨ y = -1 ∨ ∃ i, y = z i) :
    w y ≤ 1 := by
  rcases hy with rfl | rfl | rfl | ⟨i, rfl⟩
  · simp
  · simp
  · simp
  · exact hz i

theorem infinite_place_bound_on_special_values_valuation_filtration_witt_vectors {F ι : Type} [Field F] [NumberField F] (v : InfinitePlace F)
    {y : F} {z : ι → F} (hz : ∀ i, v (z i) ≤ 1) (hy : y = 0 ∨ y = 1 ∨ y = -1 ∨ ∃ i, y = z i) :
    v y ≤ 1 := by
  rcases hy with rfl | rfl | rfl | ⟨i, rfl⟩
  · simp
  · simp
  · rw [← InfinitePlace.norm_embedding_eq]
    simp
  · exact hz i

theorem option_extension_preserves_bound {γ σ ν ζ φ : Type} {𝒜 : auxiliary_polynomial_data_multivariate_polynomial_homogeneous γ (σ ⊕ ν) ζ φ}
    {I : Ideal (MvPolynomial γ ℤ)} {M E : ℕ} {τ : MvPolynomial (Fin 𝒜.W.natDegree) ℤ}
    {ℬ : auxiliary_polynomial_data_multivariate_polynomial_homogeneous γ (σ ⊕ Option ν) (witt_index_type 𝒜.W.natDegree M ζ) φ} {d e : ℕ} {δ C : ℝ}
    (hE : 0 < E) (het : 𝒜.separable_root_condition_separable_witt_p_adic_height I) (hτ : power_sum_identity_valuation_filtration_witt_vectors E τ) (hℬ : witt_auxiliary_structure 𝒜 M τ ℬ)
    (h : ℬ.archimedean_height_bound_separable_witt_p_adic_height I d e δ C) : 𝒜.archimedean_height_bound_separable_witt_p_adic_height I d e δ C := by
  intro r hr
  obtain ⟨ρ, hρ, hB⟩ := h r hr
  refine ⟨ρ, hρ, fun F _ _ hd J c t ϑ a b hD hc h_extra_2 htJ h_threshold_pos h_d_nonempty hW hβ hzf hzi hδ => ?_⟩
  let t' : σ ⊕ Option ν → F := Sum.elim (fun l => t (.inl l)) fun o => o.elim ϑ fun l => t (.inr l)
  have ht't : t' ∘ Sum.map id some = t := by
    funext l
    cases l <;> rfl
  have eval_nonzero : (𝒜.W.map (mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c t)).eval ϑ = 0 := by
    rwa [eval_map]
  have hW' : (derivative (𝒜.W.map (mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c t))).eval ϑ ≠ 0 := by
    rw [derivative_map, eval_map]
    exact het F c t ϑ hc h_d_nonempty hW
  have hN : 0 < 𝒜.W.natDegree := by
    refine Nat.pos_of_ne_zero fun h0 => ?_
    rw [polynomial_eval_via_hom, (𝒜.monic.natDegree_eq_zero).1 h0, eval₂_one] at hW
    exact one_ne_zero hW
  have hτ1 := aeval_alternating_assignment_gives_one hN hE hτ F
  have hBD : mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c t' ℬ.D ≠ 0 := by
    have h := hℬ.ne_zero F c t'
    dsimp only at h
    rw [ht't] at h
    refine h h_d_nonempty eval_nonzero hW' (fun f => ?_) (by rw [hτ1]; exact one_ne_zero)
    rw [eval_map]
    exact hβ f
  have boolean_component_weight := hℬ.values F c t' (isUnit_iff_ne_zero.2 hBD)
  dsimp only at boolean_component_weight
  rw [ht't] at boolean_component_weight
  simp only [show t' (.inr none) = ϑ from rfl] at boolean_component_weight
  obtain ⟨u, hu, -, boolean_component_weight⟩ := boolean_component_weight
  have hη : (𝒜.W.map (mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c t)).eval ϑ * u = 0 := by rw [eval_nonzero, zero_mul]
  have hAD : mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c t 𝒜.D ≠ 0 := h_d_nonempty
  have beta_eq_sum : ∀ f, polynomial_eval_via_hom c t' 0 (ℬ.β f) / mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c t' ℬ.D =
      polynomial_eval_via_hom c t ϑ (𝒜.β f) / mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c t 𝒜.D := by
    intro f
    obtain ⟨-, h_unit_def, -⟩ := boolean_component_weight f
    have h := h_unit_def (polynomial_eval_via_hom c t' 0 (ℬ.β f) / mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c t' ℬ.D)
        (mul_div_cancel₀ _ hBD)
    rw [eq_div_iff hAD, mul_comm, h, eval_map]
    rfl
  have key : ∀ f (Z : witt_index_type 𝒜.W.natDegree M ζ → F),
      (∀ w, mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c t' ℬ.D * Z w = polynomial_eval_via_hom c t' 0 (ℬ.z f w)) → ∀ w,
        Z w = 0 ∨ Z w = 1 ∨ Z w = -1 ∨ ∃ i, Z w = polynomial_eval_via_hom c t ϑ (𝒜.z f i) /
            mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c t 𝒜.D := by
    intro f Z morphism_evaluation_at_points
    obtain ⟨h_lattice_mem, -, weight_component⟩ := boolean_component_weight f
    obtain ⟨h1, h2, h3, h4⟩ := weight_component Z morphism_evaluation_at_points
    simp only [hη, neg_zero] at h1 h2 h3
    have h_eval_ne_zero_4 : ((𝒜.β f).map (mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c t)).eval ϑ ≠ 0 := h_lattice_mem.ne_zero
    have hinl : ∀ j : Fin 𝒜.W.natDegree,
        Z (.inl j) = if (j : ℕ) + 1 = 𝒜.W.natDegree then -1 else 0 := by
      intro j
      have hj := j.isLt
      rw [h1 j]
      split_ifs with h
      · rw [show 𝒜.W.natDegree - (j : ℕ) - 1 = 0 by omega,
          show 𝒜.W.natDegree - (j : ℕ) = 1 by omega, hasseDeriv_one, pow_zero, pow_one, mul_one]
        linear_combination -hu
      · rw [zero_pow (by omega), mul_zero, zero_mul]
    rintro (j | ⟨_ | i, j⟩ | ⟨⟩)
    · rw [hinl]
      split_ifs
      exacts [Or.inr (Or.inr (Or.inl rfl)), Or.inl rfl]
    · have h := h3 j
      by_cases hj : (j : ℕ) = 0
      · rw [hj, hasseDeriv_zero, LinearMap.id_apply, pow_zero, mul_one] at h
        exact Or.inr (Or.inl (mul_left_cancel₀ h_eval_ne_zero_4 (h.trans (mul_one _).symm)))
      · rw [zero_pow hj, mul_zero] at h
        exact Or.inl ((mul_eq_zero.1 h).resolve_left h_eval_ne_zero_4)
    · have h := h2 i j
      by_cases hj : (j : ℕ) = 0
      · rw [hj, hasseDeriv_zero, LinearMap.id_apply, pow_zero, mul_one] at h
        refine Or.inr (Or.inr (Or.inr ⟨i, ?_⟩))
        rw [eq_div_iff hAD, mul_comm, h, eval_map]
        rfl
      · rw [zero_pow hj, mul_zero] at h
        exact Or.inl ((mul_eq_zero.1 h).resolve_left hAD)
    · rw [show (fun j => Z (.inl j)) = _ from funext hinl, hτ1, one_mul] at h4
      exact Or.inr (Or.inl h4)
  have morphism_evaluation_at_points : ∀ f w,
      mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c t' ℬ.D * (polynomial_eval_via_hom c t' 0 (ℬ.z f w) / mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c t' ℬ.D) =
        polynomial_eval_via_hom c t' 0 (ℬ.z f w) := fun f w => mul_div_cancel₀ _ hBD
  have h_approx_bound_7 : diophantine_approximation_height_bounds.ht (0 : F) ≤ C * J := by
    have h0 : diophantine_approximation_height_bounds.ht (0 : F) = 0 := by simp [diophantine_approximation_height_bounds.ht, Height.logHeight₁_zero]
    rw [h0]
    exact (div_nonneg (Height.zero_le_logHeight₁ ϑ) (Nat.cast_nonneg _)).trans h_threshold_pos
  refine hB F hd J c t' 0 a b hD hc h_extra_2 ?_ h_approx_bound_7 hBD ?_ ?_ ?_ ?_ ?_
  · rintro (l | _ | l)
    exacts [htJ _, h_threshold_pos, htJ _]
  · rw [polynomial_eval_via_hom, hℬ.trivial, eval₂_X]
  · intro f h0
    have h := beta_eq_sum f
    rw [h0, zero_div] at h
    exact div_ne_zero (hβ f) hAD h.symm
  · exact fun w i => finite_place_integral_le_one_place_height_bounds w (hzf w) (key (b w) _ (morphism_evaluation_at_points (b w)) i)
  · exact fun v i => infinite_place_bound_on_special_values_valuation_filtration_witt_vectors v (hzi v) (key (a v) _ (morphism_evaluation_at_points (a v)) i)
  · rwa [show (fun f => polynomial_eval_via_hom c t' 0 (ℬ.β f) / mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c t' ℬ.D) = _ from
      funext beta_eq_sum]

end multivariate_polynomial_homogeneous.valuation_filtration_witt_vectors
