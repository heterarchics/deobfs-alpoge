import Proofs.bounded_height_approximation
import Proofs.adelic_lift_preservation

noncomputable section

namespace bounded_height_framework.algebraic_independence_bounding

open scheme_height_bounds scheme_height_bounds.main_approximation_theorem Module NumberField special_subvariety_dynamical_conjectures MvPolynomial

open adelic_implies_main in
theorem implication_chain_proposition_transcendence_main_implications : field_ext_to_algebraic_approx_implication := by
  rintro bounded_complexity_polynomial_closure ⟨c₁, t1, h_intro_var⟩ ⟨c₀, matrix_product_identity_implication, hE⟩
  have cartan_element_bracket_action : admissible_growth fun p : ℕ × ℕ × ℕ × positive_real => mk_positive_real (p.2.2.2.val / (p.2.1 * c₁ (p.1, p.2.1) + 1)) :=
    admissible_growth.bounded_ratio_of_bounded_functions (by fun_prop) (by fun_prop) fun p => le_add_of_nonneg_left (by positivity)
  refine ⟨fun p => c₀ (c₁ (p.1, p.2.1), p.2.1, p.2.2.1, mk_positive_real (p.2.2.2.val / (p.2.1 * c₁ (p.1, p.2.1) + 1))),
    matrix_product_identity_implication.comp (admissible_growth.prod_mk_2 (by fun_prop) (admissible_growth.prod_mk_2 (by fun_prop) (admissible_growth.prod_mk_2 (by fun_prop) cartan_element_bracket_action))),
    fun d s A ε hε a₀ hA => ?_⟩
  obtain ⟨D, hdc_2, hD⟩ := h_intro_var d s
  have hε' : 0 < ε / (s * D + 1) := by positivity
  obtain ⟨Z, h_z_nonneg, hZc, morphism_evaluation_at_points⟩ := hE D s A (ε / (s * D + 1)) hε' a₀ hA
  refine ⟨Z, h_z_nonneg, by subst hdc_2; exact hZc, fun F _ _ _ hF b hb => ?_⟩
  obtain ⟨E, _, _, _, h_one_le_pow_5, hFE, h_b_le_e, hγ⟩ := hD F hF b hb
  choose b' hb' using h_b_le_e
  obtain rfl : b = fun i => up (b' i) := funext fun i => (hb' i).symm
  have hinj : Function.Injective b' := fun i j h => hb.inj (by simp [h])
  have kernel_nonzero : ∀ i, b' i ≠ 0 := fun i h => hb.ne i (by simp [h])
  obtain ⟨r, u, ⟨implies_sum_bounds, inv_decomp_hypotheses⟩, q_exists, quad_bound, bounding_constant_existence_2⟩ := morphism_evaluation_at_points E b' h_one_le_pow_5 hinj kernel_nonzero
  have h_alg_indep_apply : 0 ≤ ht (fun i => up (b' i)) :=
    (bounded_complexity_polynomial_closure.part.1 (Fin s) (Fin s) _ _ fun j => Or.inr (Or.inr ⟨j, rfl⟩)).1
  have hsum : (∑ i, Height.logHeight₁ (b' i)) ≤ s * (D * ht (fun i => up (b' i))) := by
    calc (∑ i, Height.logHeight₁ (b' i)) ≤ ∑ _i : Fin s, (D * ht (fun i => up (b' i))) := by
          refine Finset.sum_le_sum fun i _ => (bounded_complexity_polynomial_closure.part.2 E (Fin s) b' i).trans ?_
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast h_one_le_pow_5) h_alg_indep_apply
      _ = s * (D * ht (fun i => up (b' i))) := by simp
  have hη : ε / (s * D + 1) * (∑ i, Height.logHeight₁ (b' i) + 1) ≤ ε * (ht (fun i => up (b' i)) + 1) := by
    have hs : (0 : ℝ) ≤ s * D := by positivity
    have key : (∑ i, Height.logHeight₁ (b' i)) + 1 ≤ (s * D + 1) * (ht (fun i => up (b' i)) + 1) := by
      nlinarith
    calc ε / (s * D + 1) * (∑ i, Height.logHeight₁ (b' i) + 1)
        ≤ ε / (s * D + 1) * ((s * D + 1) * (ht (fun i => up (b' i)) + 1)) := by gcongr
      _ = ε * (ht (fun i => up (b' i)) + 1) := by field_simp
  refine ⟨r, fun a i => up (u a i), ⟨fun a p hp h0 => ?_, fun n hn T => ?_⟩,
    ⟨fun γ i j hij a => ?_, fun σ => ?_, fun v frame_derivative_formula p hp hvp => ?_⟩⟩
  · have k_nonneg : aeval b' p = 0 := (algebraMap E dual_algebraic_closure_Q).injective (by rw [map_zero, ← h0]; exact (aeval_commutes_with_up b' p).symm)
    have := implies_sum_bounds a p hp k_nonneg
    have hg : ∀ i, braid_vector (fun i => up (b' i)) p i = up (braid_vector b' p i) := fun i => aeval_commutes_with_up b' (pderiv i p)
    calc ∑ i, up (u a i) * braid_vector (fun i => up (b' i)) p i = ∑ i, up (u a i * braid_vector b' p i) := by
          simp only [hg, map_mul]
      _ = up (∑ i, u a i * braid_vector b' p i) := (map_sum _ _ _).symm
      _ = 0 := by rw [this]; exact map_zero (algebraMap E dual_algebraic_closure_Q)
  · rcases inv_decomp_hypotheses n hn T with ⟨q, hq, h⟩ | h
    · refine Or.inl ⟨q, hq, ?_⟩
      have := aeval_commutes_with_up (b' ∘ T) q
      rw [h] at this
      exact this.trans (map_zero (algebraMap E dual_algebraic_closure_Q))
    · right
      simpa [Function.comp_def] using (linearIndependent_algebraMap_comp_iff (S := dual_algebraic_closure_Q)).2 h
  · obtain ⟨φ, hφ⟩ := hγ γ
    have hij' : φ (b' i) = b' j := (algebraMap E dual_algebraic_closure_Q).injective ((hφ (b' i)).trans hij)
    show γ (up (u a i)) = up (u a j)
    rw [← q_exists φ i j hij' a]
    exact (hφ (u a i)).symm
  · intro a
    have hw := quad_bound (InfinitePlace.mk (σ.comp (algebraMap E dual_algebraic_closure_Q))) a
    refine ⟨fun i => ?_, fun π => ?_⟩
    · have h1 := hw.1 i
      rw [InfinitePlace.apply] at h1
      calc ‖σ (up (u a i) / up (b' i))‖ = ‖(σ.comp (algebraMap E dual_algebraic_closure_Q)) (u a i / b' i)‖ := by simp
        _ ≤ _ := h1
        _ ≤ _ := Real.exp_le_exp.2 hη
    · have h1 := hw.2 π
      rw [InfinitePlace.apply] at h1
      calc ‖σ (conditional_on_K_parameters (fun i => up (b' i)) (fun i => up (u a i)) π)‖
          = ‖(σ.comp (algebraMap E dual_algebraic_closure_Q)) (conditional_on_K_parameters b' (u a) π)‖ := by rw [commutes_with_up]; rfl
        _ ≤ _ := h1
        _ ≤ _ := Real.exp_le_exp.2 hη
  · obtain ⟨l, -, t, ht, htv⟩ := bounded_complexity_polynomial_closure.restrict E v frame_derivative_formula ⟨p, hp.ne_zero, hvp⟩
    have ring_equiv_mul_div_identity : l (p : E) < 1 := by
      have := (swap_sum_components ht htv (p : E) 1).2
      simp only [map_natCast, map_one] at this
      exact this.1 hvp
    exact lift_preservation ht htv b' u p (bounding_constant_existence_2 l p hp ring_equiv_mul_div_identity)

end bounded_height_framework.algebraic_independence_bounding
