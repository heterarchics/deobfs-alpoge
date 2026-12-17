import Proofs.teichmuller_lift_bounds
import Proofs.valuation_bounds

noncomputable section
namespace multivariate_polynomial_homogeneous.height_bound_main

open entropy_decomposition_determinant Polynomial NumberField valuation_filtration_witt_vectors

theorem trivial_property_instance_height_bound_main_2 : numerical_bound_transfer := by
  intro γ σ ν ζ φ 𝒜 I M E τ ℬ d e δ C r ρ hE cylinder_indicator hτ hℬ hB F _ _ hd J c t ϑ a b hD hc h_extra_2 htJ h_threshold_pos
    h_d_nonempty hW hβ hzf hzi hδ
  let t' : σ ⊕ Option ν → F := Sum.elim (fun l => t (.inl l)) fun o => o.elim ϑ fun l => t (.inr l)
  have ht't : t' ∘ Sum.map id some = t := by
    funext l
    cases l <;> rfl
  have eval_nonzero : (𝒜.W.map (mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c t)).eval ϑ = 0 := by rwa [eval_map]
  have hW' : (derivative (𝒜.W.map (mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c t))).eval ϑ ≠ 0 := by
    rw [derivative_map, eval_map]
    exact cylinder_indicator F c t ϑ hc h_d_nonempty hW
  have hN : 0 < 𝒜.W.natDegree := Nat.pos_of_ne_zero fun h => by
    rw [polynomial_eval_via_hom, 𝒜.monic.natDegree_eq_zero.1 h, eval₂_one] at hW
    exact one_ne_zero hW
  have hτ1 := aeval_alternating_assignment_gives_one hN hE hτ F
  have hAD : mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c t 𝒜.D ≠ 0 := h_d_nonempty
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
  have beta_eq_sum : ∀ f, polynomial_eval_via_hom c t' 0 (ℬ.β f) / mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c t' ℬ.D =
      polynomial_eval_via_hom c t ϑ (𝒜.β f) / mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c t 𝒜.D := by
    intro f
    obtain ⟨-, h_unit_def, -⟩ := boolean_component_weight f
    rw [eq_div_iff hAD, mul_comm, h_unit_def _ (mul_div_cancel₀ _ hBD), eval_map]
    rfl
  have key : ∀ f (Z : witt_index_type 𝒜.W.natDegree M ζ → F),
      (∀ w, mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c t' ℬ.D * Z w = polynomial_eval_via_hom c t' 0 (ℬ.z f w)) →
      ∀ w, Z w = 0 ∨ Z w = 1 ∨ Z w = -1 ∨ ∃ i, Z w = polynomial_eval_via_hom c t ϑ (𝒜.z f i) /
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
  have morphism_evaluation_at_points : ∀ f w, mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c t' ℬ.D *
      (polynomial_eval_via_hom c t' 0 (ℬ.z f w) / mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c t' ℬ.D) =
      polynomial_eval_via_hom c t' 0 (ℬ.z f w) := fun _ _ => mul_div_cancel₀ _ hBD
  have h_approx_bound_7 : diophantine_approximation_height_bounds.ht (0 : F) ≤ C * J := by
    have h0 : diophantine_approximation_height_bounds.ht (0 : F) = 0 := by simp [diophantine_approximation_height_bounds.ht, Height.logHeight₁_zero]
    exact h0.le.trans ((div_nonneg (Height.zero_le_logHeight₁ ϑ) (Nat.cast_nonneg _)).trans h_threshold_pos)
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
  · have h_poly_eval_eq : (fun f => polynomial_eval_via_hom c t' 0 (ℬ.β f) / mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c t' ℬ.D) = _ :=
      funext beta_eq_sum
    rwa [h_poly_eval_eq]

end multivariate_polynomial_homogeneous.height_bound_main
