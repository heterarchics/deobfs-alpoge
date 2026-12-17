module
public import Proofs.witt_filtration_axioms

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.abelian_data
open entropy_decomposition_determinant bounded_height_framework.V Polynomial NumberField

theorem coeff_X_minus_C1_times_X_pow_m {S : Type} [CommRing S] (m : ℕ) (j : Fin (m + 1)) :
    ((X - C 1) * X ^ m : S[X]).coeff j = if (j : ℕ) + 1 = m + 1 then -1 else 0 := by
  have hj := j.isLt
  rw [sub_mul, coeff_sub, ← pow_succ', coeff_X_pow, coeff_C_mul, coeff_X_pow]
  by_cases h : (j : ℕ) = m
  · simp [h]
  · have h' : (j : ℕ) ≠ m + 1 := by omega
    simp [h, h']

theorem aeval_shifted_eval_one {N E : ℕ} (hN : 0 < N) (hE : 0 < E) {τ : MvPolynomial (Fin N) ℤ}
    (hτ : tau_represents_power_sum E τ) (S : Type) [CommRing S] :
    MvPolynomial.aeval (fun j : Fin N => if (j : ℕ) + 1 = N then (-1 : S) else 0) τ = 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
  let ε : Fin (m + 1) → S := fun i => if i = 0 then 1 else 0
  have hP : ∏ i, (X - C (ε i)) = (X - C 1) * X ^ m := by
    rw [Fin.prod_univ_succ]
    simp [ε, Fin.succ_ne_zero]
  have hc : (fun j : Fin (m + 1) => if (j : ℕ) + 1 = m + 1 then (-1 : S) else 0) =
      fun j => (∏ i, (X - C (ε i))).coeff j := by
    funext j
    rw [hP, coeff_X_minus_C1_times_X_pow_m]
  have h0 : masked_perturbed_ratio_flat_main_constructions ε 0 = 1 := by
    rw [masked_perturbed_ratio_flat_main_constructions, hP]
    simp [ε, derivative_mul]
  have hs : ∀ i : Fin m, masked_perturbed_ratio_flat_main_constructions ε i.succ = 0 := fun i => by
    simp [masked_perturbed_ratio_flat_main_constructions, ε, Fin.succ_ne_zero]
  rw [hc, hτ S ε, Fin.sum_univ_succ, h0]
  simp [hs, zero_pow hE.ne']

theorem finite_place_le_one_on_integral_closure_telescoping_and_valuation_sums {F ι : Type} [Field F] [NumberField F] (w : FinitePlace F) {y : F} {z : ι → F}
    (hz : ∀ i, w (z i) ≤ 1) (hy : y = 0 ∨ y = 1 ∨ y = -1 ∨ ∃ i, y = z i) : w y ≤ 1 := by
  rcases hy with rfl | rfl | rfl | ⟨i, rfl⟩
  · simp
  · simp
  · simp
  · exact hz i

theorem infinite_place_bound_on_special_elements {F ι : Type} [Field F] [NumberField F] (v : InfinitePlace F) {y : F} {z : ι → F}
    (hz : ∀ i, v (z i) ≤ 1) (hy : y = 0 ∨ y = 1 ∨ y = -1 ∨ ∃ i, y = z i) : v y ≤ 1 := by
  rcases hy with rfl | rfl | rfl | ⟨i, rfl⟩
  · simp
  · simp
  · rw [← InfinitePlace.norm_embedding_eq]
    simp
  · exact hz i

theorem holds_witt_vector_valuation_filtration_2 : hasse_lift_preserves_decay := by
  intro γ σ ν ζ φ 𝒜 I M E τ ℬ d e δ C hE cylinder_indicator hτ hℬ hB r hr
  obtain ⟨ρ, hρ, hB⟩ := hB r hr
  refine ⟨ρ, hρ, fun F _ _ hd J c t ϑ a b hD hc h_extra_19 htJ h_threshold_pos h_d_nonempty hW hβ hzf hzi hδ => ?_⟩
  let t' : σ ⊕ Option ν → F := Sum.elim (fun l => t (.inl l)) fun o => o.elim ϑ fun l => t (.inr l)
  have ht't : t' ∘ Sum.map id some = t := by
    funext l
    cases l <;> rfl
  have eval_nonzero_2 : (𝒜.W.map (ring_hom_from_pq c t)).eval ϑ = 0 := by
    rw [eval_map]
    exact hW
  have hW' : (derivative (𝒜.W.map (ring_hom_from_pq c t))).eval ϑ ≠ 0 := by
    rw [derivative_map, eval_map]
    exact cylinder_indicator F c t ϑ hc h_d_nonempty hW
  have hN : 0 < 𝒜.W.natDegree := by
    rcases Nat.eq_zero_or_pos 𝒜.W.natDegree with h | h
    · have h1 := (Polynomial.Monic.natDegree_eq_zero 𝒜.monic).1 h
      rw [poly_eval_via_split_hom, h1, eval₂_one] at hW
      exact absurd hW one_ne_zero
    · exact h
  have hτ1 := aeval_shifted_eval_one hN hE hτ F
  have hBD : ring_hom_from_pq c t' ℬ.D ≠ 0 := by
    have h := hℬ.ne_zero F c t'
    dsimp only at h
    rw [ht't] at h
    refine h h_d_nonempty eval_nonzero_2 hW' (fun f => ?_) (by rw [hτ1]; exact one_ne_zero)
    rw [eval_map]
    exact hβ f
  have frame_derivative_formula := hℬ.values F c t' (isUnit_iff_ne_zero.2 hBD)
  dsimp only at frame_derivative_formula
  rw [ht't] at frame_derivative_formula
  simp only [show t' (.inr none) = ϑ from rfl] at frame_derivative_formula
  obtain ⟨u, hu, -, frame_derivative_formula⟩ := frame_derivative_formula
  have hη : (𝒜.W.map (ring_hom_from_pq c t)).eval ϑ * u = 0 := by rw [eval_nonzero_2, zero_mul]
  have hAD : ring_hom_from_pq c t 𝒜.D ≠ 0 := h_d_nonempty
  have beta_eq_sum : ∀ f, poly_eval_via_split_hom c t' 0 (ℬ.β f) / ring_hom_from_pq c t' ℬ.D = poly_eval_via_split_hom c t ϑ (𝒜.β f) / ring_hom_from_pq c t 𝒜.D := by
    intro f
    obtain ⟨-, h_unit_def, -⟩ := frame_derivative_formula f
    have h := h_unit_def (poly_eval_via_split_hom c t' 0 (ℬ.β f) / ring_hom_from_pq c t' ℬ.D) (mul_div_cancel₀ _ hBD)
    rw [eq_div_iff hAD, mul_comm, h, eval_map]
    rfl
  have key : ∀ f (Z : Base 𝒜.W.natDegree M ζ → F), (∀ w, ring_hom_from_pq c t' ℬ.D * Z w = poly_eval_via_split_hom c t' 0 (ℬ.z f w)) →
      ∀ w, Z w = 0 ∨ Z w = 1 ∨ Z w = -1 ∨ ∃ i, Z w = poly_eval_via_split_hom c t ϑ (𝒜.z f i) / ring_hom_from_pq c t 𝒜.D := by
    intro f Z morphism_evaluation_at_points
    obtain ⟨h_lattice_mem, -, weight_component⟩ := frame_derivative_formula f
    obtain ⟨h1, h2, h3, h4⟩ := weight_component Z morphism_evaluation_at_points
    simp only [hη, neg_zero] at h1 h2 h3
    have h_eval_ne_zero_11 : ((𝒜.β f).map (ring_hom_from_pq c t)).eval ϑ ≠ 0 := h_lattice_mem.ne_zero
    have hinl : ∀ j : Fin 𝒜.W.natDegree, Z (.inl j) = if (j : ℕ) + 1 = 𝒜.W.natDegree then -1 else 0 := by
      intro j
      have hj := j.isLt
      rw [h1 j]
      split_ifs with h
      · have e1 : 𝒜.W.natDegree - (j : ℕ) = 1 := by omega
        have e0 : 𝒜.W.natDegree - (j : ℕ) - 1 = 0 := by omega
        rw [e0, e1, hasseDeriv_one, pow_zero, pow_one, mul_one]
        linear_combination -hu
      · rw [zero_pow (by omega), mul_zero, zero_mul]
    intro w
    rcases w with j | ⟨_ | i, j⟩ | ⟨⟩
    · rw [hinl]
      split_ifs
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inl rfl
    · have h := h3 j
      by_cases hj : (j : ℕ) = 0
      · rw [hj, hasseDeriv_zero, LinearMap.id_apply, pow_zero, mul_one] at h
        exact Or.inr (Or.inl (mul_left_cancel₀ h_eval_ne_zero_11 (h.trans (mul_one _).symm)))
      · rw [zero_pow hj, mul_zero] at h
        exact Or.inl ((mul_eq_zero.1 h).resolve_left h_eval_ne_zero_11)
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
  have morphism_evaluation_at_points : ∀ f w, ring_hom_from_pq c t' ℬ.D * (poly_eval_via_split_hom c t' 0 (ℬ.z f w) / ring_hom_from_pq c t' ℬ.D) = poly_eval_via_split_hom c t' 0 (ℬ.z f w) :=
    fun f w => by field_simp
  have h_approx_bound_16 : diophantine_approximation_height_bounds.ht (0 : F) ≤ C * J := by
    have h0 : diophantine_approximation_height_bounds.ht (0 : F) = 0 := by simp [diophantine_approximation_height_bounds.ht, Height.logHeight₁_zero]
    have hn : 0 ≤ diophantine_approximation_height_bounds.ht ϑ := div_nonneg (Height.zero_le_logHeight₁ ϑ) (Nat.cast_nonneg _)
    rw [h0]
    exact hn.trans h_threshold_pos
  refine hB F hd J c t' 0 a b hD hc h_extra_19 ?_ h_approx_bound_16 hBD ?_ ?_ ?_ ?_ ?_
  · rintro (l | _ | l)
    exacts [htJ _, h_threshold_pos, htJ _]
  · rw [poly_eval_via_split_hom, hℬ.trivial, eval₂_X]
  · intro f h0
    have h := beta_eq_sum f
    rw [h0, zero_div] at h
    exact div_ne_zero (hβ f) hAD h.symm
  · intro w i
    exact finite_place_le_one_on_integral_closure_telescoping_and_valuation_sums w (hzf w) (key (b w) _ (morphism_evaluation_at_points (b w)) i)
  · intro v i
    exact infinite_place_bound_on_special_elements v (hzi v) (key (a v) _ (morphism_evaluation_at_points (a v)) i)
  · rw [show (fun f => poly_eval_via_split_hom c t' 0 (ℬ.β f) / ring_hom_from_pq c t' ℬ.D) = _ from funext beta_eq_sum]
    exact hδ

end bounded_height_framework.V.abelian_data
