module
public import Proofs.discriminant_height_bound

@[expose] public section

noncomputable section

namespace bounded_height_framework.height_conjectures_and_cross_ratio

open Module

namespace single_generator_implication

theorem embeddings_agree_on_generating_set {F : Type} [Field F] [NumberField F] {T : Finset F}
    (hT : IntermediateField.adjoin ℚ (T : Set F) = ⊤) {σ τ : F →ₐ[ℚ] ℂ}
    (h : ∀ t ∈ T, σ t = τ t) : σ = τ := by
  exact AlgHom.ext_of_adjoin_eq_top (IntermediateField.adjoin_eq_top_iff.mp hT) fun t ht => h t ht

end single_generator_implication

open single_generator_implication in
theorem main_theorem_10 : single_generator_implication := by
  intro h_vanishing_criterion h_denom_clearing F _ _ T hT
  classical
  set d := finrank ℚ F
  set n := T.card
  let e : T ≃ Fin n := T.equivFin
  let v : (F →ₐ[ℚ] ℂ) × (F →ₐ[ℚ] ℂ) → Fin n → ℂ := fun p i => p.1 (e.symm i) - p.2 (e.symm i)
  let L : Finset (Fin n → ℂ) := (Finset.univ.filter fun p : (F →ₐ[ℚ] ℂ) × (F →ₐ[ℚ] ℂ) => p.1 ≠ p.2).image v
  have hL : ∀ l ∈ L, l ≠ 0 := by
    intro l hl h_last_bound
    obtain ⟨⟨σ, τ⟩, hp, rfl⟩ := Finset.mem_image.mp hl
    refine (Finset.mem_filter.mp hp).2 (embeddings_agree_on_generating_set hT fun t ht => ?_)
    have := congrFun h_last_bound (e ⟨t, ht⟩)
    simpa [v, sub_eq_zero] using this
  have hcard : L.card ≤ d ^ 2 := by
    calc L.card ≤ (Finset.univ.filter fun p : (F →ₐ[ℚ] ℂ) × (F →ₐ[ℚ] ℂ) => p.1 ≠ p.2).card :=
          Finset.card_image_le
      _ ≤ Fintype.card ((F →ₐ[ℚ] ℂ) × (F →ₐ[ℚ] ℂ)) := Finset.card_le_univ _
      _ = d ^ 2 := by rw [Fintype.card_prod, AlgHom.card, sq]
  obtain ⟨c, hc, supported_by_k⟩ := h_vanishing_criterion ℂ n (d ^ 2) L hL hcard
  let c' : F → ℕ := fun x => if h : x ∈ T then c (e ⟨x, h⟩) else 0
  refine ⟨c', fun t => ?_, h_denom_clearing F _ fun σ τ hστ => ?_⟩
  · by_cases h : t ∈ T
    · simp only [c', h, ↓reduceDIte]; exact hc _
    · simp [c', h]
  · by_contra kernel_nonzero_3
    apply supported_by_k (v (σ, τ)) (Finset.mem_image_of_mem v (Finset.mem_filter.mpr ⟨Finset.mem_univ _, kernel_nonzero_3⟩))
    have hsum : ∀ g : F → ℂ, ∑ t ∈ T, g t = ∑ i : Fin n, g (e.symm i) := by
      intro g
      rw [← Finset.sum_coe_sort T g]
      exact (Equiv.sum_comp e.symm (fun t : T => g t)).symm
    have hc' : ∀ i : Fin n, c' (e.symm i) = c i := by
      intro i
      simp [c', e]
    have key : σ (∑ t ∈ T, (c' t : F) * t) - τ (∑ t ∈ T, (c' t : F) * t) =
        ∑ i : Fin n, (c i : ℂ) * v (σ, τ) i := by
      simp only [map_sum, map_mul, map_natCast, ← Finset.sum_sub_distrib, ← mul_sub]
      rw [hsum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hc']
    rw [← key, hστ, sub_self]

end bounded_height_framework.height_conjectures_and_cross_ratio
