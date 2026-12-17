import Proofs.germ_extension_height_bounds_2

noncomputable section
namespace bounded_height_framework_2.V.height_bound_roth_theorem.germ_extension_height_bounds.germ_extension_and_height_bounds
open MvPolynomial NumberField Module Matrix Height bounded_height_framework_2.V.four_distinct_indices bounded_height_framework_2.V.primcodable_structure bounded_height_framework_2.V.height_bound_roth_theorem
open Fintype (card)

private theorem square_le_exponential_bound_exponential_growth_bounds_3 (a β : ℕ) : a ^ 2 ≤ exponential_bound_height_bound_roth_theorem a β := by
  unfold exponential_bound_height_bound_roth_theorem
  have h₁ : a ^ 2 ≤ (a + 11) ^ 163 * (β + 1) :=
    calc a ^ 2 ≤ (a + 11) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      _ ≤ (a + 11) ^ 163 := Nat.pow_le_pow_right (by omega) (by norm_num)
      _ ≤ (a + 11) ^ 163 * (β + 1) := Nat.le_mul_of_pos_right _ (by omega)
  exact (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_right (by norm_num) h₁)

private theorem tower_exponent_bound_sq_le_iterate_Q (a β : ℕ) : tower_exponent_bound_height_bound_roth_theorem 0 (exponential_bound_height_bound_roth_theorem a β) ^ 2 ≤ iterate_Q a β := by
  unfold iterate_Q
  have h : 1 ≤ tower_exponent_bound_height_bound_roth_theorem 0 (exponential_bound_height_bound_roth_theorem a β) := Nat.one_le_two_pow
  exact Nat.pow_le_pow_right h (by norm_num)

private theorem empty_indexed_derivation_wronskian_nonzero (K : Type) [Field K] [CharZero K] (x : Fin 0 → K) :
    wronskian_determinant_diophantine_approximation_framework_2_2 (Fin.elim0 : Fin 0 → Derivation ℚ K K) x ≠ 0 := by
  unfold wronskian_determinant_diophantine_approximation_framework_2_2
  simp [Matrix.det_isEmpty]

theorem germ_extension_existence_germ_extension_and_height_bounds : germ_extension_auxiliary := by
  intro hlift h_val_compat_3 hreg group_morphism_eq_of_hom_eq hrows hbasis F σ _ _ _ a β X L r 𝒢 𝒢' ε c ξ hX hs hσ hR hT hc he hU halg
  have hcard : 𝒢'.s ≤ 𝒢.s := by
    simpa using Fintype.card_le_of_surjective _ he
  have hy : ∀ k, 𝒢'.is_regular_at_valuation_homogeneous_polynomials_3 X (L + threshold_power (iterate_Q a β) 1) ((ε.j ∘ c) k) ∧
      ∃ q : ℚ, 𝒢'.z.val ((ε.j ∘ c) k) = q := by
    intro k
    refine ⟨(hreg F 𝒢' 0 X L).1 _ _ _ (by omega) le_rfl (Nat.le_add_right _ _)
      (group_morphism_eq_of_hom_eq.1 ℚ F 𝒢 𝒢' ε X L _ (hc k)), 𝒢.z.val (c k), ?_⟩
    rw [Function.comp_apply, (ε.val _ (hc k).1).2, eq_ratCast]
  have height_bound_bilinear : LinearIndependent F (𝒢'.row_at_label (𝒢'.D ∘ ε.e) (ε.j ∘ c)).row := by
    refine hrows F 𝒢' (Fin 𝒢.s) _ ε.e (ε.j ∘ c) ε.e.injective fun k => ?_
    obtain ⟨m, hm⟩ := hT k
    exact ⟨m, by simp [hm, ε.coord]⟩
  have h_algebraic_independence : algebraic_over_adjoined (exponential_bound_height_bound_roth_theorem a β) (ε.j ∘ c) (ξ ∘ (Fin.elim0 : Fin 0 → σ ⊕ Fin r)) ξ := by
    have h : ξ ∘ (Fin.elim0 : Fin 0 → σ ⊕ Fin r) = Fin.elim0 := funext fun i => i.elim0
    rw [h]
    exact halg
  exact hlift F 𝒢' (exponential_bound_height_bound_roth_theorem a β) (iterate_Q a β) X (L + threshold_power (iterate_Q a β) 1) 0 (σ ⊕ Fin r)
    (σ × Fin (finrank ℚ F)) (Fin 𝒢.s) ξ (ε.j ∘ c) Fin.elim0 Fin.elim0 (𝒢'.D ∘ ε.e)
    (tower_exponent_bound_sq_le_iterate_Q a β) (hcard.trans (hs.trans (square_le_exponential_bound_exponential_growth_bounds_3 a β)))
    (h_val_compat_3 F 𝒢 𝒢' ε _ X _ 6 he hR) hU (hbasis hreg ℚ F 𝒢 𝒢' ε X _ he hX)
    (by rw [Fintype.card_prod, Fintype.card_fin]; exact hσ.trans (square_le_exponential_bound_exponential_growth_bounds_3 a β)) hy
    (fun k => k.elim0) (fun i => i.elim0) (empty_indexed_derivation_wronskian_nonzero _ _) height_bound_bilinear h_algebraic_independence

end bounded_height_framework_2.V.height_bound_roth_theorem.germ_extension_height_bounds.germ_extension_and_height_bounds
