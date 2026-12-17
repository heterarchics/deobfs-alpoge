module
public import Proofs.truncated_sum_lattice

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section

open scoped NNReal

namespace additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.swap_structure.field_update_swap_composition

open additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open scoped Classical in
theorem update_position_composes_with_swap {κ ν : Type} (pos : κ → ν) (hpos : Function.Injective pos) (α₀ : κ) (x y : ν)
    (hx : pos α₀ = x) (hy : y ∉ Set.range pos) (σ : L ≃ₐ[ℚ] L) (ad_invariant_set : κ → ℕ → ℝ → ℝ≥0) :
    main_construction_data_additive_combinatorics_sieve.extend_pos_to_finset (Function.update pos α₀ y) σ ad_invariant_set = main_construction_data_additive_combinatorics_sieve.extend_pos_to_finset pos σ ad_invariant_set ∘ Equiv.swap (x, σ) (y, σ) := by
  classical
  have hyx : y ≠ x := fun h => hy ⟨α₀, hx.trans h.symm⟩
  have h_update_col : ∀ β, Function.update pos α₀ y β = if β = α₀ then y else pos β := fun β => by
    rw [Function.update_apply]
  have hinj : Function.Injective (Function.update pos α₀ y) := by
    intro a b hab
    rw [h_update_col, h_update_col] at hab
    by_cases ha : a = α₀ <;> by_cases hb : b = α₀
    · rw [ha, hb]
    · rw [if_pos ha, if_neg hb] at hab
      exact absurd ⟨b, hab.symm⟩ hy
    · rw [if_neg ha, if_pos hb] at hab
      exact absurd ⟨a, hab⟩ hy
    · rw [if_neg ha, if_neg hb] at hab
      exact hpos hab
  funext ⟨γ, τ'⟩
  rw [Function.comp_apply]
  by_cases hτ : τ' = σ
  · rw [hτ]
    by_cases hγx : γ = x
    · rw [hγx, Equiv.swap_apply_left]
      simp only [main_construction_data_additive_combinatorics_sieve.extend_pos_to_finset, if_true]
      rw [Function.extend_apply' _ _ _ ?_, Function.extend_apply' _ _ _ ?_]
      · rfl
      · rintro ⟨a, ha⟩
        exact hy ⟨a, ha⟩
      · rintro ⟨a, ha⟩
        rw [h_update_col] at ha
        by_cases h : a = α₀
        · rw [if_pos h] at ha
          exact hyx ha
        · rw [if_neg h] at ha
          exact h (hpos (ha.trans hx.symm))
    by_cases gamma_fixes_y : γ = y
    · rw [gamma_fixes_y, Equiv.swap_apply_right]
      simp only [main_construction_data_additive_combinatorics_sieve.extend_pos_to_finset, if_true]
      have h1 : Function.update pos α₀ y α₀ = y := by rw [h_update_col, if_pos rfl]
      rw [← hx, hpos.extend_apply]
      have h2 := hinj.extend_apply ad_invariant_set 0 α₀
      rwa [h1] at h2
    have kernel_nonzero : (γ, σ) ≠ (x, σ) := fun h => hγx (congrArg Prod.fst h)
    have hne' : (γ, σ) ≠ (y, σ) := fun h => gamma_fixes_y (congrArg Prod.fst h)
    rw [Equiv.swap_apply_of_ne_of_ne kernel_nonzero hne']
    simp only [main_construction_data_additive_combinatorics_sieve.extend_pos_to_finset, if_true]
    by_cases hr : ∃ β, pos β = γ
    · obtain ⟨β, rfl⟩ := hr
      have hβ : β ≠ α₀ := fun h => hγx (by rw [h, hx])
      have hβ' : Function.update pos α₀ y β = pos β := by rw [h_update_col, if_neg hβ]
      rw [hpos.extend_apply]
      have h2 := hinj.extend_apply ad_invariant_set 0 β
      rwa [hβ'] at h2
    · rw [Function.extend_apply' _ _ _ hr, Function.extend_apply' _ _ _ ?_]
      rintro ⟨a, ha⟩
      rw [h_update_col] at ha
      by_cases h : a = α₀
      · rw [if_pos h] at ha
        exact gamma_fixes_y ha.symm
      · rw [if_neg h] at ha
        exact hr ⟨a, ha⟩
  · have kernel_nonzero : (γ, τ') ≠ (x, σ) := fun h => hτ (congrArg Prod.snd h)
    have hne' : (γ, τ') ≠ (y, σ) := fun h => hτ (congrArg Prod.snd h)
    rw [Equiv.swap_apply_of_ne_of_ne kernel_nonzero hne']
    simp only [main_construction_data_additive_combinatorics_sieve.extend_pos_to_finset, if_neg hτ]

end additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.swap_structure.field_update_swap_composition
