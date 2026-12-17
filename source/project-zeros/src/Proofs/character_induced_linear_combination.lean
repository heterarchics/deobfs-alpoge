module

public import Proofs.induced_character_summability
public import Proofs.induced_character_composition
public import Proofs.cyclic_normal_subgroup
public import Proofs.rep_complement_decomposition
public import Proofs.group_hom_pullback
public import Proofs.noncentral_abelian_subgroup
public import Proofs.character_normal_subgroup
public import Proofs.abelian_irreducible_character

@[expose] public section

namespace spectral_character_approximation

open scoped Classical

open Module

private theorem character_zero_on_subsingleton {H W : Type} [Group H] [AddCommGroup W]
    [Module ℂ W] [Subsingleton W] (τ : Representation ℂ H W) :
    τ.character = fun _ => 0 := by
  funext h
  have : τ h = 0 := LinearMap.ext fun x => Subsingleton.elim _ _
  rw [Representation.character, this, map_zero]

private theorem count_decomposition_bound (n : ℕ) : ∀ (H : Type) [Group H] [Fintype H], Nat.card H ≤ n →
    has_cyclic_normal_p_subgroup H → ∀ (m : ℕ) (W : Type) [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
      (τ : Representation ℂ H W), finrank ℂ W ≤ m → is_linear_combination_of_induced_chars τ.character := by
  induction n with
  | zero =>
    intro H _ _ hc
    have := Nat.card_pos (α := H)
    omega
  | succ n ihn =>
    intro H _ _ hc hH m
    induction m with
    | zero =>
      intro W _ _ _ τ hm
      have : Subsingleton W := Module.finrank_zero_iff.mp (show finrank ℂ W = 0 by omega)
      rw [character_zero_on_subsingleton]
      exact summable_zero_function
    | succ m inductive_result =>
      intro W _ _ _ τ hm
      by_cases hW : Nontrivial W
      swap
      · have : Subsingleton W := not_nontrivial_iff_subsingleton.mp hW
        rw [character_zero_on_subsingleton]
        exact summable_zero_function
      by_cases hirr : is_irreducible_representation τ
      swap
      · obtain ⟨W₁, W₂, _, _, _, _, _, _, τ₁, τ₂, h₁, h₂, hsum⟩ :=
          irreducible_decomposition_character τ hW hirr
        have := (inductive_result W₁ τ₁ (by omega)).add (inductive_result W₂ τ₂ (by omega))
        convert this using 1
        funext h
        exact hsum h
      by_cases h_faithful_smul : Function.Injective τ
      swap
      · obtain ⟨Q, _, _, π, τ', hπ, hQ, rfl⟩ := noninjective_rep_factors_through_smaller_group τ h_faithful_smul
        have h_intro_26 : Nat.card Q ≤ n := by
          rw [Nat.card_eq_fintype_card] at hc ⊢
          omega
        have := ihn Q h_intro_26 (hH.quotient_inherits_property π hπ) (finrank ℂ W) W τ' le_rfl
        exact this.pullback_preserves_property_spectral_character_approximation π hπ
      by_cases hc' : ∀ a b : H, a * b = b * a
      · obtain ⟨ψ, hψ⟩ := abelian_irreducible_character_homomorphism τ hirr hc'
        rw [show τ.character = fun h => (ψ h : ℂ) from funext hψ]
        exact character_coercion_is_multiplicative ψ
      push_neg at hc'
      obtain ⟨A, hA, h_chart_def, hnc⟩ := noncentral_normal_abelian_subgroup hH hc'
      obtain ⟨S, W', _, _, _, τ', hS, hχ⟩ := character_decomposition_normal_subgroup τ hirr h_faithful_smul A hA h_chart_def hnc
      have hSn : Nat.card S ≤ n := by
        have h1 : Nat.card S ≤ Nat.card H := Subgroup.card_le_card_group S
        have h2 : Nat.card S ≠ Nat.card H := fun h => hS (Subgroup.card_eq_iff_eq_top S |>.mp h)
        omega
      have := ihn S hSn (hH.indexed_set_is_subgroup S) (finrank ℂ W') W' τ' le_rfl
      rw [show τ.character = induced_function S τ'.character from funext hχ]
      exact this.induced_function S

theorem character_is_linear_combination_of_induced_chars {H : Type} [Group H] [Fintype H] (hH : has_cyclic_normal_p_subgroup H)
    {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (τ : Representation ℂ H W) : is_linear_combination_of_induced_chars τ.character :=
  count_decomposition_bound _ H le_rfl hH _ W τ le_rfl

end spectral_character_approximation
