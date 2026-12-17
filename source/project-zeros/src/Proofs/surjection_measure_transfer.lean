module

public import Proofs.free_lattice_independence

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.matrix_word_data.surjection_transfer

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {Γ Γ' Δ : Type} [Fintype Γ] [Fintype Γ'] [Fintype Δ]

theorem surjective_prod_map_surjective {A B Y : Type} [Fintype A] [Fintype B] [Fintype Y] {f : A → B}
    (hf : uniform_fiber_cardinality f) : uniform_fiber_cardinality (Prod.map f (id : Y → Y)) := by
  rintro ⟨s, y⟩
  let e : {p : A × Y // Prod.map f id p = (s, y)} ≃ {a // f a = s} :=
    { toFun := fun p => ⟨p.1.1, congrArg Prod.fst p.2⟩
      invFun := fun a => ⟨(a.1, y), by simp [a.2]⟩
      left_inv := fun p => by
        obtain ⟨⟨a, y'⟩, hp⟩ := p
        have hy : y' = y := congrArg Prod.snd hp
        subst hy
        rfl
      right_inv := fun a => rfl }
  rw [Nat.card_congr e, Fintype.card_prod, Fintype.card_prod, ← mul_assoc, hf s]

theorem le_transfer_along_surjection {act : Γ → Δ → Γ} {act' : Γ' → Δ → Γ'} {ξ : approximation_data_field_sieve_construction w Γ} {y : approximation_data_field_sieve_construction w Δ} {δ : ℝ}
    (h : Le act ξ y δ) {f : Γ' → Γ} (hf : uniform_fiber_cardinality f) (hbij : ∀ d, Function.Bijective fun a => act' a d)
    (hcomm : ∀ a d, f (act' a d) = act (f a) d) : Le act' (preimage_2 f hf ξ) y δ := by
  refine ⟨hbij, fun A X h_mul_le_16 => ?_⟩
  have hU : uniform_random_variable fun o => (f (A o), X o) := uniform_random_variable.comp h_mul_le_16 (surjective_prod_map_surjective (Y := Δ) hf)
  have h3 := h.2 (fun o => f (A o)) X hU
  show dist (ξ.Y (fun o => f (A o)) ⊞₂ y.Y X) (ξ.Y (fun o => f (act' (A o) (X o))) ⊞₂ y.Y X) ≤ δ
  simp only [hcomm]
  exact h3

theorem le_invariant_measure_zero_error {Θ : Type} [Fintype Θ] {act : Γ → Δ → Γ}
    (hbij : ∀ d, Function.Bijective fun a => act a d) (ρ : ℝ≥0) (φ : Γ → Θ) (hφ : ∀ a d, φ (act a d) = φ a) :
    Le act (perturbed_element_construction ρ φ (zero_2 : approximation_data_field_sieve_construction w Γ)) (zero_2 : approximation_data_field_sieve_construction w Δ) 0 := by
  refine ⟨hbij, fun A X _ => ?_⟩
  have hY : (perturbed_element_construction ρ φ (zero_2 : approximation_data_field_sieve_construction w Γ)).Y (fun o => act (A o) (X o)) = (perturbed_element_construction ρ φ (zero_2 : approximation_data_field_sieve_construction w Γ)).Y A := by
    show (zero_2 : approximation_data_field_sieve_construction w Γ).Y (fun o => act (A o) (X o)) ⊞₂ ρ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o => φ (act (A o) (X o))) =
      (zero_2 : approximation_data_field_sieve_construction w Γ).Y A ⊞₂ ρ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o => φ (A o))
    simp only [hφ]
    rfl
  rw [hY, dist_self]

end spectral_character_approximation.matrix_word_data.surjection_transfer
