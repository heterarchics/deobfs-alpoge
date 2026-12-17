module

public import Proofs.induced_char_irreducible_rep

@[expose] public section

namespace spectral_character_approximation

open scoped Classical

open Module


variable {G : Type*} [Group G] [Fintype G]

theorem summable_zero_function : is_linear_combination_of_induced_chars (fun _ : G => (0 : ℂ)) :=
  ⟨Empty, inferInstance, Empty.elim, fun i => i.elim, Empty.elim, fun g => by simp⟩

theorem is_linear_combination_of_induced_chars.add {f f' : G → ℂ} (hf : is_linear_combination_of_induced_chars f) (hf' : is_linear_combination_of_induced_chars f') :
    is_linear_combination_of_induced_chars (fun g => f g + f' g) := by
  obtain ⟨ι, _, H, ψ, n, hn⟩ := hf
  obtain ⟨ι', _, H', ψ', n', hn'⟩ := hf'
  refine ⟨ι ⊕ ι', inferInstance, Sum.elim H H', fun i => match i with
    | .inl i => ψ i
    | .inr i => ψ' i, Sum.elim n n', fun g => ?_⟩
  show f g + f' g = _
  rw [Fintype.sum_sum_type, hn g, hn' g]
  rfl

theorem is_linear_combination_of_induced_chars.mul_le_pow_sum (n : ℤ) {f : G → ℂ} (hf : is_linear_combination_of_induced_chars f) : is_linear_combination_of_induced_chars (fun g => (n : ℂ) * f g) := by
  obtain ⟨ι, _, H, ψ, m, hm⟩ := hf
  refine ⟨ι, inferInstance, H, ψ, fun i => n * m i, fun g => ?_⟩
  simp only [hm g, Finset.mul_sum, Int.cast_mul, mul_assoc]

theorem is_linear_combination_of_induced_chars.summable_finset_sum_spectral_character_approximation {ι : Type*} (s : Finset ι) (f : ι → G → ℂ)
    (hf : ∀ i ∈ s, is_linear_combination_of_induced_chars (f i)) : is_linear_combination_of_induced_chars (fun g => ∑ i ∈ s, f i g) := by
  induction s using Finset.induction_on with
  | empty => simpa using (summable_zero_function (G := G))
  | insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    simpa [Finset.sum_insert ha] using h1.add h2

theorem induced_character_summable (H : Subgroup G) (ψ : H →* ℂˣ) : is_linear_combination_of_induced_chars (induced_character H ψ) :=
  ⟨Unit, inferInstance, fun _ => H, fun _ => ψ, fun _ => 1, fun g => by simp⟩

theorem character_coercion_is_multiplicative (ψ : G →* ℂˣ) : is_linear_combination_of_induced_chars (fun g => (ψ g : ℂ)) := by
  have hc : ∀ g x : G, ψ (x⁻¹ * g * x) = ψ g := fun g x => by
    rw [map_mul, map_mul, map_inv, mul_comm (ψ x)⁻¹ (ψ g), inv_mul_cancel_right]
  have h : ∀ g, induced_character (⊤ : Subgroup G) (ψ.comp (⊤ : Subgroup G).subtype) g = ψ g := by
    intro g
    have kernel_nonzero_2 : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    simp [induced_character, induced_function, hc, Nat.card_eq_fintype_card, kernel_nonzero_2]
  rw [show (fun g => (ψ g : ℂ)) = induced_character ⊤ (ψ.comp (⊤ : Subgroup G).subtype) from
    funext fun g => (h g).symm]
  exact induced_character_summable _ _

end spectral_character_approximation
