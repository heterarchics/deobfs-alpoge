module

public import Proofs.character_induced_linear_combination
public import Proofs.character_induced_product
public import Proofs.howland_subgroup_closure

@[expose] public section

namespace spectral_character_approximation

open scoped Classical

open Module


theorem character_decomposition_holds : character_decomposition_spectral_character_approximation := by
  intro G _ _ V _ _ _ ρ
  obtain ⟨ι, _, H, a, hq, h1⟩ := constant_one_decomposition G
  have key : ∀ g, ρ.character g =
      ∑ i ∈ Finset.univ, (a i : ℂ) * induced_function (H i) (fun h => ρ.character (h : G)) g := by
    intro g
    calc ρ.character g = ρ.character g * ∑ i, (a i : ℂ) * induced_character (H i) 1 g := by
          rw [h1 g, mul_one]
      _ = _ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← character_times_induced]
          ring
  have hc : is_linear_combination_of_induced_chars ρ.character := by
    have : is_linear_combination_of_induced_chars (fun g =>
        ∑ i ∈ Finset.univ, (a i : ℂ) * induced_function (H i) (fun h => ρ.character (h : G)) g) := by
      refine is_linear_combination_of_induced_chars.summable_finset_sum_spectral_character_approximation _ _ fun i _ => is_linear_combination_of_induced_chars.mul_le_pow_sum _ (is_linear_combination_of_induced_chars.induced_function (H i) ?_)
      exact character_is_linear_combination_of_induced_chars (hq i) (ρ.comp (H i).subtype)
    convert this using 1
    funext g
    exact key g
  exact hc

end spectral_character_approximation
