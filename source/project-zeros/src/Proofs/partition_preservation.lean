module

public import Proofs.spec_index_filtration
import Proofs.equidistribution_independence
import Proofs.independence_factorization

@[expose] public section

noncomputable section
namespace spectral_character_approximation.main_structure_spectral_character_approximation.filtration_truncation.spectral_index_splitting
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds

theorem equal_partition_preservation {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {Z : product_finite_type → Γ} {Z' : product_finite_type → Δ} (one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable Z)
    (h : ∀ ω ω', Z ω = Z ω' ↔ Z' ω = Z' ω') (hc : Fintype.card Γ = Fintype.card Δ) : uniform_random_variable Z' := by
  choose g hg using one_point_weighted_sum_probabilistic_independence_bounds.surjective
  have hZ' : Z' = (fun x => Z' (g x)) ∘ Z := funext fun ω => ((h _ _).1 (hg (Z ω))).symm
  have hinj : Function.Injective fun x => Z' (g x) := fun x y hxy =>
    calc x = Z (g x) := (hg x).symm
      _ = Z (g y) := (h _ _).2 hxy
      _ = y := hg y
  rw [hZ']
  exact modular_pair_constructions.bijective_map_preserves_independent one_point_weighted_sum_probabilistic_independence_bounds ((Fintype.bijective_iff_injective_and_card _).2 ⟨hinj, hc⟩)

end spectral_character_approximation.main_structure_spectral_character_approximation.filtration_truncation.spectral_index_splitting

end
