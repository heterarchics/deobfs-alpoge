module

public import Proofs.ultraproduct_module_limits
public import Proofs.scaled_product_modules

@[expose] public section

open Filter Topology
noncomputable section
namespace entropy_decomposition_determinant.ultraproduct_pseudo_metric_completeness
universe u
open finite_strict_complete_distance
variable {R : Type} [CommRing R] {I : Type} {𝒰 : Ultrafilter I} {M M' : I → finite_strict_complete_distance.{u} R}
  {N N' : finite_strict_complete_distance.{u} R}
  (U : ultraproduct_module_structure_matroid_filtration_valuation 𝒰 M N) {ι κ : Type} [Fintype ι] [Fintype κ]

private theorem filter_eventually_hom_preserves_dim (U' : ultraproduct_module_structure_matroid_filtration_valuation 𝒰 M' N') {φ : ∀ i, (M i).tomatroid_structure_entropy_decomposition_determinant_4.Hom (M' i).tomatroid_structure_entropy_decomposition_determinant_4}
    (h : ∀ᶠ i in (𝒰 : Filter I), preserves_length (φ i)) (S : ∀ i, (M i).Sub ι) :
    theta_log_map (U'.zmod_char_group_homomorphism fun i => (φ i).app ι (S i)) = theta_log_map (U.zmod_char_group_homomorphism S) := by
  rw [U'.ultralimit_map_preserves_rank, U.ultralimit_map_preserves_rank]
  exact ultrafilter_limit_congr_entropy_decomposition_determinant_3 (h.mono fun i hi => hi ι (S i))

theorem filter_eventually_hom_preserves_le (U' : ultraproduct_module_structure_matroid_filtration_valuation 𝒰 M' N') {φ : ∀ i, (M i).tomatroid_structure_entropy_decomposition_determinant_4.Hom (M' i).tomatroid_structure_entropy_decomposition_determinant_4}
    (h : ∀ᶠ i in (𝒰 : Filter I), preserves_length (φ i)) {S T : ∀ i, (M i).Sub ι} (l : U.zmod_char_group_homomorphism S ≤ U.zmod_char_group_homomorphism T) :
    U'.zmod_char_group_homomorphism (fun i => (φ i).app ι (S i)) ≤ U'.zmod_char_group_homomorphism fun i => (φ i).app ι (T i) := by
  rw [← inf_eq_left]
  refine eq_of_le_of_not_lt inf_le_left fun hlt => (val_strictMono_x hlt).ne ?_
  rw [← U'.ultraproduct_map_preserves_inf, filter_eventually_hom_preserves_dim U U' h, ← inf_eq_left.2 l, ← U.ultraproduct_map_preserves_inf, ← filter_eventually_hom_preserves_dim U U' h]
  congr 2
  exact funext fun i => (((φ i).app ι).map_inf' _ _).symm

theorem pushforward_respects_equality (U' : ultraproduct_module_structure_matroid_filtration_valuation 𝒰 M' N') {φ : ∀ i, (M i).tomatroid_structure_entropy_decomposition_determinant_4.Hom (M' i).tomatroid_structure_entropy_decomposition_determinant_4}
    (h : ∀ᶠ i in (𝒰 : Filter I), preserves_length (φ i)) {S T : ∀ i, (M i).Sub ι} (e : U.zmod_char_group_homomorphism S = U.zmod_char_group_homomorphism T) :
    U'.zmod_char_group_homomorphism (fun i => (φ i).app ι (S i)) = U'.zmod_char_group_homomorphism fun i => (φ i).app ι (T i) :=
  le_antisymm (filter_eventually_hom_preserves_le U U' h e.le) (filter_eventually_hom_preserves_le U U' h e.ge)

end entropy_decomposition_determinant.ultraproduct_pseudo_metric_completeness
