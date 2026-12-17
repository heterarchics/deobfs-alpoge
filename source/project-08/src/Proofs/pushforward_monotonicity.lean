module

public import Proofs.ultralimit_module_bound
public import Proofs.matroid_scaling_product

@[expose] public section

open Filter Topology
noncomputable section
namespace entropy_decomposition_determinant.ultraproduct_pseudo_metric_completeness
universe u
open finite_strict_complete_distance
variable {R : Type} [CommRing R] {I : Type} {𝒰 : Ultrafilter I} {M M' : I → finite_strict_complete_distance.{u} R} {N N' : finite_strict_complete_distance.{u} R}
  (U : ultrafilter_limit_structure_matroid_filtration_valuation 𝒰 M N) {ι κ : Type} [Fintype ι] [Fintype κ]

theorem pushforward_monotone_x (U' : ultrafilter_limit_structure_matroid_filtration_valuation 𝒰 M' N') {φ : ∀ i, (M i).tomatroid_structure_entropy_decomposition_determinant_2.Hom (M' i).tomatroid_structure_entropy_decomposition_determinant_2}
    (h : ∀ᶠ i in (𝒰 : Filter I), preserves_length (φ i)) {S T : ∀ i, (M i).Sub ι} (l : U.mk_word S ≤ U.mk_word T) :
    U'.mk_word (fun i => (φ i).app ι (S i)) ≤ U'.mk_word fun i => (φ i).app ι (T i) :=
  (U'.limit_submodule_lattice_hom ι).cls_le_iff_tendsto_rel_zero.2 <| ((U.limit_submodule_lattice_hom ι).cls_le_iff_tendsto_rel_zero.1 l).congr' <|
    h.mono fun i hi => (hi.preserves_length_rel_eq (S i) (T i)).symm

theorem pushforward_respects_equality (U' : ultrafilter_limit_structure_matroid_filtration_valuation 𝒰 M' N') {φ : ∀ i, (M i).tomatroid_structure_entropy_decomposition_determinant_2.Hom (M' i).tomatroid_structure_entropy_decomposition_determinant_2}
    (h : ∀ᶠ i in (𝒰 : Filter I), preserves_length (φ i)) {S T : ∀ i, (M i).Sub ι} (e : U.mk_word S = U.mk_word T) :
    U'.mk_word (fun i => (φ i).app ι (S i)) = U'.mk_word fun i => (φ i).app ι (T i) :=
  le_antisymm (pushforward_monotone_x U U' h e.le) (pushforward_monotone_x U U' h e.ge)

end entropy_decomposition_determinant.ultraproduct_pseudo_metric_completeness
