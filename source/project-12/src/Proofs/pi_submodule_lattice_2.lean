module

public import Proofs.ultralimit_module_bound
public import Proofs.empty_module_17

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
universe u

namespace matroid_structure_entropy_decomposition_determinant_2
variable {R : Type} [CommRing R] {I : Type} {M : I → matroid_structure_entropy_decomposition_determinant_2.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

def pi_submodule_of_family (S : ∀ i, (M i).Sub ι) : Submodule R (ι → ∀ i, (M i).W) :=
  ⨅ i, (S i).1.comap (LinearMap.compLeft (LinearMap.proj i) ι)
omit [Fintype ι] in
theorem membership_in_sup_submodule_iff {S : ∀ i, (M i).Sub ι} {x} : x ∈ pi_submodule_of_family S ↔ ∀ i, (fun k => x k i) ∈ (S i).1 :=
  Submodule.mem_iInf _
def pi_submodule_bundle (S : ∀ i, (M i).Sub ι) : (matroid_structure_entropy_decomposition_determinant_2.Sub_prod M).Sub ι := ⟨pi_submodule_of_family S, S, fun _ => membership_in_sup_submodule_iff⟩
omit [Fintype ι] in
theorem mem_pi_submodule_bundle_iff {S : ∀ i, (M i).Sub ι} {x} : x ∈ (pi_submodule_bundle S).1 ↔ ∀ i, (fun k => x k i) ∈ (S i).1 := membership_in_sup_submodule_iff
end matroid_structure_entropy_decomposition_determinant_2

namespace finite_strict_complete_distance.ultrafilter_limit_structure_matroid_filtration_valuation
variable {R : Type} [CommRing R] {I : Type} {𝒰 : Ultrafilter I} {M : I → finite_strict_complete_distance.{u} R} {N : finite_strict_complete_distance.{u} R}
  (U : ultrafilter_limit_structure_matroid_filtration_valuation 𝒰 M N) {ι κ : Type} [Fintype ι] [Fintype κ]

def bounded_lattice_hom_of_pi_sub (ι : Type) [Fintype ι] : BoundedLatticeHom (∀ i, (M i).Sub ι) (N.Sub ι) where
  toFun := U.mk_word
  map_sup' := U.lattice_hom_map_sup
  map_inf' := U.lattice_hom_map_inf
  map_top' := U.cls_top_eq_top
  map_bot' := U.cls_bot_eq_bot
theorem lattice_hom_preserves_infi {J : Type} [Fintype J] (S : J → ∀ i, (M i).Sub ι) :
    U.mk_word (fun i => ⨅ j, S j i) = ⨅ j, U.mk_word (S j) := by
  have e : (fun i => ⨅ j, S j i) = Finset.univ.inf S := by
    rw [Finset.inf_univ_eq_iInf]
    exact funext fun i => (iInf_apply).symm
  rw [e, ← Finset.inf_univ_eq_iInf]
  exact map_finset_inf (U.bounded_lattice_hom_of_pi_sub ι) _ S
theorem lattice_hom_preserves_sup {J : Type} [Fintype J] (S : J → ∀ i, (M i).Sub ι) :
    U.mk_word (fun i => ⨆ j, S j i) = ⨆ j, U.mk_word (S j) := by
  have e : (fun i => ⨆ j, S j i) = Finset.univ.sup S := by
    rw [Finset.sup_univ_eq_iSup]
    exact funext fun i => (iSup_apply).symm
  rw [e, ← Finset.sup_univ_eq_iSup]
  exact map_finset_sup (U.bounded_lattice_hom_of_pi_sub ι) _ S
def bounded_sublattice_instance {C : ℝ} (hC : ∀ i, (M i).top_val ≤ C) : valued_complete_lattice.ultrafilter_limit_structure_matroid_filtration_valuation 𝒰 (fun i => (M i).Sub Unit) (N.Sub Unit) where
  cls := (U.bounded_lattice_hom_of_pi_sub Unit).toLatticeHom
  surj := U.lifted_map_surjective
  val_cls_eq_limit := U.ultralimit_map_preserves_rank
  bdd := ⟨C, .of_forall hC⟩
end finite_strict_complete_distance.ultrafilter_limit_structure_matroid_filtration_valuation

end entropy_decomposition_determinant
