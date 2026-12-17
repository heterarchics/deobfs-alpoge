module

public import Proofs.ultraproduct_module_limits
public import Proofs.empty_module_7

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
universe u

namespace matroid_structure_entropy_decomposition_determinant_4
variable {R : Type} [CommRing R] {I : Type} {M : I → matroid_structure_entropy_decomposition_determinant_4.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

def direct_sum_subspace (S : ∀ i, (M i).Sub ι) : Submodule R (ι → ∀ i, (M i).W) :=
  ⨅ i, (S i).1.comap (LinearMap.compLeft (LinearMap.proj i) ι)
omit [Fintype ι] in
theorem membership_in_superset_componentwise {S : ∀ i, (M i).Sub ι} {x} : x ∈ direct_sum_subspace S ↔ ∀ i, (fun k => x k i) ∈ (S i).1 :=
  Submodule.mem_iInf _
def pi_submodule_bundle (S : ∀ i, (M i).Sub ι) : (matroid_structure_entropy_decomposition_determinant_4.iInf_mem_x M).Sub ι := ⟨direct_sum_subspace S, S, fun _ => membership_in_superset_componentwise⟩
omit [Fintype ι] in
theorem pi_mem_iff_forall_mem {S : ∀ i, (M i).Sub ι} {x} : x ∈ (pi_submodule_bundle S).1 ↔ ∀ i, (fun k => x k i) ∈ (S i).1 :=
  membership_in_superset_componentwise
end matroid_structure_entropy_decomposition_determinant_4

namespace finite_strict_complete_distance.ultraproduct_module_structure_matroid_filtration_valuation
variable {R : Type} [CommRing R] {I : Type} {𝒰 : Ultrafilter I} {M : I → finite_strict_complete_distance.{u} R}
  {N : finite_strict_complete_distance.{u} R}
  (U : ultraproduct_module_structure_matroid_filtration_valuation 𝒰 M N) {ι κ : Type} [Fintype ι] [Fintype κ]

def bounded_lattice_hom_of_pi_sub (ι : Type) [Fintype ι] : BoundedLatticeHom (∀ i, (M i).Sub ι) (N.Sub ι) where
  toFun := U.zmod_char_group_homomorphism
  map_sup' := U.ultraproduct_map_preserves_sup
  map_inf' := U.ultraproduct_map_preserves_inf
  map_top' := U.ultraproduct_cls_top
  map_bot' := U.ultraproduct_cls_bot
theorem U_commutes_with_iInf {J : Type} [Fintype J] (S : J → ∀ i, (M i).Sub ι) :
    U.zmod_char_group_homomorphism (fun i => ⨅ j, S j i) = ⨅ j, U.zmod_char_group_homomorphism (S j) := by
  have e : (fun i => ⨅ j, S j i) = ⨅ j, S j := by ext1 i; rw [iInf_apply]
  rw [e, ← Finset.inf_univ_eq_iInf, ← Finset.inf_univ_eq_iInf]
  exact map_finset_inf (U.bounded_lattice_hom_of_pi_sub ι) Finset.univ S
theorem U_commutes_with_iSup {J : Type} [Fintype J] (S : J → ∀ i, (M i).Sub ι) :
    U.zmod_char_group_homomorphism (fun i => ⨆ j, S j i) = ⨆ j, U.zmod_char_group_homomorphism (S j) := by
  have e : (fun i => ⨆ j, S j i) = ⨆ j, S j := by ext1 i; rw [iSup_apply]
  rw [e, ← Finset.sup_univ_eq_iSup, ← Finset.sup_univ_eq_iSup]
  exact map_finset_sup (U.bounded_lattice_hom_of_pi_sub ι) Finset.univ S
def bounded_lattice_hom_construction {C : ℝ} (hC : ∀ i, (M i).lift_sum_formula ≤ C) :
    valued_complete_lattice.ultraproduct_module_structure_matroid_filtration_valuation 𝒰 (fun i => (M i).Sub Unit) (N.Sub Unit) where
  cls := (U.bounded_lattice_hom_of_pi_sub Unit).toLatticeHom
  surj := (U.ultraproduct_submodule_lattice_hom Unit).surj
  val_cls_eq_limit := (U.ultraproduct_submodule_lattice_hom Unit).val_cls_eq_limit
  bdd := (U.ultraproduct_submodule_lattice_hom Unit).bdd
end finite_strict_complete_distance.ultraproduct_module_structure_matroid_filtration_valuation

end entropy_decomposition_determinant
