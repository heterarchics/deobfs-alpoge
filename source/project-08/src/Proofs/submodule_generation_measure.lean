module

public import Proofs.mass_distribution_step_fn
import Proofs.block_diag_submodule

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber

inductive submodule_generation_predicate {M : finite_strict_complete_distance.{0} ℚ} (B : Set (M.Sub Unit)) : ∀ (ι : Type) [Fintype ι], M.Sub ι → Prop
  | sum {ι κ : Type} [Fintype ι] [Fintype κ] (v : Matrix ι κ ℚ) (U : κ → M.Sub Unit) :
      (∀ k, U k ∈ B ∨ U k = ⊤) → submodule_generation_predicate B ι (⨆ k, matroid_structure_entropy_decomposition_determinant_2.Sub.Sub_scaled (fun i => v i k) (U k))
  | ker {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] (v : Matrix κ ι ℚ) (U : ι → M.Sub Unit) :
      (∀ i, U i ∈ B ∨ U i = ⊤) →
      submodule_generation_predicate B ι ((⨆ i, matroid_structure_entropy_decomposition_determinant_2.Sub.Sub_scaled (Pi.single i 1) (U i)) ⊓ matroid_structure_entropy_decomposition_determinant_2.Sub.reindex_T v ⊥)

section
variable {M : finite_strict_complete_distance.{0} ℚ} {B : Set (M.Sub Unit)} {J ρ : Type} [Fintype J] [Fintype ρ] {U : J → M.Sub Unit}

private theorem sub_module_map_eq_supr (t : Matrix ρ (Unit × J) ℚ) (U : J → M.Sub Unit) :
    (matroid_structure_entropy_decomposition_determinant_2.Sub.Sub_prod U).map t = (⨆ j, matroid_structure_entropy_decomposition_determinant_2.Sub.Sub_scaled (fun i => t i ((), j)) (U j) : M.Sub ρ) :=
  (finite_strict_complete_distance.sup_span_matrix_eq_map (fun i j => t i ((), j)) U).symm

private theorem map_sub_module_preserves_property (hU : ∀ j, U j ∈ B ∨ U j = ⊤) (t : Matrix ρ (Unit × J) ℚ) :
    submodule_generation_predicate B ρ ((matroid_structure_entropy_decomposition_determinant_2.Sub.Sub_prod U).map t) :=
  sub_module_map_eq_supr t U ▸ submodule_generation_predicate.sum (fun i j => t i ((), j)) U hU

private theorem inf_map_sub_module_satisfies_property (hU : ∀ j, U j ∈ B ∨ U j = ⊤) (t : Matrix ρ (Unit × J) ℚ) :
    submodule_generation_predicate B (Unit × J) (matroid_structure_entropy_decomposition_determinant_2.Sub.Sub_prod U ⊓ matroid_structure_entropy_decomposition_determinant_2.Sub.reindex_T t ⊥) := by
  classical
  have sum : (⨆ i : Unit × J, matroid_structure_entropy_decomposition_determinant_2.Sub.Sub_scaled (Pi.single i 1) (U i.2) : M.Sub (Unit × J)) = matroid_structure_entropy_decomposition_determinant_2.Sub.Sub_prod U := by
    rw [← matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_one (matroid_structure_entropy_decomposition_determinant_2.Sub.Sub_prod U), sub_module_map_eq_supr, iSup_prod, iSup_unique]
    refine iSup_congr fun j => congrArg (matroid_structure_entropy_decomposition_determinant_2.Sub.Sub_scaled · (U j)) (funext fun i => ?_)
    rw [Matrix.one_apply, Pi.single_apply]
  exact sum ▸ submodule_generation_predicate.ker t (fun i => U i.2) fun i => hU i.2

private theorem property_implies_divisibility {ι κ : Type} [Fintype ι] [Fintype κ] {T : M.Sub κ}
    (h : ∀ {ρ : Type} [Fintype ρ] (S : M.Sub ρ), submodule_generation_predicate B ρ S → block_diag_submodule_rank.prod_sub_rank_multiplicative T S) {S : M.Sub ι} (hS : matroid_structure_entropy_decomposition_determinant_2.sub_module_closure_inductive B ι S) :
    block_diag_submodule_rank.prod_sub_rank_multiplicative T S := by
  obtain ⟨n, m, U, k, p, hU, rfl⟩ := hS.normal_form
  exact block_diag_submodule_rank.complement_map_preserves_complementarity (fun t => h _ (map_sub_module_preserves_property hU t)) (fun t => h _ (inf_map_sub_module_satisfies_property hU t)) k p

end

theorem measure_multiplicative_on_product {M : finite_strict_complete_distance.{0} ℚ} (B B' : Set (M.Sub Unit))
    (h : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (S : M.Sub ι) (T : M.Sub κ), submodule_generation_predicate B ι S → submodule_generation_predicate B' κ T →
      finite_strict_complete_distance.log_cubed_bound (M := M) (S.rel_prod_x T) = finite_strict_complete_distance.log_cubed_bound S * finite_strict_complete_distance.log_cubed_bound T)
    {ι κ : Type} [Fintype ι] [Fintype κ] (S : M.Sub ι) (T : M.Sub κ) (hS : matroid_structure_entropy_decomposition_determinant_2.sub_module_closure_inductive B ι S)
    (hT : matroid_structure_entropy_decomposition_determinant_2.sub_module_closure_inductive B' κ T) : finite_strict_complete_distance.log_cubed_bound (M := M) (S.rel_prod_x T) = finite_strict_complete_distance.log_cubed_bound S * finite_strict_complete_distance.log_cubed_bound T := by
  have left : ∀ {ρ : Type} [Fintype ρ] (T : M.Sub ρ), submodule_generation_predicate B' ρ T → block_diag_submodule_rank.prod_sub_rank_multiplicative S T := fun T hT => by
    have : block_diag_submodule_rank.prod_sub_rank_multiplicative T S := property_implies_divisibility (fun A hA => h A T hA hT) hS
    rw [block_diag_submodule_rank.prod_sub_rank_multiplicative, block_diag_submodule_rank.rank_prod_sub_symm, this, mul_comm]
  rw [block_diag_submodule_rank.rank_prod_sub_symm, property_implies_divisibility left hT, mul_comm]

end entropy_decomposition_determinant.indexed_norm_entropy_fiber
