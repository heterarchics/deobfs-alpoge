module

public import Proofs.mass_distribution_step_fn
import Proofs.tensor_product_block_matrix

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber

inductive submodule_matrix_relation {M : finite_strict_complete_distance.{0} ℚ} (B : Set (M.Sub Unit)) : ∀ (ι : Type) [Fintype ι], M.Sub ι → Prop
  | sum {ι κ : Type} [Fintype ι] [Fintype κ] (v : Matrix ι κ ℚ) (U : κ → M.Sub Unit) :
      (∀ k, U k ∈ B ∨ U k = ⊤) → submodule_matrix_relation B ι (⨆ k, matroid_structure_entropy_decomposition_determinant_4.Sub.vec_single_of_vanishing (fun i => v i k) (U k))
  | ker {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] (v : Matrix κ ι ℚ)
      (U : ι → M.Sub Unit) : (∀ i, U i ∈ B ∨ U i = ⊤) →
      submodule_matrix_relation B ι ((⨆ i, matroid_structure_entropy_decomposition_determinant_4.Sub.vec_single_of_vanishing (Pi.single i 1) (U i)) ⊓ matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 v ⊥)

section
variable {M : finite_strict_complete_distance.{0} ℚ} {B : Set (M.Sub Unit)} {J ρ : Type} [Fintype J] [Fintype ρ]
  {U : J → M.Sub Unit}

private theorem sub_module_map_eq_supr (t : Matrix ρ (Unit × J) ℚ) (U : J → M.Sub Unit) :
    (matroid_structure_entropy_decomposition_determinant_4.Sub.iInf_mem_x U).map t = (⨆ j, matroid_structure_entropy_decomposition_determinant_4.Sub.vec_single_of_vanishing (fun i => t i ((), j)) (U j) : M.Sub ρ) :=
  (finite_strict_complete_distance.sup_diagonal_map_eq_map_pi (fun i j => t i ((), j)) U).symm

private theorem submodule_matrix_relation_kernel_case (hU : ∀ j, U j ∈ B ∨ U j = ⊤) (t : Matrix ρ (Unit × J) ℚ) :
    submodule_matrix_relation B (Unit × J) (matroid_structure_entropy_decomposition_determinant_4.Sub.iInf_mem_x U ⊓ matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 t ⊥) := by
  classical
  have e : matroid_structure_entropy_decomposition_determinant_4.Sub.iInf_mem_x U = ⨆ p : Unit × J, matroid_structure_entropy_decomposition_determinant_4.Sub.vec_single_of_vanishing (Pi.single p 1) (U p.2) := by
    rw [iSup_prod, iSup_unique, ← matroid_structure_entropy_decomposition_determinant_4.Sub.map_one_eq_self (matroid_structure_entropy_decomposition_determinant_4.Sub.iInf_mem_x U), sub_module_map_eq_supr]
    simp only [Matrix.one_apply, ← Pi.single_apply]
  rw [e]
  exact .ker t (fun p => U p.2) fun p => hU p.2

private theorem submodule_relation_induction_step {ι κ : Type} [Fintype ι] [Fintype κ] {T : M.Sub κ}
    (h : ∀ {ρ : Type} [Fintype ρ] (S : M.Sub ρ), submodule_matrix_relation B ρ S → block_diag_submodule_rank.prod_sub_rank_multiplicative T S)
    {S : M.Sub ι} (hS : matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive B ι S) :
    block_diag_submodule_rank.prod_sub_rank_multiplicative T S := by
  obtain ⟨n, m, U, k, p, hU, rfl⟩ := hS.normal_form_exists
  exact block_diag_submodule_rank.independence_preserved_under_kernel_map (fun t => by rw [sub_module_map_eq_supr]; exact h _ (.sum _ U hU))
    (fun t => h _ (submodule_matrix_relation_kernel_case hU t)) k p

end

theorem submodule_rank_multiplicativity {M : finite_strict_complete_distance.{0} ℚ} (B B' : Set (M.Sub Unit))
    (h : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (S : M.Sub ι) (T : M.Sub κ), submodule_matrix_relation B ι S →
      submodule_matrix_relation B' κ T → finite_strict_complete_distance.theta_log_map (M := M) (S.pair_map_from_product T) = finite_strict_complete_distance.theta_log_map S * finite_strict_complete_distance.theta_log_map T)
    {ι κ : Type} [Fintype ι] [Fintype κ] (S : M.Sub ι) (T : M.Sub κ) (hS : matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive B ι S)
    (hT : matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive B' κ T) : finite_strict_complete_distance.theta_log_map (M := M) (S.pair_map_from_product T) = finite_strict_complete_distance.theta_log_map S * finite_strict_complete_distance.theta_log_map T := by
  have h1 : ∀ {ρ : Type} [Fintype ρ] (T' : M.Sub ρ), submodule_matrix_relation B' ρ T' →
      block_diag_submodule_rank.prod_sub_rank_multiplicative S T' := fun T' hT' => by
    rw [block_diag_submodule_rank.prod_sub_rank_multiplicative, block_diag_submodule_rank.comap_symm_x, mul_comm]
    exact submodule_relation_induction_step (fun S' hS' => h S' T' hS' hT') hS
  rw [← block_diag_submodule_rank.comap_symm_x, mul_comm]
  exact submodule_relation_induction_step h1 hT

end entropy_decomposition_determinant.indexed_norm_entropy_fiber
