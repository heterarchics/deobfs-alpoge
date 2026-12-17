module

public import Proofs.cocycle_rotation_number
import Proofs.lattice_val_pair_ineq

@[expose] public section

open Polynomial Topology
open scoped BigOperators
noncomputable section
namespace entropy_decomposition_determinant
namespace matrix_step_filtration_foundations
namespace cocycle_rotation_degree_bounds
open matroid_structure_entropy_decomposition_determinant_2.Sub finite_strict_complete_distance
open Filter (Tendsto atTop)
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} (𝔟 : integral_element_structure M)
  {k : ℕ} (g : Fin k → Matrix (Fin 2) (Fin 2) K) (q : Fin k → ℕ)

def block_matrix_entry_definition (e : ℕ) : Matrix (Σ v, Fin (q v)) (Fin e) K := fun i j => truncated_inverse_product (g i.1) (q i.1) e i.2 j

abbrev sigma_submodule_lift (Λ : ∀ v, M.Sub (Fin (q v))) : M.Sub (Σ v, Fin (q v)) := indexed_comap_iInf (fun v => Sigma.mk v) Λ

theorem sigma_submodule_rank_additive (Λ : ∀ v, M.Sub (Fin (q v))) : log_cubed_bound (sigma_submodule_lift q Λ) = ∑ v, log_cubed_bound (Λ v) :=
  rank_sup_eq_sum_rank Function.bijective_id Λ

theorem block_matrix_preimage_decomposition (Λ : ∀ v, M.Sub (Fin (q v))) (e : ℕ) :
    (sigma_submodule_lift q Λ).reindex_T (block_matrix_entry_definition g q e) = ⨅ v, (Λ v).reindex_T (truncated_inverse_product (g v) (q v) e) :=
  sub_ext_iff_mem fun _ => (mem_sub_comap.trans (mem_indexed_comap_iInf_iff _)).trans (Iff.symm mem_iInf_iff_forall_mem)

variable {g} (hg : ∀ v, (g v).det ≠ 0)
include hg

theorem block_matrix_map_bound (e : ℕ) : (𝔟.b e).map (block_matrix_entry_definition g q e) ≤ sigma_submodule_lift q fun v => 𝔟.taylor_series_at (g v) (q v) :=
  map_sup_le_of_submatrix_le _ fun v => (submodule_map_commute (hg v) (q v) _).trans_le
    (le_iSup (fun e => ((𝔟.b e).reindex_T (matrix_to_companion_matrix (g v) e)).map (trunc K (q v) e)) e)

theorem basis_product_compatibility_bound : IsCompatibleWith 𝔟.b (∏ v, matrix_row_to_poly (g v) 0 ^ q v) (∑ v, q v) :=
  IsCompatibleWith.finset_prod_x _ fun v => (IsCompatibleWith.linear_map_preserves_reduction 𝔟.sat fun h => hg v <| by
    obtain ⟨h₀, h₁⟩ := Prod.mk_eq_zero.1 h
    simp [Matrix.det_fin_two, h₀, h₁]).pow (q v)

theorem product_nonzero_cocycle_rotation_degree_bounds_2 : ∏ v, matrix_row_to_poly (g v) 0 ^ q v ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun v _ => pow_ne_zero _ fun h => hg v <| by
    have h₀ := congrArg (coeff · 1) h
    have h₁ := congrArg (coeff · 0) h
    simp only [matrix_row_to_poly, coeff_add, coeff_C_mul, coeff_X, coeff_C, coeff_zero] at h₀ h₁
    simp_all [Matrix.det_fin_two]

variable (reduced_matrix_construction : Pairwise fun v w => g v 0 0 * g w 0 1 ≠ g v 0 1 * g w 0 0)
include reduced_matrix_construction

theorem rank_difference_formula_cocycle_rotation_degree_bounds (e : ℕ) (T : M.Sub (Σ v, Fin (q v))) :
    log_cubed_bound (M := M) (𝔟.b (e + ∑ v, q v) ⊓ T.reindex_T (block_matrix_entry_definition g q _)) - log_cubed_bound (𝔟.b e) =
      log_cubed_bound (M := M) ((𝔟.b (e + ∑ v, q v)).map (block_matrix_entry_definition g q _) ⊓ T) := by
  have h_t_mem_invariant := basis_product_compatibility_bound 𝔟 q hg
  have existence_of_differentiable_determinant_function : reindex_T (block_matrix_entry_definition g q (e + ∑ v, q v)) (⊥ : M.Sub _) = _ := (pairwise_distinct_slopes_kernel g hg reduced_matrix_construction q e).2
  have htop : (T.reindex_T (block_matrix_entry_definition g q (e + ∑ v, q v))).reindex_T (poly_shift_matrix (∏ v, matrix_row_to_poly (g v) 0 ^ q v) e _) = ⊤ :=
    top_unique (sub_map_le_iff_le_comap.1 (existence_of_differentiable_determinant_function.ge.trans (sub_comap_mono _ bot_le)))
  rw [rank_decomposition_via_kernel_image (companion_matrix_kernel_trivial (product_nonzero_cocycle_rotation_degree_bounds_2 q hg) e _ h_t_mem_invariant.deg) existence_of_differentiable_determinant_function, sub_map_inf_comap, sub_comap_inf, htop,
    inf_top_eq, h_t_mem_invariant.comap_eq e _ rfl, add_sub_cancel_right]

theorem rank_limit_convergence (Λ : ∀ v, M.Sub (Fin (q v))) :
    Tendsto (fun e => log_cubed_bound (M := M) (𝔟.b (e + ∑ v, q v) ⊓ ⨅ v, (Λ v).reindex_T (truncated_inverse_product (g v) (q v) _)) -
      log_cubed_bound (𝔟.b e)) atTop (𝓝 (∑ v, log_cubed_bound (M := M) (𝔟.taylor_series_at (g v) (q v) ⊓ Λ v))) := by
  set T := sigma_submodule_lift q fun v => 𝔟.taylor_series_at (g v) (q v) with hT
  set I : ℕ → M.Sub (Σ v, Fin (q v)) := fun e => (𝔟.b (e + ∑ v, q v)).map (block_matrix_entry_definition g q _) with hI
  have hle : ∀ e, I e ≤ T := fun e => block_matrix_map_bound 𝔟 q hg _
  have hlim : Tendsto (fun e => log_cubed_bound (I e)) atTop (𝓝 (log_cubed_bound T)) := by
    have h := cocycle_increment_tendsto_rotation_number 𝔟 (∑ v, q v)
    simp only [hT, sigma_submodule_rank_additive, basis_map_formula _ (hg _), ← Finset.sum_mul, ← Nat.cast_sum]
    refine h.congr fun e => ?_
    simpa using rank_difference_formula_cocycle_rotation_degree_bounds 𝔟 q hg reduced_matrix_construction e ⊤
  simp only [← block_matrix_preimage_decomposition, rank_difference_formula_cocycle_rotation_degree_bounds 𝔟 q hg reduced_matrix_construction]
  rw [← sigma_submodule_rank_additive, show (sigma_submodule_lift q fun v => 𝔟.taylor_series_at (g v) (q v) ⊓ Λ v) = T ⊓ sigma_submodule_lift q Λ from
    (indexed_comap_iInf_inf_distributes _ _ _).symm]
  have ideal_restriction_norm_bound : Tendsto (fun e => log_cubed_bound (M := M) (T ⊓ sigma_submodule_lift q Λ) - (log_cubed_bound T - log_cubed_bound (I e))) atTop
      (𝓝 (log_cubed_bound (M := M) (T ⊓ sigma_submodule_lift q Λ))) := by
    simpa using (hlim.const_sub (log_cubed_bound T)).const_sub (log_cubed_bound (M := M) (T ⊓ sigma_submodule_lift q Λ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le ideal_restriction_norm_bound tendsto_const_nhds (fun e => ?_) fun e =>
    rank_mono_2 (inf_le_inf_right _ (hle e))
  have h := valued_lattice.val_meet_diff_le_val_diff (L := M.Sub _) (sigma_submodule_lift q Λ) (hle e)
  rw [inf_comm _ T, inf_comm _ (I e)] at h
  exact sub_le_comm.1 h

end cocycle_rotation_degree_bounds
end matrix_step_filtration_foundations
end entropy_decomposition_determinant
