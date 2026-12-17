module
public import Proofs.cocycle_truncation
import Proofs.modular_lattice_metric_2

@[expose] public section

open Polynomial Topology
open scoped BigOperators
noncomputable section
namespace entropy_decomposition_determinant
namespace matrix_step_filtration_foundations
namespace cocycle_rotation_degree_bounds
open matroid_structure_entropy_decomposition_determinant_4.Sub finite_strict_complete_distance
open Filter (Tendsto atTop)
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} (𝔟 : integral_element_structure M)
  {k : ℕ} (g : Fin k → Matrix (Fin 2) (Fin 2) K) (q : Fin k → ℕ)

def block_matrix_entry_definition (e : ℕ) : Matrix (Σ v, Fin (q v)) (Fin e) K := fun i j => trunc_times_inverse (g i.1) (q i.1) e i.2 j

abbrev sigma_submodule_lift (Λ : ∀ v, M.Sub (Fin (q v))) : M.Sub (Σ v, Fin (q v)) := indexed_comap_iInf (fun v => Sigma.mk v) Λ

theorem card_product_eq_sum (Λ : ∀ v, M.Sub (Fin (q v))) : is_pow_of_succ (sigma_submodule_lift q Λ) = ∑ v, is_pow_of_succ (Λ v) :=
  rank_lift_eq_sum (f := fun v => Sigma.mk v) ⟨fun _ _ h => h, fun y => ⟨y, rfl⟩⟩ Λ

theorem product_infimum_decomposition (Λ : ∀ v, M.Sub (Fin (q v))) (e : ℕ) :
    (sigma_submodule_lift q Λ).preimage_2 (block_matrix_entry_definition g q e) = ⨅ v, (Λ v).preimage_2 (trunc_times_inverse (g v) (q v) e) := by
  rw [sigma_submodule_lift, indexed_comap_iInf, finite_strict_complete_distance.comap_inf_commutes]
  refine iInf_congr fun v => ?_
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_compose]
  congr 1
  ext i j
  simp [ite_choice, block_matrix_entry_definition, Matrix.mul_apply]

variable {g} (hg : ∀ v, (g v).det ≠ 0)
include hg

theorem map_bounded_by_product_bound (e : ℕ) : (𝔟.b e).map (block_matrix_entry_definition g q e) ≤ sigma_submodule_lift q fun v => 𝔟.truncation_submodule (g v) (q v) := by
  refine map_lift_le_of_submatrix_bound _ fun v => ?_
  change (𝔟.b e).map (trunc_times_inverse (g v) (q v) e) ≤ _
  rw [map_composition_trunc (hg v)]
  exact le_iSup (fun e => ((𝔟.b e).preimage_2 (matrix_from_poly_coeffs (g v) e)).map (trunc K (q v) e)) e

private theorem row_nonzero_T (v : Fin k) : (g v 0 0, g v 0 1) ≠ 0 :=
  fun h => hg v (by simp_all [Prod.ext_iff, Matrix.det_fin_two])

theorem product_bound_property_cocycle_rotation_degree_bounds : IsCompatibleWith 𝔟.b (∏ v, matrix_row_to_poly (g v) 0 ^ q v) (∑ v, q v) :=
  IsCompatibleWith.prod_finite _ fun v => IsCompatibleWith.pow (IsCompatibleWith.integral_step_def 𝔟.sat (row_nonzero_T hg v)) (q v)

theorem product_nonzero_cocycle_rotation_degree_bounds_3 : ∏ v, matrix_row_to_poly (g v) 0 ^ q v ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun v _ => pow_ne_zero _ fun h => row_nonzero_T hg v <| by
    simpa [matrix_row_to_poly, Prod.ext_iff] using And.intro (congrArg (coeff · 1) h) (congrArg (coeff · 0) h)

variable (reduced_matrix_construction : Pairwise fun v w => g v 0 0 * g w 0 1 ≠ g v 0 1 * g w 0 0)
include reduced_matrix_construction

theorem cardinality_shift_identity (e : ℕ) (T : M.Sub (Σ v, Fin (q v))) :
    is_pow_of_succ (M := M) (𝔟.b (e + ∑ v, q v) ⊓ T.preimage_2 (block_matrix_entry_definition g q _)) - is_pow_of_succ (𝔟.b e) =
      is_pow_of_succ (M := M) ((𝔟.b (e + ∑ v, q v)).map (block_matrix_entry_definition g q _) ⊓ T) := by
  have hP := product_bound_property_cocycle_rotation_degree_bounds 𝔟 q hg
  have existence_of_differentiable_determinant_function : matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (M := M.tomatroid_structure_entropy_decomposition_determinant_4) (block_matrix_entry_definition g q (e + ∑ v, q v)) ⊥ =
      matroid_structure_entropy_decomposition_determinant_4.Sub.map (poly_coeff_matrix_matrix_step_filtration_foundations (∏ v, matrix_row_to_poly (g v) 0 ^ q v) e _) ⊤ := (pairwise_distinct_eigenvalue_matrix_construction g hg reduced_matrix_construction q e).2
  have hlen := rank_decomposition_via_kernel_image (companion_matrix_kernel_trivial (product_nonzero_cocycle_rotation_degree_bounds_3 q hg) e _ hP.deg) existence_of_differentiable_determinant_function
    (𝔟.b (e + ∑ v, q v) ⊓ T.preimage_2 (block_matrix_entry_definition g q _))
  have htop : (T.preimage_2 (block_matrix_entry_definition g q (e + ∑ v, q v))).preimage_2 (poly_coeff_matrix_matrix_step_filtration_foundations (∏ v, matrix_row_to_poly (g v) 0 ^ q v) e _) = ⊤ :=
    top_unique (matroid_structure_entropy_decomposition_determinant_4.Sub.map_le_iff_le_comap_2.1 (existence_of_differentiable_determinant_function ▸ matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_mono _ bot_le))
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_inf_comap_eq, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_inf, htop, inf_top_eq, hP.comap_eq e _ rfl] at hlen
  linarith

theorem tendsto_meet_intersection (Λ : ∀ v, M.Sub (Fin (q v))) :
    Tendsto (fun e => is_pow_of_succ (M := M) (𝔟.b (e + ∑ v, q v) ⊓ ⨅ v, (Λ v).preimage_2 (trunc_times_inverse (g v) (q v) _)) -
      is_pow_of_succ (𝔟.b e)) atTop (𝓝 (∑ v, is_pow_of_succ (M := M) (𝔟.truncation_submodule (g v) (q v) ⊓ Λ v))) := by
  set S := sigma_submodule_lift q fun v => 𝔟.truncation_submodule (g v) (q v)
  set A := fun e => (𝔟.b (e + ∑ v, q v)).map (block_matrix_entry_definition g q _)
  have hA : ∀ e, is_pow_of_succ (A e) = is_pow_of_succ (𝔟.b (e + ∑ v, q v)) - is_pow_of_succ (𝔟.b e) := fun e => by
    simpa [A] using (cardinality_shift_identity 𝔟 q hg reduced_matrix_construction e ⊤).symm
  have hS : is_pow_of_succ S = ((∑ v, q v : ℕ) : ℝ) * 𝔟.rank_in_subset := by simp [S, card_product_eq_sum, degree_of_group_action 𝔟 (hg _), Finset.sum_mul]
  have h1 : Tendsto (fun e => is_pow_of_succ S - is_pow_of_succ (A e)) atTop (𝓝 0) := by
    simp_rw [hA, hS, ← sub_self (((∑ v, q v : ℕ) : ℝ) * 𝔟.rank_in_subset)]
    exact tendsto_const_nhds.sub (telescoping_b_limit 𝔟 _)
  have hlim : ∑ v, is_pow_of_succ (M := M) (𝔟.truncation_submodule (g v) (q v) ⊓ Λ v) = is_pow_of_succ (S ⊓ sigma_submodule_lift q Λ) := by
    rw [← card_product_eq_sum]
    exact (congrArg is_pow_of_succ (indexed_comap_iInf_inf_distributes _ _ _)).symm
  simp_rw [← product_infimum_decomposition, cardinality_shift_identity 𝔟 q hg reduced_matrix_construction, hlim]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun e => is_pow_of_succ (S ⊓ sigma_submodule_lift q Λ) - (is_pow_of_succ S - is_pow_of_succ (A e)))
    (by simpa using tendsto_const_nhds.sub h1) tendsto_const_nhds (fun e => ?_) (fun e => ?_)
  · have : is_pow_of_succ (S ⊓ sigma_submodule_lift q Λ) - is_pow_of_succ (A e ⊓ sigma_submodule_lift q Λ) ≤ is_pow_of_succ S - is_pow_of_succ (A e) := by
      simpa only [finite_strict_complete_distance.val_unfold, inf_comm (sigma_submodule_lift q Λ)] using
        valued_lattice.meet_val_difference_bound (sigma_submodule_lift q Λ) (map_bounded_by_product_bound 𝔟 q hg (e + ∑ v, q v))
    linarith
  · exact val_strictMono_x.monotone (inf_le_inf_right _ (map_bounded_by_product_bound 𝔟 q hg (e + ∑ v, q v)))

end cocycle_rotation_degree_bounds
end matrix_step_filtration_foundations
end entropy_decomposition_determinant
