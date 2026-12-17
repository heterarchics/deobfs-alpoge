module

public import Proofs.indexed_norm_tag_height
public import Proofs.indicator_matrix_submodule

@[expose] public section

open Matrix Finset
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.valuation_matrix_order
open matroid_structure_entropy_decomposition_determinant_2 matroid_structure_entropy_decomposition_determinant_2.Sub

variable {M N : matroid_structure_entropy_decomposition_determinant_2.{0} ℚ} {ι ι' κ μ : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype μ]

theorem image_map_mul_eq_image_mul (p : Matrix κ μ ℚ) (q : Matrix μ ι ℚ) (U : ι → M.Sub Unit) : (sup_map_matrix q U).map p = sup_map_matrix (p * q) U := by
  unfold sup_map_matrix
  rw [Finset.apply_sup_eq_sup_comp (Sub.map p) (Sub.map_sup_2 p) (Sub.sub_map_bot_submodule_lattice_operations_3 p)]
  refine Finset.sup_congr rfl fun i _ => ?_
  exact Sub.map_map_composition_hahn_series_coefficients_and_embeddings p _ (U i)

theorem fromCols_sup (q : Matrix μ ι ℚ) (q' : Matrix μ ι' ℚ) (U : ι → M.Sub Unit) (U' : ι' → M.Sub Unit) :
    sup_map_matrix (fromCols q q') (Sum.elim U U') = sup_map_matrix q U ⊔ sup_map_matrix q' U' := by
  unfold sup_map_matrix
  rw [← Finset.univ_disjSum_univ, Finset.sup_disjSum]
  rfl

theorem id_eq_id_x [DecidableEq κ] (K : κ → M.Sub Unit) :
    sup_map_matrix (1 : Matrix κ κ ℚ) K = row_at_label (1 : Matrix κ κ ℚ) K := by
  refine le_antisymm (Finset.sup_le fun i _ => Finset.le_inf fun k _ => ?_) ?_
  · rintro _ ⟨x, hx, rfl⟩
    change (fun _ => ∑ m, (1 : Matrix κ κ ℚ) k m • ∑ u, (1 : Matrix κ κ ℚ) m i • x u) ∈ (K k).1
    by_cases h : k = i
    · subst h
      simpa [one_apply] using hx
    · convert (K k).1.zero_mem using 1
      funext
      simp [one_apply, h]
  · refine sub_iInf_le_of_partition (fun k => of fun _ m => (1 : Matrix κ κ ℚ) k m)
      (fun k => of fun m _ => (1 : Matrix κ κ ℚ) m k) ?_
      fun k => Finset.le_sup (f := fun i => Sub.mod_index (fun m => (1 : Matrix κ κ ℚ) m i) (K i)) (mem_univ k)
    ext k l
    simp [Matrix.sum_apply, mul_apply, one_apply]

theorem mul_valuation_matrix_order (p : Matrix κ μ ℚ) (q : Matrix μ ι ℚ) (K : κ → M.Sub Unit) :
    (row_at_label p K).reindex_T q = row_at_label (p * q) K := by
  unfold row_at_label
  rw [Finset.apply_inf_eq_inf_comp (Sub.reindex_T q) (Sub.sub_comap_inf q) (Sub.sub_comap_top q)]
  refine Finset.inf_congr rfl fun i _ => ?_
  exact Sub.sub_comap_comap _ q (K i)

theorem hom_app_valuation_matrix_order_2 (φ : M.Hom N) (q : Matrix μ ι ℚ) (U : ι → M.Sub Unit) :
    φ.app μ (sup_map_matrix q U) = sup_map_matrix q (φ.app Unit ∘ U) := by
  unfold sup_map_matrix
  rw [map_finset_sup]
  exact Finset.sup_congr rfl fun i _ => φ.graded_component_homomorphism_compat _ _

theorem commute_diagonal_x (φ : M.Hom N) (p : Matrix κ μ ℚ) (K : κ → M.Sub Unit) :
    φ.app μ (row_at_label p K) = row_at_label p (φ.app Unit ∘ K) := by
  unfold row_at_label
  rw [map_finset_inf]
  exact Finset.inf_congr rfl fun i _ => φ.reindex_t_app _ _

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.valuation_matrix_order
