module

public import Proofs.indexed_norm_entropy_tag
public import Proofs.indicator_matrix_lattice

@[expose] public section

open Matrix Finset
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.valuation_matrix_order
open matroid_structure_entropy_decomposition_determinant_4 matroid_structure_entropy_decomposition_determinant_4.Sub

variable {M N : matroid_structure_entropy_decomposition_determinant_4.{0} ℚ} {ι ι' κ μ : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype μ]

theorem map_span_mul (p : Matrix κ μ ℚ) (q : Matrix μ ι ℚ) (U : ι → M.Sub Unit) :
    (growth_from_cols q U).map p = growth_from_cols (p * q) U := by
  rw [growth_from_cols, apply_sup_eq_sup_comp _ (l_modular_identity p) (sub_map_bot_submodule_lattice_operations_3 p)]
  refine Finset.sup_congr rfl fun i _ => ?_
  rw [Function.comp_apply, Sub.map_pow_commute_mul_vec]
  congr 1

theorem span_fromCols_sup (q : Matrix μ ι ℚ) (q' : Matrix μ ι' ℚ) (U : ι → M.Sub Unit)
    (U' : ι' → M.Sub Unit) :
    growth_from_cols (fromCols q q') (Sum.elim U U') = growth_from_cols q U ⊔ growth_from_cols q' U' := by
  rw [growth_from_cols, ← univ_disjSum_univ, sup_disjSum]; rfl

theorem identity_span_eq [DecidableEq κ] (K : κ → M.Sub Unit) :
    growth_from_cols (1 : Matrix κ κ ℚ) K = row_at_label (1 : Matrix κ κ ℚ) K := by
  apply le_antisymm
  · refine Finset.sup_le fun k _ => Finset.le_inf fun j _ => ?_
    refine Sub.map_le_comap_iff.1 ((Sub.map_pow_commute_mul_vec _ _ _).le.trans ?_)
    rw [Sub.vec_single_of_vanishing.eq_1]
    by_cases h : j = k
    · subst h
      convert (Sub.map_one_eq_self (K j)).le using 2
      ext; simp [Matrix.mulVec, dotProduct, Matrix.one_apply]
    · convert bot_le
      convert sub_map_zero_eq_bot (K k) using 2
      ext; simp [Matrix.mulVec, dotProduct, Matrix.one_apply, h]
  · refine inf_preimage_le_of_partition (fun j => of fun _ m => (1 : Matrix κ κ ℚ) j m)
      (fun j => of fun m _ => (1 : Matrix κ κ ℚ) m j) ?_ fun j => ?_
    · ext m n; simp [Matrix.sum_apply, Matrix.mul_apply, Matrix.one_apply]
    · exact (Sub.vec_single_of_vanishing.eq_1 _ _).symm.le.trans
        (Finset.le_sup (f := fun k => Sub.vec_single_of_vanishing (fun m => (1 : Matrix κ κ ℚ) m k) (K k)) (mem_univ j))

theorem mul_eq_span_mul (p : Matrix κ μ ℚ) (q : Matrix μ ι ℚ) (K : κ → M.Sub Unit) :
    (row_at_label p K).preimage_2 q = row_at_label (p * q) K := by
  rw [row_at_label, apply_inf_eq_inf_comp _ (sub_comap_inf q) (sub_comap_top q)]
  refine Finset.inf_congr rfl fun k _ => ?_
  exact (Sub.sub_comap_compose _ q (K k)).trans (by congr 1)

theorem hom_app_span (φ : M.Hom N) (q : Matrix μ ι ℚ) (U : ι → M.Sub Unit) :
    φ.app μ (growth_from_cols q U) = growth_from_cols q (φ.app Unit ∘ U) := by
  simp [growth_from_cols, map_finset_sup, Hom.hom_map_smul_family, Function.comp_def]

theorem hom_app_span_mul (φ : M.Hom N) (p : Matrix κ μ ℚ) (K : κ → M.Sub Unit) :
    φ.app μ (row_at_label p K) = row_at_label p (φ.app Unit ∘ K) := by
  simp only [row_at_label, map_finset_inf]
  exact Finset.inf_congr rfl fun k _ => φ.reindex_t_app _ _

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.valuation_matrix_order
