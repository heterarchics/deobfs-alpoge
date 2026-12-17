module

public import Proofs.matroid_valuation_modular
public import Proofs.indicator_matrix_submodule

@[expose] public section

open scoped ENNReal
noncomputable section
namespace entropy_decomposition_determinant
universe u

namespace distance_structure_entropy_decomposition_determinant
variable {R : Type} [CommRing R] (M : distance_structure_entropy_decomposition_determinant.{u} R) {ι κ : Type} [Fintype ι] [Fintype κ]
open matroid_structure_entropy_decomposition_determinant_2 matroid_structure_entropy_decomposition_determinant_2.Sub

theorem rel_self_zero_submodule_relation_properties (A : M.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι) : M.rel A A = 0 := M.rel_eq_zero_of_le_modular_lattice_metric le_rfl
theorem rel_sup_right (A B : M.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι) : M.rel (A ⊔ B) B = M.rel A B := by
  classical
  simpa only [Sub.sub_map_one, sub_comap_one] using M.rel_map 1 A B
theorem rel_join_left (A B : M.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι) : M.rel (B ⊔ A) B = M.rel A B := by rw [sup_comm, rel_sup_right]
theorem rel_eq_of_inf_eq {A B B' : M.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι} (h : A ⊓ B = A ⊓ B') : M.rel A B = M.rel A B' := by
  rw [← M.rel_inf_eq_rel, h, M.rel_inf_eq_rel]
theorem rel_mono_left_modular_lattice_metric_2 {A A' : M.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι} (h : A ≤ A') (B : M.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι) : M.rel A B ≤ M.rel A' B := by
  simpa [M.rel_eq_zero_of_le_modular_lattice_metric h] using M.rel_triangle_inequality_modular_lattice_metric_3 A A' B
theorem rel_antimono_right (A : M.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι) {B B' : M.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι} (h : B ≤ B') : M.rel A B' ≤ M.rel A B := by
  simpa [M.rel_eq_zero_of_le_modular_lattice_metric h] using M.rel_triangle_inequality_modular_lattice_metric_3 A B B'
theorem rel_map_adjunction (t : Matrix κ ι R) (A : M.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι) (B : M.tomatroid_structure_entropy_decomposition_determinant_2.Sub κ) :
    M.rel (A.map t) B = M.rel A (B.reindex_T t) := by rw [← M.rel_map, rel_sup_right]
theorem rel_map_map_eq_rel_join_ker (t : Matrix κ ι R) (A B : M.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι) :
    M.rel (A.map t) (B.map t) = M.rel A (B ⊔ reindex_T t ⊥) := by rw [rel_map_adjunction, sub_comap_map]
theorem rel_map_map_eq_rel_join_meet_ker (t : Matrix κ ι R) {A B : M.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι} (h : B ≤ A) :
    M.rel (A.map t) (B.map t) = M.rel A (B ⊔ A ⊓ reindex_T t ⊥) := by
  rw [rel_map_map_eq_rel_join_ker, ← M.rel_inf_eq_rel, inf_comm A, sup_inf_assoc_of_le _ h, inf_comm A]
theorem rel_decomposition_submodule_relation_properties (t : Matrix κ ι R) {A B : M.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι} (h : B ≤ A) :
    M.rel A B = M.rel (A.map t) (B.map t) + M.rel (A ⊓ reindex_T t ⊥) B := by
  rw [M.rel_map_map_eq_rel_join_meet_ker t h, M.rel_add (le_sup_left : B ≤ B ⊔ A ⊓ reindex_T t ⊥) (sup_le h inf_le_left),
    rel_join_left]
theorem rel_map_map_eq_rel_of_disjoint_ker (t : Matrix κ ι R) {A B : M.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι} (h : (A ⊔ B) ⊓ reindex_T t ⊥ = ⊥) :
    M.rel (A.map t) (B.map t) = M.rel A B := by
  rw [← rel_sup_right, ← Sub.map_sup_2, M.rel_map_map_eq_rel_join_meet_ker t le_sup_right, h, sup_bot_eq, rel_sup_right]
theorem rel_map_map_eq_rel_of_split [DecidableEq ι] {t : Matrix κ ι R} {s : Matrix ι κ R} (h : s * t = 1)
    (A B : M.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι) : M.rel (A.map t) (B.map t) = M.rel A B :=
  M.rel_map_map_eq_rel_of_disjoint_ker t (by rw [sub_comap_bot_eq_bot h, inf_bot_eq])
theorem rel_prod_add (A B : M.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι) (A' B' : M.tomatroid_structure_entropy_decomposition_determinant_2.Sub κ) :
    M.rel (A.Sub_sum A') (B.Sub_sum B') = M.rel A B + M.rel A' B' := by
  have hl : ∀ (X : M.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι) (X' : M.tomatroid_structure_entropy_decomposition_determinant_2.Sub κ), (X.Sub_sum X').map (indicator_matrix_entropy_decomposition_determinant_2 R Sum.inl) = X := fun X X' =>
    sub_ext_iff_mem fun y => by
      simp only [mem_sub_map, mem_sub_sup, indicator_matrix_vec_mul]
      exact ⟨fun ⟨x, hx, e⟩ => e ▸ hx.1, fun hy => ⟨Sum.elim y 0, ⟨hy, X'.1.zero_mem⟩, rfl⟩⟩
  have hr : ∀ (X : M.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι) (X' : M.tomatroid_structure_entropy_decomposition_determinant_2.Sub κ), (X.Sub_sum X').map (indicator_matrix_entropy_decomposition_determinant_2 R Sum.inr) = X' := fun X X' =>
    sub_ext_iff_mem fun y => by
      simp only [mem_sub_map, mem_sub_sup, indicator_matrix_vec_mul]
      exact ⟨fun ⟨x, hx, e⟩ => e ▸ hx.2, fun hy => ⟨Sum.elim 0 y, ⟨X.1.zero_mem, hy⟩, rfl⟩⟩
  have h₁ : M.rel (A.Sub_sum A') ((A ⊓ B).Sub_sum A') = M.rel A B := by
    rw [← hl A A', rel_map_adjunction, hl]
    refine M.rel_eq_of_inf_eq (sub_ext_iff_mem fun x => ?_)
    simp only [mem_submodule_inf_iff, mem_sub_sup, mem_sub_comap, indicator_matrix_vec_mul]
    tauto
  have h₂ : M.rel ((A ⊓ B).Sub_sum A') ((A ⊓ B).Sub_sum (A' ⊓ B')) = M.rel A' B' := by
    rw [← hr (A ⊓ B) A', rel_map_adjunction, hr]
    refine M.rel_eq_of_inf_eq (sub_ext_iff_mem fun x => ?_)
    simp only [mem_submodule_inf_iff, mem_sub_sup, mem_sub_comap, indicator_matrix_vec_mul]
    tauto
  rw [← M.rel_inf_eq_rel, submodule_prod_inf_distrib, M.rel_add (submodule_prod_mono le_rfl inf_le_left) (submodule_prod_mono inf_le_left le_rfl), h₁, h₂]
end distance_structure_entropy_decomposition_determinant

namespace finite_strict_complete_distance
variable {R : Type} [CommRing R] {M : finite_strict_complete_distance.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]
theorem rank_nonneg_matrix_rank_submodule (A : M.Sub ι) : 0 ≤ log_cubed_bound A := ENNReal.toReal_nonneg
theorem rank_mono_x {A B : M.Sub ι} (h : A ≤ B) : log_cubed_bound A ≤ log_cubed_bound B := val_strictMono_x.monotone h
theorem rank_antisymm_matroid_filtration_valuation_2 {A B : M.Sub ι} (h : A ≤ B) (h' : log_cubed_bound B ≤ log_cubed_bound A) : A = B :=
  h.eq_or_lt.resolve_right fun hlt => (val_strictMono_x hlt).not_ge h'
theorem rel_toReal_eq_rank_sub {A B : M.Sub ι} (h : B ≤ A) : (M.rel A B).toReal = log_cubed_bound A - log_cubed_bound B := by
  rw [log_cubed_bound, M.rel_add (bot_le : ⊥ ≤ B) h, ENNReal.toReal_add (rank_relation_finite _ _) (rank_relation_finite _ _), log_cubed_bound,
    add_sub_cancel_right]
theorem dist_eq_rank_sub {A B : M.Sub ι} (h : B ≤ A) : valued_lattice.join_meet_val_diff A B = log_cubed_bound A - log_cubed_bound B := by
  rw [valued_lattice.join_meet_val_diff, sup_eq_left.2 h, inf_eq_right.2 h, val_unfold, val_unfold]
theorem dist_map_subadditive (t : Matrix κ ι R) (A B : M.Sub ι) :
    valued_lattice.join_meet_val_diff (A.map t : M.Sub κ) (B.map t) + valued_lattice.join_meet_val_diff (A ⊓ matroid_structure_entropy_decomposition_determinant_2.Sub.reindex_T t ⊥) (B ⊓ matroid_structure_entropy_decomposition_determinant_2.Sub.reindex_T t ⊥) ≤
      valued_lattice.join_meet_val_diff A B := by
  simp only [valued_lattice.join_meet_val_diff, val_unfold]
  have h₁ := entropy_map_add_comap t (A ⊔ B)
  have h₂ := entropy_map_add_comap t (A ⊓ B)
  have h₃ := rank_mono_x (M := M) (matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_inf_le t A B)
  have h₄ : log_cubed_bound (A ⊓ matroid_structure_entropy_decomposition_determinant_2.Sub.reindex_T t ⊥ ⊔ B ⊓ matroid_structure_entropy_decomposition_determinant_2.Sub.reindex_T t ⊥) ≤ log_cubed_bound ((A ⊔ B) ⊓ matroid_structure_entropy_decomposition_determinant_2.Sub.reindex_T t ⊥) :=
    rank_mono_x (sup_le (inf_le_inf_right _ le_sup_left) (inf_le_inf_right _ le_sup_right))
  rw [matroid_structure_entropy_decomposition_determinant_2.Sub.map_sup_2] at h₁
  rw [← inf_inf_distrib_right]
  linarith
end finite_strict_complete_distance

end entropy_decomposition_determinant
