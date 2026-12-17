module

public import Proofs.matroid_filtration_valuation
public import Proofs.indicator_matrix_lattice

@[expose] public section

open scoped ENNReal
noncomputable section
namespace entropy_decomposition_determinant
universe u

namespace distance_structure_entropy_decomposition_determinant
variable {R : Type} [CommRing R] (M : distance_structure_entropy_decomposition_determinant.{u} R) {ι κ : Type} [Fintype ι] [Fintype κ]
open matroid_structure_entropy_decomposition_determinant_4 matroid_structure_entropy_decomposition_determinant_4.Sub

theorem rel_self_zero_ultrafilter_limit_completeness (A : M.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι) : M.rel A A = 0 := M.rel_zero_of_le le_rfl

theorem rel_sup_right_eq_submodule_relation_properties (A B : M.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι) : M.rel (A ⊔ B) B = M.rel A B := by
  classical
  simpa using M.rel_map (1 : Matrix ι ι R) A B

theorem rel_sup_left_eq (A B : M.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι) : M.rel (B ⊔ A) B = M.rel A B := by
  rw [sup_comm, rel_sup_right_eq_submodule_relation_properties]

theorem rel_meet_congr {A B B' : M.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι} (h : A ⊓ B = A ⊓ B') : M.rel A B = M.rel A B' := by
  rw [← M.rel_inf_eq_rel A B, h, M.rel_inf_eq_rel]

theorem rel_mono_left_modular_lattice_metric_3 {A A' : M.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι} (h : A ≤ A') (B : M.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι) :
    M.rel A B ≤ M.rel A' B := by
  rw [← rel_sup_right_eq_submodule_relation_properties M A, ← rel_sup_right_eq_submodule_relation_properties M A', M.rel_add le_sup_right (sup_le_sup_right h B)]
  exact le_add_self

theorem rel_antitone_right_submodule_relation_properties (A : M.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι) {B B' : M.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι} (h : B ≤ B') :
    M.rel A B' ≤ M.rel A B := by
  rw [← M.rel_inf_eq_rel A B, ← M.rel_inf_eq_rel A B', M.rel_add (inf_le_inf_left A h) inf_le_left]
  exact le_self_add

theorem rel_map_commutation (t : Matrix κ ι R) (A : M.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι) (B : M.tomatroid_structure_entropy_decomposition_determinant_4.Sub κ) :
    M.rel (A.map t) B = M.rel A (B.preimage_2 t) := by
  rw [← M.rel_map, rel_sup_right_eq_submodule_relation_properties]

theorem rel_map_both_sides (t : Matrix κ ι R) (A B : M.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι) :
    M.rel (A.map t) (B.map t) = M.rel A (B ⊔ preimage_2 t ⊥) := by
  rw [rel_map_commutation, sub_comap_map_eq]

theorem rel_map_both_sides_with_le (t : Matrix κ ι R) {A B : M.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι} (h : B ≤ A) :
    M.rel (A.map t) (B.map t) = M.rel A (B ⊔ A ⊓ preimage_2 t ⊥) := by
  rw [rel_map_both_sides]
  apply rel_meet_congr
  rw [sup_comm B (A ⊓ _), inf_sup_assoc_of_le _ h, inf_left_idem, sup_comm]

theorem rel_decomposition_map (t : Matrix κ ι R) {A B : M.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι} (h : B ≤ A) :
    M.rel A B = M.rel (A.map t) (B.map t) + M.rel (A ⊓ preimage_2 t ⊥) B := by
  rw [rel_map_both_sides_with_le M t h, M.rel_add le_sup_left (sup_le h inf_le_left), rel_sup_left_eq]

theorem rel_map_kernel_disjoint (t : Matrix κ ι R) {A B : M.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι}
    (h : (A ⊔ B) ⊓ preimage_2 t ⊥ = ⊥) : M.rel (A.map t) (B.map t) = M.rel A B := by
  rw [rel_map_both_sides]
  apply rel_meet_congr
  conv_lhs => rw [← inf_of_le_left (le_sup_left : A ≤ A ⊔ B), inf_assoc, sup_comm B,
    ← inf_sup_assoc_of_le _ (le_sup_right : B ≤ A ⊔ B), h, bot_sup_eq]

theorem rel_map_left_inverse [DecidableEq ι] {t : Matrix κ ι R} {s : Matrix ι κ R} (h : s * t = 1)
    (A B : M.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι) : M.rel (A.map t) (B.map t) = M.rel A B := by
  rw [rel_map_both_sides, submodule_bot_preimage_eq_bot h, sup_bot_eq]

private theorem rel_comap_top_right (X : M.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι) (Y Z : M.tomatroid_structure_entropy_decomposition_determinant_4.Sub κ) :
    M.rel (X.sum_submodule Y) ((⊤ : M.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι).sum_submodule Z) = M.rel Y Z := by
  rw [sub_sup_eq_inf_comap_inl_inr ⊤ Z, sub_comap_top, top_inf_eq, ← rel_map_commutation]
  congr
  ext y
  simp only [sub_map_pi_index_mem_iff, mem_sub_sup]
  exact ⟨fun ⟨x, ⟨_, hx⟩, e⟩ => e ▸ hx, fun hy => ⟨Sum.elim 0 y, ⟨X.1.zero_mem, hy⟩, rfl⟩⟩

private theorem rel_comap_top_left (X W : M.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι) (Y : M.tomatroid_structure_entropy_decomposition_determinant_4.Sub κ) :
    M.rel (X.sum_submodule Y) (W.sum_submodule (⊤ : M.tomatroid_structure_entropy_decomposition_determinant_4.Sub κ)) = M.rel X W := by
  rw [sub_sup_eq_inf_comap_inl_inr W ⊤, sub_comap_top, inf_top_eq, ← rel_map_commutation]
  congr
  ext y
  simp only [sub_map_pi_index_mem_iff, mem_sub_sup]
  exact ⟨fun ⟨x, ⟨hx, _⟩, e⟩ => e ▸ hx, fun hy => ⟨Sum.elim y 0, ⟨hy, Y.1.zero_mem⟩, rfl⟩⟩

theorem rel_comap_additive (A B : M.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι) (A' B' : M.tomatroid_structure_entropy_decomposition_determinant_4.Sub κ) :
    M.rel (A.sum_submodule A') (B.sum_submodule B') = M.rel A B + M.rel A' B' := by
  rw [← M.rel_inf_eq_rel (A.sum_submodule A'), tensor_inf_distrib,
    M.rel_add (sub_sup_monotone le_rfl inf_le_left) (sub_sup_monotone inf_le_left le_rfl),
    ← rel_comap_top_left M A B A', ← rel_comap_top_right M (A ⊓ B) A' B',
    ← M.rel_inf_eq_rel _ (B.sum_submodule ⊤), ← M.rel_inf_eq_rel _ ((⊤ : M.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι).sum_submodule B')]
  simp only [tensor_inf_distrib, inf_top_eq]
end distance_structure_entropy_decomposition_determinant

namespace finite_strict_complete_distance
variable {R : Type} [CommRing R] {M : finite_strict_complete_distance.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem rank_nonneg_matrix_rank_submodule (A : M.Sub ι) : 0 ≤ theta_log_map A := ENNReal.toReal_nonneg

theorem rank_monotone_in_naturals {A B : M.Sub ι} (h : A ≤ B) : theta_log_map A ≤ theta_log_map B := val_strictMono_x.monotone h

theorem rank_antisymm_matroid_filtration_valuation_3 {A B : M.Sub ι} (h : A ≤ B) (h' : theta_log_map B ≤ theta_log_map A) : A = B :=
  h.eq_of_not_lt fun hl => (val_strictMono_x hl).not_ge h'

theorem rel_toReal_eq_rank_diff {A B : M.Sub ι} (h : B ≤ A) : (M.rel A B).toReal = theta_log_map A - theta_log_map B := by
  unfold theta_log_map
  rw [M.rel_add bot_le h, ENNReal.toReal_add (rel_C_L_finite A B) (rel_C_L_finite B ⊥),
    add_sub_cancel_right]

theorem dist_of_le {A B : M.Sub ι} (h : B ≤ A) : valued_lattice.D1_lt_d A B = theta_log_map A - theta_log_map B := by
  simp [valued_lattice.D1_lt_d, h, val_unfold]

theorem rank_diff_map_kernel_subadditive (t : Matrix κ ι R) (A B : M.Sub ι) :
    valued_lattice.D1_lt_d (A.map t : M.Sub κ) (B.map t) +
      valued_lattice.D1_lt_d (A ⊓ matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 t ⊥) (B ⊓ matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 t ⊥) ≤ valued_lattice.D1_lt_d A B := by
  simp only [valued_lattice.D1_lt_d, val_unfold, ← matroid_structure_entropy_decomposition_determinant_4.Sub.l_modular_identity, inf_inf_inf_comm, inf_idem]
  linarith [rank_map_decomposition t (A ⊔ B), rank_map_decomposition t (A ⊓ B), rank_monotone_in_naturals (matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_inf_le t A B),
    rank_monotone_in_naturals (M := M) (sup_le (inf_le_inf_right (matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 t ⊥) (le_sup_left (b := B)))
      (inf_le_inf_right _ (le_sup_right (a := A))))]
end finite_strict_complete_distance

end entropy_decomposition_determinant
