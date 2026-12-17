module

public import Proofs.matrix_kernel_decomposition

@[expose] public section

open Finset Matrix
open scoped NNReal ENNReal
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.submodule_lattice_relation
open matroid_structure_entropy_decomposition_determinant_2 matroid_structure_entropy_decomposition_determinant_2.Sub
variable {C R : Type} [Preorder C] [Preorder R] {r r' : norm_structure_indexed_norm_entropy_fiber C R}
  {ι κ κ' μ ν ν' infinite_place_coefficient_data : Type} [Fintype ι] [Fintype κ] [Fintype κ'] [Fintype μ] [Fintype ν] [Fintype ν'] [Fintype infinite_place_coefficient_data]

section one
variable (ρ : relation_data_indexed_norm_entropy_fiber r)

theorem rel_high_low_eq (a : ι → C) (b : κ → R) : ρ.M.rel (ρ.high a) (ρ.low b) = r.N b a fun _ _ => 1 := by
  rw [relation_data_indexed_norm_entropy_fiber.high, relation_data_indexed_norm_entropy_fiber.low, ← image_of_one_eq_sup, ← kernel_of_one_eq_inf, ρ.rel_eq]
  congr 2
  ext k i
  simp [mul_apply]

theorem rel_U_K_eq (a : C) (b : R) : ρ.M.rel (ρ.U a) (ρ.K b) = r.N (fun _ : Unit => b) (fun _ : Unit => a) 1 := by
  have h := rel_high_low_eq ρ (fun _ : Unit => a) fun _ : Unit => b
  have one : (fun (_ : Unit) (_ : Unit) => (1 : ℚ)) = (1 : Matrix Unit Unit ℚ) := by ext; simp
  simpa [relation_data_indexed_norm_entropy_fiber.high, relation_data_indexed_norm_entropy_fiber.low, one] using h

theorem rel_meet_distributivity {M : distance_structure_entropy_decomposition_determinant.{0} ℚ} (X P P' : M.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι) :
    M.rel X (P ⊓ P') = M.rel X P + M.rel (X ⊓ P) P' := by
  rw [← M.rel_inf_eq_rel, ← inf_assoc, M.rel_add (inf_le_left : X ⊓ P ⊓ P' ≤ X ⊓ P) inf_le_left, M.rel_inf_eq_rel, M.rel_inf_eq_rel]

theorem rel_matrix_product_decomposition (a : ι → C) (b : κ → R) (b' : κ' → R) (q : Matrix ν ι ℚ) (p : Matrix κ ν ℚ) (p' : Matrix κ' ν ℚ) :
    r.N b a (p * q) + ρ.M.rel (sup_map_matrix q (ρ.U ∘ a) ⊓ row_at_label p (ρ.K ∘ b)) (row_at_label p' (ρ.K ∘ b')) =
      r.N (Sum.elim b b') a (fromRows p p' * q) := by
  rw [← ρ.rel_eq, ← ρ.rel_eq, Sum.comp_elim, kernel_from_rows, rel_meet_distributivity]

theorem low_pow_eq_submatrix_K (b₀ : infinite_place_coefficient_data → R) (m : Matrix μ ν ℚ) :
    ((ρ.low b₀).pow μ).reindex_T m = row_at_label (m.submatrix Prod.fst id) (ρ.K ∘ b₀ ∘ (Prod.snd : μ × infinite_place_coefficient_data → infinite_place_coefficient_data)) :=
  kernel_submatrix_eq_inf_pow m _
end one

variable (ρ : relation_data_indexed_norm_entropy_fiber r) (ρ' : relation_data_indexed_norm_entropy_fiber r') (b₀ : infinite_place_coefficient_data → R)

inductive relation_system_structure : ρ.Sub ν → ρ'.Sub ν → Prop
  | mk {ι κ : Type} [Fintype ι] [Fintype κ] (a : ι → C) (b : κ → R) (q : Matrix ν ι ℚ) (p : Matrix κ ν ℚ) :
      relation_system_structure (sup_map_matrix q (ρ.U ∘ a) ⊓ row_at_label p (ρ.K ∘ b)) (sup_map_matrix q (ρ'.U ∘ a) ⊓ row_at_label p (ρ'.K ∘ b))

inductive sub_equiv_mapped_inductive : ρ.Sub μ → ρ'.Sub μ → Prop
  | mk {ν : Type} [Fintype ν] {X : ρ.Sub ν} {X' : ρ'.Sub ν} (h : relation_system_structure ρ ρ' X X') (m : Matrix μ ν ℚ) :
      sub_equiv_mapped_inductive (X.map m ⊔ (ρ.low b₀).pow μ) (X'.map m ⊔ (ρ'.low b₀).pow μ)

variable {ρ ρ' b₀}

theorem relation_system_structure.Sub_sum {X : ρ.Sub ν} {X' : ρ'.Sub ν} {Y : ρ.Sub ν'} {Y' : ρ'.Sub ν'} (h : relation_system_structure ρ ρ' X X')
    (h' : relation_system_structure ρ ρ' Y Y') : relation_system_structure ρ ρ' (X.Sub_sum Y) (X'.Sub_sum Y') := by
  obtain ⟨a, b, q, p⟩ := h
  obtain ⟨a', b', q', p'⟩ := h'
  simpa only [Sum.comp_elim, image_from_blocks_eq_prod, kernel_from_blocks_eq_prod, submodule_prod_inf_distrib] using
    relation_system_structure.mk (ρ := ρ) (ρ' := ρ') (Sum.elim a a') (Sum.elim b b') (fromBlocks q 0 0 q') (fromBlocks p 0 0 p')

theorem relation_system_structure.sub_equiv_respects_meet {X : ρ.Sub ν} {X' : ρ'.Sub ν} (h : relation_system_structure ρ ρ' X X') (b' : κ → R) (p' : Matrix κ ν ℚ) :
    relation_system_structure ρ ρ' (X ⊓ row_at_label p' (ρ.K ∘ b')) (X' ⊓ row_at_label p' (ρ'.K ∘ b')) := by
  obtain ⟨a, b, q, p⟩ := h
  simpa only [Sum.comp_elim, kernel_from_rows, inf_assoc] using
    relation_system_structure.mk (ρ := ρ) (ρ' := ρ') a (Sum.elim b b') q (fromRows p p')

namespace sub_equiv_mapped_inductive
variable {A B : ρ.Sub ι} {A' B' : ρ'.Sub ι}

theorem sup_2 (hA : sub_equiv_mapped_inductive ρ ρ' b₀ A A') (hB : sub_equiv_mapped_inductive ρ ρ' b₀ B B') : sub_equiv_mapped_inductive ρ ρ' b₀ (A ⊔ B) (A' ⊔ B') := by
  obtain ⟨h, m⟩ := hA
  obtain ⟨h', m'⟩ := hB
  simpa only [sub_map_fromCols, ← sup_sup_distrib_right] using sub_equiv_mapped_inductive.mk (b₀ := b₀) (h.Sub_sum h') (fromCols m m')

theorem map (t : Matrix κ ι ℚ) (hA : sub_equiv_mapped_inductive ρ ρ' b₀ A A') :
    sub_equiv_mapped_inductive ρ ρ' b₀ (A.map t ⊔ (ρ.low b₀).pow κ) (A'.map t ⊔ (ρ'.low b₀).pow κ) := by
  obtain ⟨h, m⟩ := hA
  simpa only [Sub.map_sup_2, Sub.sub_map_map, sup_assoc, sup_eq_right.2 (sub_pow_map_le t _)] using
    sub_equiv_mapped_inductive.mk (b₀ := b₀) h (t * m)

theorem reindex_T (t : Matrix κ ι ℚ) {B : ρ.Sub κ} {B' : ρ'.Sub κ} (hA : sub_equiv_mapped_inductive ρ ρ' b₀ A A')
    (hB : sub_equiv_mapped_inductive ρ ρ' b₀ B B') : sub_equiv_mapped_inductive ρ ρ' b₀ (A ⊓ B.reindex_T t) (A' ⊓ B'.reindex_T t) := by
  obtain ⟨h, m⟩ := hA
  obtain ⟨h', m'⟩ := hB
  rw [modular_law_kernel_image, modular_law_kernel_image, low_pow_eq_submatrix_K, low_pow_eq_submatrix_K]
  exact .mk ((h.Sub_sum h').sub_equiv_respects_meet _ _) _

theorem combine_x (hA : sub_equiv_mapped_inductive ρ ρ' b₀ A A') (hB : sub_equiv_mapped_inductive ρ ρ' b₀ B B') : sub_equiv_mapped_inductive ρ ρ' b₀ (A ⊓ B) (A' ⊓ B') := by
  classical
  simpa only [sub_comap_one] using hA.reindex_T 1 hB

theorem low_le_K (hA : sub_equiv_mapped_inductive ρ ρ' b₀ A A') : (ρ.low b₀).pow ι ≤ A ∧ (ρ'.low b₀).pow ι ≤ A' := by
  obtain ⟨h, m⟩ := hA
  exact ⟨le_sup_right, le_sup_right⟩
end sub_equiv_mapped_inductive

theorem relation_system_structure.rank_relation_finite {X : ρ.Sub ν} {X' : ρ'.Sub ν} (h : relation_system_structure ρ ρ' X X') (b' : κ → R) (p' : Matrix κ ν ℚ) :
    ρ.M.rel X (row_at_label p' (ρ.K ∘ b')) ≠ ∞ := by
  obtain ⟨a, b, q, p⟩ := h
  exact ne_top_of_le_ne_top ENNReal.coe_ne_top (le_add_self.trans (rel_matrix_product_decomposition ρ a b b' q p p').le)

theorem sub_equiv_mapped_inductive.rank_relation_finite {A : ρ.Sub ι} {A' : ρ'.Sub ι} (h : sub_equiv_mapped_inductive ρ ρ' b₀ A A') :
    ρ.M.rel A ((ρ.low b₀).pow ι) ≠ ∞ := by
  obtain ⟨h, m⟩ := h
  rw [ρ.M.rel_map, low_pow_eq_submatrix_K]
  exact h.rank_relation_finite _ _

variable {c : ℝ≥0} (hN : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → R) (a : ι → C) (m : Matrix κ ι ℚ),
  r'.N b a m = c * r.N b a m)
include hN

theorem relation_system_structure.rel_scaled_via_approx {X : ρ.Sub ν} {X' : ρ'.Sub ν} (h : relation_system_structure ρ ρ' X X') (b' : κ → R) (p' : Matrix κ ν ℚ) :
    ρ'.M.rel X' (row_at_label p' (ρ'.K ∘ b')) = c * ρ.M.rel X (row_at_label p' (ρ.K ∘ b')) := by
  obtain ⟨a, b, q, p⟩ := h
  refine (ENNReal.add_right_inj (ENNReal.coe_ne_top (r := r'.N b a (p * q)))).1 ?_
  rw [rel_matrix_product_decomposition, hN, hN, ENNReal.coe_mul, ENNReal.coe_mul, ← mul_add, rel_matrix_product_decomposition]

theorem sub_equiv_mapped_inductive.approx_relation_rel_scaled {A : ρ.Sub ι} {A' : ρ'.Sub ι} (h : sub_equiv_mapped_inductive ρ ρ' b₀ A A') :
    ρ'.M.rel A' ((ρ'.low b₀).pow ι) = c * ρ.M.rel A ((ρ.low b₀).pow ι) := by
  obtain ⟨h, m⟩ := h
  rw [ρ.M.rel_map, ρ'.M.rel_map, low_pow_eq_submatrix_K, low_pow_eq_submatrix_K]
  exact h.rel_scaled_via_approx hN _ _

theorem sub_equiv_mapped_inductive.rel_scaled_via_approx {A B : ρ.Sub ι} {A' B' : ρ'.Sub ι} (hA : sub_equiv_mapped_inductive ρ ρ' b₀ A A') (hB : sub_equiv_mapped_inductive ρ ρ' b₀ B B') :
    ρ'.M.rel A' B' = c * ρ.M.rel A B := by
  have h := (hA.sup_2 hB).approx_relation_rel_scaled hN
  rw [ρ.M.rel_add hB.low_le_K.1 le_sup_right, ρ'.M.rel_add hB.low_le_K.2 le_sup_right, hB.approx_relation_rel_scaled hN, mul_add,
    ρ.M.rel_sup_right, ρ'.M.rel_sup_right] at h
  exact (ENNReal.add_left_inj (ENNReal.mul_ne_top ENNReal.coe_ne_top hB.rank_relation_finite)).1 h

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.submodule_lattice_relation
