module

public import Proofs.bounded_lattice_norm_limit
public import Proofs.indicator_matrix_lattice
public import Proofs.tagged_lattice_infimum_sup

@[expose] public section

open Finset
open scoped NNReal ENNReal
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.lattice_distance_bracketing

def sub_unit_instance_lattice_distance_bracketing (M : strict_complete_distance.{0} ℚ) : lattice_distance_structure (M.tomatroid_structure_entropy_decomposition_determinant_4.Sub Unit) where
  rel := M.rel
  of_le := M.rel_zero_of_le
  inf := M.rel_inf_eq_rel
  sup A B := by simpa only [matroid_structure_entropy_decomposition_determinant_4.Sub.map_one_eq_self, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_one_eq_self_matrix_split_and_selection] using M.rel_map 1 A B
  add := M.rel_add
  strict := M.strict

private theorem matrix_of_unit_one_eq_one : (Matrix.of fun _ _ => (1 : ℚ) : Matrix Unit Unit ℚ) = 1 := by
  ext; simp

private theorem sup_of_unit_matrix {ι : Type} [Fintype ι] {M : matroid_structure_entropy_decomposition_determinant_4.{0} ℚ} (U : ι → M.Sub Unit) :
    pi_indexed_submodule (Matrix.of fun (_ : Unit) _ => (1 : ℚ)) U = univ.sup U := by
  simp only [pi_indexed_submodule, matroid_structure_entropy_decomposition_determinant_4.Sub.Sub_scaled, Matrix.of_apply, matrix_of_unit_one_eq_one, matroid_structure_entropy_decomposition_determinant_4.Sub.map_one_eq_self]

private theorem inf_of_unit_matrix {κ : Type} [Fintype κ] {M : matroid_structure_entropy_decomposition_determinant_4.{0} ℚ} (K : κ → M.Sub Unit) :
    diagonal_product (Matrix.of fun _ (_ : Unit) => (1 : ℚ)) K = univ.inf K :=
  Finset.inf_congr rfl fun k _ =>
    (congrArg (fun t : Matrix Unit Unit ℚ => (K k).preimage_2 t) matrix_of_unit_one_eq_one).trans (matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_one_eq_self_matrix_split_and_selection _)

section feasible_set_def
variable {C R : Type} [Preorder C] [Preorder R] {r r' : matrix_norm_structure_indexed_norm_entropy_fiber C R} {ι κ infinite_place_coefficient_data : Type}
  [Fintype ι] [Fintype κ] [Fintype infinite_place_coefficient_data]

private theorem high_of_unit_eq_U (ρ : relation_data_indexed_norm_entropy_fiber r) (u : C) : ρ.high (fun _ : Unit => u) = ρ.U u := by
  simp [relation_data_indexed_norm_entropy_fiber.high]

private theorem low_of_unit_eq_K (ρ : relation_data_indexed_norm_entropy_fiber r) (k : R) : ρ.low (fun _ : Unit => k) = ρ.K k := by
  simp [relation_data_indexed_norm_entropy_fiber.low]

theorem rel_preserves_high_low_composite (ρ : relation_data_indexed_norm_entropy_fiber r) (ρ' : relation_data_indexed_norm_entropy_fiber r') (b₀ : infinite_place_coefficient_data → R) (a : ι → C) (b : κ → R) :
    ρ.submodule_correspondence ρ' b₀ Unit (ρ.high a ⊓ ρ.low b ⊔ ρ.low b₀) (ρ'.high a ⊓ ρ'.low b ⊔ ρ'.low b₀) := by
  have h := relation_data_indexed_norm_entropy_fiber.submodule_correspondence.basic (ρ := ρ) (ρ' := ρ') (b₀ := b₀) a b
    (Matrix.of fun (_ : Unit) _ => (1 : ℚ)) (Matrix.of fun _ (_ : Unit) => (1 : ℚ))
    (1 : Matrix Unit Unit ℚ)
  simp only [sup_of_unit_matrix, inf_of_unit_matrix, matroid_structure_entropy_decomposition_determinant_4.Sub.map_one_eq_self, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_pow_unit_eq_id] at h
  exact h

theorem rel_preserves_U_low_composite (ρ : relation_data_indexed_norm_entropy_fiber r) (ρ' : relation_data_indexed_norm_entropy_fiber r') (b₀ : infinite_place_coefficient_data → R) (u : C) :
    ρ.submodule_correspondence ρ' b₀ Unit (ρ.U u ⊔ ρ.low b₀) (ρ'.U u ⊔ ρ'.low b₀) := by
  simpa [high_of_unit_eq_U, relation_data_indexed_norm_entropy_fiber.low] using
    rel_preserves_high_low_composite ρ ρ' b₀ (fun _ : Unit => u) (Empty.elim : Empty → R)

theorem rel_preserves_high_K_low_composite (ρ : relation_data_indexed_norm_entropy_fiber r) (ρ' : relation_data_indexed_norm_entropy_fiber r') (b₀ : infinite_place_coefficient_data → R) (a : ι → C) (k : R) :
    ρ.submodule_correspondence ρ' b₀ Unit (ρ.high a ⊓ ρ.K k ⊔ ρ.low b₀) (ρ'.high a ⊓ ρ'.K k ⊔ ρ'.low b₀) := by
  simpa only [low_of_unit_eq_K] using rel_preserves_high_low_composite ρ ρ' b₀ a (fun _ : Unit => k)

theorem high_option_elim_eq_sup_lattice_distance_bracketing (ρ : relation_data_indexed_norm_entropy_fiber r) (u : C) (a : ι → C) :
    ρ.high (fun o : Option ι => o.elim u a) = ρ.U u ⊔ ρ.high a := by
  simp [relation_data_indexed_norm_entropy_fiber.high, univ_option, Finset.insertNone, Function.comp_def]

theorem low_option_elim_eq_inf_lattice_distance_bracketing (ρ : relation_data_indexed_norm_entropy_fiber r) (k : R) (b : κ → R) :
    ρ.low (fun o : Option κ => o.elim k b) = ρ.K k ⊓ ρ.low b := by
  simp [relation_data_indexed_norm_entropy_fiber.low, univ_option, Finset.insertNone, Function.comp_def]

theorem high_pair_is_sup (ρ : relation_data_indexed_norm_entropy_fiber r) (u u' : C) : ρ.high ![u, u'] = ρ.U u ⊔ ρ.U u' := by
  simp [relation_data_indexed_norm_entropy_fiber.high, Finset.univ_fin2]

theorem low_pair_is_inf (ρ : relation_data_indexed_norm_entropy_fiber r) (k k' : R) : ρ.low ![k, k'] = ρ.K k ⊓ ρ.K k' := by
  simp [relation_data_indexed_norm_entropy_fiber.low, Finset.univ_fin2]

theorem nonneg_lattice_distance_bracketing_3 (r : matrix_norm_structure_indexed_norm_entropy_fiber C R) (b : κ → R) (a : ι → C) : 0 ≤ r.ones_matrix b a :=
  NNReal.coe_nonneg _

theorem option_elim_high_invariant (ρ : relation_data_indexed_norm_entropy_fiber r) (b : κ → R) (a : ι → C) (i : ι) :
    r.ones_matrix b (fun o : Option ι => o.elim (a i) a) = r.ones_matrix b a := by
  have hi : ρ.U (a i) ≤ ρ.high a := Finset.le_sup (f := ρ.U ∘ a) (Finset.mem_univ i)
  have h := ρ.rel_high_low_eq_n (fun o : Option ι => o.elim (a i) a) b
  rw [high_option_elim_eq_sup_lattice_distance_bracketing, sup_eq_right.2 hi, ρ.rel_high_low_eq_n] at h
  exact ((ENNReal.ofReal_eq_ofReal_iff (nonneg_lattice_distance_bracketing_3 _ _ _) (nonneg_lattice_distance_bracketing_3 _ _ _)).1 h).symm

theorem option_elim_low_invariant (ρ : relation_data_indexed_norm_entropy_fiber r) (b : κ → R) (a : ι → C) (k : κ) :
    r.ones_matrix (fun o : Option κ => o.elim (b k) b) a = r.ones_matrix b a := by
  have hk : ρ.low b ≤ ρ.K (b k) := Finset.inf_le (f := ρ.K ∘ b) (Finset.mem_univ k)
  have h := ρ.rel_high_low_eq_n a (fun o : Option κ => o.elim (b k) b)
  rw [low_option_elim_eq_inf_lattice_distance_bracketing, inf_eq_right.2 hk, ρ.rel_high_low_eq_n] at h
  exact ((ENNReal.ofReal_eq_ofReal_iff (nonneg_lattice_distance_bracketing_3 _ _ _) (nonneg_lattice_distance_bracketing_3 _ _ _)).1 h).symm

variable (hN : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → R) (a : ι → C) (m : Matrix κ ι ℚ),
  r'.N b a m = 1 * r.N b a m) (ρ : relation_data_indexed_norm_entropy_fiber r) (ρ' : relation_data_indexed_norm_entropy_fiber r')
include hN

theorem rel_equiv_under_bound (u₀ u₁ u : C) (k : R) (b : κ → R) (i : κ) (hi : b i ≤ k) :
    ρ'.M.rel ((ρ'.U u₀ ⊔ ρ'.low b) ⊓ (ρ'.U u₁ ⊔ ρ'.low b)) (ρ'.U u ⊔ ρ'.K k) =
      ρ.M.rel ((ρ.U u₀ ⊔ ρ.low b) ⊓ (ρ.U u₁ ⊔ ρ.low b)) (ρ.U u ⊔ ρ.K k) := by
  have key {r₀ : matrix_norm_structure_indexed_norm_entropy_fiber C R} (σ : relation_data_indexed_norm_entropy_fiber r₀) :
      σ.M.rel ((σ.U u₀ ⊔ σ.low b) ⊓ (σ.U u₁ ⊔ σ.low b)) (σ.U u ⊔ σ.K k) =
        σ.M.rel ((σ.U u₀ ⊔ σ.low b) ⊓ (σ.U u₁ ⊔ σ.low b))
          (σ.U u ⊔ σ.low b ⊔ (σ.high ![u₀, u] ⊓ σ.K k ⊔ σ.low b)) :=
    (sub_unit_instance_lattice_distance_bracketing σ.M).rel_decomposition_identity
      (by rw [high_pair_is_sup]; exact inf_le_left.trans (sup_le_sup_right le_sup_left _))
      (by rw [high_pair_is_sup]; exact le_sup_right)
      ((Finset.inf_le (f := σ.K ∘ b) (Finset.mem_univ i)).trans (σ.h_monotone_5 hi))
  rw [key ρ', key ρ, relation_data_indexed_norm_entropy_fiber.submodule_correspondence.rel_scaled_via_approx hN ((rel_preserves_U_low_composite ρ ρ' b u₀).inf (rel_preserves_U_low_composite ρ ρ' b u₁))
    ((rel_preserves_U_low_composite ρ ρ' b u).sup (rel_preserves_high_K_low_composite ρ ρ' b ![u₀, u] k)), ENNReal.coe_one, one_mul]

theorem rel_equiv_under_dual_bound (k₀ k₁ k : R) (u : C) (a : ι → C) (i : ι) (hi : u ≤ a i) :
    ρ'.M.rel (ρ'.K k ⊓ ρ'.U u) (ρ'.K k₀ ⊓ ρ'.high a ⊔ ρ'.K k₁ ⊓ ρ'.high a) =
      ρ.M.rel (ρ.K k ⊓ ρ.U u) (ρ.K k₀ ⊓ ρ.high a ⊔ ρ.K k₁ ⊓ ρ.high a) := by
  have key {r₀ : matrix_norm_structure_indexed_norm_entropy_fiber C R} (σ : relation_data_indexed_norm_entropy_fiber r₀) :
      σ.M.rel (σ.K k ⊓ σ.U u) (σ.K k₀ ⊓ σ.high a ⊔ σ.K k₁ ⊓ σ.high a) =
        σ.M.rel (σ.high (fun _ : Unit => u) ⊓ σ.K k ⊔ σ.low fun _ : Unit => k₀)
          (σ.high a ⊓ σ.K k₀ ⊔ σ.low (fun _ : Unit => k₀) ⊔
            (σ.high a ⊓ σ.K k₁ ⊔ σ.low fun _ : Unit => k₀)) := by
    rw [high_of_unit_eq_U, low_of_unit_eq_K, inf_comm (σ.U u), inf_comm (σ.high a), inf_comm (σ.high a),
      ← sup_sup_distrib_right]
    exact (sub_unit_instance_lattice_distance_bracketing σ.M).rel_join_meet_absorb (S := σ.high a)
      (inf_le_right.trans
        ((σ.monotone_map_x hi).trans (Finset.le_sup (f := σ.U ∘ a) (Finset.mem_univ i))))
      (sup_le inf_le_right inf_le_right) le_sup_left
  rw [key ρ', key ρ, relation_data_indexed_norm_entropy_fiber.submodule_correspondence.rel_scaled_via_approx hN (rel_preserves_high_K_low_composite ρ ρ' _ _ k)
    ((rel_preserves_high_K_low_composite ρ ρ' _ a k₀).sup (rel_preserves_high_K_low_composite ρ ρ' _ a k₁)), ENNReal.coe_one, one_mul]
end feasible_set_def

def tag_shift_monotone_lattice_distance_bracketing_3 (C : Type) (c : ℝ) : Tag C →o Tag C :=
  ⟨Tag.up c, fun _ _ h => ⟨h.1, add_le_add_left h.2 c⟩⟩

theorem tag_up_v_commutativity {C : Type} (c : ℝ) (t : Tag C) : (t.up c).tag_negate = t.tag_negate.up (-c) :=
  Tag.ext rfl (neg_add _ _)

variable {C R : Type} {r : tagged_rmk C R} (h : r.rmk_exp_scaling) (ρ : relation_data_indexed_norm_entropy_fiber r) {ι κ : Type} [Fintype ι]
  [Fintype κ]
include h

theorem pull_N_identity (c : ℝ) (b : κ → Tag R) (a : ι → Tag C) (m : Matrix κ ι ℚ) :
    (r.pull (tag_shift_monotone_lattice_distance_bracketing_3 C c) (tag_shift_monotone_lattice_distance_bracketing_3 R c)).N b a m = 1 * r.N b a m := by
  show r.N (Tag.up c ∘ b) (Tag.up c ∘ a) m = 1 * r.N b a m
  rw [one_mul]
  apply NNReal.eq
  rw [h.row, h.col, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]

theorem rel_high_up_exp_c (c : ℝ) (a : ι → Tag C) (b : κ → Tag R) :
    ρ.M.rel (ρ.high (Tag.up c ∘ a)) (ρ.low b) =
      .ofReal (Real.exp c) * ρ.M.rel (ρ.high a) (ρ.low b) := by
  rw [ρ.rel_high_low_eq_n, ρ.rel_high_low_eq_n, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  exact congrArg _ (h.col b a _ c)

theorem rel_low_up_exp_neg_c (c : ℝ) (a : ι → Tag C) (b : κ → Tag R) :
    ρ.M.rel (ρ.high a) (ρ.low (Tag.up c ∘ b)) =
      .ofReal (Real.exp (-c)) * ρ.M.rel (ρ.high a) (ρ.low b) := by
  rw [ρ.rel_high_low_eq_n, ρ.rel_high_low_eq_n, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  exact congrArg _ (h.row b a _ c)

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.lattice_distance_bracketing
