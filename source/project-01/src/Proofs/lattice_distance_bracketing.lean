module

public import Proofs.lattice_hom_norm_duality
public import Proofs.indicator_matrix_submodule
public import Proofs.meet_join_generated_lattice

@[expose] public section

open Finset
open scoped NNReal ENNReal
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.lattice_distance_bracketing

def sub_unit_instance_lattice_distance_bracketing (M : strict_complete_distance.{0} ℚ) : lattice_distance_structure (M.tomatroid_structure_entropy_decomposition_determinant_2.Sub Unit) where
  rel := M.rel
  of_le := M.rel_eq_zero_of_le_modular_lattice_metric
  inf := M.rel_inf_eq_rel
  sup A B := by simpa only [matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_one, matroid_structure_entropy_decomposition_determinant_2.Sub.sub_comap_one] using M.rel_map 1 A B
  add := M.rel_add
  strict := M.strict

section feasible_set_def
variable {C R : Type} [Preorder C] [Preorder R] {r r' : norm_structure_indexed_norm_entropy_fiber C R} {ι κ infinite_place_coefficient_data : Type}
  [Fintype ι] [Fintype κ] [Fintype infinite_place_coefficient_data]

theorem image_of_one_eq_sup {M : matroid_structure_entropy_decomposition_determinant_2.{0} ℚ} (U : ι → M.Sub Unit) : sup_map_matrix (fun _ _ => 1) U = univ.sup U := by
  have e : (fun _ _ => 1 : Matrix Unit Unit ℚ) = 1 := by ext; simp
  exact congrArg _ (funext fun i => (congrArg (matroid_structure_entropy_decomposition_determinant_2.Sub.map · (U i)) e).trans (matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_one _))

theorem kernel_of_one_eq_inf {M : matroid_structure_entropy_decomposition_determinant_2.{0} ℚ} (K : κ → M.Sub Unit) : row_at_label (fun _ _ => 1) K = univ.inf K := by
  have e : (fun _ _ => 1 : Matrix Unit Unit ℚ) = 1 := by ext; simp
  exact congrArg _ (funext fun k => (congrArg (matroid_structure_entropy_decomposition_determinant_2.Sub.reindex_T · (K k)) e).trans (matroid_structure_entropy_decomposition_determinant_2.Sub.sub_comap_one _))

theorem relation_preservation_under_construction (ρ : relation_data_indexed_norm_entropy_fiber r) (ρ' : relation_data_indexed_norm_entropy_fiber r') (b₀ : infinite_place_coefficient_data → R) (a : ι → C) (b : κ → R) :
    ρ.relation_structure ρ' b₀ Unit (ρ.high a ⊓ ρ.low b ⊔ ρ.low b₀) (ρ'.high a ⊓ ρ'.low b ⊔ ρ'.low b₀) := by
  have h := relation_data_indexed_norm_entropy_fiber.relation_structure.basic (ρ := ρ) (ρ' := ρ') (b₀ := b₀) a b (fun (_ : Unit) _ => 1) (fun _ _ => 1)
    (1 : Matrix Unit Unit ℚ)
  rwa [image_of_one_eq_sup, image_of_one_eq_sup, kernel_of_one_eq_inf, kernel_of_one_eq_inf, matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_one, matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_one, matroid_structure_entropy_decomposition_determinant_2.Sub.sub_pow_unit_eq_id,
    matroid_structure_entropy_decomposition_determinant_2.Sub.sub_pow_unit_eq_id] at h

theorem relation_preservation_simplified (ρ : relation_data_indexed_norm_entropy_fiber r) (ρ' : relation_data_indexed_norm_entropy_fiber r') (b₀ : infinite_place_coefficient_data → R) (u : C) :
    ρ.relation_structure ρ' b₀ Unit (ρ.U u ⊔ ρ.low b₀) (ρ'.U u ⊔ ρ'.low b₀) := by
  simpa [relation_data_indexed_norm_entropy_fiber.high, relation_data_indexed_norm_entropy_fiber.low] using relation_preservation_under_construction ρ ρ' b₀ (fun _ : Unit => u) (Empty.elim : Empty → R)

theorem rel_preserved_under_high_low_decomposition (ρ : relation_data_indexed_norm_entropy_fiber r) (ρ' : relation_data_indexed_norm_entropy_fiber r') (b₀ : infinite_place_coefficient_data → R) (a : ι → C) (k : R) :
    ρ.relation_structure ρ' b₀ Unit (ρ.high a ⊓ ρ.K k ⊔ ρ.low b₀) (ρ'.high a ⊓ ρ'.K k ⊔ ρ'.low b₀) := by
  simpa [relation_data_indexed_norm_entropy_fiber.low] using relation_preservation_under_construction ρ ρ' b₀ a (fun _ : Unit => k)

theorem high_option_elim_is_sup (ρ : relation_data_indexed_norm_entropy_fiber r) (u : C) (a : ι → C) : ρ.high (fun o : Option ι => o.elim u a) = ρ.U u ⊔ ρ.high a :=
  le_antisymm
    (Finset.sup_le fun o _ => o.rec le_sup_left fun i => le_sup_of_le_right (le_sup (f := ρ.U ∘ a) (mem_univ i)))
    (sup_le (le_sup (f := ρ.U ∘ fun o : Option ι => o.elim u a) (mem_univ none))
      (Finset.sup_le fun i _ => le_sup (f := ρ.U ∘ fun o : Option ι => o.elim u a) (mem_univ (some i))))

theorem low_option_elim_is_inf (ρ : relation_data_indexed_norm_entropy_fiber r) (k : R) (b : κ → R) : ρ.low (fun o : Option κ => o.elim k b) = ρ.K k ⊓ ρ.low b :=
  le_antisymm (le_inf (inf_le (f := ρ.K ∘ fun o : Option κ => o.elim k b) (mem_univ none))
      (Finset.le_inf fun i _ => inf_le (f := ρ.K ∘ fun o : Option κ => o.elim k b) (mem_univ (some i))))
    (Finset.le_inf fun o _ => o.rec inf_le_left fun i => inf_le_of_right_le (inf_le (mem_univ i)))

theorem high_pair_is_sup (ρ : relation_data_indexed_norm_entropy_fiber r) (u u' : C) : ρ.high ![u, u'] = ρ.U u ⊔ ρ.U u' := by
  simp [relation_data_indexed_norm_entropy_fiber.high, Finset.univ_fin2]

theorem low_pair_is_inf (ρ : relation_data_indexed_norm_entropy_fiber r) (k k' : R) : ρ.low ![k, k'] = ρ.K k ⊓ ρ.K k' := by
  simp [relation_data_indexed_norm_entropy_fiber.low, Finset.univ_fin2]

theorem nonneg_lattice_distance_bracketing_2 (r : norm_structure_indexed_norm_entropy_fiber C R) (b : κ → R) (a : ι → C) : 0 ≤ r.ones_matrix b a := NNReal.coe_nonneg _

theorem option_elim_invariance_high (ρ : relation_data_indexed_norm_entropy_fiber r) (b : κ → R) (a : ι → C) (i : ι) :
    r.ones_matrix b (fun o : Option ι => o.elim (a i) a) = r.ones_matrix b a := by
  refine (ENNReal.ofReal_eq_ofReal_iff (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)).1
    ((ρ.rel_high_low_eq _ _).symm.trans (Eq.trans ?_ (ρ.rel_high_low_eq _ _)))
  rw [high_option_elim_is_sup, sup_eq_right.2 (show ρ.U (a i) ≤ ρ.high a from le_sup (f := ρ.U ∘ a) (mem_univ i))]

theorem option_elim_invariance_low (ρ : relation_data_indexed_norm_entropy_fiber r) (b : κ → R) (a : ι → C) (k : κ) :
    r.ones_matrix (fun o : Option κ => o.elim (b k) b) a = r.ones_matrix b a := by
  refine (ENNReal.ofReal_eq_ofReal_iff (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)).1
    ((ρ.rel_high_low_eq _ _).symm.trans (Eq.trans ?_ (ρ.rel_high_low_eq _ _)))
  rw [low_option_elim_is_inf, inf_eq_right.2 (show ρ.low b ≤ ρ.K (b k) from inf_le (mem_univ k))]

variable (hN : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → R) (a : ι → C) (m : Matrix κ ι ℚ),
  r'.N b a m = 1 * r.N b a m) (ρ : relation_data_indexed_norm_entropy_fiber r) (ρ' : relation_data_indexed_norm_entropy_fiber r')
include hN

theorem rel_transfer_under_low_bound (u₀ u₁ u : C) (k : R) (b : κ → R) (i : κ) (hi : b i ≤ k) :
    ρ'.M.rel ((ρ'.U u₀ ⊔ ρ'.low b) ⊓ (ρ'.U u₁ ⊔ ρ'.low b)) (ρ'.U u ⊔ ρ'.K k) =
      ρ.M.rel ((ρ.U u₀ ⊔ ρ.low b) ⊓ (ρ.U u₁ ⊔ ρ.low b)) (ρ.U u ⊔ ρ.K k) := by
  have word : ∀ {r : norm_structure_indexed_norm_entropy_fiber C R} (ρ : relation_data_indexed_norm_entropy_fiber r),
      ρ.M.rel ((ρ.U u₀ ⊔ ρ.low b) ⊓ (ρ.U u₁ ⊔ ρ.low b)) (ρ.U u ⊔ ρ.K k) =
        ρ.M.rel ((ρ.U u₀ ⊔ ρ.low b) ⊓ (ρ.U u₁ ⊔ ρ.low b))
          (ρ.U u ⊔ ρ.low b ⊔ (ρ.high ![u₀, u] ⊓ ρ.K k ⊔ ρ.low b)) := fun ρ =>
    (sub_unit_instance_lattice_distance_bracketing ρ.M).rel_join_decomposition
      (inf_le_left.trans (sup_le_sup_right (le_sup (f := ρ.U ∘ ![u₀, u]) (mem_univ 0)) _))
      (le_sup (f := ρ.U ∘ ![u₀, u]) (mem_univ 1)) ((inf_le (mem_univ i)).trans (ρ.h_monotone_2 hi))
  rw [word, word, relation_data_indexed_norm_entropy_fiber.relation_structure.rel_scaled_via_approx hN ((relation_preservation_simplified ρ ρ' b u₀).inf (relation_preservation_simplified ρ ρ' b u₁))
    ((relation_preservation_simplified ρ ρ' b u).sup (rel_preserved_under_high_low_decomposition ρ ρ' b _ k)), ENNReal.coe_one, one_mul]

theorem rel_transfer_under_high_bound (k₀ k₁ k : R) (u : C) (a : ι → C) (i : ι) (hi : u ≤ a i) :
    ρ'.M.rel (ρ'.K k ⊓ ρ'.U u) (ρ'.K k₀ ⊓ ρ'.high a ⊔ ρ'.K k₁ ⊓ ρ'.high a) =
      ρ.M.rel (ρ.K k ⊓ ρ.U u) (ρ.K k₀ ⊓ ρ.high a ⊔ ρ.K k₁ ⊓ ρ.high a) := by
  let b : Unit → R := fun _ => k₀
  have word : ∀ {r : norm_structure_indexed_norm_entropy_fiber C R} (ρ : relation_data_indexed_norm_entropy_fiber r),
      ρ.M.rel (ρ.K k ⊓ ρ.U u) (ρ.K k₀ ⊓ ρ.high a ⊔ ρ.K k₁ ⊓ ρ.high a) =
        ρ.M.rel (ρ.high (fun _ : Unit => u) ⊓ ρ.K k ⊔ ρ.low b)
          ((ρ.high a ⊓ ρ.K k₀ ⊔ ρ.low b) ⊔ (ρ.high a ⊓ ρ.K k₁ ⊔ ρ.low b)) := fun ρ => by
    have e : ρ.high (fun _ : Unit => u) = ρ.U u := by simp [relation_data_indexed_norm_entropy_fiber.high]
    rw [e, ← sup_sup_distrib_right, inf_comm (ρ.U u), inf_comm (ρ.high a), inf_comm (ρ.high a)]
    exact (sub_unit_instance_lattice_distance_bracketing ρ.M).rel_join_invariance_lattice_distance_relation_properties (S := ρ.high a)
      (inf_le_right.trans ((ρ.monotone_map_x hi).trans (le_sup (f := ρ.U ∘ a) (mem_univ i))))
      (sup_le inf_le_right inf_le_right) (le_sup_of_le_left (inf_le_inf_right _ (inf_le (mem_univ ()))))
  rw [word, word, relation_data_indexed_norm_entropy_fiber.relation_structure.rel_scaled_via_approx hN (rel_preserved_under_high_low_decomposition ρ ρ' b _ k) ((rel_preserved_under_high_low_decomposition ρ ρ' b a k₀).sup (rel_preserved_under_high_low_decomposition ρ ρ' b a k₁)),
    ENNReal.coe_one, one_mul]
end feasible_set_def

def tag_shift_monotone_lattice_distance_bracketing_2 (C : Type) (c : ℝ) : Tag C →o Tag C := ⟨Tag.up c, fun _ _ h => ⟨h.1, add_le_add_left h.2 c⟩⟩

theorem tag_up_neg_swap {C : Type} (c : ℝ) (t : Tag C) : (t.up c).int_neg_primrec = t.int_neg_primrec.up (-c) := Tag.ext rfl (neg_add _ _)

variable {C R : Type} {r : finite_gen_and_algebraic_trivial C R} (h : r.good_shift_structure) (ρ : relation_data_indexed_norm_entropy_fiber r) {ι κ : Type} [Fintype ι] [Fintype κ]
include h

theorem pull_tag_shift_scales_by_one (c : ℝ) (b : κ → Tag R) (a : ι → Tag C) (m : Matrix κ ι ℚ) :
    (r.pull (tag_shift_monotone_lattice_distance_bracketing_2 C c) (tag_shift_monotone_lattice_distance_bracketing_2 R c)).N b a m = 1 * r.N b a m := by
  refine NNReal.eq ?_
  change (r.N (Tag.up c ∘ b) (Tag.up c ∘ a) m : ℝ) = _
  rw [h.col, h.row, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul, one_mul]

theorem rel_high_tag_up_scales_by_exp_c (c : ℝ) (a : ι → Tag C) (b : κ → Tag R) :
    ρ.M.rel (ρ.high (Tag.up c ∘ a)) (ρ.low b) = .ofReal (Real.exp c) * ρ.M.rel (ρ.high a) (ρ.low b) := by
  rw [ρ.rel_high_low_eq, ρ.rel_high_low_eq, ← ENNReal.ofReal_mul (Real.exp_pos c).le]
  exact congrArg _ (h.col _ _ _ _)

theorem rel_low_tag_up_scales_by_exp_neg_c (c : ℝ) (a : ι → Tag C) (b : κ → Tag R) :
    ρ.M.rel (ρ.high a) (ρ.low (Tag.up c ∘ b)) = .ofReal (Real.exp (-c)) * ρ.M.rel (ρ.high a) (ρ.low b) := by
  rw [ρ.rel_high_low_eq, ρ.rel_high_low_eq, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  exact congrArg _ (h.row _ _ _ _)

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.lattice_distance_bracketing
