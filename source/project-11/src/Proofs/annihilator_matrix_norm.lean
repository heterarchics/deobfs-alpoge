module

public import Proofs.valuation_matrix_preorder
public import Proofs.matrix_bundle_homomorphism
public import Proofs.empty_module_8

@[expose] public section

open Matrix
open scoped NNReal ENNReal
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.valuation_matrix_order

variable {C R : Type} [Preorder C] [Preorder R] [Fintype C] [Fintype R] (r : norm_structure_indexed_norm_entropy_fiber C R)
  {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

open Classical in
def indicator_embedding (R : Type) (a : C) : valuation_matrix_data C R := ⟨fun c => if c = a then 1 else 0, 0⟩
open Classical in
def constant_one_embedding (C : Type) (b : R) : valuation_matrix_data C R := ⟨fun _ => 1, of fun k _ => if k = b then 1 else 0⟩

theorem indicator_embedding_monotone : Monotone (indicator_embedding R : C → valuation_matrix_data C R) := by
  classical
  intro a a' h
  refine ⟨single a' a 1, 0, fun c' c e => ?_, by simp, ?_, by simp [indicator_embedding]⟩
  · obtain ⟨rfl, rfl⟩ : a' = c' ∧ a = c := by simpa [single_apply] using e
    exact h
  · ext c
    by_cases e : a = c <;> simp [indicator_embedding, vecMul, dotProduct, single_apply, e, eq_comm (a := c)]

theorem constant_one_embedding_monotone : Monotone (constant_one_embedding C : R → valuation_matrix_data C R) := by
  classical
  intro b b' h
  refine ⟨1, single b' b 1, identity_upper_triangular_valuation_matrix_order_2, fun k' k e => ?_, vecMul_one _, ?_⟩
  · obtain ⟨rfl, rfl⟩ : b' = k' ∧ b = k := by simpa [single_apply] using e
    exact h
  · ext k c
    by_cases e : k = b' <;> simp [constant_one_embedding, mul_apply, single_apply, one_apply, e, eq_comm]

theorem indicator_embedding_rank_zero (a : ι → C) : sieve_main_bound r (indicator_embedding R ∘ a) = 0 := by
  have : lipschitz_extension (indicator_embedding R ∘ a) = 0 := by
    ext x y
    simp [lipschitz_extension, indicator_embedding]
  rw [sieve_main_bound, this, r.zero]

section split
variable [DecidableEq ι] [DecidableEq κ] (a : ι → C) (b : κ → R) (t : Matrix κ ι ℚ)

def pair_multiset_count : Matrix ((ι ⊕ κ) × R ⊕ κ × R) ((ι ⊕ κ) × C) ℚ :=
  fromRows (lipschitz_extension (Sum.elim (indicator_embedding R ∘ a) (constant_one_embedding C ∘ b))) (preimage_2 (Sum.elim (indicator_embedding R ∘ a) (constant_one_embedding C ∘ b)) (fromCols t 1))
def reduced_matrix_construction : Matrix (κ ⊕ κ × R ⊕ κ × R) (ι ⊕ κ × C) ℚ :=
  fromBlocks t 0 0 (fromRows (lipschitz_extension (constant_one_embedding C ∘ b)) (preimage_2 (constant_one_embedding C ∘ b) 1))

theorem norm_inequality_combined_le_reduced : r.N (Sum.elim Prod.snd Prod.snd) Prod.snd (pair_multiset_count a b t) ≤
    r.N (Sum.elim b (Sum.elim Prod.snd Prod.snd)) (Sum.elim a Prod.snd) (reduced_matrix_construction (C := C) b t) := by
  classical
  refine entropy_subadditive r
    (of fun x y => match x, y with
      | .inl (.inr k, s), .inl k' => if k = k' ∧ s = b k then -1 else 0
      | .inl (.inr k, s), .inr (.inr z) => if z = (k, s) ∧ s = b k then 1 else 0
      | .inr z, .inr (.inr z') => if z = z' then 1 else 0
      | _, _ => 0)
    (of fun x y => match x, y with
      | .inl i, (.inl i', c) => if i = i' ∧ c = a i then 1 else 0
      | .inr (k, c'), (.inl i, c) => if c' = c ∧ c = a i then t k i else 0
      | .inr z, (.inr k, c) => if z = (k, c) then 1 else 0
      | _, _ => 0) ?_ ?_ ?_
  · rintro (⟨i | k, s⟩ | z) (k' | z' | z') h <;> simp at h ⊢
    · simp [h.1 ▸ h.2]
    · simp [h.1]
    · simp [h]
  · rintro (i | ⟨k, c'⟩) ⟨i' | k', c⟩ h <;> simp at h ⊢
    · exact h.2.le
    · exact h.1.ge
    · exact h.2.ge
  · ext (⟨i | k, s⟩ | ⟨k, s⟩) ⟨i' | k', c⟩ <;>
      simp [pair_multiset_count, reduced_matrix_construction, mul_apply, lipschitz_extension, preimage_2, indicator_embedding, constant_one_embedding, Fintype.sum_prod_type, one_apply, ite_and] <;>
      grind

theorem norm_inequality_reduced_le_combined : r.N (Sum.elim b (Sum.elim Prod.snd Prod.snd)) (Sum.elim a Prod.snd) (reduced_matrix_construction (C := C) b t) ≤
    r.N (Sum.elim Prod.snd Prod.snd) Prod.snd (pair_multiset_count a b t) := by
  classical
  refine entropy_subadditive r
    (of fun x y => match x, y with
      | .inl k, .inl z => if z = (.inr k, b k) then -1 else 0
      | .inl k, .inr z => if z = (k, b k) then 1 else 0
      | .inr (.inl (k, s)), .inr z => if z = (k, s) ∧ s = b k then 1 else 0
      | .inr (.inr z), .inr z' => if z = z' then 1 else 0
      | _, _ => 0)
    (of fun x y => match x, y with
      | (.inl i, c), .inl i' => if i = i' ∧ c = a i then 1 else 0
      | (.inr k, c), .inl i => if c = a i then -t k i else 0
      | (.inr k, c), .inr z => if z = (k, c) then 1 else 0
      | _, _ => 0) ?_ ?_ ?_
  · rintro (k | ⟨k, s⟩ | z) (z' | z') h <;> simp at h ⊢
    · simp [h]
    · simp [h]
    · simp [h.1]
    · simp [h]
  · rintro ⟨i | k, c⟩ (i' | z) h <;> simp at h ⊢
    · simp [h.2, h.1]
    · exact h.1.ge
    · simp [h]
  · ext (k | ⟨k, s⟩ | ⟨k, s⟩) (i' | ⟨k', c⟩) <;>
      simp [pair_multiset_count, reduced_matrix_construction, mul_apply, lipschitz_extension, preimage_2, indicator_embedding, constant_one_embedding, Fintype.sum_prod_type, one_apply, ite_and]
    grind

theorem rank_decomposition_formula_valuation_matrix_order : edge_length r (Sum.elim (indicator_embedding R ∘ a) (constant_one_embedding C ∘ b)) (fromCols t 1) =
    r.N b a t + edge_length r (constant_one_embedding C ∘ b) (1 : Matrix κ κ ℚ) := by
  have h : int_valuation r (Sum.elim (indicator_embedding R ∘ a) (constant_one_embedding C ∘ b)) (fromCols t 1) =
      r.N b a t + int_valuation r (constant_one_embedding C ∘ b) (1 : Matrix κ κ ℚ) :=
    (le_antisymm (norm_inequality_combined_le_reduced r a b t) (norm_inequality_reduced_le_combined r a b t)).trans (r.block _ _ _ _ _ _ 0).1
  rw [← NNReal.coe_inj]
  simp only [NNReal.coe_add, valuation_deficit_coe_real, h, valuation_sum_elim_additive, indicator_embedding_rank_zero, zero_add]
  ring
end split

theorem nonempty_valuation_matrix_order : Nonempty (relation_data_indexed_norm_entropy_fiber r) := by
  classical
  obtain ⟨M, U, hU, -, hlg⟩ := (valuation_instance_valuation_matrix_order r).uniform_rank_formula
  have hcols : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (τ : ι → valuation_matrix_data C R) (t : Matrix κ ι ℚ),
      finite_strict_complete_distance.log_cubed_bound (M := M) (sup_map_matrix t (U ∘ τ)) = edge_length r τ t := fun τ t => by
    rw [sup_map_matrix, Finset.sup_univ_eq_iSup]
    exact hlg τ t
  refine ⟨⟨M.tostrict_complete_distance, U ∘ indicator_embedding R, U ∘ constant_one_embedding C, hU.comp indicator_embedding_monotone, hU.comp constant_one_embedding_monotone, fun a b p q => ?_⟩⟩
  rw [← Matrix.one_mul p, ← mul_valuation_matrix_order, ← id_eq_id_x, ← M.rel_map, image_map_mul_eq_image_mul, Matrix.one_mul,
    ← ENNReal.toReal_eq_toReal_iff' (finite_strict_complete_distance.rank_relation_finite _ _) ENNReal.coe_ne_top, finite_strict_complete_distance.rel_toReal_eq_rank_sub le_sup_right,
    ← fromCols_sup, Function.comp_assoc, Function.comp_assoc, ← Sum.comp_elim, hcols, hcols, rank_decomposition_formula_valuation_matrix_order]
  simp

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.valuation_matrix_order
