module

public import Proofs.valuation_matrix_preorder
public import Proofs.matrix_span_homomorphism
public import Proofs.empty_module_8

@[expose] public section

open Matrix
open scoped NNReal ENNReal
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.valuation_matrix_order

variable {C R : Type} [Preorder C] [Preorder R] [Fintype C] [Fintype R] (r : matrix_norm_structure_indexed_norm_entropy_fiber C R)
  {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

open Classical in
def indicator_embedding (R : Type) (a : C) : valuation_matrix_data C R := ⟨fun c => if c = a then 1 else 0, 0⟩
open Classical in
def constant_one_embedding (C : Type) (b : R) : valuation_matrix_data C R := ⟨fun _ => 1, of fun k _ => if k = b then 1 else 0⟩

theorem monotone_embedding_R_into_C : Monotone (indicator_embedding R : C → valuation_matrix_data C R) := by
  classical
  intro a a' h
  refine ⟨single a' a 1, 0, fun c' c hc => by simp_all [single_apply], fun _ _ hg => by simp at hg,
    ?_, by simp [indicator_embedding]⟩
  ext c
  simp [indicator_embedding, vecMul, dotProduct, single_apply, ite_and] <;> grind

theorem monotone_embedding_C_into_R : Monotone (constant_one_embedding C : R → valuation_matrix_data C R) := by
  classical
  intro b b' h
  refine ⟨1, single b' b 1, fun c' c hc => by simp_all [one_apply],
    fun e' e he => by simp_all [single_apply], by simp [constant_one_embedding], ?_⟩
  ext k c
  simp [constant_one_embedding, mul_apply, single_apply, one_apply] <;> grind

theorem composed_map_is_zero (a : ι → C) : pred_B r (indicator_embedding R ∘ a) = 0 := by
  have : lipschitz_extension (indicator_embedding R ∘ a) = 0 := by ext x y; simp [lipschitz_extension, indicator_embedding]
  rw [pred_B, this, r.zero]

section split
variable [DecidableEq ι] [DecidableEq κ] (a : ι → C) (b : κ → R) (t : Matrix κ ι ℚ)

def joint_multiplicity : Matrix ((ι ⊕ κ) × R ⊕ κ × R) ((ι ⊕ κ) × C) ℚ :=
  fromRows (lipschitz_extension (Sum.elim (indicator_embedding R ∘ a) (constant_one_embedding C ∘ b)))
    (combine_cases_map (Sum.elim (indicator_embedding R ∘ a) (constant_one_embedding C ∘ b)) (fromCols t 1))
def reduced_matrix_construction : Matrix (κ ⊕ κ × R ⊕ κ × R) (ι ⊕ κ × C) ℚ :=
  fromBlocks t 0 0 (fromRows (lipschitz_extension (constant_one_embedding C ∘ b)) (combine_cases_map (constant_one_embedding C ∘ b) 1))

theorem norm_inequality_upper_bound : r.N (Sum.elim Prod.snd Prod.snd) Prod.snd (joint_multiplicity a b t) ≤
    r.N (Sum.elim b (Sum.elim Prod.snd Prod.snd)) (Sum.elim a Prod.snd)
      (reduced_matrix_construction (C := C) b t) := by
  classical
  refine rpow_mul_bound r (of fun x y => match x, y with
      | .inl (.inr k, e), .inl l => if l = k ∧ e = b k then -1 else 0
      | .inl (.inr k, e), .inr (.inr (l, f)) => if l = k ∧ e = b k ∧ f = e then 1 else 0
      | .inr (k, e), .inr (.inr (l, f)) => if l = k ∧ f = e then 1 else 0
      | _, _ => 0)
    (of fun x y => match x, y with
      | .inl i, (.inl j, c) => if i = j ∧ c = a j then 1 else 0
      | .inr (k, d), (.inl j, c) => if d = c ∧ c = a j then t k j else 0
      | .inr (k, d), (.inr l, c) => if k = l ∧ d = c then 1 else 0
      | _, _ => 0) ?_ ?_ ?_
  · rintro (⟨_ | k, e⟩ | ⟨k, e⟩) (l | ⟨l, f⟩ | ⟨l, f⟩) h <;> simp_all
  · rintro (i | ⟨k, d⟩) ⟨_ | _, c⟩ h <;> simp_all
  · ext (⟨_ | k, e⟩ | ⟨k, e⟩) ⟨j | l, c⟩ <;>
      simp [joint_multiplicity, reduced_matrix_construction, lipschitz_extension, combine_cases_map, indicator_embedding, constant_one_embedding, mul_apply, Fintype.sum_sum_type,
        Fintype.sum_prod_type, ite_and, one_apply] <;> grind

theorem norm_inequality_lower_bound : r.N (Sum.elim b (Sum.elim Prod.snd Prod.snd)) (Sum.elim a Prod.snd)
      (reduced_matrix_construction (C := C) b t) ≤
    r.N (Sum.elim Prod.snd Prod.snd) Prod.snd (joint_multiplicity a b t) := by
  classical
  refine rpow_mul_bound r (of fun x y => match x, y with
      | .inl k, .inr (l, e) => if l = k ∧ e = b k then 1 else 0
      | .inl k, .inl (.inr l, e) => if l = k ∧ e = b k then -1 else 0
      | .inr (.inl (k, e)), .inr (l, f) => if l = k ∧ f = e ∧ e = b k then 1 else 0
      | .inr (.inr (k, e)), .inr (l, f) => if l = k ∧ f = e then 1 else 0
      | _, _ => 0)
    (of fun x y => match x, y with
      | (.inl j, c), .inl i => if j = i ∧ c = a i then 1 else 0
      | (.inr k, c), .inl i => if c = a i then -t k i else 0
      | (.inr l, d), .inr (k, c) => if l = k ∧ d = c then 1 else 0
      | _, _ => 0) ?_ ?_ ?_
  · rintro (k | ⟨k, e⟩ | ⟨k, e⟩) (⟨_ | l, f⟩ | ⟨l, f⟩) h <;> simp_all
  · rintro ⟨_ | _, c⟩ (i | ⟨k, d⟩) h <;> simp_all
  · ext (k | ⟨k, e⟩ | ⟨k, e⟩) (i | ⟨l, c⟩) <;>
      simp [joint_multiplicity, reduced_matrix_construction, lipschitz_extension, combine_cases_map, indicator_embedding, constant_one_embedding, mul_apply, Fintype.sum_sum_type,
        Fintype.sum_prod_type, ite_and, one_apply] <;> grind

theorem norm_decomposition_identity : edge_length r (Sum.elim (indicator_embedding R ∘ a) (constant_one_embedding C ∘ b)) (fromCols t 1) =
    r.N b a t + edge_length r (constant_one_embedding C ∘ b) (1 : Matrix κ κ ℚ) := by
  have e : int_valuation r (Sum.elim (indicator_embedding R ∘ a) (constant_one_embedding C ∘ b)) (fromCols t 1) =
      r.N b a t + int_valuation r (constant_one_embedding C ∘ b) 1 :=
    ((norm_inequality_upper_bound r a b t).antisymm (norm_inequality_lower_bound r a b t)).trans
      (r.block b _ a _ t _ 0).1
  rw [edge_length, edge_length, e, sum_elim_additive, composed_map_is_zero, zero_add, add_tsub_assoc_of_le (rank_le_matrix_transform r _ _)]
end split

theorem nonempty_solution_set_valuation_matrix_order : Nonempty (relation_data_indexed_norm_entropy_fiber r) := by
  classical
  obtain ⟨M, U, hU, -, hM⟩ := (valuation_instance_valuation_matrix_order r).exists_faithful_embedding
  have sup_only_eq_rN {ι κ : Type} [Fintype ι] [Fintype κ] (τ : ι → valuation_matrix_data C R) (q : Matrix κ ι ℚ) :
      finite_strict_complete_distance.is_pow_of_succ (pi_indexed_submodule q (U ∘ τ)) = edge_length r τ q := by
    rw [pi_indexed_submodule, Finset.sup_univ_eq_iSup]
    exact hM τ q
  refine ⟨⟨M.tostrict_complete_distance, U ∘ indicator_embedding R, U ∘ constant_one_embedding C, hU.comp monotone_embedding_R_into_C, hU.comp monotone_embedding_C_into_R,
    fun a b p q => ?_⟩⟩
  simp only [Function.comp_assoc]
  have e : ∀ K : _ → M.Sub Unit, diagonal_product p K = (pi_indexed_submodule 1 K).preimage_2 p := fun K => by
    rw [identity_span_eq, mul_eq_span_mul, Matrix.one_mul]
  rw [e, ← distance_structure_entropy_decomposition_determinant.rel_map_commutation, map_span_mul, ← distance_structure_entropy_decomposition_determinant.rel_sup_right_eq_submodule_relation_properties,
    ← ENNReal.toReal_eq_toReal_iff' (finite_strict_complete_distance.rel_C_L_finite _ _) ENNReal.coe_ne_top, ENNReal.coe_toReal,
    finite_strict_complete_distance.rel_toReal_eq_rank_diff le_sup_right, ← span_fromCols_sup, ← Sum.comp_elim, sup_only_eq_rN, sup_only_eq_rN,
    norm_decomposition_identity]
  simp

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.valuation_matrix_order
