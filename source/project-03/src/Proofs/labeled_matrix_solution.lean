module

public import Proofs.solution_extension_preservation

@[expose] public section

open Filter Topology Matrix
open scoped BigOperators
noncomputable section
namespace entropy_decomposition_determinant

variable {N : Type} [class_with_size_at_least_two N] {Q : path_x N → Prop} {J f : functional_on_states_type N} {Δ : ℕ → functional_on_states_type N} {ρ κ ρ' κ' : Type}

structure labeled_element (Q : path_x N → Prop) where
  x : path_x N
  mem : Q x
  β : ℝ

namespace labeled_element
instance : Preorder (labeled_element Q) where
  le l l' := l.x = l'.x ∧ l.β ≤ l'.β
  le_refl _ := ⟨rfl, le_rfl⟩
  le_trans _ _ _ h h' := ⟨h.1.trans h'.1, h.2.trans h'.2⟩
def shift_label (ϑ : ℝ) (l : labeled_element Q) : labeled_element Q := ⟨l.x, l.mem, l.β + ϑ⟩
def filtration_matroid (v : Matrix ρ κ ℤ) (l : κ → labeled_element Q) : zeta_function_structure N ρ κ := ⟨v, fun i => (l i).x, fun i => (l i).β⟩

open Classical in
def objective_function (f : functional_on_states_type N) (φ : ℝ) {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (l : κ → labeled_element Q) : ℝ :=
  f ((filtration_matroid v l).shift_join φ) + Fintype.card ρ * φ

variable [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ']
theorem objective_function_unfold [DecidableEq ρ] (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → labeled_element Q) :
    objective_function f φ v l = f ((filtration_matroid v l).shift_join φ) + Fintype.card ρ * φ := by
  unfold objective_function
  congr!

variable (hz : Q path_x.zero_2) (h : entropy_admissibility Q f)
include hz
omit [Fintype ρ] [Fintype κ] in
theorem solution_satisfies_property [DecidableEq ρ] (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → labeled_element Q) : ((filtration_matroid v l).shift_join φ).valid_basis_conditions Q :=
  zeta_function_structure.solution_satisfies_property hz (fun i => (l i).mem) φ
include h

theorem constant_matrix_sum_equals_neg_card_phi [DecidableEq ρ] (φ : ℝ) :
    f (zeta_function_structure.const_map_witt_vector_valuation_filtration_2 (fun _ : ρ => path_x.zero_2) fun _ => -φ) = -(Fintype.card ρ * φ) := by
  simp [h.diag _ _ fun _ => hz]

theorem empty_index_sum_is_zero (φ : ℝ) [IsEmpty κ] (v : Matrix ρ κ ℤ) (l : κ → labeled_element Q) : objective_function f φ v l = 0 := by
  classical
  have hd : (zeta_function_structure.const_map_witt_vector_valuation_filtration_2 (fun _ : ρ => path_x.zero_2) fun _ => -φ).valid_basis_conditions Q := zeta_function_structure.satisfies_of_family (fun _ => hz) _
  rw [objective_function_unfold, ← h.reindexing_equality_f (solution_satisfies_property hz φ v l) hd (.refl _)
    (Equiv.emptySum κ ρ).symm (fun _ _ => rfl) (fun _ => rfl) fun _ => rfl, constant_matrix_sum_equals_neg_card_phi hz h, neg_add_cancel]

theorem rank_column_extension_formula {φ φ' : ℝ} (hφ : φ ≤ φ') [DecidableEq ρ] (v : Matrix ρ κ ℤ) (l : κ → labeled_element Q) :
    objective_function f φ' (fromCols v (1 : Matrix ρ ρ ℤ)) (Sum.elim l fun _ => shift_label (-φ) ⟨path_x.zero_2, hz, 0⟩) =
      objective_function f φ v l + Fintype.card ρ * (φ' - φ) := by
  rw [objective_function_unfold, objective_function_unfold, le_antisymm
    (h.reindexing_inequality_f (solution_satisfies_property hz φ v l) (solution_satisfies_property hz φ' _ _) (.refl _) (Sum.elim id .inr) ?_ ?_ ?_)
    (h.reindexing_inequality_f (solution_satisfies_property hz φ' _ _) (solution_satisfies_property hz φ v l) (.refl _) .inl ?_ ?_ ?_)]
  · ring
  · rintro j ((i | i) | i) <;> rfl
  · rintro ((i | i) | i) <;> rfl
  · rintro ((i | i) | i) <;> simp [zeta_function_structure.shift_join, filtration_matroid, shift_label, hφ]
  · rintro j (i | i) <;> rfl
  · rintro (i | i) <;> rfl
  · rintro (i | i) <;> simp [zeta_function_structure.shift_join, filtration_matroid, shift_label]

theorem shift_labels_preserves_sum (φ ϑ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → labeled_element Q) :
    objective_function f (φ - ϑ) v (fun i => shift_label ϑ (l i)) = objective_function f φ v l := by
  classical
  have e : (filtration_matroid v fun i => shift_label ϑ (l i)).shift_join (φ - ϑ) =
      ((filtration_matroid v l).shift_join φ).replace_coefficients_basis_system_property_preservation fun i => ((filtration_matroid v l).shift_join φ).β i + ϑ := by
    simp only [zeta_function_structure.shift_join, zeta_function_structure.replace_coefficients_basis_system_property_preservation, filtration_matroid, shift_label]
    congr 1
    funext i
    rcases i with i | i
    · rfl
    · simp [neg_add_eq_sub]
  rw [objective_function_unfold, objective_function_unfold, e, h.raise _ _ (solution_satisfies_property hz φ v l)]
  ring

theorem block_matrix_sum_decomposes [DecidableEq ρ] [DecidableEq ρ'] (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → labeled_element Q)
    (w : Matrix ρ κ' ℤ) (v' : Matrix ρ' κ' ℤ) (l' : κ' → labeled_element Q) :
    (((filtration_matroid v l).shift_join φ).transport_object (fromCols w 0) ((filtration_matroid v' l').shift_join φ)).valid_basis_conditions Q ∧
    f ((filtration_matroid (fromBlocks v w 0 v') (Sum.elim l l')).shift_join φ) =
      f (((filtration_matroid v l).shift_join φ).transport_object (fromCols w 0) ((filtration_matroid v' l').shift_join φ)) := by
  have hb : (((filtration_matroid v l).shift_join φ).transport_object (fromCols w 0) ((filtration_matroid v' l').shift_join φ)).valid_basis_conditions Q :=
    (solution_satisfies_property hz φ v l).transport_object (solution_satisfies_property hz φ v' l').1 fun j =>
      ⟨.inr j, fun j' => by simp [zeta_function_structure.shift_join, one_apply], fun _ => rfl⟩
  refine ⟨hb, h.reindexing_equality_f hb (solution_satisfies_property hz φ _ _) (.refl _) (Equiv.sumSumSumComm _ _ _ _) ?_ ?_ ?_⟩
  · rintro (j | j) ((i | i) | (i | i)) <;> simp [zeta_function_structure.shift_join, zeta_function_structure.transport_object, filtration_matroid, one_apply]
  · rintro ((i | i) | (i | i)) <;> rfl
  · rintro ((i | i) | (i | i)) <;> rfl

theorem block_diagonal_sum_additive (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → labeled_element Q) (v' : Matrix ρ' κ' ℤ) (l' : κ' → labeled_element Q) :
    objective_function f φ (fromBlocks v 0 0 v') (Sum.elim l l') = objective_function f φ v l + objective_function f φ v' l' := by
  classical
  have e := h.add _ _ (solution_satisfies_property hz φ v l) (solution_satisfies_property hz φ v' l')
  rw [objective_function_unfold, objective_function_unfold, objective_function_unfold, (block_matrix_sum_decomposes hz h φ v l 0 v' l').2, fromCols_zero, ← zeta_function_structure.finsum_x, e]
  simp only [Fintype.card_sum, Nat.cast_add]
  ring

theorem block_matrix_sum_geq_blocks (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → labeled_element Q) (w : Matrix ρ κ' ℤ) (v' : Matrix ρ' κ' ℤ)
    (l' : κ' → labeled_element Q) : objective_function f φ v l + objective_function f φ v' l' ≤ objective_function f φ (fromBlocks v w 0 v') (Sum.elim l l') := by
  classical
  obtain ⟨hb, e⟩ := block_matrix_sum_decomposes hz h φ v l w v' l'
  have := h.triangular_map _ _ _ (solution_satisfies_property hz φ v l) (solution_satisfies_property hz φ v' l') hb
  rw [h.add _ _ (solution_satisfies_property hz φ v l) (solution_satisfies_property hz φ v' l')] at this
  rw [objective_function_unfold, objective_function_unfold, objective_function_unfold, e, Fintype.card_sum, Nat.cast_add]
  linarith

theorem rank_matrix_product_inequality (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → labeled_element Q) (q : Matrix κ κ' ℤ) (l' : κ' → labeled_element Q)
    (hq : ∀ i i', q i i' ≠ 0 → l' i' ≤ l i) : objective_function f φ (v * q) l' ≤ objective_function f φ v l := by
  classical
  rw [objective_function_unfold, objective_function_unfold, add_le_add_iff_right]
  refine h.mono _ _ 1 1 (fromBlocks q 0 0 1) (solution_satisfies_property hz φ v l) (solution_satisfies_property hz φ _ l') (by simp) (by simp) ?_ ?_
  · simp [zeta_function_structure.shift_join, filtration_matroid, fromCols_mul_fromBlocks]
  · rintro (i | i) (i' | i') hi
    · exact ⟨(hq i i' hi).1.symm, (hq i i' hi).2⟩
    · exact (hi rfl).elim
    · exact (hi rfl).elim
    · exact ⟨rfl, le_rfl⟩

theorem left_multiply_sum_leq_original (φ : ℝ) (p : Matrix ρ' ρ ℤ) (v : Matrix ρ κ ℤ) (l : κ → labeled_element Q) :
    objective_function f φ (p * v) l ≤ objective_function f φ v l := by
  classical
  have hd : (zeta_function_structure.const_map_witt_vector_valuation_filtration_2 (fun _ : ρ => path_x.zero_2) fun _ => -φ).valid_basis_conditions Q := zeta_function_structure.satisfies_of_family (fun _ => hz) _
  have hd' : (zeta_function_structure.const_map_witt_vector_valuation_filtration_2 (fun _ : ρ' => path_x.zero_2) fun _ => -φ).valid_basis_conditions Q := zeta_function_structure.satisfies_of_family (fun _ => hz) _
  have hb := hd.transport_object (u := fromCols v 0) (solution_satisfies_property hz φ (p * v) l).1 fun j =>
    ⟨.inr j, fun j' => by simp [zeta_function_structure.shift_join, one_apply], fun _ => rfl⟩
  have h₁ := h.triangular_map _ _ _ hd (solution_satisfies_property hz φ (p * v) l) hb
  have h₂ := h.mono _ _ (fromBlocks 1 0 p 1) (fromBlocks 1 0 (-p) 1)
    (fromBlocks (fromRows 0 1) (fromBlocks 1 0 0 0) (-p) (fromCols 0 1)) ((solution_satisfies_property hz φ v l).finsum_x hd') hb
    (by simp [fromBlocks_multiply]) (by simp [fromBlocks_multiply])
    (by
      simp only [zeta_function_structure.transport_object, zeta_function_structure.finsum_x, zeta_function_structure.const_map_witt_vector_valuation_filtration_2, zeta_function_structure.shift_join, filtration_matroid, fromBlocks_multiply, mul_fromCols, Matrix.one_mul,
        Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, fromCols_mul_fromBlocks,
        fromCols_mul_fromRows]
      ext (j | j) (i | i | i) <;> simp)
    (by rintro ((i | i) | i) (i' | i' | i') <;>
      simp +contextual [zeta_function_structure.transport_object, zeta_function_structure.finsum_x, zeta_function_structure.const_map_witt_vector_valuation_filtration_2, zeta_function_structure.shift_join, filtration_matroid, one_apply])
  rw [h.add _ _ hd (solution_satisfies_property hz φ _ l), constant_matrix_sum_equals_neg_card_phi hz h] at h₁
  rw [h.add _ _ (solution_satisfies_property hz φ v l) hd', constant_matrix_sum_equals_neg_card_phi hz h] at h₂
  rw [objective_function_unfold, objective_function_unfold]
  linarith

theorem unit_matrix_sum_formula (φ : ℝ) (l : labeled_element Q) :
    objective_function f φ (of fun _ _ : Unit => 1) (fun _ => l) = f (zeta_function_structure.computable_pair_computable_function_closure_5_2 l.x path_x.zero_2 (-φ - l.β)) - (-φ - l.β) := by
  rw [objective_function_unfold, ← h.reindexing_equality_f (solution_satisfies_property hz φ _ fun _ => l) (zeta_function_structure.pair_preserves_property_Q_basis_system_property_preservation l.mem hz l.β (-φ)) (.refl _)
    Equiv.boolEquivPUnitSumPUnit, h.pair_function_decomposition_shift l.mem hz]
  · simp; ring
  · rintro _ (_ | _) <;> rfl
  · rintro (_ | _) <;> rfl
  · rintro (_ | _) <;> rfl
end labeled_element

theorem entropy_admissibility.shifted_pair_fst_bound (h : entropy_admissibility Q f) {x x' : path_x N} (hx : Q x) (hx' : Q x') (ϑ : ℝ) : ϑ ≤ f (zeta_function_structure.computable_pair_computable_function_closure_5_2 x x' ϑ) := by
  have e := h.diag (fun _ : Unit => x') (fun _ => ϑ) fun _ => hx'
  rw [Fintype.sum_unique] at e
  exact e.ge.trans (h.reindexing_inequality_f (zeta_function_structure.pair_preserves_property_Q_basis_system_property_preservation hx hx' 0 ϑ) (zeta_function_structure.satisfies_of_family (fun _ => hx') _) (.refl _)
    (fun _ => true) (fun _ _ => rfl) (fun _ => rfl) fun _ => le_rfl)

variable [DecidableEq N]
theorem is_upper_bound_valuation.rank_tends_to_zero_at_bot (hQ : closed_property Q) (h : entropy_axioms_full Q J Δ) (hf : is_upper_bound_valuation Q J f) (l : labeled_element Q) :
    Tendsto (fun φ => labeled_element.objective_function f φ (fun _ _ : Unit => 1) fun _ => l) atBot (𝓝 0) := by
  refine Tendsto.congr (fun φ => (labeled_element.unit_matrix_sum_formula hQ.zero hf.f_is_additive φ l).symm) ?_
  refine squeeze_zero (fun φ => sub_nonneg.2 (hf.f_is_additive.shifted_pair_fst_bound l.mem hQ.zero _))
    (fun φ => (hf.pairing_bound_from_hypothesis hQ h l.mem _).1) ((tail_bound_tends_to_zero _).comp ?_)
  exact tendsto_atTop_add_const_right _ _ tendsto_neg_atBot_atTop

def is_upper_bound_valuation.construct_weighted_sum_instance (hQ : closed_property Q) (h : entropy_axioms_full Q J Δ) (hf : is_upper_bound_valuation Q J f) : rank_function_structure_entropy_decomposition_determinant_2 (labeled_element Q) where
  o := ⟨path_x.zero_2, hQ.zero, 0⟩
  sh := labeled_element.shift_label
  shift_is_monotone_lattice_data_construction_2 _ _ _ h := ⟨h.1, add_le_add_left h.2 _⟩
  shift_additive_bounds _ _ _ := ⟨⟨rfl, (add_assoc _ _ _).le⟩, rfl, (add_assoc _ _ _).ge⟩
  zero_shift_leq_id _ := ⟨rfl, (add_zero _).le⟩
  nonneg_shift_geq_id _ h _ := ⟨rfl, le_add_of_nonneg_right h⟩
  r := labeled_element.objective_function f
  empty_index_sum_is_zero φ := labeled_element.empty_index_sum_is_zero hQ.zero hf.f_is_additive φ
  rank_column_extension_formula _ _ hφ := labeled_element.rank_column_extension_formula hQ.zero hf.f_is_additive hφ
  shift_labels_preserves_sum φ ϑ := labeled_element.shift_labels_preserves_sum hQ.zero hf.f_is_additive φ ϑ
  block_diagonal_sum_additive φ := labeled_element.block_diagonal_sum_additive hQ.zero hf.f_is_additive φ
  rank_matrix_product_inequality φ := labeled_element.rank_matrix_product_inequality hQ.zero hf.f_is_additive φ
  left_multiply_sum_leq_original φ := labeled_element.left_multiply_sum_leq_original hQ.zero hf.f_is_additive φ
  block_matrix_sum_geq_blocks φ := labeled_element.block_matrix_sum_geq_blocks hQ.zero hf.f_is_additive φ
  rank_tends_to_zero_at_bot := hf.rank_tends_to_zero_at_bot hQ h

end entropy_decomposition_determinant
