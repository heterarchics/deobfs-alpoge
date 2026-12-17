module
public import Proofs.solution_construction_preservation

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
def filtration_matroid (v : Matrix ρ κ ℤ) (l : κ → labeled_element Q) : zeta_measure_structure N ρ κ := ⟨v, fun i => (l i).x, fun i => (l i).β⟩

open Classical in
def objective_function (f : functional_on_states_type N) (φ : ℝ) {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (l : κ → labeled_element Q) : ℝ :=
  f ((filtration_matroid v l).shift_join φ) + Fintype.card ρ * φ

variable [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ']
theorem eval_shifted_matrix_function [DecidableEq ρ] (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → labeled_element Q) :
    objective_function f φ v l = f ((filtration_matroid v l).shift_join φ) + Fintype.card ρ * φ := by
  unfold objective_function; congr!

variable (hz : Q path_x.zero_2) (h : entropy_admissibility Q f)
include hz
omit [Fintype ρ] [Fintype κ] in
theorem solution_satisfies_property [DecidableEq ρ] (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → labeled_element Q) : ((filtration_matroid v l).shift_join φ).is_basis_x Q :=
  zeta_measure_structure.solution_satisfies_property hz (fun i => (l i).mem) φ
include h

theorem eval_zero_matrix_negated [DecidableEq ρ] (φ : ℝ) :
    f (zeta_measure_structure.pi_conjugates_u (fun _ : ρ => path_x.zero_2) fun _ => -φ) = -(Fintype.card ρ * φ) := by
  rw [h.diag _ _ fun _ => hz]; simp

theorem eval_empty_index_matrix (φ : ℝ) [IsEmpty κ] (v : Matrix ρ κ ℤ) (l : κ → labeled_element Q) : objective_function f φ v l = 0 := by
  classical
  rw [eval_shifted_matrix_function, ← h.equality_under_bijection (solution_satisfies_property hz φ v l) (zeta_measure_structure.indexed_family_preserves_Q (fun _ => hz) fun _ : ρ => -φ)
    (Equiv.refl ρ) (Equiv.emptySum κ ρ).symm (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl),
    eval_zero_matrix_negated hz h]
  ring

theorem rank_additive_in_parameter {φ φ' : ℝ} (hφ : φ ≤ φ') [DecidableEq ρ] (v : Matrix ρ κ ℤ) (l : κ → labeled_element Q) :
    objective_function f φ' (fromCols v (1 : Matrix ρ ρ ℤ)) (Sum.elim l fun _ => shift_label (-φ) ⟨path_x.zero_2, hz, 0⟩) =
      objective_function f φ v l + Fintype.card ρ * (φ' - φ) := by
  have hs := solution_satisfies_property hz φ v l
  have hs' := solution_satisfies_property hz φ' (fromCols v (1 : Matrix ρ ρ ℤ))
    (Sum.elim l fun _ => shift_label (-φ) ⟨path_x.zero_2, hz, 0⟩)
  have h₁ := h.domination_inequality_under_embedding hs' hs (Equiv.refl ρ) Sum.inl (fun _ i => by rcases i with i | i <;> rfl)
    (fun i => by rcases i with i | i <;> rfl)
    (fun i => by rcases i with i | i <;> simp [zeta_measure_structure.shift_join, filtration_matroid, shift_label])
  have h₂ := h.domination_inequality_under_embedding hs hs' (Equiv.refl ρ) (Sum.elim id Sum.inr)
    (fun _ i => by rcases i with (i | i) | i <;> rfl)
    (fun i => by rcases i with (i | i) | i <;> rfl)
    (fun i => by rcases i with (i | i) | i <;> simp [zeta_measure_structure.shift_join, filtration_matroid, shift_label, hφ])
  rw [eval_shifted_matrix_function, eval_shifted_matrix_function, le_antisymm h₂ h₁]; ring

theorem eval_label_shift_invariance (φ ϑ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → labeled_element Q) :
    objective_function f (φ - ϑ) v (fun i => shift_label ϑ (l i)) = objective_function f φ v l := by
  classical
  have e : (filtration_matroid v fun i => shift_label ϑ (l i)).shift_join (φ - ϑ) =
      ((filtration_matroid v l).shift_join φ).replace_coefficients_basis_system_property_preservation fun i => ((filtration_matroid v l).shift_join φ).β i + ϑ := by
    simp only [zeta_measure_structure.shift_join, filtration_matroid, shift_label, zeta_measure_structure.replace_coefficients_basis_system_property_preservation, zeta_measure_structure.mk.injEq, true_and]
    funext i
    rcases i with i | i <;> simp
    ring
  rw [eval_shifted_matrix_function, eval_shifted_matrix_function, e, h.raise _ ϑ (solution_satisfies_property hz φ v l)]; ring

theorem eval_block_matrix_decomposition [DecidableEq ρ] [DecidableEq ρ'] (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → labeled_element Q)
    (w : Matrix ρ κ' ℤ) (v' : Matrix ρ' κ' ℤ) (l' : κ' → labeled_element Q) :
    (((filtration_matroid v l).shift_join φ).sigma_reindexed_sum (fromCols w 0) ((filtration_matroid v' l').shift_join φ)).is_basis_x Q ∧
    f ((filtration_matroid (fromBlocks v w 0 v') (Sum.elim l l')).shift_join φ) =
      f (((filtration_matroid v l).shift_join φ).sigma_reindexed_sum (fromCols w 0) ((filtration_matroid v' l').shift_join φ)) := by
  have hb : (((filtration_matroid v l).shift_join φ).sigma_reindexed_sum (fromCols w 0) ((filtration_matroid v' l').shift_join φ)).is_basis_x Q :=
    (solution_satisfies_property hz φ v l).sigma_reindexed_sum (solution_satisfies_property hz φ v' l').1
      fun j => ⟨Sum.inr j, fun j' => by simp [zeta_measure_structure.shift_join, one_apply], fun k => by simp⟩
  refine ⟨hb, h.equality_under_bijection hb (solution_satisfies_property hz φ _ _) (Equiv.refl _)
    (Equiv.sumSumSumComm κ κ' ρ ρ') ?_ ?_ ?_⟩
  · rintro (j | j) ((i | i) | i | i) <;> simp [zeta_measure_structure.shift_join, zeta_measure_structure.sigma_reindexed_sum, filtration_matroid, one_apply]
  · rintro ((i | i) | i | i) <;> rfl
  · rintro ((i | i) | i | i) <;> rfl

theorem rank_block_diagonal_additive (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → labeled_element Q) (v' : Matrix ρ' κ' ℤ) (l' : κ' → labeled_element Q) :
    objective_function f φ (fromBlocks v 0 0 v') (Sum.elim l l') = objective_function f φ v l + objective_function f φ v' l' := by
  classical
  have ha := h.add _ _ (solution_satisfies_property hz φ v l) (solution_satisfies_property hz φ v' l')
  rw [zeta_measure_structure.marginalize, ← fromCols_zero] at ha
  rw [eval_shifted_matrix_function, eval_shifted_matrix_function, eval_shifted_matrix_function, (eval_block_matrix_decomposition hz h φ v l 0 v' l').2, ha, Fintype.card_sum]
  push_cast
  ring

theorem eval_block_matrix_superadditivity (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → labeled_element Q) (w : Matrix ρ κ' ℤ) (v' : Matrix ρ' κ' ℤ)
    (l' : κ' → labeled_element Q) : objective_function f φ v l + objective_function f φ v' l' ≤ objective_function f φ (fromBlocks v w 0 v') (Sum.elim l l') := by
  classical
  obtain ⟨hb, hw⟩ := eval_block_matrix_decomposition hz h φ v l w v' l'
  have ht := (h.add _ _ (solution_satisfies_property hz φ v l) (solution_satisfies_property hz φ v' l')).symm.trans_le
    (h.partial_unit_update _ (fromCols w 0) _ (solution_satisfies_property hz φ v l) (solution_satisfies_property hz φ v' l') hb)
  rw [eval_shifted_matrix_function, eval_shifted_matrix_function, eval_shifted_matrix_function, hw, Fintype.card_sum]
  push_cast
  linarith

theorem rank_matrix_product_bound (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → labeled_element Q) (q : Matrix κ κ' ℤ) (l' : κ' → labeled_element Q)
    (hq : ∀ i i', q i i' ≠ 0 → l' i' ≤ l i) : objective_function f φ (v * q) l' ≤ objective_function f φ v l := by
  classical
  have := h.mono ((filtration_matroid v l).shift_join φ) ((filtration_matroid (v * q) l').shift_join φ) 1 1 (fromBlocks q 0 0 1)
    (solution_satisfies_property hz φ v l) (solution_satisfies_property hz φ _ _) (one_mul 1) (one_mul 1)
    (by simp [zeta_measure_structure.shift_join, filtration_matroid, fromCols_mul_fromBlocks]) ?_
  · rw [eval_shifted_matrix_function, eval_shifted_matrix_function]; linarith
  rintro (i | i) (i' | i') kernel_nonzero_2
  · obtain ⟨hx, hβ⟩ := hq i i' kernel_nonzero_2; exact ⟨hx.symm, hβ⟩
  · exact (kernel_nonzero_2 rfl).elim
  · exact (kernel_nonzero_2 rfl).elim
  · exact ⟨rfl, le_rfl⟩

theorem eval_left_multiply_inequality (φ : ℝ) (p : Matrix ρ' ρ ℤ) (v : Matrix ρ κ ℤ) (l : κ → labeled_element Q) :
    objective_function f φ (p * v) l ≤ objective_function f φ v l := by
  classical
  have hd := zeta_measure_structure.indexed_family_preserves_Q (Q := Q) (fun _ : ρ' => hz) fun _ => -φ
  have hd₀ := zeta_measure_structure.indexed_family_preserves_Q (Q := Q) (fun _ : ρ => hz) fun _ => -φ
  have hs := solution_satisfies_property hz φ v l
  have hs' := solution_satisfies_property hz φ (p * v) l
  have hb : ((zeta_measure_structure.pi_conjugates_u (fun _ : ρ => path_x.zero_2) fun _ => -φ).sigma_reindexed_sum (fromCols v 0)
      ((filtration_matroid (p * v) l).shift_join φ)).is_basis_x Q :=
    hd₀.sigma_reindexed_sum hs'.1 fun j => ⟨Sum.inr j, fun j' => by simp [zeta_measure_structure.shift_join, one_apply], fun k => by simp⟩
  have h₁ := h.mono _ _ (fromBlocks 1 0 p 1) (fromBlocks 1 0 (-p) 1)
    (fromBlocks (fromRows 0 1) (fromRows (fromCols 1 0) 0) (-p) (fromCols 0 1)) (hs.marginalize hd) hb
    (by simp [fromBlocks_multiply]) (by simp [fromBlocks_multiply]) ?_ ?_
  · have h₂ := h.partial_unit_update _ (fromCols v 0) _ hd₀ hs' hb
    rw [zeta_measure_structure.marginalize] at h₁ h₂
    rw [← zeta_measure_structure.marginalize, h.add _ _ hs hd, eval_zero_matrix_negated hz h] at h₁
    rw [← zeta_measure_structure.marginalize, h.add _ _ hd₀ hs', eval_zero_matrix_negated hz h] at h₂
    rw [eval_shifted_matrix_function, eval_shifted_matrix_function]; linarith
  · simp only [zeta_measure_structure.marginalize, zeta_measure_structure.sigma_reindexed_sum, zeta_measure_structure.shift_join, zeta_measure_structure.pi_conjugates_u, filtration_matroid, fromBlocks_multiply]
    ext (j | j) (j' | j' | j') <;> simp [Matrix.mul_apply, Fintype.sum_sum_type, one_apply]
  · rintro ((k | j) | k) (j' | k' | k') kernel_nonzero_2
    all_goals first | exact ⟨rfl, le_rfl⟩ | exact (kernel_nonzero_2 rfl).elim | skip
    rcases eq_or_ne k k' with rfl | hk
    · exact ⟨rfl, le_rfl⟩
    · simp [one_apply_ne hk] at kernel_nonzero_2

theorem eval_unit_matrix_formula (φ : ℝ) (l : labeled_element Q) :
    objective_function f φ (of fun _ _ : Unit => 1) (fun _ => l) = f (zeta_measure_structure.shifted_pair l.x path_x.zero_2 (-φ - l.β)) - (-φ - l.β) := by
  have e := h.equality_under_bijection (zeta_measure_structure.pair_construction_preserves_Q l.mem hz l.β (-φ))
    (solution_satisfies_property hz φ (of fun _ _ : Unit => 1) fun _ => l) (Equiv.refl Unit)
    Equiv.boolEquivPUnitSumPUnit.symm (fun _ i => by rcases i with ⟨⟩ | ⟨⟩ <;> rfl)
    (fun i => by rcases i with ⟨⟩ | ⟨⟩ <;> rfl) (fun i => by rcases i with ⟨⟩ | ⟨⟩ <;> rfl)
  rw [eval_shifted_matrix_function, e, h.pair_f_value_decomposition l.mem hz]
  simp
  ring
end labeled_element

theorem entropy_admissibility.first_component_bound (h : entropy_admissibility Q f) {x x' : path_x N} (hx : Q x) (hx' : Q x') (ϑ : ℝ) : ϑ ≤ f (zeta_measure_structure.shifted_pair x x' ϑ) := by
  have hp : (zeta_measure_structure.shifted_pair x x' ϑ).is_basis_x Q :=
    ⟨fun b => by cases b <;> simpa [zeta_measure_structure.shifted_pair], fun _ => ⟨true, fun _ => by simp [zeta_measure_structure.shifted_pair]⟩⟩
  have := h.domination_inequality_under_embedding hp (zeta_measure_structure.indexed_family_preserves_Q (fun _ : Unit => hx') fun _ => ϑ) (Equiv.refl Unit)
    (fun _ => true)
    (fun _ _ => by simp [zeta_measure_structure.shifted_pair, zeta_measure_structure.pi_conjugates_u]) (fun _ => by simp [zeta_measure_structure.shifted_pair, zeta_measure_structure.pi_conjugates_u])
    (fun _ => by simp [zeta_measure_structure.shifted_pair, zeta_measure_structure.pi_conjugates_u])
  simpa [h.diag _ _ fun _ => hx'] using this

variable [DecidableEq N]
theorem is_upper_bound_valuation.tendsto_at_bot_zero (hQ : closed_property Q) (h : entropy_axioms_full Q J Δ) (hf : is_upper_bound_valuation Q J f) (l : labeled_element Q) :
    Tendsto (fun φ => labeled_element.objective_function f φ (fun _ _ : Unit => 1) fun _ => l) atBot (𝓝 0) := by
  have hg : Tendsto (fun φ : ℝ => -φ - l.β) atBot atTop := by
    simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right _ (-l.β) tendsto_neg_atBot_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    ((chernoff_tends_to_zero l.x.norm).comp hg) (fun φ => ?_) (fun φ => ?_) <;>
    simp only [Function.comp_apply]
  · exact (sub_nonneg.2 (hf.f_prime_additive.first_component_bound l.mem hQ.zero _)).trans_eq
      (labeled_element.eval_unit_matrix_formula hQ.zero hf.f_prime_additive φ l).symm
  · exact (labeled_element.eval_unit_matrix_formula hQ.zero hf.f_prime_additive φ l).trans_le (is_upper_bound_valuation.J_at_zero_le_dist hQ h hf l.mem _).1

def is_upper_bound_valuation.matrix_function_struct_instance (hQ : closed_property Q) (h : entropy_axioms_full Q J Δ) (hf : is_upper_bound_valuation Q J f) : rank_function_structure_entropy_decomposition_determinant_2 (labeled_element Q) where
  o := ⟨path_x.zero_2, hQ.zero, 0⟩
  sh := labeled_element.shift_label
  shift_is_monotone_lattice_data_construction_3 _ _ _ h := by
    obtain ⟨h₁, h₂⟩ := h
    exact And.intro h₁ (by simp only [labeled_element.shift_label]; linarith)
  shift_subadditive_bounds _ _ _ := ⟨And.intro rfl (add_assoc _ _ _).le, And.intro rfl (add_assoc _ _ _).ge⟩
  projection_zero_index _ := And.intro rfl (add_zero _).le
  nonneg_shift_ge_identity _ h _ := And.intro rfl (le_add_of_nonneg_right h)
  r := labeled_element.objective_function f
  eval_empty_index_matrix φ := labeled_element.eval_empty_index_matrix hQ.zero hf.f_prime_additive φ
  rank_additive_in_parameter _ _ hφ := labeled_element.rank_additive_in_parameter hQ.zero hf.f_prime_additive hφ
  eval_label_shift_invariance φ ϑ := labeled_element.eval_label_shift_invariance hQ.zero hf.f_prime_additive φ ϑ
  rank_block_diagonal_additive φ := labeled_element.rank_block_diagonal_additive hQ.zero hf.f_prime_additive φ
  rank_matrix_product_bound φ := labeled_element.rank_matrix_product_bound hQ.zero hf.f_prime_additive φ
  eval_left_multiply_inequality φ := labeled_element.eval_left_multiply_inequality hQ.zero hf.f_prime_additive φ
  eval_block_matrix_superadditivity φ := labeled_element.eval_block_matrix_superadditivity hQ.zero hf.f_prime_additive φ
  tendsto_at_bot_zero := is_upper_bound_valuation.tendsto_at_bot_zero hQ h hf

end entropy_decomposition_determinant
