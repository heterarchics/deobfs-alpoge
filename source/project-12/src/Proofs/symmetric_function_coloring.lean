module

public import Proofs.tensor_balance_index

@[expose] public section

open Finset

namespace entropy_decomposition_determinant

namespace weierstrass_curve_lattice_embedding.polynomial_data_structure
variable {k : ℕ} {Q : Type} (L : Fin 3 → (augmented_label → Q) → ℚ)

def product_eval (w : Fin k → Fin 3) (z : augmented_label → Fin k → Q) : ℚ := ∏ i, L (w i) fun l => z l i

theorem symmetric_function_decomposition_coloring_fiber_product_expansion (τ : Fin 3 → ℕ) :
    conv_finset_prod_bound L k τ = ∑ w : Fin k → Fin 3, if ∀ c, #{i | w i = c} = τ c then product_eval L w else 0 := by
  funext z
  rw [Finset.sum_apply]
  refine sum_congr rfl fun w _ => ?_
  split_ifs <;> rfl

theorem power_sum_expansion [DecidableEq Q] (h : L 0 + L 1 + L 2 = tensor_balance_indicator Q) :
    tensor_balance_indicator (Fin k → Q) = ∑ w : Fin k → Fin 3, product_eval L w := by
  funext z
  have hsum : ∀ y, ∑ c, L c y = tensor_balance_indicator Q y := fun y => by rw [Fin.sum_univ_three, ← h]; rfl
  simp only [Finset.sum_apply, product_eval]
  rw [← Fintype.prod_sum fun (i : Fin k) c => L c fun l => z l i]
  simp only [hsum, tensor_balance_indicator, Fintype.prod_boole]
  congr 1
  exact propext ⟨fun H i d => congrFun (H d) i, fun H d => funext fun i => H i d⟩

theorem abs_sum_product_bound [Fintype Q] (w : Fin k → Fin 3) :
    ∑ z, |(product_eval L w z : ℝ)| = ∏ i, ∑ z, |(L (w i) z : ℝ)| := by
  rw [Fintype.prod_sum fun i z => |(L (w i) z : ℝ)|]
  refine Fintype.sum_equiv (Equiv.piComm _) _ _ fun z => ?_
  rw [product_eval, Rat.cast_prod, abs_prod]
  rfl

def initial_zero_segment (w : Fin k → Fin 3) (M : Finset (Fin k)) : Prop :=
  (∀ i ∈ M, w i = 0) ∧ ∀ i ∉ M, w i = 0 → ∀ i' ∈ M, i' < i

theorem exists_initial_zero_segment (w : Fin k → Fin 3) {μ : ℕ} (hμ : μ ≤ #{i | w i = 0}) : ∃ M, #M = μ ∧ initial_zero_segment w M := by
  induction μ with
  | zero => exact ⟨∅, rfl, by simp [initial_zero_segment]⟩
  | succ μ ih =>
    obtain ⟨M, hM, h0, hlt⟩ := ih (by omega)
    have kernel_nonzero_3 : (({i | w i = 0} : Finset (Fin k)) \ M).Nonempty := sdiff_nonempty_of_card_lt_card (by omega)
    obtain ⟨a, ha, exists_orthogonal_nilpotent_element⟩ := exists_min_image _ id kernel_nonzero_3
    simp only [mem_sdiff, mem_filter, mem_univ, true_and, id, and_imp] at ha exists_orthogonal_nilpotent_element
    refine ⟨insert a M, by rw [card_insert_of_notMem ha.2, hM], forall_mem_insert .. |>.2 ⟨ha.1, h0⟩, ?_⟩
    intro i hi hw
    rw [mem_insert, not_or] at hi
    exact forall_mem_insert .. |>.2 ⟨lt_of_le_of_ne (exists_orthogonal_nilpotent_element i hw hi.2) (Ne.symm hi.1), hlt i hi.2 hw⟩

theorem initial_zero_segment.unique_2 {w : Fin k → Fin 3} {M M' : Finset (Fin k)} (h : initial_zero_segment w M) (h' : initial_zero_segment w M')
    (hc : #M = #M') : M = M' := by
  by_contra kernel_nonzero_3
  obtain ⟨a, ha, ha'⟩ := not_subset.1 fun hs : M ⊆ M' => kernel_nonzero_3 (eq_of_subset_of_card_le hs hc.ge)
  obtain ⟨b, hb, hb'⟩ := not_subset.1 fun hs : M' ⊆ M => kernel_nonzero_3 (eq_of_subset_of_card_le hs hc.le).symm
  exact lt_asymm (h'.2 a ha' (h.1 a ha) b hb) (h.2 b hb' (h'.1 b hb) a ha)

theorem symmetric_function_partial_sum (τ : Fin 3 → ℕ) {μ : ℕ} (hμ : μ ≤ τ 0) (z) :
    conv_finset_prod_bound L k τ z = ∑ M ∈ powersetCard μ univ, (∏ i ∈ M, L 0 fun l => z l i) * lower_step_map L k τ M z := by
  simp only [lower_step_map, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun w _ => ?_
  split_ifs with hw
  · obtain ⟨M, hM, hf⟩ := exists_initial_zero_segment w (hμ.trans_eq (hw 0).symm)
    rw [sum_eq_single_of_mem M (mem_powersetCard_univ.2 hM), ite_eq_left ⟨hw, hf⟩, ← prod_mul_prod_compl M]
    · exact congrArg (· * _) (prod_congr rfl fun i hi => by rw [hf.1 i hi])
    · intro M' hM' kernel_nonzero_3
      rw [ite_eq_right fun H => kernel_nonzero_3 (initial_zero_segment.unique_2 H.2 hf ((mem_powersetCard_univ.1 hM').trans hM.symm)),
        mul_zero]
  · exact (sum_eq_zero fun M _ => by rw [ite_eq_right fun H => hw H.1, mul_zero]).symm

theorem agreement_off_support_implies_equal (τ : Fin 3 → ℕ) (M : Finset (Fin k)) {z z' : augmented_label → Fin k → Q}
    (h : ∀ l, ∀ i ∉ M, z l i = z' l i) : lower_step_map L k τ M z = lower_step_map L k τ M z' := by
  refine sum_congr rfl fun w _ => if_congr Iff.rfl (prod_congr rfl fun i hi => ?_) rfl
  rw [funext fun l => h l i (mem_compl.1 hi)]

end weierstrass_curve_lattice_embedding.polynomial_data_structure

end entropy_decomposition_determinant
