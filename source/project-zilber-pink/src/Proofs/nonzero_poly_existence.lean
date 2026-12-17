module
public import Proofs.derivative_constraint_submodule
public import Auxiliary.finsupp_weight_embedding
public import Auxiliary.adjusted_weight_filtration
import Proofs.witt_frobenius_poly

@[expose] public section

noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions
open MvPolynomial

theorem existence_witt_vector_property : ∃ s₀ : ℕ, ∀ l : ℕ, ∃ m : ℕ,
    ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [Infinite K] [CharP K p] (r T : ℕ),
      r < p → (m + 1) * (m + 2) ≤ T → ∃ P, P ≠ 0 ∧ P ∈ expressible_by_small_circuit p K m r l T s₀ := by
  obtain ⟨c, hc⟩ := valuation_weight_filtration.existence_witt_vector_property 2 3
  refine ⟨c + 2, fun l => (hc l).imp fun m hm p _ K _ _ _ r T hr hT => ?_⟩
  have pm_intertwining : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  obtain ⟨P, hP⟩ :=
    hm p (T * p ^ m) (Nat.mul_le_mul_right _ hT) K (matrix_witt_frobenius_action.matrix_family_A (WittVector p K))
  obtain ⟨Q, rfl⟩ := matrix_witt_frobenius_action.exists_rename_eq_of_supported hP.supp
  refine ⟨Q, fun h0 => hP.ne (by simp [h0]), membership_two_variable_characterization.2 ⟨fun i => mem_closed_sublevel_iff.2 fun a ha => ?_,
    fun v e he positive_definite_lattice_reduction_holds => membership_derivative_characterization.2 fun I a ha => ?_⟩⟩
  ·
    have bound_monotone_exponent := hP.up 0 i
    rw [show matrix_witt_frobenius_action.matrix_family_A (WittVector p K) 0 = 1 from rfl, valuation_weight_filtration.gl_rep_one, valuation_weight_filtration.ev_of_teichmuller] at bound_monotone_exponent
    have hinj : Function.Injective fun w : tree_node_tree_pullback_submodule (const_fin_fun 2 (m + 1)) => w.1 := Subtype.val_injective
    have hw := (Nat.cast_le (α := ℝ)).2
      (bound_monotone_exponent _ (by rw [support_rename_of_injective hinj]; exact Finset.mem_image_of_mem _ ha))
    push_cast at hw
    rw [matrix_witt_frobenius_action.singleton_equals_weight_over_p_pow, div_le_iff₀ pm_intertwining]
    push_cast
    nlinarith [mul_nonneg (Nat.cast_nonneg T) pm_intertwining.le]
  ·
    have hx := matrix_witt_frobenius_action.support_bound_with_witt_data hP v (Nat.not_dvd_of_pos_of_lt he (positive_definite_lattice_reduction_holds.trans_lt hr)) I ha
    have hx' := (Nat.cast_le (α := ℝ)).2 (tsub_le_iff_right.1 (tsub_le_iff_right.1 hx))
    push_cast at hx'
    have hc0 : (0 : ℝ) ≤ T * (p : ℝ) ^ m * (c * (e - 1)) :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg T) pm_intertwining.le)
        (mul_nonneg (Nat.cast_nonneg c) (sub_nonneg.2 (Nat.one_le_cast.2 he)))
    have hwt : ((e : ℝ) + m + 1) * ((matrix_witt_frobenius_action.wt p I : ℝ) / (p : ℝ) ^ m) * (p : ℝ) ^ m =
        ((e : ℝ) + m + 1) * (matrix_witt_frobenius_action.wt p I : ℝ) := by field_simp
    rw [Set.mem_ofPred_eq, matrix_witt_frobenius_action.valuation_of_monomial, le_div_iff₀ pm_intertwining]
    push_cast
    nlinarith

end entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions
