module
public import Proofs.mod_p_galois_torsion

@[expose] public section

namespace valuation_height_bounds_4.main_result_and_hypothesis_chain

open Module Matrix

namespace matrix_column_space

variable {n : Type} [Fintype n]

noncomputable def matrix_range_as_submodule (M : Matrix n n ℂ) : Submodule ℂ (EuclideanSpace ℂ n) :=
  (LinearMap.range M.mulVecLin).map (WithLp.linearEquiv 2 ℂ (n → ℂ)).symm.toLinearMap

theorem finrank_column_space_equals_rank (M : Matrix n n ℂ) : finrank ℂ (matrix_range_as_submodule M) = M.rank :=
  LinearEquiv.finrank_map_eq _ _

theorem col_in_column_space [DecidableEq n] (M : Matrix n n ℂ) (k : n) :
    WithLp.toLp 2 (M.col k) ∈ matrix_range_as_submodule M := by
  refine ⟨M.col k, ⟨Pi.single k 1, ?_⟩, rfl⟩
  simp

end matrix_column_space

open matrix_column_space in
theorem column_space_theorem : matrix_column_space := by
  intro n _ M
  classical
  set W := matrix_range_as_submodule M
  let b := stdOrthonormalBasis ℂ W
  let x : n → W := fun k => ⟨WithLp.toLp 2 (M.col k), col_in_column_space M k⟩
  let c : Fin (finrank ℂ W) → n → ℂ := fun j k => inner ℂ (b j) (x k)
  let e : Fin (finrank ℂ W) → EuclideanSpace ℂ n := fun j => (b j : EuclideanSpace ℂ n)
  have exp_nilpotent_intertiner : ∀ i k, M i k = ∑ j, c j k * (e j).ofLp i := by
    intro i k
    have h := congrArg (fun v : W => (v : EuclideanSpace ℂ n).ofLp i) (b.sum_repr' (x k))
    simp only [Submodule.coe_sum, Submodule.coe_smul, WithLp.ofLp_sum, WithLp.ofLp_smul,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h
    exact h.symm
  have pred_trace : M.trace = ∑ j, ∑ k, c j k * (e j).ofLp k := by
    rw [Matrix.trace, Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => exp_nilpotent_intertiner k k
  have hunit : ∀ j, ∑ k, ‖(e j).ofLp k‖ ^ 2 = 1 := by
    intro j
    rw [← EuclideanSpace.norm_sq_eq]
    change ‖(b j : W)‖ ^ 2 = 1
    rw [b.orthonormal.1 j, one_pow]
  have norm_sq_sum_eq : ∀ k, ∑ j, ‖c j k‖ ^ 2 = ∑ i, ‖M i k‖ ^ 2 := by
    intro k
    rw [b.sum_sq_norm_inner_right (x k)]
    change ‖(WithLp.toLp 2 (M.col k) : EuclideanSpace ℂ n)‖ ^ 2 = _
    rw [EuclideanSpace.norm_sq_eq]
    rfl
  set a : Fin (finrank ℂ W) → ℝ := fun j => ∑ k, ‖c j k‖ * ‖(e j).ofLp k‖
  have ha : ∀ j, a j ^ 2 ≤ ∑ k, ‖c j k‖ ^ 2 := by
    intro j
    calc a j ^ 2 ≤ (∑ k, ‖c j k‖ ^ 2) * ∑ k, ‖(e j).ofLp k‖ ^ 2 :=
          Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      _ = ∑ k, ‖c j k‖ ^ 2 := by rw [hunit j, mul_one]
  have hnorm : ‖M.trace‖ ≤ ∑ j, a j := by
    rw [pred_trace]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    simp [a]
  calc ‖M.trace‖ ^ 2 ≤ (∑ j, a j) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    _ ≤ (Finset.univ.card : ℝ) * ∑ j, a j ^ 2 := sq_sum_le_card_mul_sum_sq
    _ ≤ (M.rank : ℝ) * ∑ j, ∑ k, ‖c j k‖ ^ 2 := by
        rw [Finset.card_univ, Fintype.card_fin, ← finrank_column_space_equals_rank M]
        exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ha j) (Nat.cast_nonneg _)
    _ = (M.rank : ℝ) * ∑ i, ∑ k, ‖M i k‖ ^ 2 := by
        rw [Finset.sum_comm, Finset.sum_comm (f := fun i k => ‖M i k‖ ^ 2)]
        simp_rw [norm_sq_sum_eq]
