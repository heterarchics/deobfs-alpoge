module
public import Proofs.symmetric_matrix_determinant_height
public import Proofs.symmetric_matrix_decomposition_3

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.gaussian_theta_transformations.single_map_equivalence_data
open Matrix bounded_height_framework_2.gaussian_theta_transformations.single_map_equivalence_data.symmetric_matrix_nonsingular_combination

public theorem main_theorem_52 : symmetric_matrix_nonsingular_combination := by
  intro F τ _ _ _ k B hB existence_of_differentiable_determinant_function
  classical
  haveI : Fintype τ := Fintype.ofFinite τ
  letI : LinearOrder τ := LinearOrder.lift' (Finite.equivFin τ) (Finite.equivFin τ).injective
  haveI : Invertible (2 : F) := invertibleOfNonzero two_ne_zero
  haveI : Infinite F := Infinite.of_injective (Nat.cast : ℕ → F) Nat.cast_injective
  obtain ⟨A, analytic_bound, h_a_in_span⟩ : ∃ A ∈ Submodule.span F (Set.range B),
      ∀ A' ∈ Submodule.span F (Set.range B), A'.rank ≤ A.rank := by
    obtain ⟨A, hA, hr⟩ := Nat.findGreatest_spec (P := fun r => ∃ A ∈ Submodule.span F (Set.range B),
      A.rank = r) (Nat.zero_le k) ⟨0, zero_mem _, Matrix.rank_zero⟩
    refine ⟨A, hA, fun A' hA' => ?_⟩
    rw [hr]
    exact Nat.le_findGreatest (A'.rank_le_width) ⟨A', hA', rfl⟩
  obtain ⟨P, Q, hPQ, a, shift_span_pair_third⟩ := symmetric_diagonalizable (symmetric_span_is_symmetric hB analytic_bound)
  have hQP : Q * P = 1 := mul_eq_one_comm.mp hPQ
  have h_transp_prod : Qᵀ * Pᵀ = 1 := by rw [← transpose_mul, hPQ, transpose_one]
  let B' : τ → Matrix (Fin k) (Fin k) F := fun t => Pᵀ * B t * P
  have hB' : ∀ t, (B' t).IsSymm := fun t => by
    unfold Matrix.IsSymm
    simp only [B', transpose_mul, transpose_transpose, (hB t).eq, Matrix.mul_assoc]
  have additive_surjective_kernel_lattice : ∀ x, (∀ t, B' t *ᵥ x = 0) → x = 0 := by
    intro x hx
    have h1 : P *ᵥ x = 0 := existence_of_differentiable_determinant_function _ fun t => by
      have := congrArg (Qᵀ *ᵥ ·) (hx t)
      simpa [B', mulVec_mulVec, ← Matrix.mul_assoc, h_transp_prod] using this
    rw [show x = Q *ᵥ (P *ᵥ x) by rw [mulVec_mulVec, hQP, one_mulVec], h1, mulVec_zero]
  have hdiag : diagonal a ∈ Submodule.span F (Set.range B') := by
    rw [← shift_span_pair_third]
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp analytic_bound
    rw [← hc]
    refine (Submodule.mem_span_range_iff_exists_fun F).mpr ⟨c, ?_⟩
    simp only [B', Matrix.mul_smul, Matrix.smul_mul, Finset.mul_sum, Finset.sum_mul]
  have bounded_height_matrix : IsUnit P.det := by
    have := congrArg det hPQ
    rw [det_mul, det_one] at this
    exact isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul_eq_one this)
  have h_det_unit : IsUnit Pᵀ.det := by rwa [det_transpose]
  have hr : ∀ X : Matrix (Fin k) (Fin k) F, (Pᵀ * X * P).rank = X.rank := fun X => by
    rw [rank_mul_eq_left_of_isUnit_det P _ bounded_height_matrix, rank_mul_eq_right_of_isUnit_det Pᵀ X h_det_unit]
  have hrank : ∀ t (s : F), (diagonal a + s • B' t).rank ≤ (diagonal a).rank := by
    intro t s
    have e : diagonal a + s • B' t = Pᵀ * (A + s • B t) * P := by
      rw [← shift_span_pair_third]
      simp only [B', Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
    rw [e, ← shift_span_pair_third, hr, hr]
    exact h_a_in_span _ (add_mem analytic_bound (Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, rfl⟩)))
  have morphism_evaluation_at_points : ∀ t i i', a i = 0 → a i' = 0 → B' t i i' = 0 := fun t i i' hi hi' =>
    rank_preserving_zero_entry a (B' t) (hrank t) hi hi'
  obtain ⟨N, hN, det_bound_divisibility⟩ := exists_nonsingular_combo_of_symmetric_matrices B' a hB' additive_surjective_kernel_lattice hdiag morphism_evaluation_at_points
  refine ⟨Qᵀ * N * Q, conjugation_preserves_submodule_symmetric_matrix_nonsingular_combination B hPQ hN, ?_⟩
  have h_det_ne_zero_5 : Q.det ≠ 0 := by
    intro h
    have := congrArg det hPQ
    rw [det_mul, det_one, h, mul_zero] at this
    exact zero_ne_one this
  rw [det_mul, det_mul, det_transpose]
  exact mul_ne_zero (mul_ne_zero h_det_ne_zero_5 det_bound_divisibility) h_det_ne_zero_5

end bounded_height_framework_2.gaussian_theta_transformations.single_map_equivalence_data
