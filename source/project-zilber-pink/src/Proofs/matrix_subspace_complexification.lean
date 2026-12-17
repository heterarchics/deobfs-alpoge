import Proofs.block_matrix_projections

set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra.galois_finite_fiber_bound
open Matrix Complex matrix_quadratic_form_bounds theta_series_lie_algebra.pade_approximation_main Module
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

section
variable {m n : Type} [Fintype m] [Fintype n] {U : Submodule ℚ (Matrix m n ℚ)} {K : Type} [Field K] [CharZero K]

theorem matrix_in_subspace_iff_q_linear_map {A : Matrix m n K} : A ∈ extend_scalars_submodule_theta_series_lie_algebra K U ↔ ∀ φ : K →ₗ[ℚ] ℚ, A.map φ ∈ U := by
  classical
  refine ⟨fun h => ?_, fun h => ?_⟩
  · induction h using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨B, hB, rfl⟩ := hx
      intro φ
      convert U.smul_mem (φ 1) hB using 1
      ext i j
      simpa [mul_comm] using φ.map_smul (B i j) 1
    | zero => intro φ; simp
    | add x y _ _ a b => intro φ; rw [Matrix.map_add _ (map_add φ)]; exact U.add_mem (a φ) (b φ)
    | smul t x _ a => exact fun φ => a (φ ∘ₗ LinearMap.mulLeft ℚ t)
  · let b := Basis.ofVectorSpace ℚ K
    have e : A = ∑ k ∈ Finset.univ.biUnion fun p : m × n => (b.repr (A p.1 p.2)).support,
        b k • (A.map (b.coord k)).map Rat.cast := by
      ext i j
      refine (b.linearCombination_repr (A i j)).symm.trans ?_
      rw [Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset _ (Finset.subset_biUnion_of_mem
        (fun p : m × n => (b.repr (A p.1 p.2)).support) (Finset.mem_univ (i, j))) _ (by simp), Matrix.sum_apply]
      exact Finset.sum_congr rfl fun k _ => by simp [Rat.smul_def, mul_comm]
    exact e ▸ sum_mem fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, h _, rfl⟩)

theorem matrix_subspace_finrank_eq : finrank K (extend_scalars_submodule_theta_series_lie_algebra K U) = finrank ℚ U := by
  let b := finBasis ℚ U
  have e : extend_scalars_submodule_theta_series_lie_algebra K U = Submodule.span K (Set.range fun i => (b i).1.map (Rat.cast : ℚ → K)) := by
    refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_mono (by rintro _ ⟨i, rfl⟩; exact ⟨_, (b i).2, rfl⟩))
    rintro _ ⟨A, hA, rfl⟩
    obtain ⟨t, ht⟩ : ∃ t : _ → ℚ, ∑ i, t i • b i = ⟨A, hA⟩ := ⟨_, b.sum_repr _⟩
    refine (Submodule.mem_span_range_iff_exists_fun K).2 ⟨fun i => t i, ?_⟩
    ext i j
    simpa [Matrix.sum_apply] using congrArg (fun x : U => ((x.1 i j : ℚ) : K)) ht
  rw [e, finrank_span_eq_card, Fintype.card_fin]
  refine Fintype.linearIndependent_iff.2 fun t ht k => (forall_dual_apply_eq_zero_iff ℚ _).1 fun φ =>
    Fintype.linearIndependent_iff.1 b.linearIndependent (fun k => φ (t k)) (Subtype.ext ?_) k
  ext i j
  have := congrArg φ (congrFun (congrFun ht i) j)
  simp only [Matrix.sum_apply, Matrix.smul_apply, map_apply, smul_eq_mul, mul_comm (t _), ← Rat.smul_def, map_sum,
    map_smul] at this
  simpa [Matrix.sum_apply, mul_comm] using this

theorem real_matrix_lifts_to_complex {x : Matrix m n ℝ} (h : x ∈ extend_scalars_submodule_theta_series_lie_algebra ℝ U) : real_cast_bound_at_level x ∈ extend_scalars_submodule_theta_series_lie_algebra ℂ U :=
  matrix_in_subspace_iff_q_linear_map.2 fun φ => matrix_in_subspace_iff_q_linear_map.1 h (φ ∘ₗ ofRealAm.toLinearMap.restrictScalars ℚ)

theorem complex_decomposition_graded_complex_eigenspace {X : Matrix m n ℂ} (h : X ∈ extend_scalars_submodule_theta_series_lie_algebra ℂ U) : X.map re ∈ extend_scalars_submodule_theta_series_lie_algebra ℝ U ∧ X.map im ∈ extend_scalars_submodule_theta_series_lie_algebra ℝ U :=
  ⟨matrix_in_subspace_iff_q_linear_map.2 fun φ => matrix_in_subspace_iff_q_linear_map.1 h (φ ∘ₗ reLm.restrictScalars ℚ), matrix_in_subspace_iff_q_linear_map.2 fun φ => matrix_in_subspace_iff_q_linear_map.1 h (φ ∘ₗ imLm.restrictScalars ℚ)⟩

theorem piecewise_on_A_equals_gamma {x y : Matrix m n ℝ} : I • real_cast_bound_at_level x - real_cast_bound_at_level y ∈ extend_scalars_submodule_theta_series_lie_algebra ℂ U ↔ x ∈ extend_scalars_submodule_theta_series_lie_algebra ℝ U ∧ y ∈ extend_scalars_submodule_theta_series_lie_algebra ℝ U := by
  refine ⟨fun h => ⟨?_, neg_mem_iff.1 ?_⟩, fun h => sub_mem (Submodule.smul_mem _ _ (real_matrix_lifts_to_complex h.1)) (real_matrix_lifts_to_complex h.2)⟩
  · convert (complex_decomposition_graded_complex_eigenspace h).2 using 1; ext; simp [real_cast_bound_at_level]
  · convert (complex_decomposition_graded_complex_eigenspace h).1 using 1; ext; simp [real_cast_bound_at_level]

theorem combined_condition_equiv {x : Matrix m n ℝ} : real_cast_bound_at_level x ∈ extend_scalars_submodule_theta_series_lie_algebra ℂ U ↔ x ∈ extend_scalars_submodule_theta_series_lie_algebra ℝ U := ⟨fun h => (complex_decomposition_graded_complex_eigenspace h).1, real_matrix_lifts_to_complex⟩

omit [Fintype m] [Fintype n] [CharZero K] in
theorem linear_map_preserves_span_from_rationals {W : Type} [AddCommGroup W] [Module K W] (f : Matrix m n K →ₗ[K] W) {V : Submodule K W}
    (h : ∀ A ∈ U, f (A.map Rat.cast) ∈ V) {x : Matrix m n K} (hx : x ∈ extend_scalars_submodule_theta_series_lie_algebra K U) : f x ∈ V :=
  (Submodule.span_le.2 (by rintro _ ⟨A, hA, rfl⟩; exact h A hA) : _ ≤ V.comap f) hx
end

theorem map_ring_hom_special_eigenspace_transform_2 {K K' : Type} [Field K] [Field K'] (f : K →+ K') (c : K) (a : matrix_over g K) (v : is_product_function g r K) (S : neighborhood_structure r K) :
    (submodule_of_sub c a v S).map f = submodule_of_sub (f c) (a.map f) (v.map f) (S.map f) := by
  ext x y
  obtain ⟨x, rfl⟩ := (g_inverse_lipschitz g r).surjective x
  obtain ⟨y, rfl⟩ := (g_inverse_lipschitz g r).surjective y
  rw [map_apply, submodule_of_sub, submodule_of_sub, fromBlocks_decomp, fromBlocks_decomp]
  rcases x with x | x | x <;> rcases y with (y | y) | y | y <;>
    simp [J, mul_apply, one_apply, Fintype.sum_sum_type, apply_ite f]

theorem map_j_ideal {K K' : Type} [Field K] [Field K'] (f : K →+* K') : (J (Fin g) K).map f = J (Fin g) K' := by
  ext (i | i) (j | j) <;> simp [J, one_apply, apply_ite f]

theorem symplectic_pairing_map_ring_hom {K K' : Type} [Field K] [Field K'] (f : K →+* K') (v w : is_product_function g r K) :
    (make_tuple v w).map f = make_tuple (v.map f) (w.map f) := by
  simp only [make_tuple, Matrix.map_sub _ (map_sub f), Matrix.map_mul, map_j_ideal, transpose_map]

theorem antisymmetric_map {K K' : Type} [Field K] [Field K'] (f : K →+* K') {a : matrix_over g K} (h : anti_commutes_with_J a) : anti_commutes_with_J (a.map f) := by
  have := congrArg (·.map f) h
  simpa only [anti_commutes_with_J, Matrix.map_add _ (map_add f), Matrix.map_mul, map_j_ideal, transpose_map, Matrix.map_zero _ (map_zero f)] using this

theorem antisymmetry_scalar {a : matrix_over g ℝ} (h : anti_commutes_with_J a) (v w : is_product_function g r ℝ) : make_tuple (a * v) w = -make_tuple v (a * w) := by
  have e : aᵀ * J (Fin g) ℝ = -(J (Fin g) ℝ * a) := eq_neg_of_add_eq_zero_left h
  simp only [make_tuple, transpose_mul, Matrix.mul_assoc _ aᵀ, e, Matrix.mul_neg, Matrix.neg_mul]
  simp only [Matrix.mul_assoc]
  abel

def ev_as_linear_map (T : triplet_structure (g + r)) : matrix_over (g + r) ℂ →ₗ[ℂ] triplet_structure (g + r) where
  toFun A := tau_matrix T * A * extract_row_from_torus T
  map_add' _ _ := by rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' _ _ := by rw [Matrix.mul_smul, Matrix.smul_mul]; rfl

theorem eigenvector_in_graded_component {T : triplet_structure (g + r)} (hT : (lifted_char_poly_eval T).det ≠ 0) (A : matrix_over (g + r) ℂ) :
    ev_as_linear_map T ⁅to_onnf_abbrev T, A⁆ = -(2 * I) • ev_as_linear_map T A ∧ (ev_as_linear_map T A = 0 → ⁅to_onnf_abbrev T, ⁅to_onnf_abbrev T, A⁆⁆ = (2 * I) • ⁅to_onnf_abbrev T, A⁆) := by
  have e : to_onnf_abbrev T * lifted_char_poly_eval T = lifted_char_poly_eval T * fromBlocks (I • 1) 0 0 (-I • 1) := nonsing_inv_mul_cancel_right _ _ hT.isUnit
  have can : ∀ {k : Type} {X Y : Matrix k (fin_g_coproduct (g + r)) ℂ}, X * lifted_char_poly_eval T = Y * lifted_char_poly_eval T → X = Y := fun {k X Y} h => by
    rw [← mul_nonsing_inv_cancel_right _ X hT.isUnit, h, mul_nonsing_inv_cancel_right _ _ hT.isUnit]
  obtain ⟨X, hX⟩ : ∃ X, lifted_char_poly_eval T = fromCols (extract_row_from_torus T) X := ⟨_, rfl⟩
  rw [hX] at e can
  simp only [mul_fromCols, fromCols_ext_iff] at can
  rw [mul_fromCols, fromCols_mul_fromBlocks, fromCols_ext_iff] at e
  simp only [Matrix.mul_smul, Matrix.mul_one, Matrix.mul_zero, add_zero, zero_add] at e
  have z : tau_matrix T * extract_row_from_torus T = 0 := by simp [tau_matrix, extract_row_from_torus, fromCols_mul_fromRows]
  have e1 : tau_matrix T * to_onnf_abbrev T = -I • tau_matrix T := can (by
    simp only [Matrix.mul_assoc, e.1, e.2, Matrix.mul_smul, Matrix.smul_mul, z, smul_zero, and_self])
  generalize to_onnf_abbrev T = G at e e1
  refine ⟨?_, fun h => can ?_⟩
  · show tau_matrix T * (G * A - A * G) * extract_row_from_torus T = -(2 * I) • (tau_matrix T * A * extract_row_from_torus T)
    rw [Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc, e1, ← Matrix.mul_assoc, Matrix.mul_assoc _ G, e.1,
      Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, ← sub_smul]
    congr 1
    ring
  have e2 : G * G = -1 := can (by
    simp only [Matrix.mul_assoc, e.1, e.2, Matrix.mul_smul, smul_smul]; simp)
  have g_inverse_lipschitz : G * (A * extract_row_from_torus T) = I • (A * extract_row_from_torus T) := by
    have h1 : tau_matrix T * (A * extract_row_from_torus T) = 0 := (Matrix.mul_assoc _ _ _).symm.trans h
    rw [← fromRows_toRows (A * extract_row_from_torus T), tau_matrix, fromCols_mul_fromRows, Matrix.one_mul, Matrix.neg_mul,
      add_neg_eq_zero] at h1
    have h2 : A * extract_row_from_torus T = extract_row_from_torus T * (A * extract_row_from_torus T).toRows₂ := by
      rw [extract_row_from_torus.eq_1 T, fromRows_mul, Matrix.one_mul, ← extract_row_from_torus.eq_1 T, ← h1, fromRows_toRows]
    rw [h2, ← Matrix.mul_assoc, e.1, Matrix.smul_mul]
  have eventually_property_c_at_top : G * (G * (A * X)) = -(A * X) := by rw [← Matrix.mul_assoc, e2, Matrix.neg_mul, Matrix.one_mul]
  simp only [Ring.lie_def, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_assoc, e.1, e.2,
    Matrix.mul_smul, g_inverse_lipschitz, eventually_property_c_at_top]
  clear * -
  constructor
  · simp
  · match_scalars
    · linear_combination -I_mul_I
    · ring

end theta_series_lie_algebra.galois_finite_fiber_bound
