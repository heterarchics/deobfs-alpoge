import Proofs.derivation_height_bundle
import Proofs.height_degree_monotonicity

noncomputable section

namespace bounded_height_framework.height_conjecture_bundle.row_height_bound_property

open diophantine_approximation_height_bounds Matrix bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.adelic_transcendence_setup bounded_height_framework.V.height_bound_framework_2 bounded_height_framework.diophantine_approximation_bounds.reduction_axioms

variable {X : reduction_problem_data} (A : derivation_structure_height_conjecture_bundle X)

def build_frame (X : reduction_problem_data) (k : Fin X.m) (f : X.K) (I : Fin X.s → X.K) : Fin (X.m + X.s) → X.K :=
  Fin.append (Function.update (X.c ∘ X.j) k f) I

@[simp] theorem extend_matroid_at_updated_position (k : Fin X.m) (f : X.K) (I : Fin X.s → X.K) :
    build_frame X k f I (Fin.castAdd X.s k) = f := by
  simp [build_frame]

theorem extend_matroid_at_other_position {k i : Fin X.m} (h : i ≠ k) (f : X.K) (I : Fin X.s → X.K) :
    build_frame X k f I (Fin.castAdd X.s i) = X.c (X.j i) := by
  simp [build_frame, h]

@[simp] theorem extend_matroid_at_appended_position (k : Fin X.m) (f : X.K) (I : Fin X.s → X.K) (b : Fin X.s) :
    build_frame X k f I (Fin.natAdd X.m b) = I b := by
  simp [build_frame]

theorem derivation_scalar_mul (r : Fin (X.m + X.s)) (i : Fin X.m) :
    A.shift_deriv r (X.c (X.j i)) = if r = Fin.castAdd X.s i then 1 else 0 := by
  simpa [mv_polynomial_var_image, reduction_problem_data.y] using A.dual r (Fin.castAdd X.s i)

theorem adjacency_matrix_column_y_is_standard_basis (r : Fin (X.m + X.s)) (i : Fin X.m ⊕ Fin X.s) :
    A.shift_deriv r (X.y i) = if r = finSumFinEquiv i then 1 else 0 := by
  simpa [mv_polynomial_var_image] using A.dual r (finSumFinEquiv i)

include A in
theorem D_algebraMap_eq_zero (a : Fin X.s) (i : Fin X.m) : X.D a (X.c (X.j i)) = 0 := by
  rw [← A.vertical a, derivation_scalar_mul, if_neg]
  intro h
  have hi := i.isLt
  have h' := congrArg Fin.val h
  simp only [Fin.coe_natAdd, Fin.coe_castAdd] at h'
  omega

def adjacency_matrix_from_vector (u : Fin (X.m + X.s) → X.K) : Matrix (Fin (X.m + X.s)) (Fin (X.m + X.s)) ℚ :=
  Matrix.of fun r i => X.z.val (A.shift_deriv r (u i) / u i)

def d_matrix_from_index (X : reduction_problem_data) (I : Fin X.s → X.K) : Matrix (Fin X.s) (Fin X.s) ℚ := Matrix.of fun a b => X.row X.D (I b) a

theorem z_val_of_w_equals_adjacency_matrix_det {u : Fin (X.m + X.s) → X.K} (hu : ∀ r i, A.shift_deriv r (u i) / u i ∈ X.z.A) :
    X.z.val (wronskian_determinant_diophantine_approximation_framework_2_2 (⇑A.shift_deriv) u) = (adjacency_matrix_from_vector A u).det := by
  unfold wronskian_determinant_diophantine_approximation_framework_2_2
  rw [valuation_algebraic_properties_and_monotonicity.val_map_det X.z (Matrix.of fun r i => A.shift_deriv r (u i) / u i) fun r i => hu r i]
  rfl

theorem z_val_of_w_equals_d_matrix_det {I : Fin X.s → X.K} (hI : ∀ a b, X.D a (I b) / I b ∈ X.z.A) :
    X.z.val (wronskian_determinant_diophantine_approximation_framework_2_2 X.D I) = (d_matrix_from_index X I).det := by
  unfold wronskian_determinant_diophantine_approximation_framework_2_2
  rw [valuation_algebraic_properties_and_monotonicity.val_map_det X.z (Matrix.of fun a b => X.D a (I b) / I b) fun a b => hI a b]
  rfl

theorem det_factorization_with_row_expansion (hS : matrix_det_block_formula) (k : Fin X.m) (f : X.K) (I : Fin X.s → X.K) (c : Fin X.s → ℚ)
    (hc : ∀ b, X.row A.shift_deriv (I b) (Fin.castAdd X.s k) + ∑ a, c a * X.row X.D (I b) a = 0) :
    (adjacency_matrix_from_vector A (build_frame X k f I)).det = (∏ i ∈ Finset.univ.erase k, X.z.val (X.c (X.j i))⁻¹) * (d_matrix_from_index X I).det *
      (X.row A.shift_deriv f (Fin.castAdd X.s k) + ∑ a, c a * X.row X.D f a) := by
  have h1 : ∀ i ≠ k, ∀ r, adjacency_matrix_from_vector A (build_frame X k f I) r (Fin.castAdd X.s i) =
      if r = Fin.castAdd X.s i then X.z.val (X.c (X.j i))⁻¹ else 0 := by
    intro i hi r
    simp only [adjacency_matrix_from_vector, Matrix.of_apply, extend_matroid_at_other_position hi, derivation_scalar_mul]
    split_ifs <;> simp [valuation_algebraic_properties_and_monotonicity.valuation_zero_at_zero_valuation_residue_field_approximation]
  have h2 : ∀ b, adjacency_matrix_from_vector A (build_frame X k f I) (Fin.castAdd X.s k) (Fin.natAdd X.m b) +
      ∑ a, c a * adjacency_matrix_from_vector A (build_frame X k f I) (Fin.natAdd X.m a) (Fin.natAdd X.m b) = 0 := by
    intro b
    simpa [adjacency_matrix_from_vector, reduction_problem_data.row, A.vertical] using hc b
  have hsub : (adjacency_matrix_from_vector A (build_frame X k f I)).submatrix (Fin.natAdd X.m) (Fin.natAdd X.m) = d_matrix_from_index X I := by
    ext a b
    simp [adjacency_matrix_from_vector, d_matrix_from_index, reduction_problem_data.row, A.vertical]
  rw [hS ℚ X.m X.s k _ _ c h1 h2, hsub]
  congr 1
  simp [adjacency_matrix_from_vector, reduction_problem_data.row, A.vertical]

include A in
theorem d_resultant_vanishes_on_column_j (v : Fin X.s → X.K) (b : Fin X.s) (i : Fin X.m) (frame_derivative_formula : v b = X.c (X.j i)) :
    wronskian_determinant_diophantine_approximation_framework_2_2 X.D v = 0 := by
  unfold wronskian_determinant_diophantine_approximation_framework_2_2
  exact Matrix.det_eq_zero_of_column_eq_zero b fun a => by simp [frame_derivative_formula, D_algebraMap_eq_zero A]

theorem d_resultant_nonzero_when_T_nonzero (hT : ∀ b, X.T b ≠ 0) : wronskian_determinant_diophantine_approximation_framework_2_2 X.D X.T ≠ 0 := by
  have h : (Matrix.of fun a b => X.D a (X.T b) / X.T b) = Matrix.diagonal fun b => (X.T b)⁻¹ := by
    ext a b
    by_cases hab : a = b
    · subst hab
      simp [X.dual]
    · simp [X.dual, hab]
  unfold wronskian_determinant_diophantine_approximation_framework_2_2
  rw [h, Matrix.det_diagonal]
  exact Finset.prod_ne_zero_iff.2 fun b _ => inv_ne_zero (hT b)

end bounded_height_framework.height_conjecture_bundle.row_height_bound_property
