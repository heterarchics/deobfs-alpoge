import Proofs.diophantine_bounded_span
import Proofs.bilinear_form_matrix
set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra.height_bounds_and_theta_series_approximation.growth_bound_def
open Matrix Complex matrix_quadratic_form_bounds Filter Topology Metric
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (upper_triangle_function sym transcendence_flatness_framework extend_action upper_to_real_block coord_is_special conjugate_by_gamma_group_action_analytic_solution)
open matrix_quadratic_form_bounds.number_theoretic_transfer (shift_le_out bounded_by_iterated relation_path_of_length weight_split_data compatible_family_truncated_gauge_approximation sub_module_closure_inductive Eqv conjugated_representation)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open matrix_quadratic_form_bounds.number_theoretic_transfer.G
section
variable {m n k : Type}
def le_pow_base_bound (x : Matrix m n ℚ) : Matrix m n ℂ := x.map (Rat.cast : ℚ → ℂ)
theorem complexify_rational_matrix (x : Matrix m n ℚ) : real_cast_bound_at_level (map_to_real_x x) = le_pow_base_bound x := by ext; simp [real_cast_bound_at_level, map_to_real_x, le_pow_base_bound]
theorem combined_condition_additive (x y : Matrix m n ℝ) : real_cast_bound_at_level (x + y) = real_cast_bound_at_level x + real_cast_bound_at_level y := by ext; simp [real_cast_bound_at_level]
theorem map_sub_distributive (x y : Matrix m n ℝ) : real_cast_bound_at_level (x - y) = real_cast_bound_at_level x - real_cast_bound_at_level y := by ext; simp [real_cast_bound_at_level]
theorem projection_equivariant (a : ℝ) (x : Matrix m n ℝ) : real_cast_bound_at_level (a • x) = (a : ℂ) • real_cast_bound_at_level x := by ext; simp [real_cast_bound_at_level]
theorem complexify_preserves_matrix_mul [Fintype n] (x : Matrix m n ℝ) (y : Matrix n k ℝ) : real_cast_bound_at_level (x * y) = real_cast_bound_at_level x * real_cast_bound_at_level y :=
  Matrix.map_mul (f := ofRealHom)
theorem map_q_matrix_add (x y : Matrix m n ℚ) : le_pow_base_bound (x + y) = le_pow_base_bound x + le_pow_base_bound y := by ext; simp [le_pow_base_bound]
theorem content_sub (x y : Matrix m n ℚ) : le_pow_base_bound (x - y) = le_pow_base_bound x - le_pow_base_bound y := by ext; simp [le_pow_base_bound]
theorem map_q_matrix_smul (a : ℚ) (x : Matrix m n ℚ) : le_pow_base_bound (a • x) = (a : ℂ) • le_pow_base_bound x := by ext; simp [le_pow_base_bound]
theorem mul_integral_extension_automorphism_4 [Fintype n] (x : Matrix m n ℚ) (y : Matrix n k ℚ) : le_pow_base_bound (x * y) = le_pow_base_bound x * le_pow_base_bound y :=
  Matrix.map_mul (f := Rat.castHom ℂ)
theorem map_add_is_add (x y : Matrix m n ℚ) : map_to_real_x (x + y) = map_to_real_x x + map_to_real_x y := by ext; simp [map_to_real_x]
theorem map_sub_is_sub (x y : Matrix m n ℚ) : map_to_real_x (x - y) = map_to_real_x x - map_to_real_x y := by ext; simp [map_to_real_x]
theorem rat_det_mul [Fintype n] (x : Matrix m n ℚ) (y : Matrix n k ℚ) : map_to_real_x (x * y) = map_to_real_x x * map_to_real_x y :=
  Matrix.map_mul (f := Rat.castHom ℝ)
theorem map_mem_extension (K : Type) [Field K] {U : Submodule ℚ (Matrix m n ℚ)} {x} (h : x ∈ U) :
    x.map (Rat.cast : ℚ → K) ∈ extend_scalars_submodule_theta_series_lie_algebra K U := Submodule.subset_span ⟨x, h, rfl⟩
theorem linear_map_preserves_extension {K W : Type} [Field K] [AddCommGroup W] [Module K W] {U : Submodule ℚ (Matrix m n ℚ)}
    (φ : Matrix m n K →ₗ[K] W) (V : Submodule K W) (h : ∀ x ∈ U, φ (x.map (Rat.cast : ℚ → K)) ∈ V) :
    ∀ y ∈ extend_scalars_submodule_theta_series_lie_algebra K U, φ y ∈ V := fun _ hy =>
  (Submodule.span_le (p := V.comap φ)).2 (by rintro _ ⟨x, hx, rfl⟩; exact h x hx) hy
theorem real_to_complex_preserves_scalar_extension {U : Submodule ℚ (Matrix m n ℚ)} {y} (h : y ∈ extend_scalars_submodule_theta_series_lie_algebra ℝ U) : real_cast_bound_at_level y ∈ extend_scalars_submodule_theta_series_lie_algebra ℂ U := by
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨x, hx, rfl⟩ := hx
    exact (complexify_rational_matrix x).symm ▸ map_mem_extension ℂ hx
  | zero => exact (show real_cast_bound_at_level (0 : Matrix m n ℝ) = 0 by ext; simp [real_cast_bound_at_level]).symm ▸ zero_mem _
  | add _ _ _ _ a b => rw [combined_condition_additive]; exact add_mem a b
  | smul a _ _ b => rw [projection_equivariant]; exact Submodule.smul_mem _ _ b
theorem all_complex_matrices_in_full_scalar_extension [Fintype m] [Fintype n] (y : Matrix m n ℂ) : y ∈ extend_scalars_submodule_theta_series_lie_algebra ℂ (⊤ : Submodule ℚ (Matrix m n ℚ)) := by
  classical
  rw [Matrix.matrix_eq_sum_single y]
  refine sum_mem fun i _ => sum_mem fun j _ => ?_
  have : single i j (y i j) = y i j • (single i j (1 : ℚ)).map (Rat.cast : ℚ → ℂ) := by
    ext a b
    simp only [single, Matrix.smul_apply, Matrix.map_apply, Matrix.of_apply]
    split_ifs <;> simp
  rw [this]
  exact Submodule.smul_mem _ _ (map_mem_extension ℂ trivial)
def integer_matrix_linear_form [Fintype m] [Fintype n] (l : Matrix m n ℤ) : Matrix m n ℂ →ₗ[ℂ] ℂ where
  toFun := probability_x l
  map_add' x y := by simp [probability_x, mul_add, Finset.sum_add_distrib]
  map_smul' a x := by simp [probability_x, Finset.mul_sum, mul_left_comm]
theorem integer_matrix_linear_form_rational_eval [Fintype m] [Fintype n] (l : Matrix m n ℤ) (x : Matrix m n ℚ) : integer_matrix_linear_form l (le_pow_base_bound x) = (probability_x l x : ℚ) := by
  change probability_x l (le_pow_base_bound x) = _
  simp [probability_x, le_pow_base_bound]
theorem vanishing_on_scalar_extension [Fintype m] [Fintype n] {l : Matrix m n ℤ} {U : Submodule ℚ (Matrix m n ℚ)} (h : ∀ y ∈ U, probability_x l y = 0) :
    ∀ y ∈ extend_scalars_submodule_theta_series_lie_algebra ℂ U, integer_matrix_linear_form l y = 0 :=
  linear_map_preserves_extension (integer_matrix_linear_form l) ⊥ fun x hx => (integer_matrix_linear_form_rational_eval l x).trans (by rw [h x hx, Rat.cast_zero])
def monotone_predicate_le (x : Matrix m n ℚ) : Prop := ∀ i j, x i j ∈ (Int.castRingHom ℚ).range
theorem monotone_predicate_le.map (z : Matrix m n ℤ) : monotone_predicate_le (z.map Int.cast) := fun i j => ⟨z i j, rfl⟩
theorem monotone_predicate_le.add {x y : Matrix m n ℚ} (h : monotone_predicate_le x) (h' : monotone_predicate_le y) : monotone_predicate_le (x + y) := fun i j => add_mem (h i j) (h' i j)
theorem monotone_predicate_le.sub_2 {x y : Matrix m n ℚ} (h : monotone_predicate_le x) (h' : monotone_predicate_le y) : monotone_predicate_le (x - y) := fun i j => sub_mem (h i j) (h' i j)
theorem monotone_predicate_le.smul {x : Matrix m n ℚ} (h : monotone_predicate_le x) (q : ℕ) : monotone_predicate_le ((q : ℚ) • x) := fun i j => mul_mem (natCast_mem _ q) (h i j)
theorem monotone_predicate_le.mul [Fintype n] {x : Matrix m n ℚ} {y : Matrix n k ℚ} (h : monotone_predicate_le x) (h' : monotone_predicate_le y) : monotone_predicate_le (x * y) :=
  fun i j => sum_mem fun a _ => mul_mem (h i a) (h' a j)
theorem det_lower_bound_via_denominator [Fintype m] [Fintype n] (l : Matrix m n ℤ) (x : Matrix m n ℚ) (d : ℕ) (hd : 0 < d) (h : monotone_predicate_le ((d : ℚ) • x))
    (h0 : probability_x l x ≠ 0) : 1 ≤ d * ‖integer_matrix_linear_form l (le_pow_base_bound x)‖ := by
  obtain ⟨z, hz⟩ : (d : ℚ) * probability_x l x ∈ (Int.castRingHom ℚ).range := by
    simp only [probability_x, Finset.mul_sum]
    exact sum_mem fun i _ => sum_mem fun j _ => by
      rw [mul_left_comm]; exact mul_mem (intCast_mem _ _) (h i j)
  have hz' : (z : ℚ) = d * probability_x l x := hz
  have h1 : z ≠ 0 := by
    rintro rfl
    exact mul_ne_zero (Nat.cast_ne_zero.2 hd.ne') h0 (by simpa using hz'.symm)
  have h2 : (z : ℂ) = d * (probability_x l x : ℚ) := by exact_mod_cast hz'
  rw [integer_matrix_linear_form_rational_eval, ← Complex.norm_natCast, ← norm_mul, ← h2, Complex.norm_intCast]
  exact_mod_cast Int.one_le_abs h1
variable {X : ℝ} {a b : ℕ}
theorem complex_entry_bound_monotone_exponent {x : Matrix m n ℂ} (hX : 2 ≤ X) (h : shift_le_out (X ^ a) x) (hab : a ≤ b) : shift_le_out (X ^ b) x :=
  bound_mono_real h (pow_le_pow_right₀ (by linarith) hab)
theorem double_pow_le_next_pow_diophantine_bounded_span (hX : 2 ≤ X) (a : ℕ) : X ^ a + X ^ a ≤ X ^ (a + 1) := by
  rw [← two_mul, pow_succ']; exact mul_le_mul_of_nonneg_right hX (by positivity)
theorem complex_entry_bound_mul [Fintype n] {x : Matrix m n ℂ} {y : Matrix n k ℂ} (hX : 2 ≤ X) (hn : (Fintype.card n : ℝ) ≤ X)
    (h : shift_le_out (X ^ a) x) (h' : shift_le_out (X ^ b) y) : shift_le_out (X ^ (a + b + 1)) (x * y) :=
  bound_mono_real (mul_closed_in h h') (by rw [pow_succ', pow_add]; exact mul_le_mul_of_nonneg_right hn (by positivity))
theorem complex_entry_bound_sum {ι : Type} [Fintype ι] {x : ι → Matrix m n ℂ} (hX : 2 ≤ X) (hn : (Fintype.card ι : ℝ) ≤ X)
    (h : ∀ i, shift_le_out (X ^ a) (x i)) : shift_le_out (X ^ (a + 1)) (∑ i, x i) := fun i j => by
  rw [Matrix.sum_apply]
  refine (norm_sum_le_of_le _ fun s _ => h s i j).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, pow_succ']
  exact mul_le_mul_of_nonneg_right hn (by positivity)
theorem det_upper_bound_via_entry_bound [Fintype m] [Fintype n] {l : Matrix m n ℤ} {x : Matrix m n ℂ} {μ : ℝ} (hX : 2 ≤ X) (hμ : 0 ≤ μ)
    (hm : (Fintype.card m : ℝ) ≤ X) (hn : (Fintype.card n : ℝ) ≤ X) (h : shift_le_out X l) (h' : shift_le_out μ x) :
    ‖integer_matrix_linear_form l x‖ ≤ X ^ 3 * μ := by
  refine (norm_sum_le_of_le (n := fun _ => X * (X * μ)) _ fun i _ =>
    (norm_sum_le_of_le (n := fun _ => X * μ) _ fun j _ => ?_).trans ?_).trans ?_
  · rw [norm_mul, Complex.norm_intCast]
    exact mul_le_mul (h i j) (h' i j) (norm_nonneg _) (by linarith)
  · rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hn (by positivity)
  · rw [Finset.sum_const, nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right hm (by positivity)).trans (le_of_eq (by ring))
def matrix_entry_bounded_approximation (F : triplet_structure (g + r) → Matrix m n ℂ) : Prop := ∀ i j, holomorphic_function fun T => F T i j
theorem matrix_entry_bounded_approximation.const (x : Matrix m n ℂ) : matrix_entry_bounded_approximation fun _ : triplet_structure (g + r) => x := fun _ _ _ _ => differentiable_const _
theorem matrix_entry_bounded_approximation.sub' (e : m → Fin (g + r)) (e' : n → Fin (g + r)) : matrix_entry_bounded_approximation fun T : triplet_structure (g + r) => T.submatrix e e' :=
  fun _ _ _ h => h _ _
variable {F F' : triplet_structure (g + r) → Matrix m n ℂ}
theorem matrix_entry_bounded_approximation.add (h : matrix_entry_bounded_approximation F) (h' : matrix_entry_bounded_approximation F') : matrix_entry_bounded_approximation fun T => F T + F' T := fun i j T hT => (h i j T hT).add (h' i j T hT)
theorem matrix_entry_bounded_approximation.sub_2 (h : matrix_entry_bounded_approximation F) (h' : matrix_entry_bounded_approximation F') : matrix_entry_bounded_approximation fun T => F T - F' T := fun i j T hT => (h i j T hT).sub (h' i j T hT)
theorem matrix_entry_bounded_approximation.smul (h : matrix_entry_bounded_approximation F) (c : ℂ) : matrix_entry_bounded_approximation fun T => c • F T := fun i j T hT => (h i j T hT).const_mul c
theorem matrix_entry_bounded_approximation.transpose_2 (h : matrix_entry_bounded_approximation F) : matrix_entry_bounded_approximation fun T => (F T)ᵀ := fun i j => h j i
theorem matrix_entry_bounded_approximation.mul [Fintype n] {F' : triplet_structure (g + r) → Matrix n k ℂ} (h : matrix_entry_bounded_approximation F) (h' : matrix_entry_bounded_approximation F') : matrix_entry_bounded_approximation fun T => F T * F' T :=
  fun i j T hT => Differentiable.fun_sum fun a _ => (h i a T hT).mul (h' a j T hT)
theorem matrix_entry_bounded_approximation.height_sum_le_bounded_arithmetic_instances_3 {ι : Type} [Fintype ι] {F : ι → triplet_structure (g + r) → Matrix m n ℂ} (h : ∀ i, matrix_entry_bounded_approximation (F i)) :
    matrix_entry_bounded_approximation fun T => ∑ i, F i T := fun i j T hT => by
  simp only [Matrix.sum_apply]
  exact Differentiable.fun_sum fun a _ => h a i j T hT
theorem matrix_entry_bounded_approximation.probability_x [Fintype m] [Fintype n] (h : matrix_entry_bounded_approximation F) (l : Matrix m n ℤ) : holomorphic_function fun T => integer_matrix_linear_form l (F T) := fun T hT =>
  Differentiable.fun_sum fun i _ => Differentiable.fun_sum fun j _ => (h i j T hT).const_mul _
end

section
variable {R S : Type} [Field R] [Field S]
theorem map_j_ideal (f : R →+* S) : (J (Fin g) R).map f = J (Fin g) S := by
  ext (i | i) (j | j) <;> simp [Matrix.J, Matrix.one_apply, apply_ite f]
theorem symplectic_pairing_map_ring_hom (f : R →+* S) (p q : theta_series_lie_algebra.is_product_function g r R) : (make_tuple p q).map f = make_tuple (p.map f) (q.map f) := by
  rw [make_tuple, make_tuple, Matrix.map_sub _ (map_sub f), Matrix.map_mul, Matrix.map_mul, Matrix.map_mul, Matrix.map_mul, map_j_ideal,
    transpose_map, transpose_map]
theorem vec_mat_map_ring_hom (f : R →+* S) (P : Fin r → Fin r → matrix_over g R) (x : theta_series_lie_algebra.is_product_function g r R) :
    (cauchy_approximation P x).map f = cauchy_approximation (fun j k => (P j k).map f) (x.map f) := by
  ext a b
  simp [cauchy_approximation, Matrix.sum_apply, Matrix.mul_apply, single, apply_ite f]
def bilinear_form_from_column (R : Type) [Field R] : theta_series_lie_algebra.is_product_function g r R →ₗ[R] theta_series_lie_algebra.is_product_function g r R →ₗ[R] neighborhood_structure r R := LinearMap.mk₂ R make_tuple
  (fun a b c => by simp only [make_tuple, Matrix.mul_add, transpose_add, Matrix.add_mul]; abel)
  (fun a b c => by simp only [make_tuple, Matrix.mul_smul, transpose_smul, Matrix.smul_mul, smul_sub])
  (fun a b c => by simp only [make_tuple, Matrix.mul_add, transpose_add, Matrix.add_mul]; abel)
  (fun a b c => by simp only [make_tuple, Matrix.mul_smul, transpose_smul, Matrix.smul_mul, smul_sub])
theorem bilinear_map_equality (p q : theta_series_lie_algebra.is_product_function g r R) : make_tuple p q = bilinear_form_from_column R p q := rfl
theorem bracket_self_zero_bounded_integer_lifts_and_rational_submodules (p : theta_series_lie_algebra.is_product_function g r R) : bilinear_form_from_column R p p = 0 := sub_self _
theorem bracket_right_zero {p q : theta_series_lie_algebra.is_product_function g r R} (h : pᵀ * J (Fin g) R * q = 0) : bilinear_form_from_column R p q = 0 := by
  have := congrArg transpose h
  rw [transpose_mul, transpose_mul, transpose_transpose, J_transpose, Matrix.neg_mul, Matrix.mul_neg, transpose_zero,
    neg_eq_zero, ← Matrix.mul_assoc] at this
  rw [← bilinear_map_equality, make_tuple, h, this, sub_zero]
theorem antisymmetry_scalar {γ : matrix_over g R} (h : γᵀ * J (Fin g) R * γ = J (Fin g) R) (p q : theta_series_lie_algebra.is_product_function g r R) :
    bilinear_form_from_column R (γ * p) (γ * q) = bilinear_form_from_column R p q := by
  have e : ∀ p q : theta_series_lie_algebra.is_product_function g r R, (γ * p)ᵀ * J (Fin g) R * (γ * q) = pᵀ * J (Fin g) R * q := fun p q => by
    conv_rhs => rw [← h]
    simp only [transpose_mul, Matrix.mul_assoc]
  rw [← bilinear_map_equality, ← bilinear_map_equality, make_tuple, make_tuple, e, e]
def bilinear_form_from_matrix_linear_map (P : Fin r → Fin r → matrix_over g R) : theta_series_lie_algebra.is_product_function g r R →ₗ[R] theta_series_lie_algebra.is_product_function g r R where
  toFun := cauchy_approximation P
  map_add' x y := by simp only [cauchy_approximation, Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]
  map_smul' a x := by simp only [cauchy_approximation, Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum, RingHom.id_apply]
theorem symplectic_form_from_rows {m n : Type} (a b : Matrix (Fin g) m R) (c d : Matrix (Fin g) n R) :
    (fromRows a b)ᵀ * J (Fin g) R * fromRows c d = bᵀ * c - aᵀ * d := by
  rw [Matrix.mul_assoc, Matrix.J, fromBlocks_mul_fromRows, transpose_fromRows, fromCols_mul_fromRows]
  simp only [Matrix.zero_mul, Matrix.neg_mul, Matrix.one_mul, zero_add, add_zero, Matrix.mul_neg]
  abel
end
theorem determinant_pair_in_span {U : Submodule ℚ (theta_series_lie_algebra.is_product_function g r ℚ)} {L : Sub r} (h : ∀ v ∈ U, ∀ v' ∈ U, make_tuple v v' ∈ L) {p q}
    (hp : p ∈ extend_scalars_submodule_theta_series_lie_algebra ℂ U) (hq : q ∈ extend_scalars_submodule_theta_series_lie_algebra ℂ U) : bilinear_form_from_column ℂ p q ∈ extend_scalars_submodule_theta_series_lie_algebra ℂ L := by
  refine linear_map_preserves_extension (bilinear_form_from_column ℂ p) _ (fun y hy => ?_) q hq
  rw [← LinearMap.flip_apply]
  refine linear_map_preserves_extension _ _ (fun x hx => ?_) p hp
  have e : le_pow_base_bound (make_tuple x y) = make_tuple (le_pow_base_bound x) (le_pow_base_bound y) := symplectic_pairing_map_ring_hom (Rat.castHom ℂ) x y
  have := map_mem_extension ℂ (h x hx y hy)
  change le_pow_base_bound _ ∈ _ at this
  rw [e] at this
  exact this
theorem symplectic_pairing_integral_vectors {p q : theta_series_lie_algebra.is_product_function g r ℚ} (hp : monotone_predicate_le p) (hq : monotone_predicate_le q) : monotone_predicate_le (bilinear_form_from_column ℚ p q) := by
  have left_kernel_of_one_minus_eps : monotone_predicate_le (J (Fin g) ℚ) := by
    rintro (i | i) (j | j) <;> simp only [Matrix.J, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
      fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.neg_apply, Matrix.one_apply, neg_mem_iff, zero_mem]
    all_goals split_ifs <;> simp only [zero_mem, one_mem]
  exact ((monotone_predicate_le.mul (fun i j => hq j i) left_kernel_of_one_minus_eps).mul hp).sub_2 ((monotone_predicate_le.mul (fun i j => hp j i) left_kernel_of_one_minus_eps).mul hq)

end theta_series_lie_algebra.height_bounds_and_theta_series_approximation.growth_bound_def
