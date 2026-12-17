import Proofs.lie_ideal_theta_series

set_option autoImplicit false
noncomputable section
namespace matrix_quadratic_form_bounds.gaussian_sum_period_domain.T
open Matrix Complex Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

theorem toR_preserves_matrix_mul (A B : matrix_over g ℚ) : toR (A * B) = toR A * toR B := Matrix.map_mul (f := Rat.castHom ℝ)
theorem toR_preserves_matrix_sub (A B : matrix_over g ℚ) : toR (A - B) = toR A - toR B := by ext; simp [toR]
theorem toR_map_add (A B : matrix_over g ℚ) : toR (A + B) = toR A + toR B := by ext; simp [toR]
theorem toR_map_smul (c : ℚ) (A : matrix_over g ℚ) : toR (c • A) = (c : ℝ) • toR A := by ext; simp [toR]
theorem toR_preserves_trace (A : matrix_over g ℚ) : (toR A).trace = (A.trace : ℚ) := by simp [toR, trace]
theorem toR_map_jordan_block : toR (J (Fin g) ℚ) = J (Fin g) ℝ := Matrix.map_J _ (Rat.castHom ℝ)
theorem int_to_rat_mul (A B : matrix_over g ℤ) : omega_is_good (A * B) = omega_is_good A * omega_is_good B := Matrix.map_mul (f := Int.castRingHom ℚ)
theorem int_to_rat_sub (A B : matrix_over g ℤ) : omega_is_good (A - B) = omega_is_good A - omega_is_good B := by ext; simp [omega_is_good]
theorem int_to_rat_add (A B : matrix_over g ℤ) : omega_is_good (A + B) = omega_is_good A + omega_is_good B := by ext; simp [omega_is_good]
theorem int_to_rat_smul (c : ℤ) (A : matrix_over g ℤ) : omega_is_good (c • A) = (c : ℚ) • omega_is_good A :=
  Matrix.ext fun i j => Int.cast_mul c (A i j)
theorem int_to_rat_trace_commutes (A : matrix_over g ℤ) : (omega_is_good A).trace = (A.trace : ℤ) := by simp [omega_is_good, trace]
theorem intEmbed_symplectic_form : omega_is_good (J (Fin g) ℤ) = J (Fin g) ℚ := Matrix.map_J _ (Int.castRingHom ℚ)
theorem ring_hom_one_matrix_quadratic_form_bounds_2 : omega_is_good (1 : matrix_over g ℤ) = 1 := Matrix.map_one _ (by simp) (by simp)
theorem intEmbed_injective {A B : matrix_over g ℤ} (h : omega_is_good A = omega_is_good B) : A = B := Matrix.ext fun i j => by
  simpa [omega_is_good] using congrFun (congrFun h i) j
theorem toR_jacobian_eq (A : matrix_over g ℤ) : toR (omega_is_good A) = int_matrix_to_real_matrix_quadratic_form_bounds A := by ext; simp [toR, omega_is_good, int_matrix_to_real_matrix_quadratic_form_bounds]

theorem scaling (A : matrix_over g ℚ) : ∃ (m : ℤ) (B : matrix_over g ℤ), (m : ℚ) ≠ 0 ∧ omega_is_good B = (m : ℚ) • A := by
  obtain ⟨m, hm⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ)
    fun p : fin_g_coproduct g × fin_g_coproduct g => A p.1 p.2
  choose c hc using hm
  exact ⟨m, of fun i j => c (i, j), Int.cast_ne_zero.2 (nonZeroDivisors.ne_zero m.2),
    Matrix.ext fun i j => by simpa [omega_is_good] using hc (i, j)⟩

variable {𝔩 coset_elem : Lie g} {τ : triplet_structure g} {Y Z : matrix_over g ℝ}

theorem real_span_le_iff {P : Submodule ℝ (matrix_over g ℝ)} (h : ∀ A ∈ 𝔩, toR A ∈ P) : real_span_lie 𝔩 ≤ P :=
  Submodule.span_le.2 (by rintro _ ⟨A, hA, rfl⟩; exact h A hA)
theorem toR_mem_span_toR {A} (h : A ∈ 𝔩) : toR A ∈ real_span_lie 𝔩 := Submodule.subset_span ⟨A, h, rfl⟩
theorem integral_form_monotone (h : 𝔩 ≤ coset_elem) : real_span_lie 𝔩 ≤ real_span_lie coset_elem := real_span_le_iff fun _ hA => toR_mem_span_toR (h hA)
theorem commutator_in_span_toR (h : compatible_tau_lie 𝔩 τ) (hY : Y ∈ real_span_lie 𝔩) : cast_to_complex τ * Y - Y * cast_to_complex τ ∈ real_span_lie 𝔩 :=
  real_span_le_iff (P := (real_span_lie 𝔩).comap (LinearMap.mulLeft ℝ (cast_to_complex τ) - LinearMap.mulRight ℝ (cast_to_complex τ))) h.2.2 hY
theorem commutes_with_span (h : ∀ A ∈ 𝔩, Z * toR A = toR A * Z) (hY : Y ∈ real_span_lie 𝔩) : Z * Y = Y * Z :=
  real_span_le_iff (P := LinearMap.eqLocus (LinearMap.mulLeft ℝ Z) (LinearMap.mulRight ℝ Z)) h hY
theorem trace_zero_in_span_toR (h : ∀ A ∈ 𝔩, (Z * toR A).trace = 0) (hY : Y ∈ real_span_lie 𝔩) : (Z * Y).trace = 0 :=
  real_span_le_iff (P := LinearMap.ker (traceLinearMap _ ℝ ℝ ∘ₗ LinearMap.mulLeft ℝ Z)) h hY
theorem h_element_is_nilpotent (h : anti_commuting_with_J 𝔩) (hY : Y ∈ real_span_lie 𝔩) : anti_commutes_with_J Y :=
  real_span_le_iff (P := LinearMap.ker (LinearMap.mulRight ℝ (J (Fin g) ℝ) ∘ₗ
    (transposeLinearEquiv _ _ ℝ ℝ).toLinearMap + LinearMap.mulLeft ℝ (J (Fin g) ℝ))) (fun A hA => by
      have := congrArg toR (h A hA)
      rw [toR_map_add, toR_preserves_matrix_mul, toR_preserves_matrix_mul, toR_map_jordan_block] at this
      exact this.trans (Matrix.map_zero _ (by simp))) hY
theorem real_span_inf (h4 : analytic_coordinate_subalgebra) (𝔩 coset_elem : Lie g) : real_span_lie (𝔩 ⊓ coset_elem) = real_span_lie 𝔩 ⊓ real_span_lie coset_elem := by
  have := (h4 g).1 {𝔩, coset_elem}
  rwa [sInf_pair, iInf_pair] at this
theorem trace_jacobi_identity {R : Type} [CommRing R] (a b c : matrix_over g R) :
    ((a * b - b * a) * c).trace = (a * (b * c - c * b)).trace := by
  rw [sub_mul, mul_sub, trace_sub, trace_sub, mul_assoc b, trace_mul_comm b, mul_assoc, mul_assoc]
theorem jacobian_mul_eq (τ : triplet_structure g) : J (Fin g) ℝ * neg_j_times_tau τ = cast_to_complex τ := by simp [neg_j_times_tau, ← mul_assoc, J_squared]

end matrix_quadratic_form_bounds.gaussian_sum_period_domain.T
