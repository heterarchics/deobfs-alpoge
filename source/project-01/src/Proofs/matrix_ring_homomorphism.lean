import Proofs.lie_ideal_theta_series

set_option autoImplicit false
noncomputable section
namespace matrix_quadratic_form_bounds.matrix_bound_from_data.T
open Matrix Complex Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

theorem toR_preserves_matrix_mul (A B : real_matrix g ℚ) : toR (A * B) = toR A * toR B := Matrix.map_mul (f := Rat.castHom ℝ)
theorem toR_preserves_matrix_sub (A B : real_matrix g ℚ) : toR (A - B) = toR A - toR B := by ext; simp [toR]
theorem toR_add (A B : real_matrix g ℚ) : toR (A + B) = toR A + toR B := by ext; simp [toR]
theorem toR_smul (c : ℚ) (A : real_matrix g ℚ) : toR (c • A) = (c : ℝ) • toR A := by ext; simp [toR]
theorem toR_preserves_trace (A : real_matrix g ℚ) : (toR A).trace = (A.trace : ℚ) := by simp [toR, trace]
theorem toR_map_jordan_block : toR (J (Fin g) ℚ) = J (Fin g) ℝ := Matrix.map_J _ (Rat.castHom ℝ)
theorem int_to_rat_mul (A B : real_matrix g ℤ) : int_to_rat_matrix (A * B) = int_to_rat_matrix A * int_to_rat_matrix B := Matrix.map_mul (f := Int.castRingHom ℚ)
theorem int_to_rat_sub (A B : real_matrix g ℤ) : int_to_rat_matrix (A - B) = int_to_rat_matrix A - int_to_rat_matrix B := by ext; simp [int_to_rat_matrix]
theorem int_to_rat_add (A B : real_matrix g ℤ) : int_to_rat_matrix (A + B) = int_to_rat_matrix A + int_to_rat_matrix B := by ext; simp [int_to_rat_matrix]
theorem int_to_rat_smul (c : ℤ) (A : real_matrix g ℤ) : int_to_rat_matrix (c • A) = (c : ℚ) • int_to_rat_matrix A :=
  Matrix.ext fun i j => Int.cast_mul c (A i j)
theorem int_to_rat_trace_commutes (A : real_matrix g ℤ) : (int_to_rat_matrix A).trace = (A.trace : ℤ) := by simp [int_to_rat_matrix, trace]
theorem intEmbed_symplectic_form : int_to_rat_matrix (J (Fin g) ℤ) = J (Fin g) ℚ := Matrix.map_J _ (Int.castRingHom ℚ)
theorem ring_hom_one_matrix_quadratic_form_bounds_2 : int_to_rat_matrix (1 : real_matrix g ℤ) = 1 := Matrix.map_one _ (by simp) (by simp)
theorem intEmbed_injective {A B : real_matrix g ℤ} (h : int_to_rat_matrix A = int_to_rat_matrix B) : A = B := Matrix.ext fun i j => by
  simpa [int_to_rat_matrix] using congrFun (congrFun h i) j
theorem toR_jacobian_eq (A : real_matrix g ℤ) : toR (int_to_rat_matrix A) = int_matrix_to_real_matrix_quadratic_form_bounds A := by ext; simp [toR, int_to_rat_matrix, int_matrix_to_real_matrix_quadratic_form_bounds]

theorem loc_scale (A : real_matrix g ℚ) : ∃ (m : ℤ) (B : real_matrix g ℤ), (m : ℚ) ≠ 0 ∧ int_to_rat_matrix B = (m : ℚ) • A := by
  obtain ⟨m, hm⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ)
    fun p : fin_g_coproduct g × fin_g_coproduct g => A p.1 p.2
  choose c hc using hm
  exact ⟨m, of fun i j => c (i, j), Int.cast_ne_zero.2 (nonZeroDivisors.ne_zero m.2),
    Matrix.ext fun i j => by simpa [int_to_rat_matrix] using hc (i, j)⟩

variable {𝔩 coset_elem : Lie g} {τ : valuation_ring_structure g} {Y Z : real_matrix g ℝ}

theorem real_span_le_iff {P : Submodule ℝ (real_matrix g ℝ)} (h : ∀ A ∈ 𝔩, toR A ∈ P) : real_span_lie 𝔩 ≤ P :=
  Submodule.span_le.2 (by rintro _ ⟨A, hA, rfl⟩; exact h A hA)
theorem toR_mem_span_toR {A} (h : A ∈ 𝔩) : toR A ∈ real_span_lie 𝔩 := Submodule.subset_span ⟨A, h, rfl⟩
theorem carrier_monotone (h : 𝔩 ≤ coset_elem) : real_span_lie 𝔩 ≤ real_span_lie coset_elem := real_span_le_iff fun _ hA => toR_mem_span_toR (h hA)
theorem commutator_in_span_toR (h : compatible_tau_lie 𝔩 τ) (hY : Y ∈ real_span_lie 𝔩) : cast_to_complex τ * Y - Y * cast_to_complex τ ∈ real_span_lie 𝔩 :=
  real_span_le_iff (P := (real_span_lie 𝔩).comap (LinearMap.mulLeft ℝ (cast_to_complex τ) - LinearMap.mulRight ℝ (cast_to_complex τ))) h.2.2 hY
theorem commutes_with_span (h : ∀ A ∈ 𝔩, Z * toR A = toR A * Z) (hY : Y ∈ real_span_lie 𝔩) : Z * Y = Y * Z :=
  real_span_le_iff (P := LinearMap.eqLocus (LinearMap.mulLeft ℝ Z) (LinearMap.mulRight ℝ Z)) h hY
theorem trace_zero_in_span_toR (h : ∀ A ∈ 𝔩, (Z * toR A).trace = 0) (hY : Y ∈ real_span_lie 𝔩) : (Z * Y).trace = 0 :=
  real_span_le_iff (P := LinearMap.ker (traceLinearMap _ ℝ ℝ ∘ₗ LinearMap.mulLeft ℝ Z)) h hY
theorem property_implies_lie_lattice_entry_bounds (h : anti_commuting_with_J 𝔩) (hY : Y ∈ real_span_lie 𝔩) : subring_second_projection_condition Y :=
  real_span_le_iff (P := LinearMap.ker (LinearMap.mulRight ℝ (J (Fin g) ℝ) ∘ₗ
    (transposeLinearEquiv _ _ ℝ ℝ).toLinearMap + LinearMap.mulLeft ℝ (J (Fin g) ℝ))) (fun A hA => by
      have := congrArg toR (h A hA)
      rw [toR_add, toR_preserves_matrix_mul, toR_preserves_matrix_mul, toR_map_jordan_block] at this
      exact this.trans (Matrix.map_zero _ (by simp))) hY
theorem real_span_inf (h4 : analytic_coordinate_subalgebra) (𝔩 coset_elem : Lie g) : real_span_lie (𝔩 ⊓ coset_elem) = real_span_lie 𝔩 ⊓ real_span_lie coset_elem := by
  have := (h4 g).1 {𝔩, coset_elem}
  rwa [sInf_pair, iInf_pair] at this
theorem trace_jacobi_identity {R : Type} [CommRing R] (a b c : real_matrix g R) :
    ((a * b - b * a) * c).trace = (a * (b * c - c * b)).trace := by
  rw [sub_mul, mul_sub, trace_sub, trace_sub, mul_assoc b, trace_mul_comm b, mul_assoc, mul_assoc]
theorem jacobian_mul_eq (τ : valuation_ring_structure g) : J (Fin g) ℝ * neg_j_times_tau τ = cast_to_complex τ := by simp [neg_j_times_tau, ← mul_assoc, J_squared]

end matrix_quadratic_form_bounds.matrix_bound_from_data.T
