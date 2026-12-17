import Proofs.theta_series_quadratic_forms_5
set_option autoImplicit false

noncomputable section
namespace matrix_quadratic_form_bounds.torus_fourier_theta_series
open Matrix Complex Filter Topology

theorem ex_additive_law (a b : ℂ) : ex (a + b) = ex a * ex b := by simp [ex, mul_add, exp_add]
theorem ex_zero : ex 0 = 1 := by simp [ex]
theorem exp_complex_nonzero (a : ℂ) : ex a ≠ 0 := exp_ne_zero _
theorem exp_int_one (n : ℤ) : ex n = 1 := by
  unfold ex; rw [mul_comm]; exact exp_int_mul_two_pi_mul_I n
theorem complex_exp_eq_one_iff_int {a : ℂ} (h : ex a = 1) : ∃ n : ℤ, a = n := by
  obtain ⟨n, hn⟩ := exp_eq_one_iff.1 h
  exact ⟨n, mul_left_cancel₀ two_pi_I_ne_zero (by rw [hn]; ring)⟩
theorem ex_periodic_mod_two {a b : ℂ} (n : ℤ) (h : a = b + n) : ex a = ex b := by rw [h, ex_additive_law, exp_int_one, mul_one]
theorem ex_equals_exp_ratio {a b : ℂ} (h : ex a = ex b) : ∃ n : ℤ, a = b + n := by
  obtain ⟨n, hn⟩ := complex_exp_eq_one_iff_int (a := a - b) (mul_right_cancel₀ (exp_complex_nonzero b) (by rw [← ex_additive_law, one_mul, sub_add_cancel, h]))
  exact ⟨n, by rw [← hn]; ring⟩
theorem complex_exp_norm_torus_fourier_theta_series (a : ℂ) : ‖ex a‖ = Real.exp (-(2 * Real.pi * a.im)) := by
  unfold ex; rw [norm_exp]; congr 1; simp
theorem exp_integer_power (a : ℂ) (n : ℤ) : ex (n * a) = ex a ^ n := by
  unfold ex; rw [← exp_int_mul]; congr 1; ring
@[fun_prop] theorem complex_exp_differentiable_torus_fourier_theta_series : Differentiable ℂ ex := by unfold ex; fun_prop
@[fun_prop] theorem complex_exp_continuous : Continuous ex := complex_exp_differentiable_torus_fourier_theta_series.continuous

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def relation_compose : Matrix ι ι ℤ →+* Matrix ι ι ℂ := (Int.castRingHom ℂ).mapMatrix
def frobenius_power_apply : Matrix ι ι ℝ →+* Matrix ι ι ℂ := ofRealHom.mapMatrix
def mem_iterated_kernel_iff : Matrix ι ι ℤ →+* Matrix ι ι ℝ := (Int.castRingHom ℝ).mapMatrix
theorem int_matrix_to_complex_entry (X : Matrix ι ι ℤ) (i j : ι) : relation_compose X i j = X i j := rfl
theorem real_matrix_to_complex_entry (X : Matrix ι ι ℝ) (i j : ι) : frobenius_power_apply X i j = X i j := rfl
theorem int_matrix_to_real_entry (X : Matrix ι ι ℤ) (i j : ι) : mem_iterated_kernel_iff X i j = X i j := rfl
theorem int_to_complex_matrix_transpose (X : Matrix ι ι ℤ) : relation_compose Xᵀ = (relation_compose X)ᵀ := rfl
theorem real_to_complex_matrix_transpose (X : Matrix ι ι ℝ) : frobenius_power_apply Xᵀ = (frobenius_power_apply X)ᵀ := rfl
theorem int_to_real_matrix_transpose (X : Matrix ι ι ℤ) : mem_iterated_kernel_iff Xᵀ = (mem_iterated_kernel_iff X)ᵀ := rfl
theorem real_to_complex_after_int_to_real_eq_int_to_complex (X : Matrix ι ι ℤ) : frobenius_power_apply (mem_iterated_kernel_iff X) = relation_compose X := by ext i j; simp [real_matrix_to_complex_entry, int_matrix_to_real_entry, int_matrix_to_complex_entry]
theorem int_to_complex_matrix_smul (n : ℤ) (X : Matrix ι ι ℤ) : relation_compose (n • X) = (n : ℂ) • relation_compose X := by
  ext i j; rw [int_matrix_to_complex_entry, Matrix.smul_apply, Matrix.smul_apply, int_matrix_to_complex_entry]; simp

def mv_poly_zero_coeff {ι : Type} : (ι → ℤ) →+ (ι → ℂ) where
  toFun m i := m i
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp
def approximation_from_matrix_structure_homogeneous_approximation_4 {ι : Type} (r : ι → ℝ) : ι → ℂ := fun i => r i
theorem int_vec_to_complex_entry {ι : Type} (m : ι → ℤ) (i : ι) : mv_poly_zero_coeff m i = m i := rfl
theorem int_vec_to_complex_smul {ι : Type} (n : ℤ) (m : ι → ℤ) : mv_poly_zero_coeff (n • m) = (n : ℂ) • mv_poly_zero_coeff m := by ext; simp [int_vec_to_complex_entry]
theorem int_matrix_vec_mul_compat_complex (X : Matrix ι ι ℤ) (m : ι → ℤ) : relation_compose X *ᵥ mv_poly_zero_coeff m = mv_poly_zero_coeff (X *ᵥ m) := by
  ext i; simp [mulVec, dotProduct, int_matrix_to_complex_entry, int_vec_to_complex_entry]
theorem real_matrix_vec_mul_compat_complex (X : Matrix ι ι ℝ) (m : ι → ℝ) : frobenius_power_apply X *ᵥ approximation_from_matrix_structure_homogeneous_approximation_4 m = approximation_from_matrix_structure_homogeneous_approximation_4 (X *ᵥ m) := by
  ext i; simp [mulVec, dotProduct, real_matrix_to_complex_entry, approximation_from_matrix_structure_homogeneous_approximation_4]
def three_way_index_sum_type (ι : Type) : AddSubgroup (ι → ℂ) := mv_poly_zero_coeff.range
def has_rational_scaling {ι : Type} (y : ι → ℂ) : Prop := ∃ N : ℕ, 0 < N ∧ (N : ℂ) • y ∈ three_way_index_sum_type ι
def is_real_vector {ι : Type} (y : ι → ℂ) : Prop := ∀ i, (y i).im = 0
theorem integer_vector_in_lattice {ι : Type} (m : ι → ℤ) : mv_poly_zero_coeff m ∈ three_way_index_sum_type ι := ⟨m, rfl⟩
theorem matrix_preserves_lattice_torus_fourier_theta_series (X : Matrix ι ι ℤ) {v : ι → ℂ} (h : v ∈ three_way_index_sum_type ι) : relation_compose X *ᵥ v ∈ three_way_index_sum_type ι := by
  obtain ⟨m, rfl⟩ := h; rw [int_matrix_vec_mul_compat_complex]; exact integer_vector_in_lattice _
theorem int_scalar_preserves_lattice {ι : Type} (n : ℤ) {v : ι → ℂ} (h : v ∈ three_way_index_sum_type ι) : (n : ℂ) • v ∈ three_way_index_sum_type ι := by
  obtain ⟨m, rfl⟩ := h; rw [← int_vec_to_complex_smul]; exact integer_vector_in_lattice _
theorem nat_scalar_preserves_lattice {ι : Type} (n : ℕ) {v : ι → ℂ} (h : v ∈ three_way_index_sum_type ι) : (n : ℂ) • v ∈ three_way_index_sum_type ι := by
  simpa using int_scalar_preserves_lattice (n : ℤ) h
theorem divisor_scalar_preserves_lattice {ι : Type} {N N' : ℕ} (hd : N ∣ N') {v : ι → ℂ} (h : (N : ℂ) • v ∈ three_way_index_sum_type ι) : (N' : ℂ) • v ∈ three_way_index_sum_type ι := by
  obtain ⟨e, rfl⟩ := hd
  have := nat_scalar_preserves_lattice e h
  rwa [smul_smul, mul_comm, ← Nat.cast_mul] at this
theorem scalar_matrix_commute_lattice (X : Matrix ι ι ℤ) {c : ℂ} {v : ι → ℂ} (h : c • v ∈ three_way_index_sum_type ι) : c • relation_compose X *ᵥ v ∈ three_way_index_sum_type ι := by
  rw [← mulVec_smul]; exact matrix_preserves_lattice_torus_fourier_theta_series X h
theorem has_rational_scaling.threshold_count {ι : Type} {y : ι → ℂ} (h : has_rational_scaling y) : is_real_vector y := by
  obtain ⟨N, hN, m, hm⟩ := h
  intro i
  have := congrArg im (congrFun hm i)
  simp [int_vec_to_complex_entry] at this
  rcases this with h | h
  · omega
  · exact h
theorem has_rational_scaling.add {ι : Type} {x y : ι → ℂ} (hx : has_rational_scaling x) (hy : has_rational_scaling y) : has_rational_scaling (x + y) := by
  obtain ⟨N, hN, h⟩ := hx
  obtain ⟨N', hN', h'⟩ := hy
  exact ⟨N * N', by positivity, by
    rw [smul_add]; exact add_mem (divisor_scalar_preserves_lattice (Dvd.intro _ rfl) h) (divisor_scalar_preserves_lattice (Dvd.intro_left _ rfl) h')⟩
theorem lattice_implies_rational_scaling {ι : Type} {y : ι → ℂ} (h : y ∈ three_way_index_sum_type ι) : has_rational_scaling y := ⟨1, one_pos, by simpa using h⟩
theorem has_rational_scaling.map_div_2 {ι : Type} {y : ι → ℂ} (h : has_rational_scaling y) {D : ℕ} (hD : 0 < D) : has_rational_scaling ((D : ℂ)⁻¹ • y) := by
  obtain ⟨N, hN, h⟩ := h
  refine ⟨N * D, by positivity, ?_⟩
  have : (D : ℂ) ≠ 0 := by exact_mod_cast hD.ne'
  rw [smul_smul]; convert h using 2; push_cast; field_simp
theorem has_rational_scaling.mul {y : ι → ℂ} (h : has_rational_scaling y) (X : Matrix ι ι ℤ) : has_rational_scaling (relation_compose X *ᵥ y) := by
  obtain ⟨N, hN, h⟩ := h; exact ⟨N, hN, scalar_matrix_commute_lattice X h⟩
theorem real_embedding_is_real_vector {ι : Type} (r : ι → ℝ) : is_real_vector (approximation_from_matrix_structure_homogeneous_approximation_4 r) := fun i => by simp [approximation_from_matrix_structure_homogeneous_approximation_4]
theorem is_real_vector.eq {ι : Type} {y : ι → ℂ} (h : is_real_vector y) : y = approximation_from_matrix_structure_homogeneous_approximation_4 fun i => (y i).re := by
  ext i; apply Complex.ext <;> simp [approximation_from_matrix_structure_homogeneous_approximation_4, h i]
omit [DecidableEq ι] in
theorem rational_vector_has_rational_scaling (q : ι → ℚ) : has_rational_scaling (fun i => (q i : ℂ)) := by
  refine ⟨∏ i, (q i).den, Finset.prod_pos fun i _ => (q i).den_pos, ?_⟩
  have : ∀ i, ∃ n : ℤ, (n : ℂ) = ((∏ i, (q i).den : ℕ) : ℂ) * q i := fun i => by
    obtain ⟨e, he⟩ := Finset.dvd_prod_of_mem (fun i => (q i).den) (Finset.mem_univ i)
    refine ⟨e * (q i).num, ?_⟩
    have h : ((q i).den : ℂ) * q i = (q i).num := by exact_mod_cast Rat.den_mul_eq_num (q i)
    rw [he]; push_cast; rw [← h]; ring
  choose n hn using this
  exact ⟨n, by ext i; simpa [int_vec_to_complex_entry] using hn i⟩
omit [DecidableEq ι] in
theorem closed_set_extension_torus_fourier_theta_series {P : (ι → ℂ) → Prop} (hP : IsClosed {y | P y}) (h : ∀ y, has_rational_scaling y → P y) {y : ι → ℂ} (hy : is_real_vector y) :
    P y := by
  rw [hy.eq]
  have hd : DenseRange (Pi.map fun _ : ι => (Rat.cast : ℚ → ℝ)) := DenseRange.piMap fun _ => Rat.denseRange_cast
  refine hd.induction_on (p := fun r => P (approximation_from_matrix_structure_homogeneous_approximation_4 r)) _ (hP.preimage (f := approximation_from_matrix_structure_homogeneous_approximation_4) (by unfold approximation_from_matrix_structure_homogeneous_approximation_4; fun_prop)) fun q => ?_
  convert h _ (rational_vector_has_rational_scaling q) using 1
  ext i; simp [approximation_from_matrix_structure_homogeneous_approximation_4]

def sigma_ratio (Ω : Matrix ι ι ℤ) (x y : ι → ℂ) : ℂ := x ⬝ᵥ relation_compose Ω *ᵥ y
section
variable (Ω : Matrix ι ι ℤ) (x y z : ι → ℂ) (c : ℂ)
theorem sesquilinear_form_add_left_torus_fourier_theta_series : sigma_ratio Ω (x + y) z = sigma_ratio Ω x z + sigma_ratio Ω y z := by simp [sigma_ratio]
theorem sesquilinear_form_add_right_torus_fourier_theta_series : sigma_ratio Ω x (y + z) = sigma_ratio Ω x y + sigma_ratio Ω x z := by simp [sigma_ratio, mulVec_add]
theorem sesquilinear_form_smul_left_torus_fourier_theta_series : sigma_ratio Ω (c • x) y = c * sigma_ratio Ω x y := by simp [sigma_ratio]
theorem sesquilinear_form_smul_right : sigma_ratio Ω x (c • y) = c * sigma_ratio Ω x y := by simp [sigma_ratio, mulVec_smul]
theorem sesquilinear_form_zero_left : sigma_ratio Ω 0 y = 0 := by simp [sigma_ratio]
theorem sesquilinear_form_zero_right : sigma_ratio Ω x 0 = 0 := by simp [sigma_ratio]
theorem sesquilinear_form_matrix_transform (a : Matrix ι ι ℂ) : sigma_ratio Ω (a *ᵥ x) (a *ᵥ y) = x ⬝ᵥ (aᵀ * relation_compose Ω * a) *ᵥ y := by
  unfold sigma_ratio; rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec x, vecMul_transpose]
end
theorem sesquilinear_form_integer_valued (Ω : Matrix ι ι ℤ) {x y : ι → ℂ} (hx : x ∈ three_way_index_sum_type ι) (hy : y ∈ three_way_index_sum_type ι) : ∃ n : ℤ, sigma_ratio Ω x y = n := by
  obtain ⟨m, rfl⟩ := hx
  obtain ⟨m', h⟩ := matrix_preserves_lattice_torus_fourier_theta_series Ω hy
  exact ⟨m ⬝ᵥ m', by unfold sigma_ratio; rw [← h]; simp [dotProduct, int_vec_to_complex_entry]⟩
theorem sesquilinear_form_real_valued (Ω : Matrix ι ι ℤ) {x y : ι → ℂ} (hx : is_real_vector x) (hy : is_real_vector y) : (sigma_ratio Ω x y).im = 0 := by
  rw [hx.eq, hy.eq, sigma_ratio, ← real_to_complex_after_int_to_real_eq_int_to_complex, real_matrix_vec_mul_compat_complex]; simp [dotProduct, approximation_from_matrix_structure_homogeneous_approximation_4]
structure complex_structure_matrix (Ω : Matrix ι ι ℤ) : Prop where
  perm_congr_left_right : Ωᵀ = -Ω
  sq : Ω * Ω = -1
theorem complex_structure_matrix.independent_family_Z {Ω : Matrix ι ι ℤ} (h : complex_structure_matrix Ω) (x y : ι → ℂ) : sigma_ratio Ω x y + sigma_ratio Ω y x = 0 := by
  unfold sigma_ratio
  rw [dotProduct_mulVec y, ← mulVec_transpose, ← int_to_complex_matrix_transpose, h.perm_congr_left_right, map_neg, neg_mulVec, dotProduct_comm]; simp
theorem complex_structure_matrix.global_map {Ω : Matrix ι ι ℤ} (h : complex_structure_matrix Ω) (x y : ι → ℂ) : sigma_ratio Ω x (relation_compose (-Ω) *ᵥ y) = x ⬝ᵥ y := by
  unfold sigma_ratio; rw [mulVec_mulVec, ← map_mul, mul_neg, h.sq]; simp

def holomorphic_function {ι : Type} (f : (ι → ℂ) → ℂ) : Prop :=
  Continuous f ∧ ∀ p q : ι → ℂ, Differentiable ℂ fun ζ : ℂ => f (p + ζ • q)
theorem holomorphic_function.add {ι : Type} {f f' : (ι → ℂ) → ℂ} (h : holomorphic_function f) (h' : holomorphic_function f') : holomorphic_function (fun y => f y + f' y) :=
  ⟨h.1.add h'.1, fun p q => (h.2 p q).add (h'.2 p q)⟩
theorem holomorphic_function.mul {ι : Type} {f f' : (ι → ℂ) → ℂ} (h : holomorphic_function f) (h' : holomorphic_function f') : holomorphic_function (fun y => f y * f' y) :=
  ⟨h.1.mul h'.1, fun p q => (h.2 p q).mul (h'.2 p q)⟩
theorem poly_const_torus_fourier_theta_series {ι : Type} (c : ℂ) : holomorphic_function (fun _ : ι → ℂ => c) := ⟨continuous_const, fun _ _ => differentiable_const _⟩
theorem holomorphic_function.comp {ι κ : Type} [Fintype κ] {f : (ι → ℂ) → ℂ} (h : holomorphic_function f) (T : (κ → ℂ) →ₗ[ℂ] (ι → ℂ)) (c : ι → ℂ) :
    holomorphic_function fun y => f (T y + c) := by
  refine ⟨h.1.comp (T.continuous_of_finiteDimensional.add continuous_const), fun p q => ?_⟩
  convert h.2 (T p + c) (T q) using 3
  simp only [map_add, map_smul]; abel
theorem poly_exponential_dot_product {κ : Type} [Fintype κ] (x : κ → ℂ) (c : ℂ) : holomorphic_function fun y => ex (c * (x ⬝ᵥ y)) := by
  refine ⟨by unfold dotProduct; fun_prop, fun p q => ?_⟩
  simp only [dotProduct_add, dotProduct_smul, smul_eq_mul]; fun_prop
theorem poly_gaussian_kernel (Ω : Matrix ι ι ℤ) (x : ι → ℂ) : holomorphic_function fun y => ex (-sigma_ratio Ω x y / 2) := by
  convert poly_exponential_dot_product (x ᵥ* relation_compose Ω) (-1 / 2) using 3
  rw [sigma_ratio, dotProduct_mulVec]; ring
theorem weighted_cone_sum_zero_coeff {h : ℂ → ℂ} (hd : Differentiable ℂ h) (h0 : ∀ x : ℝ, h x = 0) (z : ℂ) : h z = 0 := by
  have : h = fun _ => 0 := by
    refine AnalyticOnNhd.eq_of_frequently_eq (z₀ := 0) (fun x _ => hd.analyticAt x) analyticOnNhd_const ?_
    have ht : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[≠] 0) (𝓝[≠] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((continuous_ofReal.tendsto' 0 0 rfl).mono_left nhdsWithin_le_nhds)
        (eventually_nhdsWithin_of_forall fun x hx => by simpa using hx)
    exact ht.frequently (Frequently.of_forall h0)
  rw [this]
theorem holomorphic_function.poly_eq_zero_on_dense {ι : Type} {f : (ι → ℂ) → ℂ} (h : holomorphic_function f) (h0 : ∀ y, is_real_vector y → f y = 0) (y : ι → ℂ) : f y = 0 := by
  have := weighted_cone_sum_zero_coeff (h.2 (approximation_from_matrix_structure_homogeneous_approximation_4 fun i => (y i).re) (approximation_from_matrix_structure_homogeneous_approximation_4 fun i => (y i).im)) (fun x => h0 _ fun i => by simp [approximation_from_matrix_structure_homogeneous_approximation_4]) I
  convert this using 2
  ext i; apply Complex.ext <;> simp [approximation_from_matrix_structure_homogeneous_approximation_4]
omit [DecidableEq ι] in
theorem holomorphic_function.poly_eq_on_dense {f f' : (ι → ℂ) → ℂ} (h : holomorphic_function f) (h' : holomorphic_function f') (h0 : ∀ y, has_rational_scaling y → f y = f' y) (y : ι → ℂ) :
    f y = f' y := by
  have := (h.add ((poly_const_torus_fourier_theta_series (-1)).mul h')).poly_eq_zero_on_dense (fun y hy => by
    have : f y = f' y := closed_set_extension_torus_fourier_theta_series (isClosed_eq h.1 h'.1) h0 hy
    rw [this]; ring) y
  linear_combination this

def L (Ω : Matrix ι ι ℤ) (x : ι → ℂ) : ((ι → ℂ) → ℂ) →ₗ[ℂ] ((ι → ℂ) → ℂ) where
  toFun f y := ex (-sigma_ratio Ω x y / 2) * f (y + x)
  map_add' f f' := by ext y; simp [mul_add]
  map_smul' c f := by ext y; simp [mul_left_comm]
theorem L_apply_x (Ω : Matrix ι ι ℤ) (x : ι → ℂ) (f : (ι → ℂ) → ℂ) (y : ι → ℂ) :
    L Ω x f y = ex (-sigma_ratio Ω x y / 2) * f (y + x) := rfl
theorem L_zero_is_identity (Ω : Matrix ι ι ℤ) (f : (ι → ℂ) → ℂ) : L Ω 0 f = f := by ext y; simp [L_apply_x, sesquilinear_form_zero_left, ex_zero]
theorem L_composition_law {Ω : Matrix ι ι ℤ} (h : complex_structure_matrix Ω) (x x' : ι → ℂ) (f : (ι → ℂ) → ℂ) :
    L Ω x (L Ω x' f) = ex (sigma_ratio Ω x x' / 2) • L Ω (x + x') f := by
  ext y
  simp only [L_apply_x, Pi.smul_apply, smul_eq_mul, ← mul_assoc, ← ex_additive_law, add_assoc, sesquilinear_form_add_left_torus_fourier_theta_series, sesquilinear_form_add_right_torus_fourier_theta_series]
  congr 2; linear_combination (-1 / 2) * h.independent_family_Z x x'
theorem L_injective {Ω : Matrix ι ι ℤ} (x : ι → ℂ) {f : (ι → ℂ) → ℂ} (hf : f ≠ 0) : L Ω x f ≠ 0 := by
  intro h; apply hf; ext y
  have := congrFun h (y - x)
  simpa [L_apply_x, exp_complex_nonzero] using this
def stabilizer_of_fixed_point (Ω : Matrix ι ι ℤ) (f : (ι → ℂ) → ℂ) (v : ι → ℂ) : Prop := ∀ y, f (y + v) = ex (-sigma_ratio Ω v y / 2) * f y
def theta_submodule (Ω : Matrix ι ι ℤ) (J : Matrix ι ι ℝ) : Submodule ℂ ((ι → ℂ) → ℂ) where
  carrier := {f | holomorphic_function f ∧ ∀ v, frobenius_power_apply J *ᵥ v = I • v → stabilizer_of_fixed_point Ω f v}
  zero_mem' := ⟨poly_const_torus_fourier_theta_series 0, fun _ _ _ => by simp⟩
  add_mem' h h' := ⟨h.1.add h'.1, fun v ratio_le_sum_cross y => by simp [h.2 v ratio_le_sum_cross y, h'.2 v ratio_le_sum_cross y, mul_add]⟩
  smul_mem' c f h := ⟨(poly_const_torus_fourier_theta_series c).mul h.1, fun v ratio_le_sum_cross y => by simp [h.2 v ratio_le_sum_cross y, mul_left_comm]⟩
theorem L_preserves_theta_submodule {Ω : Matrix ι ι ℤ} (h : complex_structure_matrix Ω) {J : Matrix ι ι ℝ} {f : (ι → ℂ) → ℂ} (hf : f ∈ theta_submodule Ω J) (x : ι → ℂ) :
    L Ω x f ∈ theta_submodule Ω J := by
  refine ⟨(poly_gaussian_kernel Ω x).mul (hf.1.comp LinearMap.id x), fun v ratio_le_sum_cross y => ?_⟩
  rw [L_apply_x, L_apply_x, add_right_comm, hf.2 v ratio_le_sum_cross]
  simp only [← mul_assoc, ← ex_additive_law, sesquilinear_form_add_right_torus_fourier_theta_series]
  congr 2; linear_combination (-1 / 2) * h.independent_family_Z x v
theorem pullback_preserves_function_class_torus_fourier_theta_series {Ω : Matrix ι ι ℤ} {J J' : Matrix ι ι ℝ} {a : Matrix ι ι ℂ} (ha : aᵀ * relation_compose Ω * a = relation_compose Ω)
    (left_kernel_of_one_minus_eps : a * frobenius_power_apply J = frobenius_power_apply J' * a) {f : (ι → ℂ) → ℂ} (hf : f ∈ theta_submodule Ω J') : (fun y => f (a *ᵥ y)) ∈ theta_submodule Ω J := by
  refine ⟨by simpa using hf.1.comp a.mulVecLin 0, fun v ratio_le_sum_cross y => ?_⟩
  have := hf.2 (a *ᵥ v) (by rw [mulVec_mulVec, ← left_kernel_of_one_minus_eps, ← mulVec_mulVec, ratio_le_sum_cross, mulVec_smul]) (a *ᵥ y)
  rw [sesquilinear_form_matrix_transform, ha] at this
  simpa [mulVec_add, sigma_ratio] using this
theorem operator_composition_under_linear_map {Ω : Matrix ι ι ℤ} {a : Matrix ι ι ℂ} (ha : aᵀ * relation_compose Ω * a = relation_compose Ω) (f : (ι → ℂ) → ℂ) (x y : ι → ℂ) :
    L Ω x (fun y => f (a *ᵥ y)) y = L Ω (a *ᵥ x) f (a *ᵥ y) := by
  rw [L_apply_x, L_apply_x, sesquilinear_form_matrix_transform, ha, mulVec_add]; rfl
theorem computable_binary_composition_computable_function_closure_5 {Ω : Matrix ι ι ℤ} (h : complex_structure_matrix Ω) {f : (ι → ℂ) → ℂ} (hf : f ≠ 0) {v w : ι → ℂ}
    (ratio_le_sum_cross : ∀ c : ℂ, stabilizer_of_fixed_point Ω f (c • v)) (hw : stabilizer_of_fixed_point Ω f w) : sigma_ratio Ω v w = 0 := by
  by_contra h0
  obtain ⟨y, hy⟩ := Function.ne_iff.1 hf
  set c := (2 * sigma_ratio Ω v w)⁻¹ with hc
  have h1 := hw (y + c • v)
  rw [add_right_comm, ratio_le_sum_cross c, ratio_le_sum_cross c, hw, ← mul_assoc, ← mul_assoc, ← ex_additive_law, ← ex_additive_law] at h1
  obtain ⟨n, hn⟩ := ex_equals_exp_ratio (mul_right_cancel₀ hy h1)
  simp only [sesquilinear_form_add_right_torus_fourier_theta_series, sesquilinear_form_smul_left_torus_fourier_theta_series, sesquilinear_form_smul_right] at hn
  have h2 : c * sigma_ratio Ω v w = 1 / 2 := by rw [hc]; field_simp
  have h3 : ((2 * n : ℤ) : ℂ) = ((-1 : ℤ) : ℂ) := by
    push_cast; linear_combination -2 * hn - 2 * h2 + c * h.independent_family_Z v w
  have := Int.cast_injective h3
  omega

end matrix_quadratic_form_bounds.torus_fourier_theta_series
