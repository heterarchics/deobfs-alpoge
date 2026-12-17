import Proofs.theta_series_quadratic_forms_5
set_option autoImplicit false

noncomputable section
namespace matrix_quadratic_form_bounds.torus_fourier_theta_series
open Matrix Complex Filter Topology

theorem exp_addition_formula (a b : ℂ) : ex (a + b) = ex a * ex b := by simp [ex, mul_add, exp_add]
theorem complex_exponential_at_zero_equals_one : ex 0 = 1 := by simp [ex]
theorem complex_exp_ne_zero_torus_fourier_theta_series (a : ℂ) : ex a ≠ 0 := exp_ne_zero _
theorem exp_int_one (n : ℤ) : ex n = 1 := by
  unfold ex; rw [mul_comm]; exact exp_int_mul_two_pi_mul_I n
theorem complex_exp_eq_one_iff_int {a : ℂ} (h : ex a = 1) : ∃ n : ℤ, a = n := by
  obtain ⟨n, hn⟩ := exp_eq_one_iff.1 h
  exact ⟨n, mul_left_cancel₀ two_pi_I_ne_zero (by rw [hn]; ring)⟩
theorem ex_periodic_mod_two {a b : ℂ} (n : ℤ) (h : a = b + n) : ex a = ex b := by rw [h, exp_addition_formula, exp_int_one, mul_one]
theorem ex_eq_ad_exp {a b : ℂ} (h : ex a = ex b) : ∃ n : ℤ, a = b + n := by
  obtain ⟨n, hn⟩ := complex_exp_eq_one_iff_int (a := a - b) (mul_right_cancel₀ (complex_exp_ne_zero_torus_fourier_theta_series b) (by rw [← exp_addition_formula, one_mul, sub_add_cancel, h]))
  exact ⟨n, by rw [← hn]; ring⟩
theorem norm_exp_lam_k (a : ℂ) : ‖ex a‖ = Real.exp (-(2 * Real.pi * a.im)) := by
  unfold ex; rw [norm_exp]; congr 1; simp
theorem exp_mul_int (a : ℂ) (n : ℤ) : ex (n * a) = ex a ^ n := by
  unfold ex; rw [← exp_int_mul]; congr 1; ring
@[fun_prop] theorem complex_exp_differentiable_torus_fourier_theta_series : Differentiable ℂ ex := by unfold ex; fun_prop
@[fun_prop] theorem complex_exp_continuous : Continuous ex := complex_exp_differentiable_torus_fourier_theta_series.continuous

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def map_ofReal_formula : Matrix ι ι ℤ →+* Matrix ι ι ℂ := (Int.castRingHom ℂ).mapMatrix
def real_cast_bound_at_level : Matrix ι ι ℝ →+* Matrix ι ι ℂ := ofRealHom.mapMatrix
def over_morphism_component_properties : Matrix ι ι ℤ →+* Matrix ι ι ℝ := (Int.castRingHom ℝ).mapMatrix
theorem int_matrix_to_complex_entry (X : Matrix ι ι ℤ) (i j : ι) : map_ofReal_formula X i j = X i j := rfl
theorem real_matrix_to_complex_entry (X : Matrix ι ι ℝ) (i j : ι) : real_cast_bound_at_level X i j = X i j := rfl
theorem int_matrix_to_real_entry (X : Matrix ι ι ℤ) (i j : ι) : over_morphism_component_properties X i j = X i j := rfl
theorem int_to_complex_matrix_transpose (X : Matrix ι ι ℤ) : map_ofReal_formula Xᵀ = (map_ofReal_formula X)ᵀ := rfl
theorem real_to_complex_matrix_transpose (X : Matrix ι ι ℝ) : real_cast_bound_at_level Xᵀ = (real_cast_bound_at_level X)ᵀ := rfl
theorem int_to_real_matrix_transpose (X : Matrix ι ι ℤ) : over_morphism_component_properties Xᵀ = (over_morphism_component_properties X)ᵀ := rfl
theorem ofReal_conj_compatibility (X : Matrix ι ι ℤ) : real_cast_bound_at_level (over_morphism_component_properties X) = map_ofReal_formula X := by ext i j; simp [real_matrix_to_complex_entry, int_matrix_to_real_entry, int_matrix_to_complex_entry]
theorem numerator_map_smul (n : ℤ) (X : Matrix ι ι ℤ) : map_ofReal_formula (n • X) = (n : ℂ) • map_ofReal_formula X := by
  ext i j; rw [int_matrix_to_complex_entry, Matrix.smul_apply, Matrix.smul_apply, int_matrix_to_complex_entry]; simp

def cast_vec_int_to_rat {ι : Type} : (ι → ℤ) →+ (ι → ℂ) where
  toFun m i := m i
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp
def construct_H_from_e {ι : Type} (r : ι → ℝ) : ι → ℂ := fun i => r i
theorem int_vec_to_complex_entry {ι : Type} (m : ι → ℤ) (i : ι) : cast_vec_int_to_rat m i = m i := rfl
theorem int_vec_to_complex_smul {ι : Type} (n : ℤ) (m : ι → ℤ) : cast_vec_int_to_rat (n • m) = (n : ℂ) • cast_vec_int_to_rat m := by ext; simp [int_vec_to_complex_entry]
theorem int_matrix_vec_mul_compat_complex (X : Matrix ι ι ℤ) (m : ι → ℤ) : map_ofReal_formula X *ᵥ cast_vec_int_to_rat m = cast_vec_int_to_rat (X *ᵥ m) := by
  ext i; simp [mulVec, dotProduct, int_matrix_to_complex_entry, int_vec_to_complex_entry]
theorem real_matrix_vec_mul_compat_complex (X : Matrix ι ι ℝ) (m : ι → ℝ) : real_cast_bound_at_level X *ᵥ construct_H_from_e m = construct_H_from_e (X *ᵥ m) := by
  ext i; simp [mulVec, dotProduct, real_matrix_to_complex_entry, construct_H_from_e]
def three_way_index_sum_type (ι : Type) : AddSubgroup (ι → ℂ) := cast_vec_int_to_rat.range
def has_rational_scaling {ι : Type} (y : ι → ℂ) : Prop := ∃ N : ℕ, 0 < N ∧ (N : ℂ) • y ∈ three_way_index_sum_type ι
def is_real_vector {ι : Type} (y : ι → ℂ) : Prop := ∀ i, (y i).im = 0
theorem integer_vector_in_lattice {ι : Type} (m : ι → ℤ) : cast_vec_int_to_rat m ∈ three_way_index_sum_type ι := ⟨m, rfl⟩
theorem matrix_preserves_lattice_torus_fourier_theta_series (X : Matrix ι ι ℤ) {v : ι → ℂ} (h : v ∈ three_way_index_sum_type ι) : map_ofReal_formula X *ᵥ v ∈ three_way_index_sum_type ι := by
  obtain ⟨m, rfl⟩ := h; rw [int_matrix_vec_mul_compat_complex]; exact integer_vector_in_lattice _
theorem int_scalar_preserves_lattice {ι : Type} (n : ℤ) {v : ι → ℂ} (h : v ∈ three_way_index_sum_type ι) : (n : ℂ) • v ∈ three_way_index_sum_type ι := by
  obtain ⟨m, rfl⟩ := h; rw [← int_vec_to_complex_smul]; exact integer_vector_in_lattice _
theorem nat_scalar_preserves_lattice {ι : Type} (n : ℕ) {v : ι → ℂ} (h : v ∈ three_way_index_sum_type ι) : (n : ℂ) • v ∈ three_way_index_sum_type ι := by
  simpa using int_scalar_preserves_lattice (n : ℤ) h
theorem divisor_scalar_preserves_lattice {ι : Type} {N N' : ℕ} (hd : N ∣ N') {v : ι → ℂ} (h : (N : ℂ) • v ∈ three_way_index_sum_type ι) : (N' : ℂ) • v ∈ three_way_index_sum_type ι := by
  obtain ⟨e, rfl⟩ := hd
  have := nat_scalar_preserves_lattice e h
  rwa [smul_smul, mul_comm, ← Nat.cast_mul] at this
theorem scalar_matrix_commute_lattice (X : Matrix ι ι ℤ) {c : ℂ} {v : ι → ℂ} (h : c • v ∈ three_way_index_sum_type ι) : c • map_ofReal_formula X *ᵥ v ∈ three_way_index_sum_type ι := by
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
theorem has_rational_scaling.bounded_div_instance {ι : Type} {y : ι → ℂ} (h : has_rational_scaling y) {D : ℕ} (hD : 0 < D) : has_rational_scaling ((D : ℂ)⁻¹ • y) := by
  obtain ⟨N, hN, h⟩ := h
  refine ⟨N * D, by positivity, ?_⟩
  have : (D : ℂ) ≠ 0 := by exact_mod_cast hD.ne'
  rw [smul_smul]; convert h using 2; push_cast; field_simp
theorem has_rational_scaling.mul {y : ι → ℂ} (h : has_rational_scaling y) (X : Matrix ι ι ℤ) : has_rational_scaling (map_ofReal_formula X *ᵥ y) := by
  obtain ⟨N, hN, h⟩ := h; exact ⟨N, hN, scalar_matrix_commute_lattice X h⟩
theorem real_embedding_is_real_vector {ι : Type} (r : ι → ℝ) : is_real_vector (construct_H_from_e r) := fun i => by simp [construct_H_from_e]
theorem is_real_vector.eq {ι : Type} {y : ι → ℂ} (h : is_real_vector y) : y = construct_H_from_e fun i => (y i).re := by
  ext i; apply Complex.ext <;> simp [construct_H_from_e, h i]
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
  refine hd.induction_on (p := fun r => P (construct_H_from_e r)) _ (hP.preimage (f := construct_H_from_e) (by unfold construct_H_from_e; fun_prop)) fun q => ?_
  convert h _ (rational_vector_has_rational_scaling q) using 1
  ext i; simp [construct_H_from_e]

def alternating_bilinear_form_siegel_parabolic_covering (Ω : Matrix ι ι ℤ) (x y : ι → ℂ) : ℂ := x ⬝ᵥ map_ofReal_formula Ω *ᵥ y
section
variable (Ω : Matrix ι ι ℤ) (x y z : ι → ℂ) (c : ℂ)
theorem sesquilinear_form_add_left_torus_fourier_theta_series : alternating_bilinear_form_siegel_parabolic_covering Ω (x + y) z = alternating_bilinear_form_siegel_parabolic_covering Ω x z + alternating_bilinear_form_siegel_parabolic_covering Ω y z := by simp [alternating_bilinear_form_siegel_parabolic_covering]
theorem sesquilinear_form_add_right_torus_fourier_theta_series : alternating_bilinear_form_siegel_parabolic_covering Ω x (y + z) = alternating_bilinear_form_siegel_parabolic_covering Ω x y + alternating_bilinear_form_siegel_parabolic_covering Ω x z := by simp [alternating_bilinear_form_siegel_parabolic_covering, mulVec_add]
theorem sesquilinear_form_smul_left_torus_fourier_theta_series : alternating_bilinear_form_siegel_parabolic_covering Ω (c • x) y = c * alternating_bilinear_form_siegel_parabolic_covering Ω x y := by simp [alternating_bilinear_form_siegel_parabolic_covering]
theorem sesquilinear_form_smul_right : alternating_bilinear_form_siegel_parabolic_covering Ω x (c • y) = c * alternating_bilinear_form_siegel_parabolic_covering Ω x y := by simp [alternating_bilinear_form_siegel_parabolic_covering, mulVec_smul]
theorem sesquilinear_form_zero_left : alternating_bilinear_form_siegel_parabolic_covering Ω 0 y = 0 := by simp [alternating_bilinear_form_siegel_parabolic_covering]
theorem sesquilinear_form_zero_right : alternating_bilinear_form_siegel_parabolic_covering Ω x 0 = 0 := by simp [alternating_bilinear_form_siegel_parabolic_covering]
theorem sesquilinear_form_matrix_transform (a : Matrix ι ι ℂ) : alternating_bilinear_form_siegel_parabolic_covering Ω (a *ᵥ x) (a *ᵥ y) = x ⬝ᵥ (aᵀ * map_ofReal_formula Ω * a) *ᵥ y := by
  unfold alternating_bilinear_form_siegel_parabolic_covering; rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec x, vecMul_transpose]
end
theorem sesquilinear_form_integer_valued (Ω : Matrix ι ι ℤ) {x y : ι → ℂ} (hx : x ∈ three_way_index_sum_type ι) (hy : y ∈ three_way_index_sum_type ι) : ∃ n : ℤ, alternating_bilinear_form_siegel_parabolic_covering Ω x y = n := by
  obtain ⟨m, rfl⟩ := hx
  obtain ⟨m', h⟩ := matrix_preserves_lattice_torus_fourier_theta_series Ω hy
  exact ⟨m ⬝ᵥ m', by unfold alternating_bilinear_form_siegel_parabolic_covering; rw [← h]; simp [dotProduct, int_vec_to_complex_entry]⟩
theorem sesquilinear_form_real_valued (Ω : Matrix ι ι ℤ) {x y : ι → ℂ} (hx : is_real_vector x) (hy : is_real_vector y) : (alternating_bilinear_form_siegel_parabolic_covering Ω x y).im = 0 := by
  rw [hx.eq, hy.eq, alternating_bilinear_form_siegel_parabolic_covering, ← ofReal_conj_compatibility, real_matrix_vec_mul_compat_complex]; simp [dotProduct, construct_H_from_e]
structure complex_structure_matrix (Ω : Matrix ι ι ℤ) : Prop where
  ad_L_anticommutes_with : Ωᵀ = -Ω
  sq : Ω * Ω = -1
theorem complex_structure_matrix.special_perm_commutes_with_product {Ω : Matrix ι ι ℤ} (h : complex_structure_matrix Ω) (x y : ι → ℂ) : alternating_bilinear_form_siegel_parabolic_covering Ω x y + alternating_bilinear_form_siegel_parabolic_covering Ω y x = 0 := by
  unfold alternating_bilinear_form_siegel_parabolic_covering
  rw [dotProduct_mulVec y, ← mulVec_transpose, ← int_to_complex_matrix_transpose, h.ad_L_anticommutes_with, map_neg, neg_mulVec, dotProduct_comm]; simp
theorem complex_structure_matrix.dual_rep {Ω : Matrix ι ι ℤ} (h : complex_structure_matrix Ω) (x y : ι → ℂ) : alternating_bilinear_form_siegel_parabolic_covering Ω x (map_ofReal_formula (-Ω) *ᵥ y) = x ⬝ᵥ y := by
  unfold alternating_bilinear_form_siegel_parabolic_covering; rw [mulVec_mulVec, ← map_mul, mul_neg, h.sq]; simp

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
theorem poly_gaussian_kernel (Ω : Matrix ι ι ℤ) (x : ι → ℂ) : holomorphic_function fun y => ex (-alternating_bilinear_form_siegel_parabolic_covering Ω x y / 2) := by
  convert poly_exponential_dot_product (x ᵥ* map_ofReal_formula Ω) (-1 / 2) using 3
  rw [alternating_bilinear_form_siegel_parabolic_covering, dotProduct_mulVec]; ring
theorem convolution_zero_vector {h : ℂ → ℂ} (hd : Differentiable ℂ h) (h0 : ∀ x : ℝ, h x = 0) (z : ℂ) : h z = 0 := by
  have : h = fun _ => 0 := by
    refine AnalyticOnNhd.eq_of_frequently_eq (z₀ := 0) (fun x _ => hd.analyticAt x) analyticOnNhd_const ?_
    have ht : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[≠] 0) (𝓝[≠] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((continuous_ofReal.tendsto' 0 0 rfl).mono_left nhdsWithin_le_nhds)
        (eventually_nhdsWithin_of_forall fun x hx => by simpa using hx)
    exact ht.frequently (Frequently.of_forall h0)
  rw [this]
theorem holomorphic_function.poly_eq_zero_on_dense {ι : Type} {f : (ι → ℂ) → ℂ} (h : holomorphic_function f) (h0 : ∀ y, is_real_vector y → f y = 0) (y : ι → ℂ) : f y = 0 := by
  have := convolution_zero_vector (h.2 (construct_H_from_e fun i => (y i).re) (construct_H_from_e fun i => (y i).im)) (fun x => h0 _ fun i => by simp [construct_H_from_e]) I
  convert this using 2
  ext i; apply Complex.ext <;> simp [construct_H_from_e]
omit [DecidableEq ι] in
theorem holomorphic_function.poly_eq_on_dense {f f' : (ι → ℂ) → ℂ} (h : holomorphic_function f) (h' : holomorphic_function f') (h0 : ∀ y, has_rational_scaling y → f y = f' y) (y : ι → ℂ) :
    f y = f' y := by
  have := (h.add ((poly_const_torus_fourier_theta_series (-1)).mul h')).poly_eq_zero_on_dense (fun y hy => by
    have : f y = f' y := closed_set_extension_torus_fourier_theta_series (isClosed_eq h.1 h'.1) h0 hy
    rw [this]; ring) y
  linear_combination this

def L (Ω : Matrix ι ι ℤ) (x : ι → ℂ) : ((ι → ℂ) → ℂ) →ₗ[ℂ] ((ι → ℂ) → ℂ) where
  toFun f y := ex (-alternating_bilinear_form_siegel_parabolic_covering Ω x y / 2) * f (y + x)
  map_add' f f' := by ext y; simp [mul_add]
  map_smul' c f := by ext y; simp [mul_left_comm]
theorem L_apply_x (Ω : Matrix ι ι ℤ) (x : ι → ℂ) (f : (ι → ℂ) → ℂ) (y : ι → ℂ) :
    L Ω x f y = ex (-alternating_bilinear_form_siegel_parabolic_covering Ω x y / 2) * f (y + x) := rfl
theorem L_zero_is_identity (Ω : Matrix ι ι ℤ) (f : (ι → ℂ) → ℂ) : L Ω 0 f = f := by ext y; simp [L_apply_x, sesquilinear_form_zero_left, complex_exponential_at_zero_equals_one]
theorem L_composition_law {Ω : Matrix ι ι ℤ} (h : complex_structure_matrix Ω) (x x' : ι → ℂ) (f : (ι → ℂ) → ℂ) :
    L Ω x (L Ω x' f) = ex (alternating_bilinear_form_siegel_parabolic_covering Ω x x' / 2) • L Ω (x + x') f := by
  ext y
  simp only [L_apply_x, Pi.smul_apply, smul_eq_mul, ← mul_assoc, ← exp_addition_formula, add_assoc, sesquilinear_form_add_left_torus_fourier_theta_series, sesquilinear_form_add_right_torus_fourier_theta_series]
  congr 2; linear_combination (-1 / 2) * h.special_perm_commutes_with_product x x'
theorem L_injective {Ω : Matrix ι ι ℤ} (x : ι → ℂ) {f : (ι → ℂ) → ℂ} (hf : f ≠ 0) : L Ω x f ≠ 0 := by
  intro h; apply hf; ext y
  have := congrFun h (y - x)
  simpa [L_apply_x, complex_exp_ne_zero_torus_fourier_theta_series] using this
def stabilizer_of_coloring (Ω : Matrix ι ι ℤ) (f : (ι → ℂ) → ℂ) (v : ι → ℂ) : Prop := ∀ y, f (y + v) = ex (-alternating_bilinear_form_siegel_parabolic_covering Ω v y / 2) * f y
def theta_submodule (Ω : Matrix ι ι ℤ) (J : Matrix ι ι ℝ) : Submodule ℂ ((ι → ℂ) → ℂ) where
  carrier := {f | holomorphic_function f ∧ ∀ v, real_cast_bound_at_level J *ᵥ v = I • v → stabilizer_of_coloring Ω f v}
  zero_mem' := ⟨poly_const_torus_fourier_theta_series 0, fun _ _ _ => by simp⟩
  add_mem' h h' := ⟨h.1.add h'.1, fun v boolean_component_weight y => by simp [h.2 v boolean_component_weight y, h'.2 v boolean_component_weight y, mul_add]⟩
  smul_mem' c f h := ⟨(poly_const_torus_fourier_theta_series c).mul h.1, fun v boolean_component_weight y => by simp [h.2 v boolean_component_weight y, mul_left_comm]⟩
theorem L_preserves_theta_submodule {Ω : Matrix ι ι ℤ} (h : complex_structure_matrix Ω) {J : Matrix ι ι ℝ} {f : (ι → ℂ) → ℂ} (hf : f ∈ theta_submodule Ω J) (x : ι → ℂ) :
    L Ω x f ∈ theta_submodule Ω J := by
  refine ⟨(poly_gaussian_kernel Ω x).mul (hf.1.comp LinearMap.id x), fun v boolean_component_weight y => ?_⟩
  rw [L_apply_x, L_apply_x, add_right_comm, hf.2 v boolean_component_weight]
  simp only [← mul_assoc, ← exp_addition_formula, sesquilinear_form_add_right_torus_fourier_theta_series]
  congr 2; linear_combination (-1 / 2) * h.special_perm_commutes_with_product x v
theorem pullback_preserves_function_class_torus_fourier_theta_series {Ω : Matrix ι ι ℤ} {J J' : Matrix ι ι ℝ} {a : Matrix ι ι ℂ} (ha : aᵀ * map_ofReal_formula Ω * a = map_ofReal_formula Ω)
    (left_kernel_of_one_minus_eps : a * real_cast_bound_at_level J = real_cast_bound_at_level J' * a) {f : (ι → ℂ) → ℂ} (hf : f ∈ theta_submodule Ω J') : (fun y => f (a *ᵥ y)) ∈ theta_submodule Ω J := by
  refine ⟨by simpa using hf.1.comp a.mulVecLin 0, fun v boolean_component_weight y => ?_⟩
  have := hf.2 (a *ᵥ v) (by rw [mulVec_mulVec, ← left_kernel_of_one_minus_eps, ← mulVec_mulVec, boolean_component_weight, mulVec_smul]) (a *ᵥ y)
  rw [sesquilinear_form_matrix_transform, ha] at this
  simpa [mulVec_add, alternating_bilinear_form_siegel_parabolic_covering] using this
theorem operator_composition_under_linear_map {Ω : Matrix ι ι ℤ} {a : Matrix ι ι ℂ} (ha : aᵀ * map_ofReal_formula Ω * a = map_ofReal_formula Ω) (f : (ι → ℂ) → ℂ) (x y : ι → ℂ) :
    L Ω x (fun y => f (a *ᵥ y)) y = L Ω (a *ᵥ x) f (a *ᵥ y) := by
  rw [L_apply_x, L_apply_x, sesquilinear_form_matrix_transform, ha, mulVec_add]; rfl
theorem iterate_R_ge_two {Ω : Matrix ι ι ℤ} (h : complex_structure_matrix Ω) {f : (ι → ℂ) → ℂ} (hf : f ≠ 0) {v w : ι → ℂ}
    (boolean_component_weight : ∀ c : ℂ, stabilizer_of_coloring Ω f (c • v)) (hw : stabilizer_of_coloring Ω f w) : alternating_bilinear_form_siegel_parabolic_covering Ω v w = 0 := by
  by_contra h0
  obtain ⟨y, hy⟩ := Function.ne_iff.1 hf
  set c := (2 * alternating_bilinear_form_siegel_parabolic_covering Ω v w)⁻¹ with hc
  have h1 := hw (y + c • v)
  rw [add_right_comm, boolean_component_weight c, boolean_component_weight c, hw, ← mul_assoc, ← mul_assoc, ← exp_addition_formula, ← exp_addition_formula] at h1
  obtain ⟨n, hn⟩ := ex_eq_ad_exp (mul_right_cancel₀ hy h1)
  simp only [sesquilinear_form_add_right_torus_fourier_theta_series, sesquilinear_form_smul_left_torus_fourier_theta_series, sesquilinear_form_smul_right] at hn
  have h2 : c * alternating_bilinear_form_siegel_parabolic_covering Ω v w = 1 / 2 := by rw [hc]; field_simp
  have h3 : ((2 * n : ℤ) : ℂ) = ((-1 : ℤ) : ℂ) := by
    push_cast; linear_combination -2 * hn - 2 * h2 + c * h.special_perm_commutes_with_product v w
  have := Int.cast_injective h3
  omega

end matrix_quadratic_form_bounds.torus_fourier_theta_series
