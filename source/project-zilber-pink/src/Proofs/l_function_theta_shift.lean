import Proofs.complexified_matrix_symplectic
set_option autoImplicit false

noncomputable section
namespace matrix_quadratic_form_bounds.torus_fourier_theta_series
open Matrix Complex
variable {ι : Type} [Fintype ι] [DecidableEq ι] {Ω : Matrix ι ι ℤ} {σ : ℂ ≃+* ℂ}
  {χ χ' : (ι → ℤ) → ℂ} {J J' : Matrix ι ι ℝ} {Θ tiling_type : (ι → ℂ) → ℂ} {u : ℕ → Matrix ι ι ℤ}

theorem theta_structure_torus_fourier_theta_series.l_function_shift_integer (D : theta_structure_torus_fourier_theta_series Ω χ J Θ) (x : ι → ℂ) (m : ι → ℤ) :
    L Ω (x + cast_vec_int_to_rat m) Θ = (ex (-alternating_bilinear_form_siegel_parabolic_covering Ω x (cast_vec_int_to_rat m) / 2) * χ m) • L Ω x Θ := by
  have := L_composition_law D.form x (cast_vec_int_to_rat m) Θ
  rw [D.law, map_smul] at this
  rw [mul_smul, this, smul_smul, ← exp_addition_formula, neg_div, neg_add_cancel, complex_exponential_at_zero_equals_one, one_smul]
theorem theta_structure_torus_fourier_theta_series.l_function_periodic_even (D : theta_structure_torus_fourier_theta_series Ω χ J Θ) {N : ℕ} {x v : ι → ℂ} (hx : (N : ℂ) • x ∈ three_way_index_sum_type ι) (boolean_component_weight : v ∈ three_way_index_sum_type ι) :
    L Ω (x + (2 * N : ℂ) • v) Θ = L Ω x Θ := by
  obtain ⟨n, hn⟩ := sesquilinear_form_integer_valued Ω hx boolean_component_weight
  obtain ⟨m, hm⟩ := nat_scalar_preserves_lattice N boolean_component_weight
  rw [mul_smul, two_smul, ← hm, ← map_add, D.l_function_shift_integer, D.chi_double_is_one, map_add, sesquilinear_form_add_right_torus_fourier_theta_series, hm, sesquilinear_form_smul_right, ← sesquilinear_form_smul_left_torus_fourier_theta_series, hn,
    ex_periodic_mod_two (b := 0) (-n) (by push_cast; ring), complex_exponential_at_zero_equals_one, one_mul, one_smul]
theorem theta_structure_torus_fourier_theta_series.l_function_matrix_equiv (D : theta_structure_torus_fourier_theta_series Ω χ J Θ) {N N' : ℕ} {X Y : Matrix ι ι ℤ} (h : congruent_mod_n N' X Y) (hd : 2 * N ^ 2 ∣ N')
    {x : ι → ℂ} (hx : (N : ℂ) • x ∈ three_way_index_sum_type ι) : L Ω (map_ofReal_formula X *ᵥ x) Θ = L Ω (map_ofReal_formula Y *ᵥ x) Θ := by
  obtain ⟨v, boolean_component_weight, e⟩ := h.congruent_mod_implies_quadratic_form_approx_2N hd hx
  rw [e, D.l_function_periodic_even (scalar_matrix_commute_lattice Y hx) boolean_component_weight]
theorem divisibility_double_square {N N' : ℕ} (h : N ∣ N') : 2 * N ^ 2 ∣ 2 * N' ^ 2 := Nat.mul_dvd_mul_left 2 (pow_dvd_pow_of_dvd h 2)
theorem lattice_closed_under_addition_torus_fourier_theta_series {c : ℂ} {x y : ι → ℂ} (hx : c • x ∈ three_way_index_sum_type ι) (hy : c • y ∈ three_way_index_sum_type ι) : c • (x + y) ∈ three_way_index_sum_type ι := by
  rw [smul_add]; exact add_mem hx hy
def Val (σ : ℂ ≃+* ℂ) (Θ tiling_type : (ι → ℂ) → ℂ) (u : ℕ → Matrix ι ι ℤ) (κ : ℂ) : Prop :=
  κ ≠ 0 ∧ ∀ N N' : ℕ, 0 < N' → 2 * N ^ 2 ∣ N' → ∀ y, (N : ℂ) • y ∈ three_way_index_sum_type ι → σ (Θ y) = κ * tiling_type (map_ofReal_formula (u N') *ᵥ y)
def matrix_entrywise_polynomial_growth_bound (Ω : Matrix ι ι ℤ) (σ : ℂ ≃+* ℂ) (Θ tiling_type : (ι → ℂ) → ℂ) (u : ℕ → Matrix ι ι ℤ) (N : ℕ) (y y' : ι → ℂ) (c : ℂ) : Prop :=
  ∀ x, (N : ℂ) • x ∈ three_way_index_sum_type ι → σ (L Ω x Θ y) = c * L Ω (map_ofReal_formula (u (2 * N ^ 2)) *ᵥ x) tiling_type y'
variable {N : ℕ} {y y' : ι → ℂ} {c κ : ℂ}
theorem Val.pm (h : Val σ Θ tiling_type u κ) (hN : 0 < N) : matrix_entrywise_polynomial_growth_bound Ω σ Θ tiling_type u N 0 0 κ := fun x hx => by
  simpa [L_apply_x, sesquilinear_form_zero_right, complex_exponential_at_zero_equals_one] using h.2 N _ (by positivity) dvd_rfl x hx
theorem matrix_entrywise_polynomial_growth_bound.at (p : matrix_entrywise_polynomial_growth_bound Ω σ Θ tiling_type u N y y' c) (h : spectral_data_structure_torus_fourier_theta_series Ω σ Θ tiling_type u) (D' : theta_structure_torus_fourier_theta_series Ω χ' J' tiling_type) (hN : 0 < N) {M M' : ℕ}
    (hd : M ∣ N) (h0 : 0 < M') (hd' : 2 * M ^ 2 ∣ M') {x : ι → ℂ} (hx : (M : ℂ) • x ∈ three_way_index_sum_type ι) :
    σ (L Ω x Θ y) = c * L Ω (map_ofReal_formula (u M') *ᵥ x) tiling_type y' := by
  rw [p x (divisor_scalar_preserves_lattice hd hx), ← D'.l_function_matrix_equiv (h.galois_equivariant_pair_implies_approx_sequence _ _ (by positivity) (divisibility_double_square hd)) dvd_rfl hx,
    D'.l_function_matrix_equiv (h.galois_equivariant_pair_implies_approx_sequence _ _ h0 hd') dvd_rfl hx]
theorem matrix_entrywise_polynomial_growth_bound.divisibility_lift_from_elements (p : matrix_entrywise_polynomial_growth_bound Ω σ Θ tiling_type u N y y' c) (h : spectral_data_structure_torus_fourier_theta_series Ω σ Θ tiling_type u) (D' : theta_structure_torus_fourier_theta_series Ω χ' J' tiling_type) (hN : 0 < N) {M : ℕ}
    (hd : M ∣ N) : matrix_entrywise_polynomial_growth_bound Ω σ Θ tiling_type u M y y' c := fun _ hx =>
  p.at h D' hN hd (by have := Nat.pos_of_dvd_of_pos hd hN; positivity) dvd_rfl hx
theorem matrix_entrywise_polynomial_growth_bound.bracket_scaled (p : matrix_entrywise_polynomial_growth_bound Ω σ Θ tiling_type u N y y' c) (h : spectral_data_structure_torus_fourier_theta_series Ω σ Θ tiling_type u) (F : complex_structure_matrix Ω) (hN : 0 < N) {t x : ι → ℂ}
    (ht : (N : ℂ) • t ∈ three_way_index_sum_type ι) (hx : (N : ℂ) • x ∈ three_way_index_sum_type ι) : σ (L Ω t (L Ω x Θ) y) =
      c * L Ω (map_ofReal_formula (u (2 * N ^ 2)) *ᵥ t) (L Ω (map_ofReal_formula (u (2 * N ^ 2)) *ᵥ x) tiling_type) y' := by
  have e : ∀ a b, alternating_bilinear_form_siegel_parabolic_covering Ω a b = -alternating_bilinear_form_siegel_parabolic_covering Ω b a := fun a b => eq_neg_of_add_eq_zero_left (F.special_perm_commutes_with_product a b)
  rw [L_composition_law F, L_composition_law F, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, map_mul, p _ (lattice_closed_under_addition_torus_fourier_theta_series ht hx), e t, e (_ *ᵥ t),
    h.spectral_data_preserves_quadratic_form (by positivity) dvd_rfl hx ht, mulVec_add, mul_left_comm]
theorem matrix_entrywise_polynomial_growth_bound.transpose_2 (p : matrix_entrywise_polynomial_growth_bound Ω σ Θ tiling_type u N y y' c) (h : spectral_data_structure_torus_fourier_theta_series Ω σ Θ tiling_type u) (F : complex_structure_matrix Ω) (hN : 0 < N) {t : ι → ℂ}
    (ht : (N : ℂ) • t ∈ three_way_index_sum_type ι) : matrix_entrywise_polynomial_growth_bound Ω σ Θ tiling_type u N (y + t) (y' + map_ofReal_formula (u (2 * N ^ 2)) *ᵥ t)
      (c * ex (-alternating_bilinear_form_siegel_parabolic_covering Ω (map_ofReal_formula (u (2 * N ^ 2)) *ᵥ t) y' / 2) / σ (ex (-alternating_bilinear_form_siegel_parabolic_covering Ω t y / 2))) := fun x hx => by
  have := p.bracket_scaled h F hN ht hx
  rw [L_apply_x, L_apply_x _ (_ *ᵥ t), map_mul] at this
  rw [div_mul_eq_mul_div, eq_div_iff ((map_ne_zero σ).2 (complex_exp_ne_zero_torus_fourier_theta_series _)), mul_comm, this, mul_assoc]
theorem matrix_entrywise_polynomial_growth_bound.shift (p : matrix_entrywise_polynomial_growth_bound Ω σ Θ tiling_type u (2 * N) y y' c) (D' : theta_structure_torus_fourier_theta_series Ω χ' J' tiling_type) {v : ι → ℂ} (boolean_component_weight : v ∈ three_way_index_sum_type ι) :
    matrix_entrywise_polynomial_growth_bound Ω σ Θ tiling_type u (2 * N) y (y' + (2 * N : ℂ) • v) (c * ex (-(N * alternating_bilinear_form_siegel_parabolic_covering Ω v y'))) := fun x hx => by
  obtain ⟨n, hn⟩ := sesquilinear_form_integer_valued Ω boolean_component_weight (scalar_matrix_commute_lattice (u (2 * (2 * N) ^ 2)) hx)
  rw [p x hx]
  generalize map_ofReal_formula _ *ᵥ x = z at hn
  rw [L_apply_x, L_apply_x, add_right_comm, mul_smul, D'.joint_step_measure (nat_scalar_preserves_lattice N boolean_component_weight), mul_assoc c, ← mul_assoc (ex _) (ex _),
    ← mul_assoc (_ * _) (ex _), ← exp_addition_formula, ← exp_addition_formula]
  congr 2
  refine ex_periodic_mod_two (-n) ?_
  simp only [sesquilinear_form_add_right_torus_fourier_theta_series, sesquilinear_form_smul_left_torus_fourier_theta_series, sesquilinear_form_smul_right] at hn ⊢
  push_cast at hn ⊢
  linear_combination -hn + N * D'.form.special_perm_commutes_with_product z v

def periodic_multiplicative_function_existence (Ω : Matrix ι ι ℤ) (σ : ℂ ≃+* ℂ) (Θ tiling_type : (ι → ℂ) → ℂ) (u : ℕ → Matrix ι ι ℤ) (f : (ι → ℂ) → ℂ) : Prop :=
  ∃ f', holomorphic_function f' ∧ ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ N : ℕ, N₀ ∣ N → 0 < N → (∀ y y' c, matrix_entrywise_polynomial_growth_bound Ω σ Θ tiling_type u N y y' c → matrix_entrywise_polynomial_growth_bound Ω σ f f' u N y y' c) ∧
    ∀ y, (N : ℂ) • y ∈ three_way_index_sum_type ι → ∀ v ∈ three_way_index_sum_type ι, f' (y + (2 * N : ℂ) • v) = f' y
theorem spectral_data_structure_torus_fourier_theta_series.cross_annihilation_identity (h : spectral_data_structure_torus_fourier_theta_series Ω σ Θ tiling_type u) (D : theta_structure_torus_fourier_theta_series Ω χ' J' tiling_type) {f : (ι → ℂ) → ℂ}
    (hf : f ∈ Submodule.span ℂ {f | ∃ x, has_rational_scaling x ∧ f = L Ω x Θ}) : periodic_multiplicative_function_existence Ω σ Θ tiling_type u f := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨x, ⟨d, hd, hx⟩, rfl⟩ := hf
    have hx' := scalar_matrix_commute_lattice (u (2 * d ^ 2)) hx
    refine ⟨_, (L_preserves_theta_submodule D.form D.jet_implies (map_ofReal_formula (u (2 * d ^ 2)) *ᵥ x)).1, d, hd, fun N h1 hN =>
      ⟨fun y y' c p t ht => ?_, fun y hy v boolean_component_weight => ?_⟩⟩
    · rw [p.bracket_scaled h D.form hN ht (divisor_scalar_preserves_lattice h1 hx), D.l_function_matrix_equiv (h.galois_equivariant_pair_implies_approx_sequence _ _ (by positivity) (divisibility_double_square h1)) dvd_rfl hx]
    · obtain ⟨n, hn⟩ := sesquilinear_form_integer_valued Ω (divisor_scalar_preserves_lattice h1 hx') boolean_component_weight
      rw [L_apply_x, L_apply_x, add_right_comm, D.affine_transform (lattice_closed_under_addition_torus_fourier_theta_series hy (divisor_scalar_preserves_lattice h1 hx')) boolean_component_weight]
      congr 1
      refine (ex_periodic_mod_two n ?_).symm
      simp only [sesquilinear_form_add_right_torus_fourier_theta_series, sesquilinear_form_smul_left_torus_fourier_theta_series, sesquilinear_form_smul_right] at hn ⊢
      linear_combination hn
  | zero => exact ⟨0, poly_const_torus_fourier_theta_series 0, 1, one_pos, fun N _ _ => ⟨fun _ _ _ _ _ _ => by simp, by simp⟩⟩
  | add f g _ _ h h' =>
    obtain ⟨f', hf', N₀, h0, h⟩ := h
    obtain ⟨g', hg', N₁, h1, h'⟩ := h'
    refine ⟨f' + g', hf'.add hg', N₀ * N₁, by positivity, fun N a b => ?_⟩
    obtain ⟨p, q⟩ := h N ((Dvd.intro _ rfl).trans a) b
    obtain ⟨p', q'⟩ := h' N ((Dvd.intro_left _ rfl).trans a) b
    exact ⟨fun y y' c r x hx => by simp only [Pi.add_apply, map_add, p y y' c r x hx, p' y y' c r x hx, mul_add],
      fun y hy v boolean_component_weight => by simp only [Pi.add_apply, q y hy v boolean_component_weight, q' y hy v boolean_component_weight]⟩
  | smul a f _ h =>
    obtain ⟨f', hf', N₀, h0, h⟩ := h
    refine ⟨σ a • f', (poly_const_torus_fourier_theta_series _).mul hf', N₀, h0, fun N a b => ?_⟩
    obtain ⟨p, q⟩ := h N a b
    exact ⟨fun y y' c r x hx => by
      simp only [map_smul, Pi.smul_apply, smul_eq_mul, map_mul, p y y' c r x hx, mul_left_comm],
      fun y hy v boolean_component_weight => by simp only [Pi.smul_apply, q y hy v boolean_component_weight]⟩

theorem transfer_multiplicative_relation {χ₁ χ₂ chi_fn chi_two : (ι → ℤ) → ℂ} {J₁ J₂ J₁' j_matrix : Matrix ι ι ℝ} {hp_decomp h_witness_97 f_aux h_functional : (ι → ℂ) → ℂ}
    {u₁ sum_problem_instance_parameters : ℕ → Matrix ι ι ℤ} (D₁ : theta_structure_torus_fourier_theta_series Ω χ₁ J₁ hp_decomp) (D₂ : theta_structure_torus_fourier_theta_series Ω χ₂ J₂ h_witness_97) (D₁' : theta_structure_torus_fourier_theta_series Ω chi_fn J₁' f_aux)
    (D₂' : theta_structure_torus_fourier_theta_series Ω chi_two j_matrix h_functional) (h₁ : spectral_data_structure_torus_fourier_theta_series Ω σ hp_decomp f_aux u₁) (h₂ : spectral_data_structure_torus_fourier_theta_series Ω σ h_witness_97 h_functional sum_problem_instance_parameters) {κ₁ κ₂ : ℂ}
    (v₁ : Val σ hp_decomp f_aux u₁ κ₁) (v₂ : Val σ h_witness_97 h_functional sum_problem_instance_parameters κ₂) {A B : Matrix ι ι ℤ} {D : ℕ} (hD : 0 < D)
    (hA : Aᵀ * Ω * A = ((D : ℤ) ^ 2) • Ω) (left_kernel_of_one_minus_eps : over_morphism_component_properties A * J₁ = J₂ * over_morphism_component_properties A) (hB : Bᵀ * Ω * B = ((D : ℤ) ^ 2) • Ω)
    (link : ∀ N, 0 < N → congruent_mod_n N (sum_problem_instance_parameters N * A) (B * u₁ N)) : ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ (N : ℕ) y y' c, 0 < N →
      matrix_entrywise_polynomial_growth_bound Ω σ hp_decomp f_aux u₁ (N * N₀) y y' c →
      matrix_entrywise_polynomial_growth_bound Ω σ h_witness_97 h_functional sum_problem_instance_parameters N ((D : ℂ)⁻¹ • map_ofReal_formula A *ᵥ y) ((D : ℂ)⁻¹ • map_ofReal_formula B *ᵥ y') (c * κ₂ / κ₁) := by
  have hF := D₁.form
  have h0 : (D : ℂ) ≠ 0 := by exact_mod_cast hD.ne'
  have ha := scaled_matrix_preserves_complex_bilinear_form hD hA
  have hβ := scaled_matrix_preserves_complex_bilinear_form hD hB
  simp only [← smul_mulVec]
  set a := (D : ℂ)⁻¹ • map_ofReal_formula A with block_sign_matrix
  set β := (D : ℂ)⁻¹ • map_ofReal_formula B with h_le_min
  obtain ⟨i_two_ge_one, inv_gamma_mul_eq_one⟩ := symplectic_inverse_bound hF ha
  have h_matrix_identity_4 : -(map_ofReal_formula Ω * aᵀ * map_ofReal_formula Ω) = (D : ℂ)⁻¹ • map_ofReal_formula (-(Ω * Aᵀ * Ω)) := by simp [block_sign_matrix, int_to_complex_matrix_transpose]
  rw [h_matrix_identity_4] at i_two_ge_one inv_gamma_mul_eq_one
  generalize -(Ω * Aᵀ * Ω) = A' at i_two_ge_one inv_gamma_mul_eq_one
  set a' := (D : ℂ)⁻¹ • map_ofReal_formula A' with h_a_def
  have ha' : a'ᵀ * map_ofReal_formula Ω * a' = map_ofReal_formula Ω := by
    calc a'ᵀ * map_ofReal_formula Ω * a' = (a * a')ᵀ * map_ofReal_formula Ω * (a * a') := by
          conv_lhs => rw [← ha]
          rw [transpose_mul]; simp only [mul_assoc]
      _ = _ := by rw [inv_gamma_mul_eq_one]; simp
  have a_sq_le_j : a * real_cast_bound_at_level J₁ = real_cast_bound_at_level J₂ * a := by
    rw [block_sign_matrix, smul_mul_assoc, mul_smul_comm, ← ofReal_conj_compatibility, ← map_mul, ← map_mul, left_kernel_of_one_minus_eps]
  have h_frobenius_comm : a' * real_cast_bound_at_level J₂ = real_cast_bound_at_level J₁ * a' := by
    rw [← mul_one (a' * _), ← inv_gamma_mul_eq_one, ← mul_assoc, mul_assoc a', ← a_sq_le_j, ← mul_assoc, i_two_ge_one, one_mul]
  have hp := D₂.proj (pullback_preserves_function_class_torus_fourier_theta_series ha' h_frobenius_comm D₁.jet_implies) (fun h => D₁.ne (funext fun y => by
      simpa [i_two_ge_one] using congrFun h (a *ᵥ y))) hD (fun m => funext fun y => by
    have : a' *ᵥ cast_vec_int_to_rat (((2 * D : ℕ) : ℤ) • m) = cast_vec_int_to_rat (A' *ᵥ m + A' *ᵥ m) := by
      rw [int_vec_to_complex_smul, h_a_def, mulVec_smul, smul_mulVec, smul_smul, int_matrix_vec_mul_compat_complex, map_add, ← two_smul ℂ]
      congr 1; push_cast; field_simp
    rw [operator_composition_under_linear_map ha', this, D₁.law, D₁.chi_double_is_one, one_smul])
  obtain ⟨G, hG, N₀, hN₀, hrel⟩ := h₁.cross_annihilation_identity D₁' (f := fun y => h_witness_97 (a *ᵥ y)) (by
    have := Submodule.apply_mem_span_image_of_mem_span (LinearMap.funLeft ℂ ℂ fun y => a *ᵥ y) hp
    refine Submodule.span_mono ?_ this
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    refine ⟨a' *ᵥ x, by rw [h_a_def, smul_mulVec]; exact (hx.mul _).bounded_div_instance hD, funext fun y => ?_⟩
    rw [LinearMap.funLeft_apply, operator_composition_under_linear_map ha', mulVec_mulVec, i_two_ge_one, one_mulVec])
  obtain ⟨w, -, hw⟩ := h₁.action_preserves_membership D₁'
  have cubic_diophantine_bound_for_helper_fn : G = (κ₂ / κ₁) • fun y => h_functional (β *ᵥ y) := by
    refine funext (holomorphic_function.poly_eq_on_dense hG ((poly_const_torus_fourier_theta_series _).mul (by simpa using D₂'.jet_implies.1.comp β.mulVecLin 0)) fun t ht => ?_)
    obtain ⟨N, hN, ht⟩ := ht.bounded_div_instance hD
    replace ht := divisor_scalar_preserves_lattice (Dvd.intro N₀ rfl) ht
    have hN' : 0 < N * N₀ := by positivity
    have c : 0 < 2 * (N * N₀) ^ 2 := by positivity
    have ht' : ((N * N₀ : ℕ) : ℂ) • t ∈ three_way_index_sum_type ι := by
      have := nat_scalar_preserves_lattice D ht; rwa [smul_comm, smul_inv_smul₀ h0] at this
    obtain ⟨r1, r2⟩ := hrel _ (Dvd.intro_left _ rfl) hN'
    have e1 := r1 _ _ _ (v₁.pm hN') _ (scalar_matrix_commute_lattice (w (2 * (N * N₀) ^ 2)) ht')
    obtain ⟨v, boolean_component_weight, e⟩ := (zmod_matrix_equiv_iff.2 (by simpa using (hw _ c).2) : congruent_mod_n _ (u₁ _ * w _) 1).congruent_mod_implies_quadratic_form_approx_2N dvd_rfl ht'
    obtain ⟨v', hv', e'⟩ := (zmod_matrix_equiv_iff.2 (by
      rw [map_mul, zmod_matrix_equiv_iff.1 (link _ c), map_mul, mul_assoc, (hw _ c).2, mul_one]) :
        congruent_mod_n (2 * (N * N₀) ^ 2) (sum_problem_instance_parameters (2 * (N * N₀) ^ 2) * A * w (2 * (N * N₀) ^ 2)) B).congruent_mod_implies_quadratic_form_approx_2N dvd_rfl ht
    have e2 := v₂.2 _ _ c dvd_rfl _ (scalar_matrix_commute_lattice A (scalar_matrix_commute_lattice (w (2 * (N * N₀) ^ 2)) ht))
    rw [mulVec_mulVec _ (map_ofReal_formula (sum_problem_instance_parameters _)), mulVec_mulVec _ (_ * _), ← map_mul, ← map_mul, e', D₂'.affine_transform (scalar_matrix_commute_lattice _ ht) hv',
      mulVec_smul, mulVec_smul, mulVec_smul, ← smul_mulVec, ← smul_mulVec] at e2
    simp only [L_apply_x, sesquilinear_form_zero_right, neg_zero, zero_div, complex_exponential_at_zero_equals_one, one_mul, zero_add] at e1
    rw [mulVec_mulVec _ (map_ofReal_formula (u₁ _)), ← map_mul, e, map_one, one_mulVec, r2 _ ht' v boolean_component_weight, e2] at e1
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff v₁.1, e1, mul_comm]
  refine ⟨D * D * N₀, by positivity, fun N y y' c hN p x hx => ?_⟩
  have hN' : 0 < N * (D * D * N₀) := by positivity
  have hz : ((N * (D * D * N₀) : ℕ) : ℂ) • (D : ℂ)⁻¹ • a' *ᵥ x ∈ three_way_index_sum_type ι := by
    have := nat_scalar_preserves_lattice N₀ (scalar_matrix_commute_lattice A' hx)
    rw [h_a_def, smul_mulVec]; simp only [smul_smul] at this ⊢
    convert this using 2; push_cast; field_simp
  have hz' : ((N * (D * D * N₀) : ℕ) : ℂ) • a' *ᵥ x ∈ three_way_index_sum_type ι := by
    have := nat_scalar_preserves_lattice D hz; rwa [smul_comm, smul_inv_smul₀ h0] at this
  have e1 := (hrel _ ((Dvd.intro_left _ rfl).mul_left _) hN').1 _ _ _ p _ hz'
  have e2 := D₂'.l_function_matrix_equiv (link _ (by positivity)) dvd_rfl hz
  rw [map_mul, map_mul, ← mulVec_mulVec, ← mulVec_mulVec, mulVec_smul (map_ofReal_formula A), mulVec_smul (map_ofReal_formula (u₁ _)),
    mulVec_smul (map_ofReal_formula B), ← smul_mulVec, ← smul_mulVec, mulVec_mulVec x a, inv_gamma_mul_eq_one, one_mulVec] at e2
  rw [operator_composition_under_linear_map ha, mulVec_mulVec, inv_gamma_mul_eq_one, one_mulVec, cubic_diophantine_bound_for_helper_fn, map_smul, Pi.smul_apply, operator_composition_under_linear_map hβ, ← e2,
    ← D₂'.l_function_matrix_equiv (h₂.galois_equivariant_pair_implies_approx_sequence _ _ (by positivity) (divisibility_double_square (Dvd.intro _ rfl))) dvd_rfl hx] at e1
  rw [e1, smul_eq_mul]; ring

theorem L_block_diagonal_product (f f' : (ι → ℂ) → ℂ) (x y : ι ⊕ ι → ℂ) :
    L (fromBlocks Ω 0 0 Ω) x (fun y => f (y ∘ .inl) * f' (y ∘ .inr)) y =
      L Ω (x ∘ .inl) f (y ∘ .inl) * L Ω (x ∘ .inr) f' (y ∘ .inr) := by
  rw [L_apply_x, L_apply_x, L_apply_x, bilinear_form_block_decomposition_torus_fourier_theta_series, neg_add, add_div, exp_addition_formula, mul_mul_mul_comm]; rfl
theorem mapMatrix_block_diagonal (a b c d : Matrix ι ι ℤ) : map_ofReal_formula (fromBlocks a b c d) = fromBlocks (map_ofReal_formula a) (map_ofReal_formula b) (map_ofReal_formula c) (map_ofReal_formula d) := by
  ext (i | i) (j | j) <;> rfl
theorem block_multiplicative_iff_componentwise {p p' q q' : ι → ℂ} : matrix_entrywise_polynomial_growth_bound (fromBlocks Ω 0 0 Ω) σ (fun y => Θ (y ∘ .inl) * Θ (y ∘ .inr))
    (fun y => tiling_type (y ∘ .inl) * tiling_type (y ∘ .inr)) (fun N => fromBlocks (u N) 0 0 (u N)) N (Sum.elim p q) (Sum.elim p' q') c ↔
    ∀ x z, (N : ℂ) • x ∈ three_way_index_sum_type ι → (N : ℂ) • z ∈ three_way_index_sum_type ι → σ (L Ω x Θ p) * σ (L Ω z Θ q) =
      c * (L Ω (map_ofReal_formula (u (2 * N ^ 2)) *ᵥ x) tiling_type p' * L Ω (map_ofReal_formula (u (2 * N ^ 2)) *ᵥ z) tiling_type q') := by
  simp only [matrix_entrywise_polynomial_growth_bound, L_block_diagonal_product, mapMatrix_block_diagonal, map_zero, fromBlocks_mulVec, zero_mulVec, add_zero, zero_add, map_mul,
    Sum.elim_comp_inl, Sum.elim_comp_inr]
  refine ⟨fun h x z ⟨m, hm⟩ ⟨n, hn⟩ => h (Sum.elim x z) ⟨Sum.elim m n, ?_⟩, fun h x ⟨m, hm⟩ =>
    h _ _ ⟨m ∘ .inl, funext fun i => congrFun hm (.inl i)⟩ ⟨m ∘ .inr, funext fun i => congrFun hm (.inr i)⟩⟩
  ext (i | i)
  exacts [congrFun hm i, congrFun hn i]
theorem matrix_entrywise_polynomial_growth_bound.height_prod_le {q q' : ι → ℂ} {d : ℂ} (h : matrix_entrywise_polynomial_growth_bound Ω σ Θ tiling_type u N y y' c) (h' : matrix_entrywise_polynomial_growth_bound Ω σ Θ tiling_type u N q q' d) :
    matrix_entrywise_polynomial_growth_bound (fromBlocks Ω 0 0 Ω) σ (fun y => Θ (y ∘ .inl) * Θ (y ∘ .inr)) (fun y => tiling_type (y ∘ .inl) * tiling_type (y ∘ .inr))
      (fun N => fromBlocks (u N) 0 0 (u N)) N (Sum.elim y q) (Sum.elim y' q') (c * d) :=
  block_multiplicative_iff_componentwise.2 fun x z hx hz => by rw [h x hx, h' z hz]; ring
theorem multiplicative_block_decompose {p p' q q' : ι → ℂ} (h : matrix_entrywise_polynomial_growth_bound (fromBlocks Ω 0 0 Ω) σ (fun y => Θ (y ∘ .inl) * Θ (y ∘ .inr))
    (fun y => tiling_type (y ∘ .inl) * tiling_type (y ∘ .inr)) (fun N => fromBlocks (u N) 0 0 (u N)) N (Sum.elim p q) (Sum.elim p' q') c)
    (h1 : ∃ x, (N : ℂ) • x ∈ three_way_index_sum_type ι ∧ L Ω x Θ p ≠ 0) (h2 : ∃ x, (N : ℂ) • x ∈ three_way_index_sum_type ι ∧ L Ω x Θ q ≠ 0) :
    ∃ a b, matrix_entrywise_polynomial_growth_bound Ω σ Θ tiling_type u N p p' a ∧ matrix_entrywise_polynomial_growth_bound Ω σ Θ tiling_type u N q q' b ∧ a * b = c := by
  obtain ⟨x₀, hx, h1⟩ := h1
  obtain ⟨z₀, hz, h2⟩ := h2
  rw [← map_ne_zero σ] at h1 h2
  replace h := block_multiplicative_iff_componentwise.1 h
  refine ⟨c * L Ω (map_ofReal_formula (u (2 * N ^ 2)) *ᵥ z₀) tiling_type q' / σ (L Ω z₀ Θ q), c * L Ω (map_ofReal_formula (u (2 * N ^ 2)) *ᵥ x₀) tiling_type p' / σ (L Ω x₀ Θ p),
    fun x a => ?_, fun z a => ?_, ?_⟩ <;> field_simp
  · linear_combination h x z₀ a hz
  · linear_combination h x₀ z hx a
  · linear_combination -c * h x₀ z₀ hx hz
theorem matrix_entrywise_polynomial_growth_bound.const {c' : ℂ} (h : matrix_entrywise_polynomial_growth_bound Ω σ Θ tiling_type u N y y' c) (h' : matrix_entrywise_polynomial_growth_bound Ω σ Θ tiling_type u N y y' c')
    (h1 : ∃ x, (N : ℂ) • x ∈ three_way_index_sum_type ι ∧ L Ω x Θ y ≠ 0) : c ≠ 0 ∧ c = c' := by
  obtain ⟨x, hx, h1⟩ := h1
  rw [← map_ne_zero σ, h x hx] at h1
  exact ⟨left_ne_zero_of_mul h1, mul_right_cancel₀ (right_ne_zero_of_mul h1) ((h x hx).symm.trans (h' x hx))⟩

end matrix_quadratic_form_bounds.torus_fourier_theta_series
