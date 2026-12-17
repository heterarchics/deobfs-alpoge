import Proofs.complex_exp_torus
set_option autoImplicit false

noncomputable section
namespace matrix_quadratic_form_bounds.torus_fourier_theta_series
open Matrix Complex Filter Topology
variable {ι : Type} [Fintype ι] [DecidableEq ι]

structure theta_structure_torus_fourier_theta_series (Ω : Matrix ι ι ℤ) (χ : (ι → ℤ) → ℂ) (J : Matrix ι ι ℝ) (Θ : (ι → ℂ) → ℂ) : Prop where
  form : complex_structure_matrix Ω
  sq : J * J = -1
  sp : Jᵀ * mem_iterated_kernel_iff Ω + mem_iterated_kernel_iff Ω * J = 0
  prop_to_sign : ∀ m, χ m * χ m = 1
  c_prime_is_valid : Θ ∈ theta_submodule Ω J
  law : ∀ m, L Ω (mv_poly_zero_coeff m) Θ = χ m • Θ
  ne : Θ ≠ 0
  uniq : ∀ f ∈ theta_submodule Ω J, (∀ m, L Ω (mv_poly_zero_coeff m) f = χ m • f) → ∃ c : ℂ, f = c • Θ

variable {Ω : Matrix ι ι ℤ} {χ : (ι → ℤ) → ℂ} {J : Matrix ι ι ℝ} {Θ : (ι → ℂ) → ℂ}

theorem complex_structure_matrix.self (h : complex_structure_matrix Ω) (x : ι → ℂ) : sigma_ratio Ω x x = 0 := by linear_combination (1 / 2) * h.independent_family_Z x x
theorem eigenvalue_shift_characterization {f : (ι → ℂ) → ℂ} {x : ι → ℂ} {c : ℂ} :
    L Ω x f = c • f ↔ ∀ y, f (y + x) = c * ex (sigma_ratio Ω x y / 2) * f y := by
  have key : ∀ y, ex (sigma_ratio Ω x y / 2) * ex (-sigma_ratio Ω x y / 2) = 1 := fun y => by
    rw [← ex_additive_law, ← ex_zero]; congr 1; ring
  refine ⟨fun h y => ?_, fun h => funext fun y => ?_⟩
  · have := congrFun h y
    simp only [L_apply_x, Pi.smul_apply, smul_eq_mul] at this
    linear_combination ex (sigma_ratio Ω x y / 2) * this - f (y + x) * key y
  · simp only [L_apply_x, Pi.smul_apply, smul_eq_mul, h y]
    linear_combination c * f y * key y
theorem J_action_eigenvalue_I (left_kernel_of_one_minus_eps : J * J = -1) (q : ι → ℂ) : frobenius_power_apply J *ᵥ (frobenius_power_apply J *ᵥ q + I • q) = I • (frobenius_power_apply J *ᵥ q + I • q) := by
  rw [mulVec_add, mulVec_mulVec, ← map_mul, left_kernel_of_one_minus_eps, mulVec_smul, smul_add, smul_smul, I_mul_I]
  simp [neg_mulVec, add_comm]

namespace theta_structure_torus_fourier_theta_series
variable (D : theta_structure_torus_fourier_theta_series Ω χ J Θ)
include D
theorem chi_multiplication_rule (m m' : ι → ℤ) : χ m * χ m' = ex (sigma_ratio Ω (mv_poly_zero_coeff m) (mv_poly_zero_coeff m') / 2) * χ (m + m') := by
  have := L_composition_law D.form (mv_poly_zero_coeff m) (mv_poly_zero_coeff m') Θ
  rw [← map_add, D.law, D.law, map_smul, D.law, smul_smul, smul_smul] at this
  rw [mul_comm]; exact smul_left_injective ℂ D.ne this
theorem chi_double_is_one (m : ι → ℤ) : χ (m + m) = 1 := by
  have := D.chi_multiplication_rule m m
  rw [D.prop_to_sign, D.form.self, zero_div, ex_zero, one_mul] at this; exact this.symm
theorem chi_zero_equals_one : χ 0 = 1 := by simpa using D.chi_double_is_one 0
theorem chi_mod_2 (m m' : ι → ℤ) : χ (m + (m' + m')) = χ m := by
  have := D.chi_multiplication_rule m (m' + m')
  obtain ⟨n, hn⟩ := sesquilinear_form_integer_valued Ω (integer_vector_in_lattice m) (integer_vector_in_lattice m')
  rw [D.chi_double_is_one, map_add, sesquilinear_form_add_right_torus_fourier_theta_series, hn, add_self_div_two, exp_int_one] at this
  simpa using this.symm
theorem theta_shift_integer_lattice_theta_function_lattice_shifts (m : ι → ℤ) (y : ι → ℂ) : Θ (y + mv_poly_zero_coeff m) = χ m * ex (sigma_ratio Ω (mv_poly_zero_coeff m) y / 2) * Θ y := eigenvalue_shift_characterization.1 (D.law m) y
theorem joint_step_measure {v : ι → ℂ} (ratio_le_sum_cross : v ∈ three_way_index_sum_type ι) (y : ι → ℂ) : Θ (y + (2 : ℂ) • v) = ex (sigma_ratio Ω v y) * Θ y := by
  obtain ⟨m, rfl⟩ := ratio_le_sum_cross
  rw [two_smul, ← map_add, D.theta_shift_integer_lattice_theta_function_lattice_shifts, D.chi_double_is_one, map_add, sesquilinear_form_add_left_torus_fourier_theta_series, add_self_div_two, one_mul]
theorem affine_transform {N : ℕ} {y v : ι → ℂ} (hy : (N : ℂ) • y ∈ three_way_index_sum_type ι) (ratio_le_sum_cross : v ∈ three_way_index_sum_type ι) : Θ (y + (2 * N : ℂ) • v) = Θ y := by
  obtain ⟨n, hn⟩ := sesquilinear_form_integer_valued Ω ratio_le_sum_cross hy
  rw [mul_smul, D.joint_step_measure (nat_scalar_preserves_lattice N ratio_le_sum_cross), sesquilinear_form_smul_left_torus_fourier_theta_series, ← sesquilinear_form_smul_right, hn, exp_int_one, one_mul]
theorem theta_norm_invariant {y v : ι → ℂ} (hy : is_real_vector y) (ratio_le_sum_cross : v ∈ three_way_index_sum_type ι) : ‖Θ (y + v)‖ = ‖Θ y‖ := by
  have h1 := sesquilinear_form_real_valued Ω (lattice_implies_rational_scaling ratio_le_sum_cross).threshold_count hy
  obtain ⟨m, rfl⟩ := ratio_le_sum_cross
  have h2 : ‖χ m‖ = 1 := by
    have := congrArg norm (D.prop_to_sign m)
    rw [norm_mul, norm_one] at this
    nlinarith [norm_nonneg (χ m)]
  rw [D.theta_shift_integer_lattice_theta_function_lattice_shifts, norm_mul, norm_mul, h2, complex_exp_norm_torus_fourier_theta_series]; simp [h1]
theorem split (y : ι → ℂ) : ∃ r v, is_real_vector r ∧ frobenius_power_apply J *ᵥ v = I • v ∧ y = r + v := by
  refine ⟨approximation_from_matrix_structure_homogeneous_approximation_4 ((fun i => (y i).re) - J *ᵥ fun i => (y i).im), _, real_embedding_is_real_vector _, J_action_eigenvalue_I D.sq (approximation_from_matrix_structure_homogeneous_approximation_4 fun i => (y i).im), ?_⟩
  rw [real_matrix_vec_mul_compat_complex]; ext i; apply Complex.ext <;> simp [approximation_from_matrix_structure_homogeneous_approximation_4]

theorem norm_invariant_implies_integer {p : ι → ℂ} (hp : is_real_vector p) (h : ∀ y, has_rational_scaling y → ‖Θ (y + p)‖ = ‖Θ y‖) (i : ι) : ∃ n : ℤ, p i = n := by
  have hc := D.c_prime_is_valid.1.1
  have hf := L_preserves_theta_submodule D.form D.c_prime_is_valid p
  set f := L Ω p Θ with hfd
  have h1 : ∀ y, ‖f y‖ = ‖Θ y‖ := fun y => by
    obtain ⟨r, v, hr, ratio_le_sum_cross, rfl⟩ := D.split y
    have : ‖Θ (r + p)‖ = ‖Θ r‖ := closed_set_extension_torus_fourier_theta_series (isClosed_eq (by fun_prop) (by fun_prop)) h hr
    rw [hf.2 v ratio_le_sum_cross, D.c_prime_is_valid.2 v ratio_le_sum_cross, norm_mul, norm_mul, hfd, L_apply_x, norm_mul, this, complex_exp_norm_torus_fourier_theta_series (-sigma_ratio Ω p r / 2)]
    simp [sesquilinear_form_real_valued Ω hp hr]
  obtain ⟨y, hy⟩ := Function.ne_iff.1 D.ne
  replace hy : Θ y ≠ 0 := hy
  have h2 : ∀ q, f (y + q) * Θ y = f y * Θ (y + q) := fun q => by
    have hA := hf.1.2 y q
    have hB := D.c_prime_is_valid.1.2 y q
    have kernel_nonzero : ∀ᶠ ζ : ℂ in 𝓝 0, Θ (y + ζ • q) ≠ 0 := hB.continuous.continuousAt.eventually_ne (by simpa using hy)
    have h3 := eventually_eq_of_isLocalMax_norm (f := fun ζ : ℂ => f (y + ζ • q) / Θ (y + ζ • q)) (c := 0)
      (kernel_nonzero.mono fun ζ h => (hA ζ).div (hB ζ) h)
      (kernel_nonzero.mono fun ζ h => by simp [h1, h, hy])
    have h4 : (fun ζ : ℂ => f (y + ζ • q) * Θ y) = fun ζ : ℂ => f y * Θ (y + ζ • q) := by
      refine AnalyticOnNhd.eq_of_eventuallyEq (z₀ := 0) (fun x _ => (hA.mul_const _).analyticAt x)
        (fun x _ => (hB.const_mul _).analyticAt x) ?_
      filter_upwards [h3, kernel_nonzero] with ζ h h'
      simp only [zero_smul, add_zero] at h
      rw [div_eq_div_iff h' hy] at h; exact h
    simpa using congrFun h4 1
  have hyp : Θ (y + p) ≠ 0 := fun h0 => hy (by have := h1 y; rw [hfd, L_apply_x, h0] at this; simpa using this.symm)
  set m : ι → ℤ := (-Ω) *ᵥ Pi.single i 1
  have h5 := h2 (mv_poly_zero_coeff m)
  have hχ : χ m ≠ 0 := left_ne_zero_of_mul_eq_one (D.prop_to_sign m)
  rw [hfd, L_apply_x, L_apply_x, add_right_comm, D.theta_shift_integer_lattice_theta_function_lattice_shifts, D.theta_shift_integer_lattice_theta_function_lattice_shifts] at h5
  obtain ⟨n, hn⟩ := ex_equals_exp_ratio (a := -sigma_ratio Ω p (y + mv_poly_zero_coeff m) / 2 + sigma_ratio Ω (mv_poly_zero_coeff m) (y + p) / 2)
    (b := -sigma_ratio Ω p y / 2 + sigma_ratio Ω (mv_poly_zero_coeff m) y / 2) (by
      rw [ex_additive_law, ex_additive_law]
      refine mul_right_cancel₀ (mul_ne_zero hχ (mul_ne_zero hy hyp)) ?_
      linear_combination h5)
  have reduction_coordinate_height_dichotomy : sigma_ratio Ω p (mv_poly_zero_coeff m) = p i := by
    rw [← int_matrix_vec_mul_compat_complex, D.form.global_map]; simp [dotProduct, int_vec_to_complex_entry, Pi.single_apply]
  refine ⟨-n, ?_⟩
  simp only [sesquilinear_form_add_right_torus_fourier_theta_series] at hn
  push_cast; linear_combination -hn - reduction_coordinate_height_dichotomy + (1 / 2) * D.form.independent_family_Z p (mv_poly_zero_coeff m)

theorem proj {f : (ι → ℂ) → ℂ} (hf : f ∈ theta_submodule Ω J) (h0 : f ≠ 0) {E : ℕ} (hE : 0 < E)
    (hp : ∀ m : ι → ℤ, L Ω (mv_poly_zero_coeff (((2 * E : ℕ) : ℤ) • m)) f = f) :
    Θ ∈ Submodule.span ℂ {h | ∃ x, has_rational_scaling x ∧ h = L Ω x f} := by
  set e := 2 * E with he
  have : NeZero e := ⟨by omega⟩
  have he0 : (e : ℂ) ≠ 0 := NeZero.ne _
  set M : (ι → ℤ) → ((ι → ℂ) → ℂ) →ₗ[ℂ] ((ι → ℂ) → ℂ) := fun m => χ m • L Ω (mv_poly_zero_coeff m) with hM
  have m_le_m_sq : ∀ m m' h, M m (M m' h) = M (m + m') h := fun m m' h => by
    obtain ⟨n, hn⟩ := sesquilinear_form_integer_valued Ω (integer_vector_in_lattice m) (integer_vector_in_lattice m')
    simp only [hM, LinearMap.smul_apply, map_smul, L_composition_law D.form, smul_smul, map_add]
    congr 1
    have : ex (n / 2) * ex (n / 2) = 1 := by rw [← ex_additive_law, add_halves, exp_int_one]
    have h2 := D.chi_multiplication_rule m m'
    rw [hn] at h2 ⊢
    linear_combination ex (n / 2) * h2 + χ (m + m') * this
  let lift : (ι → ZMod e) → ι → ℤ := fun μ i => (μ i).val
  let d_minus : (ι → ℤ) → ι → ZMod e := fun m i => m i
  have hlift : ∀ m μ, M m (M (lift μ) f) = M (lift (μ + d_minus m)) f := fun m μ => by
    have : ∀ i, ∃ k : ℤ, (m + lift μ) i - lift (μ + d_minus m) i = e * k := fun i => by
      refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ e).1 ?_
      simp [lift, d_minus, add_comm]
    choose k hk using this
    have h1 : m + lift μ = lift (μ + d_minus m) + (e : ℤ) • k := by
      ext i; have := hk i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this ⊢; linarith
    have h2 : M ((e : ℤ) • k) f = f := by
      have : (e : ℤ) • k = (E : ℤ) • k + (E : ℤ) • k := by rw [← add_smul, he]; congr 1; push_cast; ring
      simp only [hM, LinearMap.smul_apply, hp]; rw [this, D.chi_double_is_one, one_smul]
    rw [m_le_m_sq, h1, ← m_le_m_sq, h2]
  let ψ : AddChar (ZMod e) ℂ := ZMod.stdAddChar
  let G : (ι → ZMod e) → (ι → ℂ) → ℂ := fun k => ∑ μ, ψ (k ⬝ᵥ μ) • M (lift μ) f
  have hG : ∃ k, G k ≠ 0 := by
    by_contra! hz
    have h1 : ∑ k, G k = 0 := by simp [hz]
    simp only [G] at h1
    rw [Finset.sum_comm, Finset.sum_eq_single 0] at h1
    · have : lift 0 = 0 := by ext; simp [lift]
      rw [← Finset.sum_smul] at h1
      simp [this, hM, D.chi_zero_equals_one, L_zero_is_identity, h0, NeZero.ne e] at h1
    · intro μ _ hμ
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hμ
      let Ψ : AddChar (ι → ZMod e) ℂ := ⟨fun k => ψ (k ⬝ᵥ μ), by simp, fun a b => by simp [AddChar.map_add_eq_mul]⟩
      have : ∑ k, Ψ k = 0 := AddChar.sum_eq_zero_iff_ne_zero.2 fun h => hi (by
        have : Ψ (Pi.single i 1) = 1 := by rw [h]; rfl
        refine ZMod.injective_stdAddChar ?_
        simpa [Ψ, ψ] using this)
      rw [← Finset.sum_smul]; exact smul_eq_zero_of_left this _
    · simp
  obtain ⟨k, hk⟩ := hG
  have m_le_g : ∀ m, ψ (k ⬝ᵥ d_minus m) • M m (G k) = G k := fun m => by
    simp only [G, map_sum, map_smul, hlift, Finset.smul_sum, smul_smul]
    refine Fintype.sum_equiv (Equiv.addRight (d_minus m)) _ _ fun μ => ?_
    simp [AddChar.map_add_eq_mul, mul_comm]
  set x : ι → ℂ := relation_compose (-Ω) *ᵥ ((e : ℂ)⁻¹ • mv_poly_zero_coeff (lift k)) with hx
  have hxq : has_rational_scaling x := ((lattice_implies_rational_scaling (integer_vector_in_lattice _)).map_div_2 (NeZero.pos e)).mul _
  have hψ : ∀ m, ψ (k ⬝ᵥ d_minus m) = ex (sigma_ratio Ω (mv_poly_zero_coeff m) x) := fun m => by
    have : k ⬝ᵥ d_minus m = ((lift k ⬝ᵥ m : ℤ) : ZMod e) := by simp [dotProduct, lift, d_minus]
    rw [this, hx, D.form.global_map, ZMod.stdAddChar_coe, ex]
    congr 1
    simp only [dotProduct, int_vec_to_complex_entry, Pi.smul_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul, mul_div_assoc,
      Finset.sum_div]
    congr 2; ext i; field_simp
  have hGH : G k ∈ theta_submodule Ω J := Submodule.sum_mem _ fun μ _ =>
    Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (L_preserves_theta_submodule D.form hf _))
  obtain ⟨c, hc⟩ := D.uniq _ (L_preserves_theta_submodule D.form hGH x) fun m => by
    conv_rhs => rw [← m_le_g m]
    simp only [hM, LinearMap.smul_apply, map_smul, L_composition_law D.form, smul_smul, hψ]
    rw [add_comm x]; congr 1
    have : ex (sigma_ratio Ω (mv_poly_zero_coeff m) x) * ex (sigma_ratio Ω x (mv_poly_zero_coeff m) / 2) = ex (sigma_ratio Ω (mv_poly_zero_coeff m) x / 2) := by
      rw [← ex_additive_law]; congr 1; linear_combination (1 / 2) * D.form.independent_family_Z x (mv_poly_zero_coeff m)
    linear_combination -this - ex (sigma_ratio Ω (mv_poly_zero_coeff m) x) * ex (sigma_ratio Ω x (mv_poly_zero_coeff m) / 2) * D.prop_to_sign m
  have hc0 : c ≠ 0 := fun h => L_injective x hk (by rw [hc, h, zero_smul])
  rw [← Submodule.smul_mem_iff _ hc0, ← hc]
  simp only [G, map_sum, map_smul, hM, LinearMap.smul_apply, L_composition_law D.form]
  exact Submodule.sum_mem _ fun μ _ => Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.smul_mem _ _
    (Submodule.subset_span ⟨_, hxq.add (lattice_implies_rational_scaling (integer_vector_in_lattice _)), rfl⟩)))
end theta_structure_torus_fourier_theta_series

theorem bilinear_form_block_decomposition_torus_fourier_theta_series (x y : ι ⊕ ι → ℂ) :
    sigma_ratio (fromBlocks Ω 0 0 Ω) x y = sigma_ratio Ω (x ∘ .inl) (y ∘ .inl) + sigma_ratio Ω (x ∘ .inr) (y ∘ .inr) := by
  simp [sigma_ratio, dotProduct, mulVec, int_matrix_to_complex_entry]
theorem J_action_block_decomposition (v : ι ⊕ ι → ℂ) : frobenius_power_apply (fromBlocks J 0 0 J) *ᵥ v = I • v ↔
    frobenius_power_apply J *ᵥ (v ∘ .inl) = I • (v ∘ .inl) ∧ frobenius_power_apply J *ᵥ (v ∘ .inr) = I • (v ∘ .inr) := by
  simp [funext_iff, dotProduct, mulVec, real_matrix_to_complex_entry]
theorem theta_structure_torus_fourier_theta_series.prod_2 (D : theta_structure_torus_fourier_theta_series Ω χ J Θ) : theta_structure_torus_fourier_theta_series (fromBlocks Ω 0 0 Ω) (fun m => χ (m ∘ .inl) * χ (m ∘ .inr))
    (fromBlocks J 0 0 J) (fun y => Θ (y ∘ .inl) * Θ (y ∘ .inr)) := by
  obtain ⟨y₀, hy⟩ := Function.ne_iff.1 D.ne
  replace hy : Θ y₀ ≠ 0 := hy
  have h_m_le_n : mem_iterated_kernel_iff (fromBlocks Ω 0 0 Ω) = fromBlocks (mem_iterated_kernel_iff Ω) 0 0 (mem_iterated_kernel_iff Ω) := by
    ext (i | i) (j | j) <;> simp [int_matrix_to_real_entry]
  refine ⟨⟨?_, ?_⟩, ?_, ?_, fun m => ?_, ⟨?_, fun v ratio_le_sum_cross y => ?_⟩, fun m => eigenvalue_shift_characterization.2 fun y => ?_,
    Function.ne_iff.2 ⟨Sum.elim y₀ y₀, mul_ne_zero hy hy⟩, fun f hf hl => ?_⟩
  · simp [fromBlocks_transpose, D.form.perm_congr_left_right, fromBlocks_neg]
  · rw [← fromBlocks_one, fromBlocks_neg]; simp [fromBlocks_multiply, D.form.sq]
  · rw [← fromBlocks_one, fromBlocks_neg]; simp [fromBlocks_multiply, D.sq]
  · simp [h_m_le_n, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_add, D.sp]
  · linear_combination χ (m ∘ .inr) * χ (m ∘ .inr) * D.prop_to_sign (m ∘ .inl) + D.prop_to_sign (m ∘ .inr)
  · have := (D.c_prime_is_valid.1.comp (LinearMap.funLeft ℂ ℂ (Sum.inl : ι → ι ⊕ ι)) 0).mul
      (D.c_prime_is_valid.1.comp (LinearMap.funLeft ℂ ℂ Sum.inr) 0)
    simp only [add_zero] at this; exact this
  · obtain ⟨h1, h2⟩ := (J_action_block_decomposition v).1 ratio_le_sum_cross
    change Θ (y ∘ .inl + v ∘ .inl) * Θ (y ∘ .inr + v ∘ .inr) = _
    rw [D.c_prime_is_valid.2 _ h1, D.c_prime_is_valid.2 _ h2, bilinear_form_block_decomposition_torus_fourier_theta_series, neg_add, add_div, ex_additive_law]; ring
  · change Θ (y ∘ .inl + mv_poly_zero_coeff (m ∘ .inl)) * Θ (y ∘ .inr + mv_poly_zero_coeff (m ∘ .inr)) = _
    rw [D.theta_shift_integer_lattice_theta_function_lattice_shifts, D.theta_shift_integer_lattice_theta_function_lattice_shifts, bilinear_form_block_decomposition_torus_fourier_theta_series, add_div, ex_additive_law]
    change _ = _ * (ex (sigma_ratio Ω (mv_poly_zero_coeff (m ∘ .inl)) _ / 2) * ex (sigma_ratio Ω (mv_poly_zero_coeff (m ∘ .inr)) _ / 2)) * _
    ring
  · have h1 : ∀ z, ∃ c : ℂ, (fun y => f (Sum.elim y z)) = c • Θ := fun z => by
      refine D.uniq _ ⟨?_, fun v ratio_le_sum_cross y => ?_⟩ fun m => eigenvalue_shift_characterization.2 fun y => ?_
      · convert hf.1.comp (fromRows (1 : Matrix ι ι ℂ) (0 : Matrix ι ι ℂ)).mulVecLin (Sum.elim 0 z) using 3
        ext (i | i) <;> simp
      · have := hf.2 (Sum.elim v 0) ((J_action_block_decomposition _).2 ⟨ratio_le_sum_cross, by simp⟩) (Sum.elim y z)
        rw [bilinear_form_block_decomposition_torus_fourier_theta_series] at this
        simpa [sesquilinear_form_zero_left, ← Sum.elim_add_add] using this
      · have := eigenvalue_shift_characterization.1 (hl (Sum.elim m 0)) (Sum.elim y z)
        have h : mv_poly_zero_coeff (Sum.elim m 0 : ι ⊕ ι → ℤ) = Sum.elim (mv_poly_zero_coeff m) 0 := by ext (i | i) <;> simp [int_vec_to_complex_entry]
        rw [h, bilinear_form_block_decomposition_torus_fourier_theta_series] at this
        simpa [sesquilinear_form_zero_left, ← Sum.elim_add_add, D.chi_zero_equals_one] using this
    have h2 : ∃ c : ℂ, (fun z => f (Sum.elim y₀ z)) = c • Θ := by
      refine D.uniq _ ⟨?_, fun v ratio_le_sum_cross y => ?_⟩ fun m => eigenvalue_shift_characterization.2 fun y => ?_
      · convert hf.1.comp (fromRows (0 : Matrix ι ι ℂ) (1 : Matrix ι ι ℂ)).mulVecLin (Sum.elim y₀ 0) using 3
        ext (i | i) <;> simp
      · have := hf.2 (Sum.elim 0 v) ((J_action_block_decomposition _).2 ⟨by simp, ratio_le_sum_cross⟩) (Sum.elim y₀ y)
        rw [bilinear_form_block_decomposition_torus_fourier_theta_series] at this
        simpa [sesquilinear_form_zero_left, ← Sum.elim_add_add] using this
      · have := eigenvalue_shift_characterization.1 (hl (Sum.elim 0 m)) (Sum.elim y₀ y)
        have h : mv_poly_zero_coeff (Sum.elim 0 m : ι ⊕ ι → ℤ) = Sum.elim (0 : ι → ℂ) (mv_poly_zero_coeff m) := by ext (i | i) <;> simp [int_vec_to_complex_entry]
        rw [h, bilinear_form_block_decomposition_torus_fourier_theta_series] at this
        simpa [sesquilinear_form_zero_left, ← Sum.elim_add_add, D.chi_zero_equals_one] using this
    obtain ⟨c, hc⟩ := h2
    refine ⟨c / Θ y₀, funext fun y => ?_⟩
    obtain ⟨c', hc'⟩ := h1 (y ∘ .inr)
    have a1 := congrFun hc' (y ∘ .inl)
    have a2 := congrFun hc' y₀
    have a3 := congrFun hc (y ∘ .inr)
    simp only [Pi.smul_apply, smul_eq_mul, Sum.elim_comp_inl_inr] at a1 a2 a3 ⊢
    field_simp
    linear_combination Θ y₀ * a1 - Θ (y ∘ .inl) * a2 + Θ (y ∘ .inl) * a3

end matrix_quadratic_form_bounds.torus_fourier_theta_series
