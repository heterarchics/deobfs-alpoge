import Proofs.shear_quadratic_form_identity

set_option autoImplicit false

noncomputable section
namespace theta_series_lie_algebra.B
open Matrix Complex matrix_quadratic_form_bounds

variable {g r M : ℕ}

def int_to_real_matrix_map {κ : Type} (l : κ → ℤ) : κ → ℝ := fun i => (l i : ℝ)
def alternating_bilinear_form_siegel_parabolic_covering (x y : fin_g_coproduct g → ℝ) : ℝ := x ⬝ᵥ J (Fin g) ℝ *ᵥ y
def label_set (x y : fin_g_coproduct g → ℤ) : ℤ := x ⬝ᵥ J (Fin g) ℤ *ᵥ y
def prop_to_sign (l : fin_g_coproduct g → ℤ) : ℤ := (l ∘ .inl) ⬝ᵥ (l ∘ .inr)
def fintype_index (c : separating_model_data g M) : fin_g_coproduct g → ℤ := fun i => (c i : ℕ)
def indicator_index (o : optional_ordered_pair r) : Fin r → ℤ := fun j => o.elim 0 fun p => if j = p.1.1 ∨ j = p.1.2 then 1 else 0

theorem orientation_indicator_cast_commutes (o : optional_ordered_pair r) : option_elim_nat (fin_enum_to_poly_ring o) = int_to_real_matrix_map (indicator_index o) := by
  funext j
  rcases o with _ | p
  · simp [option_elim_nat, fin_enum_to_poly_ring, int_to_real_matrix_map, indicator_index]
  · simp only [option_elim_nat, fin_enum_to_poly_ring, int_to_real_matrix_map, indicator_index, Option.elim]; split_ifs <;> simp

theorem mat_vec_mul_cast_commutes {κ ι : Type} [Fintype κ] (A : Matrix ι κ ℤ) (v : κ → ℤ) :
    int_to_real_matrix_map (A *ᵥ v) = map_to_real_x (A.map Int.cast) *ᵥ int_to_real_matrix_map v := by
  ext i; simp [mulVec, dotProduct, int_to_real_matrix_map, map_to_real_x]

theorem int_vec_add_cast_commutes {κ : Type} (a b : κ → ℤ) : int_to_real_matrix_map (a + b) = int_to_real_matrix_map a + int_to_real_matrix_map b := funext fun i => by simp [int_to_real_matrix_map]
theorem int_vec_smul_cast_commutes {κ : Type} (k : ℤ) (a : κ → ℤ) : int_to_real_matrix_map (k • a) = (k : ℝ) • int_to_real_matrix_map a := funext fun i => by simp [int_to_real_matrix_map]

theorem sesquilinear_form_zero_right (a b : fin_g_coproduct g → ℤ) : alternating_bilinear_form_siegel_parabolic_covering (int_to_real_matrix_map a) (int_to_real_matrix_map b) = label_set a b := by
  simp [alternating_bilinear_form_siegel_parabolic_covering, label_set, J, fromBlocks_mulVec, dotProduct, Fintype.sum_sum_type, neg_mulVec, int_to_real_matrix_map]

theorem symplectic_form_add_left_theta_series_quadratic_forms (x y z : fin_g_coproduct g → ℝ) : alternating_bilinear_form_siegel_parabolic_covering (x + y) z = alternating_bilinear_form_siegel_parabolic_covering x z + alternating_bilinear_form_siegel_parabolic_covering y z := add_dotProduct _ _ _
theorem symplectic_form_add_right_theta_series_quadratic_forms (x y z : fin_g_coproduct g → ℝ) : alternating_bilinear_form_siegel_parabolic_covering x (y + z) = alternating_bilinear_form_siegel_parabolic_covering x y + alternating_bilinear_form_siegel_parabolic_covering x z := by rw [alternating_bilinear_form_siegel_parabolic_covering, mulVec_add, dotProduct_add]; rfl
theorem symplectic_form_smul_left_theta_series_quadratic_forms (t : ℝ) (x y : fin_g_coproduct g → ℝ) : alternating_bilinear_form_siegel_parabolic_covering (t • x) y = t * alternating_bilinear_form_siegel_parabolic_covering x y := smul_dotProduct _ _ _
theorem symplectic_form_smul_right_theta_series_quadratic_forms (t : ℝ) (x y : fin_g_coproduct g → ℝ) : alternating_bilinear_form_siegel_parabolic_covering x (t • y) = t * alternating_bilinear_form_siegel_parabolic_covering x y := by rw [alternating_bilinear_form_siegel_parabolic_covering, mulVec_smul, dotProduct_smul]; rfl
theorem bilinear_antisymm (x y : fin_g_coproduct g → ℝ) : alternating_bilinear_form_siegel_parabolic_covering x y = -alternating_bilinear_form_siegel_parabolic_covering y x := antisymmetry_of_J_dot_product x y

theorem trace_bilinear_form_adjoint (γ : multiplicative_submultiplicative g) (x y : fin_g_coproduct g → ℝ) : alternating_bilinear_form_siegel_parabolic_covering (toR (omega_is_good γ.1) *ᵥ x) (toR (omega_is_good γ.1) *ᵥ y) = alternating_bilinear_form_siegel_parabolic_covering x y := by
  have h := congrArg (Int.castRingHom ℝ).mapMatrix (SymplecticGroup.mem_iff'.1 γ.2)
  have e1 : (Int.castRingHom ℝ).mapMatrix (J (Fin g) ℤ) = J (Fin g) ℝ := torus_fourier_theta_series.scalar_extension_of_symplectic_form
  have e2 : toR (omega_is_good γ.1) = (Int.castRingHom ℝ).mapMatrix γ.1 := by ext i j; simp [toR, omega_is_good]
  rw [map_mul, map_mul, e1, show (Int.castRingHom ℝ).mapMatrix γ.1ᵀ = ((Int.castRingHom ℝ).mapMatrix γ.1)ᵀ from rfl,
    ← e2] at h
  rw [alternating_bilinear_form_siegel_parabolic_covering, alternating_bilinear_form_siegel_parabolic_covering, ← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, h]

theorem theta_shift_integer_lattice_theta_series_quadratic_forms (τ : triplet_structure g) (y : fin_g_coproduct g → ℝ) (l : fin_g_coproduct g → ℤ) :
    theta_series_sum_theta_series_lie_algebra τ (y + int_to_real_matrix_map l) = ex ((prop_to_sign l + (alternating_bilinear_form_siegel_parabolic_covering (int_to_real_matrix_map l) y : ℂ)) / 2) * theta_series_sum_theta_series_lie_algebra τ y := by
  have e : (fun i => (((y + int_to_real_matrix_map l) i : ℝ) : ℂ)) = (fun i => (y i : ℂ)) + torus_fourier_theta_series.cast_vec_int_to_rat l := by
    funext i; simp [int_to_real_matrix_map, torus_fourier_theta_series.cast_vec_int_to_rat]
  have e1 : main_result_step_two (int_to_real_matrix_map l) = torus_fourier_theta_series.cast_vec_int_to_rat l ∘ .inl := by funext i; simp [main_result_step_two, int_to_real_matrix_map, torus_fourier_theta_series.cast_vec_int_to_rat]
  have e2 : embed_inr_to_complex (int_to_real_matrix_map l) = torus_fourier_theta_series.cast_vec_int_to_rat l ∘ .inr := by funext i; simp [embed_inr_to_complex, int_to_real_matrix_map, torus_fourier_theta_series.cast_vec_int_to_rat]
  rw [complex_lift_theta_series_quadratic_forms, complex_lift_theta_series_quadratic_forms, e, torus_fourier_theta_series.theta_shift_formula_torus_fourier_theta_series, torus_fourier_theta_series.Z_F_family, torus_fourier_theta_series.dot_product_preserves_integers, torus_fourier_theta_series.bilin_form_J_negation, ← exp_addition_formula, alternating_bilinear_form_siegel_parabolic_covering, bilin_form_eq_matvec, e1, e2, ← add_div]
  rfl

theorem decomposition_theta_series_quadratic_forms (τ : triplet_structure g) (x y : fin_g_coproduct g → ℝ) : lower_tail_sup τ x y = ex (-(alternating_bilinear_form_siegel_parabolic_covering x y : ℂ) / 2) * theta_series_sum_theta_series_lie_algebra τ (x + y) := rfl

theorem shift_first_arg (τ : triplet_structure g) (x y : fin_g_coproduct g → ℝ) (l : fin_g_coproduct g → ℤ) :
    lower_tail_sup τ (x + int_to_real_matrix_map l) y = ex ((prop_to_sign l + (alternating_bilinear_form_siegel_parabolic_covering (int_to_real_matrix_map l) x : ℂ)) / 2) * lower_tail_sup τ x y := by
  rw [decomposition_theta_series_quadratic_forms, decomposition_theta_series_quadratic_forms, add_right_comm, theta_shift_integer_lattice_theta_series_quadratic_forms, ← mul_assoc, ← mul_assoc, ← exp_addition_formula, ← exp_addition_formula, symplectic_form_add_left_theta_series_quadratic_forms, symplectic_form_add_right_theta_series_quadratic_forms]
  congr 2; push_cast; ring

theorem shift_second_arg (τ : triplet_structure g) (x y : fin_g_coproduct g → ℝ) (l : fin_g_coproduct g → ℤ) :
    lower_tail_sup τ x (y + int_to_real_matrix_map l) = ex ((prop_to_sign l + (alternating_bilinear_form_siegel_parabolic_covering (int_to_real_matrix_map l) y : ℂ)) / 2 + alternating_bilinear_form_siegel_parabolic_covering (int_to_real_matrix_map l) x) * lower_tail_sup τ x y := by
  rw [decomposition_theta_series_quadratic_forms, decomposition_theta_series_quadratic_forms, ← add_assoc, theta_shift_integer_lattice_theta_series_quadratic_forms, ← mul_assoc, ← mul_assoc, ← exp_addition_formula, ← exp_addition_formula, symplectic_form_add_right_theta_series_quadratic_forms, symplectic_form_add_right_theta_series_quadratic_forms,
    bilinear_antisymm x (int_to_real_matrix_map l)]
  congr 2; push_cast; ring

theorem as_theta_series_quadratic_forms (τ : triplet_structure g) (y : fin_g_coproduct g → ℝ) (c : separating_model_data g M) : box_sum_over_finite_set M τ y c = lower_tail_sup τ ((M : ℝ)⁻¹ • int_to_real_matrix_map (fintype_index c)) y := by
  rw [box_sum_over_finite_set]; congr 1; funext i; simp [int_to_real_matrix_map, fintype_index, div_eq_inv_mul]

theorem shift_integer_lattice (τ : triplet_structure g) (y : fin_g_coproduct g → ℝ) (l : fin_g_coproduct g → ℤ) (c : separating_model_data g M) : box_sum_over_finite_set M τ (y + int_to_real_matrix_map l) c =
    ex ((prop_to_sign l + (alternating_bilinear_form_siegel_parabolic_covering (int_to_real_matrix_map l) y : ℂ)) / 2 + (label_set l (fintype_index c) : ℂ) / M) * box_sum_over_finite_set M τ y c := by
  rw [as_theta_series_quadratic_forms, as_theta_series_quadratic_forms, shift_second_arg, symplectic_form_smul_right_theta_series_quadratic_forms, sesquilinear_form_zero_right]
  congr 2; push_cast; ring

theorem gamma_action_identity {γ : multiplicative_submultiplicative g} {τ τ' : triplet_structure g} {s : ℂ} {h : fin_g_coproduct g → ℝ}
    (H : ∀ y, theta_series_sum_theta_series_lie_algebra τ' (toR (omega_is_good γ.1) *ᵥ y) = s * lower_tail_sup τ h y) (x y : fin_g_coproduct g → ℝ) :
    lower_tail_sup τ' (toR (omega_is_good γ.1) *ᵥ x) (toR (omega_is_good γ.1) *ᵥ y) = s * ex (-(alternating_bilinear_form_siegel_parabolic_covering h x : ℂ) / 2) * lower_tail_sup τ (h + x) y := by
  rw [decomposition_theta_series_quadratic_forms, trace_bilinear_form_adjoint, ← mulVec_add, H, decomposition_theta_series_quadratic_forms, decomposition_theta_series_quadratic_forms, add_assoc, symplectic_form_add_right_theta_series_quadratic_forms, symplectic_form_add_left_theta_series_quadratic_forms, mul_left_comm, mul_assoc s,
    ← mul_assoc (ex _), ← mul_assoc (ex _), ← exp_addition_formula, ← exp_addition_formula]
  congr 3; push_cast; ring

theorem int_mod_decomposition (hM : 0 < M) (a : fin_g_coproduct g → ℤ) : ∃ (c : separating_model_data g M) (l : fin_g_coproduct g → ℤ), a = fintype_index c + (M : ℤ) • l := by
  have hz : (0 : ℤ) < M := by exact_mod_cast hM
  refine ⟨fun i => ⟨(a i % M).toNat, by
    have := Int.emod_lt_of_pos (a i) hz
    have := Int.emod_nonneg (a i) hz.ne'
    omega⟩, fun i => a i / M, funext fun i => ?_⟩
  show a i = ((a i % M).toNat : ℤ) + M * (a i / M)
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hz.ne'), Int.emod_add_mul_ediv]

theorem lattice_scaling_additivity (hM : 0 < M) (a l : fin_g_coproduct g → ℤ) : (M : ℝ)⁻¹ • int_to_real_matrix_map (a + (M : ℤ) • l) = (M : ℝ)⁻¹ • int_to_real_matrix_map a + int_to_real_matrix_map l := by
  rw [int_vec_add_cast_commutes, int_vec_smul_cast_commutes, smul_add, smul_smul, Int.cast_natCast, inv_mul_cancel₀ (Nat.cast_ne_zero.2 hM.ne'), one_smul]

theorem projection_of_projection (hL : character_eigenvalue_prop) (hM : 0 < M) (h2 : 2 ∣ M) (γ : multiplicative_submultiplicative g) : ∃ (π : separating_model_data g M ≃ separating_model_data g M) (n : separating_model_data g M → ℤ),
    ∀ τ ∈ symm_implies g, ∃ s : ℂ, s ≠ 0 ∧ ∀ y c,
      box_sum_over_finite_set M (multiplicative_action_instance γ.1 τ) (toR (omega_is_good γ.1) *ᵥ y) (π c) = s * ex (n c / (4 * M)) * box_sum_over_finite_set M τ y c := by
  obtain ⟨e, -, he⟩ := hL g γ
  obtain ⟨k, hk⟩ := h2
  have hM' : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  have h_congruence_mm : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  choose π l hπ using fun c : separating_model_data g M => int_mod_decomposition hM (γ.1 *ᵥ (fintype_index c + (-k : ℤ) • e))
  have hinj : Function.Injective π := fun c c' h => by
    have e1 : γ.1 *ᵥ (fintype_index c - fintype_index c') = (M : ℤ) • (l c - l c') := by
      rw [show fintype_index c - fintype_index c' = fintype_index c + (-k : ℤ) • e - (fintype_index c' + (-k : ℤ) • e) by abel, mulVec_sub, hπ, hπ, h, smul_sub]; abel
    have e2 := congrArg (γ⁻¹.1 *ᵥ ·) e1
    simp only [mulVec_mulVec, mulVec_smul] at e2
    rw [show γ⁻¹.1 * γ.1 = 1 from congrArg Subtype.val (inv_mul_cancel γ), one_mulVec] at e2
    funext i
    have h1 := (c i).2
    have h2 := (c' i).2
    have h3 : ((c i : ℕ) : ℤ) - (c' i : ℕ) = 0 := Int.eq_zero_of_abs_lt_dvd ⟨_, congrFun e2 i⟩ (abs_lt.2 ⟨by omega, by omega⟩)
    exact Fin.ext (by omega)
  refine ⟨Equiv.ofBijective π (Finite.injective_iff_bijective.1 hinj), fun c =>
    -label_set e (fintype_index c + (-k : ℤ) • e) - 2 * M * prop_to_sign (l c) - 2 * label_set (l c) (fintype_index (π c)), fun τ hτ => ?_⟩
  obtain ⟨s, hs, H⟩ := he τ hτ
  refine ⟨s, hs, fun y c => ?_⟩
  have paired_weight_bracket_h_e_o : (fun i => (e i : ℝ) / 2) = (2 : ℝ)⁻¹ • int_to_real_matrix_map e := funext fun i => by simp [int_to_real_matrix_map, div_eq_inv_mul]
  have h1 := gamma_action_identity H ((M : ℝ)⁻¹ • int_to_real_matrix_map (fintype_index c + (-k : ℤ) • e)) y
  have g_inverse_lipschitz : (2 : ℝ)⁻¹ • int_to_real_matrix_map e + (M : ℝ)⁻¹ • int_to_real_matrix_map (fintype_index c + (-k : ℤ) • e) = (M : ℝ)⁻¹ • int_to_real_matrix_map (fintype_index c) := by
    have : (M : ℝ) = 2 * k := by exact_mod_cast hk
    funext i
    simp only [int_to_real_matrix_map, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    push_cast; field_simp; linear_combination (e i : ℝ) * this
  rw [mulVec_smul, show toR (omega_is_good γ.1) *ᵥ int_to_real_matrix_map _ = _ from (mat_vec_mul_cast_commutes γ.1 _).symm, paired_weight_bracket_h_e_o, g_inverse_lipschitz, symplectic_form_smul_left_theta_series_quadratic_forms, symplectic_form_smul_right_theta_series_quadratic_forms, sesquilinear_form_zero_right, hπ,
    lattice_scaling_additivity hM, shift_first_arg, symplectic_form_smul_right_theta_series_quadratic_forms, sesquilinear_form_zero_right, ← as_theta_series_quadratic_forms, ← as_theta_series_quadratic_forms] at h1
  have matrix_right_inverse : ∀ a b c f : ℂ, a + b = c → s * ex c * f = ex a * (s * ex b * f) := fun a b c f e => by
    rw [← e, exp_addition_formula]; ring
  refine mul_left_cancel₀ (complex_exp_ne_zero_torus_fourier_theta_series _) (h1.trans (matrix_right_inverse _ _ _ _ ?_))
  push_cast; field_simp; ring

theorem theta_gamma_eigenvalue (hL : character_eigenvalue_prop) (hF : pushout_property) (hM : 0 < M) (h4 : 4 ∣ M) {γ : multiplicative_submultiplicative g} (hc : approx_mod_integer (2 * M) γ.1 1) {τ : triplet_structure g}
    (hτ : τ ∈ symm_implies g) {κ : ℂ} (hκ : rational_theta_series M (multiplicative_action_instance γ.1 τ) = κ • rational_theta_series M τ) (y : fin_g_coproduct g → ℝ) :
    box_sum_over_finite_set M (multiplicative_action_instance γ.1 τ) (toR (omega_is_good γ.1) *ᵥ y) = κ • box_sum_over_finite_set M τ y := by
  obtain ⟨e, he0, he⟩ := hL g γ
  obtain ⟨s, hs, H⟩ := he τ hτ
  obtain rfl : e = 0 := he0 fun i j => (dvd_mul_right 2 (M : ℤ)).trans (by exact_mod_cast hc i j)
  obtain ⟨k, hk⟩ := h4
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  have hz : (M : ℤ) = 4 * k := by exact_mod_cast hk
  choose A hA using hc
  have hγ : ∀ a, γ.1 *ᵥ a = a + (M : ℤ) • (2 : ℤ) • Matrix.of A *ᵥ a := fun a => by
    have : γ.1 = 1 + (M : ℤ) • (2 : ℤ) • Matrix.of A := by
      ext i j
      have := hA i j
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul] at this ⊢
      push_cast at this; linarith
    rw [this, add_mulVec, one_mulVec, smul_mulVec, smul_mulVec]
  generalize Matrix.of A = B at hγ
  have key : ∀ a w, ex ((label_set (B *ᵥ a) a : ℂ) / M) * lower_tail_sup (multiplicative_action_instance γ.1 τ) ((M : ℝ)⁻¹ • int_to_real_matrix_map a) (toR (omega_is_good γ.1) *ᵥ w) =
      s * lower_tail_sup τ ((M : ℝ)⁻¹ • int_to_real_matrix_map a) w := fun a w => by
    have h1 := gamma_action_identity H ((M : ℝ)⁻¹ • int_to_real_matrix_map a) w
    have e0 : (fun i => (((0 : fin_g_coproduct g → ℤ) i : ℤ) : ℝ) / 2) = 0 := funext fun i => by simp
    have e1 : prop_to_sign ((2 : ℤ) • B *ᵥ a) = 4 * prop_to_sign (B *ᵥ a) := by
      simp only [prop_to_sign, dotProduct, Finset.mul_sum, Function.comp, Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [mulVec_smul, show toR (omega_is_good γ.1) *ᵥ int_to_real_matrix_map _ = _ from (mat_vec_mul_cast_commutes γ.1 _).symm, hγ, lattice_scaling_additivity hM, shift_first_arg, e0,
      zero_add, show alternating_bilinear_form_siegel_parabolic_covering 0 ((M : ℝ)⁻¹ • int_to_real_matrix_map a) = 0 from zero_dotProduct _, ofReal_zero, neg_zero, zero_div, complex_exponential_at_zero_equals_one,
      mul_one, e1, int_vec_smul_cast_commutes, symplectic_form_smul_left_theta_series_quadratic_forms, symplectic_form_smul_right_theta_series_quadratic_forms, sesquilinear_form_zero_right] at h1
    rw [← h1, ← one_mul (ex (_ / (M : ℂ))), ← exp_int_one (2 * prop_to_sign (B *ᵥ a)), ← exp_addition_formula]
    congr 2
    push_cast; field_simp; ring
  have cubic_diophantine_bound_for_helper_fn : ∀ a, lower_tail_sup (multiplicative_action_instance γ.1 τ) ((M : ℝ)⁻¹ • int_to_real_matrix_map a) 0 = κ * lower_tail_sup τ ((M : ℝ)⁻¹ • int_to_real_matrix_map a) 0 := fun a => by
    obtain ⟨c, l, rfl⟩ := int_mod_decomposition hM a
    rw [lattice_scaling_additivity hM, shift_first_arg, shift_first_arg, ← as_theta_series_quadratic_forms, ← as_theta_series_quadratic_forms, zero_vectors_hom_zero, zero_vectors_hom_zero, hκ, mul_left_comm]; rfl
  have hq : ∀ a, ex ((label_set (B *ᵥ a) a : ℂ) / M) * κ = s := fun a => by
    obtain ⟨c, hc⟩ := Function.ne_iff.1 ((hF g 2 two_pos dvd_rfl τ hτ).1 ((M : ℝ)⁻¹ • int_to_real_matrix_map a))
    have kernel_nonzero : lower_tail_sup τ ((M : ℝ)⁻¹ • int_to_real_matrix_map (a + (2 * k : ℤ) • fintype_index c)) 0 ≠ 0 := by
      have e2 : (M : ℝ)⁻¹ • int_to_real_matrix_map (a + (2 * k : ℤ) • fintype_index c) + 0 = ((2 : ℕ) : ℝ)⁻¹ • int_to_real_matrix_map (fintype_index c) + (M : ℝ)⁻¹ • int_to_real_matrix_map a := by
        have h0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
        have : (M : ℝ) = 4 * k := by exact_mod_cast hk
        funext i
        simp only [int_to_real_matrix_map, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
        push_cast; field_simp; linear_combination -(fintype_index c i : ℝ) * this
      rw [as_theta_series_quadratic_forms, decomposition_theta_series_quadratic_forms] at hc
      rw [decomposition_theta_series_quadratic_forms, e2]
      exact mul_ne_zero (complex_exp_ne_zero_torus_fourier_theta_series _) (right_ne_zero_of_mul hc)
    have h1 := key (a + (2 * k : ℤ) • fintype_index c) 0
    rw [mulVec_zero, cubic_diophantine_bound_for_helper_fn, ← mul_assoc] at h1
    rw [← mul_right_cancel₀ kernel_nonzero h1]
    have h2 := trace_bilinear_form_adjoint γ (int_to_real_matrix_map a) (int_to_real_matrix_map (fintype_index c))
    rw [show toR (omega_is_good γ.1) *ᵥ int_to_real_matrix_map a = _ from (mat_vec_mul_cast_commutes γ.1 _).symm,
      show toR (omega_is_good γ.1) *ᵥ int_to_real_matrix_map (fintype_index c) = _ from (mat_vec_mul_cast_commutes γ.1 _).symm, hγ, hγ] at h2
    have h3 := (sesquilinear_form_zero_right (B *ᵥ (a + (2 * k : ℤ) • fintype_index c)) (a + (2 * k : ℤ) • fintype_index c)).symm
    rw [mulVec_add B, mulVec_smul B] at h3
    simp only [int_vec_add_cast_commutes, int_vec_smul_cast_commutes, symplectic_form_add_left_theta_series_quadratic_forms, symplectic_form_add_right_theta_series_quadratic_forms, symplectic_form_smul_left_theta_series_quadratic_forms, symplectic_form_smul_right_theta_series_quadratic_forms, bilinear_antisymm (int_to_real_matrix_map a) (int_to_real_matrix_map (B *ᵥ fintype_index c))] at h2 h3
    simp only [sesquilinear_form_zero_right] at h2 h3
    have h4 := congrArg ofReal h2
    have h5 := congrArg ofReal h3
    have reduction_coordinate_height_dichotomy : (M : ℂ) = 4 * k := by exact_mod_cast hk
    push_cast at h4 h5
    rw [mulVec_add B, mulVec_smul B, h5, ← mul_one (ex (_ / (M : ℂ))),
      ← exp_int_one (label_set (B *ᵥ fintype_index c) a - M * label_set (B *ᵥ a) (B *ᵥ fintype_index c) + k * label_set (B *ᵥ fintype_index c) (fintype_index c)), ← exp_addition_formula]
    congr 2
    push_cast; field_simp
    rw [reduction_coordinate_height_dichotomy] at h4 ⊢
    linear_combination (-1 / 4 : ℂ) * h4
  funext c
  have h1 := key (fintype_index c) y
  rw [← hq (fintype_index c), mul_assoc, ← as_theta_series_quadratic_forms, ← as_theta_series_quadratic_forms] at h1
  exact mul_left_cancel₀ (complex_exp_ne_zero_torus_fourier_theta_series _) h1

end theta_series_lie_algebra.B
