import Proofs.theta_series_lattice_shift
import Proofs.gaussian_theta_ideal_prime

namespace matrix_quadratic_forms

open ring_automorphism_lifting.K Matrix bounded_height_framework.gaussian_theta_transformations MvPolynomial

variable {g M n k : ℕ} {Ω Ω' : Matrix (Fin g) (Fin g) ℂ} {K : Type} [Field K] {i s : K →+* ℂ}

private def scale_lattice_mod_M (n : ℕ) (l : (Fin g → ℤ) × (Fin g → ℤ)) : (Fin g → ℤ) × (Fin g → ℤ) := (l.1, (n : ℤ) • l.2)

private theorem scale_second_additive (l m : (Fin g → ℤ) × (Fin g → ℤ)) : scale_lattice_mod_M n (l + m) = scale_lattice_mod_M n l + scale_lattice_mod_M n m :=
  Prod.ext rfl (smul_add _ _ _)

private theorem scale_second_scalar_compat (e : ℤ) (l : (Fin g → ℤ) × (Fin g → ℤ)) : scale_lattice_mod_M n (e • l) = e • scale_lattice_mod_M n l :=
  Prod.ext rfl (smul_comm (n : ℤ) e l.2)

private theorem theta_transform_under_scaling (z : Fin g → ℂ) (c : derivation_rank_kernel_structure g M) :
    evaluation_map_def M n Ω z c = twisted_matrix_coefficient M Ω z (scale_lattice_mod_M n (approximation_hypotheses_valuation_definitions.up c)) :=
  congrArg (twisted_matrix_coefficient M Ω z) (Prod.ext rfl (funext fun j => Nat.cast_mul n (c.2 j)))

private theorem theta_shift_invariance_matrix_quadratic_forms (hM : M ≠ 0) (h : symmetric_positive_definite_imaginary Ω) (z : Fin g → ℂ) (m : Fin g → ℤ)
    (l : (Fin g → ℤ) × (Fin g → ℤ)) :
    twisted_matrix_coefficient M Ω (z + affine_transform Ω (scaled_lattice_vector_matrix_quadratic_forms_2 M ((M : ℤ) • (0, (M : ℤ) • m)))) l = twisted_matrix_coefficient M Ω z l := by
  have e : embed_real_to_complex_complex_exponential_fundamentals (scaled_lattice_vector_matrix_quadratic_forms_2 M ((M : ℤ) • ((0 : Fin g → ℤ), (M : ℤ) • m))).1 = 0 := by
    funext j
    simp [embed_real_to_complex_complex_exponential_fundamentals, scaled_lattice_vector_matrix_quadratic_forms_2, energy_vector]
  rw [theta_series_z_shift_formula h, theta_series_modular_shift hM, e, dotProduct_smul, smul_eq_mul, ← mul_assoc (M : ℤ), ← sq,
    _root_.zpow_mul _ _ (l.1 ⬝ᵥ m), ← Nat.cast_pow (α := ℤ), (exp_two_over_M_sq_is_primitive_root hM).zpow_eq_one]
  simp [approximation_hypotheses_valuation_definitions.ex_zero]

private theorem homogeneous_vanishing_via_torsion (hM : M ≠ 0) (h₄ : 4 ∣ M) (hk : k ≠ 0) (hn : n.Coprime (M * k)) (h : symmetric_positive_definite_imaginary Ω)
    {G : MvPolynomial (derivation_rank_kernel_structure g M) ℂ} (hG : G.IsHomogeneous k)
    (e : ∀ a, eval (evaluation_map_def M n Ω (affine_transform Ω (scaled_lattice_vector_matrix_quadratic_forms_2 (M * k) (scale_lattice_mod_M n a)))) G = 0) (z : Fin g → ℂ) :
    eval (evaluation_map_def M n Ω z) G = 0 := by
  have h₂ : Even M := even_iff_two_dvd.2 (dvd_trans ⟨2, rfl⟩ h₄)
  have hn' := hn.coprime_mul_right_right
  obtain ⟨σ, ε, -, -, -, hσ⟩ := dual_element_existence (g := g) hM h₄ hn'
  have key (a) : ∃ d : ℂ, d ≠ 0 ∧ eval (evaluation_map_def M n Ω (affine_transform Ω a)) G =
      d * eval (fun c => ε c * bilinear_form_evaluation_matrix_quadratic_forms (σ c) * lift_to_away_den M Ω a (σ c)) G := by
    obtain ⟨d, d₀, hd⟩ := theta_function_proportional_to_lattice_sum (M := M) h a
    refine ⟨_, pow_ne_zero k d₀, Eq.trans (congrArg (eval · G) (funext fun c => ?_))
      (eval_homogeneous_scalar_mul_gaussian_theta_transformations hG d _)⟩
    rw [hσ _ _ _ h, hd, Pi.smul_apply, smul_eq_mul]
    ring
  have zero : (fun a => eval (fun c => ε c * bilinear_form_evaluation_matrix_quadratic_forms (σ c) * lift_to_away_den M Ω a (σ c)) G) = 0 := by
    by_contra o
    obtain ⟨l, hl⟩ := (periodic_eigenform_structure.eval (w := 1) (fun c => (periodic_eigenform_structure.const (ε c * bilinear_form_evaluation_matrix_quadratic_forms (σ c))).mul
      (theta_weighted_homogeneous h h₂ (σ c))) hG).nonvanishing_at_lattice_point h h₂ (mul_ne_zero hM hk) dvd_rfl o
    obtain ⟨d, d₀, hd⟩ := key (scaled_lattice_vector_matrix_quadratic_forms_2 (M * k) l)
    refine mul_ne_zero d₀ hl (hd.symm.trans ?_)
    obtain ⟨u, v, huv⟩ := Nat.isCoprime_iff_coprime.2 (hn.mul_right hn')
    have M₀ : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hM
    have k₀ : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk
    have e₁ : scaled_lattice_vector_matrix_quadratic_forms_2 (M * k) l =
        scaled_lattice_vector_matrix_quadratic_forms_2 (M * k) (scale_lattice_mod_M n (l.1, u • l.2)) + scaled_lattice_vector_matrix_quadratic_forms_2 M ((M : ℤ) • (0, (M : ℤ) • v • l.2)) := by
      have e₂ : (u : ℝ) * n + v * (M * k * M) = 1 := by exact_mod_cast huv
      ext j
      · simp [scaled_lattice_vector_matrix_quadratic_forms_2, energy_vector, scale_lattice_mod_M]
      · simp only [scaled_lattice_vector_matrix_quadratic_forms_2, energy_vector, scale_lattice_mod_M, Prod.smul_snd, Prod.snd_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        push_cast
        field_simp
        linear_combination -(l.2 j : ℝ) * e₂
    rw [e₁, omega_form_additive, ← e (l.1, u • l.2)]
    exact congrArg (eval · G) (funext fun c => theta_shift_invariance_matrix_quadratic_forms hM h _ _ _)
  obtain ⟨P, hP⟩ := h.lift_equiv_from_images
  obtain ⟨a, rfl⟩ := P.surjective z
  obtain ⟨d, -, hd⟩ := key a
  rw [hP, hd, congrFun zero a, Pi.zero_apply, mul_zero]

theorem existence_of_special_points (hM : M ≠ 0) (h₄ : 4 ∣ M) (hk : k ≠ 0) (ζ : K) (y : derivation_rank_kernel_structure g (M * k) → K) :
    ∃ x : (Fin g → ℤ) × (Fin g → ℤ) → derivation_rank_kernel_structure g M → K, ∀ (s : K →+* ℂ) (n : ℕ) Ω, n.Coprime (M * k) →
      s ζ = ex (2 / (M * k : ℕ) ^ 2) ^ n → symmetric_positive_definite_imaginary Ω → residue_pair_def s y (evaluation_map_def (M * k) n Ω 0) →
        residue_pair_def s (x 0) (evaluation_map_def M n Ω 0) ∧ ∀ G : MvPolynomial (derivation_rank_kernel_structure g M) ℂ, G.IsHomogeneous k →
          ((∀ z, eval (evaluation_map_def M n Ω z) G = 0) ↔ ∀ a, eval (s ∘ x a) G = 0) := by
  have N₀ := mul_ne_zero hM hk
  have := NeZero.mk N₀
  choose r hr using approximation_hypotheses_valuation_definitions.lift_to_residue_field (n := Fin g) (m := M * k)
  choose m hm using fun l => hr l 0
  replace hm (l) : l = approximation_hypotheses_valuation_definitions.up (r l) + ((M * k : ℕ) : ℤ) • m l := by
    simpa only [show approximation_hypotheses_valuation_definitions.up (0 : connected_decomposition_group_action (Fin g) (M * k)) = 0 from rfl, zero_add] using hm l
  let Y (l) : K := ζ ^ (((M * k : ℕ) : ℤ) * ((approximation_hypotheses_valuation_definitions.up (r l)).1 ⬝ᵥ (m l).2)) * y (r l)
  refine ⟨fun a c => ζ ^ (-(a.1 ⬝ᵥ (k : ℤ) • (approximation_hypotheses_valuation_definitions.up c).2)) * Y ((k : ℤ) • approximation_hypotheses_valuation_definitions.up c + a), ?_⟩
  rintro s n Ω hn hζ h ⟨κ, infinite_place_coefficient_data, hκ⟩
  have hz (e : ℤ) : s (ζ ^ e) = ex (2 / (M * k : ℕ) ^ 2) ^ (n * e) := by
    rw [map_zpow₀, hζ, _root_.zpow_mul, zpow_natCast]
  have hY (l) : twisted_matrix_coefficient (M * k) Ω 0 (scale_lattice_mod_M n l) = κ * s (Y l) := by
    rw [hm l, scale_second_additive, scale_second_scalar_compat, theta_series_modular_shift N₀, ← theta_transform_under_scaling, hκ, ← hm l, map_mul, hz,
      mul_left_comm κ]
    simp only [scale_lattice_mod_M, dotProduct_smul, smul_eq_mul, mul_left_comm (n : ℤ), Pi.smul_apply, Function.comp_apply]
  have hx (a) : residue_pair_def s (fun c => ζ ^ (-(a.1 ⬝ᵥ (k : ℤ) • (approximation_hypotheses_valuation_definitions.up c).2)) * Y ((k : ℤ) • approximation_hypotheses_valuation_definitions.up c + a))
      (evaluation_map_def M n Ω (affine_transform Ω (scaled_lattice_vector_matrix_quadratic_forms_2 (M * k) (scale_lattice_mod_M n a)))) := by
    obtain ⟨u, hu⟩ : ∃ u, u = scaled_lattice_vector_matrix_quadratic_forms_2 (M * k) (scale_lattice_mod_M n a) := ⟨_, rfl⟩
    refine ⟨_, mul_ne_zero (approximation_hypotheses_valuation_definitions.ex_never_zero_periodic_function_fourier (-(embed_real_to_complex_complex_exponential_fundamentals u.1 ⬝ᵥ (Ω *ᵥ embed_real_to_complex_complex_exponential_fundamentals u.1 + 2 • (0 + embed_real_to_complex_complex_exponential_fundamentals u.2))))) infinite_place_coefficient_data, funext fun c => ?_⟩
    rw [theta_transform_under_scaling, ← theta_series_scale_invariance hk, ← zero_add (affine_transform Ω _), theta_series_z_shift_formula h, ← scale_second_scalar_compat,
      ← scale_second_additive, hY, Pi.smul_apply, Function.comp_apply, map_mul s (ζ ^ _) (Y _), hz, ← hu]
    simp only [scale_lattice_mod_M, Prod.smul_snd, dotProduct_smul, smul_eq_mul, mul_neg]
    ring
  refine ⟨?_, fun G hG => ⟨fun e a => ?_, fun e => homogeneous_vanishing_via_torsion hM h₄ hk hn h hG fun a => ?_⟩⟩
  · simpa [scale_lattice_mod_M, scaled_lattice_vector_matrix_quadratic_forms_2, Prod.mk_zero_zero, approximation_hypotheses_valuation_definitions.zero_eq_zero_theta_exponential_symmetry, affine_transform,
      show embed_real_to_complex_complex_exponential_fundamentals (0 : Fin g → ℝ) = 0 from funext fun _ => Complex.ofReal_zero] using hx 0
  · obtain ⟨d, d₀, hd⟩ := hx a
    have := e (affine_transform Ω (scaled_lattice_vector_matrix_quadratic_forms_2 (M * k) (scale_lattice_mod_M n a)))
    rwa [hd, eval_homogeneous_scalar_mul_gaussian_theta_transformations hG, mul_eq_zero_iff_left (pow_ne_zero _ d₀)] at this
  · obtain ⟨d, -, hd⟩ := hx a
    rw [hd, eval_homogeneous_scalar_mul_gaussian_theta_transformations hG, e, mul_zero]

end matrix_quadratic_forms
