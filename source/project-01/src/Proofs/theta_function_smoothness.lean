import Proofs.isogeny_homogeneous
import Proofs.scaling_lattice_identity
import Proofs.galois_torsion_fixed_points

namespace matrix_quadratic_forms_2

open ring_automorphism_lifting.K ring_automorphism_lifting.K.approximation_hypotheses_valuation_definitions Matrix MvPolynomial

variable {g q m : ℕ} {C : Type} [AddCommGroup C] {X : abelian_variety_data g q C ⊥} {ψ : Fin m → V (Fin g) → ℂ}

section
variable {Ω : Matrix (Fin g) (Fin g) ℂ}

private noncomputable def scaled_product_cubic (F G : V (Fin g) → ℂ) (x : V (Fin g)) : ℂ :=
  F ((2 : ℝ)⁻¹ • x) * G ((2 : ℝ)⁻¹ • x) ^ 3

private theorem scaled_product_translation (F G : V (Fin g) → ℂ) (w : V (Fin g)) :
    sqrt_eight_lambda_eta 1 ((2 : ℝ) • w) (scaled_product_cubic F G) = scaled_product_cubic (sqrt_eight_lambda_eta 1 w F) (sqrt_eight_lambda_eta 1 w G) := by
  funext x
  have e : ex ((1 : ℝ) * sym ((2 : ℝ) • w) x) = ex ((1 : ℝ) * sym w ((2 : ℝ)⁻¹ • x)) ^ 4 := by
    rw [ex, ex, ← Complex.exp_nat_mul, sym_smul_left_theta_exponential_symmetry, sym_smul_right_theta_exponential_symmetry]
    congr 1
    push_cast
    ring
  simp only [sqrt_eight_lambda_eta, scaled_product_cubic, e, smul_add, inv_smul_smul₀ (two_ne_zero' ℝ)]
  ring

private theorem scaled_product_scalar_mult (a b : ℂ) (F G : V (Fin g) → ℂ) :
    scaled_product_cubic (a • F) (b • G) = (a * b ^ 3) • scaled_product_cubic F G := by
  funext x
  simp only [scaled_product_cubic, Pi.smul_apply, smul_eq_mul]
  ring

private theorem smoothness_rescaling {F : V (Fin g) → ℂ} (hF : structure_differentiable_at_zero Ω 1 F) :
    structure_differentiable_at_zero Ω (1 / 4) fun x => F ((2 : ℝ)⁻¹ • x) := by
  obtain ⟨f, hf, val⟩ := hF
  refine ⟨fun z => f ((((2 : ℝ)⁻¹ : ℝ) : ℂ) • z), by fun_prop, fun x => ?_⟩
  simp only [val, Prod.smul_fst, real_to_complex_smul, omega_form_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  congr 2
  push_cast
  ring

private theorem additive_product {k k' : ℝ} {F G : V (Fin g) → ℂ} (hF : structure_differentiable_at_zero Ω k F) (hG : structure_differentiable_at_zero Ω k' G) :
    structure_differentiable_at_zero Ω (k + k') (F * G) := by
  obtain ⟨f, hf, e⟩ := hF
  obtain ⟨f', hf', e'⟩ := hG
  refine ⟨f * f', hf.mul hf', fun a => ?_⟩
  rw [Pi.mul_apply, Pi.mul_apply, e, e', Complex.ofReal_add, add_mul, ex_additive_law]
  ring

private theorem theta_product_smooth_and_nonzero (h : symmetric_positive_definite_imaginary Ω) (p u : V (Fin g)) : structure_differentiable_at_zero Ω 1 (scaled_product_cubic (sqrt_eight_lambda_eta 1 p (relation_data_fast_growing_bounds_algebraic Ω)) (sqrt_eight_lambda_eta 1 u (relation_data_fast_growing_bounds_algebraic Ω))) ∧
    scaled_product_cubic (sqrt_eight_lambda_eta 1 p (relation_data_fast_growing_bounds_algebraic Ω)) (sqrt_eight_lambda_eta 1 u (relation_data_fast_growing_bounds_algebraic Ω)) ≠ 0 := by
  have c_prime_is_valid (t) := smoothness_rescaling (h.c_prime_is_valid.sqrt_eight_lambda_eta h t)
  have ne (t) : (fun x => sqrt_eight_lambda_eta 1 t (relation_data_fast_growing_bounds_algebraic Ω) ((2 : ℝ)⁻¹ • x)) ≠ 0 := fun z => h.nonzero_complex_exponential_fundamentals (funext fun y => by
    have := congrFun z ((2 : ℝ) • (y - t))
    rw [inv_smul_smul₀ two_ne_zero, sqrt_eight_lambda_eta, sub_add_cancel] at this
    exact (mul_eq_zero.1 this).resolve_left (exp_complex_nonzero _))
  have h₂ := additive_product (c_prime_is_valid u) (c_prime_is_valid u)
  have h₃ := additive_product h₂ (c_prime_is_valid u)
  have e : scaled_product_cubic (sqrt_eight_lambda_eta 1 p (relation_data_fast_growing_bounds_algebraic Ω)) (sqrt_eight_lambda_eta 1 u (relation_data_fast_growing_bounds_algebraic Ω)) = _ * (_ * _ * _) := funext fun x =>
    congrArg (sqrt_eight_lambda_eta 1 p (relation_data_fast_growing_bounds_algebraic Ω) ((2 : ℝ)⁻¹ • x) * ·) (pow_three' (sqrt_eight_lambda_eta 1 u (relation_data_fast_growing_bounds_algebraic Ω) ((2 : ℝ)⁻¹ • x)))
  rw [e]
  exact ⟨by simpa only [show (1 / 4 : ℝ) + (1 / 4 + 1 / 4 + 1 / 4) = 1 by norm_num] using additive_product (c_prime_is_valid p) h₃,
    (c_prime_is_valid p).mul_T_ne_zero h h₃ (ne p) (h₂.mul_T_ne_zero h (c_prime_is_valid u) ((c_prime_is_valid u).mul_T_ne_zero h (c_prime_is_valid u) (ne u) (ne u)) (ne u))⟩

private theorem theta_translation_formula (h : symmetric_positive_definite_imaginary Ω) (l) (p : V (Fin g)) : sqrt_eight_lambda_eta 1 (lattice_span l) (sqrt_eight_lambda_eta 1 p (relation_data_fast_growing_bounds_algebraic Ω)) =
    (ex (2 * sym p (lattice_span l)) * ex (l.1 ⬝ᵥ l.2 : ℤ)) • sqrt_eight_lambda_eta 1 p (relation_data_fast_growing_bounds_algebraic Ω) := by
  have e := gaussian_shift_composition 1 p (lattice_span l) (relation_data_fast_growing_bounds_algebraic Ω)
  rw [h.gaussian_shift_on_base, smul_compat_theta_exponential_symmetry, ← exp_int_one] at e
  rw [mul_smul, e, gaussian_shift_composition, add_comm p, smul_smul, ← ex_additive_law, sym_antisymmetric_theta_exponential_symmetry (lattice_span l)]
  congr 2
  push_cast
  ring

private theorem theta_span_by_scaled_products (h : symmetric_positive_definite_imaginary Ω) (t : V (Fin g)) : sqrt_eight_lambda_eta 1 t (relation_data_fast_growing_bounds_algebraic Ω) ∈ Submodule.span ℂ (Set.range fun l =>
    scaled_product_cubic (sqrt_eight_lambda_eta 1 ((2 : ℝ) • t + (4 : ℝ)⁻¹ • lattice_span l) (relation_data_fast_growing_bounds_algebraic Ω)) (sqrt_eight_lambda_eta 1 ((4 : ℝ)⁻¹ • lattice_span l) (relation_data_fast_growing_bounds_algebraic Ω))) := by
  obtain ⟨c_prime_is_valid, ne⟩ := theta_product_smooth_and_nonzero h ((3 / 2 : ℝ) • t) ((-1 / 2 : ℝ) • t)
  choose c hc using theta_projection_eigenvalue (m := 2) h even_two c_prime_is_valid fun l => by
    rw [Nat.cast_ofNat, scaled_product_translation, theta_translation_formula h, theta_translation_formula h, scaled_product_scalar_mult, pow_three', sym_smul_left_theta_exponential_symmetry,
      sym_smul_left_theta_exponential_symmetry]
    simp only [← ex_additive_law]
    rw [ex_periodic_mod_two (t := 0) (2 * (l.1 ⬝ᵥ l.2)) (by push_cast; ring), ex_zero, one_smul]
  obtain ⟨b, -, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    ((theta_projection_sum_identity (m := 2)).trans_ne (smul_ne_zero (Nat.cast_ne_zero.2 Fintype.card_ne_zero) ne))
  have c₀ : c b ≠ 0 := fun z => hb (by rw [hc, z, zero_smul])
  have e := congrArg (sqrt_eight_lambda_eta 1 (t - scaled_y0 b)) (hc b)
  rw [smul_compat_theta_exponential_symmetry, gaussian_shift_composition, sub_add_cancel, smul_smul, ← inv_smul_eq_iff₀ (mul_ne_zero c₀ (exp_complex_nonzero _)), P, sum_compat] at e
  rw [← e]
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun d _ => ?_)
  have w : t - scaled_y0 b + lattice_span (up d) = (2 : ℝ) • ((2 : ℝ)⁻¹ • t + (4 : ℝ)⁻¹ • lattice_span ((2 : ℤ) • up d + (-1 : ℤ) • up b)) := by
    rw [isogeny_addition_formula, embed_int_smul, embed_int_smul, eq_scaled_up]
    push_cast
    module
  rw [S, smul_compat_theta_exponential_symmetry, smul_compat_theta_exponential_symmetry, gaussian_shift_composition, w, scaled_product_translation, gaussian_shift_composition, gaussian_shift_composition, scaled_product_scalar_mult]
  iterate 4 refine Submodule.smul_mem _ _ ?_
  refine Submodule.subset_span ⟨(2 : ℤ) • up d + (-1 : ℤ) • up b, ?_⟩
  beta_reduce
  congr 2 <;> module

end

private theorem mvpolynomial_aeval_first_component (Q : MvPolynomial (Fin m) ℂ) (x : V (Fin g)) : aeval ψ Q x = eval (fun i => ψ i x) Q := by
  induction Q using MvPolynomial.induction_on <;> simp [*]

private theorem abelian_variety_data.theta_span_condition_theta_galois_modular.trace_valuation_submodule (s : X.theta_span_condition_theta_galois_modular ψ) (j : ℕ) {t : V (Fin g)}
    (ht : integer_symplectic_pairing X.map.ker ((16 : ℝ) • (2 : ℝ) ^ j • t)) : (fun x => sqrt_eight_lambda_eta 1 t (relation_data_fast_growing_bounds_algebraic X.Ω) ((2 : ℝ) ^ j • x)) ∈
      (homogeneousSubmodule (Fin m) ℂ (4 ^ j)).map (aeval ψ).toLinearMap := by
  induction j generalizing t with
  | zero =>
    simp only [pow_zero, one_smul] at ht ⊢
    obtain ⟨c, hc⟩ := s.theta_constant_factorization ht
    have : (fun x => sqrt_eight_lambda_eta 1 t (relation_data_fast_growing_bounds_algebraic X.Ω) x) = ∑ i, c i • ψ i := funext fun x => by
      rw [hc, Finset.sum_apply]
      rfl
    rw [this]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ⟨MvPolynomial.X i, isHomogeneous_X _ _, aeval_X _ _⟩
  | succ j ih =>
    refine (Submodule.span_le (p := Submodule.comap (LinearMap.funLeft ℂ ℂ fun x => (2 : ℝ) ^ (j + 1) • x)
      ((homogeneousSubmodule (Fin m) ℂ (4 ^ (j + 1))).map (aeval ψ).toLinearMap))).2 ?_ (theta_span_by_scaled_products X.symm_implies t)
    rintro _ ⟨l, rfl⟩
    have dual : integer_symplectic_pairing X.map.ker ((16 : ℝ) • (2 : ℝ) ^ j • (4 : ℝ)⁻¹ • lattice_span l) := fun y hy => by
      obtain ⟨l', rfl⟩ := X.integral y hy
      rw [sym_smul_left_theta_exponential_symmetry, sym_smul_left_theta_exponential_symmetry, sym_smul_left_theta_exponential_symmetry, sym_of_embed_pair_formula]
      generalize l.1 ⬝ᵥ l'.2 - l.2 ⬝ᵥ l'.1 = z
      exact ⟨4 * 2 ^ j * z, by push_cast; ring⟩
    obtain ⟨Q, hQ, e⟩ := ih (t := (2 : ℝ) • t + (4 : ℝ)⁻¹ • lattice_span l) (by
      rw [smul_add, smul_add, smul_smul _ 2, ← pow_succ]
      exact ht.add dual)
    obtain ⟨R, hR, e'⟩ := ih dual
    refine ⟨Q * R ^ 3, ?_, funext fun x => ?_⟩
    · rw [show 4 ^ (j + 1) = 4 ^ j + 4 ^ j * 3 by ring]
      exact IsHomogeneous.mul hQ (IsHomogeneous.pow hR 3)
    · rw [AlgHom.toLinearMap_apply] at e e' ⊢
      rw [map_mul, map_pow, e, e', LinearMap.funLeft_apply]
      simp only [scaled_product_cubic, smul_smul, pow_succ' (2 : ℝ), inv_mul_cancel_left₀ (two_ne_zero' ℝ)]
      rfl

theorem abelian_variety_data.theta_span_condition_theta_galois_modular.smooth_periodic_is_polynomial (s : X.theta_span_condition_theta_galois_modular ψ) (j : ℕ) {F : V (Fin g) → ℂ} (c_prime_is_valid : structure_differentiable_at_zero X.Ω 1 F)
    (period : ∀ l, X.map l = 0 → sqrt_eight_lambda_eta 1 ((16 * 2 ^ j) • l) F = F) : ∃ Q : MvPolynomial (Fin m) ℂ,
      Q.IsHomogeneous (4 ^ j) ∧ ∀ x, F (2 ^ j • x) = eval (fun i => ψ i x) Q := by
  have cast (x : V (Fin g)) : 2 ^ j • x = (2 : ℝ) ^ j • x := by
    rw [← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_pow, Nat.cast_ofNat]
  have r₀ : (2 : ℝ) ^ j ≠ 0 := by positivity
  obtain ⟨Y, sym_implies, -, hY⟩ := X.scaling_action_existence (n := 2 ^ j) (by positivity)
  rw [Nat.cast_pow, Nat.cast_ofNat] at hY
  have mem := span_membership_from_condition_matrix_quadratic_forms_2 _ _ _ _ Y F ⟨sym_implies ▸ c_prime_is_valid, fun l hl => by
    have := period _ ((hY l).symm.trans hl)
    rwa [mul_smul, cast, smul_inv_smul₀ r₀] at this⟩
  obtain ⟨Q, hQ, e⟩ := (Submodule.span_le (p := Submodule.comap (LinearMap.funLeft ℂ ℂ fun x => (2 : ℝ) ^ j • x)
    ((homogeneousSubmodule (Fin m) ℂ (4 ^ j)).map (aeval ψ).toLinearMap))).2 (by
      rintro _ ⟨b, rfl⟩
      unfold abelian_variety_data.sigma_eval_def
      split_ifs with d
      · rw [sym_implies]
        refine s.trace_valuation_submodule j fun y hy => ?_
        obtain ⟨n, hn⟩ := d ((2 : ℝ) ^ j • y) ((hY _).trans (by rwa [inv_smul_smul₀ r₀]))
        exact ⟨n, by rw [← hn, smul_comm, sym_smul_left_theta_exponential_symmetry, sym_smul_right_theta_exponential_symmetry]⟩
      · exact Submodule.zero_mem _) mem
  exact ⟨Q, hQ, fun x => by rw [cast, ← mvpolynomial_aeval_first_component]; exact (congrFun e x).symm⟩

theorem abelian_variety_data.theta_span_condition_theta_galois_modular.double_cover_map_congruence (s : X.theta_span_condition_theta_galois_modular ψ) : ∃ D : Fin m → MvPolynomial (Fin m) ℂ,
    ∀ i, (D i).IsHomogeneous 4 ∧ ∀ x, ψ i (2 • x) = eval (fun i => ψ i x) (D i) := by
  choose D hD using fun i => s.smooth_periodic_is_polynomial 1 (s.isTheta i).1 fun l hl => by
    rw [mul_smul]
    exact (s.isTheta i).2 _ (by rw [map_nsmul, hl, smul_zero])
  exact ⟨D, hD⟩

end matrix_quadratic_forms_2
