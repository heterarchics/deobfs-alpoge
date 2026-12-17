import Proofs.integrality_unit_existence

namespace matrix_quadratic_forms_2

open ring_automorphism_lifting.K ring_automorphism_lifting.K.approximation_hypotheses_valuation_definitions vanishing_ideal_cone_geometry Matrix

variable {g h k j n r s t t' : ℕ} {W : Matrix (Fin h) (Fin h) ℂ} {κ ν ν' : ℂ} {R : Subring ℂ} {x z : V (Fin h)}
  {B B' : V (Fin h) → V (Fin h) → ℝ} {F G : V (Fin h) → ℂ} {v w : V (Fin h) →ₗ[ℝ] V (Fin h)}
  {Γ : Subgroup (RingAut ℂ)} {X : shimura_data_matrix_quadratic_forms g k Γ} {N Q' : V (Fin g) →ₗ[ℝ] V (Fin h)} {Q : V (Fin h) →ₗ[ℝ] V (Fin g)}
  {q : ℕ}

private theorem ex_mul_eq_ex_pow (n : ℕ) (s : ℂ) : ex (n * s) = ex s ^ n := by
  rw [ex, mul_left_comm, Complex.exp_nat_mul, ex]

private theorem map_smul_matrix_quadratic_forms_2 (k : ℕ) (m : (Fin h → ℤ) × (Fin h → ℤ)) : lattice_span (k • m) = k • lattice_span m := by
  ext <;> simp [lattice_span]

private theorem map_smul_matrix_quadratic_forms_3 (c : ℚ) (a : pair_of_rational_vectors (Fin g)) : replace_form (c • a) = (c : ℝ) • replace_form a := by
  ext <;> simp [replace_form]

private theorem additive_product {d d' : ℝ} (hF : structure_differentiable_at_zero W d F) (hG : structure_differentiable_at_zero W d' G) : structure_differentiable_at_zero W (d + d') (F * G) := by
  obtain ⟨f, hf, e⟩ := hF
  obtain ⟨f', hf', e'⟩ := hG
  refine ⟨f * f', hf.mul hf', fun a => ?_⟩
  rw [Pi.mul_apply, Pi.mul_apply, e, e', Complex.ofReal_add, add_mul, ex_additive_law]
  ring

private theorem gauss_sum_power_rule (hF : structure_differentiable_at_zero W 1 F) (n : ℕ) : structure_differentiable_at_zero W n (F ^ n) := by
  obtain ⟨f, hf, e⟩ := hF
  refine ⟨f ^ n, hf.pow n, fun a => ?_⟩
  rw [Pi.pow_apply, Pi.pow_apply, e, mul_pow, Complex.ofReal_natCast, ex_mul_eq_ex_pow, Complex.ofReal_one, one_mul]

private theorem unnamed_matrix_quadratic_forms_3 (hW : symmetric_positive_definite_imaginary W) (κ : ℂ) (k : ℕ) (l) : structure_differentiable_at_zero W 1 (scaled_lattice_function_definition W κ k · l) :=
  (hW.c_prime_is_valid.sqrt_eight_lambda_eta hW _).smul κ

private theorem gauge_existence {Ω : Matrix (Fin g) (Fin g) ℂ} (sym_implies : symmetric_positive_definite_imaginary Ω) {d : ℝ} {H : V (Fin g) → ℂ} (hH : structure_differentiable_at_zero Ω d H)
    {T : V (Fin h) → V (Fin g)} {M : Matrix (Fin g) (Fin h) ℂ} (hM : ∀ a, affine_transform Ω (T a) = M *ᵥ affine_transform W a)
    (hB : ∀ a b, B a b = d * sym (T a) (T b)) : ∃ (v : V (Fin h) → Fin h → ℂ) (f : (Fin h → ℂ) → ℂ),
      Differentiable ℂ f ∧ (∀ a, H (T a) = ex (v a ⬝ᵥ affine_transform W a) * f (affine_transform W a)) ∧
        ∀ a b, v a ⬝ᵥ affine_transform W b = v b ⬝ᵥ affine_transform W a + B a b := by
  obtain ⟨f, hf, e⟩ := hH
  refine ⟨fun a => (d : ℂ) • (cast_to_complex (T a).1 ᵥ* M), fun z => f (M *ᵥ z), hf.comp (differentiable_pi.2 fun j => ?_),
    fun a => ?_, fun a b => ?_⟩
  · simp only [mulVec, dotProduct]
    fun_prop
  · simp only [e, smul_dotProduct, ← dotProduct_mulVec, ← hM, smul_eq_mul]
  · simp only [smul_dotProduct, ← dotProduct_mulVec, ← hM, smul_eq_mul, hB]
    rw [sym_antisymmetry_identity sym_implies.1 (T a), Complex.ofReal_mul, mul_add]

private theorem shift_identity_matrix_quadratic_forms_3 (hW : symmetric_positive_definite_imaginary W) (k₀ : k ≠ 0) (z : V (Fin h)) (l m) :
    ex (sym (k • lattice_span m) z) * scaled_lattice_function_definition W κ k (z + k • lattice_span m) l =
      (-1) ^ (k ^ 2 * (m.1 ⬝ᵥ m.2) : ℤ) * scaled_lattice_function_definition W κ k z l := by
  have e₁ : ex ((2 * sym (main_result_degree_four k l) (lattice_span (k • m)) : ℝ) : ℂ) = 1 := by
    rw [main_result_degree_four, map_smul_matrix_quadratic_forms_2, ← Nat.cast_smul_eq_nsmul ℝ, sym_smul_left_theta_exponential_symmetry, sym_smul_right_theta_exponential_symmetry,
      inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 k₀), sym_of_embed_pair_formula, ← complex_exp_two_mul_integer (l.1 ⬝ᵥ m.2 - l.2 ⬝ᵥ m.1)]
    norm_cast
  have e₂ : (k • m).1 ⬝ᵥ (k • m).2 = k ^ 2 * (m.1 ⬝ᵥ m.2) := by
    rw [Prod.smul_fst, Prod.smul_snd, smul_dotProduct, dotProduct_smul, nsmul_eq_mul, nsmul_eq_mul, sq, mul_assoc]
  have e₃ : ex (sym (lattice_span (k • m)) z) * ex (-(sym (lattice_span (k • m)) z : ℝ)) = 1 := by rw [← ex_additive_law, add_neg_cancel, ex_zero]
  rw [← map_smul_matrix_quadratic_forms_2, scaled_lattice_function_definition, scaled_lattice_function_definition, theta_quasi_periodicity_complex_exponential_fundamentals hW, e₁, e₂]
  linear_combination (κ * (-1) ^ (k ^ 2 * (m.1 ⬝ᵥ m.2) : ℤ) * sqrt_eight_lambda_eta 1 (main_result_degree_four k l) (relation_data_fast_growing_bounds_algebraic W) z) * e₃

private theorem complex_integral_linear_map.is_rat_evaluation (ratio_le_sum_cross : complex_integral_linear_map W v) (k₀ : k ≠ 0) (l) : IsRat (v (main_result_degree_four k l)) := by
  obtain ⟨m, hm⟩ := ratio_le_sum_cross.integral l
  exact ⟨k, m, k₀, by rw [← map_smul, main_result_degree_four, smul_inv_smul₀ (Nat.cast_ne_zero.2 k₀), hm]⟩

theorem modular_form_like_structure.mul (hF : modular_form_like_structure W R r t B F) (hG : modular_form_like_structure W R r t' B' G) :
    modular_form_like_structure W R r (t + t') (B + B') (F * G) := by
  obtain ⟨v, f, hf, e, s⟩ := hF.c_prime_is_valid
  obtain ⟨v', f', hf', e', s'⟩ := hG.c_prime_is_valid
  refine ⟨⟨v + v', f * f', hf.mul hf', fun a => ?_, fun a b => ?_⟩, fun l x => ?_,
    fun i l => R.mul_mem (hF.value i l) (hG.value i l)⟩
  · rw [Pi.mul_apply, Pi.mul_apply, Pi.add_apply, add_dotProduct, ex_additive_law, e, e']
    ring
  · simp only [Pi.add_apply, add_dotProduct, s a b, s' a b, Complex.ofReal_add]
    ring
  · simp only [Pi.add_apply, Pi.mul_apply, Complex.ofReal_add, ex_additive_law, pow_add]
    rw [mul_mul_mul_comm, hF.period, hG.period, mul_mul_mul_comm]

theorem modular_form_like_structure.pow (hF : modular_form_like_structure W R r t B F) (n : ℕ) : modular_form_like_structure W R r (n * t) (n • B) (F ^ n) := by
  induction n with
  | zero => exact ⟨⟨0, 1, differentiable_const _, by simp [ex_zero], by simp⟩, by simp [ex_zero], by simp⟩
  | succ n ih =>
    rw [Nat.succ_mul, succ_nsmul, pow_succ]
    exact ih.mul hF

theorem modular_form_like_structure.implies_matrix_quadratic_forms_4 (hF : modular_form_like_structure W R r t B F) (hW : symmetric_positive_definite_imaginary W) (hB : ∀ a b, B a b = n * sym a b) : structure_differentiable_at_zero W n F := by
  obtain ⟨v, f, hf, e, s⟩ := hF.c_prime_is_valid
  obtain ⟨P, hP⟩ := hW.lift_equiv_from_images
  let u : V (Fin h) → Fin h → ℂ := fun a => v a - (n : ℂ) • cast_to_complex a.1
  have symm (a b) : u a ⬝ᵥ affine_transform W b = u b ⬝ᵥ affine_transform W a := by
    simp only [u, sub_dotProduct, smul_dotProduct, smul_eq_mul]
    rw [s a b, hB, sym_antisymmetry_identity hW.1 a b]
    push_cast
    ring
  let c : (Fin h → ℂ) → ℂ := fun z => ∑ j, (u (P.symm (Pi.single j 1)) ⬝ᵥ z) * z j
  have hc (a) : c (affine_transform W a) = u a ⬝ᵥ affine_transform W a := Finset.sum_congr rfl fun j _ => by
    rw [← symm, ← hP, P.apply_symm_apply, dotProduct_single, mul_one]
  refine ⟨fun z => ex (c z) * f z, (complex_exp_differentiable_complex_exponential_fundamentals.comp ?_).mul hf, fun a => ?_⟩
  · simp only [c, dotProduct]
    fun_prop
  · rw [e, ← mul_assoc, ← ex_additive_law, hc, sub_dotProduct, smul_dotProduct, smul_eq_mul, Complex.ofReal_natCast,
      add_sub_cancel]

theorem complex_integral_linear_map.shifted_matrix_quadratic_forms (ratio_le_sum_cross : complex_integral_linear_map W v) (hW : symmetric_positive_definite_imaginary W) (b : integrality_condition_matrix_quadratic_forms_2 r W κ R) (r₀ : r ≠ 0) (n : ℕ)
    (l) : modular_form_like_structure W R r (r * n) (fun a c => sym (n • a - 2 • v a) (n • c - 2 • v c))
      fun a => scaled_lattice_function_definition W κ (r ^ 2) (n • a - 2 • v a) l := by
  obtain ⟨M, hM⟩ := ratio_le_sum_cross.complex
  let u : V (Fin h) →ₗ[ℝ] V (Fin h) := n • LinearMap.id - 2 • v
  have lin (m m') (e : v (lattice_span m) = lattice_span m') : u (lattice_span m) = lattice_span (n • m - 2 • m') := by
    rw [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.smul_apply, e]
    ext <;> simp [lattice_span]
  have hu : complex_integral_linear_map W u := by
    refine ⟨⟨n • 1 - 2 • M, fun a => ?_⟩, fun m => (ratio_le_sum_cross.integral m).elim fun m' e => ⟨_, lin m m' e⟩⟩
    rw [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.smul_apply, sub_mulVec, smul_mulVec, smul_mulVec,
      one_mulVec, ← hM, sub_eq_add_neg, omega_form_additive, omega_form_neg, ← Nat.cast_smul_eq_nsmul ℝ,
      ← Nat.cast_smul_eq_nsmul ℝ, omega_form_smul, omega_form_smul, Complex.ofReal_natCast, Complex.ofReal_natCast,
      Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul, ← sub_eq_add_neg, LinearMap.id_apply]
  change modular_form_like_structure W R r (r * n) (fun a c => sym (u a) (u c)) fun a => scaled_lattice_function_definition W κ (r ^ 2) (u a) l
  clear_value u
  obtain ⟨M', hM'⟩ := hu.complex
  refine ⟨gauge_existence hW (unnamed_matrix_quadratic_forms_3 hW κ _ l) hM' fun a c => (one_mul _).symm, fun m x => ?_,
    fun i m => b.in_R (pow_ne_zero 2 r₀) (hu.is_rat_evaluation (pow_ne_zero i r₀) m) l⟩
  obtain ⟨m', e⟩ := ratio_le_sum_cross.integral m
  obtain ⟨c, hc⟩ : Even ((r : ℤ) ^ 4 * n ^ 2 - r * n) := by
    simp only [Int.even_sub, Int.even_mul, Int.even_pow]
    tauto
  rw [map_add, map_nsmul, lin m m' e, shift_identity_matrix_quadratic_forms_3 hW (pow_ne_zero 2 r₀), ← zpow_natCast, ← _root_.zpow_mul,
    ← exp_int_one, ← exp_int_one]
  congr 1
  refine ex_periodic_mod_two (c * (m.1 ⬝ᵥ m.2) + r ^ 4 * (2 * (m'.1 ⬝ᵥ m'.2) - n * (m.1 ⬝ᵥ m'.2 + m'.1 ⬝ᵥ m.2))) ?_
  norm_cast
  simp only [Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, sub_dotProduct, dotProduct_sub,
    smul_dotProduct, dotProduct_smul]
  simp only [nsmul_eq_mul]
  push_cast
  linear_combination (m.1 ⬝ᵥ m.2) * hc

theorem complex_integral_linear_map.squared_matrix_quadratic_forms (ratio_le_sum_cross : complex_integral_linear_map W v) (hW : symmetric_positive_definite_imaginary W) (b : integrality_condition_matrix_quadratic_forms_2 r W κ R) (r₀ : r ≠ 0) (l) :
    modular_form_like_structure W R r 0 (fun a c => 2 * sym (v a) (v c)) fun a => scaled_lattice_function_definition W κ (r ^ 2) (v a) l ^ 2 := by
  obtain ⟨M, hM⟩ := ratio_le_sum_cross.complex
  refine ⟨gauge_existence hW (gauss_sum_power_rule (unnamed_matrix_quadratic_forms_3 hW κ _ l) 2) hM fun a c => by norm_num, fun m x => ?_,
    fun i m => R.pow_mem (b.in_R (pow_ne_zero 2 r₀) (ratio_le_sum_cross.is_rat_evaluation (pow_ne_zero i r₀) m) l) 2⟩
  obtain ⟨m', e⟩ := ratio_le_sum_cross.integral m
  rw [map_add, map_nsmul, e, Complex.ofReal_mul, Complex.ofReal_ofNat, ← Nat.cast_ofNat (R := ℂ), ex_mul_eq_ex_pow, ← mul_pow,
    shift_identity_matrix_quadratic_forms_3 hW (pow_ne_zero 2 r₀), mul_pow, ← zpow_natCast, ← _root_.zpow_mul, mul_comm _ ((2 : ℕ) : ℤ),
    _root_.zpow_mul]
  simp

theorem shimura_data_matrix_quadratic_forms.isogeny_data_structure_matrix_quadratic_forms.lattice_function_integral_bound (e : X.isogeny_data_structure_matrix_quadratic_forms W N Q' Q q n) (r₀ : r ≠ 0) {d : ℕ} {F : V (Fin g) → ℂ}
    (hF : is_periodic_function_matrix_quadratic_forms X.Ω X.lattice (r ^ 4 * q * d) F) (int : X.minimal_at_v r R F) :
    modular_form_like_structure W R r 0 (fun a c => d * sym (N (Q a)) (N (Q c))) fun a => F (((r ^ 2 : ℕ) : ℝ)⁻¹ • Q a) := by
  obtain ⟨M, hM⟩ := e.bounded_degree_polynomial_representation_height_integrality_etal.2.2.1
  have r₁ : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.2 r₀
  refine ⟨gauge_existence X.symm_implies hF.1 (M := (((r ^ 2 : ℕ) : ℝ)⁻¹ : ℝ) • M) (fun a => ?_) fun a c => ?_,
    fun m x => ?_, fun i m => ?_⟩
  · rw [omega_form_smul, hM, smul_mulVec, Complex.coe_smul]
  · rw [e.pullback, sym_smul_left_theta_exponential_symmetry, sym_smul_right_theta_exponential_symmetry]
    push_cast
    field_simp
  · obtain ⟨l, hl, el⟩ := e.mvpoly_eq_sum_monomials_from_support m
    rw [pow_zero, one_mul, ← congrFun (hF.2 l hl) (_ • Q x), sqrt_eight_lambda_eta, e.pullback, map_add, map_nsmul, el, smul_add,
      ← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀ (Nat.cast_ne_zero.2 (pow_ne_zero 2 r₀)), sym_smul_left_theta_exponential_symmetry,
      sym_smul_right_theta_exponential_symmetry]
    congr 2
    norm_cast
    push_cast
    field_simp
  · obtain ⟨l, hl, el⟩ := e.mvpoly_eq_sum_monomials_from_support m
    have r₂ : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.2 r₀
    have := int (2 + i) (((r ^ (2 + i) : ℕ) : ℚ)⁻¹ • l) (by
      rwa [← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ (Nat.cast_ne_zero.2 (pow_ne_zero _ r₀))])
    rw [map_smul_matrix_quadratic_forms_3, ← el, pow_add, Rat.cast_inv, Rat.cast_natCast, Nat.cast_mul, mul_inv, mul_smul] at this
    rwa [main_result_degree_four, map_smul]

theorem shimura_data_matrix_quadratic_forms.isogeny_data_structure_matrix_quadratic_forms.periodic_function_kernel_bound (e : X.isogeny_data_structure_matrix_quadratic_forms W N Q' Q q n) (b : integrality_condition_matrix_quadratic_forms_2 r W κ R) (r₀ : r ≠ 0) (l l')
    {d : ℕ} (odd : Odd d) {F : V (Fin g) → ℂ} (hF : F = fun a =>
      scaled_lattice_function_definition W κ (r ^ 2) (N (r ^ 2 • a)) l * scaled_lattice_function_definition W κ (r ^ 2) (N (r ^ 2 • a)) l' ^ d) :
    is_periodic_function_matrix_quadratic_forms X.Ω X.lattice (r ^ 4 * q * (d + 1)) F ∧ X.minimal_at_v r R F := by
  obtain ⟨M, hM⟩ := e.bounded_degree_polynomial_representation_height_integrality_etal.1.1
  have k₀ := pow_ne_zero 2 r₀
  have form (a c) : sym (r ^ 2 • N a) (N (r ^ 2 • c)) = (r ^ 4 * q : ℕ) * sym a c := by
    rw [map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, ← Nat.cast_smul_eq_nsmul ℝ, sym_smul_left_theta_exponential_symmetry, sym_smul_right_theta_exponential_symmetry, e.pullback]
    push_cast
    ring
  subst hF
  refine ⟨⟨?_, fun m hm => funext fun a => ?_⟩, fun i a ha => ?_⟩
  · have := structure_differentiable_at_zero.prod_2 (k := (r ^ 4 * q * (d + 1) : ℕ)) X.symm_implies (α := Unit) (fun _ => e.symm_implies)
      (fun _ => additive_product (unnamed_matrix_quadratic_forms_3 e.symm_implies κ (r ^ 2) l) (gauss_sum_power_rule (unnamed_matrix_quadratic_forms_3 e.symm_implies κ (r ^ 2) l') d))
      (fun _ => r ^ 2 • N) (fun _ => r ^ 2 • M) (fun _ a => by
        rw [LinearMap.smul_apply, ← Nat.cast_smul_eq_nsmul ℝ, omega_form_smul, hM, Complex.ofReal_natCast,
          Nat.cast_smul_eq_nsmul, smul_mulVec]) fun a c => by
        rw [Fintype.sum_unique, LinearMap.smul_apply, LinearMap.smul_apply, ← map_nsmul N _ c, form]
        push_cast
        ring
    simpa only [Fintype.prod_unique, Pi.mul_apply, Pi.pow_apply, LinearMap.smul_apply, map_nsmul] using this
  · obtain ⟨u, hu⟩ := e.carlson_lucks_image_in_E m hm
    have s : ((r ^ 4 * q * (d + 1) : ℕ) : ℝ) * (sym (replace_form m) a : ℂ) =
        sym (r ^ 2 • lattice_span u) (N (r ^ 2 • a)) + d * sym (r ^ 2 • lattice_span u) (N (r ^ 2 • a)) := by
      rw [← hu, form]
      push_cast
      ring
    have sign : ((-1 : ℂ) ^ ((r ^ 2 : ℕ) ^ 2 * (u.1 ⬝ᵥ u.2) : ℤ)) ^ (d + 1) = 1 := by
      rw [← zpow_natCast, ← _root_.zpow_mul, mul_comm, _root_.zpow_mul, zpow_natCast, odd.add_one.neg_one_pow,
        _root_.one_zpow]
    rw [sqrt_eight_lambda_eta, s, ex_additive_law, ex_mul_eq_ex_pow, smul_add, map_add, map_nsmul N _ (replace_form m), hu, mul_mul_mul_comm, ← mul_pow,
      shift_identity_matrix_quadratic_forms_3 e.symm_implies k₀, shift_identity_matrix_quadratic_forms_3 e.symm_implies k₀, mul_pow, mul_mul_mul_comm, ← pow_succ', sign,
      one_mul]
  · obtain ⟨u, hu⟩ := e.carlson_lucks_image_in_E _ ha
    have rat : IsRat (N (r ^ 2 • replace_form a)) := ⟨r ^ i, r ^ 2 • u, pow_ne_zero i r₀, by
      rw [map_smul_matrix_quadratic_forms_2, ← hu, ← Nat.cast_smul_eq_nsmul ℚ _ a, map_smul_matrix_quadratic_forms_3, Rat.cast_natCast, map_nsmul, map_smul, smul_comm]⟩
    exact R.mul_mem (b.in_R k₀ rat l) (R.pow_mem (b.in_R k₀ rat l') d)

end matrix_quadratic_forms_2
