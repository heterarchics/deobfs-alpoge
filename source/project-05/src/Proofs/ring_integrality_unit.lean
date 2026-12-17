import Proofs.rational_symplectic_cast
import Proofs.torsion_algebraic_integers
import Proofs.complex_lattice_structure

section

open multivariate_polynomial_homogeneous.gaussian_sum_identities
namespace matrix_quadratic_forms

open Matrix

variable {g h k j n r s t t' : ℕ} {W : Matrix (Fin h) (Fin h) ℂ} {κ ν ν' : ℂ} {R : Subring ℂ}
    {x z : phase_space_pair (Fin h)}
  {B B' : phase_space_pair (Fin h) → phase_space_pair (Fin h) → ℝ} {F G : phase_space_pair (Fin h) →
    ℂ} {v w : phase_space_pair (Fin h) →ₗ[ℝ] phase_space_pair (Fin h)}

namespace integrality_condition_matrix_quadratic_forms_3

theorem mono {R' : Subring ℂ} (b : integrality_condition_matrix_quadratic_forms_3 r W κ R) (le : R ≤ R') : integrality_condition_matrix_quadratic_forms_3 r W κ R' :=
  ⟨le b.1, fun t => le (b.2.1 t), fun a => have ⟨h₀, h₁, j, h₂, h₃⟩ := b.2.2 a
    ⟨h₀, fun i => le (h₁ i), j, h₂, le h₃⟩⟩

theorem integer_multiple_in_ring (b : integrality_condition_matrix_quadratic_forms_3 r W κ R) (hx : rational_phase_space_point x)
    (hz : rational_phase_space_point z) (t : ℤ) : complex_exponential_factor (t * symplectic_form_gaussian_sum_identities x z) ∈ R := by
  obtain ⟨q, e⟩ := ratio_of_algebraic_is_rational hx hz
  simpa [e] using b.2.1 (t * q)

theorem scaled_element_in_ring (b : integrality_condition_matrix_quadratic_forms_3 r W κ R) (hx : rational_phase_space_point x) : κ * gauss_sum_shifted W x ∈ R := by
  obtain ⟨a, rfl⟩ := integral_element_has_preimage hx
  obtain ⟨-, -, c, -⟩ := b.2.2 a
  simpa using (b.2.2 (a - scale_lattice_point_rat c)).2.1 c

theorem unit_exists_in_ring (b : integrality_condition_matrix_quadratic_forms_3 r W κ R) (hx : rational_phase_space_point x) :
    ∃ l, ∃ u ∈ R, u * (κ * gauss_sum_shifted W (x + scaled_lattice_vector_matrix_quadratic_forms_3 r l)) = 1 := by
  obtain ⟨a, rfl⟩ := integral_element_has_preimage hx
  obtain ⟨-, -, c, h₀, h₁⟩ := b.2.2 a
  refine ⟨pair_nat_to_int_cast c, _, h₁, ?_⟩
  rw [scaled_lattice_vector_matrix_quadratic_forms_3, ← canonical_rep_formula, ← map_compatible_with_embedding,
    ← map_additive_matrix_quadratic_forms]
  exact div_mul_cancel₀ _ h₀

theorem ternary_operation_in_ring (b : integrality_condition_matrix_quadratic_forms_3 r W κ R) (k₀ : k ≠ 0) (hx : rational_phase_space_point x) (l) :
    theta_function_scaled W κ k x l ∈ R := by
  have u : rational_phase_space_point (scaled_lattice_vector_matrix_quadratic_forms_3 k l) := inverse_scalar_preserves_algebraic_integer (embedding_satisfies_condition l) k₀
  rw [theta_function_scaled, gauss_kernel_twist, mul_left_comm]
  exact R.mul_mem (by
    simpa using b.integer_multiple_in_ring u hx 1) (b.scaled_element_in_ring (condition_additive hx u))

theorem factor_out_exact_order (b : integrality_condition_matrix_quadratic_forms_3 r W κ R) (hW : valid_kahler_potential W) (k₀ : k ≠ 0) (l) :
    ∃ u ∈ R, ∃ c : pair_of_fin_functions (Fin h) k,
    ∀ z, theta_function_scaled W κ k z l = u * theta_function_scaled W κ k z (pair_nat_to_int_cast c) := by
  have := NeZero.mk k₀
  obtain ⟨c, hc⟩ := shift_decomposition_mod_m (m := k) l
  obtain ⟨m, hm⟩ := hc 0
  rw [show pair_nat_to_int_cast (0 : pair_of_fin_functions (Fin h) k) = 0 by
    ext <;> simp [pair_nat_to_int_cast], zero_add, zero_add] at hm
  have e₁ : scaled_lattice_vector_matrix_quadratic_forms_3 k l = scale_lattice_point c + cast_integer_to_real_pair m := by
    rw [scaled_lattice_vector_matrix_quadratic_forms_3, hm, lattice_map_additive_gaussian_sum_identities, lattice_map_smul_gaussian_sum_identities, smul_add,
      canonical_rep_formula, Int.cast_natCast,
      inv_smul_smul₀ (Nat.cast_ne_zero.2 k₀)]
  have e₂ := gaussian_integral_composition 1 (scale_lattice_point c) (cast_integer_to_real_pair m) (gauss_sum_shifted W)
  rw [hW.theta_shift_sign, translation_smul_compat, ← integer_power_neg_one,
    ← inv_smul_eq_iff₀ (complex_exp_never_zero _)] at e₂
  refine ⟨_, R.mul_mem (b.integer_multiple_in_ring (embedding_satisfies_condition m)
    (canonical_rep_satisfies_condition c) (-1)) (b.2.1 (m.1 ⬝ᵥ m.2 : ℤ)), c, fun z => ?_⟩
  rw [theta_function_scaled, theta_function_scaled, e₁, ← e₂, scaled_lattice_vector_matrix_quadratic_forms_3,
    ← canonical_rep_formula]
  simp only [Pi.smul_apply, smul_eq_mul, complex_exponential_factor, ← Complex.exp_neg]
  push_cast
  ring_nf

end integrality_condition_matrix_quadratic_forms_3

end matrix_quadratic_forms

end

section

open multivariate_polynomial_homogeneous.gaussian_sum_identities
namespace matrix_quadratic_forms

open Matrix

variable {g h k j n r s t t' : ℕ} {W : Matrix (Fin h) (Fin h) ℂ} {κ ν ν' : ℂ} {R : Subring ℂ}
    {x z : phase_space_pair (Fin h)}
  {B B' : phase_space_pair (Fin h) → phase_space_pair (Fin h) → ℝ} {F G : phase_space_pair (Fin h) →
    ℂ} {v w : phase_space_pair (Fin h) →ₗ[ℝ] phase_space_pair (Fin h)}
  {Γ : Subgroup (RingAut ℂ)} {X : abelian_scheme_data g k Γ} {N Q' : phase_space_pair (Fin g) →ₗ[ℝ] phase_space_pair
    (Fin h)} {Q : phase_space_pair (Fin h) →ₗ[ℝ] phase_space_pair (Fin g)}
  {q : ℕ}

private theorem norm_mul_nat_int (n : ℕ) (s : ℂ) : complex_exponential_factor (n * s) = complex_exponential_factor s ^ n := by
  rw [complex_exponential_factor, mul_left_comm, Complex.exp_nat_mul, complex_exponential_factor]

private theorem map_commutes_smul_matrix_quadratic_forms (k : ℕ) (m : (Fin h → ℤ) × (Fin h → ℤ)) :
    cast_integer_to_real_pair (k • m) = k • cast_integer_to_real_pair m := by
  ext <;> simp [cast_integer_to_real_pair]

private theorem theta_function_product {d d' : ℝ} (hF : oscillatory_integrand_class W d F)
    (hG : oscillatory_integrand_class W d' G) : oscillatory_integrand_class W (d + d') (F * G) := by
  obtain ⟨f, hf, e⟩ := hF
  obtain ⟨f', hf', e'⟩ := hG
  refine ⟨f * f', hf.mul hf', fun a => ?_⟩
  rw [Pi.mul_apply, Pi.mul_apply, e, e', Complex.ofReal_add, add_mul, is_additive_to_multiplicative]
  ring

private theorem valuation_pow_matrix_quadratic_forms (hF : oscillatory_integrand_class W 1 F) (n : ℕ) :
    oscillatory_integrand_class W n (F ^ n) := by
  obtain ⟨f, hf, e⟩ := hF
  refine ⟨f ^ n, hf.pow n, fun a => ?_⟩
  rw [Pi.pow_apply, Pi.pow_apply, e, mul_pow, Complex.ofReal_natCast, norm_mul_nat_int,
    Complex.ofReal_one, one_mul]

private theorem theta_shifted_function_property (hW : valid_kahler_potential W) (κ : ℂ) (k : ℕ) (l) :
    oscillatory_integrand_class W 1 (theta_function_scaled W κ k · l) :=
  (hW.theta_analytic_one.gauss_kernel_twist hW _).smul κ

private theorem exists_int_matrix_factorization {Ω : Matrix (Fin g) (Fin g) ℂ} (sym_implies : valid_kahler_potential Ω) {d : ℝ}
    {H : phase_space_pair (Fin g) → ℂ} (hH : oscillatory_integrand_class Ω d H)
    {T : phase_space_pair (Fin h) → phase_space_pair (Fin g)} {M : Matrix (Fin g) (Fin h) ℂ} (hM : ∀ a,
      shifted_momentum Ω (T a) = M *ᵥ shifted_momentum W a)
    (hB : ∀ a b, B a b = d * symplectic_form_gaussian_sum_identities (T a) (T b)) :
      ∃ (v : phase_space_pair (Fin h) → Fin h → ℂ) (f : (Fin h → ℂ) → ℂ),
      Differentiable ℂ f ∧ (∀ a, H (T a) = complex_exponential_factor (v a ⬝ᵥ shifted_momentum W a) * f (shifted_momentum W a)) ∧
        ∀ a b, v a ⬝ᵥ shifted_momentum W b = v b ⬝ᵥ shifted_momentum W a + B a b := by
  obtain ⟨f, hf, e⟩ := hH
  refine ⟨fun a => (d : ℂ) • (embed_real_to_complex_gaussian_sum_identities (T a).1 ᵥ* M), fun z => f (M *ᵥ z),
    hf.comp (differentiable_pi.2 fun j => ?_),
    fun a => ?_, fun a b => ?_⟩
  · simp only [mulVec, dotProduct]
    fun_prop
  · simp only [e, smul_dotProduct, ← dotProduct_mulVec, ← hM, smul_eq_mul]
  · simp only [smul_dotProduct, ← dotProduct_mulVec, ← hM, smul_eq_mul, hB]
    rw [symmetric_bilinear_form_product_rule sym_implies.1 (T a), Complex.ofReal_mul, mul_add]

private theorem theta_shift_sign_rule (hW : valid_kahler_potential W) (k₀ : k ≠ 0) (z : phase_space_pair (Fin h))
    (l m) :
    complex_exponential_factor (symplectic_form_gaussian_sum_identities (k • cast_integer_to_real_pair m) z) * theta_function_scaled W κ k
      (z + k • cast_integer_to_real_pair m) l =
      (-1) ^ (k ^ 2 * (m.1 ⬝ᵥ m.2) : ℤ) * theta_function_scaled W κ k z l := by
  have e₁ : complex_exponential_factor ((2 * symplectic_form_gaussian_sum_identities (scaled_lattice_vector_matrix_quadratic_forms_3 k l) (cast_integer_to_real_pair (k • m)) : ℝ) : ℂ) = 1 := by
    rw [scaled_lattice_vector_matrix_quadratic_forms_3, map_commutes_smul_matrix_quadratic_forms, ← Nat.cast_smul_eq_nsmul ℝ, bilinear_smul_left,
      bilinear_smul_right,
      inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 k₀), bilinear_on_lattice_components,
        ← complex_exp_even_integer (l.1 ⬝ᵥ m.2 - l.2 ⬝ᵥ m.1)]
    norm_cast
  have e₂ : (k • m).1 ⬝ᵥ (k • m).2 = k ^ 2 * (m.1 ⬝ᵥ m.2) := by
    rw [Prod.smul_fst, Prod.smul_snd, smul_dotProduct, dotProduct_smul, nsmul_eq_mul, nsmul_eq_mul,
      sq, mul_assoc]
  have e₃ : complex_exponential_factor (symplectic_form_gaussian_sum_identities (cast_integer_to_real_pair (k • m)) z) * complex_exponential_factor
    (-(symplectic_form_gaussian_sum_identities (cast_integer_to_real_pair (k • m)) z : ℝ)) = 1 := by
      rw [← is_additive_to_multiplicative, add_neg_cancel, complex_exp_zero]
  rw [← map_commutes_smul_matrix_quadratic_forms, theta_function_scaled, theta_function_scaled, theta_shift_lattice_formula hW,
    e₁, e₂]
  linear_combination (κ * (-1) ^ (k ^ 2 * (m.1 ⬝ᵥ m.2) : ℤ) * gauss_kernel_twist 1 (scaled_lattice_vector_matrix_quadratic_forms_3 k l)
    (gauss_sum_shifted W) z) * e₃

private theorem complex_integral_structure.vector_membership_preserved (boolean_component_weight : complex_integral_structure W v) (k₀ : k ≠ 0) (l) :
    rational_phase_space_point (v (scaled_lattice_vector_matrix_quadratic_forms_3 k l)) := by
  obtain ⟨m, hm⟩ := boolean_component_weight.integral l
  exact ⟨k, m, k₀, by rw [← map_smul, scaled_lattice_vector_matrix_quadratic_forms_3, smul_inv_smul₀ (Nat.cast_ne_zero.2 k₀), hm]⟩

theorem modular_form_data.mul (hF : modular_form_data W R r t B F) (hG : modular_form_data W R r t' B' G) :
    modular_form_data W R r (t + t') (B + B') (F * G) := by
  obtain ⟨v, f, hf, e, s⟩ := hF.gaussians_is_gaussian
  obtain ⟨v', f', hf', e', s'⟩ := hG.gaussians_is_gaussian
  refine ⟨⟨v + v', f * f', hf.mul hf', fun a => ?_, fun a b => ?_⟩, fun l x => ?_,
    fun i l => R.mul_mem (hF.value i l) (hG.value i l)⟩
  · rw [Pi.mul_apply, Pi.mul_apply, Pi.add_apply, add_dotProduct, is_additive_to_multiplicative, e, e']
    ring
  · simp only [Pi.add_apply, add_dotProduct, s a b, s' a b, Complex.ofReal_add]
    ring
  · simp only [Pi.add_apply, Pi.mul_apply, Complex.ofReal_add, is_additive_to_multiplicative, pow_add]
    rw [mul_mul_mul_comm, hF.period, hG.period, mul_mul_mul_comm]

theorem modular_form_data.pow (hF : modular_form_data W R r t B F) (n : ℕ) : modular_form_data W R r (n * t) (n • B) (F ^ n) := by
  induction n with
  | zero =>
    exact ⟨⟨0, 1, differentiable_const _, by simp [complex_exp_zero], by simp⟩, by
      simp [complex_exp_zero], by simp⟩
  | succ n ih =>
    rw [Nat.succ_mul, succ_nsmul, pow_succ]
    exact ih.mul hF

theorem modular_form_data.implies_matrix_quadratic_forms_5 (hF : modular_form_data W R r t B F) (hW : valid_kahler_potential W) (hB : ∀ a b,
    B a b = n * symplectic_form_gaussian_sum_identities a b) : oscillatory_integrand_class W n F := by
  obtain ⟨v, f, hf, e, s⟩ := hF.gaussians_is_gaussian
  obtain ⟨P, hP⟩ := hW.hermitian_positive_definite_diagonalization
  let u : phase_space_pair (Fin h) → Fin h → ℂ := fun a => v a - (n : ℂ) • embed_real_to_complex_gaussian_sum_identities a.1
  have symm (a b) : u a ⬝ᵥ shifted_momentum W b = u b ⬝ᵥ shifted_momentum W a := by
    simp only [u, sub_dotProduct, smul_dotProduct, smul_eq_mul]
    rw [s a b, hB, symmetric_bilinear_form_product_rule hW.1 a b]
    push_cast
    ring
  let c : (Fin h → ℂ) → ℂ := fun z => ∑ j, (u (P.symm (Pi.single j 1)) ⬝ᵥ z) * z j
  have hc (a) : c (shifted_momentum W a) = u a ⬝ᵥ shifted_momentum W a := Finset.sum_congr rfl fun j _ => by
    rw [← symm, ← hP, P.apply_symm_apply, dotProduct_single, mul_one]
  refine ⟨fun z => complex_exponential_factor (c z) * f z, (complex_exp_differentiable_gaussian_sum_identities.comp ?_).mul hf, fun a => ?_⟩
  · simp only [c, dotProduct]
    fun_prop
  · rw [e, ← mul_assoc, ← is_additive_to_multiplicative, hc, sub_dotProduct, smul_dotProduct, smul_eq_mul,
      Complex.ofReal_natCast,
      add_sub_cancel]

theorem complex_integral_structure.shifted_theta_product (boolean_component_weight : complex_integral_structure W v) (hW : valid_kahler_potential W)
    (b : integrality_condition_matrix_quadratic_forms_3 r W κ R) (r₀ : r ≠ 0) (n : ℕ)
    (l) : modular_form_data W R r (r * n) (fun a c => symplectic_form_gaussian_sum_identities (n • a - 2 • v a) (n • c - 2 • v c))
      fun a => theta_function_scaled W κ (r ^ 2) (n • a - 2 • v a) l := by
  obtain ⟨M, hM⟩ := boolean_component_weight.complex
  let u : phase_space_pair (Fin h) →ₗ[ℝ] phase_space_pair (Fin h) := n • LinearMap.id - 2 • v
  have lin (m m') (e : v (cast_integer_to_real_pair m) = cast_integer_to_real_pair m') :
    u (cast_integer_to_real_pair m) = cast_integer_to_real_pair (n • m - 2 • m') := by
    rw [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.smul_apply, e]
    ext <;> simp [cast_integer_to_real_pair]
  have hu : complex_integral_structure W u := by
    refine ⟨⟨n • 1 - 2 • M, fun a => ?_⟩, fun m => (boolean_component_weight.integral m).elim fun m' e => ⟨_, lin m m' e⟩⟩
    rw [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.smul_apply, sub_mulVec, smul_mulVec,
      smul_mulVec,
      one_mulVec, ← hM, sub_eq_add_neg, bilinear_form_additive_gaussian_sum_identities, bilinear_form_neg, ← Nat.cast_smul_eq_nsmul ℝ,
      ← Nat.cast_smul_eq_nsmul ℝ, bilinear_form_smul_gaussian_sum_identities, bilinear_form_smul_gaussian_sum_identities, Complex.ofReal_natCast,
        Complex.ofReal_natCast,
      Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul, ← sub_eq_add_neg, LinearMap.id_apply]
  change modular_form_data W R r (r * n) (fun a c => symplectic_form_gaussian_sum_identities (u a) (u c)) fun a =>
    theta_function_scaled W κ (r ^ 2) (u a) l
  clear_value u
  obtain ⟨M', hM'⟩ := hu.complex
  refine ⟨exists_int_matrix_factorization hW (theta_shifted_function_property hW κ _ l) hM' fun a c => (one_mul _).symm,
    fun m x => ?_,
    fun i m => b.ternary_operation_in_ring (pow_ne_zero 2 r₀) (hu.vector_membership_preserved (pow_ne_zero i r₀) m) l⟩
  obtain ⟨m', e⟩ := boolean_component_weight.integral m
  obtain ⟨c, hc⟩ : Even ((r : ℤ) ^ 4 * n ^ 2 - r * n) := by
    simp only [Int.even_sub, Int.even_mul, Int.even_pow]
    tauto
  rw [map_add, map_nsmul, lin m m' e, theta_shift_sign_rule hW (pow_ne_zero 2 r₀), ← zpow_natCast,
    ← _root_.zpow_mul,
    ← integer_power_neg_one, ← integer_power_neg_one]
  congr 1
  refine periodic_mod_two (c * (m.1 ⬝ᵥ m.2) + r ^ 4 * (2 * (m'.1 ⬝ᵥ m'.2) - n *
    (m.1 ⬝ᵥ m'.2 + m'.1 ⬝ᵥ m.2))) ?_
  norm_cast
  simp only [Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, sub_dotProduct,
    dotProduct_sub,
    smul_dotProduct, dotProduct_smul]
  simp only [nsmul_eq_mul]
  push_cast
  linear_combination (m.1 ⬝ᵥ m.2) * hc

theorem complex_integral_structure.squared_theta (boolean_component_weight : complex_integral_structure W v) (hW : valid_kahler_potential W)
    (b : integrality_condition_matrix_quadratic_forms_3 r W κ R) (r₀ : r ≠ 0) (l) :
    modular_form_data W R r 0 (fun a c => 2 * symplectic_form_gaussian_sum_identities (v a) (v c)) fun a =>
      theta_function_scaled W κ (r ^ 2) (v a) l ^ 2 := by
  obtain ⟨M, hM⟩ := boolean_component_weight.complex
  refine ⟨exists_int_matrix_factorization hW (valuation_pow_matrix_quadratic_forms (theta_shifted_function_property hW κ _ l) 2) hM fun a c => by
    norm_num, fun m x => ?_,
    fun i m => R.pow_mem (b.ternary_operation_in_ring (pow_ne_zero 2 r₀) (boolean_component_weight.vector_membership_preserved (pow_ne_zero i r₀) m)
      l) 2⟩
  obtain ⟨m', e⟩ := boolean_component_weight.integral m
  rw [map_add, map_nsmul, e, Complex.ofReal_mul, Complex.ofReal_ofNat, ← Nat.cast_ofNat (R := ℂ),
    norm_mul_nat_int, ← mul_pow,
    theta_shift_sign_rule hW (pow_ne_zero 2 r₀), mul_pow, ← zpow_natCast, ← _root_.zpow_mul,
      mul_comm _ ((2 : ℕ) : ℤ),
    _root_.zpow_mul]
  simp

theorem abelian_scheme_data.polarization_data_matrix_quadratic_forms.from_lattice_integrality (e : X.polarization_data_matrix_quadratic_forms W N Q' Q q n) (r₀ : r ≠ 0) {d : ℕ}
    {F : phase_space_pair (Fin g) → ℂ}
    (hF : is_modular_form_condition X.Ω X.lattice (r ^ 4 * q * d) F) (int : X.minimal_at_v r R F) :
    modular_form_data W R r 0 (fun a c => d * symplectic_form_gaussian_sum_identities (N (Q a)) (N (Q c))) fun a =>
      F (((r ^ 2 : ℕ) : ℝ)⁻¹ • Q a) := by
  obtain ⟨M, hM⟩ := e.bounded_degree_polynomial_representation_height_integrality_etale_results.2.2.1
  have r₁ : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.2 r₀
  refine ⟨exists_int_matrix_factorization X.symmetric_implies hF.1 (M := (((r ^ 2 : ℕ) : ℝ)⁻¹ : ℝ) • M) (fun a =>
    ?_) fun a c => ?_,
    fun m x => ?_, fun i m => ?_⟩
  · rw [bilinear_form_smul_gaussian_sum_identities, hM, smul_mulVec, Complex.coe_smul]
  · rw [e.pullback, bilinear_smul_left, bilinear_smul_right]
    push_cast
    field_simp
  · obtain ⟨l, hl, el⟩ := e.surjective_cover m
    rw [pow_zero, one_mul, ← congrFun (hF.2 l hl) (_ • Q x), gauss_kernel_twist, e.pullback, map_add,
      map_nsmul, el, smul_add,
      ← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀ (Nat.cast_ne_zero.2 (pow_ne_zero 2 r₀)),
        bilinear_smul_left,
      bilinear_smul_right]
    congr 2
    norm_cast
    push_cast
    field_simp
  · obtain ⟨l, hl, el⟩ := e.surjective_cover m
    have r₂ : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.2 r₀
    have := int (2 + i) (((r ^ (2 + i) : ℕ) : ℚ)⁻¹ • l) (by
      rwa [← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ (Nat.cast_ne_zero.2 (pow_ne_zero _ r₀))])
    rw [map_rational_smul_matrix_quadratic_forms, ← el, pow_add, Rat.cast_inv, Rat.cast_natCast, Nat.cast_mul, mul_inv,
      mul_smul] at this
    rwa [scaled_lattice_vector_matrix_quadratic_forms_3, map_smul]

theorem abelian_scheme_data.polarization_data_matrix_quadratic_forms.scaled_kernel_condition (e : X.polarization_data_matrix_quadratic_forms W N Q' Q q n) (b : integrality_condition_matrix_quadratic_forms_3 r W κ R)
    (r₀ : r ≠ 0) (l l')
    {d : ℕ} (odd : Odd d) {F : phase_space_pair (Fin g) → ℂ} (hF : F = fun a =>
      theta_function_scaled W κ (r ^ 2) (N (r ^ 2 • a)) l * theta_function_scaled W κ (r ^ 2)
        (N (r ^ 2 • a)) l' ^ d) :
    is_modular_form_condition X.Ω X.lattice (r ^ 4 * q * (d + 1)) F ∧ X.minimal_at_v r R F := by
  obtain ⟨M, hM⟩ := e.bounded_degree_polynomial_representation_height_integrality_etale_results.1.1
  have k₀ := pow_ne_zero 2 r₀
  have form (a c) :
    symplectic_form_gaussian_sum_identities (r ^ 2 • N a) (N (r ^ 2 • c)) = (r ^ 4 * q : ℕ) * symplectic_form_gaussian_sum_identities a c := by
    rw [map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, ← Nat.cast_smul_eq_nsmul ℝ, bilinear_smul_left,
      bilinear_smul_right, e.pullback]
    push_cast
    ring
  subst hF
  refine ⟨⟨?_, fun m hm => funext fun a => ?_⟩, fun i a ha => ?_⟩
  · have := oscillatory_integrand_class.finset_prod_x (k := (r ^ 4 * q * (d + 1) : ℕ)) X.symmetric_implies (α := Unit)
      (fun _ => e.symmetric_implies)
      (fun _ => theta_function_product (theta_shifted_function_property e.symmetric_implies κ (r ^ 2) l)
        (valuation_pow_matrix_quadratic_forms (theta_shifted_function_property e.symmetric_implies κ (r ^ 2) l') d))
      (fun _ => r ^ 2 • N) (fun _ => r ^ 2 • M) (fun _ a => by
        rw [LinearMap.smul_apply, ← Nat.cast_smul_eq_nsmul ℝ, bilinear_form_smul_gaussian_sum_identities, hM,
          Complex.ofReal_natCast,
          Nat.cast_smul_eq_nsmul, smul_mulVec]) fun a c => by
        rw [Fintype.sum_unique, LinearMap.smul_apply, LinearMap.smul_apply, ← map_nsmul N _ c, form]
        push_cast
        ring
    simpa only [Fintype.prod_unique, Pi.mul_apply, Pi.pow_apply, LinearMap.smul_apply,
      map_nsmul] using this
  · obtain ⟨u, hu⟩ := e.valuation_submodule_valuation_counting_bounds_2 m hm
    have s : ((r ^ 4 * q * (d + 1) : ℕ) : ℝ) * (symplectic_form_gaussian_sum_identities (cast_rat_to_real_pair m) a : ℂ) =
        symplectic_form_gaussian_sum_identities (r ^ 2 • cast_integer_to_real_pair u) (N (r ^ 2 • a)) + d * symplectic_form_gaussian_sum_identities
          (r ^ 2 • cast_integer_to_real_pair u) (N (r ^ 2 • a)) := by
      rw [← hu, form]
      push_cast
      ring
    have sign : ((-1 : ℂ) ^ ((r ^ 2 : ℕ) ^ 2 * (u.1 ⬝ᵥ u.2) : ℤ)) ^ (d + 1) = 1 := by
      rw [← zpow_natCast, ← _root_.zpow_mul, mul_comm, _root_.zpow_mul, zpow_natCast,
        odd.add_one.neg_one_pow,
        _root_.one_zpow]
    rw [gauss_kernel_twist, s, is_additive_to_multiplicative, norm_mul_nat_int, smul_add, map_add,
      map_nsmul N _ (cast_rat_to_real_pair m), hu, mul_mul_mul_comm, ← mul_pow,
      theta_shift_sign_rule e.symmetric_implies k₀, theta_shift_sign_rule e.symmetric_implies k₀, mul_pow, mul_mul_mul_comm,
        ← pow_succ', sign,
      one_mul]
  · obtain ⟨u, hu⟩ := e.valuation_submodule_valuation_counting_bounds_2 _ ha
    have rat : rational_phase_space_point (N (r ^ 2 • cast_rat_to_real_pair a)) :=
      ⟨r ^ i, r ^ 2 • u, pow_ne_zero i r₀, by
      rw [map_commutes_smul_matrix_quadratic_forms, ← hu, ← Nat.cast_smul_eq_nsmul ℚ _ a, map_rational_smul_matrix_quadratic_forms, Rat.cast_natCast,
        map_nsmul, map_smul, smul_comm]⟩
    exact R.mul_mem (b.ternary_operation_in_ring k₀ rat l) (R.pow_mem (b.ternary_operation_in_ring k₀ rat l') d)

end matrix_quadratic_forms

end
