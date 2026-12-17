import Proofs.periodic_quadratic_forms

open multivariate_polynomial_homogeneous multivariate_polynomial_homogeneous.gaussian_sum_identities
namespace matrix_quadratic_forms

open Matrix

section
variable {ν : Type} [Fintype ν] [DecidableEq ν] {Ω : Matrix ν ν ℂ} {m : ℕ} {F : phase_space_pair ν → ℂ}

theorem torsion_point_twisted_sum_is_scalar_multiple [NeZero m] (h : valid_kahler_potential Ω) (hF : oscillatory_integrand_class Ω 1 F)
    (hl : ∀ l, twisted_translation_def ((m : ℤ) • l) F = F) (b : pair_of_fin_functions ν m) :
    ∃ c : ℂ, twisted_sum_over_cosets b F = c • gauss_kernel_twist 1 (scale_lattice_point b) (gauss_sum_shifted Ω) := by
  have h₀ (l l') : twisted_translation_def (l + (m : ℤ) • l') F = twisted_translation_def l F := by
    conv_rhs => rw [← hl l', twisted_translation_def, twisted_translation_cocycle, smul_smul, ← is_additive_to_multiplicative,
      ← two_mul, complex_exp_even_integer, one_smul, add_comm]
  have h₁ : oscillatory_integrand_class Ω 1 (twisted_sum_over_cosets b F) :=
    Finset.sum_induction _ _ (fun _ _ => oscillatory_integrand_class.add)
    (by simpa using hF.smul 0) fun c _ => ((hF.gauss_kernel_twist h _).smul _).smul _
  obtain ⟨u, hu⟩ := canonical_rep_times_m_is_embedding b
  have h₂ (l) :
    gauss_kernel_twist 1 (cast_integer_to_real_pair l) (twisted_sum_over_cosets b F) = complex_exponential_factor (l.1 ⬝ᵥ l.2 : ℤ) • complex_exponential_factor
    (2 * symplectic_form_gaussian_sum_identities (scale_lattice_point b) (cast_integer_to_real_pair l)) • twisted_sum_over_cosets b F := by
    rw [twisted_sum_over_cosets, translation_sum_compat, ← periodic_sum_independent_of_shift (fun c =>
      complex_exponential_factor (-2 * symplectic_form_gaussian_sum_identities (scale_lattice_point b) (cast_integer_to_real_pair c)) • twisted_translation_def c F)
        (fun c c' => by
      rw [h₀]
      congr 1
      refine periodic_mod_two (-(u.1 ⬝ᵥ c'.2 - u.2 ⬝ᵥ c'.1)) ?_
      rw [lattice_map_additive_gaussian_sum_identities, lattice_map_smul_gaussian_sum_identities, bilinear_add_right_gaussian_sum_identities, bilinear_smul_right,
        ← bilinear_smul_left, Int.cast_natCast, hu, bilinear_on_lattice_components]
      push_cast
      ring) l, Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [translation_smul_compat, twisted_translation_cocycle, smul_comm,
      smul_smul (complex_exponential_factor (2 * _)), ← is_additive_to_multiplicative, lattice_map_additive_gaussian_sum_identities, bilinear_add_right_gaussian_sum_identities]
    congr 3
    push_cast
    ring
  obtain ⟨c, hc⟩ :=
    h.theta_one_span_characterization (h₁.gauss_kernel_twist h (-scale_lattice_point b)) fun l => by
    have e := congrArg (gauss_kernel_twist 1 (-scale_lattice_point b)) (h₂ l)
    rw [gaussian_integral_composition, translation_smul_compat, translation_smul_compat,
      integer_power_neg_one, smul_comm, ← inv_smul_eq_iff₀ (complex_exp_never_zero _)] at e
    rw [← e, gaussian_integral_composition, add_comm, smul_smul,
      bilinear_antisymmetric (cast_integer_to_real_pair l), bilinear_neg_left]
    congr 1
    rw [eq_inv_mul_iff_mul_eq₀ (complex_exp_never_zero _), ← is_additive_to_multiplicative]
    congr 1
    push_cast
    ring
  refine ⟨c, ?_⟩
  rw [← translation_smul_compat, ← hc, gaussian_integral_composition, bilinear_neg_left,
    bilinear_self_zero_gaussian_sum_identities, add_neg_cancel, translation_by_zero_is_identity]
  simp [complex_exp_zero]

omit [DecidableEq ν] in
theorem ratio_of_algebraic_is_rational {a b : phase_space_pair ν} (ha : rational_phase_space_point a)
    (hb : rational_phase_space_point b) : ∃ q : ℚ, (symplectic_form_gaussian_sum_identities a b : ℂ) = q := by
  obtain ⟨n, l, n₀, e⟩ := ha
  obtain ⟨n', l', n₀', e'⟩ := hb
  have := bilinear_on_lattice_components l l'
  rw [← e, ← e', bilinear_smul_left, bilinear_smul_right] at this
  refine ⟨(l.1 ⬝ᵥ l'.2 - l.2 ⬝ᵥ l'.1 : ℤ) / (n * n'), ?_⟩
  rw [Rat.cast_div, Rat.cast_intCast, ← Complex.ofReal_intCast, ← this]
  push_cast
  field_simp

omit [Fintype ν] [DecidableEq ν] in
theorem inverse_scalar_preserves_algebraic_integer {a : phase_space_pair ν} (ha : rational_phase_space_point a) {n : ℕ} (n₀ : n ≠ 0) :
    rational_phase_space_point ((n : ℝ)⁻¹ • a) :=
  have ⟨k, l, k₀, e⟩ := ha
  ⟨k * n, l, mul_ne_zero k₀ n₀, by
    rw [Nat.cast_mul, mul_smul, smul_inv_smul₀ (Nat.cast_ne_zero.2 n₀), e]⟩

theorem exponential_of_product (t : ℂ) (r : ℕ) : complex_exponential_factor t ^ r = complex_exponential_factor (r * t) := by
  rw [complex_exponential_factor, complex_exponential_factor, ← Complex.exp_nat_mul, mul_left_comm]

variable {R : Subring ℂ} {Q : Submodule R ℂ} {κ : ℂ}

theorem algebraic_integer_in_ring_implies_rational (h : valid_kahler_potential Ω) {j : ℕ} (hF : oscillatory_integrand_class Ω 1 F) (hl : ∀ l,
    twisted_translation_def (((3 ^ j : ℕ) : ℤ) • l) F = F)
    (root : ∀ q : ℚ, complex_exponential_factor q ∈ R) (three : (3 : ℂ)⁻¹ ∈ R) (int : ∀ a, rational_phase_space_point a →
      κ * gauss_sum_shifted Ω a ∈ R)
    (unit : ∀ a, rational_phase_space_point a → ∃ l, ∃ z ∈ R, z * (κ * gauss_sum_shifted Ω (a + scaled_lattice_vector_matrix_quadratic_forms_3 3 l)) = 1)
    (small : ∀ l, F (scaled_lattice_vector_matrix_quadratic_forms_3 3 l) ∈ Q) {a : phase_space_pair ν} (ha : rational_phase_space_point a) : F a ∈ Q := by
  have mul {r x} (hr : r ∈ R) (hx : x ∈ Q) : r * x ∈ Q := Q.smul_mem ⟨r, hr⟩ hx
  have phase (k : ℤ) {a b : phase_space_pair ν} (ha : rational_phase_space_point a) (hb : rational_phase_space_point b) :
    complex_exponential_factor (k * symplectic_form_gaussian_sum_identities a b) ∈ R := by
    obtain ⟨q, e⟩ := ratio_of_algebraic_is_rational ha hb
    simpa [e] using root (k * q)
  have e := congrFun (sum_twisted_cosets_equals_cardinality (m := 3 ^ j) (F := F)) a
  rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← inv_mul_eq_iff_eq_mul₀ (by simp)] at e
  refine e ▸ mul (by
    simpa [← inv_pow] using R.mul_mem (R.pow_mem (R.pow_mem three j) _)
      (R.pow_mem (R.pow_mem three j) _))
    (Q.sum_mem fun b _ => ?_)
  obtain ⟨c, hc⟩ := torsion_point_twisted_sum_is_scalar_multiple h hF hl b
  obtain ⟨l, z, hz, one⟩ := unit _ (canonical_rep_satisfies_condition b)
  have u : rational_phase_space_point (scaled_lattice_vector_matrix_quadratic_forms_3 3 l) :=
    inverse_scalar_preserves_algebraic_integer (embedding_satisfies_condition l) three_ne_zero
  have h₁ : twisted_sum_over_cosets b F (scaled_lattice_vector_matrix_quadratic_forms_3 3 l) ∈ Q := by
    rw [twisted_sum_over_cosets, Finset.sum_apply]
    refine Q.sum_mem fun c _ => mul (by
      simpa using phase (-2) (canonical_rep_satisfies_condition b)
        (embedding_satisfies_condition _))
      (mul (by simpa using root ((pair_nat_to_int_cast c).1 ⬝ᵥ (pair_nat_to_int_cast c).2 : ℤ)) (mul (by
        simpa using phase 1 (embedding_satisfies_condition _) u) ?_))
    convert small (l + (3 : ℤ) • pair_nat_to_int_cast c) using 2
    rw [scaled_lattice_vector_matrix_quadratic_forms_3, scaled_lattice_vector_matrix_quadratic_forms_3, lattice_map_additive_gaussian_sum_identities, lattice_map_smul_gaussian_sum_identities, smul_add, smul_smul]
    norm_num
  convert mul (R.mul_mem (R.mul_mem (R.mul_mem (phase 1 (canonical_rep_satisfies_condition b) ha)
    (int _ (condition_additive ha (canonical_rep_satisfies_condition b)))) hz)
    (phase (-1) (canonical_rep_satisfies_condition b) u)) h₁ using 1
  have h₂ : complex_exponential_factor ((-1 : ℤ) * symplectic_form_gaussian_sum_identities (scale_lattice_point b) (scaled_lattice_vector_matrix_quadratic_forms_3 3 l)) * complex_exponential_factor
    ((1 : ℝ) * symplectic_form_gaussian_sum_identities (scale_lattice_point b) (scaled_lattice_vector_matrix_quadratic_forms_3 3 l)) = 1 := by
    simp [← is_additive_to_multiplicative, complex_exp_zero]
  simp only [hc, Pi.smul_apply, smul_eq_mul, gauss_kernel_twist, add_comm _ (scale_lattice_point b),
    Int.cast_one, Complex.ofReal_one] at h₂ ⊢
  linear_combination (-c * complex_exponential_factor (1 * symplectic_form_gaussian_sum_identities (scale_lattice_point b) a) * gauss_sum_shifted Ω
    (scale_lattice_point b + a)) * (one + z * κ * gauss_sum_shifted Ω (scale_lattice_point b + scaled_lattice_vector_matrix_quadratic_forms_3 3 l) *
    h₂)

end

theorem periodic_function_structure.gaussian_sum_submodule_membership {ν : Type} [Fintype ν] [DecidableEq ν] {Ω : Matrix ν ν ℂ} {N : ℕ}
    {G : phase_space_pair ν → ℂ}
    (hG : periodic_function_structure N Ω 1 G) (h : valid_kahler_potential Ω) (hN : Even N) (N₀ : N ≠ 0) {R : Subring ℂ}
      {P : Submodule R ℂ} {κ : ℂ}
    (root : ∀ q : ℚ, complex_exponential_factor q ∈ R) (three : (3 : ℂ)⁻¹ ∈ R) (int : ∀ a, rational_phase_space_point a →
      κ * gauss_sum_shifted Ω a ∈ R)
    (unit : ∀ a, rational_phase_space_point a → ∃ l, ∃ z ∈ R, z * (κ * gauss_sum_shifted Ω (a + scaled_lattice_vector_matrix_quadratic_forms_3 3 l)) = 1)
    (small : ∀ i l, G ((N : ℝ) • scaled_lattice_vector_matrix_quadratic_forms_3 (3 ^ i) l) ∈ P) {a : phase_space_pair ν}
      (ha : rational_phase_space_point a) : G a ∈ P := by
  have mul {r x} (hr : r ∈ R) (hx : x ∈ P) : r * x ∈ P := P.smul_mem ⟨r, hr⟩ hx
  obtain ⟨n, hn⟩ : ∃ n, n = 3 ^ N := ⟨_, rfl⟩
  have n₀ : n ≠ 0 := hn ▸ pow_ne_zero _ three_ne_zero
  have n₁ : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 n₀
  obtain ⟨r, hr⟩ :=
    Nat.exists_eq_add_of_le (Nat.pow_le_pow_left (hn ▸ (Nat.lt_pow_self (by decide)).le : N ≤ n) 2)
  have hr' : (r : ℂ) = n ^ 2 - N ^ 2 := eq_sub_of_add_eq' (by exact_mod_cast hr.symm)
  obtain ⟨k, rfl⟩ := hN
  have a' := inverse_scalar_preserves_algebraic_integer ha N₀
  obtain ⟨l₀, z, hz, one⟩ := unit _ a'
  have c : rational_phase_space_point (scaled_lattice_vector_matrix_quadratic_forms_3 3 l₀) :=
    inverse_scalar_preserves_algebraic_integer (embedding_satisfies_condition l₀) three_ne_zero
  have val {x} (hx : rational_phase_space_point x) :
    κ * gauss_kernel_twist 1 (scaled_lattice_vector_matrix_quadratic_forms_3 3 l₀) (gauss_sum_shifted Ω) x ∈ R := by
    obtain ⟨q, e⟩ := ratio_of_algebraic_is_rational c hx
    rw [gauss_kernel_twist, mul_left_comm, Complex.ofReal_one, one_mul, e]
    exact R.mul_mem (root q) (int _ (condition_additive hx c))
  have key := algebraic_integer_in_ring_implies_rational (j := k + k + 1) (Q := P) (F := fun x =>
    (κ * gauss_kernel_twist 1 (scaled_lattice_vector_matrix_quadratic_forms_3 3 l₀) (gauss_sum_shifted Ω) ((n : ℝ)⁻¹ • x)) ^ r *
    G (((k + k : ℕ) : ℝ) • (n : ℝ)⁻¹ • x)) h ?_ (fun l => funext fun x =>
      ?_) root three int unit (fun l => ?_)
    (condition_smul_closed a' n)
  · obtain ⟨q, e⟩ := ratio_of_algebraic_is_rational c a'
    convert mul (R.pow_mem (R.mul_mem hz (root (-q))) r) key using 1
    rw [Int.cast_natCast, inv_smul_smul₀ (Nat.cast_ne_zero.2 n₀),
      smul_inv_smul₀ (Nat.cast_ne_zero.2 N₀), ← mul_assoc,
      ← mul_pow, gauss_kernel_twist, e, mul_left_comm κ, mul_comm z, mul_mul_mul_comm, one,
        ← is_additive_to_multiplicative]
    simp [complex_exp_zero]
  · obtain ⟨f, f₁, f₂⟩ := h.theta_analytic_one.gauss_kernel_twist h (scaled_lattice_vector_matrix_quadratic_forms_3 3 l₀)
    obtain ⟨g, g₁, g₂⟩ := hG.gaussians_is_gaussian
    refine ⟨fun w => (κ * f ((n : ℂ)⁻¹ • w)) ^ r * g (((k + k : ℕ) : ℂ) • (n : ℂ)⁻¹ • w), by
      fun_prop, fun x => ?_⟩
    simp only [f₂, g₂, bilinear_form_smul_gaussian_sum_identities, Prod.smul_fst, complex_map_smul, smul_dotProduct,
      dotProduct_smul, smul_eq_mul,
      Complex.ofReal_inv, Complex.ofReal_natCast, mul_left_comm κ]
    rw [mul_pow, exponential_of_product, mul_mul_mul_comm, ← is_additive_to_multiplicative, hr']
    congr 2
    push_cast
    field_simp
    ring
  · have e : (n : ℝ)⁻¹ • cast_integer_to_real_pair (((3 ^ (k + k + 1) : ℕ) : ℤ) • l) = cast_integer_to_real_pair
      ((3 : ℤ) • l) := by
      rw [pow_succ, ← hn, Nat.cast_mul, mul_smul, lattice_map_smul_gaussian_sum_identities, Int.cast_natCast,
        inv_smul_smul₀ (Nat.cast_ne_zero.2 n₀)]
      rfl
    rw [← congrFun (hG.period ((3 : ℤ) • l)) _]
    simp only [twisted_translation_def, Pi.smul_apply, smul_eq_mul]
    rw [gauss_kernel_twist, smul_add, e, smul_add, theta_shift_lattice_formula h,
      gaussian_sum_identities.gauss_kernel_twist.eq_1 _ _ G, ← integer_power_neg_one, ← is_additive_to_multiplicative, ← is_additive_to_multiplicative,
      mul_left_comm κ, mul_pow, exponential_of_product,
      mul_left_comm (_ ^ r) (complex_exponential_factor _), mul_assoc (complex_exponential_factor _), ← mul_assoc, ← mul_assoc,
        ← is_additive_to_multiplicative, ← is_additive_to_multiplicative, pow_succ, ← hn]
    congr 1
    refine periodic_mod_two ((9 * r + 18 * k ^ 2) * (l.1 ⬝ᵥ l.2) + r * (l₀.1 ⬝ᵥ l.2 - l₀.2 ⬝ᵥ l.1)) ?_
    simp only [scaled_lattice_vector_matrix_quadratic_forms_3, lattice_map_smul_gaussian_sum_identities, bilinear_smul_left, bilinear_smul_right,
      bilinear_on_lattice_components, Prod.smul_fst, Prod.smul_snd, smul_dotProduct,
      dotProduct_smul, smul_eq_mul]
    push_cast at hr' ⊢
    rw [hr']
    field_simp
    ring
  · refine mul (R.pow_mem
      (val (inverse_scalar_preserves_algebraic_integer (inverse_scalar_preserves_algebraic_integer (embedding_satisfies_condition l) three_ne_zero) n₀)) r)
      ?_
    convert small (k + k + 1) l using 3
    rw [scaled_lattice_vector_matrix_quadratic_forms_3, scaled_lattice_vector_matrix_quadratic_forms_3, smul_smul, pow_succ, ← hn, Nat.cast_mul, mul_inv]

end matrix_quadratic_forms
