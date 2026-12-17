import Proofs.gaussian_sum_identities
import Proofs.ring_integrality_unit
import Proofs.jensen_quadratic_equation

section

open multivariate_polynomial_homogeneous.gaussian_sum_identities
namespace matrix_quadratic_forms

open Matrix

variable {h k r : ℕ} {W : Matrix (Fin h) (Fin h) ℂ} {κ : ℂ} {R : Subring ℂ} {z : phase_space_pair (Fin h)}

theorem rational_coefficient_decomposition (hW : valid_kahler_potential W) (r₀ : r ≠ 0) :
    ∃ c : pair_of_fin_functions (Fin h) r → ℚ, ∀ (J : Type) [Fintype J],
    Fintype.card J = 2 * r → ∀ (A β : J → phase_space_pair (Fin h)) B δ, ∑ j, A j = r • B → ∑ j,
      β j = r • δ →
      (r : ℂ) ^ h * ∏ j, gauss_kernel_twist 1 (β j) (gauss_sum_shifted W) (A j) =
        ∑ b, complex_exponential_factor (c b) * complex_exponential_factor ((-r : ℤ) * symplectic_form_gaussian_sum_identities (scale_lattice_point b) δ) * ∏ j,
          gauss_kernel_twist 1 (β j - δ + scale_lattice_point b) (gauss_sum_shifted W) (A j - B) := by
  obtain ⟨c, hc⟩ := (theta_function_satisfies_condition hW r₀).exists_beta_product_norm_inequality
  have dense : DenseRange (cast_rat_to_real_pair : rational_pair_type (Fin h) → phase_space_pair (Fin h)) :=
    (DenseRange.piMap fun _ => Rat.denseRange_cast).prodMap (DenseRange.piMap fun _ =>
      Rat.denseRange_cast)
  have cont := hW.theta_analytic_one.gaussian_integral_continuous
  have real (a : Fin (2 * r) → phase_space_pair (Fin h)) :
    (r : ℂ) ^ h * ∏ i, gauss_sum_shifted W (a i - (r : ℝ)⁻¹ • ∑ j, a j) =
      ∑ b, complex_exponential_factor (c b + symplectic_form_gaussian_sum_identities (scale_lattice_point b) (∑ j, a j)) * ∏ i,
        gauss_sum_shifted W (a i + scale_lattice_point b) := by
    refine (DenseRange.piMap fun _ => dense).induction_on a (isClosed_eq (by fun_prop) (by
      unfold complex_exponential_factor symplectic_form_gaussian_sum_identities
      fun_prop)) fun a => ?_
    let ρ := AddMonoidHom.mk' (cast_rat_to_real_pair : rational_pair_type (Fin h) → phase_space_pair (Fin h)) map_additive_matrix_quadratic_forms
    have sum : cast_rat_to_real_pair (∑ j, a j) = ∑ j, cast_rat_to_real_pair (a j) := map_sum ρ _ _
    have sub (u v) : cast_rat_to_real_pair (u - v) = cast_rat_to_real_pair u - cast_rat_to_real_pair v := map_sub ρ u v
    have form (u v : rational_pair_type (Fin h)) :
      ((rational_symplectic_form u v : ℚ) : ℂ) = symplectic_form_gaussian_sum_identities (cast_rat_to_real_pair u) (cast_rat_to_real_pair v) := by
        rw [bilinear_form_compatibility_matrix_quadratic_forms, Complex.ofReal_ratCast]
    simpa only [Fintype.card_fin, sub, map_rational_smul_matrix_quadratic_forms, sum, map_additive_matrix_quadratic_forms, map_compatible_with_embedding,
      Rat.cast_add, form, Rat.cast_inv,
      Rat.cast_natCast, Pi.map_apply] using hc a
  refine ⟨c, fun J _ left_kernel_of_one_minus_eps A β B δ hA hδ => ?_⟩
  let q := (Fintype.equivFinOfCardEq left_kernel_of_one_minus_eps).symm
  have s₁ (A : J → phase_space_pair (Fin h)) (B) (h : ∑ j, A j = r • B) : ∑ j, (A j - B) = -(r • B) := by
    rw [Finset.sum_sub_distrib, h, Finset.sum_const, Finset.card_univ, left_kernel_of_one_minus_eps]
    module
  have s₂ : ∑ j, (A j - B + (β j - δ)) = (r : ℝ) • -(B + δ) := by
    rw [Finset.sum_add_distrib, s₁ A B hA, s₁ β δ hδ]
    module
  have e := real fun i => A (q i) - B + (β (q i) - δ)
  rw [q.sum_comp fun j => A j - B + (β j - δ), s₂, inv_smul_smul₀ (Nat.cast_ne_zero.2 r₀),
    q.prod_comp fun j => gauss_sum_shifted W (A j - B + (β j - δ) - -(B + δ))] at e
  simp only [fun b => q.prod_comp fun j =>
    gauss_sum_shifted W (A j - B + (β j - δ) + scale_lattice_point (m := r) b),
    show ∀ j, A j - B + (β j - δ) - -(B + δ) = A j + β j from fun j => by abel] at e
  simp only [gauss_kernel_twist, Finset.prod_mul_distrib, ← complex_exp_sum_eq_prod, ← add_assoc]
  rw [mul_left_comm, e, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← mul_assoc, ← mul_assoc, ← is_additive_to_multiplicative, ← is_additive_to_multiplicative, ← is_additive_to_multiplicative]
  congr 2
  let σ := LinearMap.mk₂ ℝ (symplectic_form_gaussian_sum_identities : phase_space_pair (Fin h) → _) bilinear_add_left_gaussian_sum_identities
    (fun t a b => bilinear_smul_left a b t) bilinear_add_right_gaussian_sum_identities
    fun t a b => bilinear_smul_right a b t
  have : ∑ j, σ (β j) (A j) + σ (scale_lattice_point b) ((r : ℝ) • -(B + δ)) = -r * σ
    (scale_lattice_point b) δ + ∑ j, σ (β j - δ + scale_lattice_point b) (A j - B) := by
    simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, ← map_sum, ← LinearMap.sum_apply, hA, hδ, map_neg, map_nsmul,
        map_smul,
      LinearMap.smul_apply, Finset.sum_const, Finset.card_univ, left_kernel_of_one_minus_eps]
    simp only [nsmul_eq_mul, smul_eq_mul]
    push_cast
    ring
  replace := congrArg Complex.ofReal this
  simp only [σ, LinearMap.mk₂_apply] at this
  push_cast at this ⊢
  simp only [one_mul]
  linear_combination this

noncomputable def scaled_additive_map (h k : ℕ) : (Fin h → ℤ) × (Fin h → ℤ) →+ phase_space_pair (Fin h) :=
  .mk' (scaled_lattice_vector_matrix_quadratic_forms_3 k) fun a b => by rw [scaled_lattice_vector_matrix_quadratic_forms_3, lattice_map_additive_gaussian_sum_identities, smul_add, scaled_lattice_vector_matrix_quadratic_forms_3, scaled_lattice_vector_matrix_quadratic_forms_3]

theorem scaling_identity_matrix_quadratic_forms_3 (k₀ : k ≠ 0) (l : (Fin h → ℤ) × (Fin h → ℤ)) :
    scaled_lattice_vector_matrix_quadratic_forms_3 (r * k) (k • l) = scaled_lattice_vector_matrix_quadratic_forms_3 r l := by
  rw [scaled_lattice_vector_matrix_quadratic_forms_3, ← natCast_zsmul, lattice_map_smul_gaussian_sum_identities, smul_smul, Nat.cast_mul, mul_inv,
    Int.cast_natCast,
    inv_mul_cancel_right₀ (Nat.cast_ne_zero.2 k₀), scaled_lattice_vector_matrix_quadratic_forms_3]

theorem theta_function_negation_symmetry (l) : theta_function_scaled W κ k (-z) l = theta_function_scaled W κ k z (-l) := by
  rw [theta_function_scaled, theta_function_scaled, show scaled_lattice_vector_matrix_quadratic_forms_3 k (-l) = -scaled_lattice_vector_matrix_quadratic_forms_3 k l from map_neg
    (scaled_additive_map h k) l, gauss_kernel_twist, gauss_kernel_twist,
    ← theta_neg_eq, neg_add, neg_neg, bilinear_antisymmetric, bilinear_neg_left,
      bilinear_neg_left, neg_neg, bilinear_antisymmetric]

namespace integrality_condition_matrix_quadratic_forms_3

theorem unit_existence_for_shifted_argument (b : integrality_condition_matrix_quadratic_forms_3 r W κ R) (r₀ : r ≠ 0) (k₀ : k ≠ 0) (l) :
    ∃ p, ∃ u ∈ R, u * theta_function_scaled W κ (r * k) 0 (l + k • p) = 1 := by
  obtain ⟨p, u, hu, e⟩ :=
    b.unit_exists_in_ring (x := scaled_lattice_vector_matrix_quadratic_forms_3 (r * k) l) (inverse_scalar_preserves_algebraic_integer (embedding_satisfies_condition l)
    (mul_ne_zero r₀ k₀))
  refine ⟨p, u, hu, ?_⟩
  rw [theta_function_scaled, show scaled_lattice_vector_matrix_quadratic_forms_3 _ (l + k • p) = scaled_lattice_vector_matrix_quadratic_forms_3 _ l + scaled_lattice_vector_matrix_quadratic_forms_3 _ (k • p) from map_add
    (scaled_additive_map h _) _ _,
    scaling_identity_matrix_quadratic_forms_3 k₀, gauss_kernel_twist, bilinear_form_zero_right_gaussian_sum_identities, zero_add]
  simpa [complex_exp_zero] using e

theorem product_decomposition_with_coefficients (b : integrality_condition_matrix_quadratic_forms_3 r W κ R) (hW : valid_kahler_potential W) (r₀ : r ≠ 0)
    (k₀ : k ≠ 0) {n : ℕ} (m : Fin n → ℕ)
    (A : Fin n → phase_space_pair (Fin h)) (l : Fin n → _) (B d) (hm : ∑ i, m i = 2 * r) (hA : ∑ i,
      m i • A i = r • B)
    (hl : ∑ i, m i • l i = r • d) : ∃ u : pair_of_fin_functions (Fin h) r → ℂ, (∀ c, u c ∈ R) ∧
      ∏ i, theta_function_scaled W κ (r * k) (A i) (l i) ^ m i =
        ∑ c, u c * ∏ i,
          theta_function_scaled W κ (r * k) (A i - B) (l i - d + k • pair_nat_to_int_cast c) ^ m i := by
  obtain ⟨c, hc⟩ := rational_coefficient_decomposition hW r₀
  let t := scaled_additive_map h (r * k)
  have e := hc (Σ i, Fin (m i)) (by simpa using hm) (A ·.1) (fun j => t (l j.1)) B (t d)
    (by simpa only [Fintype.sum_sigma, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin] using hA)
    (by simpa only [Fintype.sum_sigma, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      map_sum, map_nsmul]
      using congrArg t hl)
  have point (c : pair_of_fin_functions (Fin h) r) (i) :
    scaled_lattice_vector_matrix_quadratic_forms_3 (r * k) (l i - d + k • pair_nat_to_int_cast c) = t (l i) - t d + scale_lattice_point c := by
    rw [canonical_rep_formula, ← map_sub, ← scaled_lattice_vector_matrix_quadratic_forms_3,
      ← show t (k • pair_nat_to_int_cast c) = _ from scaling_identity_matrix_quadratic_forms_3 k₀ _, ← map_add]
    rfl
  refine ⟨_, fun a =>
    mul_mem (pow_mem b.1 h) (mul_mem (b.2.1 (c a)) (b.integer_multiple_in_ring
      (canonical_rep_satisfies_condition a)
    (inverse_scalar_preserves_algebraic_integer (embedding_satisfies_condition d) (mul_ne_zero r₀ k₀)) (-r))), ?_⟩
  simp only [Fintype.prod_sigma, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at e
  simp only [theta_function_scaled, mul_pow, Finset.prod_mul_distrib, point, mul_left_comm _ (∏ i,
    κ ^ m i),
    mul_assoc (_⁻¹ ^ h), ← Finset.mul_sum]
  rw [inv_pow]
  exact congrArg _ ((eq_inv_mul_iff_mul_eq₀ (pow_ne_zero h (Nat.cast_ne_zero.2 r₀))).2 e)

end integrality_condition_matrix_quadratic_forms_3

end matrix_quadratic_forms

end

section

open multivariate_polynomial_homogeneous.gaussian_sum_identities
namespace matrix_quadratic_forms

open Matrix

variable {h r : ℕ} {W : Matrix (Fin h) (Fin h) ℂ} {κ ν ν' : ℂ} {R : Subring ℂ}
    {x z : phase_space_pair (Fin h)}

section
variable {F ι : Type} [Field F] {R : Subring F} {x : ι → F} {ν ν' : F}

private theorem is_denominator.divisibility_transitivity_via_sum (h : is_denominator R x ν) (h' : ∀ i, x i / ν' ∈ R) : ν / ν' ∈ R :=
  h.2.2.elim fun j k => div_mul_div_cancel₀ k.1 ▸ mul_mem k.2 (h' j)

private theorem is_denominator.congr (h : is_denominator R x ν) (ne : ν' ≠ 0) (h₁ : ν / ν' ∈ R)
    (h₂ : ν' / ν ∈ R) : is_denominator R x ν' :=
  ⟨ne, fun i => div_mul_div_cancel₀ h.1 ▸ mul_mem (h.2.1 i) h₁,
    h.2.2.imp fun _ k => ⟨k.1, div_mul_div_cancel₀ h.1 ▸ mul_mem h₂ k.2⟩⟩

private theorem sum_divisibility_matrix_quadratic_forms [Fintype ι] (h : ν = ∑ i, x i) (ν' : F) (k : ∀ i, x i / ν' ∈ R) :
    ν / ν' ∈ R := by
  rw [h, Finset.sum_div]
  exact sum_mem fun i _ => k i

end

namespace integrality_condition_matrix_quadratic_forms_3

theorem at_zero_ring_integrality_and_unit_existence (b : integrality_condition_matrix_quadratic_forms_3 r W κ R) (r₀ : r ≠ 0) :
    is_denominator R (theta_function_scaled W κ (r ^ 2) 0) 1 := by
  obtain ⟨p, u, hu, e⟩ := b.unit_existence_for_shifted_argument r₀ r₀ 0
  refine ⟨one_ne_zero, fun l => by
    simpa using b.ternary_operation_in_ring (pow_ne_zero 2 r₀)
      (embedding_of_zero_is_zero ▸ embedding_satisfies_condition 0) l,
    0 + r • p, sq r ▸ right_ne_zero_of_mul_eq_one e, ?_⟩
  rwa [sq, one_div, ← eq_inv_of_mul_eq_one_left e]

theorem product_divisibility_bound_ring_integrality_and_unit_existence (b : integrality_condition_matrix_quadratic_forms_3 r W κ R) (hW : valid_kahler_potential W) (hr : 2 ≤ r)
    (hx : is_denominator R (theta_function_scaled W κ (r ^ 2) x) ν) (hz : ∀ l,
      theta_function_scaled W κ (r ^ 2) z l / ν' ∈ R) (l l') :
    theta_function_scaled W κ (r ^ 2) (x + z) l * theta_function_scaled W κ (r ^ 2) (x - z) l' /
      (ν ^ 2 * ν' ^ 2) ∈ R := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' hr
  have r₀ : s + 2 ≠ 0 := by omega
  have null := (b.at_zero_ring_integrality_and_unit_existence r₀).2.1
  rw [sq (s + 2)] at *
  obtain ⟨w_measure, hx, l₀, ne, inv⟩ := hx
  obtain ⟨p, u, hu, e⟩ := b.unit_existence_for_shifted_argument r₀ r₀ (-(l + l' + s • l₀))
  obtain ⟨p', u', hu', e'⟩ := b.unit_existence_for_shifted_argument r₀ r₀ 0
  obtain ⟨c, hc, sum⟩ := b.product_decomposition_with_coefficients hW r₀ r₀ ![1, 1, s, 1, s + 1]
    ![x + z, x - z, x, 0, 0] ![l, l', l₀, -(l + l' + s • l₀) + (s + 2) • p,
      0 + (s + 2) • p'] x (p + (s + 1) • p')
    (by simp only [Fin.sum_univ_five, cons_val]; ring) (by
      simp only [Fin.sum_univ_five, cons_val]; module)
    (by simp only [Fin.sum_univ_five, cons_val]; module)
  simp only [Fin.prod_univ_five, cons_val, pow_one, add_sub_cancel_left, sub_sub_cancel_left,
    sub_self, zero_sub,
    theta_function_negation_symmetry] at sum
  have := mul_mem
    (mul_mem (mul_mem (sum_divisibility_matrix_quadratic_forms sum (ν' * ν' * 1 ^ s * ν * ν ^ (s + 1)) fun a => by
    simp only [mul_div_assoc (c a), ← div_mul_div_comm, ← div_pow]
    exact mul_mem (hc a) (mul_mem (mul_mem (mul_mem (mul_mem (hz _) (hz _)) (pow_mem (null _) _))
      (hx _))
      (pow_mem (hx _) _))) (pow_mem inv s)) hu) (pow_mem hu' (s + 1))
  rw [eq_inv_of_mul_eq_one_left e, eq_inv_of_mul_eq_one_left e'] at this
  replace e := right_ne_zero_of_mul_eq_one e
  replace e' := right_ne_zero_of_mul_eq_one e'
  convert this using 1
  rw [div_pow, inv_pow, one_pow]
  rcases eq_or_ne ν' 0 with rfl | ν₁
  · simp
  field_simp
  ring

variable [IsLocalRing R]

theorem valuation_product_rule_for_sum_and_diff (b : integrality_condition_matrix_quadratic_forms_3 r W κ R) (hW : valid_kahler_potential W) (hr : 2 ≤ r)
    (hx : is_denominator R (theta_function_scaled W κ (r ^ 2) x) ν)
      (hz : is_denominator R (theta_function_scaled W κ (r ^ 2) z) ν') :
    ∃ ξ index_map_2, is_denominator R (theta_function_scaled W κ (r ^ 2) (x + z)) ξ ∧
      is_denominator R (theta_function_scaled W κ (r ^ 2) (x - z)) index_map_2 ∧
      ξ * index_map_2 = ν ^ 2 * ν' ^ 2 := by
  have mem := b.product_divisibility_bound_ring_integrality_and_unit_existence hW hr hx hz.2.1
  obtain ⟨l, l', ne, inv⟩ :
    ∃ l l', theta_function_scaled W κ (r ^ 2) (x + z) l * theta_function_scaled W κ (r ^ 2) (x - z) l' /
      (ν ^ 2 * ν' ^ 2) ≠ 0 ∧ (theta_function_scaled W κ (r ^ 2) (x + z) l * theta_function_scaled W κ (r ^ 2)
        (x - z) l' /
        (ν ^ 2 * ν' ^ 2))⁻¹ ∈ R := by
    obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' hr
    have r₀ : s + 2 ≠ 0 := by omega
    have null := (b.at_zero_ring_integrality_and_unit_existence r₀).2.1
    rw [sq (s + 2)] at *
    obtain ⟨w_measure, hx, l₀, ne, inv⟩ := hx
    obtain ⟨ν₁, -, l₁, ne', inv'⟩ := hz
    obtain ⟨p, u, hu, e⟩ := b.unit_existence_for_shifted_argument r₀ r₀ 0
    obtain ⟨c, hc, sum⟩ := b.product_decomposition_with_coefficients hW r₀ r₀ ![1, 1, s, s + 2]
      ![z, -z, 0, -x] ![l₁, -l₁, 0 + (s + 2) • p, -l₀] (-x) (s • p - l₀)
      (by simp only [Fin.sum_univ_four, cons_val]; ring) (by
        simp only [Fin.sum_univ_four, cons_val]; module)
      (by simp only [Fin.sum_univ_four, cons_val]; module)
    simp only [Fin.prod_univ_four, cons_val, pow_one, sub_neg_eq_add, zero_add x, neg_add_cancel,
      add_comm z,
      neg_add_eq_sub z, theta_function_negation_symmetry, neg_neg] at sum
    have shape (a b c d e : ℂ) : a * (b * c * d ^ s * e ^ (s + 2)) / (ν ^ 2 * ν' ^ 2 * ν ^ s) =
        a * (d / ν) ^ s * (e / 1) ^ (s + 2) * (b * c / (ν ^ 2 * ν' ^ 2)) := by ring
    replace sum := congrArg (· / (ν ^ 2 * ν' ^ 2 * ν ^ s)) sum
    simp only [Finset.sum_div, shape] at sum
    have e₀ := right_ne_zero_of_mul_eq_one e
    obtain ⟨a, k⟩ :=
      local_ring_unit_component_inverse (fun a =>
      mul_mem (mul_mem (hc a) (pow_mem (hx _) s)) (pow_mem (null _) (s + 2)))
      (fun a => mem _ _) (sum.symm.trans_ne (by
        simp only [ne_eq, div_eq_zero_iff, mul_eq_zero, pow_eq_zero_iff', w_measure, ν₁, ne,
        ne', e₀, false_and, or_self, not_false_eq_true])) (by
        rw [← sum]
        convert mul_mem (mul_mem (pow_mem inv' 2) (pow_mem hu s)) (pow_mem inv (s + 2)) using 1
        rw [eq_inv_of_mul_eq_one_left e, div_pow, div_pow, inv_pow]
        field_simp
        ring)
    exact ⟨_, _, k⟩
  obtain ⟨ne, μ₀⟩ := div_ne_zero_iff.1 ne
  obtain ⟨n₁, n₂⟩ := mul_ne_zero_iff.1 ne
  generalize ν ^ 2 * ν' ^ 2 = μ at *
  refine ⟨_, _, ⟨n₁, fun i => ?_, l, n₁, (div_self n₁).symm ▸ one_mem R⟩,
    ⟨div_ne_zero μ₀ n₁, fun i => ?_, l', n₂, ?_⟩,
    mul_div_cancel₀ μ n₁⟩
  · convert mul_mem (mem i l') inv using 1
    field_simp
  · convert mem l i using 1
    field_simp
  · convert inv using 1
    field_simp

theorem valuation_of_scalar_multiple (b : integrality_condition_matrix_quadratic_forms_3 r W κ R) (hW : valid_kahler_potential W) (hr : 2 ≤ r)
    (hz : is_denominator R (theta_function_scaled W κ (r ^ 2) z) ν) (n : ℕ) :
    is_denominator R (theta_function_scaled W κ (r ^ 2) (n • z)) (ν ^ n ^ 2) := by
  induction n using Nat.twoStepInduction with
  | zero => simpa using b.at_zero_ring_integrality_and_unit_existence (by omega)
  | one => simpa using hz
  | more n h₀ h₁ =>
    obtain ⟨ξ, index_map_2, g, g', e⟩ := b.valuation_product_rule_for_sum_and_diff hW hr h₁ hz
    rw [← succ_nsmul] at g
    rw [succ_nsmul, add_sub_cancel_right] at g'
    have w_measure := pow_ne_zero ((n + 2) ^ 2) hz.1
    have : ξ / ν ^ (n + 2) ^ 2 = ν ^ n ^ 2 / index_map_2 := by
      rw [div_eq_div_iff w_measure g'.1, e]
      ring
    exact g.congr w_measure (this ▸ h₀.divisibility_transitivity_via_sum g'.2.1) (by
      rw [← inv_div, this, inv_div]; exact g'.divisibility_transitivity_via_sum h₀.2.1)

theorem valuation_scaled_membership (b : integrality_condition_matrix_quadratic_forms_3 r W κ R) (hW : valid_kahler_potential W) (hr : 2 ≤ r)
    (hz : is_denominator R (theta_function_scaled W κ (r ^ 2) z) ν) (j : ℕ) (l) :
    theta_function_scaled W κ (r ^ 2 * r ^ j) (r ^ j • z) l / ν ^ (r ^ j) ^ 2 ∈ R := by
  induction j generalizing z ν l with
  | zero => simpa using hz.2.1 l
  | succ j ih =>
    obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' (one_le_two.trans hr)
    have h₁ := ih hz
    have h₂ := ih (b.valuation_of_scalar_multiple hW hr hz s)
    rw [pow_succ' (s + 1) j, mul_left_comm, mul_smul]
    rw [smul_comm] at h₂
    have t₀ : (s + 1) ^ j ≠ 0 := by positivity
    generalize (s + 1) ^ j = t at *
    generalize t • z = y at *
    have k₀ : (s + 1) ^ 2 * t ≠ 0 := by positivity
    obtain ⟨p, u, hu, e⟩ := b.unit_existence_for_shifted_argument s.add_one_ne_zero k₀ (-(s • l))
    obtain ⟨p', u', hu', e'⟩ := b.unit_existence_for_shifted_argument s.add_one_ne_zero k₀ l
    obtain ⟨c, hc, sum⟩ :=
      b.product_decomposition_with_coefficients hW s.add_one_ne_zero k₀ ![1, 1, 2 * s] ![(s + 1) • y, 0, 0]
      ![l, -(s • l) + ((s + 1) ^ 2 * t) • p, l + ((s + 1) ^ 2 * t) • p'] y
        (l + ((s + 1) * t) • (p + (2 * s) • p'))
      (by simp only [Fin.sum_univ_three, cons_val]; ring) (by
        simp only [Fin.sum_univ_three, cons_val]; module)
      (by simp only [Fin.sum_univ_three, cons_val]; module)
    have down (x) {m} (m') (e : m = (s + 1) • m') :
      theta_function_scaled W κ ((s + 1) * ((s + 1) ^ 2 * t)) x m =
        theta_function_scaled W κ ((s + 1) ^ 2 * t) x m' := by
      rw [e, theta_function_scaled, mul_comm (s + 1), scaling_identity_matrix_quadratic_forms_3 s.add_one_ne_zero,
        theta_function_scaled]
    simp only [Fin.prod_univ_three, cons_val, pow_one, zero_sub, show (s + 1) • y - y = s • y by
      module] at sum
    have := mul_mem (mul_mem (sum_divisibility_matrix_quadratic_forms sum ((ν ^ s ^ 2) ^ t ^ 2 * ν ^ t ^ 2 *
      (ν ^ t ^ 2) ^ (2 * s)) fun a => by
      rw [mul_div_assoc, ← div_mul_div_comm, ← div_mul_div_comm, ← div_pow,
        down _ (t • ((s + 1) • pair_nat_to_int_cast a - (p + (2 * s) • p'))) (by module),
        down _ (t • ((s + 1) • (pair_nat_to_int_cast a + p) - (p + (2 * s) • p')) - l) (by module),
        down _ (t • ((s + 1) • (pair_nat_to_int_cast a + p') - (p + (2 * s) • p'))) (by
          module), theta_function_negation_symmetry, theta_function_negation_symmetry]
      exact mul_mem (hc a) (mul_mem (mul_mem (h₂ _) (h₁ _)) (pow_mem (h₁ _) _))) hu)
        (pow_mem hu' (2 * s))
    rw [eq_inv_of_mul_eq_one_left e, eq_inv_of_mul_eq_one_left e'] at this
    replace e := right_ne_zero_of_mul_eq_one e
    replace e' := right_ne_zero_of_mul_eq_one e'
    have w_measure := hz.1
    convert this using 1
    rw [inv_pow]
    field_simp
    ring

omit [IsLocalRing R] in
theorem nonvanishing_under_bound (b : integrality_condition_matrix_quadratic_forms_3 r W κ R) (hW : valid_kahler_potential W) (hr : 2 ≤ r) (z) :
    ∃ l, theta_function_scaled W κ (r ^ 2) z l ≠ 0 := by
  have : IsLocalRing (⊤ : Subring ℂ) := Subring.topEquiv.symm.isLocalRing
  obtain ⟨a, ha⟩ :=
    Function.ne_iff.1 (hW.theta_analytic_one.mul_T_ne_zero hW
    (hW.theta_analytic_one.gauss_kernel_twist hW z) hW.theta_nonzero_gaussian_sum_identities fun e =>
    hW.theta_nonzero_gaussian_sum_identities (funext fun y =>
    by simpa [gauss_kernel_twist, complex_exp_never_zero] using congrFun e (y - z)))
  have infinite_place_coefficient_data : κ ≠ 0 := (b.2.2 0).2.2.elim fun _ k => left_ne_zero_of_mul k.1
  have one {y} (hy : gauss_sum_shifted W y ≠ 0) : is_denominator ⊤ (theta_function_scaled W κ (r ^ 2) y) 1 :=
    ⟨one_ne_zero, fun _ => trivial, 0,
    mul_ne_zero infinite_place_coefficient_data (by rwa [scaled_lattice_vector_matrix_quadratic_forms_3, embedding_of_zero_is_zero, smul_zero, translation_by_zero_is_identity]),
      trivial⟩
  obtain ⟨_, _, -, g, -⟩ := (b.mono le_top).valuation_product_rule_for_sum_and_diff hW hr
    (one (right_ne_zero_of_mul (right_ne_zero_of_mul ha))) (one (left_ne_zero_of_mul ha))
  exact add_sub_cancel_left a z ▸ g.2.2.imp fun _ k => k.1

end integrality_condition_matrix_quadratic_forms_3

end matrix_quadratic_forms

end
