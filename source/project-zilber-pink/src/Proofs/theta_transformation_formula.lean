import Proofs.theta_series_torus
import Proofs.gaussian_sum_divisibility
set_option autoImplicit false

noncomputable section
namespace matrix_quadratic_form_bounds.compatible_complex_real_algebra_structure
open Matrix Complex matrix_quadratic_form_bounds.torus_fourier_theta_series matrix_quadratic_form_bounds.number_theoretic_transfer
variable {g : ℕ}

theorem dot_product_shift_identity_galois_descent_theta_functions {a b c d p a' b' c' d' p' : Fin g → ℂ} (h : a + b + c + d + p + p = 0) (h' : a' + b' + c' + d' + p' + p' = 0) :
    (a + p) ⬝ᵥ (a' + p') + (b + p) ⬝ᵥ (b' + p') + (c + p) ⬝ᵥ (c' + p') + (d + p) ⬝ᵥ (d' + p') =
      a ⬝ᵥ a' + b ⬝ᵥ b' + c ⬝ᵥ c' + d ⬝ᵥ d' := by
  have e1 := congrArg (· ⬝ᵥ p') h
  have e2 := congrArg (p ⬝ᵥ ·) h'
  simp only [add_dotProduct, dotProduct_add, zero_dotProduct, dotProduct_zero] at e1 e2 ⊢
  linear_combination e1 + e2

theorem ex_half_int_is_unit : ex (1 / 2) = -1 := by
  rw [ex, ← exp_pi_mul_I]; congr 1; ring

theorem gauss_sum_expansion (s : Fin g → ℤ) (f : (Fin g → Fin 2) → ℂ) (α : Fin g → Fin 2) (h : ∀ j, s j % 2 = (α j : ℕ)) :
    ∑ m : fin_g_coproduct g → Fin 2, f (m ∘ .inr) * ex (∑ j, ((m (.inl j) : ℕ) : ℂ) * ((s j - (m (.inr j) : ℕ)) / 2)) = 2 ^ g * f α := by
  have e : ∀ t : Fin g → ℂ, ∑ β : Fin g → Fin 2, ex (∑ j, ((β j : ℕ) : ℂ) * t j) = ∏ j, (1 + ex (t j)) := fun t => by
    have := Fintype.prod_sum fun (j : Fin g) (b : Fin 2) => ex (((b : ℕ) : ℂ) * t j)
    simpa [ex, Finset.mul_sum, exp_sum] using this.symm
  rw [← (Equiv.sumArrowEquivProdArrow _ _ _).symm.sum_comp, Fintype.sum_prod_type_right]
  change ∑ a : Fin g → Fin 2, ∑ β : Fin g → Fin 2, f a * ex (∑ j, ((β j : ℕ) : ℂ) * ((s j - (a j : ℕ)) / 2)) = _
  simp only [← Finset.mul_sum, e]
  rw [Finset.sum_eq_single α (fun a _ ne => ?_) (by simp), mul_comm, Finset.prod_congr (g := fun _ => (2 : ℂ)) rfl fun j _ => ?_]
  · simp
  · obtain ⟨r, hr⟩ : ∃ r, s j = 2 * r + (α j : ℕ) := ⟨s j / 2, by have := h j; omega⟩
    rw [ex_periodic_mod_two (b := 0) r (by rw [hr]; push_cast; ring), complex_exponential_at_zero_equals_one]; norm_num
  · obtain ⟨j, hj⟩ := Function.ne_iff.1 ne
    obtain ⟨r, hr⟩ : ∃ r, s j = 2 * r + 1 + (a j : ℕ) := ⟨(s j - (a j : ℕ)) / 2, by have := h j; omega⟩
    rw [Finset.prod_eq_zero (Finset.mem_univ j), mul_zero]
    rw [ex_periodic_mod_two (b := 1 / 2) r (by rw [hr]; push_cast; ring), ex_half_int_is_unit]; norm_num

abbrev linear_dependence_coefficient_bound (g : ℕ) := (((Fin g → ℤ) × (Fin g → ℤ)) × (Fin g → ℤ)) × (Fin g → ℤ)
theorem term_product_has_sum {τ : triplet_structure g} (h : τ ∈ symm_implies g) (a b c d : fin_g_coproduct g → ℂ) :
    HasSum (fun n : linear_dependence_coefficient_bound g => term τ a n.1.1.1 * term τ b n.1.1.2 * term τ c n.1.2 * term τ d n.2)
      (base_scale_factor τ a * base_scale_factor τ b * base_scale_factor τ c * base_scale_factor τ d) :=
  have s := term_series_abs_summable h
  have t := fun y => (s y).of_norm.hasSum
  have s2 := (s a).mul_norm (s b)
  have cancellation_mod_three := s2.mul_norm (s c)
  (((t a).mul (t b) s2.of_norm).mul (t c) cancellation_mod_three.of_norm).mul (t d) (cancellation_mod_three.mul_norm (s d)).of_norm

def E (τ : triplet_structure g) (u b a : Fin g → ℂ) : ℂ := u ⬝ᵥ τ *ᵥ u / 2 + u ⬝ᵥ b + a ⬝ᵥ b / 2

theorem base_case_trivial_2 {τ : triplet_structure g} (h : τ ∈ symm_implies g) {a b c d y : fin_g_coproduct g → ℂ} (e : a + b + c + d + y + y = 0) :
    2 ^ g * (base_scale_factor τ a * base_scale_factor τ b * base_scale_factor τ c * base_scale_factor τ d) = ∑ m : fin_g_coproduct g → Fin 2, ex (alternating_bilinear_form_siegel_parabolic_covering (J (Fin g) ℤ) y (cast_vec_int_to_rat (unit_factor_of_two m)) / 2) *
      (base_scale_factor τ (a + y + (2 : ℂ)⁻¹ • cast_vec_int_to_rat (unit_factor_of_two m)) * base_scale_factor τ (b + y + (2 : ℂ)⁻¹ • cast_vec_int_to_rat (unit_factor_of_two m)) *
        base_scale_factor τ (c + y + (2 : ℂ)⁻¹ • cast_vec_int_to_rat (unit_factor_of_two m)) * base_scale_factor τ (d + y + (2 : ℂ)⁻¹ • cast_vec_int_to_rat (unit_factor_of_two m))) := by
  let q : linear_dependence_coefficient_bound g → Fin g → ℤ := fun k j => (k.1.1.1 j + k.1.1.2 j + k.1.2 j + k.2 j) / 2
  have inv_apply_2 : Function.Involutive fun k : linear_dependence_coefficient_bound g => ((((k.1.1.1 - q k, k.1.1.2 - q k), k.1.2 - q k), k.2 - q k) : linear_dependence_coefficient_bound g) :=
    fun k => by ext j <;> simp only [q, Pi.sub_apply] <;> omega
  refine ((inv_apply_2.toPerm _).hasSum_iff.2 ((term_product_has_sum h a b c d).mul_left (2 ^ g))).unique ?_
  refine HasSum.congr_fun (hasSum_sum fun m (_ : m ∈ Finset.univ) => (term_product_has_sum h (a + y + (2 : ℂ)⁻¹ • cast_vec_int_to_rat (unit_factor_of_two m))
    (b + y + (2 : ℂ)⁻¹ • cast_vec_int_to_rat (unit_factor_of_two m)) (c + y + (2 : ℂ)⁻¹ • cast_vec_int_to_rat (unit_factor_of_two m)) (d + y + (2 : ℂ)⁻¹ • cast_vec_int_to_rat (unit_factor_of_two m))).mul_left
      (ex (alternating_bilinear_form_siegel_parabolic_covering (J (Fin g) ℤ) y (cast_vec_int_to_rat (unit_factor_of_two m)) / 2))) ?_
  rintro ⟨⟨⟨k, l⟩, n⟩, o⟩
  have e1 : a ∘ .inl + b ∘ .inl + c ∘ .inl + d ∘ .inl + y ∘ .inl + y ∘ .inl = 0 := congrArg (· ∘ Sum.inl) e
  have e2 : a ∘ .inr + b ∘ .inr + c ∘ .inr + d ∘ .inr + y ∘ .inr + y ∘ .inr = 0 := congrArg (· ∘ Sum.inr) e
  let A : (Fin g → Fin 2) → Fin g → ℂ := fun α j => (2 : ℂ)⁻¹ * ((α j : ℕ) : ℤ)
  let F : (Fin g → ℤ) → (fin_g_coproduct g → ℂ) → (Fin g → ℂ) → ℂ := fun k x A =>
    E τ (cast_vec_int_to_rat k - (x ∘ .inr + y ∘ .inr + A)) (x ∘ .inl + y ∘ .inl) (x ∘ .inr + y ∘ .inr + A)
  let α : Fin g → Fin 2 := fun j => ⟨((k + l + n + o) j % 2).toNat, by omega⟩
  have hα : ∀ j, (k + l + n + o) j % 2 = (α j : ℕ) := fun j => by simp only [α]; omega
  refine Eq.trans (congrArg (2 ^ g * ·) ?_) ((gauss_sum_expansion (k + l + n + o) (fun α =>
    ex (F k a (A α) + F l b (A α) + F n c (A α) + F o d (A α) - A α ⬝ᵥ y ∘ .inl)) α hα).symm.trans
      (Finset.sum_congr rfl fun m _ => ?_))
  · change term τ a (k - q _) * term τ b (l - q _) * term τ c (n - q _) * term τ d (o - q _) = _
    generalize hq : q (((k, l), n), o) = r
    have u : ∀ (k : Fin g → ℤ) (x : Fin g → ℂ), cast_vec_int_to_rat k - (x + y ∘ .inr + A α) = cast_vec_int_to_rat (k - r) - x + (cast_vec_int_to_rat r - y ∘ .inr - A α) :=
      fun k x => by rw [map_sub]; abel
    have g_inverse_lipschitz : cast_vec_int_to_rat (k - r) - a ∘ .inr + (cast_vec_int_to_rat (l - r) - b ∘ .inr) + (cast_vec_int_to_rat (n - r) - c ∘ .inr) + (cast_vec_int_to_rat (o - r) - d ∘ .inr) +
        (cast_vec_int_to_rat r - y ∘ .inr - A α) + (cast_vec_int_to_rat r - y ∘ .inr - A α) = 0 := by
      funext j
      have x : ((k j + l j + n j + o j : ℤ) : ℂ) = ((2 * r j + (α j : ℕ) : ℤ) : ℂ) := by
        rw [← hα, ← hq]; congr 1; simp only [q, Pi.add_apply]; omega
      have c0_prime_bound := congrFun e2 j
      simp only [A, Pi.add_apply, Pi.sub_apply, int_vec_to_complex_entry, Pi.zero_apply] at c0_prime_bound ⊢
      push_cast at x ⊢
      linear_combination x - c0_prime_bound
    have r1 := dot_product_shift_identity_galois_descent_theta_functions g_inverse_lipschitz (by simpa only [mulVec_add, mulVec_zero] using congrArg (τ *ᵥ ·) g_inverse_lipschitz)
    have r2 := dot_product_shift_identity_galois_descent_theta_functions g_inverse_lipschitz e1
    have minimum_exponential_sum_implies_zero_derivative := dot_product_shift_identity_galois_descent_theta_functions e2 e1
    have fin24_to_fin4_integer_table := congrArg (A α ⬝ᵥ ·) e1
    simp only [term, ← exp_addition_formula, F, E, u, mulVec_add, add_dotProduct _ (A α), dotProduct_add (A α), dotProduct_zero] at fin24_to_fin4_integer_table ⊢
    congr 1
    linear_combination -r1 / 2 - r2 - minimum_exponential_sum_implies_zero_derivative / 2 - fin24_to_fin4_integer_table / 2
  · have x1 : ∀ x : fin_g_coproduct g → ℂ, (x + y + (2 : ℂ)⁻¹ • cast_vec_int_to_rat (unit_factor_of_two m)) ∘ .inl = x ∘ .inl + y ∘ .inl + A (m ∘ .inl) := fun _ => rfl
    have c0_prime_bound : ∀ x : fin_g_coproduct g → ℂ, (x + y + (2 : ℂ)⁻¹ • cast_vec_int_to_rat (unit_factor_of_two m)) ∘ .inr = x ∘ .inr + y ∘ .inr + A (m ∘ .inr) := fun _ => rfl
    have n0_times_c0_cubed_bound : alternating_bilinear_form_siegel_parabolic_covering (J (Fin g) ℤ) y (cast_vec_int_to_rat (unit_factor_of_two m)) / 2 = y ∘ .inr ⬝ᵥ A (m ∘ .inl) - A (m ∘ .inr) ⬝ᵥ y ∘ .inl := by
      simp only [bilin_form_J_negation, dotProduct, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
        Finset.sum_div]
      exact Finset.sum_congr rfl fun j _ => by simp only [A, Function.comp, int_vec_to_complex_entry, unit_factor_of_two]; ring
    have delta_le_v0_times_two_pow_T : ∑ j, ((m (.inl j) : ℕ) : ℂ) * ((((k + l + n + o) j : ℤ) - (m (.inr j) : ℕ)) / 2) =
        (cast_vec_int_to_rat k + cast_vec_int_to_rat l + cast_vec_int_to_rat n + cast_vec_int_to_rat o - A (m ∘ .inr) - A (m ∘ .inr)) ⬝ᵥ A (m ∘ .inl) :=
      Finset.sum_congr rfl fun j _ => by
        simp only [A, Function.comp, int_vec_to_complex_entry, Pi.add_apply, Pi.sub_apply]; push_cast; ring
    have r := congrArg (· ⬝ᵥ A (m ∘ .inl)) e2
    simp only [term, ← exp_addition_formula, F, E, x1, c0_prime_bound, n0_times_c0_cubed_bound, delta_le_v0_times_two_pow_T, dotProduct_add _ _ (A (m ∘ .inl)), add_dotProduct _ _ (A (m ∘ .inl)),
      sub_dotProduct _ _ (A (m ∘ .inl)), zero_dotProduct] at r ⊢
    congr 1
    linear_combination r / 2

theorem theta_negation_symmetry_torus_fourier_theta_series (τ : triplet_structure g) (y : fin_g_coproduct g → ℂ) : base_scale_factor τ (-y) = base_scale_factor τ y := by
  rw [base_scale_factor, base_scale_factor, ← (Equiv.neg _).tsum_eq]
  congr 1; ext n
  have e1 : (-y) ∘ .inl = -(y ∘ .inl) := rfl
  have e2 : (-y) ∘ .inr = -(y ∘ .inr) := rfl
  simp only [term, e1, e2, Equiv.neg_apply, map_neg, ← neg_sub', mulVec_neg, neg_dotProduct_neg]

theorem avg_eq_smul_inv (τ : triplet_structure g) (a : lie_algebra_basis_structure g) (N : ℚ) : (coefficient_true_branch τ fun i => (a i : ℚ) / N) = base_scale_factor τ ((N : ℂ)⁻¹ • cast_vec_int_to_rat a) := by
  rw [eval_monomial_eq_theta]; congr 1; funext i; simp [int_vec_to_complex_entry, div_eq_inv_mul]
theorem bilinear_form_agreement_galois_descent_theta_functions (a b : lie_algebra_basis_structure g) : alternating_bilinear_form_siegel_parabolic_covering (J (Fin g) ℤ) (cast_vec_int_to_rat a) (cast_vec_int_to_rat b) = closure_transfer_across_spans a b := by rw [alternating_bilinear_form_siegel_parabolic_covering, int_matrix_vec_mul_compat_complex, dot_product_preserves_integers, closure_transfer_across_spans]
theorem theta_integer_shift (τ : triplet_structure g) (a n : lie_algebra_basis_structure g) {N : ℤ} (h : N ≠ 0) : (coefficient_true_branch τ fun i => ((a + N • n) i : ℚ) / N) =
    ex (reindexed_product_function n / 2 + closure_transfer_across_spans n a / (2 * N)) * coefficient_true_branch τ fun i => (a i : ℚ) / N := by
  have : (N : ℂ) ≠ 0 := Int.cast_ne_zero.2 h
  rw [avg_eq_smul_inv, avg_eq_smul_inv, map_add, int_vec_to_complex_smul, smul_add, Rat.cast_intCast, inv_smul_smul₀ this, theta_shift_formula_torus_fourier_theta_series, torus_fourier_theta_series.Z_F_family, dot_product_preserves_integers, sesquilinear_form_smul_right,
    bilinear_form_agreement_galois_descent_theta_functions, ← exp_addition_formula]
  congr 2
  congr 1
  field_simp

theorem transcendence_basis_derivation_transfer_holds : uniform_growth_bound := by
  intro g h h0 τ hτ
  have : (h : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h0.ne'
  have u : ∀ a, complex_span_of_rational_lattice h τ a = base_scale_factor τ ((2 * h : ℂ)⁻¹ • cast_vec_int_to_rat a) := fun a => (avg_eq_smul_inv τ a _).trans (by push_cast; rfl)
  have v : ∀ a m : lie_algebra_basis_structure g, (2 * h : ℂ)⁻¹ • cast_vec_int_to_rat (a + (h : ℤ) • m) = (2 * h : ℂ)⁻¹ • cast_vec_int_to_rat a + (2 : ℂ)⁻¹ • cast_vec_int_to_rat m := fun a m => by
    rw [map_add, int_vec_to_complex_smul, smul_add, smul_smul]; congr 2; push_cast; field_simp
  refine ⟨⟨by simp [complex_exponential_at_rational, complex_exponential_at_zero_equals_one], fun a b => by simp only [complex_exponential_at_rational, ← exp_addition_formula]; congr 1; push_cast; ring, ?_,
    fun a => by rw [u, u, map_neg, smul_neg, theta_negation_symmetry_torus_fourier_theta_series], fun a n => ?_, fun _ => 0, fun a b c d y e => ?_⟩, fun a => ?_⟩
  · rw [complex_exponential_at_rational, ← ex_half_int_is_unit]; congr 1; push_cast; field_simp; norm_num
  · have := theta_integer_shift τ a n (N := 2 * h) (by positivity)
    rw [Int.cast_mul, Int.cast_ofNat, Int.cast_natCast] at this
    rw [complex_span_of_rational_lattice, this, complex_exponential_at_rational]
    congr 2; push_cast; field_simp; ring
  · simp only [u, v]
    simp only [map_add, smul_add]
    rw [base_case_trivial_2 hτ (y := (2 * h : ℂ)⁻¹ • cast_vec_int_to_rat y) (by
      simp only [← smul_add, ← map_add]; rw [add_assoc _ y, ← two_smul ℤ y, e, map_zero, smul_zero])]
    refine Finset.sum_congr rfl fun m _ => congrArg (· * _) ?_
    rw [sesquilinear_form_smul_left_torus_fourier_theta_series, bilinear_form_agreement_galois_descent_theta_functions, complex_exponential_at_rational]; congr 1; push_cast; field_simp; ring
  · by_contra! z
    simp only [u, v] at z
    generalize (2 * h : ℂ)⁻¹ • cast_vec_int_to_rat a = x at z
    obtain ⟨p, hp⟩ := Function.ne_iff.1 (theta_function_nonzero hτ)
    replace hp : base_scale_factor τ p ≠ 0 := hp
    have analytic := fun p => ((theta_function_analytic hτ).2 p (-(x + x))).differentiableOn.analyticOnNhd isOpen_univ
    rcases (analytic (x + x + p)).eq_zero_or_eq_zero_of_mul_eq_zero (analytic p) (fun t _ => by
      have := base_case_trivial_2 hτ (a := x + x + p + t • -(x + x)) (b := p + t • -(x + x)) (c := p) (d := -p)
        (y := -(x + (p + t • -(x + x)))) (by abel)
      rw [show x + x + p + t • -(x + x) + -(x + (p + t • -(x + x))) = x by abel] at this
      simpa only [z, theta_negation_symmetry_torus_fourier_theta_series, zero_mul, mul_zero, Finset.sum_const_zero, mul_eq_zero, hp, or_false,
        pow_ne_zero g (two_ne_zero' ℂ), false_or] using this) isPreconnected_univ with w | w
    · exact hp (by simpa only [one_smul, add_neg_cancel_comm] using w 1 trivial)
    · exact hp (by simpa using w 0 trivial)

end matrix_quadratic_form_bounds.compatible_complex_real_algebra_structure
