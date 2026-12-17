import Proofs.lie_ideal_theta_series
import Proofs.theta_series_torus

set_option autoImplicit false
noncomputable section
namespace matrix_quadratic_form_bounds.matrix_bound_from_data
open Matrix Complex matrix_quadratic_form_bounds.torus_fourier_theta_series
variable {g : ℕ}

theorem transform_tau_y_identity (τ : valuation_ring_structure g) (y : fin_g_coproduct g → ℝ) : theta_series_sum_theta_series_lie_algebra τ y = base_scale_factor τ (approximation_from_matrix_structure_homogeneous_approximation_4 y) := by
  unfold theta_series_sum_theta_series_lie_algebra base_scale_factor term
  congr 1; ext n; congr 1
  simp [dotProduct, mulVec, int_vec_to_complex_entry, approximation_from_matrix_structure_homogeneous_approximation_4, sub_eq_add_neg, neg_div]

theorem bilinear_form_negation_identity_gaussian_sum_period_domain (x y : fin_g_coproduct g → ℝ) : (bilinear_form_shift_operator.sigma_ratio (-J (Fin g) ℤ) x y : ℂ) = -sigma_ratio (J (Fin g) ℤ) (approximation_from_matrix_structure_homogeneous_approximation_4 x) (approximation_from_matrix_structure_homogeneous_approximation_4 y) := by
  simp [bilinear_form_shift_operator.sigma_ratio, sigma_ratio, dotProduct, mulVec, int_matrix_to_complex_entry, approximation_from_matrix_structure_homogeneous_approximation_4, -Fintype.sum_sum_type]

theorem lift_additive_gaussian_sum_period_domain (x y : fin_g_coproduct g → ℝ) : approximation_from_matrix_structure_homogeneous_approximation_4 (x + y) = approximation_from_matrix_structure_homogeneous_approximation_4 x + approximation_from_matrix_structure_homogeneous_approximation_4 y := funext fun _ => ofReal_add _ _

theorem eq_trdeg_quotient (τ : valuation_ring_structure g) (q p : fin_g_coproduct g → ℝ) : bilinear_form_shift_operator.periodicity_data_structure (-J (Fin g) ℤ) q (theta_series_sum_theta_series_lie_algebra τ) p =
    ex (-sigma_ratio (J (Fin g) ℤ) (approximation_from_matrix_structure_homogeneous_approximation_4 q) (approximation_from_matrix_structure_homogeneous_approximation_4 p) / 2) * base_scale_factor τ (approximation_from_matrix_structure_homogeneous_approximation_4 p + approximation_from_matrix_structure_homogeneous_approximation_4 q) := by
  rw [bilinear_form_shift_operator.periodicity_data_structure, transform_tau_y_identity, lift_additive_gaussian_sum_period_domain, ← bilinear_form_negation_identity_gaussian_sum_period_domain, bilinear_form_shift_operator.e_anticommutation, ex, ofReal_div, ofReal_ofNat]

theorem discr_abs_ge_one (l1 : inverse_sq_list) : D_at_least_one := by
  refine fun g τ h => ⟨?_, fun q w => ?_⟩
  · rw [funext (transform_tau_y_identity τ)]
    exact (theta_function_analytic h).1.comp (by unfold approximation_from_matrix_structure_homogeneous_approximation_4; fun_prop)
  have sq : ∀ v, frobenius_power_apply (cast_to_complex τ) *ᵥ frobenius_power_apply (cast_to_complex τ) *ᵥ v = -v := fun v => by
    rw [mulVec_mulVec, ← map_mul, ((l1 g).1 τ h).1, map_neg, map_one, neg_mulVec, one_mulVec]
  have e1 : (bilinear_form_shift_operator.squared_norm_vector (-J (Fin g) ℤ) (-cast_to_complex τ) w : ℂ) = sigma_ratio (J (Fin g) ℤ) (frobenius_power_apply (cast_to_complex τ) *ᵥ approximation_from_matrix_structure_homogeneous_approximation_4 w) (approximation_from_matrix_structure_homogeneous_approximation_4 w) := by
    rw [bilinear_form_shift_operator.squared_norm_vector, bilinear_form_negation_identity_gaussian_sum_period_domain, ← real_matrix_vec_mul_compat_complex, map_neg, neg_mulVec, ← neg_one_smul ℂ, ← neg_one_smul ℂ (_ *ᵥ _), sesquilinear_form_smul_left_torus_fourier_theta_series]
    simp
  have e2 : ∀ t : ℂ, approximation_from_matrix_structure_homogeneous_approximation_4 (bilinear_form_shift_operator.cons_bit (-cast_to_complex τ) t w) = t • ((1 / 2 : ℂ) • approximation_from_matrix_structure_homogeneous_approximation_4 w + (I / 2) • frobenius_power_apply (cast_to_complex τ) *ᵥ approximation_from_matrix_structure_homogeneous_approximation_4 w) +
      (starRingEnd ℂ t) • ((1 / 2 : ℂ) • approximation_from_matrix_structure_homogeneous_approximation_4 w + (-I / 2) • frobenius_power_apply (cast_to_complex τ) *ᵥ approximation_from_matrix_structure_homogeneous_approximation_4 w) := fun t => by
    rw [real_matrix_vec_mul_compat_complex, bilinear_form_shift_operator.cons_bit, neg_mulVec]
    ext i
    apply Complex.ext <;> simp [approximation_from_matrix_structure_homogeneous_approximation_4] <;> ring
  have phi_preserves_sum_condition : ∀ s : ℂ, torus_fourier_theta_series.stabilizer_of_fixed_point (J (Fin g) ℤ) (base_scale_factor τ) (s • ((1 / 2 : ℂ) • approximation_from_matrix_structure_homogeneous_approximation_4 w + (-I / 2) • frobenius_power_apply (cast_to_complex τ) *ᵥ approximation_from_matrix_structure_homogeneous_approximation_4 w)) := by
    intro s
    obtain ⟨v, ratio_le_sum_cross⟩ := (eigenvalue_characterization_torus_fourier_theta_series l1 h (s • ((1 / 2 : ℂ) • approximation_from_matrix_structure_homogeneous_approximation_4 w + (-I / 2) • frobenius_power_apply (cast_to_complex τ) *ᵥ approximation_from_matrix_structure_homogeneous_approximation_4 w))).1 (by
      simp only [mulVec_smul, mulVec_add, sq]
      match_scalars
      · linear_combination s / 2 * I_mul_I
      · ring)
    exact ratio_le_sum_cross ▸ theta_poisson_summation_torus_fourier_theta_series h.1 v
  generalize frobenius_power_apply (cast_to_complex τ) *ᵥ approximation_from_matrix_structure_homogeneous_approximation_4 w = v at e1 e2 phi_preserves_sum_condition
  convert (show Differentiable ℂ fun t : ℂ => ex (t * (-sigma_ratio (J (Fin g) ℤ) (approximation_from_matrix_structure_homogeneous_approximation_4 q) ((1 / 2 : ℂ) • approximation_from_matrix_structure_homogeneous_approximation_4 w + (I / 2) • v) / 2))
    by fun_prop).mul ((theta_function_analytic h).2 (approximation_from_matrix_structure_homogeneous_approximation_4 q) ((1 / 2 : ℂ) • approximation_from_matrix_structure_homogeneous_approximation_4 w + (I / 2) • v)) using 2
  rename_i t
  rw [eq_trdeg_quotient, e2, add_comm _ (approximation_from_matrix_structure_homogeneous_approximation_4 q), ← add_assoc, phi_preserves_sum_condition, ← mul_assoc, mul_right_comm, Pi.mul_apply, ex, ex, ex, ← exp_add,
    ← exp_add]
  congr 2
  push_cast
  simp only [sesquilinear_form_add_left_torus_fourier_theta_series, sesquilinear_form_add_right_torus_fourier_theta_series, sesquilinear_form_smul_left_torus_fourier_theta_series, sesquilinear_form_smul_right, e1, ← mul_conj']
  have a := wittrig_evaluation_condition_instance.independent_family_Z v v
  have b := wittrig_evaluation_condition_instance.independent_family_Z (approximation_from_matrix_structure_homogeneous_approximation_4 w) (approximation_from_matrix_structure_homogeneous_approximation_4 w)
  have c := wittrig_evaluation_condition_instance.independent_family_Z v (approximation_from_matrix_structure_homogeneous_approximation_4 w)
  linear_combination -(Real.pi * t * starRingEnd ℂ t) * (I / 8 * b - I ^ 3 / 8 * a + I ^ 2 / 4 * c -
    sigma_ratio (J (Fin g) ℤ) v (approximation_from_matrix_structure_homogeneous_approximation_4 w) / 2 * I_mul_I) - Real.pi * I * starRingEnd ℂ t / 2 *
    (wittrig_evaluation_condition_instance.independent_family_Z (approximation_from_matrix_structure_homogeneous_approximation_4 q) (approximation_from_matrix_structure_homogeneous_approximation_4 w) - I * wittrig_evaluation_condition_instance.independent_family_Z (approximation_from_matrix_structure_homogeneous_approximation_4 q) v)

theorem ex_half_int_is_unit (n : ℤ) : ex (n / 2) = 1 ∨ ex (n / 2) = -1 :=
  mul_self_eq_one_iff.1 (by rw [← ex_additive_law, add_halves, exp_int_one])

theorem period_domain_gaussian_sum_triple_product (l1 : inverse_sq_list) (base : base_transfer_along_lift) (d1 : D_at_least_one) : standard_and_rational_evaluation := by
  refine fun g => ⟨⟨by simp [J_squared], ?_⟩, fun τ h => ?_⟩
  · rintro (i | i) (j | j) <;> simp [J, one_apply] <;> split_ifs <;> simp
  have val : ∀ y : fin_g_coproduct g → ℚ, theta_series_sum_theta_series_lie_algebra τ (fun i => (y i : ℝ)) = coefficient_true_branch τ y := fun y => by simp [theta_series_sum_theta_series_lie_algebra, coefficient_true_branch]
  obtain ⟨sq, sp, p, -⟩ := (l1 g).1 τ h
  have e : ∀ x y, bilinear_form_shift_operator.sigma_ratio (-J (Fin g) ℤ) ((-cast_to_complex τ) *ᵥ x) y = x ⬝ᵥ neg_j_times_tau τ *ᵥ y := fun x y => by
    rw [neg_j_times_tau, ← eq_neg_of_add_eq_zero_left sp, ← mulVec_mulVec, dotProduct_mulVec x, vecMul_transpose, bilinear_form_shift_operator.sigma_ratio,
      show (-J (Fin g) ℤ).map (Int.cast : ℤ → ℝ) = mem_iterated_kernel_iff (-J (Fin g) ℤ) from rfl, map_neg, scalar_extension_of_symplectic_form, neg_mulVec, neg_mulVec,
      neg_dotProduct_neg]
  refine ⟨⟨⟨by simp, isUnit_det_of_left_inverse (B := J _ ℤ) (by simp [J_squared]), by simpa using sq, fun x y => ?_,
    fun x hx => (p.dotProduct_mulVec_pos hx).trans_eq (e x x).symm⟩, d1 g τ h, fun a => ?_, fun x => ?_, fun h0 => ?_⟩, val⟩
  · rw [e, e, dotProduct_mulVec, ← mulVec_transpose, show (neg_j_times_tau τ)ᵀ = neg_j_times_tau τ from p.1, dotProduct_comm]
  · have : bilinear_form_shift_operator.periodicity_data_structure (-J (Fin g) ℤ) (bilinear_form_shift_operator.evaluate_over_D a) (theta_series_sum_theta_series_lie_algebra τ) = chi_extended a • theta_series_sum_theta_series_lie_algebra τ := funext fun p => by
      rw [eq_trdeg_quotient, show approximation_from_matrix_structure_homogeneous_approximation_4 (bilinear_form_shift_operator.evaluate_over_D a) = mv_poly_zero_coeff a from funext fun i => ofReal_intCast _, theta_shift_formula_torus_fourier_theta_series, ← mul_assoc,
        mul_left_comm, ← ex_additive_law, neg_div, neg_add_cancel, ex_zero, mul_one, Pi.smul_apply, transform_tau_y_identity, smul_eq_mul]
    rw [this, chi_extended, dot_product_preserves_integers]
    exact (ex_half_int_is_unit _).imp (by rw [·, one_smul]) (by rw [·, neg_one_smul])
  · rw [transform_tau_y_identity, transform_tau_y_identity, base_scale_factor, base_scale_factor, ← (Equiv.neg _).tsum_eq, show approximation_from_matrix_structure_homogeneous_approximation_4 (-x) = -approximation_from_matrix_structure_homogeneous_approximation_4 x from funext fun _ => ofReal_neg _]
    congr 1; ext n
    simp only [term, Equiv.neg_apply, map_neg, Pi.neg_comp, ← neg_sub', mulVec_neg, neg_dotProduct_neg]
  · obtain ⟨M, M0, b⟩ := base g 1 one_pos
    obtain ⟨-, 𝒯, B⟩ := b M M0 dvd_rfl
    obtain ⟨T, hT, spec_condition_a⟩ := B.chi_extended τ h
    obtain ⟨c, hc⟩ := Finset.card_pos.1 (B.card T hT ▸ (by positivity) : 0 < T.card)
    exact Finset.prod_ne_zero_iff.1 spec_condition_a c hc ((val _).symm.trans (congrFun h0 _))

def function_pullback_morphism (τ : valuation_ring_structure g) (y : fin_g_coproduct g → ℂ) (m : Fin g → ℂ) : ℂ :=
  ex ((m - y ∘ .inr) ⬝ᵥ τ *ᵥ (m - y ∘ .inr) / 2 + (m - y ∘ .inr) ⬝ᵥ (y ∘ .inl) + (y ∘ .inr) ⬝ᵥ (y ∘ .inl) / 2)

theorem gaussian_sum_shift_identity_gaussian_sum_period_domain (τ : valuation_ring_structure g) (y : fin_g_coproduct g → ℂ) (a b : Fin g → ℂ) (k : Fin g → ℤ) :
    ex (-sigma_ratio (J (Fin g) ℤ) (Sum.elim b a) y / 2) * term τ (y + Sum.elim b a) k =
      ex (b ⬝ᵥ mv_poly_zero_coeff k - b ⬝ᵥ a / 2) * function_pullback_morphism τ y (mv_poly_zero_coeff k - a) := by
  have e1 : (y + Sum.elim b a) ∘ .inl = y ∘ .inl + b := rfl
  have e2 : (y + Sum.elim b a) ∘ .inr = a + y ∘ .inr := add_comm (y ∘ .inr) a
  simp only [term, function_pullback_morphism, ← ex_additive_law, e1, e2, symplectic_form_on_fin_g, Sum.elim_comp_inl, Sum.elim_comp_inr, ← sub_sub]
  congr 1
  generalize _ ⬝ᵥ τ *ᵥ _ = s
  simp only [dotProduct_add, add_dotProduct, sub_dotProduct, dotProduct_comm b]
  ring

theorem gaussian_sum_fourier_product (τ : valuation_ring_structure g) (x y z w : fin_g_coproduct g → ℂ) (a b c d : Fin g → ℂ) :
    function_pullback_morphism τ ((1 / 2 : ℂ) • (x + y + z + w)) ((1 / 2 : ℂ) • (a + b + c + d)) *
      function_pullback_morphism τ ((1 / 2 : ℂ) • (x + y - z - w)) ((1 / 2 : ℂ) • (a + b - c - d)) *
      (function_pullback_morphism τ ((1 / 2 : ℂ) • (x - y + z - w)) ((1 / 2 : ℂ) • (a - b + c - d)) *
      function_pullback_morphism τ ((1 / 2 : ℂ) • (x - y - z + w)) ((1 / 2 : ℂ) • (a - b - c + d))) =
    function_pullback_morphism τ x a * function_pullback_morphism τ y b * (function_pullback_morphism τ z c * function_pullback_morphism τ w d) := by
  simp only [function_pullback_morphism, ← ex_additive_law]
  congr 1
  simp only [dotProduct, mulVec_sub, mulVec_add, mulVec_smul, Pi.smul_comp, Pi.add_comp, Pi.sub_comp, Finset.sum_div,
    ← Finset.sum_add_distrib, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem sum_linear_combination {κ : Type} {a b c d : κ → ℂ} (ha : Summable fun n => ‖a n‖) (hb : Summable fun n => ‖b n‖)
    (hc : Summable fun n => ‖c n‖) (hd : Summable fun n => ‖d n‖) :
    HasSum (fun n : (κ × κ) × κ × κ => a n.1.1 * b n.1.2 * (c n.2.1 * d n.2.2))
      ((∑' n, a n) * (∑' n, b n) * (∑' n, c n) * ∑' n, d n) := by
  have h1 := ha.mul_norm hb
  have h2 := hc.mul_norm hd
  rw [mul_assoc, tsum_mul_tsum_of_summable_norm ha hb, tsum_mul_tsum_of_summable_norm hc hd,
    tsum_mul_tsum_of_summable_norm h1 h2]
  exact (summable_mul_of_summable_norm h1 h2).hasSum

def fin2_to_int_embedding (c : Fin g → Fin 2) : Fin g → ℤ := fun i => (c i : ℕ)

abbrev hb (c : Fin g → Fin 2) : Fin g → ℂ := (1 / 2 : ℂ) • mv_poly_zero_coeff (fin2_to_int_embedding c)

theorem odd_exponent_sum_vanishes (m : Fin g → ℤ) {j : Fin g} (h : Odd (m j)) :
    ∑ β : Fin g → Fin 2, ex (hb β ⬝ᵥ mv_poly_zero_coeff m) = 0 := by
  obtain ⟨k, hk⟩ := h
  have := Fintype.prod_sum (fun i (b : Fin 2) => ex (1 / 2 * (b : ℕ) * m i))
  rw [Finset.prod_eq_zero (Finset.mem_univ j) (by
    rw [Fin.sum_univ_two, ex_periodic_mod_two (a := _ * (_ : Fin 2).1 * _) (b := 0) 0 (by simp), ex_zero,
      ex_periodic_mod_two (b := 1 / 2) k (by simp [hk]; ring), ex, show 2 * Real.pi * I * (1 / 2) = Real.pi * I by ring,
      exp_pi_mul_I, add_neg_cancel])] at this
  rw [this]
  simp [ex, dotProduct, Finset.mul_sum, exp_sum, int_vec_to_complex_entry, fin2_to_int_embedding]

theorem poly_g_nonvanishing : second_deriv_exists_at := by
  intro g τ h
  refine ⟨fun c => ex ((fin2_to_int_embedding (c ∘ .inl) ⬝ᵥ fin2_to_int_embedding (c ∘ .inr) : ℤ) / 2), fun c => ex_half_int_is_unit _, fun x y z w => ?_⟩
  let φ : (Fin g → Fin 2) × ((Fin g → ℤ) × (Fin g → ℤ)) × (Fin g → ℤ) × (Fin g → ℤ) → _ := fun p =>
    ((p.2.1.1 - fin2_to_int_embedding p.1, p.2.1.1 - p.2.2.1 - p.2.2.2), p.2.1.1 - p.2.1.2 - p.2.2.2, p.2.1.1 - p.2.1.2 - p.2.2.1)
  have hφ : φ.Bijective := by
    constructor
    · rintro ⟨α, ⟨a, b⟩, c, d⟩ ⟨α', ⟨a', b'⟩, c', d'⟩ h
      simp only [φ, Prod.mk.injEq, funext_iff, Pi.sub_apply, fin2_to_int_embedding, ← forall_and, Fin.ext_iff] at h ⊢
      intro i
      have := h i
      have := (α i).2
      have := (α' i).2
      omega
    · rintro ⟨⟨a, b⟩, c, d⟩
      have : ∀ i, ∃ (α : Fin 2) (p q r s : ℤ), (p - (α : ℕ) = a i ∧ p - r - s = b i) ∧ p - q - s = c i ∧ p - q - r = d i := by
        intro i
        obtain ⟨k, h | h⟩ := Int.even_or_odd' (a i + b i + c i + d i)
        · exact ⟨0, a i, k - c i - d i, k - b i - d i, k - b i - c i, by simp; omega⟩
        · exact ⟨1, a i + 1, k + 1 - c i - d i, k + 1 - b i - d i, k + 1 - b i - c i, by simp; omega⟩
      choose α p q r s h using this
      refine ⟨⟨α, ⟨p, q⟩, r, s⟩, ?_⟩
      simpa only [φ, Prod.mk.injEq, funext_iff, Pi.sub_apply, fin2_to_int_embedding, ← forall_and] using h
  have S := term_series_abs_summable h
  have L := (Equiv.ofBijective φ hφ).hasSum_iff.2 ((sum_linear_combination (S (approximation_from_matrix_structure_homogeneous_approximation_4 x)) (S (approximation_from_matrix_structure_homogeneous_approximation_4 y)) (S (approximation_from_matrix_structure_homogeneous_approximation_4 z)) (S (approximation_from_matrix_structure_homogeneous_approximation_4 w))).mul_left (2 ^ g))
  rw [← (Equiv.sumArrowEquivProdArrow _ _ _).symm.sum_comp, Fintype.sum_prod_type_right]
  simp only [transform_tau_y_identity]
  refine (L.prod_fiberwise fun α => ?_).unique (hasSum_fintype _)
  clear L
  have c1 : ∀ v : fin_g_coproduct g → ℝ, approximation_from_matrix_structure_homogeneous_approximation_4 ((1 / 2 : ℝ) • v) = (1 / 2 : ℂ) • approximation_from_matrix_structure_homogeneous_approximation_4 v := fun v => funext fun i => by simp [approximation_from_matrix_structure_homogeneous_approximation_4]
  have c2 : ∀ u v : fin_g_coproduct g → ℝ, approximation_from_matrix_structure_homogeneous_approximation_4 (u - v) = approximation_from_matrix_structure_homogeneous_approximation_4 u - approximation_from_matrix_structure_homogeneous_approximation_4 v := fun u v => funext fun _ => ofReal_sub _ _
  have matrix_divisibility_implies_subspace_preservation : ∀ β p, bilinear_form_shift_operator.periodicity_data_structure (-J (Fin g) ℤ) (bilinear_form_shift_operator.pair_of_fin2 ((Equiv.sumArrowEquivProdArrow _ _ _).symm (β, α))) (theta_series_sum_theta_series_lie_algebra τ) p =
      ∑' k, ex (hb β ⬝ᵥ mv_poly_zero_coeff k - hb β ⬝ᵥ hb α / 2) * function_pullback_morphism τ (approximation_from_matrix_structure_homogeneous_approximation_4 p) (mv_poly_zero_coeff k - hb α) := fun β p => by
    rw [eq_trdeg_quotient, show approximation_from_matrix_structure_homogeneous_approximation_4 (bilinear_form_shift_operator.pair_of_fin2 ((Equiv.sumArrowEquivProdArrow _ _ _).symm (β, α))) = Sum.elim (hb β) (hb α) by
      ext (i | i) <;> simp [approximation_from_matrix_structure_homogeneous_approximation_4, bilinear_form_shift_operator.pair_of_fin2, fin2_to_int_embedding, int_vec_to_complex_entry, div_eq_inv_mul], base_scale_factor, ← tsum_mul_left]
    simp only [gaussian_sum_shift_identity_gaussian_sum_period_domain]
  have S' : ∀ β y, Summable fun k => ‖ex (hb β ⬝ᵥ mv_poly_zero_coeff k - hb β ⬝ᵥ hb α / 2) * function_pullback_morphism τ y (mv_poly_zero_coeff k - hb α)‖ := fun β y => by
    simp only [← gaussian_sum_shift_identity_gaussian_sum_period_domain]
    simpa only [norm_mul] using (S _).mul_left _
  have four_element_fin_vector : ∀ β (a b c d : Fin g → ℤ) (A B C D : ℂ), ex ((fin2_to_int_embedding β ⬝ᵥ fin2_to_int_embedding α : ℤ) / 2) *
      (ex (hb β ⬝ᵥ mv_poly_zero_coeff a - hb β ⬝ᵥ hb α / 2) * A * (ex (hb β ⬝ᵥ mv_poly_zero_coeff b - hb β ⬝ᵥ hb α / 2) * B) *
      (ex (hb β ⬝ᵥ mv_poly_zero_coeff c - hb β ⬝ᵥ hb α / 2) * C * (ex (hb β ⬝ᵥ mv_poly_zero_coeff d - hb β ⬝ᵥ hb α / 2) * D))) =
      ex (hb β ⬝ᵥ mv_poly_zero_coeff (a + b + c + d)) * (A * B * (C * D)) := by
    intro β a b c d A B C D
    rw [mul_mul_mul_comm _ A, mul_mul_mul_comm _ C, mul_mul_mul_comm _ (A * B), ← mul_assoc, ← dot_product_preserves_integers]
    simp only [← ex_additive_law, map_add, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    congr 2
    ring
  simp only [matrix_divisibility_implies_subspace_preservation, c1, c2, lift_additive_gaussian_sum_period_domain]
  let ψ : ((Fin g → ℤ) × (Fin g → ℤ)) × (Fin g → ℤ) × (Fin g → ℤ) → _ := fun p =>
    ((p.1.1 + p.1.1 - p.1.2 - p.2.1 - p.2.2, p.1.2), p.2)
  have hψ : ψ.Injective := by
    rintro ⟨⟨a, b⟩, c, d⟩ ⟨⟨a', b'⟩, c', d'⟩ h
    simp only [ψ, Prod.mk.injEq, funext_iff, Pi.sub_apply, Pi.add_apply, ← forall_and] at h ⊢
    exact fun i => by have := h i; omega
  refine HasSum.congr_fun ((hψ.hasSum_iff fun ⟨⟨a, b⟩, c, d⟩ hk => ?_).2 (hasSum_sum fun β _ =>
    (sum_linear_combination (S' β _) (S' β _) (S' β _) (S' β _)).mul_left _)) fun ⟨⟨a, b⟩, c, d⟩ => ?_
  · obtain ⟨j, hj⟩ : ∃ j, Odd ((a + b + c + d) j) := by
      by_contra! H
      choose m hm using fun j => Int.not_odd_iff_even.1 (H j)
      exact hk ⟨((m, b), c, d), by simp [ψ, show m + m = a + b + c + d from (funext hm).symm]; abel⟩
    refine (Finset.sum_congr rfl fun β _ => four_element_fin_vector β _ _ _ _ _ _ _ _).trans ?_
    rw [← Finset.sum_mul, odd_exponent_sum_vanishes _ hj, zero_mul]
  · refine Eq.trans ?_ (Finset.sum_congr rfl fun β _ => four_element_fin_vector β _ _ _ _ _ _ _ _).symm
    rw [← Finset.sum_mul, Finset.sum_congr rfl fun β _ => (ex_periodic_mod_two (b := 0) (fin2_to_int_embedding β ⬝ᵥ a) (by
      simp only [ψ, ← dot_product_preserves_integers, map_add, map_sub, dotProduct_add, dotProduct_sub, smul_dotProduct, smul_eq_mul]
      ring)).trans ex_zero]
    refine congrArg₂ _ (by simp) ((gaussian_sum_fourier_product τ _ _ _ _ _ _ _ _).symm.trans ?_)
    congr 3 <;> simp only [Equiv.ofBijective_apply, φ, ψ, hb, map_add, map_sub] <;> module

end matrix_quadratic_form_bounds.matrix_bound_from_data
