import Proofs.lie_ideal_theta_series
import Proofs.theta_series_torus

set_option autoImplicit false
noncomputable section
namespace matrix_quadratic_form_bounds.gaussian_sum_period_domain
open Matrix Complex matrix_quadratic_form_bounds.torus_fourier_theta_series
variable {g : ℕ}

theorem eq_complex_dot (τ : triplet_structure g) (y : fin_g_coproduct g → ℝ) : theta_series_sum_theta_series_lie_algebra τ y = base_scale_factor τ (construct_H_from_e y) := by
  unfold theta_series_sum_theta_series_lie_algebra base_scale_factor term
  congr 1; ext n; congr 1
  simp [dotProduct, mulVec, int_vec_to_complex_entry, construct_H_from_e, sub_eq_add_neg, neg_div]

theorem bilinear_form_negation_identity_gaussian_sum_period_domain (x y : fin_g_coproduct g → ℝ) : (bilinear_form_shift_operator.alternating_bilinear_form_siegel_parabolic_covering (-J (Fin g) ℤ) x y : ℂ) = -alternating_bilinear_form_siegel_parabolic_covering (J (Fin g) ℤ) (construct_H_from_e x) (construct_H_from_e y) := by
  simp [bilinear_form_shift_operator.alternating_bilinear_form_siegel_parabolic_covering, alternating_bilinear_form_siegel_parabolic_covering, dotProduct, mulVec, int_matrix_to_complex_entry, construct_H_from_e, -Fintype.sum_sum_type]

theorem lift_additive_gaussian_sum_period_domain (x y : fin_g_coproduct g → ℝ) : construct_H_from_e (x + y) = construct_H_from_e x + construct_H_from_e y := funext fun _ => ofReal_add _ _

theorem trace_via_single_entries (τ : triplet_structure g) (q p : fin_g_coproduct g → ℝ) : bilinear_form_shift_operator.structure_morphism_data (-J (Fin g) ℤ) q (theta_series_sum_theta_series_lie_algebra τ) p =
    ex (-alternating_bilinear_form_siegel_parabolic_covering (J (Fin g) ℤ) (construct_H_from_e q) (construct_H_from_e p) / 2) * base_scale_factor τ (construct_H_from_e p + construct_H_from_e q) := by
  rw [bilinear_form_shift_operator.structure_morphism_data, eq_complex_dot, lift_additive_gaussian_sum_period_domain, ← bilinear_form_negation_identity_gaussian_sum_period_domain, bilinear_form_shift_operator.exp_decay_factor, ex, ofReal_div, ofReal_ofNat]

theorem D1_lt_d (l1 : inverse_sq_list) : D_one_le_D := by
  refine fun g τ h => ⟨?_, fun q w => ?_⟩
  · rw [funext (eq_complex_dot τ)]
    exact (theta_function_analytic h).1.comp (by unfold construct_H_from_e; fun_prop)
  have sq : ∀ v, real_cast_bound_at_level (cast_to_complex τ) *ᵥ real_cast_bound_at_level (cast_to_complex τ) *ᵥ v = -v := fun v => by
    rw [mulVec_mulVec, ← map_mul, ((l1 g).1 τ h).1, map_neg, map_one, neg_mulVec, one_mulVec]
  have e1 : (bilinear_form_shift_operator.norm_sq_of_bounded_degree (-J (Fin g) ℤ) (-cast_to_complex τ) w : ℂ) = alternating_bilinear_form_siegel_parabolic_covering (J (Fin g) ℤ) (real_cast_bound_at_level (cast_to_complex τ) *ᵥ construct_H_from_e w) (construct_H_from_e w) := by
    rw [bilinear_form_shift_operator.norm_sq_of_bounded_degree, bilinear_form_negation_identity_gaussian_sum_period_domain, ← real_matrix_vec_mul_compat_complex, map_neg, neg_mulVec, ← neg_one_smul ℂ, ← neg_one_smul ℂ (_ *ᵥ _), sesquilinear_form_smul_left_torus_fourier_theta_series]
    simp
  have e2 : ∀ t : ℂ, construct_H_from_e (bilinear_form_shift_operator.cons_bit (-cast_to_complex τ) t w) = t • ((1 / 2 : ℂ) • construct_H_from_e w + (I / 2) • real_cast_bound_at_level (cast_to_complex τ) *ᵥ construct_H_from_e w) +
      (starRingEnd ℂ t) • ((1 / 2 : ℂ) • construct_H_from_e w + (-I / 2) • real_cast_bound_at_level (cast_to_complex τ) *ᵥ construct_H_from_e w) := fun t => by
    rw [real_matrix_vec_mul_compat_complex, bilinear_form_shift_operator.cons_bit, neg_mulVec]
    ext i
    apply Complex.ext <;> simp [construct_H_from_e] <;> ring
  have g_inverse_lipschitz : ∀ s : ℂ, torus_fourier_theta_series.stabilizer_of_coloring (J (Fin g) ℤ) (base_scale_factor τ) (s • ((1 / 2 : ℂ) • construct_H_from_e w + (-I / 2) • real_cast_bound_at_level (cast_to_complex τ) *ᵥ construct_H_from_e w)) := by
    intro s
    obtain ⟨v, boolean_component_weight⟩ := (eigenvalue_from_conjugated_diagonal l1 h (s • ((1 / 2 : ℂ) • construct_H_from_e w + (-I / 2) • real_cast_bound_at_level (cast_to_complex τ) *ᵥ construct_H_from_e w))).1 (by
      simp only [mulVec_smul, mulVec_add, sq]
      match_scalars
      · linear_combination s / 2 * I_mul_I
      · ring)
    exact boolean_component_weight ▸ theta_poisson_summation_torus_fourier_theta_series h.1 v
  generalize real_cast_bound_at_level (cast_to_complex τ) *ᵥ construct_H_from_e w = v at e1 e2 g_inverse_lipschitz
  convert (show Differentiable ℂ fun t : ℂ => ex (t * (-alternating_bilinear_form_siegel_parabolic_covering (J (Fin g) ℤ) (construct_H_from_e q) ((1 / 2 : ℂ) • construct_H_from_e w + (I / 2) • v) / 2))
    by fun_prop).mul ((theta_function_analytic h).2 (construct_H_from_e q) ((1 / 2 : ℂ) • construct_H_from_e w + (I / 2) • v)) using 2
  rename_i t
  rw [trace_via_single_entries, e2, add_comm _ (construct_H_from_e q), ← add_assoc, g_inverse_lipschitz, ← mul_assoc, mul_right_comm, Pi.mul_apply, ex, ex, ex, ← exp_add,
    ← exp_add]
  congr 2
  push_cast
  simp only [sesquilinear_form_add_left_torus_fourier_theta_series, sesquilinear_form_add_right_torus_fourier_theta_series, sesquilinear_form_smul_left_torus_fourier_theta_series, sesquilinear_form_smul_right, e1, ← mul_conj']
  have a := wittrig_evaluation_condition_instance.special_perm_commutes_with_product v v
  have b := wittrig_evaluation_condition_instance.special_perm_commutes_with_product (construct_H_from_e w) (construct_H_from_e w)
  have c := wittrig_evaluation_condition_instance.special_perm_commutes_with_product v (construct_H_from_e w)
  linear_combination -(Real.pi * t * starRingEnd ℂ t) * (I / 8 * b - I ^ 3 / 8 * a + I ^ 2 / 4 * c -
    alternating_bilinear_form_siegel_parabolic_covering (J (Fin g) ℤ) v (construct_H_from_e w) / 2 * I_mul_I) - Real.pi * I * starRingEnd ℂ t / 2 *
    (wittrig_evaluation_condition_instance.special_perm_commutes_with_product (construct_H_from_e q) (construct_H_from_e w) - I * wittrig_evaluation_condition_instance.special_perm_commutes_with_product (construct_H_from_e q) v)

theorem ex_half_int_is_unit (n : ℤ) : ex (n / 2) = 1 ∨ ex (n / 2) = -1 :=
  mul_self_eq_one_iff.1 (by rw [← exp_addition_formula, add_halves, exp_int_one])

theorem period_domain_gaussian_sum_triple_product (l1 : inverse_sq_list) (base : divisibility_base_property) (d1 : D_one_le_D) : standard_and_rational_evaluation := by
  refine fun g => ⟨⟨by simp [J_squared], ?_⟩, fun τ h => ?_⟩
  · rintro (i | i) (j | j) <;> simp [J, one_apply] <;> split_ifs <;> simp
  have val : ∀ y : fin_g_coproduct g → ℚ, theta_series_sum_theta_series_lie_algebra τ (fun i => (y i : ℝ)) = coefficient_true_branch τ y := fun y => by simp [theta_series_sum_theta_series_lie_algebra, coefficient_true_branch]
  obtain ⟨sq, sp, p, -⟩ := (l1 g).1 τ h
  have e : ∀ x y, bilinear_form_shift_operator.alternating_bilinear_form_siegel_parabolic_covering (-J (Fin g) ℤ) ((-cast_to_complex τ) *ᵥ x) y = x ⬝ᵥ neg_j_times_tau τ *ᵥ y := fun x y => by
    rw [neg_j_times_tau, ← eq_neg_of_add_eq_zero_left sp, ← mulVec_mulVec, dotProduct_mulVec x, vecMul_transpose, bilinear_form_shift_operator.alternating_bilinear_form_siegel_parabolic_covering,
      show (-J (Fin g) ℤ).map (Int.cast : ℤ → ℝ) = over_morphism_component_properties (-J (Fin g) ℤ) from rfl, map_neg, scalar_extension_of_symplectic_form, neg_mulVec, neg_mulVec,
      neg_dotProduct_neg]
  refine ⟨⟨⟨by simp, isUnit_det_of_left_inverse (B := J _ ℤ) (by simp [J_squared]), by simpa using sq, fun x y => ?_,
    fun x hx => (p.dotProduct_mulVec_pos hx).trans_eq (e x x).symm⟩, d1 g τ h, fun a => ?_, fun x => ?_, fun h0 => ?_⟩, val⟩
  · rw [e, e, dotProduct_mulVec, ← mulVec_transpose, show (neg_j_times_tau τ)ᵀ = neg_j_times_tau τ from p.1, dotProduct_comm]
  · have : bilinear_form_shift_operator.structure_morphism_data (-J (Fin g) ℤ) (bilinear_form_shift_operator.evaluate_over_D a) (theta_series_sum_theta_series_lie_algebra τ) = Z_F_family a • theta_series_sum_theta_series_lie_algebra τ := funext fun p => by
      rw [trace_via_single_entries, show construct_H_from_e (bilinear_form_shift_operator.evaluate_over_D a) = cast_vec_int_to_rat a from funext fun i => ofReal_intCast _, theta_shift_formula_torus_fourier_theta_series, ← mul_assoc,
        mul_left_comm, ← exp_addition_formula, neg_div, neg_add_cancel, complex_exponential_at_zero_equals_one, mul_one, Pi.smul_apply, eq_complex_dot, smul_eq_mul]
    rw [this, Z_F_family, dot_product_preserves_integers]
    exact (ex_half_int_is_unit _).imp (by rw [·, one_smul]) (by rw [·, neg_one_smul])
  · rw [eq_complex_dot, eq_complex_dot, base_scale_factor, base_scale_factor, ← (Equiv.neg _).tsum_eq, show construct_H_from_e (-x) = -construct_H_from_e x from funext fun _ => ofReal_neg _]
    congr 1; ext n
    simp only [term, Equiv.neg_apply, map_neg, Pi.neg_comp, ← neg_sub', mulVec_neg, neg_dotProduct_neg]
  · obtain ⟨M, M0, b⟩ := base g 1 one_pos
    obtain ⟨-, 𝒯, B⟩ := b M M0 dvd_rfl
    obtain ⟨T, hT, spec_condition_a⟩ := B.Z_F_family τ h
    obtain ⟨c, hc⟩ := Finset.card_pos.1 (B.card T hT ▸ (by positivity) : 0 < T.card)
    exact Finset.prod_ne_zero_iff.1 spec_condition_a c hc ((val _).symm.trans (congrFun h0 _))

def witt_vector_twist (τ : triplet_structure g) (y : fin_g_coproduct g → ℂ) (m : Fin g → ℂ) : ℂ :=
  ex ((m - y ∘ .inr) ⬝ᵥ τ *ᵥ (m - y ∘ .inr) / 2 + (m - y ∘ .inr) ⬝ᵥ (y ∘ .inl) + (y ∘ .inr) ⬝ᵥ (y ∘ .inl) / 2)

theorem gaussian_sum_shift_identity_gaussian_sum_period_domain (τ : triplet_structure g) (y : fin_g_coproduct g → ℂ) (a b : Fin g → ℂ) (k : Fin g → ℤ) :
    ex (-alternating_bilinear_form_siegel_parabolic_covering (J (Fin g) ℤ) (Sum.elim b a) y / 2) * term τ (y + Sum.elim b a) k =
      ex (b ⬝ᵥ cast_vec_int_to_rat k - b ⬝ᵥ a / 2) * witt_vector_twist τ y (cast_vec_int_to_rat k - a) := by
  have e1 : (y + Sum.elim b a) ∘ .inl = y ∘ .inl + b := rfl
  have e2 : (y + Sum.elim b a) ∘ .inr = a + y ∘ .inr := add_comm (y ∘ .inr) a
  simp only [term, witt_vector_twist, ← exp_addition_formula, e1, e2, bilin_form_J_negation, Sum.elim_comp_inl, Sum.elim_comp_inr, ← sub_sub]
  congr 1
  generalize _ ⬝ᵥ τ *ᵥ _ = s
  simp only [dotProduct_add, add_dotProduct, sub_dotProduct, dotProduct_comm b]
  ring

theorem gaussian_sum_fourier_product (τ : triplet_structure g) (x y z w : fin_g_coproduct g → ℂ) (a b c d : Fin g → ℂ) :
    witt_vector_twist τ ((1 / 2 : ℂ) • (x + y + z + w)) ((1 / 2 : ℂ) • (a + b + c + d)) *
      witt_vector_twist τ ((1 / 2 : ℂ) • (x + y - z - w)) ((1 / 2 : ℂ) • (a + b - c - d)) *
      (witt_vector_twist τ ((1 / 2 : ℂ) • (x - y + z - w)) ((1 / 2 : ℂ) • (a - b + c - d)) *
      witt_vector_twist τ ((1 / 2 : ℂ) • (x - y - z + w)) ((1 / 2 : ℂ) • (a - b - c + d))) =
    witt_vector_twist τ x a * witt_vector_twist τ y b * (witt_vector_twist τ z c * witt_vector_twist τ w d) := by
  simp only [witt_vector_twist, ← exp_addition_formula]
  congr 1
  simp only [dotProduct, mulVec_sub, mulVec_add, mulVec_smul, Pi.smul_comp, Pi.add_comp, Pi.sub_comp, Finset.sum_div,
    ← Finset.sum_add_distrib, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem has_sum_four_fold_product {κ : Type} {a b c d : κ → ℂ} (ha : Summable fun n => ‖a n‖) (hb : Summable fun n => ‖b n‖)
    (hc : Summable fun n => ‖c n‖) (hd : Summable fun n => ‖d n‖) :
    HasSum (fun n : (κ × κ) × κ × κ => a n.1.1 * b n.1.2 * (c n.2.1 * d n.2.2))
      ((∑' n, a n) * (∑' n, b n) * (∑' n, c n) * ∑' n, d n) := by
  have h1 := ha.mul_norm hb
  have h2 := hc.mul_norm hd
  rw [mul_assoc, tsum_mul_tsum_of_summable_norm ha hb, tsum_mul_tsum_of_summable_norm hc hd,
    tsum_mul_tsum_of_summable_norm h1 h2]
  exact (summable_mul_of_summable_norm h1 h2).hasSum

def fin2_to_int_embedding (c : Fin g → Fin 2) : Fin g → ℤ := fun i => (c i : ℕ)

abbrev hb (c : Fin g → Fin 2) : Fin g → ℂ := (1 / 2 : ℂ) • cast_vec_int_to_rat (fin2_to_int_embedding c)

theorem odd_exponent_sum_vanishes (m : Fin g → ℤ) {j : Fin g} (h : Odd (m j)) :
    ∑ β : Fin g → Fin 2, ex (hb β ⬝ᵥ cast_vec_int_to_rat m) = 0 := by
  obtain ⟨k, hk⟩ := h
  have := Fintype.prod_sum (fun i (b : Fin 2) => ex (1 / 2 * (b : ℕ) * m i))
  rw [Finset.prod_eq_zero (Finset.mem_univ j) (by
    rw [Fin.sum_univ_two, ex_periodic_mod_two (a := _ * (_ : Fin 2).1 * _) (b := 0) 0 (by simp), complex_exponential_at_zero_equals_one,
      ex_periodic_mod_two (b := 1 / 2) k (by simp [hk]; ring), ex, show 2 * Real.pi * I * (1 / 2) = Real.pi * I by ring,
      exp_pi_mul_I, add_neg_cancel])] at this
  rw [this]
  simp [ex, dotProduct, Finset.mul_sum, exp_sum, int_vec_to_complex_entry, fin2_to_int_embedding]

theorem two_pow_d_le_D : poly_g := by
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
  have L := (Equiv.ofBijective φ hφ).hasSum_iff.2 ((has_sum_four_fold_product (S (construct_H_from_e x)) (S (construct_H_from_e y)) (S (construct_H_from_e z)) (S (construct_H_from_e w))).mul_left (2 ^ g))
  rw [← (Equiv.sumArrowEquivProdArrow _ _ _).symm.sum_comp, Fintype.sum_prod_type_right]
  simp only [eq_complex_dot]
  refine (L.prod_fiberwise fun α => ?_).unique (hasSum_fintype _)
  clear L
  have c1 : ∀ v : fin_g_coproduct g → ℝ, construct_H_from_e ((1 / 2 : ℝ) • v) = (1 / 2 : ℂ) • construct_H_from_e v := fun v => funext fun i => by simp [construct_H_from_e]
  have c2 : ∀ u v : fin_g_coproduct g → ℝ, construct_H_from_e (u - v) = construct_H_from_e u - construct_H_from_e v := fun u v => funext fun _ => ofReal_sub _ _
  have abs_le_one_cases : ∀ β p, bilinear_form_shift_operator.structure_morphism_data (-J (Fin g) ℤ) (bilinear_form_shift_operator.unit_factor_two ((Equiv.sumArrowEquivProdArrow _ _ _).symm (β, α))) (theta_series_sum_theta_series_lie_algebra τ) p =
      ∑' k, ex (hb β ⬝ᵥ cast_vec_int_to_rat k - hb β ⬝ᵥ hb α / 2) * witt_vector_twist τ (construct_H_from_e p) (cast_vec_int_to_rat k - hb α) := fun β p => by
    rw [trace_via_single_entries, show construct_H_from_e (bilinear_form_shift_operator.unit_factor_two ((Equiv.sumArrowEquivProdArrow _ _ _).symm (β, α))) = Sum.elim (hb β) (hb α) by
      ext (i | i) <;> simp [construct_H_from_e, bilinear_form_shift_operator.unit_factor_two, fin2_to_int_embedding, int_vec_to_complex_entry, div_eq_inv_mul], base_scale_factor, ← tsum_mul_left]
    simp only [gaussian_sum_shift_identity_gaussian_sum_period_domain]
  have S' : ∀ β y, Summable fun k => ‖ex (hb β ⬝ᵥ cast_vec_int_to_rat k - hb β ⬝ᵥ hb α / 2) * witt_vector_twist τ y (cast_vec_int_to_rat k - hb α)‖ := fun β y => by
    simp only [← gaussian_sum_shift_identity_gaussian_sum_period_domain]
    simpa only [norm_mul] using (S _).mul_left _
  have main_result_step_three : ∀ β (a b c d : Fin g → ℤ) (A B C D : ℂ), ex ((fin2_to_int_embedding β ⬝ᵥ fin2_to_int_embedding α : ℤ) / 2) *
      (ex (hb β ⬝ᵥ cast_vec_int_to_rat a - hb β ⬝ᵥ hb α / 2) * A * (ex (hb β ⬝ᵥ cast_vec_int_to_rat b - hb β ⬝ᵥ hb α / 2) * B) *
      (ex (hb β ⬝ᵥ cast_vec_int_to_rat c - hb β ⬝ᵥ hb α / 2) * C * (ex (hb β ⬝ᵥ cast_vec_int_to_rat d - hb β ⬝ᵥ hb α / 2) * D))) =
      ex (hb β ⬝ᵥ cast_vec_int_to_rat (a + b + c + d)) * (A * B * (C * D)) := by
    intro β a b c d A B C D
    rw [mul_mul_mul_comm _ A, mul_mul_mul_comm _ C, mul_mul_mul_comm _ (A * B), ← mul_assoc, ← dot_product_preserves_integers]
    simp only [← exp_addition_formula, map_add, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    congr 2
    ring
  simp only [abs_le_one_cases, c1, c2, lift_additive_gaussian_sum_period_domain]
  let ψ : ((Fin g → ℤ) × (Fin g → ℤ)) × (Fin g → ℤ) × (Fin g → ℤ) → _ := fun p =>
    ((p.1.1 + p.1.1 - p.1.2 - p.2.1 - p.2.2, p.1.2), p.2)
  have hψ : ψ.Injective := by
    rintro ⟨⟨a, b⟩, c, d⟩ ⟨⟨a', b'⟩, c', d'⟩ h
    simp only [ψ, Prod.mk.injEq, funext_iff, Pi.sub_apply, Pi.add_apply, ← forall_and] at h ⊢
    exact fun i => by have := h i; omega
  refine HasSum.congr_fun ((hψ.hasSum_iff fun ⟨⟨a, b⟩, c, d⟩ hk => ?_).2 (hasSum_sum fun β _ =>
    (has_sum_four_fold_product (S' β _) (S' β _) (S' β _) (S' β _)).mul_left _)) fun ⟨⟨a, b⟩, c, d⟩ => ?_
  · obtain ⟨j, hj⟩ : ∃ j, Odd ((a + b + c + d) j) := by
      by_contra! H
      choose m hm using fun j => Int.not_odd_iff_even.1 (H j)
      exact hk ⟨((m, b), c, d), by simp [ψ, show m + m = a + b + c + d from (funext hm).symm]; abel⟩
    refine (Finset.sum_congr rfl fun β _ => main_result_step_three β _ _ _ _ _ _ _ _).trans ?_
    rw [← Finset.sum_mul, odd_exponent_sum_vanishes _ hj, zero_mul]
  · refine Eq.trans ?_ (Finset.sum_congr rfl fun β _ => main_result_step_three β _ _ _ _ _ _ _ _).symm
    rw [← Finset.sum_mul, Finset.sum_congr rfl fun β _ => (ex_periodic_mod_two (b := 0) (fin2_to_int_embedding β ⬝ᵥ a) (by
      simp only [ψ, ← dot_product_preserves_integers, map_add, map_sub, dotProduct_add, dotProduct_sub, smul_dotProduct, smul_eq_mul]
      ring)).trans complex_exponential_at_zero_equals_one]
    refine congrArg₂ _ (by simp) ((gaussian_sum_fourier_product τ _ _ _ _ _ _ _ _).symm.trans ?_)
    congr 3 <;> simp only [Equiv.ofBijective_apply, φ, ψ, hb, map_add, map_sub] <;> module

end matrix_quadratic_form_bounds.gaussian_sum_period_domain
