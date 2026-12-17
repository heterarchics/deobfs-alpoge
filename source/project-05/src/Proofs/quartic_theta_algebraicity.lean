import Proofs.theta_series_derivative

section

open multivariate_polynomial_homogeneous.gaussian_sum_identities
namespace matrix_quadratic_forms

open Matrix

theorem algebraic_from_quartic_relation_matrix_quadratic_forms_3 {ι α : Type} [Finite ι] [Fintype α] {y : ι → ℂ}
    (h : ∀ i, ∃ (c : α → ℂ) (r : α → ι), (∀ a, IsAlgebraic ℚ (c a)) ∧ y i ^ 4 = ∑ a,
      c a * y (r a)) (i : ι) :
    IsAlgebraic ℚ (y i) := by
  by_contra hi
  obtain ⟨W, hW, hy⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn
    (R := (integralClosure ℚ ℂ).toSubring) (x := y i) fun h => hi (IsIntegral.isAlgebraic h)
  have := Nonempty.intro i
  obtain ⟨j, hj⟩ := Finite.exists_max fun j => W.valuation (y j)
  have lt : 1 < W.valuation (y j) := (not_le.1 (mt (W.valuation_le_one_iff _).1 hy)).trans_le (hj i)
  obtain ⟨c, r, hc, e⟩ := h j
  have le : W.valuation (y j ^ 4) ≤ W.valuation (y j) := by
    rw [e]
    refine Valuation.map_sum_le _ fun a _ => ?_
    rw [map_mul]
    exact (mul_le_of_le_one_left' ((W.valuation_le_one_iff _).2 (hW (hc a).isIntegral))).trans
      (hj _)
  rw [map_pow] at le
  exact le.not_gt (by simpa using pow_lt_pow_right₀ lt (show 1 < 4 by norm_num))

variable {ν : Type} [Fintype ν] [DecidableEq ν] {Ω : Matrix ν ν ℂ}

theorem quartic_coefficient_identity (h : valid_kahler_potential Ω) : ∃ c : pair_of_fin_functions ν 2 → ℂ,
    (∀ x, Fintype.card (pair_of_fin_functions ν 2) * gauss_sum_shifted Ω ((1 / 2 : ℝ) • x) ^ 4 = ∑ b,
      c b * lift_to_away_den 2 Ω x b) ∧
      ∀ b, c b * gauss_sum_shifted Ω (scale_lattice_point b) = ∑ d : pair_of_fin_functions ν 2,
        complex_exponential_factor (-2 * symplectic_form_gaussian_sum_identities (scale_lattice_point b) (cast_integer_to_real_pair (pair_nat_to_int_cast d))) *
          (complex_exponential_factor ((pair_nat_to_int_cast d).1 ⬝ᵥ (pair_nat_to_int_cast d).2 : ℤ) * gauss_sum_shifted Ω
          (scale_lattice_point d) ^ 4) := by
  have gaussians_is_gaussian : oscillatory_integrand_class Ω 1 fun x => gauss_sum_shifted Ω ((1 / 2 : ℝ) • x) ^ 4 := by
    simpa only [add_zero, pow_succ, pow_zero, one_mul] using theta_four_product_integral_identity h (a := 0)
      (b := 0) (c := 0) (d := 0) (by simp)
  choose c hc using twisted_sum_is_scalar_times_transformed (m := 2) h even_two gaussians_is_gaussian fun l => funext fun x => by
    rw [gauss_kernel_twist, smul_add, smul_smul, Nat.cast_ofNat, one_div_mul_cancel two_ne_zero,
      one_smul, theta_shift_transformation_gaussian_sum_identities h, ← integer_power_neg_one,
      ← is_additive_to_multiplicative, mul_pow, ← mul_assoc, ← zpow_natCast (complex_exponential_factor _), ← exp_int_mul_2, ← is_additive_to_multiplicative,
      periodic_mod_two (t := 0) (2 * (l.1 ⬝ᵥ l.2)), complex_exp_zero, one_mul]
    rw [bilinear_smul_left, bilinear_smul_right]
    push_cast
    ring
  refine ⟨c, fun x => ?_, fun b => ?_⟩
  · exact (congrFun (sum_twisted_cosets_equals_cardinality (m := 2) (F := fun x => gauss_sum_shifted Ω ((1 / 2 : ℝ) • x) ^ 4))
      x).symm.trans
      ((Finset.sum_apply _ _ _).trans (Finset.sum_congr rfl fun b _ =>
        equals_matrix_quadratic_forms h x b ▸ congrFun (hc b) x))
  · simpa [twisted_sum_over_cosets, twisted_translation_def, gauss_kernel_twist, bilinear_form_zero_right_gaussian_sum_identities, complex_exp_zero,
      canonical_rep_formula] using (congrFun (hc b) 0).symm

theorem algebraicity_of_divided_theta (h : valid_kahler_potential Ω) {κ : ℂ} (infinite_place_coefficient_data : κ ≠ 0) (alg : ∀ d : pair_of_fin_functions ν 2,
    IsAlgebraic ℚ (gauss_sum_shifted Ω (scale_lattice_point d) / κ))
    (odd : ∀ b : pair_of_fin_functions ν 2, gauss_sum_shifted Ω (scale_lattice_point b) = 0 → ∀ x,
      lift_to_away_den 2 Ω (-x) b = -lift_to_away_den 2 Ω x b) {M : ℕ} (M₀ : M ≠ 0) (hM : 2 ∣ M)
    (r : pair_of_fin_functions ν M) : IsAlgebraic ℚ (eval_quadratic_form_on_lattice M Ω r / κ) := by
  obtain ⟨c, hc, hc'⟩ := quartic_coefficient_identity h
  have card : (Fintype.card (pair_of_fin_functions ν 2) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  let c' := fun b => c b * gauss_sum_shifted Ω (scale_lattice_point b) / κ ^ 4 /
    (gauss_sum_shifted Ω (scale_lattice_point b) / κ) / ((2 * Fintype.card (pair_of_fin_functions ν 2) : ℕ) : ℂ)
  have complex_cancel_product_inverse : ∀ b (n : ℤ), IsAlgebraic ℚ (c' b * complex_exponential_factor (1 / M ^ 2) ^ n) := fun b n => by
    refine ((IsAlgebraic.mul ?_ (alg b).inv).mul (isAlgebraic_natCast _).inv).mul ?_
    · rw [hc', Finset.sum_div]
      refine Finset.sum_induction _ _ (fun _ _ => IsAlgebraic.add) isAlgebraic_zero fun d _ => ?_
      rw [mul_div_assoc, mul_div_assoc, ← div_pow]
      exact IsAlgebraic.mul (by
        simpa using algebraicity_of_product (canonical_rep_satisfies_condition b)
          (embedding_satisfies_condition (pair_nat_to_int_cast d)) (-2))
        (IsAlgebraic.mul (by
          simpa using algebraic_over_rationals ((pair_nat_to_int_cast d).1 ⬝ᵥ (pair_nat_to_int_cast d).2 : ℤ))
            ((alg d).pow 4))
    · rw [← exp_int_mul_2]
      simpa using algebraic_over_rationals (n * (1 / M ^ (2 : ℕ)))
  refine algebraic_from_quartic_relation_matrix_quadratic_forms_3 (α := pair_of_fin_functions ν 2 ⊕ pair_of_fin_functions ν 2) (y := fun r =>
    eval_quadratic_form_on_lattice M Ω r / κ) (fun r => ?_) r
  choose n₁ r₁ h₁ using theta_level_divisibility h M₀ hM ((2 : ℤ) • pair_nat_to_int_cast r)
  choose n₂ r₂ h₂ using theta_level_divisibility h M₀ hM ((-2 : ℤ) • pair_nat_to_int_cast r)
  rw [scaled_lattice_vector_matrix_quadratic_forms_3, lattice_map_smul_gaussian_sum_identities, smul_comm, ← canonical_rep_formula] at h₁ h₂
  rw [Int.cast_neg, neg_smul] at h₂
  have e₁ := hc (((2 : ℤ) : ℝ) • scale_lattice_point r)
  have e₂ := hc (-(((2 : ℤ) : ℝ) • scale_lattice_point r))
  rw [smul_neg, theta_neg_eq] at e₂
  rw [smul_smul, show (1 / 2 : ℝ) * (2 : ℤ) = 1 by norm_num, one_smul] at e₁ e₂
  refine ⟨Sum.elim (fun b => c' b * complex_exponential_factor (1 / M ^ 2) ^ n₁ b) fun b =>
    c' b * complex_exponential_factor (1 / M ^ 2) ^ n₂ b, Sum.elim r₁ r₂,
    fun a => a.rec (fun b => complex_cancel_product_inverse b _) fun b => complex_cancel_product_inverse b _, ?_⟩
  have e : (eval_quadratic_form_on_lattice M Ω r / κ) ^ 4 = (Fintype.card (pair_of_fin_functions ν 2) * gauss_sum_shifted Ω
    (scale_lattice_point r) ^ 4 + Fintype.card (pair_of_fin_functions ν 2) * gauss_sum_shifted Ω
    (scale_lattice_point r) ^ 4) /
      (κ ^ 4 * (2 * Fintype.card (pair_of_fin_functions ν 2))) := by
    rw [eval_quadratic_form_on_lattice]
    field_simp
    ring
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  rw [e, congrArg₂ (· + ·) e₁ e₂, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    Finset.sum_div]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases hb : gauss_sum_shifted Ω (scale_lattice_point b) = 0
  · rw [odd b hb]
    simp [c', hb]
  · simp only [c', h₁, h₂]
    push_cast
    field_simp

omit [Fintype ν] in
theorem diagonal_satisfies_condition [Finite ν] {τ : ℂ} (h : 0 < τ.im) :
    valid_kahler_potential (diagonal fun _ : ν => τ) :=
  ⟨isSymm_diagonal _, by
    rw [diagonal_map Complex.zero_im]
    exact posDef_diagonal_iff.2 fun _ => h⟩

theorem theta_factorization_diagonal {τ : ℂ} (h : 0 < τ.im) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ a : phase_space_pair ν, gauss_sum_shifted (diagonal fun _ => τ) a =
    c * ∏ i, gauss_sum_shifted (diagonal fun _ : Unit => τ) (fun _ => a.1 i, fun _ => a.2 i) := by
  have h₁ := diagonal_satisfies_condition (ν := Unit) h
  have h₂ := diagonal_satisfies_condition (ν := ν) h
  let T : ν → phase_space_pair ν →ₗ[ℝ] phase_space_pair Unit := fun i =>
    { toFun a := (fun _ => a.1 i, fun _ => a.2 i)
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  have hs : ∀ a b, ∑ i, symplectic_form_gaussian_sum_identities (T i a) (T i b) = symplectic_form_gaussian_sum_identities a b :=
    fun a b => by simp [T, symplectic_form_gaussian_sum_identities, dotProduct]
  obtain ⟨c, hc⟩ :=
    h₂.theta_one_span_characterization (oscillatory_integrand_class.finset_prod_x h₂ (k := 1) (fun _ => h₁) (fun _ =>
    h₁.theta_analytic_one) T
    (fun i => of fun _ => Pi.single i 1) (fun i a => by
      ext; simp [T, shifted_momentum, embed_real_to_complex_gaussian_sum_identities, mulVec])
    (by simpa using hs)) fun l => funext fun a => by
      have e : ∀ i, T i (cast_integer_to_real_pair l) = cast_integer_to_real_pair (fun _ => l.1 i, fun _ => l.2 i) :=
        fun i => rfl
      simp only [gauss_kernel_twist, map_add, e, theta_shift_transformation_gaussian_sum_identities h₁, ← integer_power_neg_one,
        ← is_additive_to_multiplicative, Finset.prod_mul_distrib, ← complex_exp_sum_eq_prod,
        ← mul_assoc, Pi.smul_apply, smul_eq_mul, ← hs (cast_integer_to_real_pair l)]
      congr 2
      simp [Finset.sum_add_distrib, dotProduct]
  obtain ⟨x, hx⟩ := Function.ne_iff.1 h₁.theta_nonzero_gaussian_sum_identities
  have c₀ : c ≠ 0 :=
    left_ne_zero_of_mul ((congrFun hc (fun _ => x.1 (), fun _ => x.2 ())).symm.trans_ne
    (Finset.prod_ne_zero_iff.2 fun _ _ => hx))
  exact ⟨c⁻¹, inv_ne_zero c₀, fun a => (eq_inv_mul_iff_mul_eq₀ c₀).2 (congrFun hc a).symm⟩

end matrix_quadratic_forms

end

section

open multivariate_polynomial_homogeneous.gaussian_sum_identities
namespace matrix_quadratic_forms

open Matrix Complex Topology

def conjecture_statement_matrix_quadratic_forms_3 : Prop := ∀ g M, M ≠ 0 → 2 ∣ M →
  (∃ (L : Type) (_ : Field L) (_ : NumberField L), Nonempty (height_data_structure_matrix_quadratic_forms g M L)) ∧
    (g ≠ 0 → Set.Infinite
    {u | ∃ (L : Type) (_ : Field L) (_ : NumberField L) (z : height_data_structure_matrix_quadratic_forms g M L), ∃ b b',
      u = z.i (z.y b / z.y b')})

def pair_to_index (s t : Fin 2) : pair_of_fin_functions Unit 2 := (fun _ => s, fun _ => t)

noncomputable def theta_component_matrix_quadratic_forms (s t : Fin 2) (τ : ℂ) : ℂ :=
  gauss_sum_shifted (diagonal fun _ : Unit => τ) (scale_lattice_point (pair_to_index s t))

variable {τ : ℂ}

theorem theta_odd_negation {Ω : Matrix Unit Unit ℂ} (h : valid_kahler_potential Ω) (x : phase_space_pair Unit) :
    lift_to_away_den 2 Ω (-x) (pair_to_index 1 1) = -lift_to_away_den 2 Ω x (pair_to_index 1 1) := by
  have e : x + scale_lattice_point (pair_to_index 1 1) = -(-x + scale_lattice_point (pair_to_index 1 1)) + cast_integer_to_real_pair
    (1, 1) := by ext <;> simp [pair_to_index, scale_lattice_point, cast_integer_to_real_pair] <;> ring
  rw [equals_matrix_quadratic_forms h, equals_matrix_quadratic_forms h, gauss_kernel_twist, gauss_kernel_twist, e,
    theta_shift_transformation_gaussian_sum_identities h, theta_neg_eq, ← integer_power_neg_one, ← is_additive_to_multiplicative, ← mul_assoc,
    ← is_additive_to_multiplicative,
    ← neg_mul, ← neg_one_mul (complex_exponential_factor _), ← zpow_one (-1 : ℂ), ← integer_power_neg_one,
      ← is_additive_to_multiplicative, periodic_mod_two (-1)]
  simp [symplectic_form_gaussian_sum_identities, pair_to_index, scale_lattice_point, cast_integer_to_real_pair, dotProduct]
  ring

theorem theta_component_relations (h : 0 < τ.im) :
    theta_component_matrix_quadratic_forms 1 1 τ = 0 ∧ theta_component_matrix_quadratic_forms 0 0 τ ^ 4 = theta_component_matrix_quadratic_forms 1 0 τ ^ 4 + theta_component_matrix_quadratic_forms 0 1 τ ^ 4 := by
  have h₁ := diagonal_satisfies_condition (ν := Unit) h
  have e : theta_component_matrix_quadratic_forms 1 1 τ = 0 := by
    have := theta_odd_negation h₁ 0
    rw [neg_zero, equals_matrix_quadratic_forms h₁, gauss_kernel_twist, zero_add, CharZero.eq_neg_self_iff,
      mul_eq_zero_iff_left (complex_exp_never_zero _)] at this
    exact this
  obtain ⟨c, -, hc⟩ := quartic_coefficient_identity h₁
  have e₁ := hc (pair_to_index 1 1)
  rw [← ((Equiv.funUnique Unit (Fin 2)).prodCongr (Equiv.funUnique Unit (Fin 2))).symm.sum_comp,
    Fintype.sum_prod_type] at e₁
  change c _ * theta_component_matrix_quadratic_forms 1 1 τ = ∑ s, ∑ t,
    complex_exponential_factor (-2 * symplectic_form_gaussian_sum_identities (scale_lattice_point (pair_to_index 1 1))
    (cast_integer_to_real_pair (pair_nat_to_int_cast (pair_to_index s t)))) *
    (complex_exponential_factor ((pair_nat_to_int_cast (pair_to_index s t)).1 ⬝ᵥ (pair_nat_to_int_cast (pair_to_index s t)).2 : ℤ) * theta_component_matrix_quadratic_forms s t
      τ ^ 4) at e₁
  have p : complex_exponential_factor 1 = -1 := by simpa using integer_power_neg_one 1
  have m : complex_exponential_factor (-1) = -1 := by simpa using integer_power_neg_one (-1)
  simp [e, symplectic_form_gaussian_sum_identities, pair_to_index, scale_lattice_point, cast_integer_to_real_pair, pair_nat_to_int_cast, dotProduct,
    complex_exp_zero, p, m] at e₁
  exact ⟨e, by linear_combination -e₁⟩

private theorem theta_series_expansion_matrix_quadratic_forms_7 (s : Fin 2) : theta_component_matrix_quadratic_forms s 0 τ = ∑' l :
    Unit → ℤ, complex_exponential_factor ((l () + (s : ℕ) / 2) ^ 2 * τ) := by
  rw [theta_component_matrix_quadratic_forms, ← theta_none_identity (isSymm_diagonal _), gaussian_sum_kernel]
  refine tsum_congr fun l => ?_
  rw [Option.elim, one_mul]
  congr 1
  simp [pair_to_index, scale_lattice_point, embed_real_to_complex_gaussian_sum_identities, dotProduct, mulVec]
  ring

private theorem theta_quasi_periodicity_matrix_quadratic_forms_3 (s : Fin 2) :
    theta_component_matrix_quadratic_forms s 0 (τ + 2) = complex_exponential_factor ((s : ℕ) ^ 2 / 2) * theta_component_matrix_quadratic_forms s 0 τ := by
  rw [theta_series_expansion_matrix_quadratic_forms_7, theta_series_expansion_matrix_quadratic_forms_7, ← tsum_mul_left]
  refine tsum_congr fun l => ?_
  rw [← is_additive_to_multiplicative]
  exact periodic_mod_two (l () ^ 2 + l () * (s : ℕ)) (by push_cast; ring)

private theorem eisenstein_series_nonvanishing_at_i (s : Fin 2) : theta_component_matrix_quadratic_forms s 0 I ≠ 0 := by
  have h := summable_single_term_times_term (diagonal_satisfies_condition (ν := Unit) (τ := I) (by
    simp)).2 (scale_lattice_point (pair_to_index s 0)) none
  simp only [Option.elim, one_mul, term_norm_formula] at h
  refine ne_of_eq_of_ne ?_ (ofReal_ne_zero.2 (h.tsum_pos (fun _ =>
    (Real.exp_pos _).le) 0 (Real.exp_pos _)).ne')
  rw [theta_series_expansion_matrix_quadratic_forms_7, ofReal_tsum]
  refine tsum_congr fun l => ?_
  rw [complex_exponential_factor, ofReal_exp]
  congr 1
  simp [pair_to_index, scale_lattice_point, dotProduct, mulVec]
  linear_combination Real.pi * (l () + (s : ℕ) / 2) ^ 2 * I_sq

private theorem eisenstein_series_analytic_on_upper_half_plane (s t : Fin 2) :
    AnalyticOnNhd ℂ (theta_component_matrix_quadratic_forms s t) {τ | 0 < τ.im} := by
  have := theta_analytic_on (W := fun τ : ℂ => diagonal fun _ : Unit =>
    τ) (isOpen_lt continuous_const continuous_im)
    (fun _ _ => differentiableOn_id) (fun _ h =>
      (diagonal_satisfies_condition h).2) (scale_lattice_point (pair_to_index s t)) none
  simp only [theta_none_identity (isSymm_diagonal _)] at this
  exact this

theorem eisenstein_ratio_image_is_nhds :
    (fun τ => theta_component_matrix_quadratic_forms 1 0 τ / theta_component_matrix_quadratic_forms 0 0 τ) '' {τ | 0 < τ.im} ∈ 𝓝 (theta_component_matrix_quadratic_forms 1 0 I / theta_component_matrix_quadratic_forms 0 0 I) := by
  have m : I ∈ {τ : ℂ | 0 < τ.im} := by simp
  have a := eisenstein_series_analytic_on_upper_half_plane
  have n := eisenstein_series_nonvanishing_at_i
  refine ((a 1 0 I m).fun_div (a 0 0 I m)
    (n 0)).eventually_constant_or_nhds_le_map_nhds.resolve_left (fun e => ?_)
    (Filter.image_mem_map ((isOpen_lt continuous_const continuous_im).mem_nhds m))
  have e₁ := (a 1 0).eqOn_of_preconnected_of_eventuallyEq
    ((analyticOnNhd_const (v := theta_component_matrix_quadratic_forms 1 0 I / theta_component_matrix_quadratic_forms 0 0 I)).mul (a 0 0))
      (convex_halfSpace_im_gt 0).isPreconnected m
    (by
      filter_upwards [e, (a 0 0 I m).continuousAt.eventually_ne (n 0)] with τ h h₀
      rw [← h, div_mul_cancel₀ _ h₀]) (show I + 2 ∈ _ by simp)
  simp only [theta_quasi_periodicity_matrix_quadratic_forms_3] at e₁
  obtain ⟨k, hk⟩ := unit_character_implies_integer (r := 1 / 4) (mul_right_cancel₀ (n 1) (by
    convert e₁ using 1
    · norm_num
    · simp [complex_exp_zero, n 0]))
  have : (1 : ℝ) = 4 * k := by linarith
  have : (1 : ℤ) = 4 * k := by exact_mod_cast this
  omega

theorem algebraic_numbers_dense_in_complex : Dense {u : ℂ | IsAlgebraic ℚ u} := by
  have i : IsAlgebraic ℚ I := .of_pow two_pos (I_sq ▸ isAlgebraic_one.neg)
  refine (equivRealProdCLM.symm.surjective.denseRange.comp
    ((Rat.denseRange_cast (𝕜 := ℝ)).prodMap Rat.denseRange_cast)
      equivRealProdCLM.symm.continuous).mono ?_
  rintro _ ⟨⟨a, b⟩, rfl⟩
  simpa [equivRealProdCLM_symm_apply] using (isAlgebraic_ratCast ℚ a).add
    ((isAlgebraic_ratCast ℚ b).mul i)

theorem existence_of_number_field_element_with_given_omega (h : 0 < τ.im) (alg : IsAlgebraic ℚ (theta_component_matrix_quadratic_forms 1 0 τ / theta_component_matrix_quadratic_forms 0 0 τ))
    (ne : (theta_component_matrix_quadratic_forms 1 0 τ / theta_component_matrix_quadratic_forms 0 0 τ) ^ 5 ≠ theta_component_matrix_quadratic_forms 1 0 τ / theta_component_matrix_quadratic_forms 0 0 τ) (g : ℕ) {M : ℕ}
      (M₀ : M ≠ 0) (hM : 2 ∣ M) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (z : height_data_structure_matrix_quadratic_forms g M L), z.Ω = diagonal fun _ =>
      τ := by
  have h₁ := diagonal_satisfies_condition (ν := Unit) h
  obtain ⟨e₁, e₂⟩ := theta_component_relations h
  obtain ⟨n₁, n₀⟩ : theta_component_matrix_quadratic_forms 1 0 τ ≠ 0 ∧ theta_component_matrix_quadratic_forms 0 0 τ ≠ 0 :=
    div_ne_zero_iff.1 fun e => ne (by simp [e])
  have e₃ : (theta_component_matrix_quadratic_forms 0 1 τ / theta_component_matrix_quadratic_forms 0 0 τ) ^ 4 = 1 - (theta_component_matrix_quadratic_forms 1 0 τ / theta_component_matrix_quadratic_forms 0 0 τ) ^ 4 := by
    field_simp
    linear_combination -e₂
  have all : ∀ s t, IsAlgebraic ℚ (theta_component_matrix_quadratic_forms s t τ / theta_component_matrix_quadratic_forms 0 0 τ) ∧
    (theta_component_matrix_quadratic_forms s t τ = 0 → pair_to_index s t = pair_to_index 1 1) := by
    simp only [Fin.forall_fin_two]
    exact ⟨⟨⟨div_self n₀ ▸ isAlgebraic_one, (absurd · n₀)⟩,
      .of_pow (n := 4) (by norm_num) (e₃ ▸ isAlgebraic_one.sub (alg.pow 4)), fun e => (ne (by
        rw [e] at e₃
        linear_combination theta_component_matrix_quadratic_forms 1 0 τ / theta_component_matrix_quadratic_forms 0 0 τ * e₃)).elim⟩,
      ⟨alg, (absurd · n₁)⟩, by simpa [e₁] using isAlgebraic_zero, fun _ => trivial⟩
  have one := algebraicity_of_divided_theta h₁ n₀ (fun d => (all (d.1 ()) (d.2 ())).1)
    (fun b e => (show b = pair_to_index 1 1 from (all (b.1 ()) (b.2 ())).2 e) ▸ theta_odd_negation h₁) M₀ hM
  obtain ⟨c, c₀, hc⟩ := theta_factorization_diagonal (ν := Fin g) h
  let y := fun b : pair_of_fin_functions (Fin g) M => ∏ i, eval_quadratic_form_on_lattice M (diagonal fun _ => τ) (fun _ : Unit =>
    b.1 i, fun _ => b.2 i) / theta_component_matrix_quadratic_forms 0 0 τ
  let L := IntermediateField.adjoin ℚ (insert (complex_exponential_factor (1 / M ^ 2)) (Set.range y))
  have : FiniteDimensional ℚ L := IntermediateField.finiteDimensional_adjoin (by
    rintro _ (rfl | ⟨b, rfl⟩)
    · simpa using (algebraic_over_rationals (1 / M ^ (2 : ℕ))).isIntegral
    · exact IsIntegral.prod _ fun i _ => (one _).isIntegral)
  refine ⟨L, inferInstance, {}, ⟨_, algebraMap L ℂ, fun b =>
    ⟨y b, IntermediateField.subset_adjoin _ _ (by simp)⟩,
    diagonal_satisfies_condition h, ⟨⟨_, IntermediateField.subset_adjoin _ _ (Set.mem_insert _ _)⟩, rfl⟩,
    c * ∏ _ : Fin g, theta_component_matrix_quadratic_forms 0 0 τ, mul_ne_zero c₀ (Finset.prod_ne_zero_iff.2 fun _ _ => n₀),
      funext fun b => ?_⟩, rfl⟩
  change _ = _ * y b
  rw [eval_quadratic_form_on_lattice, hc, mul_assoc, ← Finset.prod_mul_distrib]
  exact congrArg _ (Finset.prod_congr rfl fun i _ => (mul_div_cancel₀ _ n₀).symm)

theorem avoiding_finite_set_with_number_field_matrix_quadratic_forms_3 {S : Set ℂ} (hS : S.Finite) : ∃ τ, 0 < τ.im ∧ theta_component_matrix_quadratic_forms 0 0 τ ≠ 0 ∧
    theta_component_matrix_quadratic_forms 1 0 τ / theta_component_matrix_quadratic_forms 0 0 τ ∉ S ∧ ∀ g M, M ≠ 0 → 2 ∣ M →
      ∃ (L : Type) (_ : Field L) (_ : NumberField L) (z : height_data_structure_matrix_quadratic_forms g M L), z.Ω = diagonal fun _ =>
        τ := by
  have option_condition : {u : ℂ | u ^ 5 = u}.Finite := by
    refine (Polynomial.finite_setOfPred_isRoot (p := .X ^ 5 - .X) fun e => ?_).subset fun u hu => by
      simpa [sub_eq_zero]
    simpa [Polynomial.coeff_X] using congrArg (·.coeff 5) e
  obtain ⟨_, ⟨⟨alg, ne⟩, hS⟩, τ, h, rfl⟩ :=
    ((algebraic_numbers_dense_in_complex.sdiff_finite option_condition).sdiff_finite hS).inter_nhds_nonempty eisenstein_ratio_image_is_nhds
  exact ⟨τ, h, fun e => ne (by simp [e]), hS, fun g _ => existence_of_number_field_element_with_given_omega h alg ne g⟩

theorem main_conjecture_holds_matrix_quadratic_forms : conjecture_statement_matrix_quadratic_forms_3 := by
  intro g M M₀ hM
  refine ⟨?_, fun g₀ hS => ?_⟩
  · obtain ⟨_, -, -, -, key⟩ := avoiding_finite_set_with_number_field_matrix_quadratic_forms_3 Set.finite_empty
    obtain ⟨L, _, _, z, -⟩ := key g M M₀ hM
    exact ⟨L, _, ‹_›, ⟨z⟩⟩
  obtain ⟨τ, h, n₀, hS, key⟩ := avoiding_finite_set_with_number_field_matrix_quadratic_forms_3 hS
  obtain ⟨L, _, _, z, hz⟩ := key g M M₀ hM
  obtain ⟨g, rfl⟩ := Nat.exists_eq_succ_of_ne_zero g₀
  obtain ⟨j, rfl⟩ := hM
  have := NeZero.mk M₀
  have j₀ : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (right_ne_zero_of_mul M₀)
  obtain ⟨κ, infinite_place_coefficient_data, hκ⟩ := z.polarization_condition_dual_rational_subgroup
  obtain ⟨c, c₀, hc⟩ := theta_factorization_diagonal (ν := Fin (g + 1)) h
  have e : ∀ s : Fin 2, κ * z.i (z.y (Fin.cons ⟨s * j, by fin_cases s <;> simp <;> omega⟩ 0, 0)) =
      c * (theta_component_matrix_quadratic_forms s 0 τ * ∏ _ : Fin g, theta_component_matrix_quadratic_forms 0 0 τ) := fun s => by
    refine (congrFun hκ _).symm.trans ?_
    rw [hz, eval_quadratic_form_on_lattice, hc, Fin.prod_univ_succ]
    simp [theta_component_matrix_quadratic_forms, scale_lattice_point, pair_to_index, mul_div_mul_right _ _ j₀]
  have e' := congrArg₂ (· / ·) (e 1) (e 0)
  simp only [mul_div_mul_left _ _ infinite_place_coefficient_data, mul_div_mul_left _ _ c₀, ← map_div₀] at e'
  rw [mul_div_mul_right _ _ (Finset.prod_ne_zero_iff.2 fun _ _ => n₀)] at e'
  exact hS ⟨L, _, ‹_›, z, _, _, e'.symm⟩

end matrix_quadratic_forms

end
