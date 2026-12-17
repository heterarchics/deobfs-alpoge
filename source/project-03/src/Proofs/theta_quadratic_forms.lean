import Proofs.theta_function_algebraicity
import Proofs.matrix_analytic_derivative

namespace matrix_quadratic_forms

open ring_automorphism_lifting.K ring_automorphism_lifting.K.approximation_hypotheses_valuation_definitions Matrix Complex Topology

def conjecture_statement_matrix_quadratic_forms_2 : Prop := ∀ g M, M ≠ 0 → 2 ∣ M →
  (∃ (L : Type) (_ : Field L) (_ : NumberField L), Nonempty (theta_data_structure g M L)) ∧ (g ≠ 0 → Set.Infinite
    {u | ∃ (L : Type) (_ : Field L) (_ : NumberField L) (z : theta_data_structure g M L), ∃ b b', u = z.i (z.y b / z.y b')})

def pair_of_fin2 (s t : Fin 2) : connected_decomposition_group_action Unit 2 := (fun _ => s, fun _ => t)

noncomputable def theta_function_matrix_quadratic_forms (s t : Fin 2) (τ : ℂ) : ℂ := gaussian_lattice_product (diagonal fun _ : Unit => τ) (scaled_base_point (pair_of_fin2 s t))

variable {τ : ℂ}

theorem negation_matrix_quadratic_forms {Ω : Matrix Unit Unit ℂ} (h : symmetric_positive_definite_imaginary Ω) (x : V Unit) :
    lift_to_away_den 2 Ω (-x) (pair_of_fin2 1 1) = -lift_to_away_den 2 Ω x (pair_of_fin2 1 1) := by
  have e : x + scaled_base_point (pair_of_fin2 1 1) = -(-x + scaled_base_point (pair_of_fin2 1 1)) + energy_vector (1, 1) := by ext <;> simp [pair_of_fin2, scaled_base_point, energy_vector] <;> ring
  rw [theta_shift_identity_matrix_quadratic_forms_2 h, theta_shift_identity_matrix_quadratic_forms_2 h, alg_ev_map, alg_ev_map, e, gaussian_shift_identity_complex_exponential_fundamentals h, gaussian_even_symmetry, ← ex_two_mul_int_eq_one, ← ex_add_periodic_function_fourier, ← mul_assoc, ← ex_add_periodic_function_fourier,
    ← neg_mul, ← neg_one_mul (ex _), ← zpow_one (-1 : ℂ), ← ex_two_mul_int_eq_one, ← ex_add_periodic_function_fourier, ex_periodic_mod_two (-1)]
  simp [sym, pair_of_fin2, scaled_base_point, energy_vector, dotProduct]
  ring

theorem theta_vanishing_and_quartic_identity (h : 0 < τ.im) : theta_function_matrix_quadratic_forms 1 1 τ = 0 ∧ theta_function_matrix_quadratic_forms 0 0 τ ^ 4 = theta_function_matrix_quadratic_forms 1 0 τ ^ 4 + theta_function_matrix_quadratic_forms 0 1 τ ^ 4 := by
  have h₁ := holds_for_positive_t (ν := Unit) h
  have e : theta_function_matrix_quadratic_forms 1 1 τ = 0 := by
    have := negation_matrix_quadratic_forms h₁ 0
    rw [neg_zero, theta_shift_identity_matrix_quadratic_forms_2 h₁, alg_ev_map, zero_add, CharZero.eq_neg_self_iff, mul_eq_zero_iff_left (ex_never_zero_periodic_function_fourier _)] at this
    exact this
  obtain ⟨c, -, hc⟩ := theta_fourier_decomposition h₁
  have e₁ := hc (pair_of_fin2 1 1)
  rw [← ((Equiv.funUnique Unit (Fin 2)).prodCongr (Equiv.funUnique Unit (Fin 2))).symm.sum_comp,
    Fintype.sum_prod_type] at e₁
  change c _ * theta_function_matrix_quadratic_forms 1 1 τ = ∑ s, ∑ t, ex (-2 * sym (scaled_base_point (pair_of_fin2 1 1)) (energy_vector (up (pair_of_fin2 s t)))) *
    (ex ((up (pair_of_fin2 s t)).1 ⬝ᵥ (up (pair_of_fin2 s t)).2 : ℤ) * theta_function_matrix_quadratic_forms s t τ ^ 4) at e₁
  have p : ex 1 = -1 := by simpa using ex_two_mul_int_eq_one 1
  have m : ex (-1) = -1 := by simpa using ex_two_mul_int_eq_one (-1)
  simp [e, sym, pair_of_fin2, scaled_base_point, energy_vector, up, dotProduct, ex_zero, p, m] at e₁
  exact ⟨e, by linear_combination -e₁⟩

theorem theta_series_expansion_matrix_quadratic_forms_4 (s : Fin 2) : theta_function_matrix_quadratic_forms s 0 τ = ∑' l : Unit → ℤ, ex ((l () + (s : ℕ) / 2) ^ 2 * τ) := by
  rw [theta_function_matrix_quadratic_forms, ← theta_at_none_equals_base (isSymm_diagonal _), truncation_submodule]
  refine tsum_congr fun l => ?_
  rw [Option.elim, one_mul]
  congr 1
  simp [pair_of_fin2, scaled_base_point, embed_real_to_complex_complex_exponential_fundamentals, dotProduct, mulVec]
  ring

theorem theta_periodicity (s : Fin 2) : theta_function_matrix_quadratic_forms s 0 (τ + 2) = ex ((s : ℕ) ^ 2 / 2) * theta_function_matrix_quadratic_forms s 0 τ := by
  rw [theta_series_expansion_matrix_quadratic_forms_4, theta_series_expansion_matrix_quadratic_forms_4, ← tsum_mul_left]
  refine tsum_congr fun l => ?_
  rw [← ex_add_periodic_function_fourier]
  exact ex_periodic_mod_two (l () ^ 2 + l () * (s : ℕ)) (by push_cast; ring)

theorem theta_at_i_nonzero (s : Fin 2) : theta_function_matrix_quadratic_forms s 0 I ≠ 0 := by
  have h := summable_linear_times_theta (holds_for_positive_t (ν := Unit) (τ := I) (by simp)).2 (scaled_base_point (pair_of_fin2 s 0)) none
  simp only [Option.elim, one_mul, theta_term_norm_matrix_quadratic_forms] at h
  refine ne_of_eq_of_ne ?_ (ofReal_ne_zero.2 (h.tsum_pos (fun _ => (Real.exp_pos _).le) 0 (Real.exp_pos _)).ne')
  rw [theta_series_expansion_matrix_quadratic_forms_4, ofReal_tsum]
  refine tsum_congr fun l => ?_
  rw [ex, ofReal_exp]
  congr 1
  simp [pair_of_fin2, scaled_base_point, dotProduct, mulVec]
  linear_combination Real.pi * (l () + (s : ℕ) / 2) ^ 2 * I_sq

theorem theta_analytic_on_upper_half_plane (s t : Fin 2) : AnalyticOnNhd ℂ (theta_function_matrix_quadratic_forms s t) {τ | 0 < τ.im} := by
  have := analytic_on_matrix_function (W := fun τ : ℂ => diagonal fun _ : Unit => τ) (isOpen_lt continuous_const continuous_im)
    (fun _ _ => differentiableOn_id) (fun _ h => (holds_for_positive_t h).2) (scaled_base_point (pair_of_fin2 s t)) none
  simp only [theta_at_none_equals_base (isSymm_diagonal _)] at this
  exact this

theorem theta_ratio_image_nearby : (fun τ => theta_function_matrix_quadratic_forms 1 0 τ / theta_function_matrix_quadratic_forms 0 0 τ) '' {τ | 0 < τ.im} ∈ 𝓝 (theta_function_matrix_quadratic_forms 1 0 I / theta_function_matrix_quadratic_forms 0 0 I) := by
  have m : I ∈ {τ : ℂ | 0 < τ.im} := by simp
  have a := theta_analytic_on_upper_half_plane
  have n := theta_at_i_nonzero
  refine ((a 1 0 I m).fun_div (a 0 0 I m) (n 0)).eventually_constant_or_nhds_le_map_nhds.resolve_left (fun e => ?_)
    (Filter.image_mem_map ((isOpen_lt continuous_const continuous_im).mem_nhds m))
  have e₁ := (a 1 0).eqOn_of_preconnected_of_eventuallyEq
    ((analyticOnNhd_const (v := theta_function_matrix_quadratic_forms 1 0 I / theta_function_matrix_quadratic_forms 0 0 I)).mul (a 0 0)) (convex_halfSpace_im_gt 0).isPreconnected m
    (by
      filter_upwards [e, (a 0 0 I m).continuousAt.eventually_ne (n 0)] with τ h h₀
      rw [← h, div_mul_cancel₀ _ h₀]) (show I + 2 ∈ _ by simp)
  simp only [theta_periodicity] at e₁
  obtain ⟨k, hk⟩ := ex_eq_one_implies_integer_complex_exponential_fundamentals (r := 1 / 4) (mul_right_cancel₀ (n 1) (by
    convert e₁ using 1
    · norm_num
    · simp [ex_zero, n 0]))
  have : (1 : ℝ) = 4 * k := by linarith
  have : (1 : ℤ) = 4 * k := by exact_mod_cast this
  omega

theorem algebraic_numbers_dense : Dense {u : ℂ | IsAlgebraic ℚ u} := by
  have i : IsAlgebraic ℚ I := .of_pow two_pos (I_sq ▸ isAlgebraic_one.neg)
  refine (equivRealProdCLM.symm.surjective.denseRange.comp
    ((Rat.denseRange_cast (𝕜 := ℝ)).prodMap Rat.denseRange_cast) equivRealProdCLM.symm.continuous).mono ?_
  rintro _ ⟨⟨a, b⟩, rfl⟩
  simpa [equivRealProdCLM_symm_apply] using (isAlgebraic_ratCast ℚ a).add ((isAlgebraic_ratCast ℚ b).mul i)

theorem existence_of_number_field_point (h : 0 < τ.im) (alg : IsAlgebraic ℚ (theta_function_matrix_quadratic_forms 1 0 τ / theta_function_matrix_quadratic_forms 0 0 τ))
    (ne : (theta_function_matrix_quadratic_forms 1 0 τ / theta_function_matrix_quadratic_forms 0 0 τ) ^ 5 ≠ theta_function_matrix_quadratic_forms 1 0 τ / theta_function_matrix_quadratic_forms 0 0 τ) (g : ℕ) {M : ℕ} (M₀ : M ≠ 0) (hM : 2 ∣ M) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (z : theta_data_structure g M L), z.Ω = diagonal fun _ => τ := by
  have h₁ := holds_for_positive_t (ν := Unit) h
  obtain ⟨e₁, e₂⟩ := theta_vanishing_and_quartic_identity h
  obtain ⟨n₁, n₀⟩ : theta_function_matrix_quadratic_forms 1 0 τ ≠ 0 ∧ theta_function_matrix_quadratic_forms 0 0 τ ≠ 0 := div_ne_zero_iff.1 fun e => ne (by simp [e])
  have e₃ : (theta_function_matrix_quadratic_forms 0 1 τ / theta_function_matrix_quadratic_forms 0 0 τ) ^ 4 = 1 - (theta_function_matrix_quadratic_forms 1 0 τ / theta_function_matrix_quadratic_forms 0 0 τ) ^ 4 := by
    field_simp
    linear_combination -e₂
  have all : ∀ s t, IsAlgebraic ℚ (theta_function_matrix_quadratic_forms s t τ / theta_function_matrix_quadratic_forms 0 0 τ) ∧ (theta_function_matrix_quadratic_forms s t τ = 0 → pair_of_fin2 s t = pair_of_fin2 1 1) := by
    simp only [Fin.forall_fin_two]
    exact ⟨⟨⟨div_self n₀ ▸ isAlgebraic_one, (absurd · n₀)⟩,
      .of_pow (n := 4) (by norm_num) (e₃ ▸ isAlgebraic_one.sub (alg.pow 4)), fun e => (ne (by
        rw [e] at e₃
        linear_combination theta_function_matrix_quadratic_forms 1 0 τ / theta_function_matrix_quadratic_forms 0 0 τ * e₃)).elim⟩,
      ⟨alg, (absurd · n₁)⟩, by simpa [e₁] using isAlgebraic_zero, fun _ => trivial⟩
  have one := algebraicity_of_theta_ratios h₁ n₀ (fun d => (all (d.1 ()) (d.2 ())).1)
    (fun b e => (show b = pair_of_fin2 1 1 from (all (b.1 ()) (b.2 ())).2 e) ▸ negation_matrix_quadratic_forms h₁) M₀ hM
  obtain ⟨c, c₀, hc⟩ := diagonal_theta_product_formula (ν := Fin g) h
  let y := fun b : connected_decomposition_group_action (Fin g) M => ∏ i, evaluate_quadratic_form M (diagonal fun _ => τ) (fun _ : Unit => b.1 i, fun _ => b.2 i) / theta_function_matrix_quadratic_forms 0 0 τ
  let L := IntermediateField.adjoin ℚ (insert (ex (1 / M ^ 2)) (Set.range y))
  have : FiniteDimensional ℚ L := IntermediateField.finiteDimensional_adjoin (by
    rintro _ (rfl | ⟨b, rfl⟩)
    · simpa using (ex_rational_is_algebraic (1 / M ^ (2 : ℕ))).isIntegral
    · exact IsIntegral.prod _ fun i _ => (one _).isIntegral)
  refine ⟨L, inferInstance, {}, ⟨_, algebraMap L ℂ, fun b => ⟨y b, IntermediateField.subset_adjoin _ _ (by simp)⟩,
    holds_for_positive_t h, ⟨⟨_, IntermediateField.subset_adjoin _ _ (Set.mem_insert _ _)⟩, rfl⟩,
    c * ∏ _ : Fin g, theta_function_matrix_quadratic_forms 0 0 τ, mul_ne_zero c₀ (Finset.prod_ne_zero_iff.2 fun _ _ => n₀), funext fun b => ?_⟩, rfl⟩
  change _ = _ * y b
  rw [evaluate_quadratic_form, hc, mul_assoc, ← Finset.prod_mul_distrib]
  exact congrArg _ (Finset.prod_congr rfl fun i _ => (mul_div_cancel₀ _ n₀).symm)

theorem avoiding_finite_set_with_number_field_matrix_quadratic_forms_2 {S : Set ℂ} (hS : S.Finite) : ∃ τ, 0 < τ.im ∧ theta_function_matrix_quadratic_forms 0 0 τ ≠ 0 ∧
    theta_function_matrix_quadratic_forms 1 0 τ / theta_function_matrix_quadratic_forms 0 0 τ ∉ S ∧ ∀ g M, M ≠ 0 → 2 ∣ M →
      ∃ (L : Type) (_ : Field L) (_ : NumberField L) (z : theta_data_structure g M L), z.Ω = diagonal fun _ => τ := by
  have option_condition : {u : ℂ | u ^ 5 = u}.Finite := by
    refine (Polynomial.finite_setOfPred_isRoot (p := .X ^ 5 - .X) fun e => ?_).subset fun u hu => by simpa [sub_eq_zero]
    simpa [Polynomial.coeff_X] using congrArg (·.coeff 5) e
  obtain ⟨_, ⟨⟨alg, ne⟩, hS⟩, τ, h, rfl⟩ :=
    ((algebraic_numbers_dense.sdiff_finite option_condition).sdiff_finite hS).inter_nhds_nonempty theta_ratio_image_nearby
  exact ⟨τ, h, fun e => ne (by simp [e]), hS, fun g _ => existence_of_number_field_point h alg ne g⟩

theorem main_conjecture_proved : conjecture_statement_matrix_quadratic_forms_2 := by
  intro g M M₀ hM
  refine ⟨?_, fun g₀ hS => ?_⟩
  · obtain ⟨_, -, -, -, key⟩ := avoiding_finite_set_with_number_field_matrix_quadratic_forms_2 Set.finite_empty
    obtain ⟨L, _, _, z, -⟩ := key g M M₀ hM
    exact ⟨L, _, ‹_›, ⟨z⟩⟩
  obtain ⟨τ, h, n₀, hS, key⟩ := avoiding_finite_set_with_number_field_matrix_quadratic_forms_2 hS
  obtain ⟨L, _, _, z, hz⟩ := key g M M₀ hM
  obtain ⟨g, rfl⟩ := Nat.exists_eq_succ_of_ne_zero g₀
  obtain ⟨j, rfl⟩ := hM
  have := NeZero.mk M₀
  have j₀ : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (right_ne_zero_of_mul M₀)
  obtain ⟨κ, infinite_place_coefficient_data, hκ⟩ := z.polarization_condition_dual_rational_subgroup
  obtain ⟨c, c₀, hc⟩ := diagonal_theta_product_formula (ν := Fin (g + 1)) h
  have e : ∀ s : Fin 2, κ * z.i (z.y (Fin.cons ⟨s * j, by fin_cases s <;> simp <;> omega⟩ 0, 0)) =
      c * (theta_function_matrix_quadratic_forms s 0 τ * ∏ _ : Fin g, theta_function_matrix_quadratic_forms 0 0 τ) := fun s => by
    refine (congrFun hκ _).symm.trans ?_
    rw [hz, evaluate_quadratic_form, hc, Fin.prod_univ_succ]
    simp [theta_function_matrix_quadratic_forms, scaled_base_point, pair_of_fin2, mul_div_mul_right _ _ j₀]
  have e' := congrArg₂ (· / ·) (e 1) (e 0)
  simp only [mul_div_mul_left _ _ infinite_place_coefficient_data, mul_div_mul_left _ _ c₀, ← map_div₀] at e'
  rw [mul_div_mul_right _ _ (Finset.prod_ne_zero_iff.2 fun _ _ => n₀)] at e'
  exact hS ⟨L, _, ‹_›, z, _, _, e'.symm⟩

end matrix_quadratic_forms
