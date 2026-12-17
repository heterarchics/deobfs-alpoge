module
public import Proofs.analytic_approximation_algebra

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open MvPolynomial

theorem main_result_114 : main_implication_chain_one_gaussian_theta_transformations := by
  intro has_deriv_at_smul_single hprime h_ideal_membership_6 eval_cons_eq_x log_height_rational_bound hgen _ M hM z_sub_x_ne_zero K _ A σ Ω sym_implies h_field_extension L _ _ _ j i y h_comp_eq hy
    bound_helper
  obtain ⟨U, t, u, N, exp_nilpotent_intertiner, det_bound_divisibility, existence_of_differentiable_determinant_function⟩ := h_field_extension
  haveI : (extended_vanishing_ideal L i Ω M).IsPrime := hprime A.dim M L i Ω sym_implies
  obtain ⟨h_det_bound_3, -, hindep⟩ := eval_cons_eq_x K A σ U t u N M hM exp_nilpotent_intertiner det_bound_divisibility
  have not_in_vanishing_ideal : X (zero_cocycle hM) ∉ extended_vanishing_ideal L i Ω M := h_ideal_membership_6 A.dim M hM L i Ω sym_implies
  have h_log_height_nonneg_4 : quotient_to_fraction_ring_alg_hom_gaussian_theta_transformations_2 M L i Ω (X (zero_cocycle hM)) ≠ 0 := fun h0 =>
    not_in_vanishing_ideal (by rw [← ker_specialization_map]; exact RingHom.mem_ker.2 h0)
  have hrep : ∀ c, representable_by_analytic_approximation M A i Ω (A.scaled_period_map u N M)
      (quotient_to_fraction_ring_alg_hom_gaussian_theta_transformations_2 M L i Ω (X c) / quotient_to_fraction_ring_alg_hom_gaussian_theta_transformations_2 M L i Ω (X (zero_cocycle hM))) := fun c =>
    quotient_of_representable_is_representable has_deriv_at_smul_single sym_implies hM not_in_vanishing_ideal
      (log_height_rational_bound M hM z_sub_x_ne_zero K A σ Ω U t u N sym_implies ⟨exp_nilpotent_intertiner, det_bound_divisibility, existence_of_differentiable_determinant_function⟩ L j i y h_comp_eq hy bound_helper c)
  have h_mv_poly_prop_4 : ∀ P : MvPolynomial (derivation_rank_kernel_structure A.dim M) L,
      aeval (fun c => quotient_to_fraction_ring_alg_hom_gaussian_theta_transformations_2 M L i Ω (X c) /
        quotient_to_fraction_ring_alg_hom_gaussian_theta_transformations_2 M L i Ω (X (zero_cocycle hM))) P ∈
        intermediate_field_from_ratio hM (quotient_to_fraction_ring_alg_hom_gaussian_theta_transformations_2 M L i Ω) := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C a => simpa using IntermediateField.algebraMap_mem _ a
    | add p q hp hq => simpa using add_mem hp hq
    | mul_X p c hp =>
      rw [map_mul, aeval_X]
      exact mul_mem hp (IntermediateField.subset_adjoin _ _ ⟨c, rfl⟩)
  have hex : ∀ f : A.function_field_adjoin, ∃ x ∈ intermediate_field_from_ratio hM (quotient_to_fraction_ring_alg_hom_gaussian_theta_transformations_2 M L i Ω),
      analytic_approximation M A i Ω (A.scaled_period_map u N M) f x := by
    intro f
    haveI : IsScalarTower ℚ K L := IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
    haveI : FiniteDimensional K L := Module.Finite.of_restrictScalars_finite ℚ K L
    obtain ⟨trivial_type_class, -, h_w_nonneg, h_nonzero_bound, nonvanishing_prop_2⟩ := nonzero_on_open_set (A := A) has_deriv_at_smul_single sym_implies not_in_vanishing_ideal
      isOpen_univ Set.univ_nonempty
    obtain ⟨P, Q, e, h, V, hP, hQ, h_v_bound_3, hV, kernel_nonzero, hf, hPQ⟩ :=
      hgen M hM z_sub_x_ne_zero K A σ Ω U t u N sym_implies ⟨exp_nilpotent_intertiner, det_bound_divisibility, existence_of_differentiable_determinant_function⟩ f trivial_type_class h_w_nonneg h_nonzero_bound
    obtain ⟨m, w, good_pair_structure_good_pair_approximation, good_poly, hw, h_coset_prop, h_good_pair, h_decomp_15, lin_indep_decomp_result⟩ := simultaneous_linear_independent_decomposition i P Q hP hQ
    let ρ := quotient_to_fraction_ring_alg_hom_gaussian_theta_transformations_2 M L i Ω
    let zc := zero_cocycle (g := A.dim) hM
    let D : (Fin A.dim → ℂ) → ℂ := eval_multivariate_polynomial_gaussian_theta_transformations i Ω M (X zc ^ e)
    have hD : ∀ z, eval_multivariate_polynomial_gaussian_theta_transformations i Ω M (X zc) z ≠ 0 → D z ≠ 0 := fun z hz => by
      have : D z = eval_multivariate_polynomial_gaussian_theta_transformations i Ω M (X zc) z ^ e := by simp [D, eval_multivariate_polynomial_gaussian_theta_transformations]
      rw [this]
      exact pow_ne_zero _ hz
    have mv_poly_set_statement : ∀ (R : MvPolynomial (derivation_rank_kernel_structure A.dim M) L) (V' : Set (Fin A.dim → ℂ)),
        (∀ z ∈ V', eval_multivariate_polynomial_gaussian_theta_transformations i Ω M (X zc) z ≠ 0) → represents_as_rational_function M i Ω (ρ R / ρ (X zc) ^ e)
          (fun z => eval_multivariate_polynomial_gaussian_theta_transformations i Ω M R z / D z) V' :=
      fun R V' hV' => ⟨R, X zc ^ e, by rw [map_pow], fun z hz => ⟨hD z (hV' z hz), rfl⟩⟩
    let x_var_high : Fin (m + m) → fraction_ring_of_prime_ideal M L i Ω :=
      Fin.append (fun j => ρ (good_pair_structure_good_pair_approximation j) / ρ (X zc) ^ e) (fun j => ρ (good_poly j) / ρ (X zc) ^ e)
    have h_representable : ∀ q, representable_by_analytic_approximation M A i Ω (A.scaled_period_map u N M) (x_var_high q) := by
      intro q
      induction q using Fin.addCases with
      | left j =>
        simp only [x_var_high, Fin.append_left]
        rw [homogeneous_alg_eval_normalized ρ h_log_height_nonneg_4 (h_coset_prop j)]
        exact representable_multivariate_polynomial_eval hrep _
      | right j =>
        simp only [x_var_high, Fin.append_right]
        rw [homogeneous_alg_eval_normalized ρ h_log_height_nonneg_4 (h_good_pair j)]
        exact representable_multivariate_polynomial_eval hrep _
    obtain ⟨n, a, d_dx2, hrv⟩ := pointwise_eval_implies_global_bound _ x_var_high h_representable
    have h_y_exists_8 : ∀ j, x_var_high (Fin.castAdd m j) = ρ (good_pair_structure_good_pair_approximation j) / ρ (X zc) ^ e := fun j =>
      Fin.append_left _ _ j
    have ih_witness : ∀ j, x_var_high (Fin.natAdd m j) = ρ (good_poly j) / ρ (X zc) ^ e := fun j =>
      Fin.append_right _ _ j
    let local_pairing_log := Module.finBasis K L
    let d := Module.finrank K L
    let next_n_formula : Fin m → Fin d → A.function_field_adjoin := fun j l =>
      ∑ k, algebraMap K A.function_field_adjoin (local_pairing_log.repr (a (Fin.natAdd m j) k) l) * (f * d_dx2 k) +
        ∑ k, algebraMap K A.function_field_adjoin (local_pairing_log.repr (-a (Fin.castAdd m j) k) l) * d_dx2 k
    let G : ((Fin A.dim → ℂ) → ℂ) → (Fin n → (Fin A.dim → ℂ) → ℂ) → Fin m → Fin d →
        (Fin A.dim → ℂ) → ℂ := fun hf' hh j l z =>
      ∑ k, σ (local_pairing_log.repr (a (Fin.natAdd m j) k) l) * (hf' z * hh k z) +
        ∑ k, σ (local_pairing_log.repr (-a (Fin.castAdd m j) k) l) * hh k z
    have h_witt_in_filter : ∀ (V' : Set (Fin A.dim → ℂ)) (hf' : (Fin A.dim → ℂ) → ℂ)
        (hh : Fin n → (Fin A.dim → ℂ) → ℂ), A.function_field_local_representability (A.scaled_period_map u N M) f hf' V' →
        (∀ k, A.function_field_local_representability (A.scaled_period_map u N M) (d_dx2 k) (hh k) V') →
        ∀ j l, A.function_field_local_representability (A.scaled_period_map u N M) (next_n_formula j l) (G hf' hh j l) V' := by
      intro V' hf' hh hfv h_log_height_eq_2 j l
      exact ((A.analytic_linear_combination_identity (A.scaled_period_map u N M) _ (fun k => f * d_dx2 k)
        (fun k z => hf' z * hh k z) fun k => hfv.mul A _ (h_log_height_eq_2 k)).add A _
        (A.analytic_linear_combination_identity (A.scaled_period_map u N M) _ d_dx2 hh h_log_height_eq_2)).congr A _ fun z _ => rfl
    have wronskian_recurrence : ∀ (hf' : (Fin A.dim → ℂ) → ℂ) (hh : Fin n → (Fin A.dim → ℂ) → ℂ) j z,
        ∑ l, i (local_pairing_log l) * G hf' hh j l z =
          hf' z * (∑ k, i (a (Fin.natAdd m j) k) * hh k z) -
            ∑ k, i (a (Fin.castAdd m j) k) * hh k z := by
      intro hf' hh j z
      simp only [G, mul_add, Finset.sum_add_distrib]
      rw [basis_repr_sum_exchange local_pairing_log σ i h_comp_eq, basis_repr_sum_exchange local_pairing_log σ i h_comp_eq (fun k => -a (Fin.castAdd m j) k)]
      simp only [map_neg, neg_mul, Finset.sum_neg_distrib, Finset.mul_sum, ← sub_eq_add_neg]
      congr 1
      exact Finset.sum_congr rfl fun _ _ => by ring
    have house_zero_eq_zero_house_function_and_theta_polynomials : ∀ j l, next_n_formula j l = 0 := by
      obtain ⟨eval_subst_valuation, h_v_bound_5, hV1, hne1, hh, h_log_height_eq_2, term_ckstkk⟩ := hrv V hV kernel_nonzero
      let e' : Fin d × Fin m ≃ Fin (d * m) := finProdFinEquiv
      have h_linear_map : (letI := σ.toAlgebra; LinearIndependent K
          fun q : Fin (d * m) => i (local_pairing_log (e'.symm q).1) * w (e'.symm q).2) := by
        letI : Algebra L ℂ := i.toAlgebra
        letI : Algebra K ℂ := σ.toAlgebra
        haveI : IsScalarTower K L ℂ := IsScalarTower.of_algebraMap_eq fun k => by
          simp only [RingHom.algebraMap_toAlgebra, ← h_comp_eq, RingHom.comp_apply]
        have := (linearIndependent_smul local_pairing_log.linearIndependent hw).comp e'.symm e'.symm.injective
        convert this using 1
        funext q
        simp [Algebra.smul_def, RingHom.algebraMap_toAlgebra]
      have hY : ∀ j, ∀ z ∈ eval_subst_valuation, (∑ k, i (a (Fin.castAdd m j) k) * hh k z) =
          eval_multivariate_polynomial_gaussian_theta_transformations i Ω M (good_pair_structure_good_pair_approximation j) z / D z ∧
          (∑ k, i (a (Fin.natAdd m j) k) * hh k z) = eval_multivariate_polynomial_gaussian_theta_transformations i Ω M (good_poly j) z / D z := by
        intro j z hz
        have h1 := term_ckstkk (Fin.castAdd m j)
        have h2 := term_ckstkk (Fin.natAdd m j)
        rw [h_y_exists_8] at h1
        rw [ih_witness] at h2
        exact ⟨h1.value_cons_identity (mv_poly_set_statement _ _ fun z hz => nonvanishing_prop_2 z (h_v_bound_3 (h_v_bound_5 hz))) z hz,
          h2.value_cons_identity (mv_poly_set_statement _ _ fun z hz => nonvanishing_prop_2 z (h_v_bound_3 (h_v_bound_5 hz))) z hz⟩
      have cubic_diophantine_bound_for_helper_fn := hindep _ (fun q => i (local_pairing_log (e'.symm q).1) * w (e'.symm q).2)
        (fun q => next_n_formula (e'.symm q).2 (e'.symm q).1) (fun q => G h hh (e'.symm q).2 (e'.symm q).1)
        eval_subst_valuation hV1 hne1 h_linear_map (fun q => h_witt_in_filter eval_subst_valuation h hh (hf.mono A _ h_v_bound_5) h_log_height_eq_2 _ _) (fun z hz => by
          obtain ⟨hQz, h_diff_3⟩ := hPQ z (h_v_bound_5 hz)
          have hDz := hD z (nonvanishing_prop_2 z (h_v_bound_3 (h_v_bound_5 hz)))
          rw [show (∑ q, i (local_pairing_log (e'.symm q).1) * w (e'.symm q).2 *
              G h hh (e'.symm q).2 (e'.symm q).1 z) =
              ∑ p : Fin d × Fin m, i (local_pairing_log p.1) * w p.2 * G h hh p.2 p.1 z from
            e'.symm.sum_comp (fun p : Fin d × Fin m => i (local_pairing_log p.1) * w p.2 * G h hh p.2 p.1 z),
            Fintype.sum_prod_type, Finset.sum_comm]
          have hj : ∀ j, ∑ l, i (local_pairing_log l) * w j * G h hh j l z =
              w j * (h z * (eval_multivariate_polynomial_gaussian_theta_transformations i Ω M (good_poly j) z / D z) - eval_multivariate_polynomial_gaussian_theta_transformations i Ω M (good_pair_structure_good_pair_approximation j) z / D z) := by
            intro j
            rw [← ((hY j) z hz).1, ← ((hY j) z hz).2, ← wronskian_recurrence h hh j z, Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ => by ring
          rw [Finset.sum_congr rfl fun j _ => hj j]
          have hPz : eval (fun c => theta_series_with_shift_gaussian_theta_transformations_3 M Ω z c) P =
              ∑ j, w j * eval_multivariate_polynomial_gaussian_theta_transformations i Ω M (good_pair_structure_good_pair_approximation j) z := h_decomp_15 _
          have eval_theta_series_eq : eval (fun c => theta_series_with_shift_gaussian_theta_transformations_3 M Ω z c) Q =
              ∑ j, w j * eval_multivariate_polynomial_gaussian_theta_transformations i Ω M (good_poly j) z := lin_indep_decomp_result _
          have key : h z * eval (fun c => theta_series_with_shift_gaussian_theta_transformations_3 M Ω z c) Q -
              eval (fun c => theta_series_with_shift_gaussian_theta_transformations_3 M Ω z c) P = 0 := by
            rw [h_diff_3, div_mul_cancel₀ _ hQz, sub_self]
          rw [hPz, eval_theta_series_eq] at key
          have : ∑ j, w j * (h z * (eval_multivariate_polynomial_gaussian_theta_transformations i Ω M (good_poly j) z / D z) -
              eval_multivariate_polynomial_gaussian_theta_transformations i Ω M (good_pair_structure_good_pair_approximation j) z / D z) =
              (h z * ∑ j, w j * eval_multivariate_polynomial_gaussian_theta_transformations i Ω M (good_poly j) z -
                ∑ j, w j * eval_multivariate_polynomial_gaussian_theta_transformations i Ω M (good_pair_structure_good_pair_approximation j) z) / D z := by
            rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
            exact Finset.sum_congr rfl fun _ _ => by field_simp
          rw [this, key, zero_div])
      intro j l
      simpa [e'] using cubic_diophantine_bound_for_helper_fn (e' (l, j))
    obtain ⟨z₁, hz₁⟩ := kernel_nonzero
    have h_sum_ne_zero : ∑ j, w j * eval_multivariate_polynomial_gaussian_theta_transformations i Ω M (good_poly j) z₁ ≠ 0 := by
      have : eval (fun c => theta_series_with_shift_gaussian_theta_transformations_3 M Ω z₁ c) Q =
          ∑ j, w j * eval_multivariate_polynomial_gaussian_theta_transformations i Ω M (good_poly j) z₁ := lin_indep_decomp_result _
      rw [← this]
      exact (hPQ z₁ hz₁).1
    obtain ⟨j₀, -, sieve_bound⟩ := Finset.exists_ne_zero_of_sum_ne_zero h_sum_ne_zero
    have eval_ne_zero_4 : eval_multivariate_polynomial_gaussian_theta_transformations i Ω M (good_poly j₀) z₁ ≠ 0 := right_ne_zero_of_mul sieve_bound
    have not_in_vanishing_ideal_2 : good_poly j₀ ∉ extended_vanishing_ideal L i Ω M := fun hmem =>
      eval_ne_zero_4 ((ideal_membership_iff_vanishing_gaussian_theta_transformations_6 i Ω _).1 hmem z₁)
    refine ⟨ρ (good_pair_structure_good_pair_approximation j₀) / ρ (good_poly j₀), ?_, ?_⟩
    · have house_pow_le_pow_house : ρ (X zc) ^ e ≠ 0 := pow_ne_zero _ h_log_height_nonneg_4
      rw [← div_div_div_cancel_right₀ house_pow_le_pow_house, homogeneous_alg_eval_normalized ρ h_log_height_nonneg_4 (h_coset_prop j₀),
        homogeneous_alg_eval_normalized ρ h_log_height_nonneg_4 (h_good_pair j₀)]
      exact div_mem (h_mv_poly_prop_4 _) (h_mv_poly_prop_4 _)
    · intro V₀ v_bound h_t0_bound
      obtain ⟨tau_le_W, term_flxerz, implies_sum_bounds, h_coeff_cond, h_coeff_3⟩ :=
        nonzero_on_open_set (A := A) has_deriv_at_smul_single sym_implies not_in_vanishing_ideal_2 v_bound h_t0_bound
      obtain ⟨matrix_determinant_diophantine_approximation, h_det_approx, inv_decomp_hypotheses, term_bfnxqa, h_last_31⟩ :=
        nonzero_on_open_set (A := A) has_deriv_at_smul_single sym_implies not_in_vanishing_ideal implies_sum_bounds h_coeff_cond
      obtain ⟨gl_lift_valuation_cover, h_lift_5, hV2, hne2, hh, h_log_height_eq_2, term_ckstkk⟩ := hrv matrix_determinant_diophantine_approximation inv_decomp_hypotheses term_bfnxqa
      obtain ⟨hf', fourier_series_properties, valid_config_valuation, hV3, h_valid_configuration, -, hfv⟩ := h_det_bound_3 f gl_lift_valuation_cover hV2 hne2
      refine ⟨fourier_series_properties, valid_config_valuation.trans (h_lift_5.trans (h_det_approx.trans term_flxerz)), hV3, h_valid_configuration, hf', hfv, good_pair_structure_good_pair_approximation j₀,
        good_poly j₀, rfl, fun z hz => ⟨h_coeff_3 z (h_det_approx (h_lift_5 (valid_config_valuation hz))), ?_⟩⟩
      have h_siegel_exists : ∀ z ∈ fourier_series_properties, eval_multivariate_polynomial_gaussian_theta_transformations i Ω M (X zc) z ≠ 0 := fun z hz => h_last_31 z (h_lift_5 (valid_config_valuation hz))
      have h_local_representability : ∀ k, A.function_field_local_representability (A.scaled_period_map u N M) (d_dx2 k) (hh k) fourier_series_properties := fun k =>
        (h_log_height_eq_2 k).mono A _ valid_config_valuation
      have hG : ∀ l, G hf' hh j₀ l z = 0 := by
        intro l
        have ratio_le_sum_cross := h_witt_in_filter fourier_series_properties hf' hh hfv h_local_representability j₀ l
        rw [house_zero_eq_zero_house_function_and_theta_polynomials j₀ l] at ratio_le_sum_cross
        have local_representability : A.function_field_local_representability (A.scaled_period_map u N M) (0 : A.function_field_adjoin) (fun _ => 0) fourier_series_properties := by
          simpa using A.converges_at_algebra_map (A.scaled_period_map u N M) (0 : K) fourier_series_properties
        exact ratio_le_sum_cross.unique_2 A _ local_representability z hz
      have sum_abs_nonneg := wronskian_recurrence hf' hh j₀ z
      simp only [hG, mul_zero, Finset.sum_const_zero] at sum_abs_nonneg
      have h1 := term_ckstkk (Fin.castAdd m j₀)
      have h2 := term_ckstkk (Fin.natAdd m j₀)
      rw [h_y_exists_8] at h1
      rw [ih_witness] at h2
      have e1 := (h1.mono valid_config_valuation).value_cons_identity (mv_poly_set_statement _ _ h_siegel_exists) z hz
      have e2 := (h2.mono valid_config_valuation).value_cons_identity (mv_poly_set_statement _ _ h_siegel_exists) z hz
      rw [e1, e2] at sum_abs_nonneg
      have hDz := hD z (h_siegel_exists z hz)
      have hQz := h_coeff_3 z (h_det_approx (h_lift_5 (valid_config_valuation hz)))
      rw [eq_div_iff hQz]
      field_simp at sum_abs_nonneg
      linear_combination -sum_abs_nonneg
  choose φ₀ h_phi_zero hφ using hex
  have approx_implies_eq : ∀ f x, analytic_approximation M A i Ω (A.scaled_period_map u N M) f x → φ₀ f = x :=
    fun f x hx => (hφ f).eq has_deriv_at_smul_single sym_implies hx
  have h_analytic_approximation : ∀ k : K, analytic_approximation M A i Ω (A.scaled_period_map u N M)
      (algebraMap K A.function_field_adjoin k) (algebraMap L _ (algebraMap K L k)) :=
    analytic_approximation_algebra_map h_comp_eq
  let φ : A.function_field_adjoin →+* intermediate_field_from_ratio hM (quotient_to_fraction_ring_alg_hom_gaussian_theta_transformations_2 M L i Ω) :=
    { toFun := fun f => ⟨φ₀ f, h_phi_zero f⟩
      map_one' := Subtype.ext (approx_implies_eq 1 1 (by simpa using h_analytic_approximation 1))
      map_mul' := fun f f' => Subtype.ext (approx_implies_eq _ _ ((hφ f).mul (hφ f')))
      map_zero' := Subtype.ext (approx_implies_eq 0 0 (by simpa using h_analytic_approximation 0))
      map_add' := fun f f' => Subtype.ext (approx_implies_eq _ _ ((hφ f).add (hφ f'))) }
  have h_phi_eq_sum : ∀ f, ((φ f : intermediate_field_from_ratio hM (quotient_to_fraction_ring_alg_hom_gaussian_theta_transformations_2 M L i Ω)) :
      fraction_ring_of_prime_ideal M L i Ω) = φ₀ f := fun f => rfl
  refine ⟨fraction_ring_of_prime_ideal M L i Ω, inferInstance, inferInstance, quotient_to_fraction_ring_alg_hom_gaussian_theta_transformations_2 M L i Ω, φ,
    fraction_ring_satisfies_property M L i Ω, ?_, ?_, ?_⟩
  · exact RingHom.ext fun k => Subtype.ext (approx_implies_eq _ _ (h_analytic_approximation k))
  · intro n x hx
    haveI : IsScalarTower ℚ K L := IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
    haveI : FiniteDimensional K L := Module.Finite.of_restrictScalars_finite ℚ K L
    let local_pairing_log := Module.finBasis K L
    rw [Fintype.linearIndependent_iff] at hx
    apply linear_independent_of_coeff_vanishing
    intro g hg
    obtain ⟨V, -, hV, kernel_nonzero, h, hh⟩ := analytic_approximation.loc_finite_support n x (fun k => φ₀ (x k))
      (fun k => hφ (x k)) Set.univ isOpen_univ Set.univ_nonempty
    have house_zero_eq_zero_house_function_and_theta_polynomials : ∑ k, algebraMap L (fraction_ring_of_prime_ideal M L i Ω) (g k) * φ₀ (x k) = 0 := by
      have := congrArg Subtype.val hg
      rw [AddSubmonoidClass.coe_finset_sum] at this
      exact this
    have h_intro_var_37 := represents_as_rational_function_linear_combination kernel_nonzero g (fun k => φ₀ (x k)) h (fun k => (hh k).2)
    rw [house_zero_eq_zero_house_function_and_theta_polynomials] at h_intro_var_37
    have norm_nonneg_z : represents_as_rational_function M i Ω (0 : fraction_ring_of_prime_ideal M L i Ω) (fun _ => 0) V := by
      simpa using algebra_map_represents_constant M i Ω (0 : L) V
    have hsum : ∀ z ∈ V, ∑ k, i (g k) * h k z = 0 := h_intro_var_37.value_cons_identity norm_nonneg_z
    let cc : Fin n → Fin (Module.finrank K L) → K := fun k l => local_pairing_log.repr (g k) l
    have hig : ∀ k, i (g k) = ∑ l, σ (cc k l) * i (local_pairing_log l) := by
      intro k
      conv_lhs => rw [← local_pairing_log.sum_repr (g k)]
      rw [map_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Algebra.smul_def, map_mul, ← h_comp_eq]
      rfl
    have h_linear_map : (letI := σ.toAlgebra; LinearIndependent K fun l => i (local_pairing_log l)) := by
      letI := σ.toAlgebra
      let e : L →ₗ[K] ℂ :=
        { toFun := i
          map_add' := map_add i
          map_smul' := fun k ℓ => by
            simp only [Algebra.smul_def, map_mul, RingHom.id_apply, RingHom.algebraMap_toAlgebra,
              ← h_comp_eq, RingHom.comp_apply] }
      exact local_pairing_log.linearIndependent.map' e (LinearMap.ker_eq_bot.2 i.injective)
    have cubic_diophantine_bound_for_helper_fn := hindep _ (fun l => i (local_pairing_log l))
      (fun l => ∑ k, algebraMap K A.function_field_adjoin (cc k l) * x k)
      (fun l z => ∑ k, σ (cc k l) * h k z) V hV kernel_nonzero h_linear_map
      (fun l => A.analytic_linear_combination_identity (A.scaled_period_map u N M) (fun k => cc k l) x h fun k => (hh k).1)
      (fun z hz => by
        rw [← hsum z hz]
        simp only [hig, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)
    have hcc : ∀ l k, cc k l = 0 := fun l =>
      hx (fun k => cc k l) (by simpa [Algebra.smul_def] using cubic_diophantine_bound_for_helper_fn l)
    intro k
    exact local_pairing_log.ext_elem fun l => by rw [map_zero, Finsupp.zero_apply]; exact hcc l k
  · let S := Subfield.closure
      (Set.range (algebraMap L (intermediate_field_from_ratio hM (quotient_to_fraction_ring_alg_hom_gaussian_theta_transformations_2 M L i Ω))) ∪ Set.range φ)
    let S' : Subfield (fraction_ring_of_prime_ideal M L i Ω) :=
      S.map (intermediate_field_from_ratio hM (quotient_to_fraction_ring_alg_hom_gaussian_theta_transformations_2 M L i Ω)).val.toRingHom
    have h_algebra_map_mem_4 : ∀ a : L, algebraMap L (fraction_ring_of_prime_ideal M L i Ω) a ∈ S' := fun a =>
      Subfield.mem_map.2 ⟨algebraMap L (intermediate_field_from_ratio hM (quotient_to_fraction_ring_alg_hom_gaussian_theta_transformations_2 M L i Ω)) a, Subfield.subset_closure (Or.inl ⟨a, rfl⟩), rfl⟩
    have h_all_in_s_prime : ∀ f, φ₀ f ∈ S' := fun f =>
      Subfield.mem_map.2 ⟨φ f, Subfield.subset_closure (Or.inr ⟨f, rfl⟩), h_phi_eq_sum f⟩
    have h_ratio_in_oval : ∀ c, quotient_to_fraction_ring_alg_hom_gaussian_theta_transformations_2 M L i Ω (X c) /
        quotient_to_fraction_ring_alg_hom_gaussian_theta_transformations_2 M L i Ω (X (zero_cocycle hM)) ∈ S' := by
      intro c
      obtain ⟨trivial_type_class, -, h_w_nonneg, h_nonzero_bound, nonvanishing_prop_2⟩ := nonzero_on_open_set (A := A) has_deriv_at_smul_single sym_implies not_in_vanishing_ideal
        isOpen_univ Set.univ_nonempty
      obtain ⟨n, a, f, weighted_monomial_function⟩ := log_height_rational_bound M hM z_sub_x_ne_zero K A σ Ω U t u N sym_implies
        ⟨exp_nilpotent_intertiner, det_bound_divisibility, existence_of_differentiable_determinant_function⟩ L j i y h_comp_eq hy bound_helper c
      obtain ⟨h, V, h_v_bound_3, hV, kernel_nonzero, hf, hrel⟩ := weighted_monomial_function trivial_type_class h_w_nonneg h_nonzero_bound
      obtain ⟨V', h_v'_property, hV', hne', h', hh'⟩ := analytic_approximation.loc_finite_support n f
        (fun k => φ₀ (f k)) (fun k => hφ (f k)) V hV kernel_nonzero
      have hsum := represents_as_rational_function_linear_combination hne' a (fun k => φ₀ (f k)) h' (fun k => (hh' k).2)
      have w_exists_2 : represents_as_rational_function M i Ω
          (quotient_to_fraction_ring_alg_hom_gaussian_theta_transformations_2 M L i Ω (X c) / quotient_to_fraction_ring_alg_hom_gaussian_theta_transformations_2 M L i Ω (X (zero_cocycle hM)))
          (fun z => ∑ k, i (a k) * h' k z) V' := by
        refine ⟨X c, X (zero_cocycle hM), rfl, fun z hz => ⟨nonvanishing_prop_2 z (h_v_bound_3 (h_v'_property hz)), ?_⟩⟩
        have e1 : ∀ k, h' k z = h k z := fun k =>
          (hh' k).1.unique_2 A _ ((hf k).mono A _ h_v'_property) z hz
        simp only [e1, eval_multivariate_polynomial_var]
        rw [← hrel z (h_v'_property hz)]
        rfl
      rw [← hsum.eq has_deriv_at_smul_single sym_implies hV' hne' w_exists_2]
      exact sum_mem fun k _ => mul_mem (h_algebra_map_mem_4 _) (h_all_in_s_prime _)
    let I' := S'.toIntermediateField h_algebra_map_mem_4
    have hle : intermediate_field_from_ratio hM (quotient_to_fraction_ring_alg_hom_gaussian_theta_transformations_2 M L i Ω) ≤ I' := IntermediateField.adjoin_le_iff.2 (by rintro _ ⟨c, rfl⟩; exact h_ratio_in_oval c)
    refine eq_top_iff.2 fun s _ => ?_
    have hs : (s : fraction_ring_of_prime_ideal M L i Ω) ∈ S' := hle s.2
    obtain ⟨s', hs', hss'⟩ := hs
    have : s' = s := Subtype.ext hss'
    exact this ▸ hs'


end bounded_height_framework_2.gaussian_theta_transformations
