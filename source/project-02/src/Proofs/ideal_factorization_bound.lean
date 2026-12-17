import Proofs.height_one_approximation
import Proofs.ideal_factorization_height
import Proofs.minkowski_bound_hypotheses
import Proofs.algebraic_norm_height
import Proofs.house_height_bounds_2

noncomputable section
namespace bounded_height_framework.Flat
namespace flat_condition_a
open NumberField IsDedekindDomain Module MvPolynomial bounded_height_framework.height_bound_monomial_system bounded_height_framework.algebraic_number_theory_minkowski
open bounded_height_framework.algebraic_number_theory_minkowski.quotient_etale_pderiv_vanishing.matrix_step_function_data_structure (minkowski_log_constant)
open scoped nonZeroDivisors

variable {F : Type} [Field F] [NumberField F]

theorem ideal_factorization_bound_ideal_factorization_approximation (hB : bounded_approximation_property_algebraic_number_theory_minkowski) (I : Ideal (𝓞 F)) (hI : I ≠ ⊥) :
    ∃ (u : 𝓞 F) (m : Ideal (𝓞 F)), u ≠ 0 ∧ Ideal.span {u} = I * m ∧
      (∀ w : InfinitePlace F, house (u : F) ≤ 3 * w (u : F)) ∧
      log_house u ≤ minkowski_log_constant F + Real.log (Ideal.absNorm I : ℝ) / finrank ℚ F ∧ 0 < Ideal.absNorm m ∧
      Real.log (Ideal.absNorm m : ℝ) ≤ finrank ℚ F * minkowski_log_constant F := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hμ : 2 ≤ approximation_constant F := (bounded_height_framework.algebraic_number_theory_minkowski.quotient_etale_pderiv_vanishing.matrix_step_function_data_structure.minkowski_hypotheses_hold F).2.1
  have h_jacobian_bound : 0 < Ideal.absNorm I := Nat.pos_of_ne_zero (by rwa [ne_eq, Ideal.absNorm_eq_zero_iff])
  have hN : (0 : ℝ) < Ideal.absNorm I := Nat.cast_pos.2 h_jacobian_bound
  have hN1 : (1 : ℝ) ≤ Ideal.absNorm I := Nat.one_le_cast.2 h_jacobian_bound
  set t : ℝ := (Ideal.absNorm I : ℝ) ^ ((1 : ℝ) / finrank ℚ F) with h_t_def_2
  have ht : 0 < t := Real.rpow_pos_of_pos hN _
  have height_eq_one_when_in_ring : 1 ≤ t := Real.one_le_rpow hN1 (by positivity)
  have htd : t ^ finrank ℚ F = Ideal.absNorm I := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN.le, one_div_mul_cancel hd.ne', Real.rpow_one]
  obtain ⟨v, h_v_exists_4, hw⟩ := hB F (I : FractionalIdeal (𝓞 F)⁰ F) (fun _ => t)
    (FractionalIdeal.coeIdeal_ne_zero.2 hI) (fun _ => ht) (by
      rw [FractionalIdeal.coeIdeal_absNorm, Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq, htd]; simp)
  obtain ⟨u, h_u, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).1 h_v_exists_4
  have hw1 : ∀ w : InfinitePlace F, 1 ≤ w (u : F) := fun w =>
    le_trans (by nlinarith) (hw w).1
  have hu0 : u ≠ 0 := by
    rintro rfl
    have := hw1 (Classical.arbitrary _)
    norm_num at this
  have bound_monotone_exponent : ∀ w : InfinitePlace F, w (u : F) ≤ 3 * approximation_constant F * t := fun w => (hw w).2
  have hB1 : 1 ≤ 3 * approximation_constant F * t := by nlinarith
  have h_constants_bound : Real.log (3 * approximation_constant F * t) = minkowski_log_constant F + Real.log (Ideal.absNorm I : ℝ) / finrank ℚ F := by
    rw [Real.log_mul (by positivity) ht.ne', h_t_def_2, Real.log_rpow hN, bounded_height_framework.algebraic_number_theory_minkowski.quotient_etale_pderiv_vanishing.matrix_step_function_data_structure.minkowski_log_constant]
    ring
  have hh : house (u : F) ≤ 3 * approximation_constant F * t := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun φ => ?_
    have e1 : (canonicalEmbedding F (u : F)) φ = φ (u : F) := by simp
    rw [e1]
    have := bound_monotone_exponent (InfinitePlace.mk φ)
    rwa [InfinitePlace.apply] at this
  have homogeneous_submodule_as_span : Ideal.span {u} ≤ I := (Ideal.span_singleton_le_iff_mem _).2 h_u
  obtain ⟨m, hm⟩ := Ideal.dvd_iff_le.2 homogeneous_submodule_as_span
  have select_local_pick_structure : Ideal.span {u} ≠ ⊥ := by rwa [ne_eq, Ideal.span_singleton_eq_bot]
  have hmb : m ≠ ⊥ := by
    rintro rfl
    exact select_local_pick_structure (by rw [hm, Ideal.mul_bot])
  have mem_adjoin_inverse_eval : 0 < Ideal.absNorm m := Nat.pos_of_ne_zero (by rwa [ne_eq, Ideal.absNorm_eq_zero_iff])
  refine ⟨u, m, hu0, hm, fun w => ?_, h_constants_bound ▸ bounded_height_framework.algebraic_number_theory_minkowski.quotient_etale_pderiv_vanishing.matrix_step_function_data_structure.infinite_place_height_bounds.log_bound_from_infinite_place_bound u hB1 bound_monotone_exponent, mem_adjoin_inverse_eval, ?_⟩
  · have := (hw w).1
    nlinarith
  have hnorm := bounded_height_framework.algebraic_number_theory_minkowski.quotient_etale_pderiv_vanishing.matrix_step_function_data_structure.infinite_place_height_bounds.abs_norm_bound_from_infinite_places_infinite_place_height_bounds_2 u bound_monotone_exponent
  rw [hm, map_mul, Nat.cast_mul, mul_pow, htd] at hnorm
  have hm' : (Ideal.absNorm m : ℝ) ≤ (3 * approximation_constant F) ^ finrank ℚ F := by
    rw [mul_comm] at hnorm
    exact le_of_mul_le_mul_right (by linarith) hN
  calc Real.log (Ideal.absNorm m : ℝ) ≤ Real.log ((3 * approximation_constant F) ^ finrank ℚ F) :=
        Real.log_le_log (Nat.cast_pos.2 mem_adjoin_inverse_eval) hm'
    _ = finrank ℚ F * minkowski_log_constant F := by rw [Real.log_pow, bounded_height_framework.algebraic_number_theory_minkowski.quotient_etale_pderiv_vanishing.matrix_step_function_data_structure.minkowski_log_constant]

theorem log_absnorm_principal_ideal (x : 𝓞 F) (hx : x ≠ 0) :
    Real.log (Ideal.absNorm (Ideal.span {x}) : ℝ) = finrank ℚ F * cone_height x := by
  rw [Ideal.absNorm_span_singleton, Nat.cast_natAbs, Int.cast_abs]
  exact bounded_height_framework.algebraic_number_theory_minkowski.quotient_etale_pderiv_vanishing.matrix_step_function_data_structure.height_log_norm_formula.log_abs_int_norm_eq_finrank_times_height x hx

theorem absnorm_principal_ideal_pos (x : 𝓞 F) (hx : x ≠ 0) : (0 : ℝ) < Ideal.absNorm (Ideal.span {x}) := by
  refine Nat.cast_pos.2 (Nat.pos_of_ne_zero ?_)
  rw [ne_eq, Ideal.absNorm_eq_zero_iff, Ideal.span_singleton_eq_bot]
  exact hx

theorem log_absnorm_product_ideals (S : Finset (HeightOneSpectrum (𝓞 F))) (e : HeightOneSpectrum (𝓞 F) → ℕ) {Δ Θ : 𝓞 F}
    (hΔ : Δ ≠ 0) (hΘ : Θ ≠ 0) :
    Real.log (Ideal.absNorm (Ideal.span {Δ} * (Ideal.span {Θ} * ∏ w ∈ S, w.asIdeal ^ e w)) : ℝ) =
      finrank ℚ F * cone_height Δ + (finrank ℚ F * cone_height Θ + ∑ w ∈ S, (e w : ℝ) * top_val w) := by
  have hw : ∀ w : HeightOneSpectrum (𝓞 F), (0 : ℝ) < Ideal.absNorm w.asIdeal := fun w =>
    Nat.cast_pos.2 (Nat.pos_of_ne_zero (by rw [ne_eq, Ideal.absNorm_eq_zero_iff]; exact w.ne_bot))
  have hP : (Ideal.absNorm (∏ w ∈ S, w.asIdeal ^ e w) : ℝ) = ∏ w ∈ S, (Ideal.absNorm w.asIdeal : ℝ) ^ e w := by
    rw [map_prod, Nat.cast_prod]
    exact Finset.prod_congr rfl fun w _ => by rw [map_pow, Nat.cast_pow]
  have hq_inv : (0 : ℝ) < ∏ w ∈ S, (Ideal.absNorm w.asIdeal : ℝ) ^ e w :=
    Finset.prod_pos fun w _ => pow_pos (hw w) _
  rw [map_mul, map_mul, Nat.cast_mul, Nat.cast_mul, hP,
    Real.log_mul (absnorm_principal_ideal_pos Δ hΔ).ne' (mul_pos (absnorm_principal_ideal_pos Θ hΘ) hq_inv).ne',
    Real.log_mul (absnorm_principal_ideal_pos Θ hΘ).ne' hq_inv.ne', log_absnorm_principal_ideal Δ hΔ, log_absnorm_principal_ideal Θ hΘ,
    Real.log_prod (fun w _ => (pow_pos (hw w) _).ne')]
  congr 2
  exact Finset.sum_congr rfl fun w _ => by rw [Real.log_pow]; rfl

theorem exists_growth_sequence_bound {n k : ℕ} {ι κ Φ Ψ : Type} (c : abelian_data F n k ι κ Φ Ψ) :
    ∃ (e : HeightOneSpectrum (𝓞 F) → ℕ) (S' : Finset (HeightOneSpectrum (𝓞 F))),
      (∀ v, e v = c.up v - to_fin_conversion v (aeval c.z (c.Λ (c.fin v)))) ∧ S' = c.S.filter (fun v => 0 < e v) :=
  ⟨_, _, fun _ => rfl, rfl⟩

end flat_condition_a

open NumberField IsDedekindDomain Module MvPolynomial bounded_height_framework.height_bound_monomial_system bounded_height_framework.algebraic_number_theory_minkowski
open bounded_height_framework.algebraic_number_theory_minkowski.quotient_etale_pderiv_vanishing.matrix_step_function_data_structure (minkowski_log_constant)

open flat_condition_a in
theorem flat_condition_instance : flat_condition_a := by
  intro hB hR F _ _ ι κ Φ Ψ _ n k c Δ Θ hΔ hΘ hθ gauss_valuation_on_polynomials
  classical
  have hC := bounded_height_framework.algebraic_number_theory_minkowski.quotient_etale_pderiv_vanishing.matrix_step_function_data_structure.minkowski_hypotheses_hold F
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hμ : 2 ≤ approximation_constant F := hC.2.1
  have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat : 0 ≤ minkowski_log_constant F := by
    unfold bounded_height_framework.algebraic_number_theory_minkowski.quotient_etale_pderiv_vanishing.matrix_step_function_data_structure.minkowski_log_constant; exact Real.log_nonneg (by linarith)
  have log_house_nonneg : 0 ≤ log_house Δ := Real.log_nonneg (le_max_left _ _)
  have h_log_bound_2 : minkowski_log_constant F + log_house Δ ≤ c.θ / 4 := by
    unfold bounded_height_framework.algebraic_number_theory_minkowski.quotient_etale_pderiv_vanishing.matrix_step_function_data_structure.minkowski_log_constant; linarith
  have h_siegel_exists : 0 ≤ c.θ := by linarith
  have hΛ : ∀ f, aeval c.z (c.Λ f) ≠ 0 := fun f => (c.lead f).2.1
  have top_val_eq : ∀ v : HeightOneSpectrum (𝓞 F), 0 ≤ top_val v := fun v => Real.log_natCast_nonneg _
  obtain ⟨e, S', he, hS'⟩ := exists_growth_sequence_bound c
  have subset_card : S' ⊆ c.S := hS' ▸ Finset.filter_subset _ _
  have hε : ∀ v ∈ S', ∃ ε : 𝓞 F, 1 - ε ∈ v.asIdeal ^ e v ∧ (∀ w ∈ S', w ≠ v → ε ∈ w.asIdeal ^ e w) ∧
      ∀ y ∈ v.asIdeal ^ (multiplicity v.asIdeal (Ideal.span {aeval c.z (c.Λ (c.fin v))}) + e v),
        ε * y ∈ Ideal.span {aeval c.z (c.Λ (c.fin v))} * ∏ w ∈ S', w.asIdeal ^ e w :=
    fun v frame_derivative_formula => approximation_chinese_remainder S' e frame_derivative_formula (hΛ _)
  choose! ε epsilon_minus_one_mem hε2 h_eps_cubed_le_eps using hε
  have hP1 : 1 - ∑ v ∈ S', ε v ∈ ∏ w ∈ S', w.asIdeal ^ e w := approximation_mod_product_of_height_one_ideals S' e ε epsilon_minus_one_mem hε2
  have hP0 : (∏ w ∈ S', w.asIdeal ^ e w) ≠ ⊥ := by
    rw [← Ideal.zero_eq_bot]
    exact Finset.prod_ne_zero_iff.2 fun w _ => pow_ne_zero _ (by rw [Ideal.zero_eq_bot]; exact w.ne_bot)
  have span_quotient_mk_eq_bot : ∀ x : 𝓞 F, x ≠ 0 → Ideal.span {x} ≠ ⊥ := fun x hx => by
    rwa [ne_eq, Ideal.span_singleton_eq_bot]
  have hI₁ : Ideal.span {Δ} * (Ideal.span {Θ} * ∏ w ∈ S', w.asIdeal ^ e w) ≠ ⊥ := by
    rw [← Ideal.zero_eq_bot] at hP0 ⊢
    refine mul_ne_zero ?_ (mul_ne_zero ?_ hP0)
    · rw [Ideal.zero_eq_bot]; exact span_quotient_mk_eq_bot Δ hΔ
    · rw [Ideal.zero_eq_bot]; exact span_quotient_mk_eq_bot Θ hΘ
  obtain ⟨U, m, h_bound_49, h_chi_mul, h_approximation_bound_2, h_ideal_factor, hm0, _⟩ := ideal_factorization_bound_ideal_factorization_approximation hB _ hI₁
  have hm : m ≠ ⊥ := by
    intro h; rw [h, Ideal.absNorm_bot] at hm0; exact lt_irrefl _ hm0
  have hI₂ : Ideal.span {Δ} ^ 2 * m ≠ ⊥ := by
    rw [← Ideal.zero_eq_bot] at hm ⊢
    refine mul_ne_zero (pow_ne_zero _ ?_) hm
    rw [Ideal.zero_eq_bot]; exact span_quotient_mk_eq_bot Δ hΔ
  obtain ⟨M, m₂, omega1_relation, m_le_threshold, _, wronskian_order_bound, _, _⟩ := ideal_factorization_bound_ideal_factorization_approximation hB _ hI₂
  have h_lc_bound : M ∈ Ideal.span {Δ} ^ 2 * m :=
    (Ideal.span_singleton_le_iff_mem _).1 (m_le_threshold ▸ Ideal.mul_le_left)
  have h_min_image_4 : U ∈ Ideal.span {Δ} :=
    (Ideal.span_singleton_le_iff_mem _).1 (h_chi_mul ▸ (Ideal.mul_le_left.trans Ideal.mul_le_left))
  have h_delta_dvd_u : Δ ∣ U := Ideal.mem_span_singleton.1 h_min_image_4
  have h_extra_77 : Δ ∣ M := Ideal.mem_span_singleton.1 ((Ideal.mul_le_left.trans (Ideal.pow_le_self two_ne_zero)) h_lc_bound)
  have log_abs_norm := log_absnorm_product_ideals S' e hΔ hΘ
  have height_properties := bounded_height_framework.algebraic_number_theory_minkowski.quotient_etale_pderiv_vanishing.matrix_step_function_data_structure.height_function_properties_holds_diophantine_approximation_minkowski_2 F Δ Δ hΔ hΔ
  have height_bound_10 := bounded_height_framework.algebraic_number_theory_minkowski.quotient_etale_pderiv_vanishing.matrix_step_function_data_structure.height_function_properties_holds_diophantine_approximation_minkowski_2 F Θ Θ hΘ hΘ
  have h_choose_3 : Real.log (Ideal.absNorm (Ideal.span {Δ} * (Ideal.span {Θ} * ∏ w ∈ S', w.asIdeal ^ e w)) : ℝ) ≤
      finrank ℚ F * cone_height U := by
    have hsplit : (Ideal.absNorm (Ideal.span {Δ} * (Ideal.span {Θ} * ∏ w ∈ S', w.asIdeal ^ e w) * m) : ℝ) =
        Ideal.absNorm (Ideal.span {Δ} * (Ideal.span {Θ} * ∏ w ∈ S', w.asIdeal ^ e w)) * Ideal.absNorm m := by
      rw [map_mul Ideal.absNorm (Ideal.span {Δ} * (Ideal.span {Θ} * ∏ w ∈ S', w.asIdeal ^ e w)) m, Nat.cast_mul]
    rw [← log_absnorm_principal_ideal U h_bound_49, h_chi_mul, hsplit,
      Real.log_mul (Nat.cast_pos.2 (Nat.pos_of_ne_zero (by rwa [ne_eq, Ideal.absNorm_eq_zero_iff]))).ne'
        (Nat.cast_pos.2 hm0).ne']
    linarith [Real.log_natCast_nonneg (Ideal.absNorm m)]
  have sum_top_val_bound : ∑ w ∈ S', (e w : ℝ) * top_val w ≤ finrank ℚ F * (k ^ 3 * c.θ) := by
    have h1 : ∑ w ∈ S', (e w : ℝ) * top_val w ≤ ∑ w ∈ c.S, (c.up w : ℝ) * top_val w := by
      refine (Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_right ?_ (top_val_eq w)).trans
        (Finset.sum_le_sum_of_subset_of_nonneg subset_card fun w _ _ => mul_nonneg (Nat.cast_nonneg _) (top_val_eq w))
      rw [he w]; exact_mod_cast Nat.sub_le _ _
    have h2 : 0 ≤ ∑ v : InfinitePlace F, (v.mult : ℝ) * |c.V v| :=
      Finset.sum_nonneg fun v _ => mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _)
    linarith [c.bounded]
  have log_norm_bound : cone_height Δ ≤ log_house Δ := height_properties.2.1
  refine ⟨U, M, h_bound_49, omega1_relation, h_delta_dvd_u, h_extra_77, ?_, h_approximation_bound_2, ?_, ?_, fun x => ?_⟩
  ·
    have h1 : Real.log (Ideal.absNorm (Ideal.span {Δ} ^ 2 * m) : ℝ) ≤ 2 * (finrank ℚ F * log_house Δ) + finrank ℚ F * minkowski_log_constant F := by
      rw [map_mul, map_pow, Nat.cast_mul, Nat.cast_pow, Real.log_mul (pow_pos (absnorm_principal_ideal_pos Δ hΔ) 2).ne'
        (Nat.cast_pos.2 hm0).ne', Real.log_pow, log_absnorm_principal_ideal Δ hΔ]
      push_cast
      nlinarith [(by assumption : Real.log (Ideal.absNorm m : ℝ) ≤ finrank ℚ F * minkowski_log_constant F)]
    have h2 : Real.log (Ideal.absNorm (Ideal.span {Δ} ^ 2 * m) : ℝ) / finrank ℚ F ≤ 2 * log_house Δ + minkowski_log_constant F := by
      rw [div_le_iff₀ hd]; linarith
    linarith
  ·
    have h1 : Real.log (Ideal.absNorm (Ideal.span {Δ} * (Ideal.span {Θ} * ∏ w ∈ S', w.asIdeal ^ e w)) : ℝ) /
        finrank ℚ F ≤ log_house Δ + cone_height Θ + k ^ 3 * c.θ := by
      rw [div_le_iff₀ hd, log_abs_norm]; nlinarith
    nlinarith
  ·
    have h1 : ∑ v ∈ c.S, ((c.up v : ℝ) - to_fin_conversion v (aeval c.z (c.Λ (c.fin v)))) * top_val v ≤
        ∑ w ∈ S', (e w : ℝ) * top_val w := by
      rw [hS', Finset.sum_filter_of_ne (fun v _ h => Nat.pos_of_ne_zero fun h0 => h (by rw [h0]; simp))]
      refine Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_right ?_ (top_val_eq v)
      rw [he v, sub_le_iff_le_add]
      exact_mod_cast le_tsub_add
    nlinarith [height_properties.1]
  ·
    have h_theta_factorization : ∀ f, ∃ θ' : 𝓞 F, Θ = aeval c.z (c.Λ f) * θ' := fun f =>
      (Finset.dvd_prod_of_mem (fun g => aeval c.z (c.Λ g)) (Finset.mem_univ f)).trans gauss_valuation_on_polynomials
    choose θ' h_theta_2 using h_theta_factorization
    have v_le_bound_expr : Ideal.span {Δ * U} = (Ideal.span {Δ} ^ 2 * m) * (Ideal.span {Θ} * ∏ w ∈ S', w.asIdeal ^ e w) := by
      rw [← Ideal.span_singleton_mul_span_singleton, h_chi_mul]; ring
    have param_in_u : ∀ y ∈ Ideal.span {Θ} * ∏ w ∈ S', w.asIdeal ^ e w, Δ * U ∣ M * y := fun y hy => by
      rw [← Ideal.mem_span_singleton, v_le_bound_expr]; exact Ideal.mul_mem_mul h_lc_bound hy
    have h0 : Δ * U ∣ M * Θ * x * (1 - ∑ v ∈ S', ε v) := by
      have : M * Θ * x * (1 - ∑ v ∈ S', ε v) = M * (Θ * (x * (1 - ∑ v ∈ S', ε v))) := by ring
      rw [this]
      exact param_in_u _ (Ideal.mem_span_singleton_mul.2 ⟨_, Ideal.mul_mem_left _ x hP1, rfl⟩)
    obtain ⟨a, ha⟩ := h0
    have h_special_eigvec : ∀ v ∈ S', ∀ ψ ∈ c.use (c.fin v),
        Δ * U ∣ M * θ' (c.fin v) * x * ε v * aeval c.z (c.μ (c.fin v) ψ) := by
      intro v frame_derivative_formula ψ hψ
      have h_mem_set_6 : v ∈ c.S := subset_card frame_derivative_formula
      have homogeneous_form_eval_diophantine_approximation_main_2 : 0 < e v := by
        have hv' : v ∈ c.S.filter (fun v => 0 < e v) := hS' ▸ frame_derivative_formula
        exact (Finset.mem_filter.1 hv').2
      have bound_monotone_exponent : to_fin_conversion v (aeval c.z (c.Λ (c.fin v))) + e v = c.up v := by
        have := he v; omega
      have h_val_lt_one_13 : aeval c.z (c.μ (c.fin v) ψ) ∈
          v.asIdeal ^ (multiplicity v.asIdeal (Ideal.span {aeval c.z (c.Λ (c.fin v))}) + e v) := by
        show _ ∈ v.asIdeal ^ (to_fin_conversion v (aeval c.z (c.Λ (c.fin v))) + e v)
        rw [bound_monotone_exponent]; exact c.finite v h_mem_set_6 ψ hψ
      obtain ⟨π, hπ, pi_ring_hom_eq⟩ := Ideal.mem_span_singleton_mul.1 (h_eps_cubed_le_eps v frame_derivative_formula _ h_val_lt_one_13)
      have : M * θ' (c.fin v) * x * ε v * aeval c.z (c.μ (c.fin v) ψ) = M * (Θ * (x * π)) := by
        rw [h_theta_2 (c.fin v)]; linear_combination (-(M * θ' (c.fin v) * x)) * pi_ring_hom_eq
      rw [this]
      exact param_in_u _ (Ideal.mem_span_singleton_mul.2 ⟨_, Ideal.mul_mem_left _ x hπ, rfl⟩)
    obtain ⟨B, hB⟩ : ∃ B : Φ → 𝓞 F, B = fun f => ∑ v ∈ S' with c.fin v = f, M * θ' (c.fin v) * x * ε v :=
      ⟨_, rfl⟩
    have hsum : ∑ f, aeval c.z (c.Λ f) * B f = ∑ v ∈ S', M * Θ * x * ε v := by
      calc ∑ f, aeval c.z (c.Λ f) * B f
          = ∑ f, ∑ v ∈ S' with c.fin v = f, aeval c.z (c.Λ (c.fin v)) * (M * θ' (c.fin v) * x * ε v) := by
            refine Finset.sum_congr rfl fun f _ => ?_
            rw [hB, Finset.mul_sum]
            refine Finset.sum_congr rfl fun v frame_derivative_formula => ?_
            rw [(Finset.mem_filter.1 frame_derivative_formula).2]
        _ = ∑ v ∈ S', aeval c.z (c.Λ (c.fin v)) * (M * θ' (c.fin v) * x * ε v) :=
            Finset.sum_fiberwise_of_maps_to (fun v _ => Finset.mem_univ _) _
        _ = _ := Finset.sum_congr rfl fun v _ => by rw [h_theta_2 (c.fin v)]; ring
    have e1 : M * Θ * x = a * (Δ * U) + ∑ f, aeval c.z (c.Λ f) * B f := by
      rw [hsum, ← Finset.mul_sum]
      linear_combination ha
    have h_divides_all : ∀ f, Δ ∣ B f := fun f => by
      rw [hB]; exact Finset.dvd_sum fun v _ => ((h_extra_77.mul_right _).mul_right _).mul_right _
    have h_divisibility_5 : ∀ f, ∀ ψ ∈ c.use f, Δ * U ∣ B f * aeval c.z (c.μ f ψ) := by
      intro f ψ hψ
      rw [hB]; dsimp only
      rw [Finset.sum_mul]
      refine Finset.dvd_sum fun v frame_derivative_formula => ?_
      obtain ⟨hv1, rfl⟩ := Finset.mem_filter.1 frame_derivative_formula
      exact h_special_eigvec v hv1 ψ hψ
    have delta_u_ne_zero : Δ * U ≠ 0 := mul_ne_zero hΔ h_bound_49
    choose cf hcf using fun f => hR F (B f) (Δ * U) delta_u_ne_zero
    refine ⟨Δ * a + ∑ f, cf f * Δ * aeval c.z (c.Λ f), fun f => B f - cf f * (Δ * U), ?_, ?_, fun f => ⟨?_, ?_, ?_⟩⟩
    · have e2 : ∑ f, (B f - cf f * (Δ * U)) * aeval c.z (c.Λ f) =
          ∑ f, aeval c.z (c.Λ f) * B f - (∑ f, cf f * Δ * aeval c.z (c.Λ f)) * U := by
        rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun f _ => by ring
      rw [e2, e1]; ring
    · exact dvd_add (dvd_mul_right _ _) (Finset.dvd_sum fun f _ => (dvd_mul_left Δ (cf f)).mul_right _)
    · exact dvd_sub (h_divides_all f) ((dvd_mul_right Δ U).mul_left _)
    · have hb1 : 1 ≤ approximation_constant F * Real.exp (log_house Δ + log_house U) := by
        have log_house_bound_16 : 0 ≤ log_house U := Real.log_nonneg (le_max_left _ _)
        have := Real.one_le_exp (add_nonneg log_house_nonneg log_house_bound_16)
        nlinarith
      have intertwining_structured_decomposition_partition_3 : ∀ w : InfinitePlace F, w ((B f - cf f * (Δ * U) : 𝓞 F) : F) ≤
          approximation_constant F * Real.exp (log_house Δ + log_house U) := by
        intro w
        refine (hcf f w).trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
        refine (bounded_height_framework.algebraic_number_theory_minkowski.quotient_etale_pderiv_vanishing.matrix_step_function_data_structure.infinite_place_height_bounds.infinite_place_bound_by_mahler_measure w (Δ * U)).trans ?_
        exact Real.exp_le_exp.2 ((bounded_height_framework.algebraic_number_theory_minkowski.quotient_etale_pderiv_vanishing.height_submultiplicative_main F Δ U).1)
      have h1 := bounded_height_framework.algebraic_number_theory_minkowski.quotient_etale_pderiv_vanishing.matrix_step_function_data_structure.infinite_place_height_bounds.log_bound_from_infinite_place_bound _ hb1 intertwining_structured_decomposition_partition_3
      rw [Real.log_mul (by linarith) (Real.exp_pos _).ne', Real.log_exp] at h1
      have h2 : Real.log (approximation_constant F) ≤ minkowski_log_constant F := by
        unfold bounded_height_framework.algebraic_number_theory_minkowski.quotient_etale_pderiv_vanishing.matrix_step_function_data_structure.minkowski_log_constant
        exact Real.log_le_log (by linarith) (by linarith)
      linarith
    · intro ψ hψ
      rw [sub_mul]
      exact dvd_sub (h_divisibility_5 f ψ hψ) ((dvd_mul_left (Δ * U) (cf f)).mul_right _)

end bounded_height_framework.Flat
