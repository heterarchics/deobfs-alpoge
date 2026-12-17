module
public import Proofs.valuation_approximation_series

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.gaussian_theta_transformations.smooth_frame_approximation_height_bounds.valuation_power_series_derivations
open NumberField IsDedekindDomain
open scoped WithZero nonZeroDivisors

theorem main_result_internal (hT : power_series_ring_homomorphism_existence) (hG : valuation_multiplicative_valuation_power_series_derivations) (hD : subring_divisibility_property) : valuation_power_series_derivations := by
  intro hU L K _ _ _ _ g l E w R u D ev hl h_log_height_9 hu fraction_surj hfin hR aeval_homogeneous_scaling_independence_valuation h_dual_deriv_2 hstab
  obtain ⟨τ, div_mul_cancel_2, h_bool_weight, h_mid⟩ := hT L K g l E w R u D ev hl h_log_height_9 hR aeval_homogeneous_scaling_independence_valuation h_dual_deriv_2 hstab
  have hR' : ∀ c : L, w.valuation L c ≤ 1 → algebraMap L K c ∈ R := fun c hc => (hR c hc).1
  have hlv : w.valuation L (l : L) < 1 := by
    simpa using (w.valuation_lt_one_iff_mem (l : 𝓞 L)).2 h_log_height_9
  have h_last_bound_2 : (l : L) ≠ 0 := Nat.cast_ne_zero.2 hl.ne_zero
  have h_log_bound_3 : (l : L) ^ (E + 2) ≠ 0 := pow_ne_zero _ h_last_bound_2
  let e : Fin g → (w.valuation L).integer := fun i => ⟨ev (u i), aeval_homogeneous_scaling_independence_valuation _⟩
  let U : Fin g → R := fun i => u i - valuation_ring_hom_valuation_power_series_derivations R _ hR' (e i)
  let T : Fin g → K := fun i => ((u i : K) - algebraMap L K (ev (u i))) / (l : K) ^ (E + 2)
  have h_main_goal : (l : K) ^ (E + 2) = algebraMap L K ((l : L) ^ (E + 2)) := by simp
  have h_t_filter_eq : T = fun i => ((u i : K) - algebraMap L K (ev (u i))) / algebraMap L K ((l : L) ^ (E + 2)) := by
    funext i
    exact congrArg (fun d => ((u i : K) - algebraMap L K (ev (u i))) / d) h_main_goal
  have hUK : ∀ i, (U i : K) = algebraMap L K ((l : L) ^ (E + 2)) * T i := by
    intro i
    have : algebraMap L K ((l : L) ^ (E + 2)) ≠ 0 := (map_ne_zero _).2 h_log_bound_3
    simp only [U, T, h_main_goal]
    field_simp
    rfl
  have h_first_2 : ∀ i, τ (U i) = MvPowerSeries.C ((l : L) ^ (E + 2)) * MvPowerSeries.X i := by
    intro i
    have : valuation_ring_hom_valuation_power_series_derivations R _ hR' (e i) = ⟨algebraMap L K (ev (u i)), hR' _ (aeval_homogeneous_scaling_independence_valuation _)⟩ := rfl
    simp only [U, map_sub, h_bool_weight, this, div_mul_cancel_2 _ _ (aeval_homogeneous_scaling_independence_valuation _)]
    ring
  have hε : ∀ Q, τ (MvPolynomial.eval₂Hom (valuation_ring_hom_valuation_power_series_derivations R _ hR') U Q) =
      (sum_elim_scaled ((l : L) ^ (E + 2)) (Q.map (w.valuation L).integer.subtype) : MvPowerSeries (Fin g) L) :=
    eval2_hom_scale_compat R _ hR' U τ div_mul_cancel_2 _ h_first_2
  have lebesgue_cover : ∀ Q, (MvPolynomial.eval₂Hom (valuation_ring_hom_valuation_power_series_derivations R _ hR') U Q : K) =
      MvPolynomial.aeval T (sum_elim_scaled ((l : L) ^ (E + 2)) (Q.map (w.valuation L).integer.subtype)) :=
    coe_eval₂Hom R _ hR' U _ T hUK
  have halg : Algebra.IsAlgebraic (IntermediateField.adjoin L (Set.range fun i => (u i : K))) K :=
    Algebra.IsAlgebraic.of_finite _ _
  have hinj : ∀ r : R, r ≠ 0 → τ r ≠ 0 := fun r hr =>
    tau_nonzero_on_nonzero w R hR' hD u e halg τ h_log_bound_3 hε hr
  let ν := valuation_from_power_series τ hlv h_mid hG
  have hS : nonZeroDivisors R ≤ ν.supp.primeCompl := by
    intro s hs
    show s ∉ ν.supp
    rw [Valuation.mem_supp_iff]
    intro h0
    exact hinj s (nonZeroDivisors.ne_zero hs) ((valuation_exponent_valid hlv (h_mid s)).lift_eq_zero_iff.1 h0)
  let h_valuation_8 := ν.extendToLocalization hS K
  have h_val_approx : ∀ r : R, h_valuation_8 (r : K) = holds_valuation_approximation_3 (w.valuation L) (τ r) := fun r =>
    ν.extendToLocalization_apply_map_apply hS K r
  have complex_sign_to_zmod2 := valuation_extension_on_integral_elements w R τ h_valuation_8 h_val_approx hR' div_mul_cancel_2
  have homogeneous_scaling_identity : ∀ P : MvPolynomial (Fin g) L, ∃ k₀ : ℕ, ∀ k ≥ k₀, ∃ z : R, (z : K) =
      algebraMap L K ((l : L) ^ k) * MvPolynomial.aeval T P ∧
        τ z = MvPowerSeries.C ((l : L) ^ k) * (P : MvPowerSeries (Fin g) L) := by
    intro P
    obtain ⟨k₀, hk⟩ := valuation_divisibility_by_power (w.valuation L) hlv h_log_bound_3 P
    refine ⟨k₀, fun k hk' => ?_⟩
    obtain ⟨Q, hQ⟩ := hk k hk'
    refine ⟨MvPolynomial.eval₂Hom (valuation_ring_hom_valuation_power_series_derivations R _ hR') U Q, ?_, ?_⟩
    · rw [lebesgue_cover, hQ, map_mul, MvPolynomial.aeval_C]
    · rw [hε, hQ, MvPolynomial.coe_mul, MvPolynomial.coe_C]
  have height_one_integral_cond := approximation_property_of_valuation w R τ h_valuation_8 h_val_approx T h_last_bound_2 complex_sign_to_zmod2 homogeneous_scaling_identity
  have hequiv := Valuation.isEquiv_valuation_valuationSubring h_valuation_8
  have h_main_17 : AlgebraicIndependent L T := by
    rw [h_t_filter_eq]
    exact alg_indep_affine_transform hu _ h_log_bound_3
  have hTfin : FiniteDimensional (IntermediateField.adjoin L (Set.range T)) K := by
    rw [h_t_filter_eq, adjoin_affine_transform_eq _ _ h_log_bound_3]
    exact hfin
  have h_intro_32 : height_one_spectrum_integral_condition w T h_valuation_8.valuationSubring := by
    intro P
    rw [Valuation.mem_valuationSubring_iff]
    constructor
    · intro h d
      rw [← MvPolynomial.coeff_coe]
      exact ((height_one_integral_cond P).1 d).trans h
    · intro h
      obtain ⟨α, hα⟩ := (height_one_integral_cond P).2
      rw [← hα, MvPolynomial.coeff_coe]
      exact h α
  have eval_cons_eq_x : ∀ x : K, ∃ c : L, h_valuation_8.valuationSubring.valuation x =
      h_valuation_8.valuationSubring.valuation (algebraMap L K c) := by
    intro x
    obtain ⟨c, hc⟩ := valuation_surjectivity_onto_fraction_ring w R τ h_valuation_8 h_val_approx hlv h_mid hinj complex_sign_to_zmod2 x
    exact ⟨c, hequiv.val_eq.1 hc⟩
  have hres : ∀ x ∈ h_valuation_8.valuationSubring, ∃ q : Polynomial K, (∀ i, q.coeff i ∈ h_valuation_8.valuationSubring ∧
      q.coeff i ∈ IntermediateField.adjoin L (Set.range T)) ∧
      h_valuation_8.valuationSubring.valuation (q.eval x) < 1 ∧
        h_valuation_8.valuationSubring.valuation (q.derivative.eval x) = 1 := by
    intro x hx
    rw [Valuation.mem_valuationSubring_iff] at hx
    obtain ⟨B, A, b, hb, hB, hA, hlt⟩ :=
      lattice_shift_surjection w R τ h_valuation_8 h_val_approx hlv h_mid hinj complex_sign_to_zmod2 T height_one_integral_cond h_last_bound_2 homogeneous_scaling_identity hx
    have hvb : w.valuation L b ≠ 0 := (Valuation.ne_zero_iff _).2 hb
    have h_derivative_bound_2 : algebraMap L K b ≠ 0 := (map_ne_zero _).2 hb
    let β := MvPolynomial.aeval T B / algebraMap L K b
    let α' := MvPolynomial.aeval T A / algebraMap L K b
    have hβ : h_valuation_8 β = 1 := by
      simp only [β, map_div₀, hB, complex_sign_to_zmod2]
      exact div_self hvb
    have hα' : h_valuation_8 α' ≤ 1 := by
      simp only [α', map_div₀, complex_sign_to_zmod2]
      exact (div_le_one₀ (zero_lt_iff.2 hvb)).2 hA
    have hmem : ∀ P, MvPolynomial.aeval T P / algebraMap L K b ∈ IntermediateField.adjoin L (Set.range T) :=
      fun P => div_mem (polynomial_evaluation_in_adjoin T P) (IntermediateField.algebraMap_mem _ _)
    refine ⟨Polynomial.C β * Polynomial.X - Polynomial.C α', fun i => ?_, ?_, ?_⟩
    · rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
      split_ifs with h1 h0
      · omega
      · rw [sub_zero]
        exact ⟨(Valuation.mem_valuationSubring_iff _ _).2 hβ.le, hmem B⟩
      · rw [zero_sub]
        exact ⟨neg_mem ((Valuation.mem_valuationSubring_iff _ _).2 hα'), neg_mem (hmem A)⟩
      · rw [sub_zero]
        exact ⟨zero_mem _, zero_mem _⟩
    · simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      apply (Valuation.isEquiv_iff_val_lt_one.1 hequiv).1
      have : β * x - α' = (MvPolynomial.aeval T B * x - MvPolynomial.aeval T A) / algebraMap L K b := by
        simp only [β, α']
        ring
      rw [this, map_div₀, complex_sign_to_zmod2]
      exact (div_lt_one₀ (zero_lt_iff.2 hvb)).2 hlt
    · simp only [Polynomial.derivative_sub, Polynomial.derivative_C_mul_X, Polynomial.derivative_C, sub_zero,
        Polynomial.eval_C]
      exact (Valuation.isEquiv_iff_val_eq_one.1 hequiv).1 hβ
  obtain ⟨O', -, eventually_near_zero⟩ := hU L K g w h_valuation_8.valuationSubring T h_main_17 hTfin h_intro_32 eval_cons_eq_x hres
  exact ⟨O', eventually_near_zero⟩

end bounded_height_framework_2.gaussian_theta_transformations.smooth_frame_approximation_height_bounds.valuation_power_series_derivations
