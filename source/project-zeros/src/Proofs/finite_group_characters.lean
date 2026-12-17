module

public import Proofs.artin_l_function_extension
public import Proofs.gamma_factor_decomposition
public import Proofs.xi_nonvanishing_l_function
public import Proofs.zeta_log_derivative_2
public import Proofs.frobenius_density_summability
public import Proofs.galois_spectrum_summability

@[expose] public section

namespace spectral_character_approximation.l_function_analytic.finite_group_character_orthogonality

open NumberField Complex

theorem unit_group_char_norm_eq_one {H : Type*} [Group H] [Finite H] (ψ : H →* ℂˣ) (h : H) :
    ‖(ψ h : ℂ)‖ = 1 := by
  have h1 : (ψ h : ℂ) ^ orderOf h = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← map_pow, pow_orderOf_eq_one, map_one, Units.val_one]
  have h2 : ‖(ψ h : ℂ)‖ ^ orderOf h = 1 := by rw [← norm_pow, h1, norm_one]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (orderOf_pos h).ne').1 h2

theorem characters_finite (H : Type*) [Group H] [Finite H] : Finite (H →* ℂˣ) := by
  have : NeZero (Nat.card H) := ⟨Nat.card_pos.ne'⟩
  let S := rootsOfUnity (Nat.card H) ℂ
  have : Finite (H →* S) := .of_injective _ DFunLike.coe_injective
  refine .of_surjective S.subtype.comp fun f => ?_
  have hS (a : H) : f a ∈ S := by
    rw [_root_.mem_rootsOfUnity, ← map_pow, pow_card_eq_one', map_one]
  exact ⟨.codRestrict f S hS, MonoidHom.ext fun _ => by simp⟩

@[instance_reducible]
noncomputable def finite_group_subgroup_fintype (G : Type*) [Group G] [Finite G] : Fintype (Subgroup G) :=
  haveI : Finite (Subgroup G) :=
    Finite.of_injective (fun H : Subgroup G => (H : Set G)) SetLike.coe_injective
  Fintype.ofFinite _

@[instance_reducible]
noncomputable def finite_group_char_fintype (H : Type*) [Group H] [Finite H] : Fintype (H →* ℂˣ) :=
  haveI := characters_finite H
  Fintype.ofFinite _

attribute [local instance] finite_group_subgroup_fintype finite_group_char_fintype

section variable_index_type_variable_indexing_and_evaluation

variable {G : Type*} [Group G] [Fintype G]

open scoped Classical in
noncomputable def cyclic_char_conj_div_card (σ : G) (k : Σ H : Subgroup G, (H →* ℂˣ)) : ℂ :=
  if h : σ ∈ k.1 ∧ k.1 = Subgroup.zpowers σ then
    starRingEnd ℂ (k.2 ⟨σ, h.1⟩ : ℂ) / (Fintype.card G : ℂ) else 0

theorem cyclic_char_conj_inv_eq_star (σ : G) (k : Σ H : Subgroup G, (H →* ℂˣ)) :
    cyclic_char_conj_div_card σ⁻¹ k = starRingEnd ℂ (cyclic_char_conj_div_card σ k) := by
  obtain ⟨H, ψ⟩ := k
  by_cases h : σ ∈ H ∧ H = Subgroup.zpowers σ
  · have h' : σ⁻¹ ∈ H ∧ H = Subgroup.zpowers σ⁻¹ :=
      ⟨H.inv_mem h.1, h.2.trans Subgroup.zpowers_inv.symm⟩
    have he : (⟨σ⁻¹, h'.1⟩ : H) = (⟨σ, h.1⟩ : H)⁻¹ := rfl
    dsimp only [cyclic_char_conj_div_card]
    rw [dite_eq_left h, dite_eq_left h', he, map_inv, Units.val_inv_eq_inv_val,
      inv_eq_conj (unit_group_char_norm_eq_one ψ _), map_div₀, map_natCast]
  · have h' : ¬ (σ⁻¹ ∈ H ∧ H = Subgroup.zpowers σ⁻¹) := fun h' =>
      h ⟨by simpa using H.inv_mem h'.1, h'.2.trans Subgroup.zpowers_inv⟩
    dsimp only [cyclic_char_conj_div_card]
    rw [dite_eq_right h, dite_eq_right h', map_zero]

theorem cyclic_char_sum_rewrite (σ : G) (g : (Σ H : Subgroup G, (H →* ℂˣ)) → ℂ) :
    ∑ k, cyclic_char_conj_div_card σ k * g k = ∑ ψ : Subgroup.zpowers σ →* ℂˣ,
      starRingEnd ℂ (ψ ⟨σ, Subgroup.mem_zpowers σ⟩ : ℂ) / (Fintype.card G : ℂ) * g ⟨_, ψ⟩ := by
  rw [Fintype.sum_sigma, Finset.sum_eq_single (Subgroup.zpowers σ)]
  · refine Finset.sum_congr rfl fun ψ _ => ?_
    dsimp only [cyclic_char_conj_div_card]
    rw [dite_eq_left ⟨Subgroup.mem_zpowers σ, rfl⟩]
  · intro H _ hH
    refine Finset.sum_eq_zero fun ψ _ => ?_
    dsimp only [cyclic_char_conj_div_card]
    rw [dite_eq_right fun h => hH h.2, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem cyclic_char_orthogonality (σ : G) :
    ∑ ψ : Subgroup.zpowers σ →* ℂˣ,
      starRingEnd ℂ (ψ ⟨σ, Subgroup.mem_zpowers σ⟩ : ℂ) * (character_triviality_indicator ψ : ℂ) = 1 := by
  rw [Finset.sum_eq_single 1]
  · simp [character_triviality_indicator]
  · intro ψ _ h
    simp [character_triviality_indicator, h]
  · intro h
    exact absurd (Finset.mem_univ _) h

end variable_index_type_variable_indexing_and_evaluation

theorem conjugation_invariant_function_fourier_identity {G : Type} [Group G] [Fintype G] (h_param_scheme : column_orthogonality) (hMI : induced_character_orthogonality)
    (σ : G) (D : G → ℂ) (hD : ∀ x, D (x * σ * x⁻¹) = D σ) :
    ∑ ψ : Subgroup.zpowers σ →* ℂˣ, starRingEnd ℂ (ψ ⟨σ, Subgroup.mem_zpowers σ⟩ : ℂ) *
      ∑ g, induced_character (Subgroup.zpowers σ) ψ g * D g = (Fintype.card G : ℂ) * D σ := by
  have hN : (Nat.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  have h1 : ∀ g, (∑ ψ : Subgroup.zpowers σ →* ℂˣ,
      starRingEnd ℂ (ψ ⟨σ, Subgroup.mem_zpowers σ⟩ : ℂ) * induced_character (Subgroup.zpowers σ) ψ g) * D g =
      (∑ ψ : Subgroup.zpowers σ →* ℂˣ,
      starRingEnd ℂ (ψ ⟨σ, Subgroup.mem_zpowers σ⟩ : ℂ) * induced_character (Subgroup.zpowers σ) ψ g) * D σ := by
    intro g
    have hW := h_param_scheme G σ g
    rw [finsum_eq_sum_of_fintype] at hW
    rw [hW]
    split_ifs with h
    · obtain ⟨x, hx⟩ := isConj_iff.1 h
      rw [← hx, hD]
    · rw [zero_mul, zero_mul]
  have hsplit : ∀ ψ : Subgroup.zpowers σ →* ℂˣ, ∑ g, induced_character (Subgroup.zpowers σ) ψ g =
      (Nat.card G : ℂ) * ((Nat.card G : ℂ)⁻¹ * ∑ g, induced_character (Subgroup.zpowers σ) ψ g) := fun ψ => by
    rw [← mul_assoc, mul_inv_cancel₀ hN, one_mul]
  have hsum : ∑ ψ : Subgroup.zpowers σ →* ℂˣ, starRingEnd ℂ (ψ ⟨σ, Subgroup.mem_zpowers σ⟩ : ℂ) *
      ∑ g, induced_character (Subgroup.zpowers σ) ψ g = (Fintype.card G : ℂ) := by
    rw [Finset.sum_eq_single 1]
    · rw [hsplit 1, hMI G, ite_eq_left rfl]
      simp [Nat.card_eq_fintype_card]
    · intro ψ _ h
      rw [hsplit ψ, hMI G, ite_eq_right h, mul_zero, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h
  calc ∑ ψ : Subgroup.zpowers σ →* ℂˣ, starRingEnd ℂ (ψ ⟨σ, Subgroup.mem_zpowers σ⟩ : ℂ) *
        ∑ g, induced_character (Subgroup.zpowers σ) ψ g * D g
      = ∑ g, (∑ ψ : Subgroup.zpowers σ →* ℂˣ, starRingEnd ℂ (ψ ⟨σ, Subgroup.mem_zpowers σ⟩ : ℂ) *
          induced_character (Subgroup.zpowers σ) ψ g) * D g := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        simp only [mul_assoc]
    _ = ∑ g, (∑ ψ : Subgroup.zpowers σ →* ℂˣ, starRingEnd ℂ (ψ ⟨σ, Subgroup.mem_zpowers σ⟩ : ℂ) *
          induced_character (Subgroup.zpowers σ) ψ g) * D σ := Finset.sum_congr rfl fun g _ => h1 g
    _ = (∑ ψ : Subgroup.zpowers σ →* ℂˣ, starRingEnd ℂ (ψ ⟨σ, Subgroup.mem_zpowers σ⟩ : ℂ) *
          ∑ g, induced_character (Subgroup.zpowers σ) ψ g) * D σ := by
        rw [← Finset.sum_mul, Finset.sum_comm]
        simp only [Finset.mul_sum]
    _ = (Fintype.card G : ℂ) * D σ := by rw [hsum]

theorem char_val_zero_or_one {H : Type*} [Group H] (ψ : H →* ℂˣ) : character_triviality_indicator ψ = 0 ∨ character_triviality_indicator ψ = 1 := by
  unfold character_triviality_indicator
  split_ifs <;> simp

theorem log_deriv_product_rule_finite_group_character_orthogonality {F E L : ℂ → ℂ} {L' s : ℂ} {t : ℕ} (ht : t = 0 ∨ t = 1) (hs : 1 < s.re)
    (hL : HasDerivAt L L' s) (hE : DifferentiableAt ℂ E s) (h_e_eq_zero : E s ≠ 0)
    (hF : ∀ z : ℂ, 1 < z.re → F z = (z - 1) ^ t * Complex.exp (L z)) :
    deriv (fun z => F z * E z) s / (F s * E s) = (t : ℂ) / (s - 1) + L' + deriv E s / E s := by
  have hs1 : s - 1 ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith
  have hX : Complex.exp (L s) ≠ 0 := Complex.exp_ne_zero _
  have hU : (fun z => F z * E z) =ᶠ[nhds s]
      fun z => (z - 1) ^ t * Complex.exp (L z) * E z := by
    have : ∀ᶠ z in nhds s, 1 < z.re :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs
    filter_upwards [this] with z hz
    rw [hF z hz]
  have hd := ((((hasDerivAt_id s).sub_const 1).pow t).mul hL.cexp).mul hE.hasDerivAt
  rw [(hd.congr_of_eventuallyEq hU).deriv, hF s hs]
  simp only [Pi.pow_apply, Pi.mul_apply, id]
  rcases ht with rfl | rfl
  · simp only [pow_zero, Nat.cast_zero, zero_mul, zero_add, one_mul, zero_div]
    field_simp
  · simp only [pow_one, Nat.cast_one, one_mul, mul_one, Nat.sub_self, pow_zero]
    field_simp

variable {M : Type} [Field M] [NumberField M] [IsGalois ℚ M]

theorem ring_hom_to_complex_is_galois_conj (φ : M →+* ℂ) : ∃ τ : Gal(M/ℚ), ComplexEmbedding.IsConj φ τ := by
  by_cases h : ComplexEmbedding.IsReal φ
  · exact ⟨1, ComplexEmbedding.isConj_one_iff.2 h⟩
  · refine InfinitePlace.exists_isConj_of_isRamified (k := ℚ) ?_
    rw [InfinitePlace.isRamified_iff]
    exact ⟨InfinitePlace.isComplex_mk_iff.2 h,
      InfinitePlace.isReal_iff.2 (ComplexEmbedding.isReal_iff.2 (Subsingleton.elim _ _))⟩

end spectral_character_approximation.l_function_analytic.finite_group_character_orthogonality

namespace spectral_character_approximation.l_function_analytic

open NumberField Complex finite_group_character_orthogonality

attribute [local instance] finite_group_character_orthogonality.finite_group_subgroup_fintype finite_group_character_orthogonality.finite_group_char_fintype

variable {M : Type} [Field M] [NumberField M] [IsGalois ℚ M]

theorem existence_of_structured_object_under_hecke_hypotheses (hH : Hecke_functional_equation_and_growth) (hR : Artin_from_Hecke) (one_point_weighted_sum_probabilistic_independence_bounds : dedekind_functional_equation)
    (h_poly_identity : additive_combinatorics_sieve.generalized_rh_at_half) (h_weighted_homog_sum : induced_character_power_sum) (h_param_scheme : column_orthogonality) (hMI : induced_character_orthogonality) :
    Nonempty (analytic_input_data (additive_combinatorics_sieve.arith_frob_density M)) := by
  choose F h_exists_f_2 factorization_eq_2 complex_valued_function bounded_equivalence_extension h_norm_bound_9 using fun k : Σ H : Subgroup Gal(M/ℚ), (H →* ℂˣ) =>
    arthin_l_function_entire_extension hH hR k.1 k.2
  choose E hE using fun k : Σ H : Subgroup Gal(M/ℚ), (H →* ℂˣ) =>
    galois_l_function.log_deriv_decomposition_with_E hR k.1 k.2
  choose disc_formula h_e_eq_zero h_place_product choose_witness h_trans_3 using hE
  choose extend_graph_with_multiplicities h_sum_elim_comp using h_place_product
  choose pi_form_sum h_ce_upper h_pi_form_sum using choose_witness
  choose group_action_orbit_separation orbit_separation_2 using fun k : Σ H : Subgroup Gal(M/ℚ), (H →* ℂˣ) =>
    galois_l_function.full_series_uniformly_bounded (induced_character k.1 k.2)
  obtain ⟨φ⟩ := (inferInstance : Nonempty (M →+* ℂ))
  obtain ⟨τ, hτ⟩ := ring_hom_to_complex_is_galois_conj φ
  have ideal_restriction_norm_bound : ∀ k (t : ℝ), Real.exp (-group_action_orbit_separation k) * pi_form_sum k ≤ ‖F k (2 + t * I) * E k (2 + t * I)‖ := by
    intro k t
    have hasFDeriv_re_of_hasDerivAt : (2 + t * I : ℂ).re = 2 := by simp
    rw [norm_mul, factorization_eq_2 k _ (by rw [hasFDeriv_re_of_hasDerivAt]; norm_num), norm_mul, Complex.norm_exp]
    have h1 : 1 ≤ ‖(2 + t * I - 1 : ℂ) ^ character_triviality_indicator k.2‖ := by
      rw [norm_pow]
      apply one_le_pow₀
      have h := Complex.abs_re_le_norm (2 + t * I - 1 : ℂ)
      have h' : (2 + t * I - 1 : ℂ).re = 1 := by simp; norm_num
      rw [h', abs_one] at h
      exact h
    have h2 : Real.exp (-group_action_orbit_separation k) ≤ Real.exp (L_function_series (induced_character k.1 k.2) (2 + t * I)).re := by
      apply Real.exp_le_exp.2
      have := orbit_separation_2 k (2 + t * I) (by rw [hasFDeriv_re_of_hasDerivAt])
      have := Complex.abs_re_le_norm (L_function_series (induced_character k.1 k.2) (2 + t * I))
      have := neg_abs_le (L_function_series (induced_character k.1 k.2) (2 + t * I)).re
      linarith
    have h3 := h_pi_form_sum k (2 + t * I) (by rw [hasFDeriv_re_of_hasDerivAt])
    calc Real.exp (-group_action_orbit_separation k) * pi_form_sum k
        ≤ (1 * Real.exp (L_function_series (induced_character k.1 k.2) (2 + t * I)).re) * ‖E k (2 + t * I)‖ := by
          rw [one_mul]; exact mul_le_mul h2 h3 (h_ce_upper k).le (Real.exp_pos _).le
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le)
          (norm_nonneg _)
  have nonneg_l : ∀ k, 0 < Real.exp (-group_action_orbit_separation k) * pi_form_sum k := fun k => mul_pos (Real.exp_pos _) (h_ce_upper k)
  obtain ⟨C, valuation_compat_3, hCF, h_bound_constant⟩ : ∃ C : ℝ, 0 < C ∧ (∀ k, |complex_valued_function k| * |extend_graph_with_multiplicities k| ≤ C) ∧
      ∀ k, (Real.exp (-group_action_orbit_separation k) * pi_form_sum k)⁻¹ ≤ C := by
    have hnn : ∀ k, 0 ≤ |complex_valued_function k| * |extend_graph_with_multiplicities k| + (Real.exp (-group_action_orbit_separation k) * pi_form_sum k)⁻¹ := fun k =>
      add_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (inv_nonneg.2 (nonneg_l k).le)
    have log_height_bound : ∀ k, |complex_valued_function k| * |extend_graph_with_multiplicities k| + (Real.exp (-group_action_orbit_separation k) * pi_form_sum k)⁻¹ ≤
        ∑ k, (|complex_valued_function k| * |extend_graph_with_multiplicities k| + (Real.exp (-group_action_orbit_separation k) * pi_form_sum k)⁻¹) := fun k =>
      Finset.single_le_sum (f := fun k => |complex_valued_function k| * |extend_graph_with_multiplicities k| + (Real.exp (-group_action_orbit_separation k) * pi_form_sum k)⁻¹)
        (fun k _ => hnn k) (Finset.mem_univ k)
    have hS : 0 ≤ ∑ k, (|complex_valued_function k| * |extend_graph_with_multiplicities k| + (Real.exp (-group_action_orbit_separation k) * pi_form_sum k)⁻¹) :=
      Finset.sum_nonneg fun k _ => hnn k
    refine ⟨1 + ∑ k, (|complex_valued_function k| * |extend_graph_with_multiplicities k| + (Real.exp (-group_action_orbit_separation k) * pi_form_sum k)⁻¹), by linarith,
      fun k => ?_, fun k => ?_⟩
    · have := log_height_bound k
      have := inv_nonneg.2 (nonneg_l k).le
      linarith
    · have := log_height_bound k
      have := mul_nonneg (abs_nonneg (complex_valued_function k)) (abs_nonneg (extend_graph_with_multiplicities k))
      linarith
  obtain ⟨B, hb_cast_k⟩ : ∃ B : ℝ, ∀ k, bounded_equivalence_extension k ≤ B :=
    ⟨∑ k, |bounded_equivalence_extension k|, fun k => (le_abs_self _).trans
      (Finset.single_le_sum (f := fun k => |bounded_equivalence_extension k|) (fun k _ => abs_nonneg _) (Finset.mem_univ k))⟩
  have nonvanishing_log_representation : ∀ k {s : ℂ}, 1 < s.re → deriv (fun z => F k z * E k z) s / (F k s * E k s) =
      (character_triviality_indicator k.2 : ℂ) / (s - 1) + deriv (L_function_series (induced_character k.1 k.2)) s + deriv (E k) s / E k s :=
    fun k s hs => log_deriv_product_rule_finite_group_character_orthogonality (char_val_zero_or_one k.2) hs
      (galois_l_function.full_series_has_deriv_at (induced_character k.1 k.2) hs).differentiableAt.hasDerivAt
      ((disc_formula k) s) (h_e_eq_zero k s (by linarith)) (factorization_eq_2 k)
  exact ⟨{
    idx := Σ H : Subgroup Gal(M/ℚ), (H →* ℂˣ)
    fn := fun k s => F k s * E k s
    coef := cyclic_char_conj_div_card
    C := C
    B := B
    entire_function_subalgebra := fun k => (h_exists_f_2 k).mul (disc_formula k)
    fn_ne_zero := fun k s hs => by
      obtain ⟨a, b, ha, hb, Ξ, h_stabilizer_36, h_xi_product_formula⟩ := gamma_factor_decomposition hH hR k.1 k.2 (F k) (h_exists_f_2 k) (factorization_eq_2 k) φ τ hτ
      have kernel_nonzero_2 := xi_nonvanishing_l_function_analytic hH hR one_point_weighted_sum_probabilistic_independence_bounds h_poly_identity h_weighted_homog_sum k.1 k.2 (F k) (h_exists_f_2 k) (factorization_eq_2 k) φ τ hτ a b ha hb Ξ h_stabilizer_36
        h_xi_product_formula s hs.ne'
      rw [h_xi_product_formula s (by linarith)] at kernel_nonzero_2
      exact mul_ne_zero (right_ne_zero_of_mul kernel_nonzero_2) (h_e_eq_zero k s (by linarith))
    exists_critical_growth_constant := fun k s hs => by
      have hX : (1 : ℝ) ≤ 1 + ‖s‖ := by have := norm_nonneg s; linarith
      have hF := h_norm_bound_9 k s (by linarith)
      have hE := h_sum_elim_comp k s hs
      have hp : (1 + ‖s‖) ^ bounded_equivalence_extension k ≤ (1 + ‖s‖) ^ B := Real.rpow_le_rpow_of_exponent_le hX (hb_cast_k k)
      have hp0 : 0 ≤ (1 + ‖s‖) ^ bounded_equivalence_extension k := Real.rpow_nonneg (by linarith) _
      have zero_character_bounded_denominator : 0 ≤ (1 + ‖s‖) ^ B := Real.rpow_nonneg (by linarith) _
      show ‖F k s * E k s‖ ≤ C * (1 + ‖s‖) ^ B
      rw [norm_mul]
      calc ‖F k s‖ * ‖E k s‖ ≤ (|complex_valued_function k| * (1 + ‖s‖) ^ B) * |extend_graph_with_multiplicities k| := by
            refine mul_le_mul ?_ (hE.trans (le_abs_self _)) (norm_nonneg _)
              (mul_nonneg (abs_nonneg _) zero_character_bounded_denominator)
            calc ‖F k s‖ ≤ complex_valued_function k * (1 + ‖s‖) ^ bounded_equivalence_extension k := hF
              _ ≤ |complex_valued_function k| * (1 + ‖s‖) ^ bounded_equivalence_extension k := mul_le_mul_of_nonneg_right (le_abs_self _) hp0
              _ ≤ |complex_valued_function k| * (1 + ‖s‖) ^ B := mul_le_mul_of_nonneg_left hp (abs_nonneg _)
        _ = (|complex_valued_function k| * |extend_graph_with_multiplicities k|) * (1 + ‖s‖) ^ B := by ring
        _ ≤ C * (1 + ‖s‖) ^ B := mul_le_mul_of_nonneg_right (hCF k) zero_character_bounded_denominator
    lower := fun k t => by
      show 1 / C ≤ ‖F k (2 + t * I) * E k (2 + t * I)‖
      refine le_trans ?_ (ideal_restriction_norm_bound k t)
      exact (one_div_le valuation_compat_3 (nonneg_l k)).2 (by rw [one_div]; exact h_bound_constant k)
    coef_star_symm := cyclic_char_conj_inv_eq_star
    power_series_sum_definition := fun σ s hs => by
      show HasSum _ (1 / ((Fintype.card Gal(M/ℚ) : ℂ) * (s - 1)) -
        ∑ k, cyclic_char_conj_div_card σ k * (deriv (fun z => F k z * E k z) s / (F k s * E k s)))
      convert (galois_l_function.euler_product_convergence.euler_product_summable σ hs).hasSum using 1
      change _ = dedekind_zeta_series σ s
      have hs1 : s - 1 ≠ 0 := by
        intro h
        have := congrArg Complex.re h
        simp at this
        linarith
      have hN : (Fintype.card Gal(M/ℚ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
      have hk : ∀ ψ : Subgroup.zpowers σ →* ℂˣ,
          deriv (fun z => F ⟨_, ψ⟩ z * E ⟨_, ψ⟩ z) s / (F ⟨_, ψ⟩ s * E ⟨_, ψ⟩ s) =
            (character_triviality_indicator ψ : ℂ) / (s - 1) -
              ∑ g, induced_character (Subgroup.zpowers σ) ψ g * dedekind_zeta_series g s := by
        intro ψ
        have h := h_trans_3 ⟨_, ψ⟩ s hs
        rw [nonvanishing_log_representation ⟨_, ψ⟩ hs]
        dsimp only at h ⊢
        linear_combination h
      rw [cyclic_char_sum_rewrite σ]
      simp only [hk]
      have e1 : ∑ ψ : Subgroup.zpowers σ →* ℂˣ,
          starRingEnd ℂ (ψ ⟨σ, Subgroup.mem_zpowers σ⟩ : ℂ) / (Fintype.card Gal(M/ℚ) : ℂ) *
            ((character_triviality_indicator ψ : ℂ) / (s - 1) -
              ∑ g, induced_character (Subgroup.zpowers σ) ψ g * dedekind_zeta_series g s) =
          (∑ ψ : Subgroup.zpowers σ →* ℂˣ,
            starRingEnd ℂ (ψ ⟨σ, Subgroup.mem_zpowers σ⟩ : ℂ) * (character_triviality_indicator ψ : ℂ)) /
              ((Fintype.card Gal(M/ℚ) : ℂ) * (s - 1)) -
          (∑ ψ : Subgroup.zpowers σ →* ℂˣ, starRingEnd ℂ (ψ ⟨σ, Subgroup.mem_zpowers σ⟩ : ℂ) *
            ∑ g, induced_character (Subgroup.zpowers σ) ψ g * dedekind_zeta_series g s) /
              (Fintype.card Gal(M/ℚ) : ℂ) := by
        rw [Finset.sum_div, Finset.sum_div, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun ψ _ => ?_
        field_simp
      have h2 := conjugation_invariant_function_fourier_identity h_param_scheme hMI σ (fun g => dedekind_zeta_series g s)
        (fun x => galois_l_function.conjugation_invariant σ x s)
      beta_reduce at h2
      rw [e1, cyclic_char_orthogonality, h2]
      field_simp
      ring }⟩

end spectral_character_approximation.l_function_analytic
