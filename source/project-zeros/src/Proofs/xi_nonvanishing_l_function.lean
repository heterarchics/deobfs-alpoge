module

public import Proofs.positive_type_character
public import Proofs.gamma_factor_decomposition
public import Proofs.artin_l_function_extension
public import Proofs.gamma_function_nonzero
public import Proofs.galois_dedekind_zeta_2
public import Proofs.galois_spectrum_summability

@[expose] public section

namespace spectral_character_approximation.l_function_analytic

open NumberField Complex

variable {M : Type} [Field M] [NumberField M] [IsGalois ℚ M]

theorem xi_nonvanishing_l_function_analytic (hH : Hecke_functional_equation_and_growth) (hR : Artin_from_Hecke) (one_point_weighted_sum_probabilistic_independence_bounds : dedekind_functional_equation)
    (h_poly_identity : additive_combinatorics_sieve.generalized_rh_at_half) (h_weighted_homog_sum : induced_character_power_sum) (H : Subgroup Gal(M/ℚ)) (ψ : H →* ℂˣ) (F : ℂ → ℂ) (hF : Differentiable ℂ F)
    (factorization_eq_2 : ∀ s : ℂ, 1 < s.re → F s = (s - 1) ^ character_triviality_indicator ψ * Complex.exp (L_function_series (induced_character H ψ) s))
    (φ : M →+* ℂ) (τ : Gal(M/ℚ)) (hτ : ComplexEmbedding.IsConj φ τ) (a b : ℕ)
    (ha : (a : ℂ) = (induced_character H ψ 1 + induced_character H ψ τ) / 2)
    (hb : (b : ℂ) = (induced_character H ψ 1 - induced_character H ψ τ) / 2) (Ξ : ℂ → ℂ) (h_stabilizer_36 : Differentiable ℂ Ξ)
    (h_xi_product_formula : ∀ s : ℂ, 0 < s.re → Ξ s = s ^ character_triviality_indicator ψ * Gammaℝ s ^ a * Gammaℝ (s + 1) ^ b * F s) :
    ∀ s : ℂ, s.re ≠ 1 / 2 → Ξ s ≠ 0 := by
  intro s hs
  classical
  have hfin : ψ ^ Nat.card H = 1 := by
    refine MonoidHom.ext fun h => ?_
    rw [MonoidHom.pow_apply, ← map_pow, pow_card_eq_one', map_one, MonoidHom.one_apply]
  have hn : 0 < orderOf ψ :=
    orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨_, Nat.card_pos, hfin⟩)
  have hcont := fun j : ℕ => arthin_l_function_entire_extension hH hR H (ψ ^ j)
  choose computable_predicate_equivalences h_scaled_product_cont h_cont_equiv _ using hcont
  have hxi := fun j : ℕ => gamma_factor_decomposition hH hR H (ψ ^ j) (computable_predicate_equivalences j) (h_scaled_product_cont j) (h_cont_equiv j) φ τ hτ
  choose transition_matrix_e7_padic_matrix_and_dense_action commutator_maps_B_to_L haj hbj h_commutator_bound h_extra_42 choose_maps using hxi
  obtain ⟨M', residue_field_alg_inst, iN, exp_nilpotent_intertiner, hA', hB'⟩ :=
    zeta_functional_equation.dedekind_zeta_functional_equation_zeta_functional_equation hR (ψ.ker.map H.subtype) φ τ hτ
  obtain ⟨index_map_x, neg_varpi_le_xi, tau_is_symm, coroot_commutes_with_other_e⟩ := one_point_weighted_sum_probabilistic_independence_bounds M'
  have hnz := zeta_functional_equation.completed_zeta_nonzero_off_critical_line M' (h_poly_identity M') index_map_x neg_varpi_le_xi tau_is_symm coroot_commutes_with_other_e
  have hP1 : ∀ g, ∑ j ∈ Finset.range (orderOf ψ), induced_character H (ψ ^ j) g =
      induced_character (ψ.ker.map H.subtype) (1 : (ψ.ker.map H.subtype) →* ℂˣ) g :=
    fun g => h_weighted_homog_sum _ H ψ g
  have h_sum_eq_zero_2 : ∑ j ∈ Finset.range (orderOf ψ), character_triviality_indicator (ψ ^ j) = 1 := by
    rw [Finset.sum_eq_single 0]
    · simp [character_triviality_indicator]
    · intro j hj hj0
      simp only [character_triviality_indicator, if_neg (pow_ne_one_of_lt_orderOf hj0 (Finset.mem_range.mp hj))]
    · intro h; exact absurd (Finset.mem_range.mpr hn) h
  have sum_swap : ∑ j ∈ Finset.range (orderOf ψ), transition_matrix_e7_padic_matrix_and_dense_action j = InfinitePlace.nrRealPlaces M' + InfinitePlace.nrComplexPlaces M' := by
    have h : ((∑ j ∈ Finset.range (orderOf ψ), transition_matrix_e7_padic_matrix_and_dense_action j : ℕ) : ℂ) =
        ((InfinitePlace.nrRealPlaces M' + InfinitePlace.nrComplexPlaces M' : ℕ) : ℂ) := by
      rw [hA', Nat.cast_sum]
      simp only [haj, ← Finset.sum_div, Finset.sum_add_distrib, hP1]
    exact_mod_cast h
  have h_sum_mult_log : ∑ j ∈ Finset.range (orderOf ψ), commutator_maps_B_to_L j = InfinitePlace.nrComplexPlaces M' := by
    have h : ((∑ j ∈ Finset.range (orderOf ψ), commutator_maps_B_to_L j : ℕ) : ℂ) = ((InfinitePlace.nrComplexPlaces M' : ℕ) : ℂ) := by
      rw [hB', Nat.cast_sum]
      simp only [hbj, ← Finset.sum_div, Finset.sum_sub_distrib, hP1]
    exact_mod_cast h
  have H_product_rule : ∀ z : ℂ, 1 < z.re → ∏ j ∈ Finset.range (orderOf ψ), h_commutator_bound j z =
      z * (z - 1) * Gammaℝ z ^ InfinitePlace.nrRealPlaces M' * Gammaℂ z ^ InfinitePlace.nrComplexPlaces M' *
        dedekindZeta M' z := by
    intro z hz
    have norm_nonneg_z : 0 < z.re := by linarith
    rw [Finset.prod_congr rfl (fun j _ => choose_maps j z norm_nonneg_z)]
    simp only [h_cont_equiv _ z hz, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    rw [← Complex.exp_sum]
    have nonvanishing_log_representation : ∑ j ∈ Finset.range (orderOf ψ), L_function_series (induced_character H (ψ ^ j)) z =
        L_function_series (induced_character (ψ.ker.map H.subtype) (1 : (ψ.ker.map H.subtype) →* ℂˣ)) z := by
      have := galois_l_function.full_series_linear_in_coefficients (Finset.range (orderOf ψ)) (fun _ => (1 : ℂ))
        (fun j => induced_character H (ψ ^ j)) hz
      simp only [one_mul] at this
      rw [← this]
      congr 1
      funext g
      exact hP1 g
    rw [h_sum_eq_zero_2, sum_swap, h_sum_mult_log, nonvanishing_log_representation, exp_nilpotent_intertiner z hz, ← Complex.Gammaℝ_mul_Gammaℝ_add_one, mul_pow,
      pow_add]
    ring
  have moller_character_formula : ((|(discr M' : ℝ)| : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (abs_ne_zero.mpr (Int.cast_ne_zero.mpr (discr_ne_zero M')))
  have h_divides_2 : Differentiable ℂ (fun z => ∏ j ∈ Finset.range (orderOf ψ), h_commutator_bound j z) :=
    by
      have h := Differentiable.finset_prod (u := Finset.range (orderOf ψ)) (fun j _ => h_extra_42 j)
      convert h using 1
      funext z
      exact (Finset.prod_apply z _ _).symm
  have h_log_height_bound_8 : Differentiable ℂ (fun z => (∏ j ∈ Finset.range (orderOf ψ), h_commutator_bound j z) *
      Complex.exp (Complex.log ((|(discr M' : ℝ)| : ℝ) : ℂ) * (z / 2))) :=
    h_divides_2.mul ((differentiable_const _).mul (differentiable_id.div_const 2)).cexp
  have hopen : IsOpen {z : ℂ | (1 : ℝ) < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have h2 : (2 : ℂ) ∈ {z : ℂ | (1 : ℝ) < z.re} := by
    show (1 : ℝ) < (2 : ℂ).re
    norm_num
  have h_deriv_eq : (fun z => (∏ j ∈ Finset.range (orderOf ψ), h_commutator_bound j z) *
      Complex.exp (Complex.log ((|(discr M' : ℝ)| : ℝ) : ℂ) * (z / 2))) = index_map_x := by
    refine AnalyticOnNhd.eq_of_eventuallyEq (fun z _ => h_log_height_bound_8.analyticAt z)
      (fun z _ => neg_varpi_le_xi.analyticAt z) (Filter.eventually_of_mem (hopen.mem_nhds h2) ?_)
    intro z hz
    have hz' : 1 < z.re := hz
    beta_reduce
    rw [coroot_commutes_with_other_e z hz', H_product_rule z hz', Complex.cpow_def_of_ne_zero moller_character_formula]
    ring
  have hPs : ∏ j ∈ Finset.range (orderOf ψ), h_commutator_bound j s ≠ 0 := by
    intro h0
    apply hnz s hs
    rw [← congrFun h_deriv_eq s]
    simp only [h0, zero_mul]
  obtain ⟨ring_int_embedding, hj0⟩ : ∃ ring_int_embedding, ring_int_embedding = 1 % orderOf ψ := ⟨_, rfl⟩
  have h_mu_ne_zero : ring_int_embedding ∈ Finset.range (orderOf ψ) := by
    rw [hj0]; exact Finset.mem_range.mpr (Nat.mod_lt _ hn)
  have h_abs_val_pos : ψ ^ ring_int_embedding = ψ := by rw [hj0, pow_mod_orderOf, pow_one]
  have h_last_hyp_3 : h_commutator_bound ring_int_embedding s ≠ 0 := Finset.prod_ne_zero_iff.mp hPs ring_int_embedding h_mu_ne_zero
  have h_a_eq_theta_plus_one : transition_matrix_e7_padic_matrix_and_dense_action ring_int_embedding = a := by
    have h := haj ring_int_embedding
    rw [h_abs_val_pos, ← ha] at h
    exact_mod_cast h
  have rank_composition_eq : commutator_maps_B_to_L ring_int_embedding = b := by
    have h := hbj ring_int_embedding
    rw [h_abs_val_pos, ← hb] at h
    exact_mod_cast h
  have q_exists : Ξ = h_commutator_bound ring_int_embedding := by
    refine AnalyticOnNhd.eq_of_eventuallyEq (fun z _ => h_stabilizer_36.analyticAt z)
      (fun z _ => (h_extra_42 ring_int_embedding).analyticAt z) (Filter.eventually_of_mem (hopen.mem_nhds h2) ?_)
    intro z hz
    have hz' : 1 < z.re := hz
    rw [h_xi_product_formula z (by linarith), choose_maps ring_int_embedding z (by linarith), factorization_eq_2 z hz', h_cont_equiv ring_int_embedding z hz', h_abs_val_pos, h_a_eq_theta_plus_one, rank_composition_eq]
  rw [q_exists]
  exact h_last_hyp_3

end spectral_character_approximation.l_function_analytic
