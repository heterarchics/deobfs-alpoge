import Proofs.hypothesis_implication_chain_2

noncomputable section

open scoped LaurentSeries
open IsLocalRing

namespace bounded_height_framework.height_bound_conjectures_2.resolution_approximation_system.zeta_function_structure.local_ring_discrete_valuation
open integral_covering_and_lifting
open HahnSeries (single)

theorem single_coeff_extract {R : Type} [CommRing R] (p : ℕ → R) (k : ℕ) (c : R) :
    gen_element_of_index_schanuel_main_existence p (single (-(k : ℤ)) c) = c * p k := by
  unfold gen_element_of_index_schanuel_main_existence
  rw [finsum_eq_single _ k]
  · rw [HahnSeries.coeff_single_same]
  · intro l hl
    rw [HahnSeries.coeff_single_of_ne (by omega), zero_mul]

theorem local_to_dvr_transfer (main_hypothesis_bundle_assembled : core_hypotheses_bundle) (embedding_structure_valuation_independence_properties : embedding_structure_sieve_bilinear_intersection_axioms) {O O' : Type} [CommRing O]
    [IsLocalRing O] [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O'] {g n : ℕ} {D : extended_curve_data O g n}
    (hD : D.good_hypotheses) (ρ : O →+* O') (hle : (maximalIdeal O).map ρ ≤ maximalIdeal O' ^ ((4 * g + 2) ^ 2 + 1))
    {Ψ : O⸨X⸩ ≃ₐ[O] O⸨X⸩} {y : ℕ → O⸨X⸩} {L : O⸨X⸩} (hΨ : graded_automorphism 1 Ψ)
    (hy : good_sequence_definition g (D.ring.map (Ψ : O⸨X⸩ →ₐ[O] O⸨X⸩)) y)
    (integrality_result : ∀ j ∈ Set.Icc (2 * g) (4 * g + 1), bounded_support_step (maximalIdeal O : Set O) (y j - single (-(j : ℤ)) 1))
    (hL : L ∈ D.ring) (hl_eq_weight_inv : Ψ L = y (2 * g)) (h_support_finite_6 : ∀ i, gen_element_of_index_schanuel_main_existence (D.val i) L ∈ maximalIdeal O) :
    ∃ (π : O') (ν : (FractionRing O')ˣ) (E : extended_curve_data (FractionRing O') g n)
      (Θ : (FractionRing O')⸨X⸩ ≃ₐ[FractionRing O'] (FractionRing O')⸨X⸩),
      π ∈ maximalIdeal O' ∧ algebraMap O' (FractionRing O') π * ν = 1 ∧ E.good_hypotheses ∧
      (D.map ((algebraMap O' (FractionRing O')).comp ρ)).matroid_isomorphism E ν Θ ∧ (∃ z, good_sequence_definition g E.ring z ∧
        ∀ j ∈ Set.Icc (2 * g) (4 * g + 1),
          coeffs_in_set_up_to_degree ((algebraMap O' (FractionRing O')).range : Set (FractionRing O')) j ((4 * g + 2) ^ 2) (z j)) ∧
      ∀ i, E.val i (2 * g) ∈ (algebraMap O' (FractionRing O')).range := by
  classical
  have hS := main_hypothesis_bundle_assembled.cells.height_with_iff
  have h_remainder_17 := main_hypothesis_bundle_assembled.cells.automorphism_ext_field
  set K' := FractionRing O'
  set σ : O →+* K' := (algebraMap O' K').comp ρ
  set M := (4 * g + 2) ^ 2
  obtain ⟨π, h_irreducible_exists⟩ := IsDiscreteValuationRing.exists_irreducible O'
  have h_pi_in_subring : maximalIdeal O' = Ideal.span {π} :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer π).1 h_irreducible_exists
  have pi_ne_zero_2 : algebraMap O' K' π ≠ 0 := by
    rw [Ne, IsFractionRing.to_map_eq_zero_iff]
    exact h_irreducible_exists.ne_zero
  set ν : K'ˣ := (Units.mk0 _ pi_ne_zero_2)⁻¹ with hν
  have h_alg_map_mul : algebraMap O' K' π * ν = 1 := by simp [hν, pi_ne_zero_2]
  have hL' := hS.jacobian_groupoid_props
  obtain ⟨ker_cod_restrict, injectivity_proof, h_obtained_triple_2⟩ := (((hL' O).2 1).2 Ψ hΨ).2.2.1 K' σ
  rw [map_one] at injectivity_proof
  obtain ⟨Θ, hΘ, h_third_8⟩ := ((hL' K').2 ν).1
  have hT : graded_automorphism ν (ker_cod_restrict.trans Θ) := by
    simpa using (((hL' K').2 1).2 ker_cod_restrict injectivity_proof).2.1 ν Θ hΘ
  have hX := (hS.ring_span_char O g D.tostep_function_structure_matrix_step_filtration_foundations hD.1).2.2.2.2.2.1 K' σ
  obtain ⟨E, hE, -, hXE⟩ := (h_remainder_17 K' g (D.tostep_function_structure_matrix_step_filtration_foundations.map σ) ν hX.1).2.1 _ hT
  have hcoeff : ∀ (j : ℕ) (n : ℤ), (((ν ^ j : K'ˣ) : K') • Θ ((y j).map σ)).coeff n =
      (ν : K') ^ (n + j) * σ ((y j).coeff n) := by
    intro j n
    have hm : ((y j).map σ).coeff n = σ ((y j).coeff n) := rfl
    rw [HahnSeries.coeff_smul, h_third_8, smul_eq_mul, hm, Units.val_zpow_eq_zpow_val, Units.val_pow_eq_pow_val,
      zpow_add₀ ν.ne_zero, zpow_natCast]
    ring
  have existence_special_eigenvector : ∀ i, is_cone_point (D.tostep_function_structure_matrix_step_filtration_foundations.map σ) (σ ∘ D.val i) ∧
      ∀ x, gen_element_of_index_schanuel_main_existence (σ ∘ D.val i) (x.map σ) = σ (gen_element_of_index_schanuel_main_existence (D.val i) x) :=
    fun i => (embedding_structure_valuation_independence_properties O g D.tostep_function_structure_matrix_step_filtration_foundations hD.1).2 (D.val i) (hD.2 i) |>.2.2.2.2.1 K' σ
  have hiso := fun i => ((embedding_structure_valuation_independence_properties K' g (D.tostep_function_structure_matrix_step_filtration_foundations.map σ) hX.1).2 _ (existence_special_eigenvector i).1).2.2.2.2.2 E ν (ker_cod_restrict.trans Θ) hE hXE
  choose q hq using fun i => (hiso i).1.exists
  have h_q_ne_zero : ∀ i, gen_element_of_index_schanuel_main_existence (q i) ((ker_cod_restrict.trans Θ) (L.map σ)) = σ (gen_element_of_index_schanuel_main_existence (D.val i) L) := by
    intro i
    rw [← (existence_special_eigenvector i).2]
    exact ((hiso i).2 (q i) (hq i).1 (hq i).2 _ (hX.2.2.2.1 L hL)).symm
  have trans_sigma_image : (ker_cod_restrict.trans Θ) (L.map σ) = single (-((2 * g : ℕ) : ℤ)) (((ν : K') ^ (-((2 * g : ℕ) : ℤ)))) := by
    rw [AlgEquiv.trans_apply, h_obtained_triple_2, hl_eq_weight_inv, hy.1]
    ext m
    have hm : ((single (-((2 * g : ℕ) : ℤ)) (1 : O)).map σ).coeff m = σ ((single (-((2 * g : ℕ) : ℤ)) (1 : O)).coeff m) :=
      rfl
    rw [h_third_8, hm, Units.val_zpow_eq_zpow_val]
    by_cases filter_eval_clear_denominator : m = -((2 * g : ℕ) : ℤ)
    · subst filter_eval_clear_denominator
      simp
    · rw [HahnSeries.coeff_single_of_ne filter_eval_clear_denominator, HahnSeries.coeff_single_of_ne filter_eval_clear_denominator, map_zero, mul_zero]
  refine ⟨π, ν, ⟨E, q⟩, ker_cod_restrict.trans Θ, (IsLocalRing.mem_maximalIdeal _).2 h_irreducible_exists.not_isUnit, h_alg_map_mul,
    ⟨hE, fun i => (hq i).1⟩, ⟨hXE, fun i j => (hq i).2 j⟩,
    ⟨fun j => ((ν ^ j : K'ˣ) : K') • Θ ((y j).map σ), ⟨?_, fun j hj => ⟨?_, ?_⟩⟩, ?_⟩, fun i => ?_⟩
  · ext n
    rw [hcoeff, hy.1]
    by_cases hn : n = -((2 * g : ℕ) : ℤ)
    · subst hn
      simp
    · rw [HahnSeries.coeff_single_of_ne hn, map_zero, mul_zero, HahnSeries.coeff_single_of_ne hn]
  · obtain ⟨x, hx, hxy⟩ := Subalgebra.mem_map.1 (hy.2 j hj).1
    rw [← hXE.2]
    refine subalgebra_closed_under_smul_from_base _ _ (Subalgebra.mem_map.2 ⟨x.map σ, hX.2.2.2.1 x hx, ?_⟩)
    rw [← hxy]
    simp [h_obtained_triple_2]
  · have hm := (hy.2 j hj).2
    refine ⟨?_, fun n hn => ?_⟩
    · rw [hcoeff, hm.1]
      simp
    · rw [hcoeff, hm.2 n hn]
      simp
  · intro j hj w hw
    rw [hcoeff, show (w : ℤ) - j + j = w by ring]
    rcases Nat.eq_zero_or_pos w with rfl | hw0
    · have h1 : (y j).coeff (((0 : ℕ) : ℤ) - j) = 1 := by simpa using (hy.2 j hj).2.1
      rw [h1]
      simp
    · have hmem : (y j).coeff ((w : ℤ) - j) ∈ maximalIdeal O := by
        have := integrality_result j hj ((w : ℤ) - j)
        rwa [HahnSeries.coeff_sub, HahnSeries.coeff_single_of_ne (by omega), sub_zero] at this
      have h2 : ρ ((y j).coeff ((w : ℤ) - j)) ∈ Ideal.span {π ^ (M + 1)} := by
        rw [← Ideal.span_singleton_pow, ← h_pi_in_subring]
        exact hle (Ideal.mem_map_of_mem ρ hmem)
      obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.1 h2
      refine ⟨t * π ^ (M + 1 - w), ?_⟩
      rw [show σ ((y j).coeff ((w : ℤ) - j)) = algebraMap O' K' (ρ ((y j).coeff ((w : ℤ) - j))) from rfl, ← ht]
      have house_pow_le_pow_house : π ^ (M + 1) = π ^ (M + 1 - w) * π ^ w := by
        rw [← pow_add]
        congr 1
        omega
      rw [house_pow_le_pow_house, zpow_natCast]
      simp only [map_mul, map_pow]
      calc algebraMap O' K' t * algebraMap O' K' π ^ (M + 1 - w)
          = algebraMap O' K' t * algebraMap O' K' π ^ (M + 1 - w) * (algebraMap O' K' π * ν) ^ w := by
            rw [h_alg_map_mul, one_pow, mul_one]
        _ = _ := by ring
  ·
    have frame_derivative_formula := h_q_ne_zero i
    rw [trans_sigma_image, single_coeff_extract] at frame_derivative_formula
    have h2 : ρ (gen_element_of_index_schanuel_main_existence (D.val i) L) ∈ Ideal.span {π ^ (M + 1)} := by
      rw [← Ideal.span_singleton_pow, ← h_pi_in_subring]
      exact hle (Ideal.mem_map_of_mem ρ (h_support_finite_6 i))
    obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.1 h2
    have h_vec_mul_zero_2 : 2 * g ≤ M + 1 := by
      have : 2 * g ≤ 4 * g + 2 := by omega
      calc 2 * g ≤ 4 * g + 2 := this
        _ ≤ (4 * g + 2) ^ 2 := Nat.le_self_pow (by norm_num) _
        _ ≤ M + 1 := Nat.le_succ _
    refine ⟨t * π ^ (M + 1 - 2 * g), ?_⟩
    change _ = q i (2 * g)
    have hσ : σ (gen_element_of_index_schanuel_main_existence (D.val i) L) = algebraMap O' K' t * algebraMap O' K' π ^ (M + 1) := by
      rw [show σ (gen_element_of_index_schanuel_main_existence (D.val i) L) = algebraMap O' K' (ρ (gen_element_of_index_schanuel_main_existence (D.val i) L)) from rfl, ← ht, map_mul, map_pow]
    rw [hσ] at frame_derivative_formula
    have nu_power_eq : (ν : K') ^ (-((2 * g : ℕ) : ℤ)) = algebraMap O' K' π ^ (2 * g) := by
      rw [zpow_neg, zpow_natCast, ← inv_pow]
      congr 1
      rw [inv_eq_of_mul_eq_one_left h_alg_map_mul]
    rw [nu_power_eq] at frame_derivative_formula
    have house_pow_le_pow_house : algebraMap O' K' π ^ (M + 1) = algebraMap O' K' π ^ (M + 1 - 2 * g) * algebraMap O' K' π ^ (2 * g) := by
      rw [← pow_add]
      congr 1
      omega
    rw [house_pow_le_pow_house] at frame_derivative_formula
    have kernel_nonzero : algebraMap O' K' π ^ (2 * g) ≠ 0 := pow_ne_zero _ pi_ne_zero_2
    simp only [map_mul, map_pow]
    apply mul_right_cancel₀ kernel_nonzero
    rw [mul_comm (q i (2 * g)), frame_derivative_formula]
    ring

end bounded_height_framework.height_bound_conjectures_2.resolution_approximation_system.zeta_function_structure.local_ring_discrete_valuation
