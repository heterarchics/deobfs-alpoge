import Mathlib
import Proofs.normalized_log_height_2
import Proofs.weierstrass_curve_points
import Proofs.adic_height_inequality
import Proofs.isogeny_rational_function_weierstrass
import Proofs.derivation_extension_norms
import Proofs.elliptic_curve_frame
import Proofs.log_height_invariance
import Proofs.elliptic_curve_torsion_height
import Proofs.weierstrass_frame_lambda

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace elliptic_torsion_conjecture.F.torsion_bound_main_results

open elliptic_torsion_conjecture elliptic_torsion_conjecture.F elliptic_torsion_conjecture.G NumberField IsDedekindDomain

theorem sum_logs_primes_bounded_by_twice_max (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (M : ℕ) (hM : ∀ p ∈ P, p ≤ M) :
    ∑ p ∈ P, Real.log p ≤ 2 * (M : ℝ) := by
  have hsub : P ⊆ (Finset.range (M + 1)).filter Nat.Prime := by
    intro p hp
    exact Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le (hM p hp)), hP p hp⟩
  have h1 : ∑ p ∈ P, Real.log p ≤ ∑ p ∈ (Finset.range (M + 1)).filter Nat.Prime, Real.log p :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p hp _ => Real.log_nonneg (by
      exact_mod_cast (Finset.mem_filter.1 hp).2.one_le))
  have h2 : ∑ p ∈ (Finset.range (M + 1)).filter Nat.Prime, Real.log p = Real.log (primorial M : ℝ) := by
    unfold primorial
    rw [Nat.cast_prod, Real.log_prod]
    intro p hp
    exact_mod_cast (Finset.mem_filter.1 hp).2.ne_zero
  have h3 : (primorial M : ℝ) ≤ (4 : ℝ) ^ M := by exact_mod_cast primorial_le_four_pow M
  have h4 : (0 : ℝ) < (primorial M : ℝ) := by exact_mod_cast primorial_pos M
  have h5 : Real.log (primorial M : ℝ) ≤ M * Real.log 4 := by
    rw [← Real.log_pow]; exact Real.log_le_log h4 h3
  have reduction_coordinate_height_dichotomy : Real.log 4 ≤ 2 := by
    have : (4 : ℝ) = 2 ^ 2 := by norm_num
    rw [this, Real.log_pow]
    have := Real.log_two_lt_d9
    push_cast
    linarith
  have h7 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  nlinarith

theorem valuation_sum_divisibility (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (n : ℕ) (hn : 0 < n) (hd : ∀ p ∈ P, p ∣ n) :
    ∑ p ∈ P, Real.log p ≤ Real.log n := by
  have h1 : ∏ p ∈ P, p ∣ n := Finset.prod_primes_dvd n (fun p hp => (hP p hp).prime) hd
  have h2 : ∏ p ∈ P, p ≤ n := Nat.le_of_dvd hn h1
  have h3 : ∑ p ∈ P, Real.log p = Real.log ((∏ p ∈ P, p : ℕ) : ℝ) := by
    rw [Nat.cast_prod, Real.log_prod]
    intro p hp
    exact_mod_cast (hP p hp).ne_zero
  rw [h3]
  apply Real.log_le_log
  · exact_mod_cast Finset.prod_pos (fun p hp => (hP p hp).pos)
  · exact_mod_cast h2

theorem main_theorem_chain_2_result : main_theorem_chain_2_elliptic_curve_torsion_height_bounds := by
  intro construction_bound zmod_two_2 spectral_diophantine_witness h_bound_69 prod_in_weight_submodule K _ _ W _ N T graded_ring_inst fr kappa_abs_sum h_field_le
  classical
  have h_pos_n := graded_ring_inst.1
  have hM1 : 1 ≤ Core.height_bound_exponent_core_height_inequality kappa_abs_sum := Nat.one_le_pow _ _ (by omega)
  by_cases prime_ideal_div_tools : 5 ≤ N
  swap
  · right; left
    have h4 : (N : ℝ) ≤ 4 := by exact_mod_cast (by omega : N ≤ 4)
    have hM : (1 : ℝ) ≤ (Core.height_bound_exponent_core_height_inequality kappa_abs_sum : ℝ) := by exact_mod_cast hM1
    have : (1 : ℝ) ≤ (Core.height_bound_exponent_core_height_inequality kappa_abs_sum : ℝ) ^ 9 := one_le_pow₀ hM
    linarith
  rcases construction_bound K W N T graded_ring_inst prime_ideal_div_tools fr kappa_abs_sum h_field_le with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  right; right
  obtain ⟨submodule_bounded_integer_generator, h_extra_63, hsub, -⟩ := spectral_diophantine_witness K W N T graded_ring_inst fr
  have hK0 : fr.frame_lambda_in_torsion_field ≠ 0 := fun h => frame_lambda_nonzero_and_j_invariant.frame_lambda_nonzero fr (congrArg Subtype.val h)
  have hK1 : fr.frame_lambda_in_torsion_field ≠ 1 := fun h => frame_lambda_nonzero_and_j_invariant.frame_lambda_ne_one_frame_lambda_nonzero_and_j_invariant fr (congrArg Subtype.val h)
  obtain ⟨r_nonneg, S, hS, hRS⟩ := h_bound_69 (peirce_condition W) fr.frame_lambda_in_torsion_field hK0 hK1
  let ι : peirce_condition W →+* morphism_data_spectral_diophantine_framework fr T :=
    (algebraMap (peirce_condition W) (AlgebraicClosure K)).codRestrict (morphism_data_spectral_diophantine_framework fr T) (fun a => hsub a a.2)
  have hD := (zmod_two_2 (peirce_condition W) fr.frame_lambda_in_torsion_field (morphism_data_spectral_diophantine_framework fr T) ι).2
  have quadratic_form_real_part_nonnegativity : 1 ≤ Module.finrank ℚ (adjoin_singleton_over_rat fr.frame_lambda_in_torsion_field) := Module.finrank_pos
  have finrank_le_2 : Module.finrank ℚ (adjoin_singleton_over_rat fr.frame_lambda_in_torsion_field) ≤ Module.finrank ℚ (peirce_condition W) :=
    LinearMap.finrank_le_finrank_of_injective (f := (adjoin_singleton_over_rat fr.frame_lambda_in_torsion_field).val.toLinearMap) Subtype.val_injective
  have moller_character_formula : (0 : ℝ) < (Module.finrank ℚ (peirce_condition W) : ℝ) := by exact_mod_cast Module.finrank_pos
  have h_finite_support_3 : ∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal : ℝ) =
      (Module.finrank ℚ (peirce_condition W) : ℝ) * normalized_log_height_elliptic_torsion_conjecture (peirce_condition W) fr.frame_lambda_in_torsion_field := by
    rw [hRS]; field_simp
  generalize Core.height_bound_exponent_core_height_inequality kappa_abs_sum = M at *
  set P := (discr (adjoin_singleton_over_rat fr.frame_lambda_in_torsion_field)).natAbs.primeFactors with h_p_def_4
  have hPp : ∀ p ∈ P, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  let option_condition : ℕ → Prop := fun p => ∃ v : HeightOneSpectrum (𝓞 (peirce_condition W)), (p : 𝓞 (peirce_condition W)) ∈ v.asIdeal ∧
    ¬ (v.valuation (peirce_condition W) fr.frame_lambda_in_torsion_field = 1 ∧ v.valuation (peirce_condition W) (1 - fr.frame_lambda_in_torsion_field) = 1)
  have e1 := Finset.sum_filter_add_sum_filter_not P (fun p => p ≤ M) (fun p => Real.log p)
  have e2 := Finset.sum_filter_add_sum_filter_not (P.filter (fun p => ¬ p ≤ M)) (fun p => p ∣ 6 * N)
    (fun p => Real.log p)
  have phi_preserves_sum_condition := Finset.sum_filter_add_sum_filter_not
    ((P.filter (fun p => ¬ p ≤ M)).filter (fun p => ¬ p ∣ 6 * N)) option_condition (fun p => Real.log p)
  have box_power : ∑ p ∈ P.filter (fun p => p ≤ M), Real.log p ≤ 2 * (M : ℝ) :=
    sum_logs_primes_bounded_by_twice_max _ (fun p hp => hPp p (Finset.mem_filter.1 hp).1) M (fun p hp => (Finset.mem_filter.1 hp).2)
  have box_scalar_multiple : ∑ p ∈ (P.filter (fun p => ¬ p ≤ M)).filter (fun p => p ∣ 6 * N), Real.log p ≤
      Real.log (6 * N) := by
    have := valuation_sum_divisibility ((P.filter (fun p => ¬ p ≤ M)).filter (fun p => p ∣ 6 * N))
      (fun p hp => hPp p (Finset.mem_filter.1 (Finset.mem_filter.1 hp).1).1) (6 * N) (by omega)
      (fun p hp => (Finset.mem_filter.1 hp).2)
    simpa using this
  have card_le_two_pow_threshold : ∑ p ∈ ((P.filter (fun p => ¬ p ≤ M)).filter (fun p => ¬ p ∣ 6 * N)).filter option_condition, Real.log p ≤
      ∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal : ℝ) := by
    set ring_hom_commutes := ((P.filter (fun p => ¬ p ≤ M)).filter (fun p => ¬ p ∣ 6 * N)).filter option_condition with valuation_bound_4
    have h_prime_in_commutes : ∀ p ∈ ring_hom_commutes, p.Prime := fun p hp =>
      hPp p (Finset.mem_filter.1 (Finset.mem_filter.1 (Finset.mem_filter.1 hp).1).1).1
    have hch : ∀ p ∈ ring_hom_commutes, ∃ v ∈ S, (p : 𝓞 (peirce_condition W)) ∈ v.asIdeal := by
      intro p hp
      obtain ⟨v, ratio_le_sum_cross, hb⟩ := (Finset.mem_filter.1 hp).2
      refine ⟨v, (hS v).2 ?_, ratio_le_sum_cross⟩
      by_contra hcon
      push Not at hcon
      exact hb hcon
    choose v0 h_v0_property h_v0 using hch
    have hinj : ∀ x ∈ ring_hom_commutes.attach, ∀ y ∈ ring_hom_commutes.attach, v0 x.1 x.2 = v0 y.1 y.2 → x = y := by
      intro x _ y _ hxy
      have hy := h_v0 y.1 y.2
      rw [← hxy] at hy
      have h5 := ((prod_in_weight_submodule (peirce_condition W) (v0 x.1 x.2)).2.2.2.2.1 x.1 (h_prime_in_commutes x.1 x.2) (h_v0 x.1 x.2)).2 (y.1 : ℤ)
      have reduction_coordinate_height_dichotomy : ((x.1 : ℕ) : ℤ) ∣ ((y.1 : ℕ) : ℤ) := h5.1 (by simpa using hy)
      have h7 : x.1 ∣ y.1 := by exact_mod_cast reduction_coordinate_height_dichotomy
      exact Subtype.ext ((Nat.prime_dvd_prime_iff_eq (h_prime_in_commutes x.1 x.2) (h_prime_in_commutes y.1 y.2)).1 h7)
    calc ∑ p ∈ ring_hom_commutes, Real.log p = ∑ x ∈ ring_hom_commutes.attach, Real.log (x.1 : ℝ) :=
          (Finset.sum_attach ring_hom_commutes (fun p => Real.log (p : ℝ))).symm
      _ ≤ ∑ x ∈ ring_hom_commutes.attach, Real.log (Ideal.absNorm (v0 x.1 x.2).asIdeal : ℝ) := by
          apply Finset.sum_le_sum
          intro x _
          apply Real.log_le_log
          · exact_mod_cast (h_prime_in_commutes x.1 x.2).pos
          · exact ((prod_in_weight_submodule (peirce_condition W) (v0 x.1 x.2)).2.2.2.2.1 x.1 (h_prime_in_commutes x.1 x.2) (h_v0 x.1 x.2)).1
      _ = ∑ v ∈ ring_hom_commutes.attach.image (fun x => v0 x.1 x.2), Real.log (Ideal.absNorm v.asIdeal : ℝ) :=
          (Finset.sum_image (f := fun v : HeightOneSpectrum (𝓞 (peirce_condition W)) => Real.log (Ideal.absNorm v.asIdeal : ℝ)) hinj).symm
      _ ≤ ∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal : ℝ) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro v ratio_le_sum_cross
            obtain ⟨x, _, rfl⟩ := Finset.mem_image.1 ratio_le_sum_cross
            exact h_v0_property x.1 x.2
          · intro v _ _
            apply Real.log_nonneg
            exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm v).le
  have complex_expression_le_bound := h (((P.filter (fun p => ¬ p ≤ M)).filter (fun p => ¬ p ∣ 6 * N)).filter (fun p => ¬ option_condition p)) (by
    intro p hp
    obtain ⟨hp1, hnb⟩ := Finset.mem_filter.1 hp
    obtain ⟨hp2, h_bound_111⟩ := Finset.mem_filter.1 hp1
    obtain ⟨hp3, hm_root⟩ := Finset.mem_filter.1 hp2
    refine ⟨hPp p hp3, by omega, h_bound_111, Int.natCast_dvd.2 (Nat.dvd_of_mem_primeFactors hp3), ?_⟩
    intro v ratio_le_sum_cross
    by_contra hcon
    exact hnb ⟨v, ratio_le_sum_cross, hcon⟩)
  have hSig : ∑ p ∈ P, Real.log p ≤ 2 * (M : ℝ) + Real.log (6 * N) +
      (Module.finrank ℚ (peirce_condition W) : ℝ) * normalized_log_height_elliptic_torsion_conjecture (peirce_condition W) fr.frame_lambda_in_torsion_field +
      (Module.finrank ℚ (peirce_condition W) : ℝ) ^ 3 * ((10 * fr.H + 50 * Real.log (6 * N)) / kappa_abs_sum + (M : ℝ)) := by
    rw [h_finite_support_3] at card_le_two_pow_threshold
    linarith
  have sum_log_nonneg : 0 ≤ ∑ p ∈ P, Real.log p :=
    Finset.sum_nonneg (fun p hp => Real.log_nonneg (by exact_mod_cast (hPp p hp).one_le))
  have h_nonneg_cast : (1 : ℝ) ≤ (Module.finrank ℚ (adjoin_singleton_over_rat fr.frame_lambda_in_torsion_field) : ℝ) := by exact_mod_cast quadratic_form_real_part_nonnegativity
  have h_n0_le_d : (Module.finrank ℚ (adjoin_singleton_over_rat fr.frame_lambda_in_torsion_field) : ℝ) ≤ (Module.finrank ℚ (peirce_condition W) : ℝ) := by exact_mod_cast finrank_le_2
  have hrd : normalized_log_discriminant_elliptic_torsion_conjecture (adjoin_singleton_over_rat fr.frame_lambda_in_torsion_field) ≤ (Module.finrank ℚ (adjoin_singleton_over_rat fr.frame_lambda_in_torsion_field) : ℝ) * ∑ p ∈ P, Real.log p := by
    unfold normalized_log_discriminant_elliptic_torsion_conjecture
    have hpos : (0 : ℝ) < (Module.finrank ℚ (adjoin_singleton_over_rat fr.frame_lambda_in_torsion_field) : ℝ) := by linarith
    rw [div_le_iff₀ hpos]
    have e : (Module.finrank ℚ (adjoin_singleton_over_rat fr.frame_lambda_in_torsion_field) : ℝ) ^ 2 * (∑ p ∈ P, Real.log p) =
        (Module.finrank ℚ (adjoin_singleton_over_rat fr.frame_lambda_in_torsion_field) : ℝ) * (∑ p ∈ P, Real.log p) * (Module.finrank ℚ (adjoin_singleton_over_rat fr.frame_lambda_in_torsion_field) : ℝ) := by ring
    linarith
  calc normalized_log_discriminant_elliptic_torsion_conjecture (adjoin_singleton_over_rat fr.frame_lambda_in_torsion_field) ≤ (Module.finrank ℚ (adjoin_singleton_over_rat fr.frame_lambda_in_torsion_field) : ℝ) * ∑ p ∈ P, Real.log p := hrd
    _ ≤ (Module.finrank ℚ (peirce_condition W) : ℝ) * ∑ p ∈ P, Real.log p := mul_le_mul_of_nonneg_right h_n0_le_d sum_log_nonneg
    _ ≤ _ := mul_le_mul_of_nonneg_left hSig moller_character_formula.le



end elliptic_torsion_conjecture.F.torsion_bound_main_results

namespace elliptic_torsion_conjecture.F

theorem main_theorem_chain_2_result_alt : main_theorem_chain_2_elliptic_curve_torsion_height_bounds := torsion_bound_main_results.main_theorem_chain_2_result

end elliptic_torsion_conjecture.F
