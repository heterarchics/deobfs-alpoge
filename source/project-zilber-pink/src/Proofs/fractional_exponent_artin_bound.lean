import Mathlib
import Proofs.hecke_character_lseries
import Proofs.galois_prime_count_linnik
import Proofs.gamma_log_expression
import Proofs.galois_error_prime_ideal_bound
import Proofs.artin_l_function_characters
import Proofs.log_discriminant_bounds
import Proofs.artin_l_function_bounds
import Proofs.galois_factorization_conductor
import Proofs.galois_fixed_field_degree
import Proofs.dirichlet_series_mangoldt
import Proofs.weighted_sum_estimate
import Proofs.explicit_error_bound

namespace invariant_function_structure
namespace zeta_zero_counting_bounds

open NumberField IsDedekindDomain

theorem fractional_exponent_bound (hFE : dedekind_functional_equation) (h_valuation_elem : dedekind_zeta_rh) (hhk : Hecke_functional_equation_and_growth)
    (add_order_eq_n_2 : Hecke_L_growth_bound) (hr : Artin_from_Hecke) : bounded_galois_error (3 / 2) := by
  classical
  intro K L _ _ _ _ _ _ hab σ x hx
  obtain ⟨F, a, b, hF, hab', hsym⟩ := artin_l_function_frobenius.existence_of_factorization_with_conductor hFE h_valuation_elem hhk add_order_eq_n_2 hr hab
  have hg : (0 : ℝ) < (Nat.card Gal(L/K) : ℝ) := by exact_mod_cast Nat.card_pos
  have hN1 : (1 : ℝ) ≤ (Module.finrank ℚ L : ℝ) := Nat.one_le_cast.mpr Module.finrank_pos
  have hl : 0 ≤ log_discriminant_langlands_hecke_rh L := nonneg_of_invariant L
  have h1 : (1 : Gal(L/K) →* ℂˣ) ∈ artin_l_function_frobenius.all_characters_finset K L := by simp [artin_l_function_frobenius.all_characters_finset]
  have hm : ∑ ψ ∈ artin_l_function_frobenius.all_characters_finset K L, (starRingEnd ℂ) ((ψ σ : ℂˣ) : ℂ) *
      (((if ψ = 1 then 1 else 0 : ℕ)) : ℂ) = 1 := by
    rw [Finset.sum_eq_single_of_mem 1 h1 (fun ψ _ hψ => by simp [hψ])]
    simp
  have hQ : ∑ ψ ∈ artin_l_function_frobenius.all_characters_finset K L, Real.log (if ψ = 1 then |(discr L : ℝ)| else 1) =
      log_discriminant_langlands_hecke_rh L := by
    rw [Finset.sum_eq_single_of_mem 1 h1 (fun ψ _ hψ => by simp [hψ])]
    simp [log_discriminant_langlands_hecke_rh]
  have hcard : (artin_l_function_frobenius.all_characters_finset K L).card = Nat.card Gal(L/K) := by
    have e1 : (artin_l_function_frobenius.all_characters_finset K L).card = Nat.card (Gal(L/K) →* ℂˣ) := by
      unfold artin_l_function_frobenius.all_characters_finset
      rw [← Nat.card_eq_card_finite_toFinset, Nat.card_univ]
    rw [e1]
    let _ : CommGroup Gal(L/K) := { (inferInstance : Group Gal(L/K)) with mul_comm := hab }
    have _ : NeZero ((Monoid.exponent Gal(L/K) : ℕ) : ℂ) :=
      ⟨Nat.cast_ne_zero.mpr Monoid.exponent_ne_zero_of_finite⟩
    exact CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity Gal(L/K) ℂ
  have total_coeff_degree : (Nat.card Gal(L/K) : ℝ) * Module.finrank ℚ K = Module.finrank ℚ L := by
    rw [IsGalois.card_aut_eq_finrank, ← Module.finrank_mul_finrank ℚ K L]
    push_cast
    ring
  have hA : ∑ ψ ∈ artin_l_function_frobenius.all_characters_finset K L, ((a ψ + b ψ : ℕ) : ℝ) = (Module.finrank ℚ L : ℝ) := by
    have e : ∀ ψ, ((a ψ + b ψ : ℕ) : ℝ) = (Module.finrank ℚ K : ℝ) := by
      intro ψ
      rw [hab' ψ]
    rw [Finset.sum_congr rfl (fun ψ _ => e ψ), Finset.sum_const, nsmul_eq_mul, hcard, total_coeff_degree]
  have hM : ∑ ψ ∈ artin_l_function_frobenius.all_characters_finset K L, (((if ψ = 1 then 1 else 0 : ℕ)) : ℝ) = 1 := by
    rw [Finset.sum_eq_single_of_mem 1 h1 (fun ψ _ hψ => by simp [hψ])]
    simp
  have key : ∀ t : ℝ, 16 ≤ t →
      |∑ n ∈ Finset.Iic ⌊t⌋₊, (artin_l_function_frobenius.fourier_coefficient_sum hr σ n).re - t| ≤
        auxiliary_function_x (log_discriminant_langlands_hecke_rh L) (Module.finrank ℚ L) 1 t := by
    intro t ht
    have h0 := weighted_sum_core_estimate (artin_l_function_frobenius.all_characters_finset K L) F (fun ψ => (artin_l_function_frobenius.choose_artin_l_function hr ψ).ideal_power_sum_complex)
      (fun ψ => if ψ = 1 then 1 else 0) a b (fun ψ => if ψ = 1 then |(discr L : ℝ)| else 1)
      hF hsym (fun ψ => (starRingEnd ℂ) ((ψ σ : ℂˣ) : ℂ)) 1
      (fun ψ _ => le_of_eq (by rw [Complex.norm_conj, artin_l_function_frobenius.unit_character_norm_one_artin_l_function_frobenius]))
      (fun n => ⟨le_trans (mul_nonneg (Nat.cast_nonneg _) (artin_l_function_frobenius.nonneg_artin_l_function_frobenius_2 σ n))
        (artin_l_function_frobenius.character_sum_real_part_lower_bound hr hab σ n), artin_l_function_frobenius.character_sum_is_real hr hab σ n⟩)
      (by rw [hm]; simp) t ht
    beta_reduce at h0
    rw [hm, hQ, hA, hM, one_mul] at h0
    simp only [Complex.one_re, one_mul] at h0
    exact h0
  have hψ : ∀ t : ℝ, 16 ≤ t →
      |∑ k ∈ Finset.Iic ⌊t⌋₊, (Nat.card Gal(L/K) : ℝ) * artin_l_function_frobenius.weighted_prime_power_log_sum σ k - t| ≤
        auxiliary_function_x (log_discriminant_langlands_hecke_rh L) (Module.finrank ℚ L) 1 t + 2 * log_discriminant_langlands_hecke_rh L * Real.log t := by
    intro t ht
    have height_of_pair_u_one : (2 : ℝ) ≤ t := by linarith
    have r_nonneg : 0 ≤ ∑ n ∈ Finset.Iic ⌊t⌋₊,
        ((artin_l_function_frobenius.fourier_coefficient_sum hr σ n).re - (Nat.card Gal(L/K) : ℝ) * artin_l_function_frobenius.weighted_prime_power_log_sum σ n) :=
      Finset.sum_nonneg (fun n _ => sub_nonneg.mpr (artin_l_function_frobenius.character_sum_real_part_lower_bound hr hab σ n))
    have hR1 := artin_l_function_frobenius.character_sum_deviation_bound hr hab σ t height_of_pair_u_one
    have hsplit : ∑ n ∈ Finset.Iic ⌊t⌋₊, (Nat.card Gal(L/K) : ℝ) * artin_l_function_frobenius.weighted_prime_power_log_sum σ n =
        ∑ n ∈ Finset.Iic ⌊t⌋₊, (artin_l_function_frobenius.fourier_coefficient_sum hr σ n).re - ∑ n ∈ Finset.Iic ⌊t⌋₊,
          ((artin_l_function_frobenius.fourier_coefficient_sum hr σ n).re - (Nat.card Gal(L/K) : ℝ) * artin_l_function_frobenius.weighted_prime_power_log_sum σ n) := by
      rw [Finset.sum_sub_distrib]
      ring
    have hk := key t ht
    rw [hsplit]
    have := abs_sub (∑ n ∈ Finset.Iic ⌊t⌋₊, (artin_l_function_frobenius.fourier_coefficient_sum hr σ n).re - t)
      (∑ n ∈ Finset.Iic ⌊t⌋₊,
        ((artin_l_function_frobenius.fourier_coefficient_sum hr σ n).re - (Nat.card Gal(L/K) : ℝ) * artin_l_function_frobenius.weighted_prime_power_log_sum σ n))
    rw [abs_of_nonneg r_nonneg] at this
    calc _ = |∑ n ∈ Finset.Iic ⌊t⌋₊, (artin_l_function_frobenius.fourier_coefficient_sum hr σ n).re - t - ∑ n ∈ Finset.Iic ⌊t⌋₊,
          ((artin_l_function_frobenius.fourier_coefficient_sum hr σ n).re - (Nat.card Gal(L/K) : ℝ) * artin_l_function_frobenius.weighted_prime_power_log_sum σ n)| := by
          congr 1; ring
      _ ≤ _ := this
      _ ≤ _ := by linarith
  have h0 : artin_l_function_frobenius.count_ideals_with_norm_n σ 0 = 0 := by
    unfold artin_l_function_frobenius.count_ideals_with_norm_n
    have he : {v ∈ arith_frob_set σ | Ideal.absNorm v.asIdeal = 0} = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.mpr ?_
      intro v boolean_component_weight
      exact v.ne_bot (Ideal.absNorm_eq_zero_iff.mp boolean_component_weight.2)
    rw [he, Set.ncard_empty]
  have h_coeff_eq_15 : artin_l_function_frobenius.count_ideals_with_norm_n σ 1 = 0 := by
    unfold artin_l_function_frobenius.count_ideals_with_norm_n
    have he : {v ∈ arith_frob_set σ | Ideal.absNorm v.asIdeal = 1} = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.mpr ?_
      intro v boolean_component_weight
      exact v.isPrime.ne_top (Ideal.absNorm_eq_one_iff.mp boolean_component_weight.2)
    rw [he, Set.ncard_empty]
  have log_bound_2 := explicit_formula_error_bound
    (fun n => (Nat.card Gal(L/K) : ℝ) * (artin_l_function_frobenius.count_ideals_with_norm_n σ n : ℝ))
    (fun n => (Nat.card Gal(L/K) : ℝ) * artin_l_function_frobenius.weighted_prime_power_log_sum σ n)
    (log_discriminant_langlands_hecke_rh L) (Module.finrank ℚ L : ℝ) hl hN1
    (fun n => mul_nonneg hg.le (Nat.cast_nonneg _))
    (by simp only [h0, Nat.cast_zero, mul_zero])
    (by simp only [h_coeff_eq_15, Nat.cast_zero, mul_zero])
    (by
      intro n
      have ha := artin_l_function_frobenius.times_log_le σ n
      have hb := artin_l_function_frobenius.upper_bound_vonMangoldt σ n
      have hc : 0 ≤ (Nat.card Gal(L/K) : ℝ) * (artin_l_function_frobenius.count_ideals_with_norm_n σ n : ℝ) * Real.log n :=
        mul_nonneg (mul_nonneg hg.le (Nat.cast_nonneg _)) (Real.log_natCast_nonneg n)
      have he : 0 ≤ (Nat.card Gal(L/K) : ℝ) *
          (artin_l_function_frobenius.weighted_prime_power_log_sum σ n - (artin_l_function_frobenius.count_ideals_with_norm_n σ n : ℝ) * Real.log n) :=
        mul_nonneg hg.le (sub_nonneg.mpr ha)
      constructor
      · linarith
      · linarith)
    (by
      intro p hp
      rw [artin_l_function_frobenius.prime_eq_log σ hp]
      ring)
    (fun n => artin_l_function_frobenius.upper_bound_vonMangoldt σ n)
    hψ x hx
  rw [← Finset.mul_sum] at log_bound_2
  rw [artin_l_function_frobenius.partial_sum_equals_character_sum, artin_l_function_frobenius.abelian_group_conjugacy_class_size hab σ]
  set S := ∑ n ∈ Finset.Iic ⌊x⌋₊, (artin_l_function_frobenius.count_ideals_with_norm_n σ n : ℝ) with hS
  set g := (Nat.card Gal(L/K) : ℝ) with hgd
  set N := (Module.finrank ℚ L : ℝ) with h_det_nonzero
  have e1 : S - 1 / g * alternating_bilinear_trace_nondegenerate x = (g * S - alternating_bilinear_trace_nondegenerate x) / g := by field_simp
  have e2 : 3 / 2 * (1 / g) * √x * (log_discriminant_langlands_hecke_rh L + N * Real.log x) * g =
      3 / 2 * √x * (log_discriminant_langlands_hecke_rh L + N * Real.log x) := by field_simp
  rw [e1, abs_div, abs_of_pos hg, div_le_iff₀ hg, e2]
  exact log_bound_2

end zeta_zero_counting_bounds
end invariant_function_structure
