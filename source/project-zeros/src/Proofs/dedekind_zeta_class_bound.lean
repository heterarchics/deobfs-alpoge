import Mathlib
import Proofs.hecke_character_lseries
import Proofs.hecke_frobenius_ideals
import Proofs.prime_ideal_zeta_bound
import Proofs.coprime_prime_subset
import Proofs.prime_ideal_zeta_bound_3
import Proofs.prime_ideal_norm_bound
import Proofs.zeta_prime_identity
import Proofs.dedekind_zeta_asymptotics
import Proofs.dedekind_zeta_ideal_count
import Proofs.dirichlet_series_bounds
import Proofs.log_inequality_coeff
import Proofs.coprime_ideal_quotient
import Proofs.finite_units_characters
import Proofs.prime_ideal_zeta_sum
import Proofs.character_sum_ideal_power
import Proofs.coprime_split_primes
import Proofs.hecke_character_construction
import Proofs.hecke_lseries_bounds

namespace invariant_function_structure

namespace artin_l_frobenius

open NumberField NumberField.InfinitePlace

private lemma log_dedekind_zeta_char_bound (hH : Hecke_functional_equation_and_growth) (K M : Type) [Field K] [NumberField K]
    [Field M] [NumberField M] [Algebra K M] [IsGalois K M] (m : Ideal (𝓞 K)) (hm : m ≠ ⊥)
    [Finite (sign_maps_zeta_bounds.coprime_ideal_quotient_type K M m)] [Finite (sign_maps_zeta_bounds.coprime_ideal_quotient_type K M m →* ℂˣ)] :
    ∃ C : ℝ, ∀ s : ℝ, 1 < s → s ≤ 2 →
      ∑ᶠ χ : sign_maps_zeta_bounds.coprime_ideal_quotient_type K M m →* ℂˣ, Real.log ‖(sign_maps_zeta_bounds.def_char_from_hom hm χ).LSeries_2 s‖ ≤
        Real.log (dedekindZeta K s).re + C := by
  have hB : ∀ χ : sign_maps_zeta_bounds.coprime_ideal_quotient_type K M m →* ℂˣ, χ ≠ 1 → ∃ B : ℝ, ∀ s : ℝ, 1 < s → s ≤ 2 →
      ‖(sign_maps_zeta_bounds.def_char_from_hom hm χ).LSeries_2 s‖ ≤ B := fun χ hχ =>
    sign_maps_zeta_bounds.dirichlet_series_bounded_on_strip hH _ (sign_maps_zeta_bounds.nontrivial_character_not_vanishing_sign_maps_zeta_bounds hm χ hχ)
  classical
  choose! B hB using hB
  let _ := Fintype.ofFinite (sign_maps_zeta_bounds.coprime_ideal_quotient_type K M m →* ℂˣ)
  refine ⟨∑ χ, Real.log (max (B χ) 1), fun s hs1 pfaffian_as_determinant_of_submatrix => ?_⟩
  have hasFDeriv_re_of_hasDerivAt : 1 < ((s : ℂ)).re := by simpa using hs1
  have hpos : ∀ χ : sign_maps_zeta_bounds.coprime_ideal_quotient_type K M m →* ℂˣ, 0 < ‖(sign_maps_zeta_bounds.def_char_from_hom hm χ).LSeries_2 s‖ :=
    fun χ => norm_pos_iff.mpr (HeckeCharacter.dirichlet_series_nonzero _ hasFDeriv_re_of_hasDerivAt)
  rw [finsum_eq_sum_of_fintype,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : sign_maps_zeta_bounds.coprime_ideal_quotient_type K M m →* ℂˣ))]
  have h1 : Real.log ‖(sign_maps_zeta_bounds.def_char_from_hom hm (1 : sign_maps_zeta_bounds.coprime_ideal_quotient_type K M m →* ℂˣ)).LSeries_2 s‖ ≤
      Real.log (dedekindZeta K s).re :=
    Real.log_le_log (hpos 1) (sign_maps_zeta_bounds.norm_c_omega_le_dedekindZeta_re _ s hs1)
  have h2 : ∑ χ ∈ Finset.univ.erase (1 : sign_maps_zeta_bounds.coprime_ideal_quotient_type K M m →* ℂˣ),
      Real.log ‖(sign_maps_zeta_bounds.def_char_from_hom hm χ).LSeries_2 s‖ ≤
      ∑ χ ∈ Finset.univ.erase (1 : sign_maps_zeta_bounds.coprime_ideal_quotient_type K M m →* ℂˣ), Real.log (max (B χ) 1) := by
    refine Finset.sum_le_sum fun χ hχ => ?_
    exact Real.log_le_log (hpos χ)
      ((hB χ (Finset.ne_of_mem_erase hχ) s hs1 pfaffian_as_determinant_of_submatrix).trans (le_max_left _ _))
  have h3 : ∑ χ ∈ Finset.univ.erase (1 : sign_maps_zeta_bounds.coprime_ideal_quotient_type K M m →* ℂˣ), Real.log (max (B χ) 1) ≤
      ∑ χ, Real.log (max (B χ) 1) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
      fun χ _ _ => Real.log_nonneg (le_max_right _ _)
  linarith

private lemma card_char_group_le_finrank (hH : Hecke_functional_equation_and_growth) (K M : Type) [Field K] [NumberField K]
    [Field M] [NumberField M] [Algebra K M] [IsGalois K M] (m : Ideal (𝓞 K)) (hm : m ≠ ⊥)
    [Finite (sign_maps_zeta_bounds.coprime_ideal_quotient_type K M m)] [Finite (sign_maps_zeta_bounds.coprime_ideal_quotient_type K M m →* ℂˣ)] :
    (Nat.card (sign_maps_zeta_bounds.coprime_ideal_quotient_type K M m) : ℝ) ≤ Module.finrank K M := by
  obtain ⟨C₁, hC₁⟩ := sign_maps_zeta_bounds.dedekind_zeta_log_asymptotic_near_one K
  obtain ⟨C₂, hC₂⟩ := sign_maps_zeta_bounds.dedekind_zeta_log_asymptotic_near_one M
  obtain ⟨C₃, nd_coeff_result⟩ := sign_maps_zeta_bounds.dedekind_zeta_log_bound M
  obtain ⟨C₄, h_transfer_bound⟩ := sign_maps_zeta_bounds.primeIdealZetaSum_bounded_by_degree_plus_const (K := K) (M := M) hm
  obtain ⟨C₅, obtain_cover⟩ := sign_maps_zeta_bounds.prime_ideal_zeta_sum_bounded M
  obtain ⟨C₆, h_coord_height_2⟩ := log_dedekind_zeta_char_bound hH K M m hm
  set h : ℝ := (Nat.card (sign_maps_zeta_bounds.coprime_ideal_quotient_type K M m) : ℝ) with h_witt_eq
  set n : ℝ := (Module.finrank K M : ℝ) with n_def_2
  have hh : 0 ≤ h := Nat.cast_nonneg _
  have hn : 0 ≤ n := Nat.cast_nonneg _
  refine sign_maps_zeta_bounds.log_inequality_implies_coefficient_bound h n (n * (C₁ + C₆) + h * (C₂ + C₃ + C₄ + C₅)) ?_
  filter_upwards [hC₁, hC₂, Ioo_mem_nhdsGT one_lt_two] with s hK hM hs
  obtain ⟨-, -, hK⟩ := hK
  obtain ⟨-, -, hM⟩ := hM
  obtain ⟨hs1, pfaffian_as_determinant_of_submatrix⟩ := hs
  have hb := (nd_coeff_result s hs1).2.2
  have hcov : (Set.univ : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 M))) ⊆
      {P | (Ideal.absNorm P.asIdeal).Prime} ∪ {P | ¬ (Ideal.absNorm P.asIdeal).Prime} := by
    intro P _
    by_cases hP : (Ideal.absNorm P.asIdeal).Prime
    · exact Set.mem_union_left _ hP
    · exact Set.mem_union_right _ hP
  have hc1 := sign_maps_zeta_bounds.prime_ideal_zeta_sum_monotone hcov hs1
  have norm_inv_two_complex_le_one := sign_maps_zeta_bounds.prime_ideal_zeta_sum_subadditive {P : IsDedekindDomain.HeightOneSpectrum (𝓞 M) |
    (Ideal.absNorm P.asIdeal).Prime} {P | ¬ (Ideal.absNorm P.asIdeal).Prime} hs1
  have hc3 := h_transfer_bound s hs1
  have h_c_sq_bound := obtain_cover s hs1
  have hd := sign_maps_zeta_bounds.prime_ideal_zeta_sum_monotone (sign_maps_zeta_bounds.subset_of_construction K M m) hs1
  have he := sign_maps_zeta_bounds.prime_ideal_zeta_sum_log_bound_sign_maps_zeta_bounds (M := M) hm s hs1
  have hf := h_coord_height_2 s hs1 pfaffian_as_determinant_of_submatrix.le
  have hK' := (abs_le.mp hK).2
  have hM' := (abs_le.mp hM).1
  have i_two_ge_one := mul_le_mul_of_nonneg_left (show Real.log (1 / (s - 1)) ≤
    Real.log (dedekindZeta M s).re + C₂ by linarith) hh
  have alpha_plus_three_le_two_pow_i_two := mul_le_mul_of_nonneg_left (show Real.log (dedekindZeta M s).re ≤
    n * (sign_maps_zeta_bounds.coprime_norm_image_primes K M m).primeIdealZetaSum s + C₃ + C₄ + C₅ by linarith) hh
  have index_type_d_lower_bound_one := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd hn) hh
  have k_times_index_type_d_bounded_by := mul_le_mul_of_nonneg_left (he.trans hf) hn
  have choice_cubic_bound := mul_le_mul_of_nonneg_left (show Real.log (dedekindZeta K s).re ≤
    Real.log (1 / (s - 1)) + C₁ by linarith) hn
  nlinarith [i_two_ge_one, alpha_plus_three_le_two_pow_i_two, index_type_d_lower_bound_one, k_times_index_type_d_bounded_by, choice_cubic_bound]

theorem class_count_degree_bound_from_hecke (hH : Hecke_functional_equation_and_growth) : class_count_degree_bound := by
  intro K M _ _ _ _ _ _ m hm
  rw [← sign_maps_zeta_bounds.card_coprime_ideal_quotient K M m]
  rcases finite_or_infinite (sign_maps_zeta_bounds.coprime_ideal_quotient_type K M m) with hfin | hinf
  · have := sign_maps_zeta_bounds.coprime_ideal_quotient_cancel_mul K M m
    have : Finite (sign_maps_zeta_bounds.coprime_ideal_quotient_type K M m →* ℂˣ) := sign_maps_zeta_bounds.characters_finite
    exact_mod_cast card_char_group_le_finrank hH K M m hm
  · rw [Nat.card_eq_zero_of_infinite]
    exact Nat.zero_le _

end artin_l_frobenius

end invariant_function_structure
