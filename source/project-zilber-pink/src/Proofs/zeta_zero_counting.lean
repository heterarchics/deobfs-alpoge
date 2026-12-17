import Mathlib
import Proofs.hecke_character_lseries
import Proofs.galois_prime_count_linnik
import Proofs.galois_error_prime_ideal_bound
import Proofs.log_discriminant_bounds
import Proofs.langlands_hecke_prime_bounds
import Proofs.galois_fixed_field_degree
import Proofs.height_one_spectrum_bound
import Proofs.frobenius_prime_counting
import Proofs.frobenius_inertia_restriction_2
import Proofs.prime_lifts_frobenius_set
import Proofs.prime_power_coefficient_bounds
import Proofs.prime_power_counting_bound

namespace invariant_function_structure
namespace zeta_zero_counting_bounds

open NumberField IsDedekindDomain

private theorem finite_primes_bounded_norm (F : Type) [Field F] [NumberField F]
    (S : Set (HeightOneSpectrum (𝓞 F))) (x : ℝ) :
    {v ∈ S | (Ideal.absNorm v.asIdeal : ℝ) ≤ x}.Finite := by
  apply (spectrum_fiber_properties.finite_height_one_spectrum_bounded_norm (K := F) ⌊x⌋₊).subset
  intro v boolean_component_weight
  exact Nat.le_floor boolean_component_weight.2

private theorem finite_primes_dividing_discriminant (F : Type) [Field F] [NumberField F] :
    {w : HeightOneSpectrum (𝓞 F) | w.asIdeal ∣ differentIdeal ℤ (𝓞 F)}.Finite :=
  Ideal.finite_factors (differentIdeal_ne_bot)

private theorem approximation_error_bound_zeta_zero_counting_bounds_2 {C T n z U A c germ_valuation_axioms etale_lifting alternating_bilinear_trace_nondegenerate : ℝ} (hn : 0 < n) (hz : 0 < z)
    (hc : c * z = U * n) (habs : |A - alternating_bilinear_trace_nondegenerate / n| ≤ C * T / n) (h_val_bound_9 : U ≤ A)
    (hAU : A ≤ U + germ_valuation_axioms + etale_lifting) (hB : n * germ_valuation_axioms + n * etale_lifting ≤ T / 2) :
    |c - 1 / z * alternating_bilinear_trace_nondegenerate| ≤ (C + 1 / 2) * (1 / z) * T := by
  have hc' : c = U * n / z := by rw [eq_div_iff hz.ne']; linarith
  have hsplit : c - 1 / z * alternating_bilinear_trace_nondegenerate = (n / z) * (U - alternating_bilinear_trace_nondegenerate / n) := by rw [hc']; field_simp
  have hdiff : |U - A| ≤ germ_valuation_axioms + etale_lifting := by
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
  have v_le_bound_expr : |U - alternating_bilinear_trace_nondegenerate / n| ≤ C * T / n + (germ_valuation_axioms + etale_lifting) := by
    calc |U - alternating_bilinear_trace_nondegenerate / n| ≤ |U - A| + |A - alternating_bilinear_trace_nondegenerate / n| := abs_sub_le _ _ _
      _ ≤ (germ_valuation_axioms + etale_lifting) + C * T / n := add_le_add hdiff habs
      _ = C * T / n + (germ_valuation_axioms + etale_lifting) := by ring
  rw [hsplit, abs_mul, abs_of_nonneg (by positivity)]
  calc n / z * |U - alternating_bilinear_trace_nondegenerate / n| ≤ (n / z) * (C * T / n + (germ_valuation_axioms + etale_lifting)) := by gcongr
    _ = (C * T + (n * germ_valuation_axioms + n * etale_lifting)) / z := by field_simp
    _ ≤ (C * T + T / 2) / z := by gcongr
    _ = (C + 1 / 2) * (1 / z) * T := by field_simp

private theorem sum_bound_half_T {n germ_valuation_axioms etale_lifting pair_index_with_even_embedding lE sum_x_coords N T theta_log_map ℓ lx : ℝ} (hB1 : germ_valuation_axioms ≤ pair_index_with_even_embedding * sum_x_coords)
    (hN : N = pair_index_with_even_embedding * n) (hn : 0 ≤ n) (hsx : 31 ≤ sum_x_coords) (h_n_inl : 0 ≤ N)
    (etale_lifting_3 : etale_lifting * theta_log_map ≤ lE) (hdisc : n * lE ≤ ℓ) (etale_lifting_nonneg : 0 ≤ etale_lifting) (hlg : 0.69 < theta_log_map)
    (hℓ : 0 ≤ ℓ) (rank_subset_le : 6.2 ≤ lx) (hT : T = sum_x_coords * (ℓ + N * lx)) :
    n * germ_valuation_axioms + n * etale_lifting ≤ T / 2 := by
  have h1 : n * germ_valuation_axioms ≤ sum_x_coords * N := by rw [hN]; nlinarith
  have h2 : n * etale_lifting * 0.69 ≤ ℓ := by nlinarith [mul_nonneg hn etale_lifting_nonneg]
  have h3 : 0 ≤ sum_x_coords * N := mul_nonneg (by linarith) h_n_inl
  have h4 : sum_x_coords * N * 6.2 ≤ sum_x_coords * N * lx := by nlinarith
  have h5 : 31 * ℓ ≤ sum_x_coords * ℓ := by nlinarith
  rw [hT]
  nlinarith

open artin_l_function_frobenius in
private theorem counting_error_large_x {C : ℝ} (h : bounded_galois_error C) (K L : Type) [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] [IsGalois K L] (σ : Gal(L/K)) (x : ℝ)
    (hx0 : 1000 ≤ x) :
    |(height_one_spectrum_counting (arith_frob_set σ) x : ℝ) - conjugacy_class_density σ * alternating_bilinear_trace_nondegenerate x| ≤
      (C + 1 / 2) * conjugacy_class_density σ * √x * (log_discriminant_langlands_hecke_rh L + Module.finrank ℚ L * Real.log x) := by
  have hx : 2 ≤ x := by linarith
  have hab := h (fixed_field_of_zpowers σ) L (gal_fixed_field_is_abelian σ) (gal_of_fixed_field σ) x hx
  set E := fixed_field_of_zpowers σ with hE
  set n : ℕ := orderOf σ with hn
  set z : ℕ := Nat.card (Subgroup.centralizer ({σ} : Set Gal(L/K))) with hz
  set U : ℕ := (inertia_trivial_arith_frob_bounded_set σ x).ncard with hU
  set extended_structure_polynomial_ring_hom_triangulation : Set (HeightOneSpectrum (𝓞 E)) :=
    {w ∈ arith_frob_set (gal_of_fixed_field σ) | (Ideal.absNorm w.asIdeal : ℝ) ≤ x} with hS2
  set height_one_set : Set (HeightOneSpectrum (𝓞 E)) :=
    {w | (Ideal.absNorm w.asIdeal : ℝ) ≤ x ∧ ¬ (Ideal.absNorm w.asIdeal).Prime} with h_mem_set
  set height_one_set_2 : Set (HeightOneSpectrum (𝓞 E)) :=
    {w | w.asIdeal ∣ differentIdeal ℤ (𝓞 E)} with h_divides_diff
  have hA : height_one_spectrum_counting (arith_frob_set (gal_of_fixed_field σ)) x = extended_structure_polynomial_ring_hom_triangulation.ncard := rfl
  have h_u_nonempty : U * n = z * height_one_spectrum_counting (arith_frob_set σ) x := frobenius_prime_counting_formula σ x
  have hnpos : 0 < n := orderOf_pos σ
  have hzpos : 0 < z := Nat.card_pos
  have h_finite_5 : extended_structure_polynomial_ring_hom_triangulation.Finite := finite_primes_bounded_norm _ _ x
  have h_val_bound_9 : U ≤ extended_structure_polynomial_ring_hom_triangulation.ncard := by
    rw [hU, ← (inj_on_frobenius_map σ x).ncard_image]
    apply Set.ncard_le_ncard _ h_finite_5
    rintro _ ⟨Q, hQ, rfl⟩
    exact maps_to_bounded_frobenius_set σ x hQ
  have hAU : extended_structure_polynomial_ring_hom_triangulation.ncard ≤ U + height_one_set.ncard + height_one_set_2.ncard := by
    have hsub : extended_structure_polynomial_ring_hom_triangulation ⊆ (restrict_height_one_spectrum E '' inertia_trivial_arith_frob_bounded_set σ x ∪ height_one_set) ∪ height_one_set_2 := by
      rintro w ⟨hw, hwx⟩
      by_cases hp : (Ideal.absNorm w.asIdeal).Prime
      · by_cases hd : w.asIdeal ∣ differentIdeal ℤ (𝓞 E)
        · exact Or.inr hd
        · obtain ⟨Q, hQ, h_lies_over_3⟩ := height_one_prime_lifts_to_frobenius_set w hw hp hd
          exact Or.inl (Or.inl ⟨Q, ⟨hQ.1, hQ.2.1, hQ.2.2.trans hwx⟩, h_lies_over_3⟩)
      · exact Or.inl (Or.inr ⟨hwx, hp⟩)
    have hfin : ((restrict_height_one_spectrum E '' inertia_trivial_arith_frob_bounded_set σ x ∪ height_one_set) ∪ height_one_set_2).Finite :=
      (((inertia_trivial_arith_frob_bounded_finite σ x).image _).union
        ((finite_primes_bounded_norm E Set.univ x).subset (fun w hw => ⟨trivial, hw.1⟩))).union
        (finite_primes_dividing_discriminant E)
    calc extended_structure_polynomial_ring_hom_triangulation.ncard ≤ ((restrict_height_one_spectrum E '' inertia_trivial_arith_frob_bounded_set σ x ∪ height_one_set) ∪ height_one_set_2).ncard :=
          Set.ncard_le_ncard hsub hfin
      _ ≤ (restrict_height_one_spectrum E '' inertia_trivial_arith_frob_bounded_set σ x ∪ height_one_set).ncard + height_one_set_2.ncard := Set.ncard_union_le _ _
      _ ≤ (restrict_height_one_spectrum E '' inertia_trivial_arith_frob_bounded_set σ x).ncard + height_one_set.ncard + height_one_set_2.ncard := by
          gcongr; exact Set.ncard_union_le _ _
      _ ≤ U + height_one_set.ncard + height_one_set_2.ncard := by
          gcongr; exact Set.ncard_image_le (inertia_trivial_arith_frob_bounded_finite σ x)
  have hB1 : (height_one_set.ncard : ℝ) ≤ Module.finrank ℚ E * √x :=
    height_one_spectrum_bound_artin_l_function_frobenius E x (by linarith)
  have etale_lifting_3 : (height_one_set_2.ncard : ℝ) * Real.log 2 ≤ log_discriminant_langlands_hecke_rh E := different_ideal_log_bound E
  have h_diff_determinant : conjugacy_class_density σ = 1 / (z : ℝ) := conjugacy_class_size_equals_inverse_centralizer_card σ
  have h_conj_density : conjugacy_class_density (gal_of_fixed_field σ) = 1 / (n : ℝ) := by
    rw [abelian_group_conjugacy_class_size (gal_fixed_field_is_abelian σ), card_gal_fixed_field_eq_order]
  have h_intro_24 : (Module.finrank ℚ L : ℝ) = Module.finrank ℚ E * n := by
    rw [tower_degree_formula σ]; push_cast; ring
  have hdisc : (n : ℝ) * log_discriminant_langlands_hecke_rh E ≤ log_discriminant_langlands_hecke_rh L := by
    have := tower_inequality_langlands_hecke_rh E L
    rwa [finrank_fixed_field_eq_order] at this
  have hℓ : 0 ≤ log_discriminant_langlands_hecke_rh L := nonneg_of_invariant L
  have h_log_two_nonneg : 0.69 < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have rank_subset_le : 6.2 ≤ Real.log x := by
    have e : Real.log ((2 : ℝ) ^ 9) = 9 * Real.log 2 := by rw [Real.log_pow]; norm_num
    have : Real.log ((2 : ℝ) ^ 9) ≤ Real.log x := Real.log_le_log (by norm_num) (by linarith)
    linarith
  have hsx : 31 ≤ √x := (Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
  have h_n_inl : 0 ≤ (Module.finrank ℚ L : ℝ) := Nat.cast_nonneg _
  set T := √x * (log_discriminant_langlands_hecke_rh L + Module.finrank ℚ L * Real.log x) with hT
  have hnR : (0 : ℝ) < n := by exact_mod_cast hnpos
  have h_coord_2 : (0 : ℝ) < z := by exact_mod_cast hzpos
  have habs : |(extended_structure_polynomial_ring_hom_triangulation.ncard : ℝ) - alternating_bilinear_trace_nondegenerate x / n| ≤ C * T / n := by
    have e1 : conjugacy_class_density (gal_of_fixed_field σ) * alternating_bilinear_trace_nondegenerate x = alternating_bilinear_trace_nondegenerate x / n := by rw [h_conj_density]; ring
    have e2 : C * conjugacy_class_density (gal_of_fixed_field σ) * √x *
        (log_discriminant_langlands_hecke_rh L + Module.finrank ℚ L * Real.log x) = C * T / n := by rw [h_conj_density, hT]; ring
    rw [← hA, ← e1, ← e2]; exact hab
  have h_u_le_ncard : (U : ℝ) ≤ extended_structure_polynomial_ring_hom_triangulation.ncard := by exact_mod_cast h_val_bound_9
  have ncard_leq_sum : (extended_structure_polynomial_ring_hom_triangulation.ncard : ℝ) ≤ U + height_one_set.ncard + height_one_set_2.ncard := by exact_mod_cast hAU
  have hcz : (height_one_spectrum_counting (arith_frob_set σ) x : ℝ) * z = U * n := by
    have : (U : ℝ) * n = z * height_one_spectrum_counting (arith_frob_set σ) x := by exact_mod_cast h_u_nonempty
    linarith
  have hB : (n : ℝ) * height_one_set.ncard + n * height_one_set_2.ncard ≤ T / 2 :=
    sum_bound_half_T hB1 h_intro_24 hnR.le hsx h_n_inl etale_lifting_3 hdisc (Nat.cast_nonneg _) h_log_two_nonneg hℓ rank_subset_le hT
  rw [h_diff_determinant]
  have hgoal : (C + 1 / 2) * (1 / (z : ℝ)) * √x * (log_discriminant_langlands_hecke_rh L + Module.finrank ℚ L * Real.log x) =
      (C + 1 / 2) * (1 / (z : ℝ)) * T := by rw [hT]; ring
  rw [hgoal]
  exact approximation_error_bound_zeta_zero_counting_bounds_2 hnR h_coord_2 hcz habs h_u_le_ncard ncard_leq_sum hB

open artin_l_function_frobenius in
private theorem counting_error_small_x {C : ℝ} (hC : 3 / 2 ≤ C) (K L : Type) [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] [IsGalois K L] (σ : Gal(L/K)) (x : ℝ)
    (hx : 2 ≤ x) (hx' : x ≤ 1000) :
    |(height_one_spectrum_counting (arith_frob_set σ) x : ℝ) - conjugacy_class_density σ * alternating_bilinear_trace_nondegenerate x| ≤
      (C + 1 / 2) * conjugacy_class_density σ * √x * (log_discriminant_langlands_hecke_rh L + Module.finrank ℚ L * Real.log x) := by
  have hcd : 0 ≤ conjugacy_class_density σ := by unfold conjugacy_class_density; positivity
  have hN1 : (1 : ℝ) ≤ Module.finrank ℚ L :=
    Nat.one_le_cast.mpr (Module.finrank_pos (R := ℚ) (M := L))
  have nonvanishing_log_representation : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hsq : 0 ≤ √x := Real.sqrt_nonneg x
  have hℓ : 0 ≤ log_discriminant_langlands_hecke_rh L := nonneg_of_invariant L
  have hP := prime_pow_count_upper_bound x hx (by linarith)
  have fiber_count_indexed := bound_on_partial_sum_coefficients σ x (by linarith)
  have h_one_le_pow_10 := bound_on_by_log x hx (by linarith)
  have h_trace_nonneg : 0 ≤ alternating_bilinear_trace_nondegenerate x := by
    unfold alternating_bilinear_trace_nondegenerate
    apply intervalIntegral.integral_nonneg hx
    intro u hu
    have : 0 < Real.log u := Real.log_pos (by linarith [hu.1])
    positivity
  have hc0 : (0 : ℝ) ≤ height_one_spectrum_counting (arith_frob_set σ) x := Nat.cast_nonneg _
  have hM : 0 ≤ 3 / 2 * √x * Real.log x := by positivity
  have h_density_nonneg : 0 ≤ conjugacy_class_density σ * Module.finrank ℚ L := mul_nonneg hcd (by linarith)
  have hA : (height_one_spectrum_counting (arith_frob_set σ) x : ℝ) ≤
      conjugacy_class_density σ * Module.finrank ℚ L * (3 / 2 * √x * Real.log x) :=
    fiber_count_indexed.trans (mul_le_mul_of_nonneg_left hP h_density_nonneg)
  have hB : conjugacy_class_density σ * alternating_bilinear_trace_nondegenerate x ≤
      conjugacy_class_density σ * Module.finrank ℚ L * (3 / 2 * √x * Real.log x) := by
    have h1 : conjugacy_class_density σ * alternating_bilinear_trace_nondegenerate x ≤ conjugacy_class_density σ * (3 / 2 * √x * Real.log x) :=
      mul_le_mul_of_nonneg_left h_one_le_pow_10 hcd
    nlinarith [mul_nonneg (mul_nonneg hcd hM) (sub_nonneg.mpr hN1)]
  have hR : conjugacy_class_density σ * Module.finrank ℚ L * (3 / 2 * √x * Real.log x) ≤
      (C + 1 / 2) * conjugacy_class_density σ * √x * (log_discriminant_langlands_hecke_rh L + Module.finrank ℚ L * Real.log x) := by
    have e : (C + 1 / 2) * conjugacy_class_density σ * √x * (log_discriminant_langlands_hecke_rh L + Module.finrank ℚ L * Real.log x) -
        conjugacy_class_density σ * Module.finrank ℚ L * (3 / 2 * √x * Real.log x) =
        (C + 1 / 2) * (conjugacy_class_density σ * √x * log_discriminant_langlands_hecke_rh L) +
          (C - 1) * (conjugacy_class_density σ * √x * Module.finrank ℚ L * Real.log x) := by ring
    have h1 : 0 ≤ conjugacy_class_density σ * √x * log_discriminant_langlands_hecke_rh L := by positivity
    have h2 : 0 ≤ conjugacy_class_density σ * √x * Module.finrank ℚ L * Real.log x := by positivity
    have h3 : 0 ≤ (C + 1 / 2) * (conjugacy_class_density σ * √x * log_discriminant_langlands_hecke_rh L) :=
      mul_nonneg (by linarith) h1
    have h4 : 0 ≤ (C - 1) * (conjugacy_class_density σ * √x * Module.finrank ℚ L * Real.log x) :=
      mul_nonneg (by linarith) h2
    linarith
  have h_nonneg_11 : 0 ≤ conjugacy_class_density σ * alternating_bilinear_trace_nondegenerate x := mul_nonneg hcd h_trace_nonneg
  rw [abs_sub_le_iff]
  constructor <;> linarith

theorem main_result_zeta_zero_counting_bounds {C : ℝ} (hC : 3 / 2 ≤ C) (h : bounded_galois_error C) :
    galois_prime_count_error_bound (C + 1 / 2) := by
  intro K L _ _ _ _ _ _ σ x hx
  rcases le_or_gt 1000 x with h1 | h1
  · exact counting_error_large_x h K L σ x h1
  · exact counting_error_small_x hC K L σ x hx h1.le

end zeta_zero_counting_bounds
end invariant_function_structure

