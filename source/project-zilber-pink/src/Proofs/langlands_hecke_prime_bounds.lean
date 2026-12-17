import Mathlib
import Proofs.hecke_character_lseries
import Proofs.galois_prime_count_linnik
import Proofs.galois_error_prime_ideal_bound
import Proofs.log_discriminant_bounds
import Proofs.galois_fixed_field_degree
import Proofs.frobenius_prime_counting
import Proofs.frobenius_inertia_restriction_2
import Proofs.prime_lifts_frobenius_set
import Proofs.height_one_spectrum_bound
import Proofs.height_one_spectrum_norm

namespace invariant_function_structure

open NumberField IsDedekindDomain artin_l_function_frobenius

noncomputable section

private theorem height_one_primes_bounded_finite (F : Type) [Field F] [NumberField F]
    (S : Set (HeightOneSpectrum (𝓞 F))) (x : ℝ) :
    {v ∈ S | (Ideal.absNorm v.asIdeal : ℝ) ≤ x}.Finite := by
  apply (spectrum_fiber_properties.finite_height_one_spectrum_bounded_norm (K := F) ⌊x⌋₊).subset
  intro v boolean_component_weight
  exact Nat.le_floor boolean_component_weight.2

private theorem ramified_primes_finite_langlands_hecke_rh (F : Type) [Field F] [NumberField F] :
    {w : HeightOneSpectrum (𝓞 F) | w.asIdeal ∣ differentIdeal ℤ (𝓞 F)}.Finite :=
  Ideal.finite_factors (differentIdeal_ne_bot)

private theorem approximation_error_bound_langlands_hecke_rh {C T n z U A c germ_valuation_axioms etale_lifting alternating_bilinear_trace_nondegenerate : ℝ} (hC : 0 ≤ C) (hn : 0 < n) (hz : 0 < z)
    (hc : c * z = U * n) (habs : |A - alternating_bilinear_trace_nondegenerate / n| ≤ C * T / n) (h_val_bound_9 : U ≤ A)
    (hAU : A ≤ U + germ_valuation_axioms + etale_lifting) (hB1 : n * germ_valuation_axioms ≤ 2 * T) (etale_lifting_3 : n * etale_lifting ≤ 2 * T) :
    |c - 1 / z * alternating_bilinear_trace_nondegenerate| ≤ (C + 4) * (1 / z) * T := by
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
    _ ≤ (C * T + (2 * T + 2 * T)) / z := by gcongr
    _ = (C + 4) * (1 / z) * T := by field_simp; ring

private theorem scaled_product_bound_langlands_hecke_rh {n germ_valuation_axioms pair_index_with_even_embedding sum_x_coords N T : ℝ} (hB1 : germ_valuation_axioms ≤ pair_index_with_even_embedding * sum_x_coords) (hN : N = pair_index_with_even_embedding * n)
    (hn : 0 ≤ n) (hsx : 0 ≤ sum_x_coords) (h_n_inl : 0 ≤ N) (iterated_tower_bounds_3 : sum_x_coords * N * 0.69 ≤ T) :
    n * germ_valuation_axioms ≤ 2 * T := by
  have h1 : n * germ_valuation_axioms ≤ sum_x_coords * N := by rw [hN]; nlinarith
  have h2 : 0 ≤ sum_x_coords * N := mul_nonneg hsx h_n_inl
  nlinarith

private theorem scaled_product_bound_two {n etale_lifting lE ℓ sum_x_coords T theta_log_map : ℝ} (etale_lifting_3 : etale_lifting * theta_log_map ≤ lE) (hdisc : n * lE ≤ ℓ)
    (hn : 0 ≤ n) (etale_lifting_nonneg : 0 ≤ etale_lifting) (hlg : 0.69 < theta_log_map) (analytic_approx_3 : sum_x_coords * ℓ ≤ T) (hsx : 1 ≤ sum_x_coords)
    (hℓ : 0 ≤ ℓ) : n * etale_lifting ≤ 2 * T := by
  have h1 : n * etale_lifting * theta_log_map ≤ ℓ := by nlinarith
  have h2 : n * etale_lifting * 0.69 ≤ ℓ := by nlinarith [mul_nonneg hn etale_lifting_nonneg]
  nlinarith

theorem predicate_transfer_C_plus_4 {C : ℝ} (hC : 0 ≤ C) (h : bounded_galois_error C) :
    galois_prime_count_error_bound (C + 4) := by
  intro K L _ _ _ _ _ _ σ x hx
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
  have h_finite_5 : extended_structure_polynomial_ring_hom_triangulation.Finite := height_one_primes_bounded_finite _ _ x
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
        ((height_one_primes_bounded_finite E Set.univ x).subset (fun w hw => ⟨trivial, hw.1⟩))).union
        (ramified_primes_finite_langlands_hecke_rh E)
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
  have h_height_bound_44 : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx
  have hsx : 1 ≤ √x := Real.one_le_sqrt.mpr (by linarith)
  have h_n_inl : 0 ≤ (Module.finrank ℚ L : ℝ) := Nat.cast_nonneg _
  set T := √x * (log_discriminant_langlands_hecke_rh L + Module.finrank ℚ L * Real.log x) with hT
  have analytic_approx_3 : √x * log_discriminant_langlands_hecke_rh L ≤ T := by
    rw [hT]; nlinarith [Real.sqrt_nonneg x, mul_nonneg h_n_inl (le_trans (Real.log_nonneg (by norm_num)) h_height_bound_44)]
  have iterated_tower_bounds_3 : √x * Module.finrank ℚ L * 0.69 ≤ T := by
    rw [hT]; nlinarith [Real.sqrt_nonneg x, mul_nonneg (Real.sqrt_nonneg x) h_n_inl]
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
  have ncard_bound : (n : ℝ) * height_one_set.ncard ≤ 2 * T := scaled_product_bound_langlands_hecke_rh hB1 h_intro_24 hnR.le (Real.sqrt_nonneg x) h_n_inl iterated_tower_bounds_3
  have ncard_bound_2 : (n : ℝ) * height_one_set_2.ncard ≤ 2 * T :=
    scaled_product_bound_two etale_lifting_3 hdisc hnR.le (Nat.cast_nonneg _) h_log_two_nonneg analytic_approx_3 hsx hℓ
  rw [h_diff_determinant]
  have hgoal : (C + 4) * (1 / (z : ℝ)) * √x * (log_discriminant_langlands_hecke_rh L + Module.finrank ℚ L * Real.log x) =
      (C + 4) * (1 / (z : ℝ)) * T := by rw [hT]; ring
  rw [hgoal]
  exact approximation_error_bound_langlands_hecke_rh hC hnR h_coord_2 hcz habs h_u_le_ncard ncard_leq_sum ncard_bound ncard_bound_2

theorem predicate_transfer_C {C : ℝ} (hC : 0 ≤ C) (h : small_prime_ideal_exists C) :
    small_prime_ideal_in_galois C := by
  intro K L _ _ _ _ _ _ σ hn
  obtain ⟨w, hw, hp, hd, hle⟩ := h (fixed_field_of_zpowers σ) L (gal_fixed_field_is_abelian σ) (gal_of_fixed_field σ) hn
  have hd' := height_one_not_div_different_ideal (L := L) w hd
  obtain ⟨Q, hQ, h_lies_over_3⟩ := height_one_prime_lifts_to_frobenius_set w hw hp hd'
  have hnorm := abs_norm_height_one_spectrum_preserved hQ
  rw [h_lies_over_3] at hnorm
  refine ⟨restrict_height_one_spectrum K Q, ⟨Q.asIdeal, Q.isMaximal, rfl, hQ.1, hQ.2.1⟩, ?_, ?_⟩
  · show (Ideal.absNorm (Q.asIdeal.under (𝓞 K))).Prime
    rw [← hnorm]; exact hp
  · show (Ideal.absNorm (Q.asIdeal.under (𝓞 K)) : ℝ) ≤ C * log_discriminant_langlands_hecke_rh L ^ 2
    rw [← hnorm]; exact hle

end

end invariant_function_structure
