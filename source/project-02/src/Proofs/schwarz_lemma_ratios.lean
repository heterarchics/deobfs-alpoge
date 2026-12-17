import Proofs.valuation_order_transfer

noncomputable section

namespace bounded_height_framework.height_bound_conjectures_2.mordell_heights_and_laurent_derivatives

open NumberField Module Polynomial MeasureTheory Height IntermediateField Filter
open scoped LaurentSeries ENNReal Real
open bounded_height_framework.height_bound_conjectures_2.Field bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting

namespace schwarz_lemma_ratios

def color_count {R : Type} [CommRing R] (t x y : R) : R :=
  (5 * t ^ 2 - 6 * t + 5) * x ^ 4 - (18 * t ^ 2 - 12 * t + 2) * x ^ 3 +
    (27 * t ^ 2 - 18 * t + 3) * x ^ 2 - (20 * t ^ 2 - 12 * t) * x + 6 * t ^ 2 -
      ((2 * t - 2) * x - 2 * t) * y

def den {R : Type} [CommRing R] (t x : R) : R := (t - 3) ^ 2 * x ^ 4

theorem as_ratio {K : Type} [Field K] (t x y : K) : rational_function t x y = color_count t x y / den t x := rfl

theorem numerator_commutes_with_ring_hom {R S F : Type} [CommRing R] [CommRing S] [FunLike F R S] [RingHomClass F R S]
    (φ : F) (t x y : R) :
    φ (color_count t x y) = color_count (φ t) (φ x) (φ y) := by
  simp only [color_count, map_sub, map_add, map_mul, map_pow, map_ofNat]

theorem den_commutes_with_ring_hom {R S F : Type} [CommRing R] [CommRing S] [FunLike F R S] [RingHomClass F R S]
    (φ : F) (t x : R) :
    φ (den t x) = den (φ t) (φ x) := by
  simp only [den, map_sub, map_mul, map_pow, map_ofNat]

theorem valuation_map_compat (κ : Type) [Field κ] (t : ℕ) :
    (combined_field_map (t : ℤ)).map (Int.castRingHom κ) = combined_field_map (t : κ) := by
  simp [combined_field_map]

theorem hahn_series_of_power_series_neg_coeff_zero_schwarz_lemma_ratios {k : Type} [Field k] (q : PowerSeries k) (n : ℤ) (hn : n < 0) :
    (HahnSeries.ofPowerSeries ℤ k q).coeff n = 0 := by
  rw [HahnSeries.ofPowerSeries_apply]
  apply HahnSeries.embDomain_of_notMem_range
  rintro ⟨m, rfl⟩
  simp at hn
  omega

theorem poly_bound_coeff_zero {k : Type} [Field k] (q : PowerSeries k) :
    (HahnSeries.ofPowerSeries ℤ k q).coeff 0 = PowerSeries.constantCoeff q := by
  have h0 := HahnSeries.ofPowerSeries_apply_coeff (Γ := ℤ) q 0
  simp only [Nat.cast_zero] at h0
  rw [h0, PowerSeries.coeff_zero_eq_constantCoeff_apply]

theorem hahn_series_of_power_series_order_zero_schwarz_lemma_ratios {k : Type} [Field k] (q : PowerSeries k)
    (hq : PowerSeries.constantCoeff q ≠ 0) : (HahnSeries.ofPowerSeries ℤ k q).order = 0 := by
  have h0 : (HahnSeries.ofPowerSeries ℤ k q).coeff 0 ≠ 0 := by rw [poly_bound_coeff_zero]; exact hq
  refine le_antisymm (HahnSeries.order_le_of_coeff_ne_zero h0) ?_
  by_contra hlt
  rw [not_le] at hlt
  have h1 := hahn_series_of_power_series_neg_coeff_zero_schwarz_lemma_ratios q _ hlt
  rw [HahnSeries.coeff_order_eq_zero] at h1
  exact h0 (by rw [h1]; rfl)

theorem height_with_iff {K : Type} [Field K] [Algebra ℚ K] (t : ℕ) (x y : K) (a b : ℚ)
    (j : K →ₐ[ℚ] ℚ⸨X⸩) (h : hahn_series_embedding_condition j x y a b) (hd : den (t : ℚ) a ≠ 0)
    (hn : color_count (t : ℚ) a b ≠ 0) :
    (j (rational_function (algebraMap ℚ K t) x y)).order = 0 ∧
      (j (rational_function (algebraMap ℚ K t) x y)).coeff 0 = color_count (t : ℚ) a b / den (t : ℚ) a := by
  obtain ⟨hx, hy0, hyb, hb⟩ := h
  set ι := HahnSeries.ofPowerSeries ℤ ℚ
  set w := (j y).powerSeriesPart with hw
  have hwy : ι w = j y := by
    rw [hw, LaurentSeries.ofPowerSeries_powerSeriesPart, hy0, neg_zero, HahnSeries.single_zero_one,
      one_mul]
  have hw0 : PowerSeries.constantCoeff w = b := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hw, LaurentSeries.powerSeriesPart_coeff,
      hy0]
    simpa using hyb
  have hxs : j x = ι (PowerSeries.C a + PowerSeries.X) := by
    rw [hx, map_add, HahnSeries.ofPowerSeries_X]
    rfl
  have height_one_spectrum_of_maximal : j (algebraMap ℚ K t) = ι (t : PowerSeries ℚ) := by
    simp only [map_natCast]
  have hc0 : PowerSeries.constantCoeff (PowerSeries.C a + PowerSeries.X) = a := by simp
  set P := color_count (t : PowerSeries ℚ) (PowerSeries.C a + PowerSeries.X) w
  set Q := den (t : PowerSeries ℚ) (PowerSeries.C a + PowerSeries.X)
  have hP : PowerSeries.constantCoeff P = color_count (t : ℚ) a b := by
    rw [numerator_commutes_with_ring_hom, map_natCast, hc0, hw0]
  have hQ : PowerSeries.constantCoeff Q = den (t : ℚ) a := by
    rw [den_commutes_with_ring_hom, map_natCast, hc0]
  have h_log_height_nonneg_2 : PowerSeries.constantCoeff Q ≠ 0 := hQ ▸ hd
  have inv_log_sq_bound : j (rational_function (algebraMap ℚ K t) x y) = ι (P * Q⁻¹) := by
    rw [as_ratio, map_div₀, numerator_commutes_with_ring_hom j, den_commutes_with_ring_hom j, height_one_spectrum_of_maximal, hxs, ← hwy, ← numerator_commutes_with_ring_hom ι, ← den_commutes_with_ring_hom ι,
      map_mul, div_eq_mul_inv]
    congr 1
    symm
    apply eq_inv_of_mul_eq_one_right
    rw [← map_mul, PowerSeries.mul_inv_cancel _ h_log_height_nonneg_2, map_one]
  have hPQ : PowerSeries.constantCoeff (P * Q⁻¹) = color_count (t : ℚ) a b / den (t : ℚ) a := by
    rw [map_mul, PowerSeries.constantCoeff_inv, hP, hQ, div_eq_mul_inv]
  refine ⟨?_, ?_⟩
  · rw [inv_log_sq_bound]
    apply hahn_series_of_power_series_order_zero_schwarz_lemma_ratios
    rw [hPQ]
    exact div_ne_zero hn hd
  · rw [inv_log_sq_bound, poly_bound_coeff_zero, hPQ]

theorem inverse_in_R {K L : Type} [Field K] [Field L] {V : ValuationSubring K} (ρ : V →+* L)
    (hρ : Function.Surjective ρ) (z : V) (hz : ρ z ≠ 0) : (z : K)⁻¹ ∈ V := by
  have existence_of_differentiable_determinant_function : RingHom.ker ρ = IsLocalRing.maximalIdeal V :=
    IsLocalRing.eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective ρ hρ)
  have hu : IsUnit z := by
    by_contra hu
    apply hz
    rw [← RingHom.mem_ker, existence_of_differentiable_determinant_function, IsLocalRing.mem_maximalIdeal]
    exact hu
  obtain ⟨v, frame_derivative_formula⟩ := hu.exists_right_inv
  have hv' : (z : K) * (v : K) = 1 := by
    have := congrArg Subtype.val frame_derivative_formula
    simpa using this
  rw [← eq_inv_of_mul_eq_one_right hv']
  exact v.2

theorem finrank_quotient_tower {K K' : Type} [Field K] [Field K'] [Algebra ℚ K] [Algebra K K']
    [Algebra ℚ K'] [IsScalarTower ℚ K K'] (x : K) (d n : ℕ) (hx : finrank ℚ⟮x⟯ K = d)
    (hd : 0 < d) (hK : finrank K K' = n) (hn : 0 < n) :
    finrank ℚ⟮algebraMap K K' x⟯ K' = d * n := by
  set E := ℚ⟮x⟯
  haveI : FiniteDimensional E K := Module.finite_of_finrank_pos (by omega)
  haveI : FiniteDimensional K K' := Module.finite_of_finrank_pos (by omega)
  have h1 : finrank E K' = d * n := by rw [← Module.finrank_mul_finrank E K K', hx, hK]
  set ι := IsScalarTower.toAlgHom ℚ K K'
  have is_unit_preserved_under_ring_map : E.map ι = ℚ⟮algebraMap K K' x⟯ := by
    rw [IntermediateField.adjoin_map, Set.image_singleton]
    rfl
  let f : E →+* ↥(E.map ι) := (ι.toRingHom.comp (algebraMap E K)).codRestrict
    (E.map ι).toSubring (fun z => ⟨z, z.2, rfl⟩)
  have hf : Function.Bijective f := by
    refine ⟨fun a b h => ?_, fun ⟨z, hz⟩ => ?_⟩
    · apply Subtype.ext
      have := congrArg Subtype.val h
      exact ι.toRingHom.injective this
    · obtain ⟨y, hy, rfl⟩ := hz
      exact ⟨⟨y, hy⟩, rfl⟩
  have h2 : finrank (E.map ι) K' = d * n := by
    rw [← h1]
    symm
    refine Algebra.finrank_eq_of_equiv_equiv (RingEquiv.ofBijective f hf) (RingEquiv.refl K') ?_
    ext z
    rfl
  rw [is_unit_preserved_under_ring_map] at h2
  exact h2

theorem zmod_to_witt_cast_hom (b : extended_structure_field_extension_valuation) (h_genus_two_prop : existence_of_root_extension) (hyp : valuation_ring_existence_for_polynomial_relation) (red : absolute_value_integral_bound)
    (h_main_prop : genus_bound_for_cubic_relation) (n t : ℕ) (hn : 0 < n) {K0 K' : Type} [Field K0] [Field K']
    [Algebra ℚ K0] [Algebra K0 K'] [Algebra ℚ K'] [IsScalarTower ℚ K0 K'] {x y : K0}
    (hH : good_pair_transcendental_pair_hyperelliptic (combined_field_map (t : ℚ)) x y) {w : K'}
    (hw : is_root_of_minpoly_degree n (rational_function (algebraMap ℚ K0 t) x y) w) (v : FinitePlace ℚ)
    (frame_derivative_formula : v (6 * n * (t * (t + 1) * (3 * t - 1) * (t - 3))) = 1) :
    local_growth_realization K' (2 * n + 1 - n.gcd 4) v.1 := by
  set N : ℤ := 6 * n * ((t : ℤ) * (t + 1) * (3 * t - 1) * (t - 3)) with hN
  have h_weight_cond_2 : v (N : ℚ) = 1 := by
    rw [hN]
    push_cast
    exact frame_derivative_formula
  have hfac : ∀ (κ : Type) [Field κ], (N : κ) ≠ 0 → (6 : κ) ≠ 0 ∧ (n : κ) ≠ 0 ∧
      (t : κ) * (t + 1) * (3 * t - 1) * (t - 3) ≠ 0 := by
    intro κ _ h
    rw [hN] at h
    push_cast at h
    obtain ⟨h', hP⟩ := mul_ne_zero_iff.mp h
    obtain ⟨reduction_coordinate_height_dichotomy, hn'⟩ := mul_ne_zero_iff.mp h'
    exact ⟨reduction_coordinate_height_dichotomy, hn', hP⟩
  have cone_satisfaction : ∀ (κ : Type) [Field κ], (N : κ) ≠ 0 → degree_preservation_with_transcendental 2 (combined_field_map (t : κ)) := by
    intro κ _ h
    obtain ⟨reduction_coordinate_height_dichotomy, -, hP⟩ := hfac κ h
    exact (b.h_genus_two_property κ t reduction_coordinate_height_dichotomy).1 hP
  have h_intro_var_35 : good_pair_transcendental_pair_hyperelliptic ((combined_field_map (t : ℤ)).map (Int.castRingHom ℚ)) x y := by
    rw [valuation_map_compat]
    exact hH
  obtain ⟨V, κ, L, _, _, _, ρ, hxV, hyV, hfin, h_kappa_3, h_main_bound_4, h_last_condition⟩ :=
    hyp ℚ K0 (combined_field_map (t : ℤ)) N x y v (fun κ _ h => by
      have hg := cone_satisfaction κ h
      rw [valuation_map_compat]
      exact ⟨hg.1, hg.2.1, by rw [hg.2.2.1]; norm_num⟩) h_weight_cond_2 h_intro_var_35
  rw [valuation_map_compat] at h_last_condition
  obtain ⟨h_six_ne_zero, h_factor_component, h_choose_witness_4⟩ := hfac κ h_kappa_3
  haveI := hfin
  set xV : V := ⟨x, hxV⟩
  set construction_exists : V := ⟨y, hyV⟩
  have h_aeval_zero_26 : ρ xV ≠ 0 := fun h0 => h_main_bound_4.2.2.2.1 (RingHom.mem_range.mpr ⟨0, by rw [map_zero, h0]⟩)
  have h_final_bound_4 : (t : L) - 3 ≠ 0 := by
    have e : (t : L) - 3 = algebraMap κ L ((t : κ) - 3) := by
      simp only [map_sub, map_natCast, map_ofNat]
    rw [e]
    exact (_root_.map_ne_zero _).mpr (right_ne_zero_of_mul h_choose_witness_4)
  set formal_derivative_lift : V := den (t : V) xV
  have h_rho_cond : ρ formal_derivative_lift = den (t : L) (ρ xV) := by
    rw [den_commutes_with_ring_hom]
    simp only [map_natCast]
  have rho_ne_zero : ρ formal_derivative_lift ≠ 0 := by
    rw [h_rho_cond]
    exact mul_ne_zero (pow_ne_zero _ h_final_bound_4) (pow_ne_zero _ h_aeval_zero_26)
  have hinv := inverse_in_R ρ h_main_bound_4.2.1 formal_derivative_lift rho_ne_zero
  set perm_invariant_family_pointwise : V := color_count (t : V) xV construction_exists * ⟨(formal_derivative_lift : K0)⁻¹, hinv⟩
  have ceil_p_ratio_cast_eq : ((color_count (t : V) xV construction_exists : V) : K0) = color_count (t : K0) x y := by
    have e := numerator_commutes_with_ring_hom V.subtype (t : V) xV construction_exists
    simp only [map_natCast] at e
    exact e
  have h_deriv_eq_den : (formal_derivative_lift : K0) = den (t : K0) x := by
    have e := den_commutes_with_ring_hom V.subtype (t : V) xV
    simp only [map_natCast] at e
    exact e
  have moller_character_formula : (formal_derivative_lift : K0) ≠ 0 := fun h0 => rho_ne_zero (by rw [show formal_derivative_lift = 0 from Subtype.ext h0, map_zero])
  have h_f_property : (perm_invariant_family_pointwise : K0) = rational_function (algebraMap ℚ K0 t) x y := by
    show ((color_count (t : V) xV construction_exists : V) : K0) * (formal_derivative_lift : K0)⁻¹ = _
    rw [ceil_p_ratio_cast_eq, as_ratio, map_natCast, ← h_deriv_eq_den, div_eq_mul_inv]
  have h_factorization_2 : ρ perm_invariant_family_pointwise = rational_function (algebraMap κ L t) (ρ xV) (ρ construction_exists) := by
    have hmul : perm_invariant_family_pointwise * formal_derivative_lift = color_count (t : V) xV construction_exists := Subtype.ext (by
      show ((color_count (t : V) xV construction_exists : V) : K0) * (formal_derivative_lift : K0)⁻¹ * formal_derivative_lift = _
      rw [inv_mul_cancel_right₀ moller_character_formula])
    have e : ρ perm_invariant_family_pointwise = ρ (color_count (t : V) xV construction_exists) / ρ formal_derivative_lift := by
      rw [eq_div_iff rho_ne_zero, ← map_mul, hmul]
    rw [e, numerator_commutes_with_ring_hom, h_rho_cond, as_ratio]
    simp only [map_natCast]
  have a6_ne_zero : 6 * ((t : κ) * (t + 1) * (3 * t - 1) * (t - 3)) ≠ 0 := mul_ne_zero h_six_ne_zero h_choose_witness_4
  have construction_apply := h_main_prop κ L L n (t : κ) (ρ xV) (ρ construction_exists) inferInstance h_factor_component a6_ne_zero h_last_condition
  obtain ⟨L', _, _, w', hw'⟩ := h_genus_two_prop L n (ρ perm_invariant_family_pointwise) hn (by rw [h_factorization_2]; exact construction_apply.1)
  letI : Algebra κ L' := ((algebraMap L L').comp (algebraMap κ L)).toAlgebra
  haveI : IsScalarTower κ L L' := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have apply_construction_exists := (h_main_prop κ L L' n (t : κ) (ρ xV) (ρ construction_exists) inferInstance h_factor_component a6_ne_zero h_last_condition).2 w'
    (by rw [← h_factorization_2]; exact hw')
  exact red ℚ K0 K' κ L L' v.1 V ρ xV perm_invariant_family_pointwise _ n w w' hn h_main_bound_4 (by rw [h_f_property]; exact hw) hw' apply_construction_exists

end schwarz_lemma_ratios

theorem cof_condition_theorem : cof_condition := by
  intro b h_genus_two_prop eval_exponential_tensor hyp red h_main_prop n t a hn ht ha
  have ht' : (13 : ℚ) ≤ t := by exact_mod_cast ht
  set tower_function_growth_tower_construction : ℚ := (3 * (t : ℚ) ^ 2 - 10 * t - 1) * (3 * (t : ℚ) ^ 2 + 2 * t + 3) *
    ((t : ℚ) ^ 2 + 10 * t - 3) / (32 * ((t : ℚ) - 1) ^ 3 * ((t : ℚ) + 1) ^ 2) with h_place_height_2
  have h1 : (t : ℚ) - 1 ≠ 0 := by intro h; linarith
  have h2 : (t : ℚ) + 1 ≠ 0 := by intro h; linarith
  have h3 : (t : ℚ) - 3 ≠ 0 := by intro h; linarith
  have h4 : (t : ℚ) ^ 2 - 1 ≠ 0 := by intro h; nlinarith
  have h5 : 3 * (t : ℚ) ^ 2 + 6 * t - 1 ≠ 0 := by intro h; nlinarith
  have reduction_coordinate_height_dichotomy : 3 * (t : ℚ) ^ 2 - 10 * t - 1 ≠ 0 := by intro h; nlinarith
  have h7 : 3 * (t : ℚ) ^ 2 + 2 * t + 3 ≠ 0 := by intro h; nlinarith
  have z_sub_x_ne_zero : (t : ℚ) ^ 2 + 10 * t - 3 ≠ 0 := by intro h; nlinarith
  have h_sub_ne_zero : (t : ℚ) ≠ 0 := by intro h; linarith
  have eval_sum_result_2 : 3 * (t : ℚ) - 1 ≠ 0 := by intro h; linarith
  have b_ne_zero_x : tower_function_growth_tower_construction ≠ 0 := by
    rw [h_place_height_2]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero reduction_coordinate_height_dichotomy h7) z_sub_x_ne_zero)
      (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ h1)) (pow_ne_zero _ h2))
  have ha0 : a ≠ 0 := by
    rw [ha]
    exact div_ne_zero h5 (mul_ne_zero four_ne_zero h4)
  have hden : schwarz_lemma_ratios.den (t : ℚ) a ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ h3) (pow_ne_zero _ ha0)
  have hcov : schwarz_lemma_ratios.color_count (t : ℚ) a tower_function_growth_tower_construction = schwarz_lemma_ratios.den (t : ℚ) a := by
    rw [ha, h_place_height_2]
    unfold schwarz_lemma_ratios.color_count schwarz_lemma_ratios.den
    field_simp
    ring
  have hb2 : tower_function_growth_tower_construction ^ 2 = (combined_field_map (t : ℚ)).eval a := by
    rw [ha, h_place_height_2]
    simp only [combined_field_map, eval_mul, eval_add, eval_sub, eval_pow, eval_X, eval_C, eval_ofNat, eval_one]
    field_simp
    ring
  have h_poly_nonzero_2 : (t : ℚ) * (t + 1) * (3 * t - 1) * (t - 3) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero h_sub_ne_zero h2) eval_sum_result_2) h3
  obtain ⟨K0, _, _, x, y, hH⟩ := b.transcendental_pair ℚ (combined_field_map (t : ℚ))
  have h_degree_preserve : degree_preservation_with_transcendental 2 (combined_field_map (t : ℚ)) := (b.h_genus_two_property ℚ (t : ℚ) (by norm_num)).1 h_poly_nonzero_2
  have total_coeff_degree : 0 < (combined_field_map (t : ℚ)).natDegree := by rw [h_degree_preserve.2.2.1]; norm_num
  have hnorm : finrank ℚ⟮x⟯ K0 = 2 :=
    (b.normal ℚ K0 (combined_field_map (t : ℚ)) x y h_degree_preserve.1 h_degree_preserve.2.1 total_coeff_degree hH).1
  obtain ⟨ring_int_embedding, hj0⟩ :=
    b.hahn_embedding_exists ℚ K0 (combined_field_map (t : ℚ)) x y h_degree_preserve.1 h_degree_preserve.2.1 total_coeff_degree hH a tower_function_growth_tower_construction b_ne_zero_x hb2
  have n_lt_q : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  have h_poly_nonzero : 6 * ((t : ℚ) * (t + 1) * (3 * t - 1) * (t - 3)) ≠ 0 :=
    mul_ne_zero (by norm_num) h_poly_nonzero_2
  have h_cg_j_nonneg := h_main_prop ℚ K0 K0 n (t : ℚ) x y inferInstance n_lt_q h_poly_nonzero hH
  obtain ⟨K', _, _, w, hw⟩ := h_genus_two_prop K0 n _ hn h_cg_j_nonneg.1
  letI : Algebra ℚ K' := ((algebraMap K0 K').comp (algebraMap ℚ K0)).toAlgebra
  haveI : IsScalarTower ℚ K0 K' := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hcg := h_main_prop ℚ K0 K' n (t : ℚ) x y inferInstance n_lt_q h_poly_nonzero hH
  obtain ⟨add_order_eq_n, co_intertwining⟩ := schwarz_lemma_ratios.height_with_iff t x y a tower_function_growth_tower_construction ring_int_embedding hj0 hden (hcov ▸ hden)
  obtain ⟨j', hj', -, -⟩ := eval_exponential_tensor ℚ K0 K' n _ w ring_int_embedding 1 n_lt_q hw one_ne_zero add_order_eq_n
    (by rw [co_intertwining, hcov, div_self hden, one_pow])
  refine ⟨K', inferInstance, inferInstance, algebraMap K0 K' x, algebraMap K0 K' y, j', tower_function_growth_tower_construction,
    ?_, ?_, ?_, hcg.2 w hw, ?_⟩
  · have hy := hH.2.1
    rw [← schwarz_lemma_ratios.valuation_map_compat ℚ t, ← algebraMap_int_eq, Polynomial.aeval_map_algebraMap] at hy
    rw [← map_pow, hy, Polynomial.aeval_algebraMap_apply]
  · refine ⟨?_, ?_, ?_, b_ne_zero_x⟩ <;> rw [hj']
    exacts [hj0.1, hj0.2.1, hj0.2.2.1]
  · exact schwarz_lemma_ratios.finrank_quotient_tower x 2 n hnorm two_pos hw.2.2 hn
  · intro v frame_derivative_formula
    exact schwarz_lemma_ratios.zmod_to_witt_cast_hom b h_genus_two_prop hyp red h_main_prop n t hn hH hw v frame_derivative_formula

end bounded_height_framework.height_bound_conjectures_2.mordell_heights_and_laurent_derivatives
