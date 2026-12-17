import Proofs.jacobian_chart_compatibility
import Proofs.power_series_basis_span
import Proofs.power_series_integrality
import Proofs.poly_division_remainder_2
import Proofs.integral_dependence_monic

noncomputable section

open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.coefficient_bundle
open bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting MvPolynomial integrality_power_series mv_poly_division_remainder integral_dependence_monic_equations

variable {R : Type} [CommRing R]

private theorem exponent_bound_m1_lt_a {a b : ℕ} {m : Fin 2 →₀ ℕ} (h : m 0 * a + m 1 * b < a * b) : m 1 < a := by
  by_contra hc
  push Not at hc
  have : a * b ≤ m 1 * b := Nat.mul_le_mul_right b hc
  nlinarith [Nat.zero_le (m 0 * a)]

private theorem coeff_sum_over_fiber {a b : ℕ} {G : MvPolynomial (Fin 2) R}
    (hinj : Set.InjOn (fun m : Fin 2 →₀ ℕ => m 0 * a + m 1 * b) G.support) {m : Fin 2 →₀ ℕ}
    (hm : m ∈ G.support) :
    ∑ m' ∈ G.support with m' 0 * a + m' 1 * b = m 0 * a + m 1 * b, G.coeff m' = G.coeff m := by
  refine Finset.sum_eq_single_of_mem m (Finset.mem_filter.2 ⟨hm, rfl⟩) fun m' hm' kernel_nonzero => ?_
  rw [Finset.mem_filter] at hm'
  exact absurd (hinj hm'.1 hm hm'.2) kernel_nonzero

private theorem interpolation_polynomial_unique {a b : ℕ} {y z : R⸨X⸩} (hab : a.Coprime b) (hy : leading_term_at_k a y)
    (hz : leading_term_at_k b z) {F F' : MvPolynomial (Fin 2) R} (hF : bivariate_vanishing_with_weighted_degree_bound a b y z F)
    (hF' : bivariate_vanishing_with_weighted_degree_bound a b y z F') : F = F' := by
  have key : F - F' = (F - X 1 ^ a + X 0 ^ b) - (F' - X 1 ^ a + X 0 ^ b) := by ring
  have hsupp : ∀ m ∈ (F - F').support, m 1 < a := by
    intro m hm
    rw [key] at hm
    rcases Finset.mem_union.1 (MvPolynomial.support_sub _ _ _ hm) with h | h
    · exact exponent_bound_m1_lt_a (hF.2 m h)
    · exact exponent_bound_m1_lt_a (hF'.2 m h)
  have h0 := homogeneous_poly_vanishing hy hz ((coprime_linear_comb_injOn_second_bounded hab).mono hsupp)
    (by rw [map_sub, hF.1, hF'.1, sub_zero])
  exact sub_eq_zero.1 h0

private theorem coeff_in_subring_jacobian_chart_compatibility_lifting {a b : ℕ} {y z : R⸨X⸩} (hab : a.Coprime b) (hy : leading_term_at_k a y)
    (hz : leading_term_at_k b z) {F : MvPolynomial (Fin 2) R} (S : Subring R) (hF : bivariate_vanishing_with_weighted_degree_bound a b y z F)
    (hyS : coeffs_in_set_up_to_degree (S : Set R) a (a * b) y) (h_witness_5 : coeffs_in_set_up_to_degree (S : Set R) b (a * b) z)
    (m : Fin 2 →₀ ℕ) : F.coeff m ∈ S := by
  set L := F - X 1 ^ a + X 0 ^ b with hL
  have h_norm_bound_4 : F = L + X 1 ^ a - X 0 ^ b := by rw [hL]; ring
  have h_nat_degree_bound_3 : ∀ m : Fin 2 →₀ ℕ, (∀ n < -((m 0 * a + m 1 * b : ℕ) : ℤ), (y ^ m 0 * z ^ m 1).coeff n = 0) ∧
      (y ^ m 0 * z ^ m 1).coeff (-((m 0 * a + m 1 * b : ℕ) : ℤ)) = 1 ∧
      coeffs_in_set_up_to_degree (S : Set R) (m 0 * a + m 1 * b) (a * b) (y ^ m 0 * z ^ m 1) := by
    intro m
    have h1 := power_preserves_order_bound hy (m 0)
    have h2 := power_preserves_order_bound hz (m 1)
    have h12 := power_series_basis_span.weierstrass_mul h1 h2
    exact ⟨h12.2, h12.1, integrality_product_closed S h1.2 h2.2 (valuation_order_mul_pow_subring S hy.2 hyS _) (valuation_order_mul_pow_subring S hz.2 h_witness_5 _)⟩
  have h_aeval_zero_24 : aeval ![y, z] L = y ^ b - z ^ a := by
    rw [hL, map_add, map_sub, hF.1]
    simp only [map_pow, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hinj : Set.InjOn (fun m : Fin 2 →₀ ℕ => m 0 * a + m 1 * b) L.support :=
    (coprime_linear_comb_injOn_second_bounded hab).mono (fun m hm => exponent_bound_m1_lt_a (hF.2 m hm))
  have h_finrank_le_s : ∀ k, ∀ m ∈ L.support, a * b - (m 0 * a + m 1 * b) = k → L.coeff m ∈ S := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
    intro m hm hk
    have h_wm_formula : m 0 * a + m 1 * b < a * b := hF.2 m hm
    set w := m 0 * a + m 1 * b with hw
    have hsum := aeval_mv_coeff_expand y z L (-(w : ℤ))
    rw [← Finset.add_sum_erase _ _ hm, (h_nat_degree_bound_3 m).2.1, mul_one, h_aeval_zero_24] at hsum
    have hlhs : (y ^ b - z ^ a).coeff (-(w : ℤ)) ∈ S := by
      rw [HahnSeries.coeff_sub]
      have e : ((a * b - w : ℕ) : ℤ) - ((b * a : ℕ) : ℤ) = -(w : ℤ) := by
        rw [Nat.cast_sub h_wm_formula.le]; push_cast; ring
      have e' : ((a * b - w : ℕ) : ℤ) - ((a * b : ℕ) : ℤ) = -(w : ℤ) := by
        rw [Nat.cast_sub h_wm_formula.le]; push_cast; ring
      have h1 := valuation_order_mul_pow_subring S hy.2 hyS b (a * b - w) (Nat.sub_le _ _)
      have h2 := valuation_order_mul_pow_subring S hz.2 h_witness_5 a (a * b - w) (Nat.sub_le _ _)
      rw [e] at h1
      rw [e'] at h2
      exact S.sub_mem h1 h2
    have h_prod_bound : ∑ m' ∈ L.support.erase m, L.coeff m' * (y ^ m' 0 * z ^ m' 1).coeff (-(w : ℤ)) ∈ S := by
      refine S.sum_mem fun m' hm' => ?_
      obtain ⟨kernel_nonzero, hm'⟩ := Finset.mem_erase.1 hm'
      set w' := m' 0 * a + m' 1 * b with hw'
      rcases lt_trichotomy w' w with hlt | heq | hgt
      · rw [(h_nat_degree_bound_3 m').1 _ (by omega), mul_zero]
        exact S.zero_mem
      · exact absurd (hinj hm' hm heq) kernel_nonzero
      · have w_lt_ab : w' < a * b := hF.2 m' hm'
        refine S.mul_mem (ih _ (by omega) m' hm' rfl) ?_
        have h3 := (h_nat_degree_bound_3 m').2.2 (w' - w) (by omega)
        have e : ((w' - w : ℕ) : ℤ) - (w' : ℤ) = -(w : ℤ) := by
          rw [Nat.cast_sub hgt.le]; ring
        rw [e] at h3
        exact h3
    have : L.coeff m = (y ^ b - z ^ a).coeff (-(w : ℤ)) -
        ∑ m' ∈ L.support.erase m, L.coeff m' * (y ^ m' 0 * z ^ m' 1).coeff (-(w : ℤ)) := by
      rw [hsum]; ring
    rw [this]
    exact S.sub_mem hlhs h_prod_bound
  have h_algebra_map_mem_6 : ∀ m, L.coeff m ∈ S := by
    intro m
    by_cases hm : m ∈ L.support
    · exact h_finrank_le_s _ m hm rfl
    · rw [MvPolynomial.notMem_support_iff.1 hm]
      exact S.zero_mem
  rw [h_norm_bound_4, MvPolynomial.coeff_sub, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_X_pow, coeff_X_pow]
  refine S.sub_mem (S.add_mem (h_algebra_map_mem_6 m) ?_) ?_ <;> split_ifs
  all_goals first | exact S.one_mem | exact S.zero_mem

private theorem interpolation_polynomial_divides {a b : ℕ} {y z : R⸨X⸩} (hb : 0 < b) (hab : a.Coprime b)
    (hy : leading_term_at_k a y) (hz : leading_term_at_k b z) {F G : MvPolynomial (Fin 2) R} (hF : bivariate_vanishing_with_weighted_degree_bound a b y z F)
    (hG : aeval ![y, z] G = 0) : F ∣ G := by
  obtain ⟨Q, H, canonical_in_open, hH⟩ := mv_poly_division_remainder_degree (a := a) hb hF.2 G
  have h_alg_indep_apply : H = 0 := homogeneous_poly_vanishing hy hz ((coprime_linear_comb_injOn_first_bounded hab).mono hH) (by
    have := congrArg (aeval ![y, z]) canonical_in_open
    rw [map_add, map_mul, hF.1, zero_mul, zero_add, hG] at this
    exact this.symm)
  exact ⟨Q, by rw [canonical_in_open, h_alg_indep_apply, add_zero]⟩

private theorem monic_poly_satisfies_interpolation [Nontrivial R] {a b : ℕ} (ha : 0 < a) (hab : a.Coprime b) {y z : R⸨X⸩}
    (hy : leading_term_at_k a y) (hz : leading_term_at_k b z) {L : MvPolynomial (Fin 2) R} (hL : ∀ m ∈ L.support, m 1 < a)
    (h : aeval ![y, z] (X 1 ^ a + L) = 0) : bivariate_vanishing_with_weighted_degree_bound a b y z (X 1 ^ a + L) := by
  refine ⟨h, ?_⟩
  have hinj : Set.InjOn (fun m : Fin 2 →₀ ℕ => m 0 * a + m 1 * b) L.support :=
    (coprime_linear_comb_injOn_second_bounded hab).mono hL
  have h_a_le_l : aeval ![y, z] L = -(z ^ a) := by
    rw [map_add] at h
    simp only [map_pow, aeval_X, Matrix.cons_val_one] at h
    exact eq_neg_of_add_eq_zero_right h
  have hza : leading_term_at_k (a * b) (z ^ a) := power_preserves_order_bound hz a
  have hle : ∀ m ∈ L.support, m 0 * a + m 1 * b ≤ a * b := by
    by_contra hc
    push Not at hc
    obtain ⟨m, hm, hlt⟩ := hc
    obtain ⟨m₀, hm₀, hsup⟩ := Finset.exists_mem_eq_sup L.support ⟨m, hm⟩
      (fun m : Fin 2 →₀ ℕ => m 0 * a + m 1 * b)
    have hmax : ∀ m' ∈ L.support, m' 0 * a + m' 1 * b ≤ m₀ 0 * a + m₀ 1 * b := fun m' hm' =>
      hsup ▸ Finset.le_sup (f := fun m : Fin 2 →₀ ℕ => m 0 * a + m 1 * b) hm'
    have h_det_norm_lower_bound : a * b < m₀ 0 * a + m₀ 1 * b := lt_of_lt_of_le hlt (hmax m hm)
    obtain ⟨-, htop⟩ := aeval_coeff_at_neg_degree_bound hy hz L hmax
    rw [coeff_sum_over_fiber hinj hm₀, h_a_le_l, HahnSeries.coeff_neg, hza.2 _ (by push_cast; omega), neg_zero] at htop
    exact (MvPolynomial.mem_support_iff.1 hm₀) htop.symm
  obtain ⟨-, htop⟩ := aeval_coeff_at_neg_degree_bound (N := a * b) hy hz L hle
  rw [h_a_le_l, HahnSeries.coeff_neg, show (-((a * b : ℕ) : ℤ)) = -((a * b : ℕ) : ℤ) from rfl, hza.1] at htop
  set reduction_maps_element_into_image : Fin 2 →₀ ℕ := Finsupp.single 0 b with hmb
  have h_reduction_eq_b : reduction_maps_element_into_image 0 = b := by simp [hmb]
  have h_reduction_zero : reduction_maps_element_into_image 1 = 0 := by simp [hmb]
  have reduction_mul_eq : reduction_maps_element_into_image 0 * a + reduction_maps_element_into_image 1 * b = a * b := by rw [h_reduction_eq_b, h_reduction_zero]; ring
  have h_in_support_2 : reduction_maps_element_into_image ∈ L.support := by
    by_contra hc
    rw [Finset.sum_eq_zero] at htop
    · exact one_ne_zero (neg_eq_zero.1 htop)
    intro m' hm'
    rw [Finset.mem_filter] at hm'
    exact absurd (coprime_linear_comb_injOn_second_bounded hab (hL m' hm'.1) (show reduction_maps_element_into_image 1 < a by rw [h_reduction_zero]; exact ha) (hm'.2.trans reduction_mul_eq.symm)
      ▸ hm'.1) hc
  have h_deg : L.coeff reduction_maps_element_into_image = -1 := by
    rw [← reduction_mul_eq, coeff_sum_over_fiber hinj h_in_support_2] at htop
    rw [← htop]
  intro m hm
  have e : X 1 ^ a + L - X 1 ^ a + X 0 ^ b = L + X 0 ^ b := by ring
  rw [e, MvPolynomial.mem_support_iff, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_X_pow] at hm
  by_cases hmm : reduction_maps_element_into_image = m
  · subst hmm
    rw [h_deg] at hm
    simp [hmb] at hm
  · have hc : ¬ (Finsupp.single 0 b = m) := fun h' => hmm (hmb.trans h')
    simp only [hc, ↓reduceIte, add_zero] at hm
    have h_support_finite_12 : m ∈ L.support := MvPolynomial.mem_support_iff.2 hm
    refine lt_of_le_of_ne (hle m h_support_finite_12) fun heq => hmm ?_
    exact (coprime_linear_comb_injOn_second_bounded hab (hL m h_support_finite_12) (show reduction_maps_element_into_image 1 < a by rw [h_reduction_zero]; exact ha) (heq.trans reduction_mul_eq.symm)).symm

private def map_data {K : Type} [CommRing K] (ρ : R →+* K) : R⸨X⸩ →+* K⸨X⸩ where
  toFun x := x.map ρ
  map_one' := by
    ext n
    simp only [HahnSeries.map_coeff, HahnSeries.coeff_one]
    split_ifs <;> simp
  map_mul' x y := HahnSeries.map_mul (x := x) (y := y) ρ.toNonUnitalRingHom
  map_zero' := by ext; simp
  map_add' x y := by ext; simp

private theorem hahn_series_map_coeff_laurent_series_map_properties {K : Type} [CommRing K] (ρ : R →+* K) (x : R⸨X⸩) (n : ℤ) :
    (map_data ρ x).coeff n = ρ (x.coeff n) := rfl

private theorem hahn_series_map_preserves_valuation {K : Type} [CommRing K] (ρ : R →+* K) {k : ℕ} {y : R⸨X⸩} (hy : leading_term_at_k k y) :
    leading_term_at_k k (map_data ρ y) :=
  ⟨by rw [hahn_series_map_coeff_laurent_series_map_properties, hy.1, map_one], fun n hn => by rw [hahn_series_map_coeff_laurent_series_map_properties, hy.2 n hn, map_zero]⟩

private theorem hahn_series_map_ring_hom_aeval {K : Type} [CommRing K] (ρ : R →+* K) (y z : R⸨X⸩) (F : MvPolynomial (Fin 2) R) :
    map_data ρ (aeval ![y, z] F) = aeval ![map_data ρ y, map_data ρ z] (MvPolynomial.map ρ F) := by
  have h1 : (map_data ρ).comp (algebraMap R R⸨X⸩) = (algebraMap K K⸨X⸩).comp ρ := by
    refine RingHom.ext fun c => ?_
    simp only [RingHom.comp_apply, hahn_algebra_map_single_zero]
    refine HahnSeries.ext (funext fun n => ?_)
    rw [hahn_series_map_coeff_laurent_series_map_properties]
    by_cases hn : n = 0
    · subst hn
      simp
    · simp [HahnSeries.coeff_single_of_ne hn]
  have h2 : (fun i => map_data ρ (![y, z] i)) = ![map_data ρ y, map_data ρ z] := by
    funext i
    fin_cases i <;> rfl
  rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, MvPolynomial.eval₂_map, MvPolynomial.hom_eval₂, h1, h2]

private theorem lift_interpolation_polynomial {K : Type} [CommRing K] (ρ : R →+* K) (hρ : Function.Injective ρ)
    {a b : ℕ} (hab : a.Coprime b) {y z : R⸨X⸩} (hy : leading_term_at_k a y) (hz : leading_term_at_k b z)
    {transcendence_rank_axioms_bundle : MvPolynomial (Fin 2) K} (transcendence_rank_bundle : bivariate_vanishing_with_weighted_degree_bound a b (map_data ρ y) (map_data ρ z) transcendence_rank_axioms_bundle) :
    ∃ F, bivariate_vanishing_with_weighted_degree_bound a b y z F := by
  have h_deg : ∀ m, transcendence_rank_axioms_bundle.coeff m ∈ ρ.range := coeff_in_subring_jacobian_chart_compatibility_lifting hab (hahn_series_map_preserves_valuation ρ hy)
    (hahn_series_map_preserves_valuation ρ hz) ρ.range transcendence_rank_bundle (fun w _ => ⟨_, (hahn_series_map_coeff_laurent_series_map_properties ρ y _).symm⟩)
    (fun w _ => ⟨_, (hahn_series_map_coeff_laurent_series_map_properties ρ z _).symm⟩)
  obtain ⟨F, hF⟩ : transcendence_rank_axioms_bundle ∈ Set.range (MvPolynomial.map ρ) := by
    rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
    intro c hc
    obtain ⟨m, -, rfl⟩ := MvPolynomial.mem_coeffs_iff.1 hc
    exact h_deg m
  have h_tag_injective : Function.Injective (map_data ρ) := by
    intro x x' hxx
    ext n
    exact hρ (by rw [← hahn_series_map_coeff_laurent_series_map_properties, ← hahn_series_map_coeff_laurent_series_map_properties, hxx])
  refine ⟨F, h_tag_injective ?_, fun m hm => transcendence_rank_bundle.2 m ?_⟩
  · rw [hahn_series_map_ring_hom_aeval, hF, transcendence_rank_bundle.1, map_zero]
  · have e : MvPolynomial.map ρ (F - X 1 ^ a + X 0 ^ b) = transcendence_rank_axioms_bundle - X 1 ^ a + X 0 ^ b := by
      simp [hF]
    rw [← e, MvPolynomial.support_map_of_injective _ hρ]
    exact hm

private theorem existence_interpolation_polynomial (ring_span_char : ring_span_characterization) (h_order_valuation : order_valuation) [IsDomain R] {a b : ℕ}
    (ha : 0 < a) (hab : a.Coprime b) {y z : R⸨X⸩} (hy : leading_term_at_k a y) (hz : leading_term_at_k b z) {g : ℕ}
    (C : step_function_structure_matrix_step_filtration_foundations R g) (hC : C.good_hypotheses) (h_c_exists_3 : y ∈ C.ring) (hzC : z ∈ C.ring) : ∃ F, bivariate_vanishing_with_weighted_degree_bound a b y z F := by
  let ρ : R →+* FractionRing R := algebraMap R (FractionRing R)
  have hρ : Function.Injective ρ := IsFractionRing.injective R (FractionRing R)
  obtain ⟨auxiliary_inequality_main_result, -, -, hmem, -⟩ := (ring_span_char R g C hC).2.2.2.2.2.1 (FractionRing R) ρ
  have hb_applied := ((h_order_valuation (FractionRing R) g (C.map ρ).ring).2 (C.map ρ) auxiliary_inequality_main_result rfl).2.2
  let y' : (C.map ρ).ring := ⟨map_data ρ y, hmem y h_c_exists_3⟩
  let z' : (C.map ρ).ring := ⟨map_data ρ z, hmem z hzC⟩
  obtain ⟨hfin, hrank⟩ := hb_applied a y' (hahn_series_map_preserves_valuation ρ hy) ha
  obtain ⟨L, hL, h_analytic_on_ball⟩ := integral_dependence_in_polynomial_ring (C.map ρ).ring y' z' a hfin hrank
  exact lift_interpolation_polynomial ρ hρ hab hy hz
    (monic_poly_satisfies_interpolation ha hab (hahn_series_map_preserves_valuation ρ hy) (hahn_series_map_preserves_valuation ρ hz) hL h_analytic_on_ball)

theorem main_result_142 : theorem_yielding_interpolation_condition := by
  intro ring_span_char h_order_valuation R _ a b y z ha hb hab hy hz
  exact ⟨fun F F' hF hF' => interpolation_polynomial_unique hab hy hz hF hF',
    fun F S hF hyS h_witness_5 m => coeff_in_subring_jacobian_chart_compatibility_lifting hab hy hz S hF hyS h_witness_5 m,
    fun F G hF hG => interpolation_polynomial_divides hb hab hy hz hF hG,
    fun g C hdom hC h_c_exists_3 hzC => by
      have := hdom
      exact existence_interpolation_polynomial ring_span_char h_order_valuation ha hab hy hz C hC h_c_exists_3 hzC⟩

end bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.coefficient_bundle
