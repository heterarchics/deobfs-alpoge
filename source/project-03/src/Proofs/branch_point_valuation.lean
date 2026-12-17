module
public import Proofs.polynomial_eval_homogeneity
public import Proofs.valuation_transcendental_degree
public import Proofs.minimal_poly_frobenius_degree

@[expose] public section

noncomputable section

open valuation_derivation_degree.V char_p_frobenius_coefficients Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

variable {k K : Type} [Field k] [IsAlgClosed k] [Field K] [Algebra k K] [transcendental_extension_class_valuation_derivation_degree k K]

structure branch_point_valuation_structure (ξ s : K) (π : k[X]) (d : ℕ) {r : ℕ} (a : Fin r → k) : Prop where
  degree_at_least_two : 2 ≤ genus_2 k K
  coordinate_field_transcendental_separable : dual_separation_condition k ξ
  ne_zero : s ≠ 0
  divisor_identity : (monomial_weight k ξ)⁻ = monomial_weight k s + ((4 : ℕ) : ℤ) • finsupp_valuation k ξ
  valuation_extension_implies_opaque_prop : ∀ P : place_type_measure_minkowski_constructions k K, -1 ≤ P.valuation_log_val ξ
  monic : π.Monic
  natDegree_eq : π.natDegree = d
  pos : 0 < d
  injective : Function.Injective a
  branch : ∀ P : place_type_measure_minkowski_constructions k K, P.1 ξ ≤ 1 → (∀ i, P.ev (aeval ξ π) ≠ a i) →
    P.valuation_log_val (aeval ξ π - algebraMap k K (P.ev (aeval ξ π))) = 1

omit [IsAlgClosed k] [transcendental_extension_class_valuation_derivation_degree k K] in
private theorem valuation_additive_on_products_linear_recurrence_and_polynomial_bounds (P : place_type_measure_minkowski_constructions k K) {ι : Type} (u : Finset ι) (f : ι → K) :
    (∀ i ∈ u, f i ≠ 0) → P.valuation_log_val (∏ i ∈ u, f i) = ∑ i ∈ u, P.valuation_log_val (f i) := by
  classical
  refine Finset.induction_on u (fun _ => by simp [place_type_measure_minkowski_constructions.valuation_log_val]) ?_
  intro j u hj ih hf
  have hj0 := hf j (Finset.mem_insert_self j u)
  have hu : ∀ i ∈ u, f i ≠ 0 := fun i hi => hf i (Finset.mem_insert_of_mem hi)
  rw [Finset.prod_insert hj, Finset.sum_insert hj, P.valuation_mul_brunn_minkowski_lattice hj0 (Finset.prod_ne_zero_iff.2 hu), ih hu]

private theorem valuation_of_inverse_power (f : K) (P : place_type_measure_minkowski_constructions k K) : (monomial_weight k f)⁻ P = max (-P.valuation_log_val f) 0 := by
  simp only [negPart_def, Finsupp.sup_apply, Finsupp.neg_apply, Finsupp.zero_apply, valuation_of_element]

private theorem valuation_positive_part_formula (f : K) (P : place_type_measure_minkowski_constructions k K) : (monomial_weight k f)⁺ P = max (P.valuation_log_val f) 0 := by
  simp only [posPart_def, Finsupp.sup_apply, Finsupp.zero_apply, valuation_of_element]

omit [transcendental_extension_class_valuation_derivation_degree k K] in
private theorem transcendental_minus_scalar_stays_transcendental {t : K} (ht : Transcendental k t) (b : k) :
    Transcendental k (t - algebraMap k K b) := by
  rw [transcendental_iff_not_in_range] at ht ⊢
  rintro ⟨c, hc⟩
  exact ht ⟨c + b, by rw [map_add, hc, sub_add_cancel]⟩

private theorem valuation_of_polynomial_evaluation_at_negative_one {x : K} {π : k[X]}
    (hπ : 0 < π.natDegree) (P : place_type_measure_minkowski_constructions k K) (hP : P.valuation_log_val x = -1) (b : k) :
    P.valuation_log_val (aeval x π - algebraMap k K b) = -π.natDegree := by
  have e := congrArg (fun D : derivation_structure_standard_etale_charts k K => D P) (valuation_composition_degree_scaling (π := π - C b) x (by rwa [natDegree_sub_C]))
  simp only [valuation_of_inverse_power, Finsupp.smul_apply, smul_eq_mul, map_sub, aeval_C, natDegree_sub_C, hP] at e
  have hd : (0 : ℤ) < π.natDegree := by exact_mod_cast hπ
  rw [neg_neg, max_eq_left zero_le_one, mul_one] at e
  omega

variable [CharZero k] {ξ s η : K} {π : k[X]} {r d m w : ℕ} {a : Fin r → k}

omit [IsAlgClosed k] [transcendental_extension_class_valuation_derivation_degree k K] in
theorem branch_point_valuation_structure.nonvanishing_derivative_under_seminormative_condition (h : branch_point_valuation_structure ξ s π d a) : aeval ξ (derivative π) ≠ 0 := by
  have hd : derivative π ≠ 0 := fun e => by
    have := Polynomial.derivative_eq_zero.1 e
    have := h.pos
    rw [h.natDegree_eq] at *
    omega
  exact fun e => h.coordinate_field_transcendental_separable.1 ⟨_, hd, e⟩

theorem branch_point_valuation_structure.eta_valuation_bound_under_branch_structure (h : branch_point_valuation_structure ξ s π d a) (hm : r * d ≤ m) (hw : w + 1 = 4 * m)
    (hη : η * aeval ξ (derivative π) = (∏ i, (aeval ξ π - algebraMap k K (a i))) * s ^ m) :
    η ≠ 0 ∧ η ∈ def_zsmul_submodule k ξ w ∧ ∀ (P : place_type_measure_minkowski_constructions k K) (i : Fin r), P.1 (aeval ξ π - algebraMap k K (a i)) < 1 →
      P.valuation_log_val η + w * finsupp_valuation k ξ P = 1 := by
  have hξ := h.coordinate_field_transcendental_separable
  have hπ : 0 < π.natDegree := h.natDegree_eq ▸ h.pos
  set t := aeval ξ π with h_t_def
  have pred_trace : Transcendental k t := (transcendental_composition_degree hξ.1 hπ).1
  have hdt : dual_derivation k ξ t = aeval ξ (derivative π) := by
    rw [h_t_def, Derivation.map_aeval, differential_at_tangent_vector_of_unit hξ, smul_eq_mul, mul_one]
  have height_one_spectrum_of_maximal : dual_separation_condition k t := (tangent_vector_iff_differential_nonzero hξ).2 (hdt ▸ h.nonvanishing_derivative_under_seminormative_condition)
  have hsub : ∀ c : k, t - algebraMap k K c ≠ 0 := fun c e =>
    transcendental_iff_not_in_range.1 pred_trace ⟨c, (sub_eq_zero.1 e).symm⟩
  have H_product_rule : ∏ i, (t - algebraMap k K (a i)) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => hsub _
  have h_cc_nonzero : η ≠ 0 := by
    rintro rfl
    rw [zero_mul] at hη
    exact mul_ne_zero H_product_rule (pow_ne_zero _ h.ne_zero) hη.symm
  have key : ∀ P : place_type_measure_minkowski_constructions k K, P.valuation_log_val η + w * finsupp_valuation k ξ P =
      ∑ i, P.valuation_log_val (t - algebraMap k K (a i)) + m * max (-P.valuation_log_val ξ) 0 - valuation_via_derivation k t P := by
    intro P
    have e1 := congrArg P.valuation_log_val hη
    rw [P.valuation_mul_brunn_minkowski_lattice h_cc_nonzero h.nonvanishing_derivative_under_seminormative_condition, P.valuation_mul_brunn_minkowski_lattice H_product_rule (pow_ne_zero _ h.ne_zero),
      valuation_additive_on_products_linear_recurrence_and_polynomial_bounds P _ _ fun i _ => hsub _, ← zpow_natCast, P.valuation_pow_additive_valuation_derivation_degree] at e1
    have e2 := congrArg (fun D : derivation_structure_standard_etale_charts k K => D P) (additive_char_p_frobenius_coefficients_2 hξ height_one_spectrum_of_maximal)
    simp only [Finsupp.add_apply, valuation_of_element, eq_char_p_frobenius_coefficients height_one_spectrum_of_maximal, hdt] at e2
    have eval_rename_sum_inr_eq_aeval_map := congrArg (fun D : derivation_structure_standard_etale_charts k K => D P) h.divisor_identity
    simp only [valuation_of_inverse_power, Finsupp.add_apply, Finsupp.smul_apply, valuation_of_element, smul_eq_mul] at eval_rename_sum_inr_eq_aeval_map
    have hw' : (w : ℤ) + 1 = 4 * m := by exact_mod_cast hw
    linear_combination e1 + e2 - (m : ℤ) * eval_rename_sum_inr_eq_aeval_map + finsupp_valuation k ξ P * hw'
  have main : ∀ P : place_type_measure_minkowski_constructions k K, 0 ≤ P.valuation_log_val η + w * finsupp_valuation k ξ P ∧
      ∀ i, P.1 (t - algebraMap k K (a i)) < 1 → P.valuation_log_val η + w * finsupp_valuation k ξ P = 1 := by
    intro P
    rw [key P]
    rcases le_or_gt (P.1 ξ) 1 with hx1 | hx1
    · have hN : max (-P.valuation_log_val ξ) 0 = 0 := by
        have := (P.valuation_le_one_implies_int_val_nonneg ξ).2 hx1
        omega
      have height_eq_one_when_in_ring : P.1 t ≤ 1 := valuation_polynomial_eval_bound_valuation_derivation_degree P hx1 π
      set c := P.ev t with h_c_def
      have hc := P.ring_hom_to_spec_construction height_eq_one_when_in_ring
      have he := (P.valuation_of_over_prime_positive (hsub c)).2 hc
      have hD : valuation_via_derivation k t P = P.valuation_log_val (t - algebraMap k K c) - 1 := by
        have := (valuation_shift_nonzero_and_val P (hsub c) (by exact_mod_cast he.ne')).2
        rwa [map_sub, Derivation.map_algebraMap, sub_zero] at this
      have hreg : ∀ i, 0 ≤ P.valuation_log_val (t - algebraMap k K (a i)) := fun i =>
        (P.valuation_le_one_implies_int_val_nonneg _).2 ((P.1.map_sub _ _).trans (max_le height_eq_one_when_in_ring (valuation_unit_bound_valuation_derivation_degree P _)))
      have hat : ∀ j, c = a j →
          ∑ i, P.valuation_log_val (t - algebraMap k K (a i)) = P.valuation_log_val (t - algebraMap k K c) := by
        intro j hj
        rw [Finset.sum_eq_single j, hj]
        · intro i _ hij
          have kernel_nonzero : a j - a i ≠ 0 := sub_ne_zero.2 fun e => hij (h.injective e).symm
          have e : t - algebraMap k K (a i) = algebraMap k K (a j - a i) + (t - algebraMap k K c) := by
            rw [hj, map_sub]
            ring
          have boolean_component_weight : P.1 (t - algebraMap k K (a i)) = 1 := by
            rw [e, P.1.map_add_eq_of_lt_left (by rw [P.2.2 _ kernel_nonzero]; exact hc), P.2.2 _ kernel_nonzero]
          simp [place_type_measure_minkowski_constructions.valuation_log_val, boolean_component_weight]
        · simp
      refine ⟨?_, fun i hi => ?_⟩
      · by_cases hc' : ∃ j, c = a j
        · obtain ⟨j, hj⟩ := hc'
          rw [hat j hj, hN, hD]
          omega
        · simp only [not_exists] at hc'
          have h1 := h.branch P hx1 hc'
          rw [hD, h1, hN]
          simpa using Finset.sum_nonneg fun i _ => hreg i
      · rw [hat i (P.ev_eq_section_hom hi), hN, hD]
        omega
    · have hneg : P.valuation_log_val ξ < 0 := by
        by_contra hc
        exact (not_le.2 hx1) ((P.valuation_le_one_implies_int_val_nonneg ξ).1 (not_lt.1 hc))
      have hx := h.valuation_extension_implies_opaque_prop P
      have hxe : P.valuation_log_val ξ = -1 := by omega
      have hp : ∀ b : k, P.valuation_log_val (t - algebraMap k K b) = -d := fun b => by
        rw [valuation_of_polynomial_evaluation_at_negative_one hπ P hxe b, h.natDegree_eq]
      have hD : valuation_via_derivation k t P = -d - 1 := by
        have height_of_finite_family_nonneg : t ≠ 0 := by simpa using hsub 0
        have measurable_precomp : P.valuation_log_val t = -d := by simpa using hp 0
        have := (valuation_shift_nonzero_and_val P height_of_finite_family_nonneg (by rw [measurable_precomp]; push_cast; exact neg_ne_zero.2 (Nat.cast_ne_zero.2 h.pos.ne'))).2
        rw [valuation_via_derivation, this, measurable_precomp]
      have hm' : (r : ℤ) * d ≤ m := by exact_mod_cast hm
      simp only [hp, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hD, hxe]
      refine ⟨by norm_num; nlinarith, fun i hi => ?_⟩
      have := (P.valuation_of_over_prime_positive (hsub _)).2 hi
      rw [hp] at this
      omega
  refine ⟨h_cc_nonzero, ?_, fun P i hi => (main P).2 i hi⟩
  rw [def_zsmul_submodule, mem_bounded_iff_valuation_lower_bound h_cc_nonzero]
  intro P
  have := (main P).1
  simp only [Finsupp.smul_apply, smul_eq_mul]
  linarith

omit [CharZero k] in
theorem branch_point_valuation_structure.lead_from_matrix (h : branch_point_valuation_structure ξ s π d a) (b : k) :
    aeval ξ π - algebraMap k K b ≠ 0 ∧
      (monomial_weight k (aeval ξ π - algebraMap k K b))⁺.degree = ((8 * genus_2 k K - 8) * d : ℕ) ∧
      (∀ P : place_type_measure_minkowski_constructions k K, P.valuation_log_val (aeval ξ π - algebraMap k K b) ≤ ((8 * genus_2 k K - 8) * d : ℕ)) ∧
      Finite {P : place_type_measure_minkowski_constructions k K // P.1 (aeval ξ π - algebraMap k K b) < 1} ∧
      Nat.card {P : place_type_measure_minkowski_constructions k K // P.1 (aeval ξ π - algebraMap k K b) < 1} ≤ (8 * genus_2 k K - 8) * d := by
  have hξ := h.coordinate_field_transcendental_separable
  have hπ : 0 < π.natDegree := h.natDegree_eq ▸ h.pos
  obtain ⟨pred_trace, hfin⟩ := transcendental_composition_degree hξ.1 hπ
  have hs := transcendental_minus_scalar_stays_transcendental pred_trace b
  have rational_in_zmultiples_implies_zero : aeval ξ π - algebraMap k K b ≠ 0 := fun e => hs (e ▸ isAlgebraic_zero)
  have total_coeff_degree : (finrank k⟮ξ⟯ K : ℤ) = 8 * genus_2 k K - 8 := by
    rw [← transcendental_negative_degree hξ.1, h.divisor_identity, map_add, valuation_degree_zero, zero_add, map_zsmul, (minimal_polynomial_degree_and_separability hξ).1, smul_eq_mul]
    push_cast
    ring
  have hg := h.degree_at_least_two
  have hrank : finrank k⟮aeval ξ π⟯ K = (8 * genus_2 k K - 8) * d := by
    have : finrank k⟮ξ⟯ K = 8 * genus_2 k K - 8 := by omega
    rw [hfin, h.natDegree_eq, this, mul_comm]
  have h_finrank_eq_2 : finrank k⟮aeval ξ π - algebraMap k K b⟯ K = (8 * genus_2 k K - 8) * d := by
    have e : k⟮aeval ξ π - algebraMap k K b⟯ = k⟮aeval ξ π⟯ := by
      rw [sub_eq_add_neg, ← map_neg, adjoin_simple_add_algebraMap]
    rw [e, hrank]
  set f := aeval ξ π - algebraMap k K b with h_def_f
  have hsupp : {P : place_type_measure_minkowski_constructions k K | P.1 f < 1} ⊆ ((monomial_weight k f)⁺.support : Set (place_type_measure_minkowski_constructions k K)) := by
    intro P hP
    rw [Finset.mem_coe, Finsupp.mem_support_iff, valuation_positive_part_formula]
    have := (P.valuation_of_over_prime_positive rational_in_zmultiples_implies_zero).2 hP
    omega
  have hcard : ((monomial_weight k f)⁺.support.card : ℤ) ≤ (monomial_weight k f)⁺.degree := by
    rw [Finsupp.degree_apply, Finset.card_eq_sum_ones, Nat.cast_sum]
    refine Finset.sum_le_sum fun P hP => ?_
    have := Finsupp.mem_support_iff.1 hP
    rw [valuation_positive_part_formula] at this ⊢
    push_cast
    omega
  refine ⟨rational_in_zmultiples_implies_zero, by rw [transcendental_positive_degree hs, h_finrank_eq_2], fun P => hrank ▸ transcendental_shift_bound pred_trace P b,
    ((monomial_weight k f)⁺.support.finite_toSet.subset hsupp).to_subtype, ?_⟩
  have hmono : Nat.card {P : place_type_measure_minkowski_constructions k K // P.1 f < 1} ≤ (monomial_weight k f)⁺.support.card := by
    have := Nat.card_mono (monomial_weight k f)⁺.support.finite_toSet hsupp
    rw [Nat.card_coe_set_eq (s := ((monomial_weight k f)⁺.support : Set (place_type_measure_minkowski_constructions k K))), Set.ncard_coe_finset] at this
    exact this
  have hd : (monomial_weight k f)⁺.degree = (((8 * genus_2 k K - 8) * d : ℕ) : ℤ) := by rw [transcendental_positive_degree hs, h_finrank_eq_2]
  have : ((monomial_weight k f)⁺.support.card : ℤ) ≤ (((8 * genus_2 k K - 8) * d : ℕ) : ℤ) := hd ▸ hcard
  exact hmono.trans (by exact_mod_cast this)

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
