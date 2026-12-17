import Proofs.seminorm_closure_implications
import Proofs.hahn_series_base_change_3
import Proofs.ring_span_coeff_tsum
import Proofs.recursive_power_series
import Proofs.weighted_degree_bounded_poly
import Proofs.ex_function_lower_bounds

noncomputable section

open MvPolynomial
open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.hahn_series_coefficient_bounds
open HahnSeries (single)
open recursive_power_series_witnesses weighted_degree_bounded_polynomials

variable {R : Type} [CommRing R]

private def def_X (hF : coprime_interpolation_property) (hP : inverse_element_property_integral_covering_and_lifting) (g : ℕ) (S : Finset ℕ) (t : R) (x : ℕ × ℤ → R) : step_function_structure_matrix_step_filtration_foundations R g :=
  ⟨S, linear_recurrence_power_series g (lift_to_extended_index hF hP g S t x)⟩

private theorem cover_property_preserved_under_map {R' : Type} [CommRing R'] {g : ℕ} {C : step_function_structure_matrix_step_filtration_foundations R g} (hC : C.chain_structure) (ρ : R →+* R') :
    (C.map ρ).chain_structure := by
  obtain ⟨⟨h0, sieve_nonzero_cond, h2g⟩, hchain, ideal_restriction_norm_bound, h_pow_bound_8⟩ := hC
  refine ⟨⟨?_, fun j hj => ?_, ?_⟩, fun j hj => ?_, fun h hh => ?_, fun j hj => ?_⟩
  · show (C.f 0).map ρ = 1
    rw [h0, ← BaseChange.hahn_series_map_ring_hom_apply_base_change_3, map_one]
  · show (C.f j).map ρ = 0
    rw [sieve_nonzero_cond j hj, ← BaseChange.hahn_series_map_ring_hom_apply_base_change_3, map_zero]
  · show (C.f (2 * g)).map ρ = _
    rw [h2g, BaseChange.hahn_series_map_single, map_one]
  · obtain ⟨hm, F, hF⟩ := hchain j hj
    exact ⟨valuation_bound_map ρ hm, _, relation_preserved_under_map_curve_point_valuation_bounds ρ hF⟩
  · obtain ⟨hm, F, hF⟩ := ideal_restriction_norm_bound h hh
    have e : (C.map ρ).f (2 * g + 1) + (C.map ρ).f h = (C.f (2 * g + 1) + C.f h).map ρ := by
      rw [← BaseChange.hahn_series_map_ring_hom_apply_base_change_3, map_add]; rfl
    rw [e]
    exact ⟨valuation_bound_map ρ hm, _, relation_preserved_under_map_curve_point_valuation_bounds ρ hF⟩
  · show (C.f j).map ρ = (C.f (2 * g)).map ρ * (C.f (j - 2 * g)).map ρ - ∑ l ∈ Finset.range j,
      ((C.f (2 * g)).map ρ * (C.f (j - 2 * g)).map ρ).coeff (-(l : ℤ)) • (C.f l).map ρ
    rw [h_pow_bound_8 j hj]
    simp only [← BaseChange.hahn_series_map_ring_hom_apply_base_change_3, map_sub, map_sum, map_mul]
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [BaseChange.hahn_series_map_ring_hom_apply_base_change_3, BaseChange.hahn_series_map_smul_base_change_3, ← map_mul, BaseChange.hahn_series_map_ring_hom_apply_base_change_3,
      HahnSeries.map_coeff]
    rfl


private theorem constructed_cover_satisfies_property (hF : coprime_interpolation_property) (hP : inverse_element_property_integral_covering_and_lifting) {g : ℕ} {S : Finset ℕ} {t : R} (x : ℕ × ℤ → R)
    (hg : 0 < g) (hS : schwarz_condition g S) (ht : small g * t = 1) : (def_X hF hP g S t x).chain_structure := by
  have hf : ∀ j ≤ 4 * g + 1, (def_X hF hP g S t x).f j = lift_to_extended_index hF hP g S t x j :=
    fun j hj => recurrence_base_case_recursive_power_series_witnesses _ hj
  have independent_on_Z : ∀ j, 2 * g ≤ j → j ≤ 4 * g + 1 → (def_X hF hP g S t x).f j = chain_property hF hP g t x (j - 2 * g) := by
    intro j h1 h2
    have h_mem_filter_10 : j ∉ S := fun h => by have := (hS.2 j h).2; omega
    rw [hf j h2]
    simp [lift_to_extended_index, h_mem_filter_10, show j ≠ 0 by omega, show ¬ j < 2 * g by omega]
  have hm0 : leading_term_at_k (2 * g) (chain_property hF hP g t x 0) := by simpa using recursive_sequence_has_leading_order hF hP x hg ht (k := 0) (by omega)
  have hm1 : leading_term_at_k (2 * g + 1) (chain_property hF hP g t x 1) := recursive_sequence_has_leading_order hF hP x hg ht (k := 1) (by omega)
  have hr0 := consecutive_terms_satisfy_relation hF hP x hg ht (k := 0) (by omega)
  simp only [add_zero, zero_add] at hr0
  have h2g : (def_X hF hP g S t x).f (2 * g) = chain_property hF hP g t x 0 := by
    rw [independent_on_Z _ le_rfl (by omega), Nat.sub_self]
  have h_multilinear_eq : (def_X hF hP g S t x).f (2 * g + 1) = chain_property hF hP g t x 1 := by
    rw [independent_on_Z _ (by omega) (by omega)]; congr 1; omega
  refine ⟨⟨?_, fun j hj => ?_, ?_⟩, fun j hj => ?_, fun h hh => ?_, fun j hj => ?_⟩
  · rw [hf 0 (by omega)]; simp [lift_to_extended_index]
  · have hj' : j ∈ S := hj
    have := (hS.2 j hj').1
    rw [hf j (by have := (hS.2 j hj').2; omega)]
    simp [lift_to_extended_index, hj', show j ≠ 0 by omega]
  · rw [h2g]; rfl
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj.1
    have hk : k ≤ 2 * g := by have := hj.2; omega
    rw [independent_on_Z (2 * g + k) (by omega) (by omega), independent_on_Z (2 * g + k + 1) (by omega) (by omega),
      show 2 * g + k - 2 * g = k by omega, show 2 * g + k + 1 - 2 * g = k + 1 by omega]
    exact ⟨recursive_sequence_has_leading_order hF hP x hg ht (k := k + 1) (by omega), _, consecutive_terms_satisfy_relation hF hP x hg ht hk⟩
  · rw [h2g, h_multilinear_eq]
    by_cases h0 : h = 0
    · subst h0
      rw [hf 0 (by omega)]
      simp only [lift_to_extended_index, ite_true]
      refine ⟨integral_element_add_one (by omega) hm1, bind₁ ![(X 0 : MvPolynomial (Fin 2) R), X 1 - 1] _, ?_, shift_preserves_strict_weighted_degree (by omega) (by omega) hr0.2⟩
      rw [aeval_bind₁]
      have e : (fun i => aeval ![chain_property hF hP g t x 0, chain_property hF hP g t x 1 + 1]
          (![(X 0 : MvPolynomial (Fin 2) R), X 1 - 1] i)) = ![chain_property hF hP g t x 0, chain_property hF hP g t x 1] := by
        funext i; fin_cases i <;> simp
      rw [e]; exact hr0.1
    by_cases h_mem_filter_5 : h ∈ S
    · rw [hf h (by omega)]
      simp only [lift_to_extended_index, h0, h_mem_filter_5, ite_true, ite_false, add_zero]
      exact ⟨hm1, _, hr0⟩
    · rw [hf h (by omega)]
      simp only [lift_to_extended_index, h0, h_mem_filter_5, hh, ite_true, ite_false, add_sub_cancel]
      exact ⟨(power_series_witness_properties hF hP (by omega) (by omega) (coprime_succ _) (scaled_inverse_is_unit ht (by omega) (by omega))
        hm0 (polynomial_has_leading_order _ _ _)).1, _, (power_series_witness_properties hF hP (by omega) (by omega) (coprime_succ _)
        (scaled_inverse_is_unit ht (by omega) (by omega)) hm0 (polynomial_has_leading_order _ _ _)).2⟩
  · show linear_recurrence_power_series g (lift_to_extended_index hF hP g S t x) j = linear_recurrence_power_series g (lift_to_extended_index hF hP g S t x) (2 * g) *
      linear_recurrence_power_series g (lift_to_extended_index hF hP g S t x) (j - 2 * g) - ∑ l ∈ Finset.range j, (linear_recurrence_power_series g (lift_to_extended_index hF hP g S t x)
        (2 * g) * linear_recurrence_power_series g (lift_to_extended_index hF hP g S t x) (j - 2 * g)).coeff (-(l : ℤ)) •
          linear_recurrence_power_series g (lift_to_extended_index hF hP g S t x) l
    rw [recurrence_base_case_recursive_power_series_witnesses (j := 2 * g) _ (by omega), recurrence_step_expansion _ hg hj]

private theorem coprime_power_series_map_eq (hF : coprime_interpolation_property) (hP : inverse_element_property_integral_covering_and_lifting) {R' : Type} [CommRing R'] (ρ : R →+* R')
    {a b : ℕ} {ta : R} {y u : R⸨X⸩} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b) (ht : (a : R) * ta = 1)
    (hy : leading_term_at_k a y) (hu : leading_term_at_k b u) {z' : R'⸨X⸩} {F' : MvPolynomial (Fin 2) R'} (hz' : leading_term_at_k b z')
    (hF' : bivariate_vanishing_with_weighted_degree_bound a b (y.map ρ) z' F')
    (hc : ∀ w : ℕ, 1 ≤ w → w ≤ a * b → z'.coeff ((w : ℤ) - b) = ρ (u.coeff ((w : ℤ) - b))) :
    (choose_power_series_witness hF hP a b ta y u).map ρ = z' := by
  obtain ⟨obtain_decomp, hzr⟩ := power_series_witness_properties hF hP ha hb hab ht hy hu
  have primitive_recursive_primitive_recursive_approximation_3 := bezout_witness_satisfies_property hF ha hb hab hy hu
  have monomial_degree_lt : leading_term_at_k a (y.map ρ) := valuation_bound_map ρ hy
  have h1 : polynomial_coefficient_vanishing_integral_covering_and_lifting a b (y.map ρ) z' (MvPolynomial.map ρ (choose_b_zout_coefficient hF a b y u)) := by
    refine ((hF R a b y u ha hb hab hy hu).2 _ primitive_recursive_primitive_recursive_approximation_3).1 R' ρ (y.map ρ) z' monomial_degree_lt hz' fun w hw => ⟨by simp, ?_⟩
    rcases Nat.eq_zero_or_pos w with rfl | hw1
    · simp [hz'.1, hu.1]
    · exact hc w hw1 hw
  have h2 : F' = MvPolynomial.map ρ (choose_b_zout_coefficient hF a b y u) :=
    (hF R' a b (y.map ρ) z' ha hb hab monomial_degree_lt hz').1.unique (relation_implies_approximation hF') h1
  have ht' : (a : R') * ρ ta = 1 := by rw [← map_natCast ρ, ← map_mul, ht, map_one]
  exact (hP R' a b (ρ ta) (y.map ρ) _ ha hb ht' monomial_degree_lt h1.1).1.unique ⟨valuation_bound_map ρ obtain_decomp, relation_preserved_under_map_curve_point_valuation_bounds ρ hzr⟩
    ⟨hz', h2 ▸ hF'⟩

private theorem recursive_coefficient_identity {R' : Type} [CommRing R'] {g : ℕ} (C' : step_function_structure_matrix_step_filtration_foundations R' g) (frame_derivative_formula : C'.good_hypotheses) {j : ℕ}
    (hj : 4 * g ≤ j) : C'.f j = C'.f (2 * g) * C'.f (j - 2 * g) - ∑ l ∈ Finset.range j,
      (C'.f (2 * g) * C'.f (j - 2 * g)).coeff (-(l : ℤ)) • C'.f l := by
  set P := C'.f (2 * g) * C'.f (j - 2 * g) with hP
  have hmem : P ∈ C'.ring := mul_mem (Algebra.subset_adjoin ⟨_, rfl⟩) (Algebra.subset_adjoin ⟨_, rfl⟩)
  have h_nat_degree_bound_3 : leading_term_at_k j P := by
    have := coefficient_bundle.smooth_approximation_tools_2.ring_span_characterization.hasse_deriv_factorization.weierstrass_mul
      (coefficient_bundle.smooth_approximation_tools_2.ring_span_characterization.hasse_deriv_factorization.f_k_weierstrass C' frame_derivative_formula (le_refl (2 * g)))
      (coefficient_bundle.smooth_approximation_tools_2.ring_span_characterization.hasse_deriv_factorization.f_k_weierstrass C' frame_derivative_formula (show 2 * g ≤ j - 2 * g by omega))
    rwa [show 2 * g + (j - 2 * g) = j by omega] at this
  have exp_nilpotent_intertiner := (coefficient_bundle.smooth_approximation_tools_2.ring_span_characterization.hasse_deriv_factorization.ring_iff_finite_sum_expansion C' frame_derivative_formula P).1 hmem
  rw [finsum_eq_sum_of_support_subset (s := Finset.range (j + 1)), Finset.sum_range_succ, h_nat_degree_bound_3.1, one_smul]
    at exp_nilpotent_intertiner
  · linear_combination -exp_nilpotent_intertiner + hP
  · intro l hl
    simp only [Function.mem_support, ne_eq] at hl
    simp only [Finset.coe_range, Set.mem_Iio]
    by_contra hlj
    exact hl (by rw [h_nat_degree_bound_3.2 _ (by omega), zero_smul])

private theorem constructed_series_map_eq (hs : coefficient_bundle.main_structure_prop) (hF : coprime_interpolation_property) (hP : inverse_element_property_integral_covering_and_lifting) {g : ℕ} {S : Finset ℕ} {t : R}
    {x : ℕ × ℤ → R} (hg : 0 < g) (ht : small g * t = 1) {R' : Type} [CommRing R'] (ρ : R →+* R')
    (C' : step_function_structure_matrix_step_filtration_foundations R' g) (hd : IsDomain R') (frame_derivative_formula : C'.good_hypotheses) (hn : C'.sub_equiv_mapped_inductive) (hr_intro : C'.cardinality_delta_norm_bounds = S)
    (hc : ∀ p ∈ full_index_range g, C'.c p.1 p.2 = ρ (x p)) : (def_X hF hP g S t x).map ρ = C' := by
  have h_nat_degree_bound_3 : ∀ j, 2 * g ≤ j → leading_term_at_k j (C'.f j) := fun j hj =>
    coefficient_bundle.smooth_approximation_tools_2.ring_span_characterization.hasse_deriv_factorization.f_k_weierstrass C' frame_derivative_formula hj
  have mv_poly_bounded : ∀ j, C'.f j ∈ C'.ring := fun j => Algebra.subset_adjoin ⟨j, rfl⟩
  have hrel : ∀ a b (y z : R'⸨X⸩), 0 < a → 0 < b → a.Coprime b → leading_term_at_k a y → leading_term_at_k b z → y ∈ C'.ring →
      z ∈ C'.ring → ∃ F, bivariate_vanishing_with_weighted_degree_bound a b y z F := fun a b y z ha hb hab hy hz hy' hz' =>
    (hs.relation R' a b y z ha hb hab hy hz).2.2.2 g C' hd frame_derivative_formula hy' hz'
  have height_product_bound_height_invariance_and_dependence : ∀ (j : ℕ) (w : ℤ), j < 4 * g + 2 → -(2 * g : ℤ) ≤ w → w ≤ ((4 * g + 2) ^ 2 : ℕ) →
      C'.c j w = ρ (x (j, w)) := by
    intro j w hj hw1 exists_lift_with_decomposition
    refine hc (j, w) ?_
    simp only [full_index_range, Finset.mem_product, Finset.mem_range, Finset.mem_Icc]
    push_cast at exists_lift_with_decomposition ⊢
    exact ⟨hj, hw1, exists_lift_with_decomposition⟩
  have hchain : ∀ k ≤ 2 * g + 1, (chain_property hF hP g t x k).map ρ = C'.f (2 * g + k) := by
    intro k hk
    induction k with
    | zero => rw [Nat.add_zero, hn.1]; exact BaseChange.hahn_series_map_single ρ _ 1 |>.trans (by rw [map_one])
    | succ k ih =>
      have ih := ih (by omega)
      have transition_matrix_existence : 0 < 2 * g + k := by omega
      have hcop : (2 * g + k).Coprime (2 * g + k + 1) :=
        Nat.coprime_self_add_right.2 (Nat.coprime_one_right _)
      have hm1 : leading_term_at_k (2 * g + k) (C'.f (2 * g + k)) := h_nat_degree_bound_3 _ (by omega)
      have exponential_inverse_for_level_two : leading_term_at_k (2 * g + k + 1) (C'.f (2 * g + k + 1)) := h_nat_degree_bound_3 _ (by omega)
      obtain ⟨F', hF'⟩ := hrel _ _ _ _ transition_matrix_existence (by omega) hcop hm1 exponential_inverse_for_level_two (mv_poly_bounded _) (mv_poly_bounded _)
      rw [← ih] at hF'
      rw [show 2 * g + (k + 1) = 2 * g + k + 1 by omega]
      show (choose_power_series_witness hF hP (2 * g + k) (2 * g + k + 1) (scaled_inverse_coefficient g t (2 * g + k)) (chain_property hF hP g t x k)
        (formal_series_partial_sum (2 * g + k + 1) ((4 * g + 2) ^ 2) fun w => x (2 * g + k + 1, w))).map ρ = _
      refine coprime_power_series_map_eq hF hP ρ transition_matrix_existence (by omega) hcop (scaled_inverse_is_unit ht transition_matrix_existence (by omega))
        (recursive_sequence_has_leading_order hF hP x hg ht (by omega)) (polynomial_has_leading_order _ _ _) exponential_inverse_for_level_two hF' ?_
      · intro w hw1 exists_lift_with_decomposition
        have hwb : w ≤ (4 * g + 2) ^ 2 := exists_lift_with_decomposition.trans (by nlinarith)
        rw [polynomial_coefficient_extraction _ _ _ hw1 hwb]
        exact height_product_bound_height_invariance_and_dependence (2 * g + k + 1) w (by omega) (by omega) (by exact_mod_cast hwb)
  have ideal_restriction_norm_bound : ∀ h, 0 < h → h < 2 * g → h ∉ S →
      (shifted_witness_power_series hF hP g t x h).map ρ = C'.f (2 * g + 1) + C'.f h := by
    intro h h0 h2 hS'
    have hh : h ∉ C'.cardinality_delta_norm_bounds := hr_intro ▸ hS'
    have hnot : ∀ i, 2 * g ≤ i → i ∉ C'.cardinality_delta_norm_bounds := fun i hi hi' => by
      have := (frame_derivative_formula.range i hi').2; omega
    have hz : leading_term_at_k (2 * g + 1) (C'.f (2 * g + 1) + C'.f h) := by
      have hm := h_nat_degree_bound_3 (2 * g + 1) (by omega)
      refine ⟨?_, fun n hn => ?_⟩
      · rw [HahnSeries.coeff_add, hm.1, frame_derivative_formula.valuation_subring_span_decomposition h hh (2 * g + 1) (hnot _ (by omega))]
        simp only [show 2 * g + 1 ≠ h by omega, ↓reduceIte, add_zero]
      · obtain ⟨i, rfl⟩ : ∃ i : ℕ, n = -(i : ℤ) := ⟨(-n).toNat, by omega⟩
        rw [HahnSeries.coeff_add, hm.2 _ hn, frame_derivative_formula.valuation_subring_span_decomposition h hh i (hnot _ (by omega))]
        simp only [show i ≠ h by omega, ↓reduceIte, add_zero]
    have k_nonneg : 0 < 2 * g := by omega
    have hcop : (2 * g).Coprime (2 * g + 1) := Nat.coprime_self_add_right.2 (Nat.coprime_one_right _)
    obtain ⟨F', hF'⟩ := hrel _ _ _ _ k_nonneg (by omega) hcop (h_nat_degree_bound_3 _ le_rfl) hz (mv_poly_bounded _) (add_mem (mv_poly_bounded _) (mv_poly_bounded _))
    have h_val_bound_17 := hchain 0 (by omega)
    rw [Nat.add_zero] at h_val_bound_17
    rw [← h_val_bound_17] at hF'
    refine coprime_power_series_map_eq hF hP ρ k_nonneg (by omega) hcop (scaled_inverse_is_unit ht k_nonneg (by omega))
      (recursive_sequence_has_leading_order hF hP x hg ht (k := 0) (by omega)) (polynomial_has_leading_order _ _ _) hz hF' ?_
    · intro w hw1 exists_lift_with_decomposition
      have hwb : w ≤ (4 * g + 2) ^ 2 := exists_lift_with_decomposition.trans (by nlinarith)
      rw [polynomial_coefficient_extraction _ _ _ hw1 hwb, map_add, HahnSeries.coeff_add]
      have e1 := height_product_bound_height_invariance_and_dependence (2 * g + 1) w (by omega) (by omega) (by exact_mod_cast hwb)
      have e2 := height_product_bound_height_invariance_and_dependence h ((w : ℤ) + h - (2 * g + 1)) (by omega) (by omega)
        (by have : (w : ℤ) ≤ ((4 * g + 2) ^ 2 : ℕ) := by exact_mod_cast hwb
            omega)
      simp only [step_function_structure_matrix_step_filtration_foundations.c] at e1 e2
      rw [show (w : ℤ) + h - (2 * g + 1) - (h : ℕ) = (w : ℤ) - ((2 * g + 1 : ℕ) : ℤ) by push_cast; ring] at e2
      rw [e1, e2]
  have cubic_diophantine_bound_for_helper_fn : ∀ j, (linear_recurrence_power_series g (lift_to_extended_index hF hP g S t x) j).map ρ = C'.f j := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
    by_cases hj : j ≤ 4 * g + 1
    · rw [recurrence_base_case_recursive_power_series_witnesses _ hj]
      unfold lift_to_extended_index
      by_cases h0 : j = 0
      · subst h0; simp only [↓reduceIte]; rw [frame_derivative_formula.one]; ext n; simp [HahnSeries.coeff_one]
      simp only [h0, ↓reduceIte]
      by_cases h_mem_filter_10 : j ∈ S
      · simp only [h_mem_filter_10, ↓reduceIte]; rw [frame_derivative_formula.zero j (hr_intro ▸ h_mem_filter_10)]; ext n; simp
      simp only [h_mem_filter_10, ↓reduceIte]
      by_cases hj2 : j < 2 * g
      · simp only [hj2, ↓reduceIte]
        rw [← BaseChange.hahn_series_map_ring_hom_apply_base_change_3, map_sub, BaseChange.hahn_series_map_ring_hom_apply_base_change_3,
          BaseChange.hahn_series_map_ring_hom_apply_base_change_3, ideal_restriction_norm_bound j (by omega) hj2 h_mem_filter_10, hchain 1 (by omega)]
        ring
      · simp only [hj2, ↓reduceIte]
        rw [hchain _ (by omega)]
        congr 1; omega
    · replace hj : 4 * g + 1 < j := by omega
      rw [recurrence_step_expansion _ hg hj, recursive_coefficient_identity      C' frame_derivative_formula (show 4 * g ≤ j by omega), ← BaseChange.hahn_series_map_ring_hom_apply_base_change_3,
        map_sub, map_mul, map_sum]
      have e2 : BaseChange.hahn_series_map_ring_hom_hahn_series_linear_maps ρ    (lift_to_extended_index hF hP g S t x (2 * g)) = C'.f (2 * g) := by
        rw [BaseChange.hahn_series_map_ring_hom_apply_base_change_3,         ← recurrence_base_case_recursive_power_series_witnesses (lift_to_extended_index hF hP g S t x) (show 2 * g ≤ 4 * g + 1 by omega)]
        exact ih _ (by omega)
      have eval_one_neg_three_sum_twelve : BaseChange.hahn_series_map_ring_hom_hahn_series_linear_maps ρ (linear_recurrence_power_series g (lift_to_extended_index hF hP g S t x) (j - 2 * g)) = C'.f (j - 2 * g) :=
        ih _ (by omega)
      rw [e2, eval_one_neg_three_sum_twelve]
      congr 1
      refine Finset.sum_congr rfl fun l hl => ?_
      rw [BaseChange.hahn_series_map_ring_hom_apply_base_change_3, BaseChange.hahn_series_map_smul_base_change_3, ih l (Finset.mem_range.1 hl), ← HahnSeries.map_coeff,
        ← BaseChange.hahn_series_map_ring_hom_apply_base_change_3, map_mul,  eval_one_neg_three_sum_twelve, BaseChange.hahn_series_map_ring_hom_apply_base_change_3,
        ← recurrence_base_case_recursive_power_series_witnesses (lift_to_extended_index hF hP        g S t x) (show 2 * g ≤ 4 * g + 1 by omega), ih _ (by omega)]
  obtain ⟨c_prime_witness, f'⟩ := C'
  simp only at hr_intro cubic_diophantine_bound_for_helper_fn
  subst hr_intro
  simp only [def_X, step_function_structure_matrix_step_filtration_foundations.map]
  congr 1
  funext j
  exact cubic_diophantine_bound_for_helper_fn j

section Bounds
open exponential_lower_bounds.ex_basic_lower_bounds

private theorem ring_seminorm_nat_bound (ν : RingSeminorm R) (h1 : ν 1 ≤ 1) (n : ℕ) : ν (n : R) ≤ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    calc ν ((n : R) + 1) ≤ ν (n : R) + ν 1 := map_add_le_add ν _ _
      _ ≤ n + 1 := add_le_add ih h1

private theorem seminorm_power_series_bound (ν : RingSeminorm R) (h1 : ν 1 ≤ 1) {g : ℕ} {t : R} (h_norm_t_le_two : ν t ≤ 2)
    (a : ℕ) : ν (scaled_inverse_coefficient g t a) ≤ 2 ^ ex^[5] g := by
  unfold scaled_inverse_coefficient
  have hn : small g / a ≤ small g := Nat.div_le_self _ _
  have hs := small_le_exp_iterate_four g
  have h5 : 2 * ex^[4] g + 1 ≤ ex^[5] g := by
    rw [Function.iterate_succ_apply']
    exact linear_le_ex _
  have hlt : ex^[5] g < 2 ^ ex^[5] g := Nat.lt_two_pow_self
  have key : ((small g / a : ℕ) : ℝ) * 2 ≤ 2 ^ ex^[5] g := by
    have : (small g / a) * 2 ≤ 2 ^ ex^[5] g := by omega
    exact_mod_cast this
  calc ν (((small g / a : ℕ) : R) * t) ≤ ν ((small g / a : ℕ) : R) * ν t := map_mul_le_mul ν _ _
    _ ≤ ((small g / a : ℕ) : ℝ) * 2 :=
      mul_le_mul (ring_seminorm_nat_bound ν h1 _) h_norm_t_le_two (apply_nonneg ν _) (Nat.cast_nonneg _)
    _ ≤ 2 ^ ex^[5] g := key

private theorem seminorm_bound_monotone (hb : seminorm_closure_properties) {ν : RingSeminorm R} (h1 : ν 1 ≤ 1) {s s' : ℕ} {y : R⸨X⸩} (h : bounded_by_m ν s y)
    (hs : s ≤ s') : bounded_by_m ν s' y :=
  ((hb R ν h1).2.1 s y h).1 s' hs

private theorem seminorm_bound_subtraction (hb : seminorm_closure_properties) {ν : RingSeminorm R} (h1 : ν 1 ≤ 1) {s : ℕ} {y z : R⸨X⸩} (hs : 1 ≤ s)
    (hy : bounded_by_m ν s y) (hz : bounded_by_m ν s z) : bounded_by_m ν (2 * s) (y - z) := by
  have hz' : bounded_by_m ν s (-z) := ((hb R ν h1).2.1 s z hz).2.1
  have hcard : (Finset.univ : Finset (Fin 2)).card ≤ 2 ^ s := by
    simp only [Finset.card_univ, Fintype.card_fin]
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ s := Nat.pow_le_pow_right (by norm_num) hs
  have := (hb R ν h1).2.2.1 (Fin 2) Finset.univ ![y, -z] s hcard (by intro i _; fin_cases i <;> simpa)
  simpa [Fin.sum_univ_two, sub_eq_add_neg] using this

private theorem seminorm_bound_finite_sum (hb : seminorm_closure_properties) {ν : RingSeminorm R} (h1 : ν 1 ≤ 1) {b M s : ℕ} (c : ℕ → R)
    (hbs : b ≤ s) (hM : M + 1 ≤ 2 ^ s) (hc : ∀ w, ν (c w) ≤ 2 ^ s) : bounded_by_m ν (2 * s) (formal_series_partial_sum b M c) := by
  unfold formal_series_partial_sum
  refine (hb R ν h1).2.2.1 ℕ (Finset.range (M + 1)) _ s (by simpa using hM) fun w _ => ?_
  refine (hb R ν h1).1 s _ _ (by omega) ?_
  split_ifs
  · exact h1.trans (one_le_pow₀ (by norm_num))
  · exact hc w

private theorem seminorm_bound_coprime_construction (hb : seminorm_closure_properties) (hF : coprime_interpolation_property) (hP : inverse_element_property_integral_covering_and_lifting) {a b : ℕ} {ta : R} {y u : R⸨X⸩}
    (ha : 0 < a) (hb' : 0 < b) (hab : a.Coprime b) (ht : (a : R) * ta = 1) (hy : leading_term_at_k a y) (hu : leading_term_at_k b u)
    {ν : RingSeminorm R} (h1 : ν 1 ≤ 1) {s : ℕ} (habs : a * b ≤ s) (height_one_spectrum_of_maximal : ν ta ≤ 2 ^ s) (unique_derivation_implies_homogeneous_irreducibility : bounded_by_m ν s y)
    (hus : bounded_by_m ν s u) : bounded_by_m ν (ex^[6] s) (choose_power_series_witness hF hP a b ta y u) := by
  have group_convolution_form := bezout_witness_satisfies_property hF ha hb' hab hy hu
  have hcoeff := ((hF R a b y u ha hb' hab hy hu).2 _ group_convolution_form).2.2 ν s h1 unique_derivation_implies_homogeneous_irreducibility hus habs
  have hspec := power_series_witness_properties hF hP ha hb' hab ht hy hu
  have hle : s ≤ ex^[3] s := le_trans (Nat.le_add_left s 3) (add_le_exp_iterate 3 s)
  have := (hP R a b ta y (choose_b_zout_coefficient hF a b y u) ha hb' ht hy group_convolution_form.1).2 _ ν (ex^[3] s) hspec.1 hspec.2 h1
    (height_one_spectrum_of_maximal.trans (pow_le_pow_right₀ (by norm_num) hle)) (seminorm_bound_monotone hb h1 unique_derivation_implies_homogeneous_irreducibility hle) (habs.trans hle) hcoeff
  rwa [show 6 = 3 + 3 from rfl, Function.iterate_add_apply]

private theorem seminorm_bound_bounded_sum (hb : seminorm_closure_properties) {ν : RingSeminorm R} (h1 : ν 1 ≤ 1) {g b : ℕ} (c : ℕ → R)
    (hbg : b ≤ 4 * g + 2) (hc : ∀ w, ν (c w) ≤ 4) : bounded_by_m ν (ex^[3] g) (formal_series_partial_sum b ((4 * g + 2) ^ 2) c) := by
  have hsq := quadratic_le_exp_iterate_two g
  have homogeneous_component_id : 4 * g + 2 ≤ (4 * g + 2) ^ 2 := Nat.le_self_pow (by norm_num) _
  have independent_on_Z : 2 ≤ ex^[2] g := le_trans (by omega) (add_le_exp_iterate 2 g)
  have house_pow_le_pow_house : ex^[2] g < 2 ^ ex^[2] g := Nat.lt_two_pow_self
  refine seminorm_bound_monotone hb h1 (seminorm_bound_finite_sum hb h1 (s := ex^[2] g) c (by omega) (by omega) fun w => ?_) ?_
  · calc ν (c w) ≤ 4 := hc w
      _ = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ ex^[2] g := pow_le_pow_right₀ (by norm_num) independent_on_Z
  · rw [Function.iterate_succ_apply' ex 2 g]
    have := linear_le_ex (ex^[2] g)
    omega

private theorem seminorm_bound_truncated_series (hb : seminorm_closure_properties) (hF : coprime_interpolation_property) (hP : inverse_element_property_integral_covering_and_lifting) {g : ℕ} {t : R} {x : ℕ × ℤ → R} (hg : 0 < g)
    (ht : small g * t = 1) {ν : RingSeminorm R} (h1 : ν 1 ≤ 1) (h_norm_t_le_two : ν t ≤ 2) (hx : ∀ p, ν (x p) ≤ 2) {k : ℕ}
    (hk : k ≤ 2 * g + 1) : bounded_by_m ν (ex^[6 * k + 7] g) (chain_property hF hP g t x k) := by
  induction k with
  | zero =>
    have : 2 * g + 1 ≤ ex^[7] g := (linear_le_ex g).trans (exp_iterate_monotone_in_n (by norm_num : 1 ≤ 7) g)
    refine (hb R ν h1).1 _ _ _ ?_ (h1.trans (one_le_pow₀ (by norm_num)))
    simp only [Nat.mul_zero, Nat.zero_add]
    push_cast
    omega
  | succ k ih =>
    have hsq := quadratic_le_exp_iterate_two g
    have hA : ex^[3] g ≤ ex^[6 * k + 7] g := exp_iterate_monotone_in_n (by omega) g
    have h2 : ex^[2] g ≤ ex^[6 * k + 7] g := exp_iterate_monotone_in_n (by omega) g
    have h5 : ex^[5] g ≤ ex^[6 * k + 7] g := exp_iterate_monotone_in_n (by omega) g
    have coefficients_realizable_as_mvpolynomials := seminorm_bound_bounded_sum hb h1 (g := g) (b := 2 * g + k + 1) (fun w => x (2 * g + k + 1, w))
      (by omega) fun w => (hx _).trans (by norm_num)
    have hab : (2 * g + k) * (2 * g + k + 1) ≤ ex^[6 * k + 7] g :=
      calc (2 * g + k) * (2 * g + k + 1) ≤ (4 * g + 2) * (4 * g + 2) := Nat.mul_le_mul (by omega) (by omega)
        _ = (4 * g + 2) ^ 2 := (pow_two _).symm
        _ ≤ ex^[6 * k + 7] g := hsq.trans h2
    have bounded_integral_power_and_root := seminorm_bound_coprime_construction hb hF hP (a := 2 * g + k) (b := 2 * g + k + 1) (by omega) (by omega)
      (Nat.coprime_self_add_right.2 (Nat.coprime_one_right _)) (scaled_inverse_is_unit ht (by omega) (by omega))
      (recursive_sequence_has_leading_order hF hP x hg ht (by omega)) (polynomial_has_leading_order _ _ _) h1 hab
      ((seminorm_power_series_bound ν h1 h_norm_t_le_two _).trans (pow_le_pow_right₀ (by norm_num) h5)) (ih (by omega))
      (seminorm_bound_monotone hb h1 coefficients_realizable_as_mvpolynomials hA)
    rw [show 6 * (k + 1) + 7 = 6 + (6 * k + 7) by ring, Function.iterate_add_apply]
    exact bounded_integral_power_and_root

private theorem seminorm_bound_series_difference (hb : seminorm_closure_properties) (hF : coprime_interpolation_property) (hP : inverse_element_property_integral_covering_and_lifting) {g : ℕ} {t : R} {x : ℕ × ℤ → R}
    (hg : 0 < g) (ht : small g * t = 1) {ν : RingSeminorm R} (h1 : ν 1 ≤ 1) (h_norm_t_le_two : ν t ≤ 2)
    (hx : ∀ p, ν (x p) ≤ 2) (h : ℕ) :
    bounded_by_m ν (ex^[14] g) (shifted_witness_power_series hF hP g t x h - chain_property hF hP g t x 1) := by
  have hsq := quadratic_le_exp_iterate_two g
  have h0 := seminorm_bound_truncated_series hb hF hP hg ht h1 h_norm_t_le_two hx (k := 0) (by omega)
  have h_coeff_eq_15 := seminorm_bound_truncated_series hb hF hP hg ht h1 h_norm_t_le_two hx (k := 1) (by omega)
  have coefficients_realizable_as_mvpolynomials := seminorm_bound_bounded_sum hb h1 (g := g) (b := 2 * g + 1)
    (fun w => x (2 * g + 1, w) + x (h, (w : ℤ) + h - (2 * g + 1))) (by omega) fun w =>
      (map_add_le_add ν _ _).trans (by linarith [hx (2 * g + 1, w), hx (h, (w : ℤ) + h - (2 * g + 1))])
  have hab : 2 * g * (2 * g + 1) ≤ ex^[7] g :=
    calc 2 * g * (2 * g + 1) ≤ (4 * g + 2) * (4 * g + 2) := Nat.mul_le_mul (by omega) (by omega)
      _ = (4 * g + 2) ^ 2 := (pow_two _).symm
      _ ≤ ex^[7] g := hsq.trans (exp_iterate_monotone_in_n (by norm_num) g)
  have bounded_integral_power_and_root := seminorm_bound_coprime_construction hb hF hP (a := 2 * g) (b := 2 * g + 1) (by omega) (by omega)
    (Nat.coprime_self_add_right.2 (Nat.coprime_one_right _)) (scaled_inverse_is_unit ht (by omega) (by omega))
    (recursive_sequence_has_leading_order hF hP x hg ht (k := 0) (by omega)) (polynomial_has_leading_order _ _ _) h1 hab
    ((seminorm_power_series_bound ν h1 h_norm_t_le_two _).trans (pow_le_pow_right₀ (by norm_num) (exp_iterate_monotone_in_n (by omega) g)))
    h0 (seminorm_bound_monotone hb h1 coefficients_realizable_as_mvpolynomials (exp_iterate_monotone_in_n (by omega) g))
  have h_aeval_zero_23 : bounded_by_m ν (ex^[13] g) (shifted_witness_power_series hF hP g t x h) := by
    rw [show 13 = 6 + 7 from rfl, Function.iterate_add_apply]
    exact bounded_integral_power_and_root
  have hs : 1 ≤ ex^[13] g := le_trans (by omega) (add_le_exp_iterate 13 g)
  refine seminorm_bound_monotone hb h1 (seminorm_bound_subtraction hb h1 hs h_aeval_zero_23 h_coeff_eq_15) ?_
  rw [Function.iterate_succ_apply' ex 13 g]
  have := linear_le_ex (ex^[13] g)
  omega

private theorem seminorm_bound_coefficient (hb : seminorm_closure_properties) (hF : coprime_interpolation_property) (hP : inverse_element_property_integral_covering_and_lifting) {g : ℕ} {S : Finset ℕ} {t : R}
    {x : ℕ × ℤ → R} (hg : 0 < g) (ht : small g * t = 1) (ν : RingSeminorm R) (h1 : ν 1 ≤ 1)
    (h_norm_t_le_two : ν t ≤ 2) (hx : ∀ p, ν (x p) ≤ 2) (j : ℕ) :
    bounded_by_m ν (ex^[20 * (g + j + 1)] g) ((def_X hF hP g S t x).f j) := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  show bounded_by_m ν _ (linear_recurrence_power_series g (lift_to_extended_index hF hP g S t x) j)
  by_cases hj : j ≤ 4 * g + 1
  · rw [recurrence_base_case_recursive_power_series_witnesses _ hj]
    unfold lift_to_extended_index
    split_ifs with h0 h_mem_filter_10 ideal_restriction_norm_bound
    · rw [← HahnSeries.single_zero_one]
      exact (hb R ν h1).1 _ _ _ (by simp) (h1.trans (one_le_pow₀ (by norm_num)))
    · refine ⟨fun n _ => by simp, fun w => ?_⟩
      simp only [HahnSeries.coeff_zero, map_zero]
      positivity
    · exact seminorm_bound_monotone hb h1 (seminorm_bound_series_difference hb hF hP hg ht h1 h_norm_t_le_two hx j) (exp_iterate_monotone_in_n (by omega) g)
    · exact seminorm_bound_monotone hb h1 (seminorm_bound_truncated_series hb hF hP hg ht h1 h_norm_t_le_two hx (k := j - 2 * g) (by omega))
        (exp_iterate_monotone_in_n (by omega) g)
  · rw [recurrence_step_expansion _ hg (by omega)]
    set B := lift_to_extended_index hF hP g S t x
    set S' := ex^[20 * (g + j)] g with hS'
    have hT : ∀ l < j, bounded_by_m ν S' (linear_recurrence_power_series g B l) := fun l hl =>
      seminorm_bound_monotone hb h1 (ih l hl) (exp_iterate_monotone_in_n (by omega) g)
    have etale_lifting_3 : bounded_by_m ν S' (B (2 * g)) := by
      rw [← recurrence_base_case_recursive_power_series_witnesses B (by omega : 2 * g ≤ 4 * g + 1)]
      exact hT _ (by omega)
    have hP' : bounded_by_m ν (2 * S' + 1) (B (2 * g) * linear_recurrence_power_series g B (j - 2 * g)) :=
      ((hb R ν h1).2.1 S' _ etale_lifting_3).2.2.2.2.1 _ (hT _ (by omega))
    set kth_power_subalgebra_galois_action := ex (2 * S' + 1) with hS2
    have h_deg : ∀ l : ℕ, ν ((B (2 * g) * linear_recurrence_power_series g B (j - 2 * g)).coeff (-(l : ℤ))) ≤ 2 ^ kth_power_subalgebra_galois_action := fun l =>
      ((hb R ν h1).2.1 _ _ hP').2.2.2.2.2 _ (by omega)
    have hlt := n_lt_ex_n (2 * S' + 1)
    have h_subring_bound : S' ≤ kth_power_subalgebra_galois_action := by omega
    have log_height_bound : ∀ l ∈ Finset.range j, bounded_by_m ν (2 * kth_power_subalgebra_galois_action)
        ((B (2 * g) * linear_recurrence_power_series g B (j - 2 * g)).coeff (-(l : ℤ)) • linear_recurrence_power_series g B l) := fun l hl =>
      ((hb R ν h1).2.1 kth_power_subalgebra_galois_action _ (seminorm_bound_monotone hb h1 (hT l (Finset.mem_range.1 hl)) h_subring_bound)).2.2.2.1 _ (h_deg l)
    have j_le_s_prime : j ≤ S' := le_trans (by omega) (add_le_exp_iterate (20 * (g + j)) g)
    have house_pow_le_pow_house : 2 * kth_power_subalgebra_galois_action < 2 ^ (2 * kth_power_subalgebra_galois_action) := Nat.lt_two_pow_self
    have hsum := (hb R ν h1).2.2.1 ℕ (Finset.range j) _ (2 * kth_power_subalgebra_galois_action) (by simp; omega) log_height_bound
    have hdiff := seminorm_bound_subtraction hb h1 (s := 2 * (2 * kth_power_subalgebra_galois_action)) (by omega) (seminorm_bound_monotone hb h1 hP' (by omega)) hsum
    refine seminorm_bound_monotone hb h1 hdiff ?_
    have e1 : 8 * kth_power_subalgebra_galois_action ≤ ex kth_power_subalgebra_galois_action := ex_lower_bound_linear_8 kth_power_subalgebra_galois_action
    have e2 : ex kth_power_subalgebra_galois_action ≤ ex^[3] S' :=
      exp_function_monotone (exp_function_monotone (linear_le_ex S'))
    have eval_one_neg_three_sum_twelve : ex^[3] S' ≤ ex^[20 * (g + j + 1)] g := by
      rw [show 20 * (g + j + 1) = 20 + 20 * (g + j) by ring, Function.iterate_add_apply]
      exact exp_iterate_monotone_in_n (by norm_num) S'
    omega

end Bounds

theorem compound_implication_1_holds : compound_implication_one := by
  intro hs hb hF hP R _ g S t x hg hS ht
  exact ⟨def_X hF hP g S t x, rfl, fun R' _ ρ => ⟨cover_property_preserved_under_map (constructed_cover_satisfies_property hF hP x hg hS ht) ρ,
    fun C' hd frame_derivative_formula hn hr_intro hc => constructed_series_map_eq hs hF hP hg ht ρ C' hd frame_derivative_formula hn hr_intro hc⟩,
    fun ν h1 h_norm_t_le_two hx j => seminorm_bound_coefficient hb hF hP hg ht ν h1 h_norm_t_le_two hx j⟩

end bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.hahn_series_coefficient_bounds
