import Proofs.adic_valuation_chain

noncomputable section

open NumberField Module
open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.zeta_function_structure
open coefficient_bundle Cone

private theorem curve_map_commutes_with_evaluation {R R' : Type} [CommRing R] [CommRing R'] {g : ℕ} (C : step_function_structure_matrix_step_filtration_foundations R g) (ρ : R →+* R')
    {N : ℕ} (co : Fin N → ℕ × ℤ) : (C.map ρ).pad_with_one co = ρ ∘ C.pad_with_one co := rfl

private theorem matrix_map_preserves_support (h_alg_indep_basis : ring_span_characterization) {R R' : Type} [CommRing R] [CommRing R'] {g : ℕ} {C : step_function_structure_matrix_step_filtration_foundations R g}
    {S : Finset ℕ} (hC : C.period_matrix_structure S) (ρ : R →+* R') : (C.map ρ).period_matrix_structure S := by
  obtain ⟨-, -, -, -, -, is_unit_preserved_under_ring_map, -⟩ := h_alg_indep_basis R g C hC.1
  obtain ⟨frame_derivative_formula, -, hn, -⟩ := is_unit_preserved_under_ring_map R' ρ
  refine ⟨frame_derivative_formula, fun j w hw => ?_, hn hC.2.2.1, hC.2.2.2⟩
  change ρ (C.c j w) = 0
  rw [hC.2.1 j w hw, map_zero]

private theorem main_approximation_existence_adic_valuation_main_theorems {g : ℕ} (h_alg_indep_basis : ring_span_characterization) {S₀ : Finset ℕ} {Q : System} {co : Fin Q.N → ℕ × ℤ}
    {cell : Fin Q.r → Finset ℕ} (hd : system_compatibility g S₀ Q co cell) {F E : Type} [Field F] [Field E] [CharZero E]
    [Algebra F E] {C : step_function_structure_matrix_step_filtration_foundations F g} (hC : C.period_matrix_structure S₀) (v : AbsoluteValue E ℝ) (a : E)
    (ha : Q.weighted_homogeneous_support_condition (algebraMap F E ∘ C.pad_with_one co) v a) :
    a ≠ 0 ∧ ∃ (D : step_function_structure_matrix_step_filtration_foundations E g) (Ψ : E⸨X⸩ ≃ₐ[E] E⸨X⸩), D.good_hypotheses ∧ D.sub_equiv_mapped_inductive ∧ (C.map (algebraMap F E)).matroid_isomorphism D 1 Ψ ∧
      ∀ p ∈ tail_index_range g, v (D.c p.1 p.2) ≤ v a ^ p.2.toNat := by
  obtain ⟨ha0, z, hz, coeff_bound_3⟩ := ha
  refine ⟨ha0, ?_⟩
  have hCE := matrix_map_preserves_support h_alg_indep_basis hC (algebraMap F E)
  rw [← curve_map_commutes_with_evaluation] at hz
  obtain ⟨b, D, h_solution_exists, hDz⟩ := (hd.triple_from_pair E (C.map (algebraMap F E)) hCE z).1 hz
  obtain ⟨⟨-, h_etale_chart_2, -, Φ', hiso, -⟩, h_clearable_product, -⟩ := h_solution_exists
  refine ⟨D, Φ', h_etale_chart_2, h_clearable_product, hiso, fun p hp => ?_⟩
  have hp' := hp
  simp only [tail_index_range, Finset.mem_product, Finset.mem_Icc] at hp'
  have hpc : p ∈ full_index_range g := by
    simp only [full_index_range, Finset.mem_product, Finset.mem_range, Finset.mem_Icc]
    omega
  have hpr : p ∈ Set.range co := by rw [hd.box.1]; exact Finset.mem_coe.mpr hpc
  obtain ⟨q, hq⟩ := hpr
  have h_fourth_component_3 : q ∈ Q.affine_ratio_map := (hd.box.2.2 q).2 (hq ▸ hp)
  have hwt : Q.wt q = p.2 := by rw [hd.box.2.1 q, hq]
  have hle := coeff_bound_3 q h_fourth_component_3
  rw [← hDz, hwt] at hle
  have hD : D.pad_with_one co q = D.c p.1 p.2 := by simp only [step_function_structure_matrix_step_filtration_foundations.pad_with_one, hq]
  rw [hD] at hle
  rw [← map_pow]
  have house_pow_le_pow_house : a ^ p.2 = a ^ p.2.toNat := by
    rw [← zpow_natCast, Int.toNat_of_nonneg (by omega)]
  rwa [house_pow_le_pow_house] at hle

private theorem approximation_bound_conclusion (h_unit_submodule_prod : pair_with_step_bound) {F E : Type} [Field F] [Field E] [CharZero E] [Algebra F E] {g : ℕ}
    (hg : 0 < g) {A : Subalgebra F F⸨X⸩} {C : step_function_structure_matrix_step_filtration_foundations F g} {Φ : F⸨X⸩ ≃ₐ[F] F⸨X⸩} (hC : C.good_hypotheses) (hΦ : graded_automorphism 1 Φ)
    (hA : A.map (Φ : F⸨X⸩ →ₐ[F] F⸨X⸩) = C.ring) {D : step_function_structure_matrix_step_filtration_foundations E g} {Ψ : E⸨X⸩ ≃ₐ[E] E⸨X⸩} (hD : D.good_hypotheses)
    (h_clearable_product : D.sub_equiv_mapped_inductive) (hCD : (C.map (algebraMap F E)).matroid_isomorphism D 1 Ψ) (v : AbsoluteValue E ℝ) {a : E} (ha : a ≠ 0)
    (height_product_bound_height_invariance_and_dependence : ∀ p ∈ tail_index_range g, v (D.c p.1 p.2) ≤ v a ^ p.2.toNat) :
    ((∀ n : ℕ, v n = n) → ∃ ι : A →ₐ[F] E⸨X⸩, local_chart_compatibility g v ι (a * 2 ^ 2 ^ (4 * g + 4) ^ 2)⁻¹) ∧
      (IsNonarchimedean v → ∃ ι : A →ₐ[F] E⸨X⸩, local_chart_compatibility g v ι ((small g : E) ^ 2 * a⁻¹)) := by
  obtain ⟨-, -, -, -, eval2_homogeneous_scaling_compatible_embedding_lifting, -⟩ := h_unit_submodule_prod.height_with_iff.ring_span_char E g D hD
  obtain ⟨D', Θ, h_scaling_3, hDs, -, -, -, h_eval_compat_2, -⟩ := eval2_homogeneous_scaling_compatible_embedding_lifting (Units.mk0 a ha)⁻¹
  have h_deg : ∀ (j w : ℕ), D.c j w = a ^ w * D'.c j w := by
    intro j w
    rw [hDs.2 j w, zpow_natCast, Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val, Units.val_mk0, inv_pow,
      ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ ha), one_mul]
  have hva : 0 < v a := v.pos ha
  have valuation_bound_5 : ∀ p ∈ tail_index_range g, v (D'.c p.1 p.2) ≤ 1 := by
    intro p hp
    have h := height_product_bound_height_invariance_and_dependence p hp
    rcases p with ⟨j, w⟩
    have hw : 1 ≤ w := (Finset.mem_Icc.1 (Finset.mem_product.1 hp).2).1
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ w)
    simp only [Int.toNat_natCast] at h ⊢
    rw [h_deg, map_mul, map_pow] at h
    have house_pow_le_pow_house : 0 < v a ^ n := pow_pos hva _
    nlinarith
  have hch := h_unit_submodule_prod.height_with_iff.coeff_abs_value_bound E v g D' hg h_scaling_3 (h_eval_compat_2 h_clearable_product) valuation_bound_5
  have aeval_homogeneous_scaling_span_integrality_transcendence : (small g : E) ≠ 0 := Nat.cast_ne_zero.2 (by unfold small; exact (Nat.factorial_pos _).ne')
  refine ⟨fun frame_derivative_formula => ?_, fun frame_derivative_formula => ?_⟩
  · have hK : (2 : E) ^ 2 ^ (4 * g + 4) ^ 2 ≠ 0 := pow_ne_zero _ two_ne_zero
    have global_presentation_existence_conjecture_trivial : v (2 : E) = 2 := by simpa using frame_derivative_formula 2
    have nat_abs_bound : v ((2 : E) ^ 2 ^ (4 * g + 4) ^ 2) = (2 : ℝ) ^ 2 ^ (4 * g + 4) ^ 2 := by rw [map_pow, global_presentation_existence_conjecture_trivial]
    refine h_unit_submodule_prod.integral_point F E g A C Φ D Ψ _ v hC hΦ hA hD hCD (inv_ne_zero (mul_ne_zero ha hK)) ?_
    intro j hj w
    have hj' : j ∈ Set.Icc (2 * g) (4 * g + 1) := ⟨hj.1, by have := hj.2; omega⟩
    have hb := (hch j hj' w).1 fun n hn => by rw [frame_derivative_formula]; exact_mod_cast hn
    have heq : ((a * 2 ^ 2 ^ (4 * g + 4) ^ 2)⁻¹) ^ w * (a ^ w * D'.c j w) =
        (((2 : E) ^ 2 ^ (4 * g + 4) ^ 2) ^ w)⁻¹ * D'.c j w := by
      rw [inv_pow, mul_pow, mul_inv, ← mul_assoc, mul_comm ((a ^ w)⁻¹), mul_assoc _ ((a ^ w)⁻¹),
        inv_mul_cancel₀ (pow_ne_zero _ ha), mul_one]
    rw [h_deg, heq, map_mul, map_inv₀, map_pow, nat_abs_bound, inv_mul_le_iff₀ (by positivity), mul_one]
    exact hb
  · refine h_unit_submodule_prod.integral_point F E g A C Φ D Ψ _ v hC hΦ hA hD hCD (mul_ne_zero (pow_ne_zero 2 aeval_homogeneous_scaling_span_integrality_transcendence) (inv_ne_zero ha)) ?_
    intro j hj w
    have hj' : j ∈ Set.Icc (2 * g) (4 * g + 1) := ⟨hj.1, by have := hj.2; omega⟩
    have hb := (hch j hj' w).2 frame_derivative_formula
    have heq : ((small g : E) ^ 2 * a⁻¹) ^ w * (a ^ w * D'.c j w) = (small g : E) ^ (2 * w) * D'.c j w := by
      rw [mul_pow, inv_pow, ← pow_mul, mul_assoc, ← mul_assoc ((a ^ w)⁻¹), inv_mul_cancel₀ (pow_ne_zero _ ha), one_mul]
    rw [h_deg, heq, map_mul, map_pow, mul_comm]
    exact hb

private theorem infinite_place_nat_value {E : Type} [Field E] (v : InfinitePlace E) (n : ℕ) : v n = n := by
  rw [← v.norm_embedding_eq, map_natCast, Complex.norm_natCast]

private theorem finite_place_log_sum_formula_adic_valuation_main_theorems {E : Type} [Field E] [NumberField E] {n : ℕ} (hn : n ≠ 0) :
    (Function.support fun w : FinitePlace E => Real.log (w n)).Finite ∧
      ∑ᶠ w : FinitePlace E, Real.log (w n) = -(finrank ℚ E * Real.log n) := by
  have hx : (n : E) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hfin : (Function.mulSupport fun w : FinitePlace E => w n).Finite := FinitePlace.hasFiniteMulSupport hx
  have hsub : (Function.support fun w : FinitePlace E => Real.log (w n)) ⊆ hfin.toFinset := by
    intro w hw
    simp only [Set.Finite.coe_toFinset, Function.mem_mulSupport, Function.mem_support] at hw ⊢
    intro h
    apply hw
    rw [h, Real.log_one]
  refine ⟨hfin.toFinset.finite_toSet.subset hsub, ?_⟩
  rw [finsum_eq_sum_of_support_subset _ hsub, ← Real.log_prod fun w _ => (FinitePlace.pos_iff.mpr hx).ne',
    ← finprod_eq_prod_of_mulSupport_subset _ (by simp), FinitePlace.prod_eq_inv_abs_norm hx]
  have hq : (n : E) = algebraMap ℚ E (n : ℚ) := by simp
  rw [hq, Algebra.norm_algebraMap]
  push_cast
  rw [Real.log_inv, abs_pow, Real.log_pow, Nat.abs_cast]

private theorem log_exponential_bound (g : ℕ) :
    Real.log ((2 : ℝ) ^ 2 ^ (4 * g + 4) ^ 2) + 2 * Real.log (small g) ≤ 2 ^ (4 * g + 4) ^ 2 + 2 * small g := by
  have h2 : Real.log 2 ≤ 1 := Real.log_two_lt_d9.le.trans (by norm_num)
  have hp : (0 : ℝ) ≤ 2 ^ (4 * g + 4) ^ 2 := by positivity
  have h1 : Real.log ((2 : ℝ) ^ 2 ^ (4 * g + 4) ^ 2) ≤ 2 ^ (4 * g + 4) ^ 2 := by
    rw [Real.log_pow]
    push_cast
    nlinarith
  have h3 : Real.log (small g) ≤ small g := Real.log_le_self (Nat.cast_nonneg _)
  linarith

theorem prop_chain_to_holds_adic_valuation_main_theorems : chain_implies_epsilon_bound_propagation := by
  intro h_unit_submodule_prod _ h_cover_param cone_satisfaction g r ε B hg h_aeval_eq_zero F _ _ hr A S hA h_main_bound_4
  obtain ⟨C, Φ, h_proportionality, hCe, hc_le_n, h_finrank_bound_6, hΦ, hAC, infimum_related_value⟩ := h_unit_submodule_prod.subalgebra_normalization F g A hg hA
  obtain ⟨Q, co, cell, hdesc, hQ⟩ := h_aeval_eq_zero C.cardinality_delta_norm_bounds ⟨h_proportionality.card, h_proportionality.range⟩
  have group_convolution_form : C.period_matrix_structure C.cardinality_delta_norm_bounds := ⟨h_proportionality, hCe, hc_le_n, rfl⟩
  have existence_special_eigenvector : Q.is_cone_point (C.pad_with_one co) := ((h_cover_param g C.cardinality_delta_norm_bounds Q co cell hg hdesc F).1 C group_convolution_form).1.2 h_finrank_bound_6
  have hoff : Q.cover_condition (C.pad_with_one co) (S : Set (FinitePlace F)) :=
    cone_satisfaction g C.cardinality_delta_norm_bounds Q co cell hg hdesc F C S group_convolution_form fun w hw => infimum_related_value w (h_main_bound_4 w hw)
  obtain ⟨E, _, _, _, a, b, ha, hb, hfin, hsum⟩ := hQ F hr (C.pad_with_one co) S existence_special_eigenvector S.finite_toSet hoff
  have hinf : ∀ v : InfinitePlace E,
      ∃ ι : A →ₐ[F] E⸨X⸩, local_chart_compatibility g v.1 ι (a v * 2 ^ 2 ^ (4 * g + 4) ^ 2)⁻¹ := by
    intro v
    obtain ⟨ha0, D, Ψ, hD, h_clearable_product, hCD, height_product_bound_height_invariance_and_dependence⟩ := main_approximation_existence_adic_valuation_main_theorems h_unit_submodule_prod.height_with_iff.ring_span_char hdesc group_convolution_form v.1 (a v) (ha v)
    exact (approximation_bound_conclusion h_unit_submodule_prod hg h_proportionality hΦ hAC hD h_clearable_product hCD v.1 ha0 height_product_bound_height_invariance_and_dependence).1 (infinite_place_nat_value v)
  have h_cone_map_exists : ∀ v : FinitePlace E, ∃ ι : A →ₐ[F] E⸨X⸩, local_chart_compatibility g v.1 ι ((small g : E) ^ 2 * (b v)⁻¹) := by
    intro v
    obtain ⟨ha0, D, Ψ, hD, h_clearable_product, hCD, height_product_bound_height_invariance_and_dependence⟩ := main_approximation_existence_adic_valuation_main_theorems h_unit_submodule_prod.height_with_iff.ring_span_char hdesc group_convolution_form v.1 (b v) (hb v)
    exact (approximation_bound_conclusion h_unit_submodule_prod hg h_proportionality hΦ hAC hD h_clearable_product hCD v.1 ha0 height_product_bound_height_invariance_and_dependence).2 fun x y => FinitePlace.add_le v x y
  have aeval_homogeneous_scaling_span_integrality_transcendence : small g ≠ 0 := (Nat.factorial_pos _).ne'
  have smooth_hom : (small g : E) ≠ 0 := Nat.cast_ne_zero.2 aeval_homogeneous_scaling_span_integrality_transcendence
  obtain ⟨hsupp, H_product_rule⟩ := finite_place_log_sum_formula_adic_valuation_main_theorems (E := E) aeval_homogeneous_scaling_span_integrality_transcendence
  have ha0 : ∀ v : InfinitePlace E, 0 < v (a v) := fun v => (AbsoluteValue.pos_iff _).2 (ha v).1
  have corollary_Q : ∀ v : FinitePlace E, 0 < v (b v) := fun v => (FinitePlace.pos_iff).2 (hb v).1
  have char_coeff_nonneg : ∀ v : FinitePlace E, 0 < v (small g : E) := fun v => (FinitePlace.pos_iff).2 smooth_hom
  set c : ℝ := Real.log ((2 : ℝ) ^ 2 ^ (4 * g + 4) ^ 2) + 2 * Real.log (small g) with hc
  have log_k_nonneg : ∀ v : InfinitePlace E, Real.log (v ((a v * 2 ^ 2 ^ (4 * g + 4) ^ 2)⁻¹)) =
      -(Real.log (v (a v)) + Real.log ((2 : ℝ) ^ 2 ^ (4 * g + 4) ^ 2)) := by
    intro v
    have global_presentation_existence_conjecture_trivial : v (2 : E) = 2 := by simpa using infinite_place_nat_value v 2
    rw [map_inv₀, map_mul, map_pow, global_presentation_existence_conjecture_trivial, Real.log_inv, Real.log_mul (ha0 v).ne' (by positivity)]
  have h_log_card_bound_2 : ∀ v : FinitePlace E, Real.log (v ((small g : E) ^ 2 * (b v)⁻¹)) =
      2 * Real.log (v (small g : E)) - Real.log (v (b v)) := by
    intro v
    rw [map_mul, map_pow, map_inv₀, Real.log_mul (pow_pos (char_coeff_nonneg v) 2).ne' (inv_pos.2 (corollary_Q v)).ne', Real.log_pow,
      Real.log_inv]
    push_cast
    ring
  have h_log_bound_support : (Function.support fun v : FinitePlace E => Real.log (v (b v))).Finite := by
    refine hfin.subset fun v frame_derivative_formula => ?_
    simp only [Function.mem_support, Set.mem_ofPred_eq] at frame_derivative_formula ⊢
    intro h
    exact frame_derivative_formula (by rw [h, Real.log_one])
  have h_sum_eq_zero_4 : ∑ v : InfinitePlace E, (v.mult : ℝ) = finrank ℚ E := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have infinite_place_sum : ∑ v : InfinitePlace E, v.mult * Real.log (v ((a v * 2 ^ 2 ^ (4 * g + 4) ^ 2)⁻¹)) =
      -(∑ v : InfinitePlace E, v.mult * Real.log (v (a v))) -
        finrank ℚ E * Real.log ((2 : ℝ) ^ 2 ^ (4 * g + 4) ^ 2) := by
    simp_rw [log_k_nonneg, mul_neg, mul_add, Finset.sum_neg_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, h_sum_eq_zero_4]
    ring
  have sum_finite_places : ∑ᶠ v : FinitePlace E, Real.log (v ((small g : E) ^ 2 * (b v)⁻¹)) =
      -(2 * (finrank ℚ E * Real.log (small g))) - ∑ᶠ v : FinitePlace E, Real.log (v (b v)) := by
    simp_rw [h_log_card_bound_2]
    rw [finsum_sub_distrib (hsupp.subset fun v frame_derivative_formula => right_ne_zero_of_mul frame_derivative_formula) h_log_bound_support, ← mul_finsum,
      H_product_rule]
    ring
  have hrank : (finrank ℚ E : ℝ) = finrank F E * finrank ℚ F := by
    rw [← Module.finrank_mul_finrank ℚ F E]
    push_cast
    ring
  have hc0 : 0 ≤ c := by
    have h1 : 0 ≤ Real.log ((2 : ℝ) ^ 2 ^ (4 * g + 4) ^ 2) := Real.log_nonneg (one_le_pow₀ (by norm_num))
    have h2 : 0 ≤ Real.log (small g) := Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 aeval_homogeneous_scaling_span_integrality_transcendence)
    positivity
  have hmul : (finrank ℚ F : ℝ) * c ≤ r * (2 ^ (4 * g + 4) ^ 2 + 2 * small g) :=
    mul_le_mul (by exact_mod_cast hr) (log_exponential_bound g) hc0 (Nat.cast_nonneg _)
  have hmul' := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (α := ℝ) (finrank F E))
  refine ⟨E, inferInstance, inferInstance, inferInstance, fun v => (a v * 2 ^ 2 ^ (4 * g + 4) ^ 2)⁻¹,
    fun v => (small g : E) ^ 2 * (b v)⁻¹, hinf, h_cone_map_exists, ?_, ?_⟩
  · refine (hfin.union (FinitePlace.hasFiniteMulSupport smooth_hom)).subset fun v frame_derivative_formula => ?_
    simp only [Set.mem_ofPred_eq, Set.mem_union, Function.mem_mulSupport] at frame_derivative_formula ⊢
    by_contra h
    rw [not_or, not_not, not_not] at h
    apply frame_derivative_formula
    rw [map_mul, map_pow, map_inv₀, h.1, h.2]
    norm_num
  · rw [infinite_place_sum, sum_finite_places]
    have hsum' := hsum
    nlinarith [hsum', hmul', hrank]

end bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.zeta_function_structure
