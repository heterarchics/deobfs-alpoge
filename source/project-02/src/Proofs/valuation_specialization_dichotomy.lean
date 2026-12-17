import Proofs.hypothesis_implication_chain_2

noncomputable section

open NumberField Module
open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.resolution_approximation_system.zeta_function_structure
open integral_covering_and_lifting coefficient_bundle Cone

variable {g n : ℕ}

private theorem map_coeff_composition {R R' : Type} [CommRing R] [CommRing R'] (M : extended_curve_data R g n) (ρ : R →+* R') :
    (M.map ρ).indicator_map = ρ ∘ M.indicator_map := by
  funext p
  rcases p with ⟨j, w⟩ | ⟨i, j⟩ <;> rfl

private theorem special_prime_in_positive_range (hg : 0 < g) {p : index_type_resolution_approximation_system n} (hp : p ∈ tail_index_range g n) : p ∈ full_index_range g n := by
  rcases p with ⟨j, w⟩ | ⟨i, j⟩
  · simp only [tail_index_range, full_index_range, Finset.inl_mem_disjSum, integral_covering_and_lifting.tail_index_range, integral_covering_and_lifting.full_index_range, Finset.mem_product,
      Finset.mem_Icc, Finset.mem_range] at hp ⊢
    omega
  · simp only [tail_index_range, full_index_range, Finset.inr_mem_disjSum, Finset.mem_product, Finset.mem_Icc, Finset.mem_univ,
      true_and] at hp ⊢
    omega

private theorem special_prime_exponent_positive (hg : 0 < g) {p : index_type_resolution_approximation_system n} (hp : p ∈ tail_index_range g n) : 0 < p.masked_perturbed_ratio_flat_main_constructions := by
  rcases p with ⟨j, w⟩ | ⟨i, j⟩
  · simp only [tail_index_range, Finset.inl_mem_disjSum, integral_covering_and_lifting.tail_index_range, Finset.mem_product, Finset.mem_Icc] at hp
    simp only [index_type_resolution_approximation_system.masked_perturbed_ratio_flat_main_constructions, Sum.elim_inl]
    omega
  · simp only [tail_index_range, Finset.inr_mem_disjSum, Finset.mem_product, Finset.mem_Icc, Finset.mem_univ, true_and] at hp
    simp only [index_type_resolution_approximation_system.masked_perturbed_ratio_flat_main_constructions, Sum.elim_inr]
    omega

private theorem matrix_map_preserves_support (h_alg_indep_basis : ring_span_characterization) (hML : matrix_completeness_property) (hg : 0 < g) {R R' : Type} [CommRing R]
    [CommRing R'] {M : extended_curve_data R g n} {S : Finset ℕ} (hM : M.period_matrix_structure S) (ρ : R →+* R') : (M.map ρ).period_matrix_structure S := by
  obtain ⟨-, -, -, -, -, is_unit_preserved_under_ring_map, -⟩ := h_alg_indep_basis R g M.tostep_function_structure_matrix_step_filtration_foundations hM.1.1
  obtain ⟨frame_derivative_formula, -, hn, -⟩ := is_unit_preserved_under_ring_map R' ρ
  refine ⟨⟨frame_derivative_formula, fun j w hw => ?_, hn hM.1.2.2.1, hM.1.2.2.2⟩, ((hML R g n M hg hM.2).2.2.2.2.2.2 R' ρ).1⟩
  change ρ (M.c j w) = 0
  rw [hM.1.2.1 j w hw, map_zero]

private theorem main_inequality_from_specialization (h_alg_indep_basis : ring_span_characterization) (hML : matrix_completeness_property) (hg : 0 < g) {S₀ : Finset ℕ} {Q : System}
    {co : Fin Q.N → index_type_resolution_approximation_system n} {cell : Fin Q.r → Finset ℕ} (hd : system_compatibility g n S₀ Q co cell) {F E : Type} [Field F]
    [Field E] [CharZero E] [Algebra F E] {M : extended_curve_data F g n} (hM : M.period_matrix_structure S₀) (v : AbsoluteValue E ℝ) (a : E)
    (ha : Q.weighted_homogeneous_support_condition (algebraMap F E ∘ M.indicator_map ∘ co) v a) :
    a ≠ 0 ∧ ∃ (D : extended_curve_data E g n) (Ψ : E⸨X⸩ ≃ₐ[E] E⸨X⸩), D.good_hypotheses ∧ D.sub_equiv_mapped_inductive ∧
      (M.map (algebraMap F E)).matroid_isomorphism D 1 Ψ ∧ ∀ p ∈ tail_index_range g n, v (D.indicator_map p) ≤ v a ^ p.masked_perturbed_ratio_flat_main_constructions.toNat := by
  obtain ⟨ha0, z, hz, coeff_bound_3⟩ := ha
  refine ⟨ha0, ?_⟩
  have h_one_le_max := matrix_map_preserves_support h_alg_indep_basis hML hg hM (algebraMap F E)
  have hx : algebraMap F E ∘ M.indicator_map ∘ co = (M.map (algebraMap F E)).indicator_map ∘ co := by
    rw [map_coeff_composition]
    rfl
  rw [hx] at hz
  obtain ⟨b, D, h_solution_exists, hDz⟩ := (hd.triple_from_pair E (M.map (algebraMap F E)) h_one_le_max z).1 hz
  obtain ⟨⟨-, h_clearable_product, -⟩, h_etale_chart_2, Ψ, hiso, -⟩ := h_solution_exists
  refine ⟨D, Ψ, h_etale_chart_2, h_clearable_product, hiso, fun p hp => ?_⟩
  have hpr : p ∈ Set.range co := by
    rw [hd.box.1]
    exact Finset.mem_coe.mpr (special_prime_in_positive_range hg hp)
  obtain ⟨q, rfl⟩ := hpr
  have hle := coeff_bound_3 q ((hd.box.2.2 q).2 hp)
  rw [← hDz, hd.box.2.1 q] at hle
  rw [← map_pow, ← zpow_natCast, Int.toNat_of_nonneg (special_prime_exponent_positive hg hp).le]
  exact hle

private theorem dichotomy_nonarchimedean_vs_standard (hS : main_structure_prop) (hg : 0 < g) {F E : Type} [Field F] [Field E]
    [CharZero E] [Algebra F E] {A : Subalgebra F F⸨X⸩} {χ : Fin n → A →ₐ[F] F} {M : extended_curve_data F g n}
    (hdisc : ∀ (D : extended_curve_data E g n) (Ψ : E⸨X⸩ ≃ₐ[E] E⸨X⸩) (μ : E) (v : AbsoluteValue E ℝ), D.good_hypotheses →
      (M.map (algebraMap F E)).matroid_isomorphism D 1 Ψ → μ ≠ 0 → (∀ j ∈ Set.Icc (2 * g) (4 * g),
        (∀ w : ℕ, v (μ ^ w * D.c j w) ≤ 1) ∧ ∀ i, v (μ ^ j * D.val i j) ≤ 1) →
          ∃ ι : A →ₐ[F] E⸨X⸩, approximation_property_height_bound_conjectures_3 g χ v ι μ)
    {D : extended_curve_data E g n} {Ψ : E⸨X⸩ ≃ₐ[E] E⸨X⸩} (hD : D.good_hypotheses) (h_clearable_product : D.sub_equiv_mapped_inductive)
    (h_det_eq_d : (M.map (algebraMap F E)).matroid_isomorphism D 1 Ψ) (v : AbsoluteValue E ℝ) {a : E} (ha : a ≠ 0)
    (height_product_bound_height_invariance_and_dependence : ∀ p ∈ tail_index_range g n, v (D.indicator_map p) ≤ v a ^ p.masked_perturbed_ratio_flat_main_constructions.toNat) :
    ((∀ m : ℕ, v m = m) → ∃ ι : A →ₐ[F] E⸨X⸩, approximation_property_height_bound_conjectures_3 g χ v ι (a * 2 ^ 2 ^ (4 * g + 4) ^ 2)⁻¹) ∧
      (IsNonarchimedean v → ∃ ι : A →ₐ[F] E⸨X⸩, approximation_property_height_bound_conjectures_3 g χ v ι ((small g : E) ^ 2 * a⁻¹)) := by
  obtain ⟨-, -, -, -, eval2_homogeneous_scaling_compatible_embedding_lifting, -⟩ := hS.ring_span_char E g D.tostep_function_structure_matrix_step_filtration_foundations hD.1
  obtain ⟨D', Θ, h_scaling_3, hDs, -, -, -, h_eval_compat_2, -⟩ := eval2_homogeneous_scaling_compatible_embedding_lifting (Units.mk0 a ha)⁻¹
  have h_deg : ∀ (j w : ℕ), D.c j w = a ^ w * D'.c j w := by
    intro j w
    rw [hDs.2 j w, zpow_natCast, Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val, Units.val_mk0, inv_pow,
      ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ ha), one_mul]
  have hva : 0 < v a := v.pos ha
  have valuation_bound_5 : ∀ p ∈ integral_covering_and_lifting.tail_index_range g, v (D'.c p.1 p.2) ≤ 1 := by
    intro p hp
    have h := height_product_bound_height_invariance_and_dependence (Sum.inl p) (Finset.inl_mem_disjSum.2 hp)
    change v (D.c p.1 p.2) ≤ v a ^ p.2.toNat at h
    rcases p with ⟨j, w⟩
    have hw : 1 ≤ w := (Finset.mem_Icc.1 (Finset.mem_product.1 hp).2).1
    obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ w)
    simp only [Int.toNat_natCast] at h ⊢
    rw [h_deg, map_mul, map_pow] at h
    have house_pow_le_pow_house : 0 < v a ^ m := pow_pos hva _
    nlinarith
  have complex_sign_to_zmod2 : ∀ i, ∀ j ∈ Set.Icc (2 * g) (4 * g), v (D.val i j) ≤ v a ^ j := by
    intro i j hj
    have hmem : (Sum.inr (i, j) : index_type_resolution_approximation_system n) ∈ tail_index_range g n := by
      simp only [tail_index_range, Finset.inr_mem_disjSum, Finset.mem_product, Finset.mem_Icc, Finset.mem_univ, true_and]
      exact ⟨hj.1, by have := hj.2; omega⟩
    have h := height_product_bound_height_invariance_and_dependence _ hmem
    change v (D.val i j) ≤ v a ^ ((j : ℤ)).toNat at h
    rwa [Int.toNat_natCast] at h
  have hch := hS.coeff_abs_value_bound E v g D' hg h_scaling_3 (h_eval_compat_2 h_clearable_product) valuation_bound_5
  have aeval_homogeneous_scaling_span_integrality_transcendence : (small g : E) ≠ 0 := Nat.cast_ne_zero.2 (by unfold small; exact (Nat.factorial_pos _).ne')
  refine ⟨fun frame_derivative_formula => ?_, fun frame_derivative_formula => ?_⟩
  · have hK : (2 : E) ^ 2 ^ (4 * g + 4) ^ 2 ≠ 0 := pow_ne_zero _ two_ne_zero
    have global_presentation_existence_conjecture_trivial : v (2 : E) = 2 := by simpa using frame_derivative_formula 2
    have nat_abs_bound : v ((2 : E) ^ 2 ^ (4 * g + 4) ^ 2) = (2 : ℝ) ^ 2 ^ (4 * g + 4) ^ 2 := by rw [map_pow, global_presentation_existence_conjecture_trivial]
    have hK1 : (1 : ℝ) ≤ 2 ^ 2 ^ (4 * g + 4) ^ 2 := one_le_pow₀ (by norm_num)
    refine hdisc D Ψ _ v hD h_det_eq_d (inv_ne_zero (mul_ne_zero ha hK)) fun j hj => ⟨fun w => ?_, fun i => ?_⟩
    · have hj' : j ∈ Set.Icc (2 * g) (4 * g + 1) := ⟨hj.1, by have := hj.2; omega⟩
      have hb := (hch j hj' w).1 fun m hm => by rw [frame_derivative_formula]; exact_mod_cast hm
      have heq : ((a * 2 ^ 2 ^ (4 * g + 4) ^ 2)⁻¹) ^ w * (a ^ w * D'.c j w) =
          (((2 : E) ^ 2 ^ (4 * g + 4) ^ 2) ^ w)⁻¹ * D'.c j w := by
        rw [inv_pow, mul_pow, mul_inv, ← mul_assoc, mul_comm ((a ^ w)⁻¹), mul_assoc _ ((a ^ w)⁻¹),
          inv_mul_cancel₀ (pow_ne_zero _ ha), mul_one]
      rw [h_deg, heq, map_mul, map_inv₀, map_pow, nat_abs_bound, inv_mul_le_iff₀ (by positivity), mul_one]
      exact hb
    · have h := complex_sign_to_zmod2 i j hj
      rw [map_mul, map_pow, map_inv₀, map_mul, nat_abs_bound, inv_pow, inv_mul_le_iff₀ (by positivity), mul_one, mul_pow]
      calc v (D.val i j) ≤ v a ^ j := h
        _ = v a ^ j * 1 := (mul_one _).symm
        _ ≤ v a ^ j * (2 ^ 2 ^ (4 * g + 4) ^ 2) ^ j :=
          mul_le_mul_of_nonneg_left (one_le_pow₀ hK1) (by positivity)
  · have hs1 : v (small g : E) ≤ 1 := IsNonarchimedean.apply_natCast_le_one (by simp) (by simp) frame_derivative_formula
    refine hdisc D Ψ _ v hD h_det_eq_d (mul_ne_zero (pow_ne_zero 2 aeval_homogeneous_scaling_span_integrality_transcendence) (inv_ne_zero ha)) fun j hj =>
      ⟨fun w => ?_, fun i => ?_⟩
    · have hj' : j ∈ Set.Icc (2 * g) (4 * g + 1) := ⟨hj.1, by have := hj.2; omega⟩
      have hb := (hch j hj' w).2 frame_derivative_formula
      have heq : ((small g : E) ^ 2 * a⁻¹) ^ w * (a ^ w * D'.c j w) = (small g : E) ^ (2 * w) * D'.c j w := by
        rw [mul_pow, inv_pow, ← pow_mul, mul_assoc, ← mul_assoc ((a ^ w)⁻¹), inv_mul_cancel₀ (pow_ne_zero _ ha),
          one_mul]
      rw [h_deg, heq, map_mul, map_pow, mul_comm]
      exact hb
    · have h := complex_sign_to_zmod2 i j hj
      rw [map_mul, map_pow, map_mul, map_pow, map_inv₀, mul_pow, inv_pow, mul_assoc]
      have h1 : (v a ^ j)⁻¹ * v (D.val i j) ≤ 1 := by
        rw [inv_mul_le_iff₀ (by positivity), mul_one]
        exact h
      have h2 : (v (small g : E) ^ 2) ^ j ≤ 1 := pow_le_one₀ (by positivity) (pow_le_one₀ (v.nonneg _) hs1)
      exact (mul_le_mul h2 h1 (by positivity) zero_le_one).trans_eq (one_mul 1)

private theorem infinite_place_nat_value {E : Type} [Field E] (v : InfinitePlace E) (m : ℕ) : v m = m := by
  rw [← v.norm_embedding_eq, map_natCast, Complex.norm_natCast]

private theorem finite_place_log_sum_formula_adic_valuation_main_theorems {E : Type} [Field E] [NumberField E] {m : ℕ} (hm : m ≠ 0) :
    (Function.support fun w : FinitePlace E => Real.log (w m)).Finite ∧
      ∑ᶠ w : FinitePlace E, Real.log (w m) = -(finrank ℚ E * Real.log m) := by
  have hx : (m : E) ≠ 0 := Nat.cast_ne_zero.mpr hm
  have hfin : (Function.mulSupport fun w : FinitePlace E => w m).Finite := FinitePlace.hasFiniteMulSupport hx
  have hsub : (Function.support fun w : FinitePlace E => Real.log (w m)) ⊆ hfin.toFinset := by
    intro w hw
    simp only [Set.Finite.coe_toFinset, Function.mem_mulSupport, Function.mem_support] at hw ⊢
    intro h
    apply hw
    rw [h, Real.log_one]
  refine ⟨hfin.toFinset.finite_toSet.subset hsub, ?_⟩
  rw [finsum_eq_sum_of_support_subset _ hsub, ← Real.log_prod fun w _ => (FinitePlace.pos_iff.mpr hx).ne',
    ← finprod_eq_prod_of_mulSupport_subset _ (by simp), FinitePlace.prod_eq_inv_abs_norm hx]
  have hq : (m : E) = algebraMap ℚ E (m : ℚ) := by simp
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
  intro hE hML htable cone_satisfaction upper_half_apply g n r ε B hg h_aeval_eq_zero F _ _ hr A χ S hA hχ h_main_bound_4
  obtain ⟨M, hMf, hMg, infimum_related_value, hdisc⟩ := upper_half_apply F g n A χ hg hA hχ
  obtain ⟨Q, co, cell, hdesc, hQ⟩ := h_aeval_eq_zero M.cardinality_delta_norm_bounds ⟨hMf.1.1.card, hMf.1.1.range⟩
  have existence_special_eigenvector : Q.is_cone_point (M.indicator_map ∘ co) := ((htable g n M.cardinality_delta_norm_bounds Q co cell hg hdesc F).1 M hMf).1.2 hMg
  have hoff : Q.cover_condition (M.indicator_map ∘ co) (S : Set (FinitePlace F)) :=
    cone_satisfaction g n M.cardinality_delta_norm_bounds Q co cell hg hdesc F M S hMf fun w hw => infimum_related_value w (h_main_bound_4 w hw)
  obtain ⟨E, _, _, _, a, b, ha, hb, hfin, hsum⟩ := hQ F hr (M.indicator_map ∘ co) S existence_special_eigenvector S.finite_toSet hoff
  have h_alg_indep_basis := hE.cells.height_with_iff.ring_span_char
  have hinf : ∀ v : InfinitePlace E,
      ∃ ι : A →ₐ[F] E⸨X⸩, approximation_property_height_bound_conjectures_3 g χ v.1 ι (a v * 2 ^ 2 ^ (4 * g + 4) ^ 2)⁻¹ := by
    intro v
    obtain ⟨ha0, D, Ψ, hD, h_clearable_product, h_det_eq_d, height_product_bound_height_invariance_and_dependence⟩ := main_inequality_from_specialization h_alg_indep_basis hML hg hdesc hMf v.1 (a v) (ha v)
    exact (dichotomy_nonarchimedean_vs_standard hE.cells.height_with_iff hg (hdisc E) hD h_clearable_product h_det_eq_d v.1 ha0 height_product_bound_height_invariance_and_dependence).1
      (infinite_place_nat_value v)
  have h_cone_map_exists : ∀ v : FinitePlace E, ∃ ι : A →ₐ[F] E⸨X⸩, approximation_property_height_bound_conjectures_3 g χ v.1 ι ((small g : E) ^ 2 * (b v)⁻¹) := by
    intro v
    obtain ⟨ha0, D, Ψ, hD, h_clearable_product, h_det_eq_d, height_product_bound_height_invariance_and_dependence⟩ := main_inequality_from_specialization h_alg_indep_basis hML hg hdesc hMf v.1 (b v) (hb v)
    exact (dichotomy_nonarchimedean_vs_standard hE.cells.height_with_iff hg (hdisc E) hD h_clearable_product h_det_eq_d v.1 ha0 height_product_bound_height_invariance_and_dependence).2
      fun x y => FinitePlace.add_le v x y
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
    rw [finsum_sub_distrib (hsupp.subset fun v frame_derivative_formula => right_ne_zero_of_mul frame_derivative_formula) h_log_bound_support, ← mul_finsum, H_product_rule]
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

end bounded_height_framework.height_bound_conjectures_2.resolution_approximation_system.zeta_function_structure
