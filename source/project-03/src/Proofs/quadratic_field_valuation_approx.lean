module

public import Proofs.hensel_embedding_extension

@[expose] public section

noncomputable section

namespace valuation_height_bounds_3.quadratic_field_height_bounds

open NumberField Module Polynomial IntermediateField
open valuation_height_bounds_3.heights_valuations_kahler valuation_height_bounds_3.collinear_cospherical_decomposition

variable {F : Type} [Field F]

private lemma valuation_of_nonzero_is_one {E : Type} [Field E] [Algebra F E]
    {O : ValuationSubring E} (hO : ∀ c : F, algebraMap F E c ∈ O) {c : F} (hc : c ≠ 0) :
    O.valuation (algebraMap F E c) = 1 := by
  have h1 := (O.valuation_le_one_iff _).2 (hO c)
  have h2 := (O.valuation_le_one_iff _).2 (hO c⁻¹)
  have h3 : O.valuation (algebraMap F E c) * O.valuation (algebraMap F E c⁻¹) = 1 := by
    rw [← map_mul, ← map_mul, mul_inv_cancel₀ hc, map_one, map_one]
  refine le_antisymm h1 ?_
  calc 1 = O.valuation (algebraMap F E c) * O.valuation (algebraMap F E c⁻¹) := h3.symm
    _ ≤ O.valuation (algebraMap F E c) * 1 := by gcongr
    _ = O.valuation (algebraMap F E c) := mul_one _

private lemma approximation_uniqueness_approximation_smooth_points {E : Type} [Field E] [Algebra F E]
    {O : ValuationSubring E} (hO : ∀ c : F, algebraMap F E c ∈ O) {x : E} {a b : F}
    (ha : O.valuation (x - algebraMap F E a) < 1) (hb : O.valuation (x - algebraMap F E b) < 1) :
    a = b := by
  by_contra hab
  have h : O.valuation (algebraMap F E (a - b)) < 1 := by
    rw [map_sub, show algebraMap F E a - algebraMap F E b =
      (x - algebraMap F E b) - (x - algebraMap F E a) by ring]
    exact (O.valuation.map_sub _ _).trans_lt (max_lt hb ha)
  exact h.ne (valuation_of_nonzero_is_one hO (sub_ne_zero.2 hab))

private lemma algebra_map_laurent_series_eq_constant (c : F) :
    algebraMap F (LaurentSeries F) c = ((PowerSeries.C c : PowerSeries F) : LaurentSeries F) := by
  change HahnSeries.ofPowerSeries ℤ F (algebraMap F (PowerSeries F) c) = _
  rw [PowerSeries.algebraMap_eq]

private lemma rational_points_and_valuation_approximation [CharZero F] {K E : Type} [Field K] [Algebra F K] [Field E]
    [Algebra F E] [Algebra K E] [IsScalarTower F K E] (hsmooth : hensel_lift_power_series_collinear_cospherical_decomposition)
    (hlift : embedding_extension_property_quadratic_field_height_bounds) (h_valuation_cont : valuation_continuity_property) {G : F[X][X]} {t y : K}
    (hG : entropy_axioms_full G t y) {b : ℕ} (p : Fin b → F × F) {r : E} (hr : K⟮r⟯ = ⊤)
    (norm_inv_two_real_le_one : r ^ 2 =
      algebraMap K E (∏ i, (t - algebraMap F K (p i).1) * (y - algebraMap F K (p i).2)))
    {z : F × F} (hz : G.evalEval z.1 z.2 = 0) (hz' : G.derivative.evalEval z.1 z.2 ≠ 0) {q : F}
    (hq : q ≠ 0) (h_witness_80 : ∏ i, (z.1 - (p i).1) * (z.2 - (p i).2) = q ^ 2) :
    (∀ x : E, IsAlgebraic F x → ∃ c : F, algebraMap F E c = x) ∧
      ∃ O ∈ morphism_group F E, O.valuation (algebraMap K E t - algebraMap F E z.1) < 1 ∧
        O.valuation (algebraMap K E y - algebraMap F E z.2) < 1 := by
  obtain ⟨φ, s, hs, cont_diff_at_two, hφt⟩ := hsmooth F K G t y z.1 z.2 hG hz hz'
  let P : PowerSeries F := ∏ i, (PowerSeries.C z.1 + PowerSeries.X - PowerSeries.C (p i).1) *
    (s - PowerSeries.C (p i).2)
  have h_phi_exists : φ (∏ i, (t - algebraMap F K (p i).1) * (y - algebraMap F K (p i).2)) =
      (P : LaurentSeries F) := by
    simp only [P, map_prod, map_mul, map_sub, AlgHom.commutes, hφt, cont_diff_at_two,
      algebra_map_laurent_series_eq_constant]
  have hP : PowerSeries.constantCoeff P = q ^ 2 := by
    simp [P, map_prod, hs, h_witness_80]
  obtain ⟨ψ, hψ⟩ := hlift F K E φ _ r P q hr norm_inv_two_real_le_one h_phi_exists hP hq
  obtain ⟨hconst, O, h_intro_param_3, hO⟩ := h_valuation_cont F E ψ
  refine ⟨hconst, O, h_intro_param_3, ?_, ?_⟩
  · have h := hO (algebraMap K E t) _ (by rw [hψ, hφt])
    rwa [map_add, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X, add_zero] at h
  · simpa [hs] using hO (algebraMap K E y) s (by rw [hψ, cont_diff_at_two])

private lemma eval_product_formula_quadratic_field_height_bounds {K : Type} [Field K] [Algebra F K] {b : ℕ} (p : Fin b → F × F)
    (t y : K) :
    eval_poly_at_pair (C (∏ i, (X - C (p i).1)) * (∏ i, (X - C (p i).2)).map C) t y =
      ∏ i, (t - algebraMap F K (p i).1) * (y - algebraMap F K (p i).2) := by
  have hC : (aeval t : F[X] →ₐ[F] K).toRingHom.comp C = algebraMap F K := by
    ext; simp
  rw [eval_poly_at_pair, eval₂_mul, eval₂_C, eval₂_map, hC, Finset.prod_mul_distrib]
  simp [eval₂_finsetProd, map_prod]

private lemma product_polynomial_has_n_roots {b : ℕ} (p : Fin b → F × F) :
    bounded_bivariate_polynomial (C (∏ i, (X - C (p i).1)) * (∏ i, (X - C (p i).2)).map C) b := by
  refine ⟨?_, fun i => ?_⟩
  · refine natDegree_C_mul_le _ _ |>.trans ?_
    rw [natDegree_map_eq_of_injective C_injective]
    refine natDegree_prod_le _ _ |>.trans ?_
    simp
  · rw [coeff_C_mul, coeff_map]
    refine natDegree_mul_C_le _ _ |>.trans ?_
    refine natDegree_prod_le _ _ |>.trans ?_
    simp

private lemma encard_bound_for_nonsingular_points {n d U : ℕ} (hsmooth : hensel_lift_power_series_collinear_cospherical_decomposition) (hlift : embedding_extension_property_quadratic_field_height_bounds)
    (h_valuation_cont : valuation_continuity_property) (h_deformation : span_and_transcendence_from_special_pair_quadratic_field_height_bounds_3) (gen_bound : main_prop_quadratic_field_height_bounds)
    (h_subadditive : transcendence_degree_cubic_bound) (h_roots_2 : encard_bound_for_number_field_extension (4 * (4 * n + 1) ^ 3) d U)
    [NumberField F] (hd : finrank ℚ F = d) {K E : Type} [Field K] [Algebra F K] [Field E]
    [Algebra F E] [Algebra K E] [IsScalarTower F K E] {G : F[X][X]} {t y : K} (hG : entropy_axioms_full G t y)
    (hirr : Irreducible G) (h2 : 2 ≤ G.natDegree) (hn : bounded_bivariate_polynomial G n)
    {p : Fin (4 * n + 1) → F × F} (hp : distinct_fiber_points G p) {r : E} (hr : K⟮r⟯ = ⊤)
    (norm_inv_two_real_le_one : r ^ 2 =
      algebraMap K E (∏ i, (t - algebraMap F K (p i).1) * (y - algebraMap F K (p i).2))) :
    {z : F × F | G.evalEval z.1 z.2 = 0 ∧ G.derivative.evalEval z.1 z.2 ≠ 0 ∧
        ∃ q : F, q ≠ 0 ∧ ∏ i, (z.1 - (p i).1) * (z.2 - (p i).2) = q ^ 2}.encard ≤ U := by
  set S := {z : F × F | G.evalEval z.1 z.2 = 0 ∧ G.derivative.evalEval z.1 z.2 ≠ 0 ∧
    ∃ q : F, q ≠ 0 ∧ ∏ i, (z.1 - (p i).1) * (z.2 - (p i).2) = q ^ 2}
  rcases S.eq_empty_or_nonempty with hS | ⟨z₀, hz₀⟩
  · simp [hS]
  have key : ∀ z ∈ S, (∀ x : E, IsAlgebraic F x → ∃ c : F, algebraMap F E c = x) ∧
      ∃ O ∈ morphism_group F E, O.valuation (algebraMap K E t - algebraMap F E z.1) < 1 ∧
        O.valuation (algebraMap K E y - algebraMap F E z.2) < 1 := by
    rintro z ⟨hz, hz', q, hq, h_witness_80⟩
    exact rational_points_and_valuation_approximation hsmooth hlift h_valuation_cont hG p hr norm_inv_two_real_le_one hz hz' hq h_witness_80
  obtain ⟨pred_trace, homogeneous_submodule_as_span⟩ := h_deformation F K E G t y _ r n hG hn.1 hr norm_inv_two_real_le_one
  have h_separation_3 : transcendental_extension_with_trivial_residues_heights_valuations_kahler F E :=
    ⟨⟨_, pred_trace, Module.finite_def.2 (homogeneous_submodule_as_span ▸ Submodule.fg_span (Set.finite_range _))⟩,
      (key z₀ hz₀).1⟩
  have independent_on_Z := gen_bound n F K E G t y r p hG hirr h2 hn.1 hp h_separation_3 hr norm_inv_two_real_le_one
  have hle : genus_2 F E ≤ 4 * (4 * n + 1) ^ 3 :=
    h_subadditive (4 * n + 1) F K E G _ t y r hG
      ⟨hn.1.trans (by omega), fun i => (hn.2 i).trans (by omega)⟩ (product_polynomial_has_n_roots p) hr
      (by rw [eval_product_formula_quadratic_field_height_bounds]; exact norm_inv_two_real_le_one)
  choose! O h_intro_param_3 h_nonvanish_2 h_pair_4 using fun z hz => (key z hz).2
  refine (Set.encard_le_encard_of_injOn (fun z hz => h_intro_param_3 z hz) fun z hz w hw h => ?_).trans
    (h_roots_2 F hd E h_separation_3 independent_on_Z hle)
  have hw1 : (O z).valuation (algebraMap K E t - algebraMap F E w.1) < 1 := h ▸ h_nonvanish_2 w hw
  have exists_lift_with_decomposition : (O z).valuation (algebraMap K E y - algebraMap F E w.2) < 1 := h ▸ h_pair_4 w hw
  exact Prod.ext (approximation_uniqueness_approximation_smooth_points (h_intro_param_3 z hz).1 (h_nonvanish_2 z hz) hw1)
    (approximation_uniqueness_approximation_smooth_points (h_intro_param_3 z hz).1 (h_pair_4 z hz) exists_lift_with_decomposition)

theorem main_theorem_quadratic_field_height_bounds_2 : main_implication_chain_quadratic_field_height_bounds_3 := by
  intro height_bounds_all hsmooth hlift h_valuation_cont h_deformation gen_bound h_subadditive n d U h_roots_2 F _ _ G p hd hirr h2 hn hp
  obtain ⟨K, _, _, t, y, hG⟩ := height_bounds_all F G hirr (by omega)
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap K (AlgebraicClosure K)
    (∏ i, (t - algebraMap F K (p i).1) * (y - algebraMap F K (p i).2))) two_pos
  have : IsScalarTower F K K⟮r⟯ := IsScalarTower.of_algebraMap_eq fun x =>
    Subtype.ext (IsScalarTower.algebraMap_apply F K (AlgebraicClosure K) x)
  have hgen : K⟮AdjoinSimple.gen K r⟯ = ⊤ :=
    lift_injective _ (by rw [lift_adjoin_simple, lift_top, AdjoinSimple.coe_gen])
  exact encard_bound_for_nonsingular_points hsmooth hlift h_valuation_cont h_deformation gen_bound h_subadditive h_roots_2 hd hG hirr h2 hn hp
    hgen (Subtype.ext (by simpa using hr))

end valuation_height_bounds_3.quadratic_field_height_bounds
