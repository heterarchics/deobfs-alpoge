module
public import Proofs.torsion_modular_construction
public import Mathlib.NumberTheory.RamificationInertia.Valuation
public import Mathlib.NumberTheory.Height.NumberField

@[expose] public section

namespace valuation_height_bounds_4.valuation_and_height_theory

open valuation_height_bounds_4 diophantine_approximation_height_bounds IsDedekindDomain NumberField Real Module
open scoped Classical


section ramification_filtration

variable {F : Type} [Field F] [NumberField F]

theorem height_one_valuation_nonzero (w : HeightOneSpectrum (𝓞 F)) {z : F} (hz : z ≠ 0) :
    w.valuation F z ≠ 0 :=
  (Valuation.ne_zero_iff _).mpr hz

theorem valuation_neg_iff_gt_one_valuation_height_bounds_5 (w : HeightOneSpectrum (𝓞 F)) (z : F) :
    local_deficiency w z < 0 ↔ 1 < w.valuation F z := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp [local_deficiency]
  · have h0 := height_one_valuation_nonzero w hz
    rw [local_deficiency, neg_lt_zero, WithZero.lt_log_iff_exp_lt h0, WithZero.exp_zero]

theorem valuation_pos_iff_lt_one_valuation_and_height_theory (w : HeightOneSpectrum (𝓞 F)) {z : F} (hz : z ≠ 0) :
    0 < local_deficiency w z ↔ w.valuation F z < 1 := by
  have h0 := height_one_valuation_nonzero w hz
  rw [local_deficiency, neg_pos, WithZero.log_lt_iff_lt_exp h0, WithZero.exp_zero]

theorem order_mul_additive_valuation_height_bounds_5 (w : HeightOneSpectrum (𝓞 F)) {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    local_deficiency w (a * b) = local_deficiency w a + local_deficiency w b := by
  simp only [local_deficiency, map_mul]
  rw [WithZero.log_mul (height_one_valuation_nonzero w ha) (height_one_valuation_nonzero w hb)]
  ring

theorem valuation_of_natural_le_one_valuation_height_bounds_5 (w : HeightOneSpectrum (𝓞 F)) (n : ℕ) :
    w.valuation F (n : F) ≤ 1 := by
  have : (n : F) = algebraMap (𝓞 F) F (n : 𝓞 F) := (map_natCast _ n).symm
  rw [this, HeightOneSpectrum.valuation_of_algebraMap]
  exact w.intValuation_le_one _

theorem order_nat_cast_nonneg (w : HeightOneSpectrum (𝓞 F)) (n : ℕ) :
    0 ≤ local_deficiency w (n : F) := by
  rcases eq_or_ne (w.valuation F (n : F)) 0 with h | h
  · simp [local_deficiency, h]
  · rw [local_deficiency, neg_nonneg, WithZero.log_le_iff_le_exp h, WithZero.exp_zero]
    exact valuation_of_natural_le_one_valuation_height_bounds_5 w n

theorem height_one_spectrum_extension {L : Type} [Field L] [NumberField L] [Algebra F L]
    (w : HeightOneSpectrum (𝓞 F)) : ∃ (P : HeightOneSpectrum (𝓞 L)) (e : ℕ), 0 < e ∧
      ∀ z : F, P.valuation L (algebraMap F L z) = w.valuation F z ^ e ∧
        local_deficiency P (algebraMap F L z) = e * local_deficiency w z := by
  have hmax : w.asIdeal.IsMaximal := w.isMaximal
  obtain ⟨Q, h_witness_exists_2, hQ⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L) w.asIdeal
  have hQb : Q ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot w.ne_bot Q
  let P : HeightOneSpectrum (𝓞 L) := ⟨Q, h_witness_exists_2.isPrime, hQb⟩
  have : P.asIdeal.LiesOver w.asIdeal := hQ
  refine ⟨P, w.asIdeal.ramificationIdx' P.asIdeal,
    Nat.pos_of_ne_zero (Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver P.asIdeal
      w.ne_bot), fun z => ?_⟩
  have boolean_component_weight := HeightOneSpectrum.valuation_liesOver L w P z
  refine ⟨boolean_component_weight.symm, ?_⟩
  rw [local_deficiency, ← boolean_component_weight, WithZero.log_pow, nsmul_eq_mul, local_deficiency]
  ring

end ramification_filtration


theorem finite_place_embedding_norm {F : Type} [Field F] [NumberField F]
    (w : HeightOneSpectrum (𝓞 F)) {z : F} (hz : z ≠ 0) :
    ‖FinitePlace.embedding w z‖ = (Ideal.absNorm w.asIdeal : ℝ) ^ (-local_deficiency w z) := by
  have boolean_component_weight : w.valuation F z ≠ 0 := by simpa using hz
  rw [FinitePlace.norm_embedding', WithZeroMulInt.toNNReal_neg_apply _ boolean_component_weight,
    WithZero.toAdd_unzero_eq_log boolean_component_weight]
  simp [local_deficiency]

theorem finite_place_log_formula_valuation_and_height_theory {F : Type} [Field F] [NumberField F]
    (w : HeightOneSpectrum (𝓞 F)) {z : F} (hz : z ≠ 0) :
    log (FinitePlace.mk w z) = -(local_deficiency w z : ℝ) * log (Ideal.absNorm w.asIdeal) := by
  rw [FinitePlace.mk_apply, finite_place_embedding_norm w hz, Real.log_zpow]
  push_cast
  ring

theorem abs_norm_gt_one_valuation_and_height_theory {F : Type} [Field F] [NumberField F]
    (w : HeightOneSpectrum (𝓞 F)) :
    (1 : ℝ) < Ideal.absNorm w.asIdeal := by
  exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm w

theorem valuation_log_zero_modular_forms_eisenstein_galois {F : Type} [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F)) :
    local_deficiency w (0 : F) = 0 := by
  simp [local_deficiency]

theorem valuation_support_finite_valuation_and_height_theory {F : Type} [Field F] [NumberField F] (z : F) :
    (Function.support fun w : HeightOneSpectrum (𝓞 F) => local_deficiency w z).Finite := by
  by_cases hz : z = 0
  · subst hz
    simp [valuation_log_zero_modular_forms_eisenstein_galois]
  · have h : (Function.mulSupport fun v : FinitePlace F => v z).Finite :=
      FinitePlace.hasFiniteMulSupport hz
    refine (h.preimage
      (FinitePlace.equivHeightOneSpectrum (K := F)).symm.injective.injOn).subset ?_
    intro w hw
    simp only [Function.mem_support, ne_eq] at hw
    simp only [Set.mem_preimage, Function.mem_mulSupport, ne_eq]
    change ¬ FinitePlace.mk w z = 1
    rw [FinitePlace.mk_apply, finite_place_embedding_norm w hz]
    have h1 := abs_norm_gt_one_valuation_and_height_theory w
    rw [zpow_eq_one_iff_right₀ (by positivity) h1.ne']
    simpa using hw

theorem product_formula_infinite_places_valuation_and_height_theory {F : Type} [Field F] [NumberField F] {z : F} (hz : z ≠ 0) :
    ∑ v : InfinitePlace F, (v.mult : ℝ) * log (v z) =
      ∑ᶠ w : HeightOneSpectrum (𝓞 F), (local_deficiency w z : ℝ) * log (Ideal.absNorm w.asIdeal) := by
  have hinf : ∑ v : InfinitePlace F, (v.mult : ℝ) * log (v z) =
      log (∏ v : InfinitePlace F, v z ^ v.mult) := by
    rw [Real.log_prod]
    · simp [Real.log_pow]
    · intro v _
      exact pow_ne_zero _ (ne_of_gt (InfinitePlace.pos_iff.mpr hz))
  have hfin : ∑ᶠ w : FinitePlace F, log (w z) = log (∏ᶠ w : FinitePlace F, w z) :=
    (Real.log_finprod (fun w => FinitePlace.pos_iff.mpr hz)).symm
  have hcomp : ∑ᶠ w : HeightOneSpectrum (𝓞 F), (local_deficiency w z : ℝ) * log (Ideal.absNorm w.asIdeal) =
      -∑ᶠ w : HeightOneSpectrum (𝓞 F), log (FinitePlace.mk w z) := by
    rw [← finsum_neg_distrib]
    refine finsum_congr fun w => ?_
    rw [finite_place_log_formula_valuation_and_height_theory w hz]
    ring
  have heq : ∑ᶠ w : HeightOneSpectrum (𝓞 F), log (FinitePlace.mk w z) =
      ∑ᶠ w : FinitePlace F, log (w z) :=
    finsum_comp_equiv (FinitePlace.equivHeightOneSpectrum (K := F)).symm
      (f := fun v : FinitePlace F => log (v z))
  rw [hcomp, heq, hfin, hinf]
  have hpf := prod_abs_eq_one hz
  have hA : 0 < ∏ v : InfinitePlace F, v z ^ v.mult :=
    Finset.prod_pos fun v _ => pow_pos (InfinitePlace.pos_iff.mpr hz) _
  have hB : ∏ᶠ w : FinitePlace F, w z = (∏ v : InfinitePlace F, v z ^ v.mult)⁻¹ :=
    eq_inv_of_mul_eq_one_right hpf
  rw [hB, Real.log_inv, neg_neg]

open Height in
theorem log_height_one_decomposition_valuation_and_height_theory {F : Type} [Field F] [NumberField F] (z : F) :
    logHeight₁ z = ∑ v : InfinitePlace F, (v.mult : ℝ) * log⁺ (v z) +
      ∑ᶠ w : HeightOneSpectrum (𝓞 F), ((max 0 (-local_deficiency w z) : ℤ) : ℝ) *
        log (Ideal.absNorm w.asIdeal) := by
  rw [NumberField.logHeight₁_eq]
  congr 1
  rw [← finsum_comp_equiv (FinitePlace.equivHeightOneSpectrum (K := F)).symm]
  refine finsum_congr fun w => ?_
  change log⁺ (FinitePlace.mk w z) = _
  by_cases hz : z = 0
  · subst hz
    simp [valuation_log_zero_modular_forms_eisenstein_galois]
  · rw [FinitePlace.mk_apply, finite_place_embedding_norm w hz]
    simp only [Real.posLog_def, Pi.sup_apply, Pi.zero_apply]
    rw [Real.log_zpow]
    have h1 := abs_norm_gt_one_valuation_and_height_theory w
    push_cast
    rw [max_mul_of_nonneg _ _ (Real.log_nonneg h1.le), zero_mul]

theorem sum_multiplicities_eq_degree_valuation_and_height_theory {F : Type} [Field F] [NumberField F] :
    ∑ v : InfinitePlace F, (v.mult : ℝ) = finrank ℚ F := by
  exact_mod_cast InfinitePlace.sum_mult_eq


section Lift

variable {F : Type} [Field F] (W : WeierstrassCurve F)

theorem base_change_commutes_with_point_map {K K' : Type} [Field K] [Algebra F K] [Field K']
    [Algebra F K']
    (f : K →ₐ[F] K') (p : ℕ) (P : (W.baseChange K).toAffine.Point) :
    f (division_polynomial_product (W.baseChange K) p P) =
      division_polynomial_product (W.baseChange K') p (WeierstrassCurve.Affine.Point.map (W' := W) f P) := by
  have hW : (W.baseChange K).map (f : K →+* K') = W.baseChange K' :=
    WeierstrassCurve.map_baseChange W f
  have hb₂ : (W.baseChange K').b₂ = f (W.baseChange K).b₂ := by
    rw [← hW, WeierstrassCurve.map_b₂]; rfl
  have h_4 : (W.baseChange K').b₄ = f (W.baseChange K).b₄ := by
    rw [← hW, WeierstrassCurve.map_b₄]; rfl
  have coefficients_integral : (W.baseChange K').b₆ = f (W.baseChange K).b₆ := by
    rw [← hW, WeierstrassCurve.map_b₆]; rfl
  have hΔ : (W.baseChange K').Δ = f (W.baseChange K).Δ := by
    rw [← hW, WeierstrassCurve.map_Δ]; rfl
  have hx : ∀ k : ℕ, ((k • WeierstrassCurve.Affine.Point.map (W' := W) f P).xRep 0) =
      f ((k • P).xRep 0) := by
    intro k
    rw [← map_nsmul]
    generalize k • P = Q
    cases Q with
    | zero => exact (map_one f).symm
    | some x y h => rfl
  unfold division_polynomial_product
  rw [map_div₀, map_pow, map_pow, map_prod, hΔ]
  congr 2
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [hx k]
  simp only [weierstrass_cubic_polynomial, hb₂, h_4, coefficients_integral, map_add, map_mul, map_pow, map_ofNat]

theorem j_invariant_formula_diophantine_approximation_and_torsion {K : Type} [Field K] [Algebra F K] :
    j_invariant_variant (W.baseChange K) = algebraMap F K (j_invariant_variant W) := by
  simp [j_invariant_variant, WeierstrassCurve.baseChange, WeierstrassCurve.map_c₄, WeierstrassCurve.map_Δ]

theorem base_change_discriminant_valuation_and_height_theory {K : Type} [Field K] [Algebra F K] :
    (W.baseChange K).Δ = algebraMap F K W.Δ := by
  simp [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ]

end Lift

theorem valuation_bound_on_torsion {F : Type} [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ)
    (T : Fin 2 → weierstrass_points_algebraic_closure W) (x y : F) (hΔ : W.Δ ≠ 0) (hp : p.Prime) (h3 : 3 ≤ p)
    (hT : ∀ i, addOrderOf (T i) = p) (hxy : x_y_from_torsion_pair W p T x y) (hloc : global_torsion_height_bound_valuation_height_bounds_5_3)
    (goal : Prop)
    (k : ∀ (L : Type) [Field L] [NumberField L] [Algebra F L] (r : Fin 2 → L), (∀ i, r i ≠ 0) →
      algebraMap F L x = r 0 + r 1 → algebraMap F L y = r 0 * r 1 →
      (∀ (P : HeightOneSpectrum (𝓞 L)) (i : Fin 2),
        (0 ≤ local_deficiency P (algebraMap F L (j_invariant_variant W)) → local_deficiency P (r i) ≤ 12 * (p - 1) * local_deficiency P (6 : L)) ∧
        (local_deficiency P (algebraMap F L (j_invariant_variant W)) < 0 →
          local_deficiency P (r i) ≤ (p - 1) * local_deficiency P (algebraMap F L (j_invariant_variant W)) ∨
          p * local_deficiency P (r i) = -(p - 1) * local_deficiency P (algebraMap F L (j_invariant_variant W)))) → goal) : goal := by
  have kernel_nonzero : ∀ i, T i ≠ 0 := fun i h => by
    have h1 := hT i
    rw [h, addOrderOf_zero] at h1
    exact hp.one_lt.ne h1
  have hc : ∀ i, ∃ (a b : AlgebraicClosure F)
      (h : (W.baseChange (AlgebraicClosure F)).toAffine.Nonsingular a b),
      T i = WeierstrassCurve.Affine.Point.some a b h := by
    intro i
    cases hTi : T i with
    | zero => exact absurd hTi (kernel_nonzero i)
    | some a b h => exact ⟨a, b, h, rfl⟩
  choose a b hns hTi using hc
  let S : Set (AlgebraicClosure F) := Set.range a ∪ Set.range b
  let E := IntermediateField.adjoin F S
  have : FiniteDimensional F E :=
    IntermediateField.finiteDimensional_adjoin fun z _ => Algebra.IsIntegral.isIntegral z
  have : NumberField E := NumberField.of_module_finite F E
  let f : E →ₐ[F] AlgebraicClosure F := E.val
  have ha : ∀ i, a i ∈ E := fun i => IntermediateField.subset_adjoin F S (Or.inl ⟨i, rfl⟩)
  have hb : ∀ i, b i ∈ E := fun i => IntermediateField.subset_adjoin F S (Or.inr ⟨i, rfl⟩)
  have h_n_le_s : ∀ i, (W.baseChange E).toAffine.Nonsingular ⟨a i, ha i⟩ ⟨b i, hb i⟩ := fun i =>
    (WeierstrassCurve.Affine.baseChange_nonsingular (W := W) (f := f) f.injective
      ⟨a i, ha i⟩ ⟨b i, hb i⟩).mp (hns i)
  let T' : Fin 2 → (W.baseChange E).toAffine.Point := fun i =>
    WeierstrassCurve.Affine.Point.some _ _ (h_n_le_s i)
  have is_unit_preserved_under_ring_map : ∀ i, WeierstrassCurve.Affine.Point.map (W' := W) f (T' i) = T i := by
    intro i
    rw [hTi i]
    rfl
  have add_order_eq_n : ∀ i, addOrderOf (T' i) = p := by
    intro i
    rw [← hT i, ← is_unit_preserved_under_ring_map i, addOrderOf_injective _ (WeierstrassCurve.Affine.Point.map_injective f)]
  have total_degree_bound_2 : (W.baseChange E).Δ ≠ 0 := by
    rw [base_change_discriminant_valuation_and_height_theory]
    exact (map_ne_zero _).mpr hΔ
  let r : Fin 2 → E := fun i => division_polynomial_product (W.baseChange E) p (T' i)
  have hr : ∀ i, f (r i) = division_polynomial_product _ p (T i) := by
    intro i
    rw [← is_unit_preserved_under_ring_map i]
    exact base_change_commutes_with_point_map W f p (T' i)
  have hfl_result := fun i => hloc E (W.baseChange E) p (T' i) total_degree_bound_2 hp h3 (by convert add_order_eq_n i)
  refine k E r (fun i => (hfl_result i).1) ?_ ?_ ?_
  · apply f.injective
    change f _ = f _
    rw [f.commutes, hxy.1, map_add, hr, hr]
  · apply f.injective
    change f _ = f _
    rw [f.commutes, hxy.2, map_mul, hr, hr]
  · intro P i
    have h := (hfl_result i).2 P
    rw [j_invariant_formula_diophantine_approximation_and_torsion] at h
    exact h


end valuation_height_bounds_4.valuation_and_height_theory
