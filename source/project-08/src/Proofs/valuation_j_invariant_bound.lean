module
public import Proofs.torsion_height_bound_3

@[expose] public section

namespace valuation_height_bounds_4.galois_torsion_height

open diophantine_approximation_height_bounds IsDedekindDomain NumberField Real Module Matrix WeierstrassCurve
open scoped MatrixGroups Classical

variable {F : Type} [Field F] [NumberField F]

theorem valuation_additive_on_product_modular_forms_eisenstein_galois {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L)) {a b : L}
    (ha : a ≠ 0) (hb : b ≠ 0) : local_deficiency w (a * b) = local_deficiency w a + local_deficiency w b := by
  unfold local_deficiency
  rw [map_mul, WithZero.log_mul (by simpa using ha) (by simpa using hb)]
  ring

theorem valuation_div_modular_forms_eisenstein_galois_2 {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L)) {a b : L}
    (ha : a ≠ 0) (hb : b ≠ 0) : local_deficiency w (a / b) = local_deficiency w a - local_deficiency w b := by
  unfold local_deficiency
  rw [map_div₀, WithZero.log_div (by simpa using ha) (by simpa using hb)]
  ring

theorem valuation_pow_modular_forms_eisenstein_galois_2 {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L)) (a : L)
    (n : ℕ) : local_deficiency w (a ^ n) = n * local_deficiency w a := by
  unfold local_deficiency
  rw [map_pow, WithZero.log_pow]
  simp

theorem valuation_le_one_implies_nonneg_valuation {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L)) {a : L}
    (ha : w.valuation L a ≤ 1) : 0 ≤ local_deficiency w a := by
  unfold local_deficiency
  rcases eq_or_ne a 0 with rfl | ha0
  · simp
  have h0 : w.valuation L a ≠ 0 := by simpa using ha0
  have := (WithZero.log_le_log h0 one_ne_zero).2 ha
  simp at this
  omega

theorem nonneg_valuation_implies_le_one {L : Type} [Field L] [NumberField L]
    (w : HeightOneSpectrum (𝓞 L)) {a : L} (ha : 0 ≤ local_deficiency w a) : w.valuation L a ≤ 1 := by
  unfold local_deficiency at ha
  rcases eq_or_ne a 0 with rfl | ha0
  · simp
  have h0 : w.valuation L a ≠ 0 := by simpa using ha0
  rw [← WithZero.log_le_log h0 one_ne_zero]
  simp
  omega

theorem valuation_of_natural_le_one_valuation_height_bounds_5 {L : Type} [Field L] [NumberField L]
    (w : HeightOneSpectrum (𝓞 L)) (n : ℕ) : w.valuation L (n : L) ≤ 1 := by
  have : (n : L) = algebraMap (𝓞 L) L (n : 𝓞 L) := by simp
  rw [this]
  exact w.valuation_le_one _

omit [NumberField F] in
theorem j_invariant_minus_1728_formula_galois_torsion_height (W : WeierstrassCurve F) (hΔ : W.Δ ≠ 0) :
    j_invariant_variant W - 1728 = W.c₆ ^ 2 / W.Δ := by
  unfold j_invariant_variant
  have := W.c_relation
  field_simp
  linear_combination -this

theorem j_times_j_minus_1728_valuation_bound (W : WeierstrassCurve F) (hΔ : W.Δ ≠ 0) (h_c_sq_bound : W.c₄ ≠ 0)
    (h_c6_eq : W.c₆ ≠ 0) (e : ℕ) (he : e = 2 ∨ e = 3) (v : HeightOneSpectrum (𝓞 F))
    (hj : 0 ≤ local_deficiency v (j_invariant_variant W)) (hd : ¬ (e : ℤ) ∣ local_deficiency v W.Δ) :
    1 ≤ local_deficiency v (j_invariant_variant W * (j_invariant_variant W - 1728)) := by
  have hj0 : j_invariant_variant W ≠ 0 := by unfold j_invariant_variant; exact div_ne_zero (pow_ne_zero _ h_c_sq_bound) hΔ
  have hj1 : j_invariant_variant W - 1728 ≠ 0 := by
    rw [j_invariant_minus_1728_formula_galois_torsion_height W hΔ]; exact div_ne_zero (pow_ne_zero _ h_c6_eq) hΔ
  have hj' : 0 ≤ local_deficiency v (j_invariant_variant W - 1728) := by
    apply valuation_le_one_implies_nonneg_valuation
    refine le_trans (Valuation.map_sub _ _ _) (max_le (nonneg_valuation_implies_le_one v hj) ?_)
    exact_mod_cast valuation_of_natural_le_one_valuation_height_bounds_5 v 1728
  rw [valuation_additive_on_product_modular_forms_eisenstein_galois v hj0 hj1]
  have e1 : local_deficiency v (j_invariant_variant W) = 3 * local_deficiency v W.c₄ - local_deficiency v W.Δ := by
    unfold j_invariant_variant; rw [valuation_div_modular_forms_eisenstein_galois_2 v (pow_ne_zero _ h_c_sq_bound) hΔ, valuation_pow_modular_forms_eisenstein_galois_2]; push_cast; ring
  have e2 : local_deficiency v (j_invariant_variant W - 1728) = 2 * local_deficiency v W.c₆ - local_deficiency v W.Δ := by
    rw [j_invariant_minus_1728_formula_galois_torsion_height W hΔ, valuation_div_modular_forms_eisenstein_galois_2 v (pow_ne_zero _ h_c6_eq) hΔ, valuation_pow_modular_forms_eisenstein_galois_2]; push_cast; ring
  rcases he with rfl | rfl
  · have : local_deficiency v (j_invariant_variant W - 1728) ≠ 0 := by
      intro h0; apply hd; rw [e2] at h0; exact ⟨local_deficiency v W.c₆, by push_cast; linarith⟩
    omega
  · have : local_deficiency v (j_invariant_variant W) ≠ 0 := by
      intro h0; apply hd; rw [e1] at h0; exact ⟨local_deficiency v W.c₄, by push_cast; linarith⟩
    omega

omit [NumberField F] in
theorem base_change_point_x_coordinate {K L : Type} [Field K] [Field L] [Algebra F K] [Algebra F L]
    (W : WeierstrassCurve F) (f : K →ₐ[F] L) (P : (W.baseChange K).toAffine.Point) (i : Fin 2) :
    (Affine.Point.map (W' := W) f P).xRep i = f (P.xRep i) := by
  cases P <;> fin_cases i <;> simp [Affine.Point.map, Affine.Point.xRep]

theorem gal_action_commutes_with_point_map (W : WeierstrassCurve F) (K : IntermediateField F (AlgebraicClosure F))
    [DecidableEq K] (σ : K ≃ₐ[F] K) (n : ℕ) (P : (W.baseChange K).toAffine.Point) :
    galois_action_on_weierstrass_points W (σ.liftNormal (AlgebraicClosure F) ^ n) (Affine.Point.map (W' := W) K.val P) =
      Affine.Point.map (W' := W) K.val
        (Affine.Point.map (W' := W) ((σ ^ n : K ≃ₐ[F] K) : K →ₐ[F] K) P) := by
  have key : ((σ.liftNormal (AlgebraicClosure F) ^ n :
      AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) :
      AlgebraicClosure F →ₐ[F] AlgebraicClosure F).comp K.val =
        K.val.comp ((σ ^ n : K ≃ₐ[F] K) : K →ₐ[F] K) := by
    induction n with
    | zero => ext x; simp
    | succ n ih =>
      ext x
      have h1 : (σ.liftNormal (AlgebraicClosure F)) (K.val x) = K.val (σ x) :=
        AlgEquiv.liftNormal_commutes σ (AlgebraicClosure F) x
      have h2 := DFunLike.congr_fun ih (σ x)
      simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom] at h2 ⊢
      rw [pow_succ, AlgEquiv.mul_apply, h1, h2, pow_succ, AlgEquiv.mul_apply]
  unfold galois_action_on_weierstrass_points
  rw [Affine.Point.map_map, Affine.Point.map_map, key]

noncomputable def weierstrass_torsion_points_set {K : Type} [Field K] [Algebra F K] (W : WeierstrassCurve F) :
    (W.baseChange K).toAffine.Point → Finset K
  | .zero => ∅
  | .some (x := x) (y := y) _ => {x, y}

theorem torsion_points_rationalize_over_galois_extension (W : WeierstrassCurve F) (p : ℕ) [Fact p.Prime]
    (e : (Fin 2 → ZMod p) →+ weierstrass_points_algebraic_closure W) (he : full_p_torsion_embedding W p e) :
    ∃ K : IntermediateField F (AlgebraicClosure F), FiniteDimensional F K ∧ IsGalois F K ∧
      (∃ ξ : K, IsPrimitiveRoot ξ 12) ∧
      ∀ [DecidableEq K] (R : weierstrass_points_algebraic_closure W), p • R = 0 →
        ∃ R' : (W.baseChange K).toAffine.Point, Affine.Point.map (W' := W) K.val R' = R := by
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (AlgebraicClosure F) 12
  let S : Set (AlgebraicClosure F) :=
    ↑(insert ζ (Finset.univ.biUnion fun v => weierstrass_torsion_points_set W (e v)))
  let K₀ := IntermediateField.adjoin F S
  have hK₀ : FiniteDimensional F K₀ :=
    IntermediateField.finiteDimensional_adjoin (fun x _ => Algebra.IsIntegral.isIntegral x)
  let K := IntermediateField.normalClosure F K₀ (AlgebraicClosure F)
  have hle : K₀ ≤ K := IntermediateField.le_normalClosure K₀
  have hS : ∀ x ∈ S, x ∈ K := fun x hx => hle (IntermediateField.subset_adjoin F S hx)
  have h_zeta_in_k : ζ ∈ K := hS ζ (by simp [S])
  refine ⟨K, inferInstance, inferInstance, ⟨⟨ζ, h_zeta_in_k⟩, ?_⟩, ?_⟩
  · exact (IsPrimitiveRoot.map_iff_of_injective (f := K.val) K.val.injective).mp hζ
  · intro _ R hR
    obtain ⟨v, rfl⟩ := he.2 R hR
    have hmem : ∀ z ∈ weierstrass_torsion_points_set W (e v), z ∈ K := fun z hz =>
      hS z (by
        simp only [S, Finset.coe_insert, Finset.coe_biUnion, Finset.coe_univ, Set.mem_univ,
          Set.iUnion_true, Set.mem_insert_iff, Set.mem_iUnion, Finset.mem_coe]
        exact Or.inr ⟨v, hz⟩)
    revert hmem
    rcases e v with _ | ⟨x, y, hxy⟩
    · intro _
      exact ⟨0, rfl⟩
    · intro hmem
      have hx : x ∈ K := hmem x (by simp [weierstrass_torsion_points_set])
      have hy : y ∈ K := hmem y (by simp [weierstrass_torsion_points_set])
      have hns : (W.baseChange K).toAffine.Nonsingular ⟨x, hx⟩ ⟨y, hy⟩ :=
        (W.toAffine.baseChange_nonsingular (f := K.val) K.val.injective
          ⟨x, hx⟩ ⟨y, hy⟩).mp hxy
      exact ⟨Affine.Point.some _ _ hns, rfl⟩

theorem finite_set_of_nonunit_valuations {L : Type} [Field L] [NumberField L] {a : L}
    (ha : a ≠ 0) :
    ∃ S : Finset (HeightOneSpectrum (𝓞 L)), ∀ w, w.valuation L a ≠ 1 → w ∈ S := by
  obtain ⟨n, d, hd, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 L) a
  have hn : n ≠ 0 := by rintro rfl; simp at ha
  have moller_character_formula : d ≠ 0 := nonZeroDivisors.ne_zero hd
  have hfin := Ideal.finite_factors (R := 𝓞 L) (I := Ideal.span {n * d})
    (by rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]; exact mul_ne_zero hn moller_character_formula)
  refine ⟨hfin.toFinset, fun w hw => hfin.mem_toFinset.2 ?_⟩
  rw [Set.mem_ofPred_eq, Ideal.dvd_span_singleton]
  by_contra hnot
  apply hw
  have h1 : n ∉ w.asIdeal := fun h => hnot (w.asIdeal.mul_mem_right d h)
  have h2 : d ∉ w.asIdeal := fun h => hnot (w.asIdeal.mul_mem_left n h)
  have e1 : w.intValuation n = 1 := le_antisymm (w.intValuation_le_one n)
    (not_lt.1 fun h => h1 ((w.intValuation_lt_one_iff_mem n).1 h))
  have e2 : w.intValuation d = 1 := le_antisymm (w.intValuation_le_one d)
    (not_lt.1 fun h => h2 ((w.intValuation_lt_one_iff_mem d).1 h))
  rw [map_div₀, HeightOneSpectrum.valuation_of_algebraMap,
    HeightOneSpectrum.valuation_of_algebraMap, e1, e2, div_one]

theorem valuation_extension_exponent {L : Type} [Field L] [NumberField L] [Algebra F L]
    (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 L))
    (hw : w.asIdeal.LiesOver v.asIdeal) :
    ∃ n : ℕ, 0 < n ∧ ∀ x : F, w.valuation L (algebraMap F L x) = v.valuation F x ^ n :=
  have := hw
  ⟨v.asIdeal.ramificationIdx' w.asIdeal,
    Nat.pos_of_ne_zero
      (Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver w.asIdeal v.ne_bot),
    fun x => (HeightOneSpectrum.valuation_liesOver L v w x).symm⟩

theorem valuation_sum_lower_bound_galois_torsion_height {L : Type} [Field L] [NumberField L] [Algebra F L]
    (v : HeightOneSpectrum (𝓞 F)) (x : F) (hx : 1 ≤ local_deficiency v x)
    (S : Finset (HeightOneSpectrum (𝓞 L)))
    (hS : ∀ w, w.asIdeal.LiesOver v.asIdeal → w ∈ S) :
    (finrank F L : ℝ) * log (Ideal.absNorm v.asIdeal) ≤ ∑ w ∈ S,
      (if w.asIdeal.LiesOver v.asIdeal then (local_deficiency w (algebraMap F L x) : ℝ) *
        log (Ideal.absNorm w.asIdeal) else 0) := by
  have log_place_lower_bound : 0 ≤ log (Ideal.absNorm v.asIdeal : ℝ) := Real.log_natCast_nonneg _
  have log_height_bound : ∀ w : HeightOneSpectrum (𝓞 L), w.asIdeal.LiesOver v.asIdeal →
      ((w.asIdeal.ramificationIdx (𝓞 F) * w.asIdeal.inertiaDeg (𝓞 F) : ℕ) : ℝ) *
        log (Ideal.absNorm v.asIdeal) ≤
      (local_deficiency w (algebraMap F L x) : ℝ) * log (Ideal.absNorm w.asIdeal) := by
    intro w hw
    have add_order_eq_n : local_deficiency w (algebraMap F L x) =
        (w.asIdeal.ramificationIdx (𝓞 F) : ℤ) * local_deficiency v x := by
      unfold local_deficiency
      rw [← HeightOneSpectrum.valuation_liesOver L v w x, WithZero.log_pow,
        Ideal.ramificationIdx'_eq_ramificationIdx v.asIdeal w.asIdeal v.ne_bot, nsmul_eq_mul]
      ring
    have hnorm : (Ideal.absNorm w.asIdeal : ℝ) =
        (Ideal.absNorm v.asIdeal : ℝ) ^ w.asIdeal.inertiaDeg (𝓞 F) := by
      rw [← Ideal.absNorm_pow_inertiaDeg v.asIdeal w.asIdeal]
      push_cast
      rfl
    rw [add_order_eq_n, hnorm, Real.log_pow]
    push_cast
    have h1 : (1 : ℝ) ≤ local_deficiency v x := by exact_mod_cast hx
    have he : (0 : ℝ) ≤ w.asIdeal.ramificationIdx (𝓞 F) := by positivity
    have hf : (0 : ℝ) ≤ w.asIdeal.inertiaDeg (𝓞 F) := by positivity
    nlinarith [mul_nonneg (mul_nonneg (mul_nonneg he hf) log_place_lower_bound) (sub_nonneg.2 h1)]
  have hsum : ∑ w ∈ S.filter (fun w => w.asIdeal.LiesOver v.asIdeal),
      w.asIdeal.ramificationIdx (𝓞 F) * w.asIdeal.inertiaDeg (𝓞 F) = finrank F L := by
    rw [IsFractionRing.finrank_eq (𝓞 F) F (𝓞 L) L,
      ← Ideal.sum_ramification_inertia_eq_finrank v.asIdeal (𝓞 L)]
    refine Finset.sum_bij (fun w hw => (⟨w.asIdeal, w.isPrime, (Finset.mem_filter.mp hw).2⟩ :
      v.asIdeal.primesOver (𝓞 L))) (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
    · intro a _ b _ h
      exact HeightOneSpectrum.ext (congrArg Subtype.val h)
    · intro q _
      have hq : q.1.LiesOver v.asIdeal := q.2.2
      have zero_character_bounded_denominator : q.1 ≠ ⊥ := by
        intro h0
        apply v.ne_bot
        rw [hq.over, h0]
        exact Ideal.comap_bot_of_injective _ (FaithfulSMul.algebraMap_injective _ _)
      let w : HeightOneSpectrum (𝓞 L) := ⟨q.1, q.2.1, zero_character_bounded_denominator⟩
      exact ⟨w, Finset.mem_filter.mpr ⟨hS w hq, hq⟩, rfl⟩
  calc (finrank F L : ℝ) * log (Ideal.absNorm v.asIdeal)
      = ∑ w ∈ S, (if w.asIdeal.LiesOver v.asIdeal then
          ((w.asIdeal.ramificationIdx (𝓞 F) * w.asIdeal.inertiaDeg (𝓞 F) : ℕ) : ℝ) *
            log (Ideal.absNorm v.asIdeal) else 0) := by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, ← Finset.sum_mul, ← hsum]
        push_cast
        rfl
    _ ≤ _ := by
        refine Finset.sum_le_sum fun w _ => ?_
        split_ifs with hw
        · exact log_height_bound w hw
        · exact le_rfl

def tower_two_pow (k : ℕ) : ℕ := 2 ^ 2 ^ k

theorem tower_two_pow_ge_five (k : ℕ) (hk : 2 ≤ k) : 5 ≤ tower_two_pow k :=
  calc 5 ≤ 2 ^ 2 ^ 2 := by norm_num
    _ ≤ 2 ^ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) hk)

theorem security_parameter_equals_tower_two_pow_160_galois_torsion_height : security_parameter_bound = tower_two_pow 160 := rfl

theorem specific_constant_ge_five : 5 ≤ security_parameter_bound :=
  (tower_two_pow_ge_five 160 (by norm_num)).trans security_parameter_equals_tower_two_pow_160_galois_torsion_height.ge

theorem torsion_height_bound_galois_torsion_height (h_equivariant_perm : p_torsion_product_number_field_valuation_height_bounds_5_3) (h_min_bound_2 : torsion_point_height_bound_valuation_height_bounds_5_3)
    (hIn : galois_conjugation_torsion) (W : WeierstrassCurve F) (p e : ℕ) (s : Finset (weierstrass_points_algebraic_closure W))
    (hΔ : W.Δ ≠ 0) (h_c_sq_bound : W.c₄ ≠ 0) (h_c6_eq : W.c₆ ≠ 0) (hp : p.Prime)
    (hpT : security_parameter_bound ≤ p)
    (he : e = 2 ∨ e = 3) (hs : ∀ T ∈ s, addOrderOf T = p)
    (has_deriv_at_smul_single : ∀ τ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F,
      (∀ R : weierstrass_points_algebraic_closure W, p • R = 0 → (galois_action_on_weierstrass_points W (τ ^ e) R).xRep = R.xRep) →
      (∃ R : weierstrass_points_algebraic_closure W, p • R = 0 ∧ (galois_action_on_weierstrass_points W τ R).xRep ≠ R.xRep) →
        ∃ T ∈ s, galois_action_on_weierstrass_points W τ T ∈ AddSubgroup.zmultiples T) :
    ht (j_invariant_variant W) ≤ log p ^ 3 ∨
      restricted_prime_sum_height W p e ≤ s.card * (ht (j_invariant_variant W) / 5000 + log p ^ 3) := by
  have : Fact p.Prime := ⟨hp⟩
  have p_ge_five : 5 ≤ p := le_trans specific_constant_ge_five hpT
  by_cases h_j_bound_2 : ht (j_invariant_variant W) ≤ log p ^ 3
  · exact Or.inl h_j_bound_2
  right
  obtain ⟨e0, he0, -⟩ := h_equivariant_perm F W p hΔ (by omega)
  obtain ⟨K, h_finite_dim_2, group_morphism_k, ⟨ξ, hξ⟩, h_forall_index⟩ := torsion_points_rationalize_over_galois_extension W p e0 he0
  let _ : DecidableEq K := fun a b => Classical.propDecidable (a = b)
  have hdesc : ∀ R : weierstrass_points_algebraic_closure W, p • R = 0 → ∃ R' : (W.baseChange K).toAffine.Point,
      Affine.Point.map (W' := W) K.val R' = R := fun R hR => h_forall_index R hR
  let _ : NumberField K :=
    { to_charZero := inferInstance, to_finiteDimensional := Module.Finite.trans F K }
  have hinj : Function.Injective (Affine.Point.map (W' := W) K.val) :=
    Affine.Point.map_injective K.val
  obtain ⟨S0, hS0⟩ : ∃ S0 : (W.baseChange K).toAffine.Point, addOrderOf S0 = p := by
    have boolean_component_weight : (Pi.single 0 1 : Fin 2 → ZMod p) ≠ 0 := by
      intro h; have := congr_fun h 0; simp at this
    have hT : p • e0 (Pi.single 0 1) = 0 := by
      rw [← map_nsmul]
      have : p • (Pi.single 0 1 : Fin 2 → ZMod p) = 0 := by ext i; simp
      rw [this, map_zero]
    obtain ⟨S0, hS0⟩ := hdesc _ hT
    refine ⟨S0, ?_⟩
    rw [← addOrderOf_injective _ hinj S0, hS0]
    exact addOrderOf_eq_prime hT fun h => boolean_component_weight (he0.1 (h.trans (map_zero e0).symm))
  have hd' : ∀ T : weierstrass_points_algebraic_closure W, ∃ T' : (W.baseChange K).toAffine.Point,
      p • T = 0 → Affine.Point.map (W' := W) K.val T' = T := fun T => by
    by_cases h : p • T = 0
    · obtain ⟨T', hT'⟩ := hdesc T h; exact ⟨T', fun _ => hT'⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose desc h_local_bound_4 using hd'
  have homogeneous_submodule_as_span : ∀ T ∈ s, p • T = 0 := fun T hT => by
    rw [← hs T hT]; exact addOrderOf_nsmul_eq_zero T
  set x : F := j_invariant_variant W * (j_invariant_variant W - 1728) with hx
  set a : HeightOneSpectrum (𝓞 K) → ℝ := fun w =>
    (local_deficiency w (algebraMap F K x) : ℝ) * log (Ideal.absNorm w.asIdeal) with ha
  obtain ⟨nonunit_valuations, h_finite_subset⟩ := finite_set_of_nonunit_valuations (L := K)
    (a := algebraMap F K W.Δ) (by simpa using hΔ)
  set S : weierstrass_points_algebraic_closure W → Finset (HeightOneSpectrum (𝓞 K)) :=
    fun T => nonunit_valuations.filter (specialization_data_valuation_height_bounds_5 W p (desc T)) with hS
  have hbound : ∀ T ∈ s,
      (∑ w ∈ S T, a w) / finrank ℚ K ≤ ht (j_invariant_variant W) / 5000 + log p ^ 3 := by
    intro T hT
    have h1 : addOrderOf (desc T) = p := by
      rw [← addOrderOf_injective _ hinj, h_local_bound_4 T (homogeneous_submodule_as_span T hT), hs T hT]
    rcases h_min_bound_2 F K W p (desc T) (S T) ξ hΔ hp hpT hξ h1
      (fun w hw => (Finset.mem_filter.1 hw).2) with h | h
    · exact absurd h h_j_bound_2
    · exact h
  have forall_number_field : ∀ {L : Type} [Field L] [NumberField L] [Algebra F L]
      (w : HeightOneSpectrum (𝓞 L)),
      w.valuation L (algebraMap F L (j_invariant_variant W)) ≤ 1 → 0 ≤ local_deficiency w (algebraMap F L x) := by
    intro L _ _ _ w hw
    apply valuation_le_one_implies_nonneg_valuation
    rw [hx, map_mul, map_mul]
    refine mul_le_one' hw ?_
    rw [map_sub, map_ofNat]
    refine le_trans (Valuation.map_sub _ _ _) (max_le hw ?_)
    exact_mod_cast valuation_of_natural_le_one_valuation_height_bounds_5 w 1728
  have ha0 : ∀ T, ∀ w ∈ S T, 0 ≤ a w := by
    intro T w hw
    have h_intro_b := (Finset.mem_filter.1 hw).2
    exact mul_nonneg (by exact_mod_cast forall_number_field w h_intro_b.2.1) (Real.log_natCast_nonneg _)
  set V : Set (HeightOneSpectrum (𝓞 F)) := {v | v.valuation F (6 * p : F) = 1 ∧
    0 ≤ local_deficiency v (j_invariant_variant W) ∧ ¬ (e : ℤ) ∣ local_deficiency v W.Δ} with hV
  obtain ⟨canonical_lift, trans_basis_struct⟩ := finite_set_of_nonunit_valuations (a := W.Δ) hΔ
  have finite_dim : V.Finite := by
    refine (canonical_lift.finite_toSet).subset fun v boolean_component_weight => trans_basis_struct v fun h1 => boolean_component_weight.2.2 ?_
    unfold local_deficiency; rw [h1]; simp
  have h_weight_component : ∀ v ∈ V, ∀ w : HeightOneSpectrum (𝓞 K), w.asIdeal.LiesOver v.asIdeal →
      ∃ T ∈ s, specialization_data_valuation_height_bounds_5 W p (desc T) w := by
    intro v boolean_component_weight w hw
    obtain ⟨n, hn, complex_sign_to_zmod2⟩ := valuation_extension_exponent v w hw
    obtain ⟨σ, h_cov_result, homogeneous_component_preserved_under_move, house_pow_le_pow_house⟩ :=
      hIn F K W p e S0 v w hΔ hp p_ge_five he hS0 hw boolean_component_weight.1 boolean_component_weight.2.1 boolean_component_weight.2.2
    set τ := σ.liftNormal (AlgebraicClosure F)
    have hA : ∀ R : weierstrass_points_algebraic_closure W, p • R = 0 → (galois_action_on_weierstrass_points W (τ ^ e) R).xRep = R.xRep := by
      intro R hR
      obtain ⟨R', hR'⟩ := hdesc R hR
      have p_annihilates : p • R' = 0 := hinj (by rw [map_nsmul, hR', hR, map_zero])
      rw [← hR', gal_action_commutes_with_point_map W K σ e R']
      funext i
      rw [base_change_point_x_coordinate (f := K.val)
          (P := Affine.Point.map (W' := W) ((σ ^ e : K ≃ₐ[F] K) : K →ₐ[F] K) R'),
        base_change_point_x_coordinate (f := K.val) (P := R'), house_pow_le_pow_house R' p_annihilates]
    have hB' : ∃ R : weierstrass_points_algebraic_closure W, p • R = 0 ∧ (galois_action_on_weierstrass_points W τ R).xRep ≠ R.xRep := by
      refine ⟨Affine.Point.map (W' := W) K.val S0, ?_, ?_⟩
      · rw [← map_nsmul, ← hS0, addOrderOf_nsmul_eq_zero, map_zero]
      · have h1 := gal_action_commutes_with_point_map W K σ 1 S0
        rw [pow_one, pow_one] at h1
        rw [h1]
        intro hcontra
        apply homogeneous_component_preserved_under_move
        funext i
        have := congr_fun hcontra i
        rw [base_change_point_x_coordinate (f := K.val) (P := Affine.Point.map (W' := W) (σ : K →ₐ[F] K) S0),
          base_change_point_x_coordinate (f := K.val) (P := S0)] at this
        exact K.val.injective this
    obtain ⟨T, hT, reindexed_eq_t⟩ := has_deriv_at_smul_single τ hA hB'
    refine ⟨T, hT, ?_, ?_, σ, h_cov_result, ?_, S0, ?_, homogeneous_component_preserved_under_move⟩
    · have := complex_sign_to_zmod2 (6 * p : F)
      rw [boolean_component_weight.1, one_pow, map_mul, map_ofNat, map_natCast] at this
      exact this
    · have := complex_sign_to_zmod2 (W.c₄ ^ 3 / W.Δ)
      rw [this]
      exact pow_le_one' (nonneg_valuation_implies_le_one v boolean_component_weight.2.1) n
    · obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 reindexed_eq_t
      refine AddSubgroup.mem_zmultiples_iff.2 ⟨k, hinj ?_⟩
      have h1 := gal_action_commutes_with_point_map W K σ 1 (desc T)
      rw [pow_one, pow_one, h_local_bound_4 T (homogeneous_submodule_as_span T hT)] at h1
      rw [map_zsmul, h_local_bound_4 T (homogeneous_submodule_as_span T hT), hk, h1]
    · rw [← hS0]; exact addOrderOf_nsmul_eq_zero S0
  set define_val_composition := finite_dim.toFinset with hVs
  have reduce_polynomial_identity_to_S : ∀ v ∈ define_val_composition, (finrank F K : ℝ) * log (Ideal.absNorm v.asIdeal) ≤
      ∑ w ∈ nonunit_valuations, (if w.asIdeal.LiesOver v.asIdeal then
        ∑ T ∈ s, (if specialization_data_valuation_height_bounds_5 W p (desc T) w then a w else 0) else 0) := by
    intro v hvs
    have boolean_component_weight : v ∈ V := finite_dim.mem_toFinset.1 hvs
    have hW : ∀ w : HeightOneSpectrum (𝓞 K), w.asIdeal.LiesOver v.asIdeal → w ∈ nonunit_valuations := by
      intro w hw
      apply h_finite_subset
      obtain ⟨n, hn, complex_sign_to_zmod2⟩ := valuation_extension_exponent v w hw
      rw [complex_sign_to_zmod2]
      intro h1
      have kernel_nonzero : v.valuation F W.Δ ≠ 1 := by
        intro h; apply boolean_component_weight.2.2; unfold local_deficiency; rw [h]; simp
      have h_measure_bound : v.valuation F W.Δ ≠ 0 := by simpa using hΔ
      apply kernel_nonzero
      have := congrArg WithZero.log h1
      rw [WithZero.log_pow, WithZero.log_one, nsmul_eq_mul] at this
      have h2 : WithZero.log (v.valuation F W.Δ) = 0 := by
        rcases mul_eq_zero.1 this with h | h
        · exact absurd (by exact_mod_cast h) hn.ne'
        · exact h
      rw [← WithZero.exp_log h_measure_bound, h2, WithZero.exp_zero]
    refine le_trans (valuation_sum_lower_bound_galois_torsion_height v x
      (j_times_j_minus_1728_valuation_bound W hΔ h_c_sq_bound h_c6_eq e he v boolean_component_weight.2.1 boolean_component_weight.2.2) nonunit_valuations hW) ?_
    refine Finset.sum_le_sum fun w _ => ?_
    split_ifs with hw
    · obtain ⟨T, hT, last_component_2⟩ := h_weight_component v boolean_component_weight w hw
      have h_w_mem_t : w ∈ S T := Finset.mem_filter.2 ⟨hW w hw, last_component_2⟩
      have hle : (if specialization_data_valuation_height_bounds_5 W p (desc T) w then a w else 0) ≤
          ∑ T' ∈ s, (if specialization_data_valuation_height_bounds_5 W p (desc T') w then a w else 0) :=
        Finset.single_le_sum (f := fun T' => if specialization_data_valuation_height_bounds_5 W p (desc T') w then a w else 0)
          (fun T' _ => by
            split_ifs with h'
            · exact ha0 T' w (Finset.mem_filter.2 ⟨hW w hw, h'⟩)
            · exact le_rfl) hT
      simpa [last_component_2] using hle
    · exact le_rfl
  set B : HeightOneSpectrum (𝓞 K) → ℝ :=
    fun w => ∑ T ∈ s, (if specialization_data_valuation_height_bounds_5 W p (desc T) w then a w else 0) with hB
  have hB0 : ∀ w, 0 ≤ B w := fun w => Finset.sum_nonneg fun T _ => by
    split_ifs with h'
    · exact mul_nonneg (by exact_mod_cast forall_number_field w h'.2.1) (Real.log_natCast_nonneg _)
    · exact le_rfl
  have hsum : (finrank F K : ℝ) * ∑ v ∈ define_val_composition, log (Ideal.absNorm v.asIdeal) ≤
      ∑ T ∈ s, ∑ w ∈ S T, a w := by
    rw [Finset.mul_sum]
    calc ∑ v ∈ define_val_composition, (finrank F K : ℝ) * log (Ideal.absNorm v.asIdeal)
        ≤ ∑ v ∈ define_val_composition, ∑ w ∈ nonunit_valuations, (if w.asIdeal.LiesOver v.asIdeal then B w else 0) :=
          Finset.sum_le_sum reduce_polynomial_identity_to_S
      _ = ∑ w ∈ nonunit_valuations, ∑ v ∈ define_val_composition, (if w.asIdeal.LiesOver v.asIdeal then B w else 0) :=
          Finset.sum_comm
      _ ≤ ∑ w ∈ nonunit_valuations, B w := by
          refine Finset.sum_le_sum fun w _ => ?_
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
          have hcard : (define_val_composition.filter fun v => w.asIdeal.LiesOver v.asIdeal).card ≤ 1 := by
            refine Finset.card_le_one.2 fun v1 h1 v2 h2 => ?_
            have e1 := (Finset.mem_filter.1 h1).2.over
            have e2 := (Finset.mem_filter.1 h2).2.over
            exact HeightOneSpectrum.ext (e1.trans e2.symm)
          calc ((define_val_composition.filter fun v => w.asIdeal.LiesOver v.asIdeal).card : ℝ) * B w ≤ 1 * B w :=
                mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (hB0 w)
            _ = B w := one_mul _
      _ = ∑ T ∈ s, ∑ w ∈ nonunit_valuations, (if specialization_data_valuation_height_bounds_5 W p (desc T) w then a w else 0) :=
          Finset.sum_comm
      _ = ∑ T ∈ s, ∑ w ∈ S T, a w := by
          refine Finset.sum_congr rfl fun T _ => ?_
          rw [hS, Finset.sum_filter]
  have total_coeff_degree : (finrank ℚ K : ℝ) = finrank ℚ F * finrank F K := by
    exact_mod_cast (Module.finrank_mul_finrank ℚ F K).symm
  have hF : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have exp_upper_bound : (0 : ℝ) < finrank F K := by exact_mod_cast Module.finrank_pos
  have hell : restricted_prime_sum_height W p e =
      (∑ v ∈ define_val_composition, log (Ideal.absNorm v.asIdeal)) / finrank ℚ F := by
    unfold restricted_prime_sum_height
    congr 1
    exact finsum_mem_eq_finite_toFinset_sum _ finite_dim
  rw [hell]
  calc (∑ v ∈ define_val_composition, log (Ideal.absNorm v.asIdeal)) / finrank ℚ F
      = ((finrank F K : ℝ) * ∑ v ∈ define_val_composition, log (Ideal.absNorm v.asIdeal)) / finrank ℚ K := by
        rw [total_coeff_degree]; field_simp
    _ ≤ (∑ T ∈ s, ∑ w ∈ S T, a w) / finrank ℚ K :=
        div_le_div_of_nonneg_right hsum (by positivity)
    _ = ∑ T ∈ s, (∑ w ∈ S T, a w) / finrank ℚ K := by rw [Finset.sum_div]
    _ ≤ ∑ T ∈ s, (ht (j_invariant_variant W) / 5000 + log p ^ 3) := Finset.sum_le_sum hbound
    _ = s.card * (ht (j_invariant_variant W) / 5000 + log p ^ 3) := by rw [Finset.sum_const, nsmul_eq_mul]

end valuation_height_bounds_4.galois_torsion_height
