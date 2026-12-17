import Proofs.algebraic_independence_lindelof

noncomputable section

namespace bounded_height_framework.smooth_proper_integral_curve



namespace admissible_curve_pullback_valuation
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry height_bound_conjectures_2
open scoped LaurentSeries

theorem invariant_uniqueness {k K : Type} [Field k] [Field K] [Algebra k K] {g g' : ℕ}
    (h : transcendental_growth_condition k K g) (h' : transcendental_growth_condition k K g') : g = g' := by
  obtain ⟨⟨φ, hφ⟩, hh⟩ := h
  obtain ⟨-, hh'⟩ := h'
  obtain ⟨m, hm, hm'⟩ := ((hh φ hφ).2.2.and (hh' φ hφ).2.2).exists
  omega

theorem exists_admissible_extension (F E : Type) [Field F] [Field E] [Algebra F E] (C : smooth_proper_integral_curve F) :
    ∃ (C' : smooth_proper_integral_curve E) (p : C'.X ⟶ C.X), scheme_pullback_condition p := by
  let g : Spec (.of E) ⟶ Spec (.of F) := Spec.map (CommRingCat.ofHom (algebraMap F E))
  have : SmoothOfRelativeDimension 1 (pullback.snd C.hom g) :=
    (smoothOfRelativeDimension_isStableUnderBaseChange 1).of_isPullback
      (IsPullback.of_hasPullback C.hom g) C.smooth
  exact ⟨⟨pullback C.hom g, pullback.snd C.hom g⟩, pullback.fst C.hom g,
    IsPullback.of_hasPullback _ _⟩

section
variable {F E : Type} [Field F] [Field E] [Algebra F E] {C : smooth_proper_integral_curve F} {C' : smooth_proper_integral_curve E}
  {p : C'.X ⟶ C.X}

def pullback_lift_point
    (hp : IsPullback p C'.hom C.hom (Spec.map (CommRingCat.ofHom (algebraMap F E))))
    (x : C.pointed_stalk_hom) : C'.pointed_stalk_hom :=
  ⟨hp.lift (Spec.map (CommRingCat.ofHom (algebraMap F E)) ≫ x.1) (𝟙 _) (by simp [x.2]),
    hp.lift_snd _ _ _⟩

theorem pullback_morphism_compatibility (q : Spec (.of E) ⟶ C'.X) (x0 : Spec (.of F) ⟶ C.X)
    (h : q ≫ p = Spec.map (CommRingCat.ofHom (algebraMap F E)) ≫ x0) (z : Spec (.of E))
    (w : Spec (.of F)) : p (q z) = x0 w := by
  have h2 := congrArg (fun f : Spec (.of E) ⟶ C.X => f z) h
  simp only [Scheme.Hom.comp_apply] at h2
  rw [h2]
  congr 1
  exact (show Subsingleton (PrimeSpectrum F) by infer_instance).elim _ _

theorem pullback_lift_projection
    (hp : IsPullback p C'.hom C.hom (Spec.map (CommRingCat.ofHom (algebraMap F E)))) (x : C.pointed_stalk_hom) :
    p (pullback_lift_point hp x).sequence_term = x.sequence_term :=
  pullback_morphism_compatibility _ x.1 (hp.lift_fst _ _ _) _ _

end

theorem laurent_series_order_preserved {F E : Type} [Field F] [Field E] [Algebra F E] (a : F⸨X⸩) (ha : a ≠ 0) :
    (a.map (algebraMap F E)).order = a.order := by
  have hinj := (algebraMap F E).injective
  have h1 : (a.map (algebraMap F E)).coeff a.order ≠ 0 := by
    rw [HahnSeries.map_coeff]
    exact (map_ne_zero_iff _ hinj).2 (mt HahnSeries.coeff_order_eq_zero.1 ha)
  have hb : a.map (algebraMap F E) ≠ 0 := HahnSeries.ne_zero_of_coeff_ne_zero h1
  refine le_antisymm (HahnSeries.order_le_of_coeff_ne_zero h1)
    (HahnSeries.order_le_of_coeff_ne_zero ?_)
  intro h0
  apply mt HahnSeries.coeff_order_eq_zero.1 hb
  rw [HahnSeries.map_coeff, h0, map_zero]

theorem gen_surjective_from_T {F K : Type} [Field F] [Field K] [Algebra F K] (j : K →ₐ[F] F⸨X⸩)
    (c : F⸨X⸩) (hc : c ∈ valuation_adjoin_subalgebra j) : ∃ f, j f = c := by
  unfold valuation_adjoin_subalgebra at hc
  induction hc using Algebra.adjoin_induction with
  | mem c hc => obtain ⟨f, -, rfl⟩ := hc; exact ⟨f, rfl⟩
  | algebraMap r => exact ⟨algebraMap F K r, j.commutes r⟩
  | add _ _ _ _ ih1 ih2 =>
    obtain ⟨f1, rfl⟩ := ih1; obtain ⟨f2, rfl⟩ := ih2; exact ⟨f1 + f2, map_add j _ _⟩
  | mul _ _ _ _ ih1 ih2 =>
    obtain ⟨f1, rfl⟩ := ih1; obtain ⟨f2, rfl⟩ := ih2; exact ⟨f1 * f2, map_mul j _ _⟩

theorem valuation_trivial_on_base_admissible_curve_pullback_valuation {E K : Type} [Field E] [Field K] [Algebra E K] (W : ValuationSubring K)
    (hW : ∀ d : E, algebraMap E K d ∈ W) (d : E) (h : W.valuation (algebraMap E K d) < 1) :
    d = 0 := by
  by_contra hd
  have ha : algebraMap E K d ≠ 0 := (map_ne_zero _).2 hd
  have h4 : W.valuation (algebraMap E K d)⁻¹ ≤ 1 := by
    rw [← map_inv₀]; exact (W.valuation_le_one_iff _).2 (hW _)
  have h7 := map_mul W.valuation (algebraMap E K d) (algebraMap E K d)⁻¹
  rw [mul_inv_cancel₀ ha, map_one] at h7
  exact absurd (h7.trans_le (mul_le_of_le_one_right' h4)) (not_le.2 h)

theorem residue_field_compatibility_equivalence {F E K K' : Type} [Field F] [Field E] [Field K] [Field K'] [Algebra F E]
    [Algebra F K] [Algebra E K'] (i : K →+* K') (j : K →ₐ[F] LaurentSeries F)
    (j' : K' →ₐ[E] LaurentSeries E) (h1 : ∀ f, j' (i f) = (j f).map (algebraMap F E))
    (h2 : valuation_adjoin_subalgebra j' = cast_succ_2 (valuation_adjoin_subalgebra j) E) (W : ValuationSubring K')
    (hW : ∀ d : E, algebraMap E K' d ∈ W) (χ : valuation_adjoin_subalgebra j →ₐ[F] F) (χ' : valuation_adjoin_subalgebra j' →ₐ[E] E)
    (gen : ∀ f (c : valuation_adjoin_subalgebra j), j f = c.1 →
      W.valuation (i f - algebraMap E K' (algebraMap F E (χ c))) < 1) :
    (∀ f' (a : valuation_adjoin_subalgebra j'), j' f' = a.1 → W.valuation (f' - algebraMap E K' (χ' a)) < 1) ↔
      ∀ (c : valuation_adjoin_subalgebra j) (c' : valuation_adjoin_subalgebra j'), c'.1 = c.1.map (algebraMap F E) →
        χ' c' = algebraMap F E (χ c) := by
  have hle : ∀ d : E, W.valuation (algebraMap E K' d) ≤ 1 :=
    fun d => (W.valuation_le_one_iff _).2 (hW d)
  have hinj : Function.Injective j' := j'.toRingHom.injective
  constructor
  · intro hχ' c c' hcc
    obtain ⟨f, hf⟩ := gen_surjective_from_T j c.1 c.2
    have e1 := gen f c hf
    have e2 : W.valuation (i f - algebraMap E K' (χ' c')) < 1 :=
      hχ' (i f) c' (by rw [h1, hf, hcc])
    have eval_one_neg_three_sum_twelve : W.valuation (algebraMap E K' (χ' c' - algebraMap F E (χ c))) < 1 := by
      have : algebraMap E K' (χ' c' - algebraMap F E (χ c)) =
          (i f - algebraMap E K' (algebraMap F E (χ c))) - (i f - algebraMap E K' (χ' c')) := by
        rw [map_sub]; ring
      rw [this]; exact Valuation.map_sub_lt _ e1 e2
    exact sub_eq_zero.1 (valuation_trivial_on_base_admissible_curve_pullback_valuation W hW _ eval_one_neg_three_sum_twelve)
  · intro h_nilpotent_3 f' a bilinear_form_add_left_pointwise_product_bilinear_shift
    have mem : ∀ {b}, b ∈ Algebra.adjoin E ((fun z : LaurentSeries F => z.map (algebraMap F E)) ''
        (valuation_adjoin_subalgebra j : Set (LaurentSeries F))) → b ∈ valuation_adjoin_subalgebra j' :=
      fun hb => by rw [h2]; exact hb
    have key : ∀ b (hb : b ∈ Algebra.adjoin E ((fun z : LaurentSeries F =>
        z.map (algebraMap F E)) '' (valuation_adjoin_subalgebra j : Set (LaurentSeries F)))),
        ∃ f', j' f' = b ∧ W.valuation (f' - algebraMap E K' (χ' ⟨b, mem hb⟩)) < 1 := by
      intro b hb
      induction hb using Algebra.adjoin_induction with
      | mem b hb =>
        obtain ⟨c, hc, rfl⟩ := hb
        obtain ⟨f, hf⟩ := gen_surjective_from_T j c hc
        refine ⟨i f, by rw [h1, hf], ?_⟩
        rw [h_nilpotent_3 ⟨c, hc⟩ _ rfl]
        exact gen f ⟨c, hc⟩ hf
      | algebraMap r =>
        refine ⟨algebraMap E _ r, j'.commutes r, ?_⟩
        rw [show χ' ⟨_, _⟩ = r from χ'.commutes r, sub_self, map_zero]
        exact zero_lt_one
      | add exponential_size_bound product_le_exponential hb1 hb2 ih1 ih2 =>
        obtain ⟨f1, rfl, v1⟩ := ih1
        obtain ⟨f2, rfl, v2⟩ := ih2
        refine ⟨f1 + f2, map_add j' _ _, ?_⟩
        have e : ∀ h, χ' ⟨j' f1 + j' f2, h⟩ = χ' ⟨j' f1, mem hb1⟩ + χ' ⟨j' f2, mem hb2⟩ :=
          fun h => by rw [← map_add χ']; rfl
        rw [e, map_add, add_sub_add_comm]
        exact Valuation.map_add_lt _ v1 v2
      | mul exponential_size_bound product_le_exponential hb1 hb2 ih1 ih2 =>
        obtain ⟨f1, rfl, v1⟩ := ih1
        obtain ⟨f2, rfl, v2⟩ := ih2
        refine ⟨f1 * f2, map_mul j' _ _, ?_⟩
        have e : ∀ h, χ' ⟨j' f1 * j' f2, h⟩ = χ' ⟨j' f1, mem hb1⟩ * χ' ⟨j' f2, mem hb2⟩ :=
          fun h => by rw [← map_mul χ']; rfl
        rw [e, map_mul]
        have hA1 := hle (χ' ⟨j' f1, mem hb1⟩)
        generalize algebraMap E K' (χ' ⟨j' f1, mem hb1⟩) = A1 at v1 hA1 ⊢
        have hA2 := hle (χ' ⟨j' f2, mem hb2⟩)
        generalize algebraMap E K' (χ' ⟨j' f2, mem hb2⟩) = A2 at v2 hA2 ⊢
        have hf2 : W.valuation f2 ≤ 1 := by
          have : f2 = (f2 - A2) + A2 := by ring
          rw [this]; exact Valuation.map_add_le _ v2.le hA2
        have : f1 * f2 - A1 * A2 = (f1 - A1) * f2 + A1 * (f2 - A2) := by ring
        rw [this]
        refine Valuation.map_add_lt _ ?_ ?_
        · rw [map_mul]; exact (mul_le_of_le_one_right' hf2).trans_lt v1
        · rw [map_mul, mul_comm]; exact (mul_le_of_le_one_right' hA1).trans_lt v2
    have ha : a.1 ∈ Algebra.adjoin E ((fun z : LaurentSeries F => z.map (algebraMap F E)) ''
        (valuation_adjoin_subalgebra j : Set (LaurentSeries F))) := by
      have h3 : ∀ b, b ∈ valuation_adjoin_subalgebra j' → b ∈ cast_succ_2 (valuation_adjoin_subalgebra j) E :=
        fun b hb => by rw [h2] at hb; exact hb
      exact h3 _ a.2
    obtain ⟨f'', hf'', hv''⟩ := key a.1 ha
    obtain rfl := hinj (hf''.trans bilinear_form_add_left_pointwise_product_bilinear_shift.symm)
    exact hv''

end admissible_curve_pullback_valuation

theorem admissible_curve_pullback_valuation : algebraic_independence_chain_to_base_change_compatibility := by
  intro hG h_intro_103 hCF h_bound_130 F E _ _ _ _ _ C
  refine ⟨admissible_curve_pullback_valuation.exists_admissible_extension F E C, ?_⟩
  intro C' p hp
  have : PerfectField E := Algebra.IsAlgebraic.perfectField F
  obtain ⟨i, h_i_2, top_d, h_top_d⟩ := hCF F E C C' p hp
  let algebra_instance_12 : Algebra C.field C'.field := i.toAlgebra
  let h_algebra_comp : Algebra F C'.field := ((algebraMap E C'.field).comp (algebraMap F E)).toAlgebra
  have : IsScalarTower F E C'.field := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower F C.field C'.field :=
    IsScalarTower.of_algebraMap_eq fun a => (h_i_2 a).symm
  obtain ⟨h_word, -, hgen, -⟩ := hG.words' F C
  obtain ⟨-, -, h_ratio_well_def, -⟩ := hG.words' E C'
  have htop : IntermediateField.adjoin E (Set.range (algebraMap C.field C'.field)) = ⊤ := top_d
  refine ⟨admissible_curve_pullback_valuation.invariant_uniqueness h_ratio_well_def
    (hG.field_ext_valuation_10 F C.field E C'.field h_word inferInstance htop _ hgen),
    admissible_curve_pullback_valuation.pullback_lift_point hp, ?_⟩
  obtain ⟨-, eL, h_cast_ne_zero⟩ := hG.valuation_local_props E C'
  have fibre : ∀ (x : C.pointed_stalk_hom) (j : C.field →ₐ[F] LaurentSeries F), place_order_condition x j →
      ∃ j' : C'.field →ₐ[E] LaurentSeries E, (∀ f, j' (i f) = (j f).map (algebraMap F E)) ∧
        height_bound_conjectures_2.valuation_adjoin_subalgebra j' = height_bound_conjectures_2.cast_succ_2 (height_bound_conjectures_2.valuation_adjoin_subalgebra j) E ∧
        ∀ y, p y = x.sequence_term → ∀ f, f ∈ (eL y).1 ↔ 0 ≤ (j' f).order := by
    intro x j hj
    obtain ⟨j', h1, h2, h3⟩ := h_intro_103 F C.field E C'.field h_word inferInstance htop j hj.1
    refine ⟨j', h1, h2, fun y hy => h3 _ fun f => ?_⟩
    show i f ∈ (eL y).1.toSubring ↔ _
    rw [(h_cast_ne_zero y).1, (h_top_d y f).1, hy, hj.2]
  refine ⟨fun x => ?_, fun x j hj => ?_⟩
  · obtain ⟨j, hj⟩ := (hG.valuation_subring_coatom_2 F C).1 x
    obtain ⟨j', -, -, h3⟩ := fibre x j hj
    ext y
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · intro hy
      apply eL.injective
      apply Subtype.ext
      ext f
      rw [h3 y hy, h3 _ (admissible_curve_pullback_valuation.pullback_lift_projection hp x)]
    · rintro rfl
      exact admissible_curve_pullback_valuation.pullback_lift_projection hp x
  · obtain ⟨j', h1, h2, h3⟩ := fibre x j hj
    have hinj : Function.Injective j' := j'.toRingHom.injective
    refine ⟨j', ⟨?_, fun f => ?_⟩, h2, ?_⟩
    · obtain ⟨t, ht⟩ := hj.1
      refine ⟨i t, ?_⟩
      have height_of_finite_family_nonneg : j t ≠ 0 := by
        rintro h0
        rw [h0, HahnSeries.order_zero] at ht
        exact zero_ne_one ht
      rw [h1, admissible_curve_pullback_valuation.laurent_series_order_preserved _ height_of_finite_family_nonneg, ht]
    · rw [← h3 _ (admissible_curve_pullback_valuation.pullback_lift_projection hp x),
        ← (h_cast_ne_zero (admissible_curve_pullback_valuation.pullback_lift_point hp x).sequence_term).1]
      exact Iff.rfl
    · intro y χ χ' frame_derivative_formula
      have hyc := admissible_curve_pullback_valuation.pullback_lift_projection hp y
      set y' := (admissible_curve_pullback_valuation.pullback_lift_point hp y).sequence_term with hy'
      have h_homogeneous_in_set : ∀ f, integral_element_at_point y' f ↔ (eL y').1.valuation f < 1 :=
        (hG.chi_norm_sq_vanishes E C' y' (eL y').1 (h_cast_ne_zero y').1).1
      have hle : ∀ d : E, (eL y').1.valuation (algebraMap E C'.field d) ≤ 1 :=
        fun d => ((eL y').1.valuation_le_one_iff _).2 ((eL y').2 d)
      have gen : ∀ f (c : height_bound_conjectures_2.valuation_adjoin_subalgebra j), j f = c.1 →
          (eL y').1.valuation (i f - algebraMap E C'.field (algebraMap F E (χ c))) < 1 := by
        intro f c hfc
        rw [← h_homogeneous_in_set, ← h_i_2, ← map_sub, (h_top_d y' _).2, hyc]
        exact frame_derivative_formula f c hfc
      have := admissible_curve_pullback_valuation.residue_field_compatibility_equivalence i j j' h1 h2 (eL y').1 (eL y').2 χ χ' gen
      rw [← this]
      exact forall₂_congr fun f' a => imp_congr_right fun _ => h_homogeneous_in_set _


end bounded_height_framework.smooth_proper_integral_curve
