import Proofs.valuation_subring_properties_2

noncomputable section
namespace bounded_height_framework.smooth_proper_integral_curve.extended_curve_data
open CategoryTheory AlgebraicGeometry Polynomial IntermediateField derivation_interpolation_data KaehlerDifferential
namespace full_equivalence_data

theorem unit_ratio_nonvanishing (r : local_ring_hom_extension_property) (Φ : geometric_setup_field_extension_valuation) (E : Type) [Field E] [CharZero E] (φ : Φ.pullback_context E) :
    adjoin E {z | ∃ f, stalk_eval_at_point φ.q f z} = ⊤ := by
  obtain ⟨χ, hχ⟩ := Φ.elim_2 (derivative_region φ.q)
  obtain ⟨t, ρ, h⟩ := (r Φ E φ χ.toaffine_cover_pair).1 hχ
  rw [eq_top_iff, ← ((r Φ E φ χ.toaffine_cover_pair).2 t ρ h).1.2]
  exact adjoin.mono _ _ _ (by rintro _ ⟨a, rfl⟩; exact ⟨_, h.2.2 a⟩)

variable {F K : Type} [Field F] [Field K] {C : smooth_proper_integral_curve F} {C' : smooth_proper_integral_curve K}
  {W : C.X → ValuationSubring C.field} {W' : C'.X → ValuationSubring C'.field} (w : valuation_subring_bundle W) {u : C.field}
include w

theorem valuation_subring_bundle.exists_finite_decomposition {c : C.X → C.field} {η : C.field} (h0 : η ≠ 0)
    (hc : ∀ z, (W z).valuation (c z) = (W z).valuation η * max 1 ((W z).valuation u)) :
    good_frame_structure_algebraic_number_theory_minkowski c ![η * u, η] ![1] 1 := fun y => by
  have n : (W y).valuation η ≠ 0 := by simpa using h0
  have pos : 0 < max 1 ((W y).valuation u) := lt_max_of_lt_left one_pos
  have c0 : c y ≠ 0 := fun h => mul_ne_zero n pos.ne' (by rw [← hc, h, map_zero])
  have e : ∀ g, (W y).valuation ((c y)⁻¹ * (η * g)) = (W y).valuation g / max 1 ((W y).valuation u) := fun g => by
    rw [inv_mul_eq_div, map_div₀, map_mul, hc, mul_div_mul_left _ _ n]
  have e1 := e 1
  rw [mul_one, map_one] at e1
  have one : regular_and_invertible y ((c y)⁻¹ * c y ^ 1 * 1) := by rw [w.stdBasis_x]; simp [c0]
  refine ⟨(c y)⁻¹, ⟨fun i => ?_, ?_⟩, fun i => by fin_cases i; exact one.2.1, 0, one⟩
  · rw [w.mem, ← ValuationSubring.valuation_le_one_iff]
    fin_cases i
    exacts [(e u).trans_le (div_le_one_of_le₀ (le_max_right _ _) zero_le),
      e1.trans_le (div_le_one_of_le₀ (le_max_left _ _) zero_le)]
  · rcases le_total ((W y).valuation u) 1 with h | h
    · exact ⟨1, (w.stdBasis_x _ _).2 (e1.trans (by rw [max_eq_left h, div_one]))⟩
    · exact ⟨0, (w.stdBasis_x _ _).2 ((e u).trans (by rw [div_eq_one_iff_eq pos.ne', max_eq_right h]))⟩

open Classical in
theorem valuation_subring_bundle.equations (l : valuation_ring_axioms_integral_scheme) (s : divisor_class_properties) (hu : F⟮u⟯ = ⊤) (h0 : u ≠ 0) (h1 : u - 1 ≠ 0) {Z : Scheme.{0}}
    [IsReduced Z] (z : Z ⟶ C.X) [IsClosedImmersion z]
    (hz : ∀ x, x ∈ Set.range z ↔ ∃ k, (W x).valuation (main_comparison u k) < 1) (y) :
    ∃ (U : C.X.affineOpens) (h : genericPoint C.X ∈ U.1) (a : Γ(C.X, U.1)), y ∈ U.1 ∧
      z.ker.ideal U = Ideal.span {a} ∧ ∀ x ∈ U.1, regular_and_invertible x ((C.X.presheaf.germ U.1 _ h a : C.X.functionField) /
        if u ∈ W x then u * (u - 1) else u⁻¹) := by
  have k : ∀ f x, reduction_candidate_def u f (W x) → f ∈ stalk_image_subring x ∧ (x ∈ Set.range z → ¬ regular_and_invertible x f) ∧
      ∀ b ∈ stalk_image_subring x, (x ∈ Set.range z → ¬ regular_and_invertible x b) → b / f ∈ stalk_image_subring x := fun f x h =>
    ⟨(w.mem _ _).2 h.1, fun m => (w.lower_tail_sup ((w.mem _ _).2 h.1)).1 (h.2.1 ((hz x).1 m)), fun b hb H =>
      (w.mem _ _).2 (h.2.2 b ((w.mem _ _).1 hb) fun m => (w.lower_tail_sup hb).2 (H ((hz x).2 m)))⟩
  by_cases h : u ∈ W y
  · obtain ⟨U, g, a, m, le, e, ha⟩ := eqn_poly l s z _ (mul_ne_zero h0 h1) ⟨_, ((l C.X).1 u).1⟩ y ((w.mem _ _).2 h)
      fun x hx => k _ x (u_times_u_minus_one_is_candidate hu (w.base x) h0 ((w.mem _ _).1 hx))
    refine ⟨U, g, a, m, e, fun x hx => ?_⟩
    rw [ha, ite_eq_left ((w.mem _ _).1 (le hx)), w.stdBasis_x, div_self (mul_ne_zero h0 h1), map_one]
  · obtain ⟨U, g, a, m, le, e, ha⟩ := eqn_poly l s z _ (inv_ne_zero h0)
      ⟨_, ((l C.X).1 u⁻¹).1.inter ((l C.X).1 (1 - u⁻¹)).2.1⟩ y
      ⟨(w.mem _ _).2 (div_by_val_lt_mem_V (not_mem_implies_inverse_valuation_lt_one h)), (w.stdBasis_x _ _).2 ((W y).valuation.map_one_sub_of_lt (not_mem_implies_inverse_valuation_lt_one h))⟩
      fun x hx => k _ x (u_inv_is_candidate_when_inverse_in_W hu (w.base x) h0 ((w.mem _ _).1 hx.1) ((w.stdBasis_x _ _).1 hx.2)).1
    refine ⟨U, g, a, m, e, fun x hx => ?_⟩
    rw [ha, w.stdBasis_x]
    split_ifs with m'
    · exact (u_inv_is_candidate_when_inverse_in_W hu (w.base x) h0 ((w.mem _ _).1 (le hx).1) ((w.stdBasis_x _ _).1 (le hx).2)).2 m'
    · rw [div_self (inv_ne_zero h0), map_one]

theorem valuation_subring_bundle.valuation_lt_one_existence (hu : F⟮u⟯ = ⊤) (n : ¬ ∃ c, algebraMap F _ c = u⁻¹) :
    ∃ x : C.pointed_stalk_hom, (W x.sequence_term).valuation u < 1 := by
  have := mt (w.const _).1 n
  push Not at this
  obtain ⟨V, v, hV⟩ := this
  have e := not_mem_implies_inverse_valuation_lt_one hV
  rw [inv_inv] at e
  obtain ⟨x, rfl⟩ := w.point V (var_selector hu v e)
  exact ⟨x, e⟩

variable (w' : valuation_subring_bundle W') (hF : ∀ (L : Type) [Field L], Subsingleton (F →+* L)) (v : evaluation_at_maximal_ideal) (r : iterative_approximation_estimates)
  (hu : F⟮u⟯ = ⊤) (h0 : u ≠ 0)
include w' hF v r hu h0

theorem valuation_subring_bundle.embed_option_sigma (σ : F →+* K) (i : C'.X ⟶ C.X)
    (g : adjoin K {z | ∃ f, stalk_eval_at_point (L := C'.field) (generic_point_to_integral_scheme C'.X ≫ i) f z} = ⊤)
    (y : Fin 3 → C'.X) (hy : ∀ k, (W (i (y k))).valuation (main_comparison u k) < 1) :
    ∃ a, stalk_eval_at_point (L := C'.field) (generic_point_to_integral_scheme C'.X ≫ i) u a ∧ K⟮a⟯ = ⊤ ∧ a ≠ 0 ∧
      ∀ k, (W' (y k)).valuation (main_comparison a k) < 1 := by
  have H : ∀ k, ∃ a, stalk_eval_at_point (L := C'.field) (generic_point_to_integral_scheme C'.X ≫ i) (main_comparison u k) a ∧ (W' (y k)).valuation a < 1 := fun k => by
    have m := (w.mem _ _).2 (div_by_val_lt_mem_V (hy k))
    obtain ⟨a, h1, h2, h3, -⟩ := (r _ _ i).2 (y k) _ m
    exact ⟨a, h1, (w'.lower_tail_sup h2).2 (mt h3.1 ((w.lower_tail_sup m).1 (hy k)))⟩
  obtain ⟨a, ha, ha'⟩ := H 0
  obtain ⟨b, hb, hb'⟩ := H 1
  obtain ⟨c, hc, hc'⟩ := H 2
  have e1 : a = b + 1 := valuation_point_uniqueness ha (by simpa [main_comparison] using eval_neg_add hb norm_one_eq_one_norm_log_bound_positivity)
  have e2 : a * c = 1 := valuation_point_uniqueness (by simpa [main_comparison, h0] using place_evaluation_multiplicative ha hc) norm_one_eq_one_norm_log_bound_positivity
  refine ⟨a, ha, ?_, left_ne_zero_of_mul_eq_one e2, fun k => ?_⟩
  · rw [eq_top_iff, ← g, adjoin_le_iff]
    rintro z ⟨f, hf⟩
    obtain ⟨p, q, n, -, e⟩ := w.derivation_quotient_rule_derivation_quotient_extension hF v hu ha ((algebraMap K _).comp σ) hf
    exact (mem_adjoin_simple_iff K z).2 ⟨p.map σ, q.map σ, by
      rw [aeval_def, aeval_def, eval₂_map, eval₂_map, eq_div_iff n, e]⟩
  · fin_cases k
    exacts [ha', by simpa [main_comparison, e1] using hb', by simpa [main_comparison, eq_inv_of_mul_eq_one_right e2] using hc']

theorem valuation_subring_bundle.pullback_uniqueness (s : affine_open_valuation_axioms) {t t' : Spec (.of K) ⟶ Spec (.of F)} {i i' : C'.X ⟶ C.X}
    (p : IsPullback i C'.hom C.hom t) (p' : IsPullback i' C'.hom C.hom t')
    (g : adjoin K {z | ∃ f, stalk_eval_at_point (L := C'.field) (generic_point_to_integral_scheme C'.X ≫ i) f z} = ⊤)
    (g' : adjoin K {z | ∃ f, stalk_eval_at_point (L := C'.field) (generic_point_to_integral_scheme C'.X ≫ i') f z} = ⊤)
    (y : Fin 3 → C'.pointed_stalk_hom) (hy : Function.Injective y)
    (σ : Fin 3 → Fin 3) (h : ∀ j, (W (i (y j).sequence_term)).valuation (main_comparison u (σ j)) < 1)
    (h' : ∀ j, (W (i' (y j).sequence_term)).valuation (main_comparison u (σ j)) < 1) : i = i' := by
  have inj : Function.Injective σ := fun j k e => hy (Subtype.ext (p.hom_ext
    (w.ext hF v s (test_elements_generate_top hu (σ j)) (w.zero_2 v (p := (y j).1 ≫ i) (h j)) (w.zero_2 v (p := (y k).1 ≫ i) (e ▸ h k)))
    (by rw [(y j).2, (y k).2])))
  obtain ⟨τ, hτ⟩ := (Finite.injective_iff_surjective.1 inj).hasRightInverse
  obtain ⟨a, h1, h2, -, h4⟩ := w.embed_option_sigma w' hF v r hu h0 (Spec.preimage t).hom i g (fun k => (y (τ k)).sequence_term)
    fun k => by simpa only [hτ k] using h (τ k)
  obtain ⟨b, ceiling_quotient_formula, degree_formula_local_embedding_approximation, unit_shift_lemma, pair_four_eq_neg_2⟩ := w.embed_option_sigma w' hF v r hu h0 (Spec.preimage t).hom i' g' (fun k => (y (τ k)).sequence_term)
    fun k => by simpa only [hτ k] using h' (τ k)
  obtain ⟨c, hc⟩ := (w'.const _).1 (ratio_def h2 degree_formula_local_embedding_approximation (w'.base _) (w'.base _) (h4 0) (pair_four_eq_neg_2 0) (h4 2) (pair_four_eq_neg_2 2))
  rw [eq_div_iff unit_shift_lemma] at hc
  have c1 : c = 1 := union_translated_tiles (u := a) (w'.base (y (τ 1)).sequence_term) (by
    rw [← hc, ← mul_sub_one, map_mul]
    exact (mul_le_of_le_one_left' ((ValuationSubring.valuation_le_one_iff _ _).2 (w'.base _ c))).trans_lt (pair_four_eq_neg_2 1))
      (by simpa [main_comparison] using h4 1)
  obtain rfl : b = a := by simpa [c1] using hc
  have : IsDominant (generic_point_to_integral_scheme C'.X) := by
    refine ⟨Dense.mono ?_ (dense_iff_closure_eq.mpr (isGenericPoint_def.1 (genericPoint_spec C'.X)))⟩
    rintro _ rfl
    exact ⟨_, Scheme.fromSpecStalk_closedPoint⟩
  have e : t = t' := by
    rw [← Spec.map_preimage t, ← Spec.map_preimage t', CommRingCat.hom_ext ((hF K).elim (Spec.preimage t).hom _)]
  exact ext_of_isDominant_of_isSeparated C.hom (by rw [p.w, p'.w, e]) _ (w.ext hF v s hu h1 ceiling_quotient_formula)

omit w' in
theorem valuation_subring_bundle.finite_set_of_pullbacks [CharZero F] (b : main_structure) (s : affine_open_valuation_axioms) (g : ∀ [CharZero K] t (i : C'.X ⟶ C.X),
    IsPullback i C'.hom C.hom t → adjoin K {z | ∃ f, stalk_eval_at_point (L := C'.field) (generic_point_to_integral_scheme C'.X ≫ i) f z} = ⊤)
    (x : C'.pointed_stalk_hom) (y : Fin 3 → C'.pointed_stalk_hom) (hy : Function.Injective y) (T : Set C.X)
    (hT : ∀ x, x ∈ T ↔ ∃ k, (W x).valuation (main_comparison u k) < 1) : {q : Spec (.of K) ⟶ C.X | ∃ i : C'.X ⟶ C.X,
      IsPullback i C'.hom C.hom (q ≫ C.hom) ∧ x.1 ≫ i = q ∧ ∀ j, i (y j).sequence_term ∈ T}.Finite := by
  refine (Set.finite_iUnion (f := fun σ : Fin 3 → Fin 3 => {q : Spec (.of K) ⟶ C.X | ∃ i : C'.X ⟶ C.X,
    IsPullback i C'.hom C.hom (q ≫ C.hom) ∧ x.1 ≫ i = q ∧ ∀ j, (W (i (y j).sequence_term)).valuation (main_comparison u (σ j)) < 1})
    fun σ => Set.Subsingleton.finite ?_).subset ?_
  · rintro _ ⟨i, p, rfl, h⟩ _ ⟨i', p', rfl, h'⟩
    let τ : F →+* K := (Spec.preimage ((x.1 ≫ i) ≫ C.hom)).hom
    have : CharZero K := charZero_of_injective_ringHom τ.injective
    obtain ⟨W', w'⟩ := existence_valuation_subring_bundle b C'
    rw [w.pullback_uniqueness w' hF v r hu h0 s p p' (g _ i p) (g _ i' p') y hy σ h h']
  · rintro q ⟨i, p, e, h⟩
    choose σ hσ using fun j => (hT _).1 (h j)
    exact Set.mem_iUnion.2 ⟨σ, i, p, e, hσ⟩

omit w' v r hF h0 in
theorem valuation_subring_bundle.upper_range_set {x₀ : C.pointed_stalk_hom} (pole : u ∉ W x₀.sequence_term) : u ≠ 0 ∧ u - 1 ≠ 0 ∧
    (∀ a, ∃ x : C.pointed_stalk_hom, (W x.sequence_term).valuation (u - algebraMap F C.field a) < 1) ∧ ∃ y : Fin 3 → C.pointed_stalk_hom,
      Function.Injective y ∧ ∀ x, x ∈ Set.range (fun j => (y j).sequence_term) ↔ ∃ k, (W x).valuation (main_comparison u k) < 1 := by
  have h0 : u ≠ 0 := fun h => pole (by rw [h]; exact zero_mem _)
  have pt : ∀ a, ∃ x : C.pointed_stalk_hom, (W x.sequence_term).valuation (u - algebraMap F C.field a) < 1 := fun a =>
    w.valuation_lt_one_existence (adjoin_shift_eq_top hu a) fun ⟨c, e⟩ => pole (by
      rw [← sub_add_cancel u (algebraMap F C.field a), ← inv_inv (u - _), ← e, ← map_inv₀, ← map_add]
      exact w.base _ _)
  have : ∀ k, ∃ x : C.pointed_stalk_hom, (W x.sequence_term).valuation (main_comparison u k) < 1 := fun k => by
    fin_cases k
    exacts [by simpa [main_comparison] using pt 0, by simpa [main_comparison] using pt 1, ⟨x₀, not_mem_implies_inverse_valuation_lt_one pole⟩]
  choose y hy using this
  exact ⟨h0, fun h => pole (by rw [sub_eq_zero.1 h]; exact one_mem _), pt, y,
    fun j k e => transforms_valuation_uniqueness (w.base _) h0 (hy j) (by rw [e]; exact hy k), fun x => exists_congr fun k =>
      ⟨by rintro rfl; exact hy k, fun e => w.inj (unique_2 (test_elements_generate_top hu k) (w.base _) (w.base _) (hy k) e)⟩⟩

omit w' v r hF in
open Classical in
theorem valuation_subring_bundle.log_of_bounded {x₀ : C.X} (pole : u ∉ W x₀) (h1 : u - 1 ≠ 0) {t c} (hc : weight_function_structure C t c) : ∃ η ≠ 0, ∀ x,
    (W x).valuation (c x / if u ∈ W x then u * (u - 1) else u⁻¹) = (W x).valuation η * max 1 ((W x).valuation u) := by
  have ht : D F C.field t ≠ 0 := fun h => pole ((w.mem _ _).1 (by
    have := ((hc.2 x₀).2 (u * c x₀)).1 (by rw [h, smul_zero]; exact zero_mem _)
    rwa [mul_div_cancel_right₀ _ (hc.2 _).1] at this))
  obtain ⟨τ, -, hτ⟩ := full_equivalence_data.expand_by_count (W := ⊤) hu (fun _ => trivial) trivial (f := t) trivial
  exact ⟨_, inv_ne_zero (mul_ne_zero (fun h => ht (by rw [hτ, h, zero_smul])) (mul_ne_zero h0 h1)),
    fun x => valuation_of_reduction_denominator hu (w.base x) h0 h1 ht hτ (hc.2 x).1 fun s => by
      rw [← w.mem, ← (hc.2 x).2, show (W x : Set C.field) = stalk_image_subring x from Set.ext fun f => (w.mem x f).symm]⟩

omit w' v r hu in
theorem valuation_subring_bundle.prod_mk_2 (l : valuation_ring_axioms_integral_scheme) (residue_field_eval : curve_over_field_axiom) (A : Algebra F F) (y : Fin 3 → C.pointed_stalk_hom) (inj : Function.Injective y)
    (hy : ∀ x, x ∈ Set.range (fun j => (y j).sequence_term) ↔ ∃ k, (W x).valuation (main_comparison u k) < 1) {η : C.field} (n : η ≠ 0)
    {a : F} (a0 : a ≠ 0) (a1 : a ≠ 1) (x : C.pointed_stalk_hom) (hx : (W x.sequence_term).valuation (u - algebraMap F C.field a) < 1) :
    ∃ (P : Pair F) (σ : P.matrix_split_data F 3) (t : _) (i : σ.C.X ⟶ C.X), P.C.genus_2 = C.genus_2 ∧ IsPullback i σ.C.hom C.hom t ∧
      i ⁻¹' Set.range (fun j => (y j).sequence_term) = σ.p ⁻¹' P.Δ ∧ nonvanishing_at_points (σ.x.1 ≫ i) ![η * u, η] ![a, 1] := by
  classical
  have D : ((Finset.univ.image fun j => (y j).sequence_term : Finset C.X) : Set C.X) = Set.range fun j => (y j).sequence_term := by
    simp
  have e : Spec.map (CommRingCat.ofHom (algebraMap F F)) = 𝟙 _ := by
    rw [(hF F).elim (algebraMap F F) (RingHom.id F), CommRingCat.ofHom_id, Spec.map_id]
  refine ⟨⟨C, x, Finset.univ.image fun j => (y j).sequence_term, fun p hp => ?_, fun hp => ?_⟩,
    ⟨C, 𝟙 _, x, y, e.symm.subst (motive := IsPullback (𝟙 _) C.hom C.hom) (IsPullback.id_horiz _), rfl, inj, D⟩,
      𝟙 _, 𝟙 _, rfl, IsPullback.id_horiz _, D.symm, by simp, η⁻¹, fun i => ?_⟩
  · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hp
    exact (prime_ideal_to_alg_closed_field (y j)).2
  · exact ((hy _).1 (D.le hp)).elim (three_transforms_not_in_unit_ball (w.base _) h0 a0 a1 hx)
  · have m := (w.mem _ _).2 (div_by_val_lt_mem_V hx)
    have e : stalk_eval_at_point x.1 u a := ((residue_field_eval F C).2.2 x u a).2 (not_not.1 (mt (((l C.X).1 _).2.2 _ m).2 ((w.lower_tail_sup m).1 hx)))
    fin_cases i
    · change stalk_eval_at_point (x.1 ≫ 𝟙 _) (η⁻¹ * (η * u)) a
      rwa [Category.comp_id, inv_mul_cancel_left₀ n]
    · change stalk_eval_at_point (x.1 ≫ 𝟙 _) (η⁻¹ * η) 1
      rw [inv_mul_cancel₀ n]
      exact norm_one_eq_one_norm_log_bound_positivity

omit w w' v r hu h0 in
theorem psi_fibre_iff [NumberField F] (b : main_structure) (S : derivation_interpolation_data.valuation_subring_axioms) (A : Algebra F F) (β : Spec (.of F) ⟶ Spec (.of ℚ))
    [IsProper β] : ∃ (Φ : geometric_setup_structure) (s : Fin 2 → Φ.X.functionField), integral_closeness_condition Φ.π Φ.log_of_bounded ∧ Φ.finite_rational_points 3 ∧
      good_frame_structure_algebraic_number_theory_minkowski Φ.log_of_bounded s ![1] 1 ∧ ∀ a : F, a ≠ 0 → a ≠ 1 → ∃ (P : Pair F) (σ : P.matrix_split_data F 3) (t : _)
        (i : σ.C.X ⟶ Φ.X), P.C.genus_2 = 0 ∧ IsPullback i σ.C.hom Φ.π t ∧ i ⁻¹' Set.range Φ.z = σ.p ⁻¹' P.Δ ∧
          nonvanishing_at_points (σ.x.1 ≫ i) s ![a, 1] := by
  have l := S.valuation_ring_impl b
  have s := S.analytic_growth_bounds_4 b
  have v := S.lift_preserves_height_bound b l
  have r := S.nonarch_ext_prop b l v
  have residue_field_eval := S.curve_over_field b l v
  obtain ⟨P, u, hP⟩ := (b.separable_polynomial_pair_statement_theorem F).2 1 monic_one (Polynomial.separable_one (R := F))
  have g_at_base := ((b.separable_polynomial_pair_statement_theorem F).1 P).1.2 ⟨u, _, hP⟩
  obtain ⟨W, w⟩ := existence_valuation_subring_bundle b P.C
  have pole := mt (w.mem _ _).2 hP.2.1
  obtain ⟨h0, h1, pt, y, inj, hy⟩ := w.upper_range_set hP.1 pole
  obtain ⟨Z, z, _, _, _, hz⟩ := w.variable_index_exponent y inj
  obtain ⟨t, c, hc, ne, ch⟩ := S.nonvanishing_deriv_chain b (S.scheme_construction b (S.scheme_field_implication b)) l F P.C
  obtain ⟨η, n, neg_log⟩ := w.log_of_bounded hP.1 h0 pole h1 hc
  have : GeometricallyConnected P.C.hom := ⟨fun _ _ _ _ _ _ h =>
    have := GeometricallyIrreducible.geometrically_irreducibleSpace _ _ _ h
    inferInstance⟩
  have hz' := hy
  rw [← hz] at hz'
  let Ψ : geometric_setup_field_extension_valuation := ⟨P.C.X, _, P.C.hom, β, _, ne, c, ch⟩
  let Φ : geometric_setup_structure := ⟨Ψ, Z, z, _, w.equations l b.sections' hP.1 h0 h1 z hz'⟩
  refine ⟨Φ, ![η * u, η], ?_, fun K _ C' x y' hy' _ => ?_, ?_, fun a a0 a1 => ?_⟩
  · exact w.composition_is_well_behaved hP.1 n neg_log
  · exact w.finite_set_of_pullbacks hF v r hP.1 h0 b s (fun t i p => unit_ratio_nonvanishing (S.local_ring_hom_ext b l v s r residue_field_eval) Ψ K ⟨C', t, i, p⟩) x y' hy' _
      hz'
  · exact w.exists_finite_decomposition n neg_log
  · obtain ⟨x, hx⟩ := pt a
    have := w.prod_mk_2 hF h0 l residue_field_eval A y inj hy n a0 a1 x hx
    rw [g_at_base, ← hz] at this
    exact this

end full_equivalence_data

theorem main_result_wrapper_modular_axioms_implications (b : main_structure) (S : derivation_interpolation_data.valuation_subring_axioms) : base_case_hypothesis_field_extension_valuation :=
  full_equivalence_data.psi_fibre_iff (fun _ _ => inferInstance) b S _ (𝟙 _)

end bounded_height_framework.smooth_proper_integral_curve.extended_curve_data
