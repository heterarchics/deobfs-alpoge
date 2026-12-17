import Proofs.valuation_ring_adjoin_2

noncomputable section
namespace bounded_height_framework.smooth_proper_integral_curve.extended_curve_data.full_equivalence_data
open CategoryTheory Limits AlgebraicGeometry Polynomial IntermediateField derivation_interpolation_data TopologicalSpace

theorem approximation_valuation_subrings_valuation_pullback_construction {F K : Type} [Field F] [Field K] [Algebra F K] {u : K} {W : ValuationSubring K}
    (hu : F⟮u⟯ = ⊤) (o : Over F W) (S : Set (ValuationSubring K)) (hS : S.Finite) :
    (∀ V ∈ S, Over F V ∧ ¬ W ≤ V) → ∃ m > 0, ∃ g : K, (∀ V, Over F V → V.valuation g ≤ max 1 (V.valuation u) ^ m) ∧
      W.valuation g = max 1 (W.valuation u) ^ m ∧ ∀ V ∈ S, V.valuation g < max 1 (V.valuation u) ^ m := by
  induction S, hS using Set.Finite.induction_on with
  | empty =>
    intro _
    rcases le_total (W.valuation u) 1 with h | h
    · exact ⟨1, one_pos, 1, fun V _ => by simp, by simp [max_eq_left h], by simp⟩
    · exact ⟨1, one_pos, u, fun V _ => by simp, by simp [max_eq_right h], by simp⟩
  | @insert V₀ S _ _ ih =>
    intro H
    obtain ⟨m, hm, g, h1, h2, h3⟩ := ih fun V hV => H V (.inr hV)
    obtain ⟨m', -, g', ceiling_quotient_formula, degree_formula_local_embedding_approximation, unit_shift_lemma⟩ := not_le_implies_separating_element_general hu o (H V₀ (.inl rfl)).1 (H V₀ (.inl rfl)).2
    have pos : ∀ (V : ValuationSubring K) n, 0 < max 1 (V.valuation u) ^ n := fun V n =>
      pow_pos (lt_max_of_lt_left one_pos) n
    refine ⟨m + m', by omega, g * g', fun V v => ?_, ?_, fun V hV => ?_⟩ <;> rw [map_mul, pow_add]
    · exact mul_le_mul' (h1 V v) (ceiling_quotient_formula V v)
    · rw [h2, degree_formula_local_embedding_approximation]
    · have v := (H V hV).1
      rcases hV with rfl | hV
      · exact (mul_le_mul' (h1 V v) le_rfl).trans_lt (mul_lt_mul_of_pos_left ((ceiling_quotient_formula V v).lt_of_ne unit_shift_lemma) (pos _ _))
      · exact (mul_le_mul' le_rfl (ceiling_quotient_formula V v)).trans_lt (mul_lt_mul_of_pos_right (h3 V hV) (pos _ _))

section
variable {X : Scheme.{0}} [IsIntegral X] {L : Type} [Field L] {p : Spec (.of L) ⟶ X} {f g : X.functionField} {a b : L}

theorem eval_neg_add (h : stalk_eval_at_point p f a) (h' : stalk_eval_at_point p g b) : stalk_eval_at_point p (f + g) (a + b) := by
  obtain ⟨s, rfl, rfl⟩ := h
  obtain ⟨t, rfl, rfl⟩ := h'
  exact ⟨s + t, map_add _ _ _, map_add _ _ _⟩

theorem place_evaluation_multiplicative (h : stalk_eval_at_point p f a) (h' : stalk_eval_at_point p g b) : stalk_eval_at_point p (f * g) (a * b) := by
  obtain ⟨s, rfl, rfl⟩ := h
  obtain ⟨t, rfl, rfl⟩ := h'
  exact ⟨s * t, map_mul _ _ _, map_mul _ _ _⟩

theorem norm_one_eq_one_norm_log_bound_positivity : stalk_eval_at_point p 1 1 := ⟨1, map_one _, map_one _⟩

theorem valuation_point_uniqueness (h : stalk_eval_at_point p f a) (h' : stalk_eval_at_point p f b) : a = b := by
  obtain ⟨s, rfl, rfl⟩ := h
  obtain ⟨t, e, rfl⟩ := h'
  rw [IsFractionRing.injective _ _ e]

theorem scaled_element_in_ring (h : stalk_eval_at_point p f a) : f ∈ stalk_image_subring (derivative_region p) := h.imp fun _ e => e.1

theorem stalk_image_subring_reduction_compatibility (h : f ∈ stalk_image_subring (derivative_region p)) : ∃ a, stalk_eval_at_point p f a := h.elim fun s e => ⟨_, s, e, rfl⟩

theorem exists_nonzero_coefficient_reduction_compatible (v : evaluation_at_maximal_ideal) (h : stalk_eval_at_point p f a) : a ≠ 0 ↔ regular_and_invertible (derivative_region p) f := by
  obtain ⟨φ, h1, h2⟩ := (v X L p).1
  obtain ⟨e, rfl⟩ := (h1 f a).1 h
  exact h2 _

theorem generic_point_in_cover_component {U : X.Opens} {y : X} (h : y ∈ U) : genericPoint X ∈ U :=
  (genericPoint_specializes y).mem_open U.2 h

theorem hom_ext_gen (v : evaluation_at_maximal_ideal) (s : affine_open_valuation_axioms) {p' : Spec (.of L) ⟶ X} (e : derivative_region p = derivative_region p')
    (h : ∀ f z, stalk_eval_at_point p f z → stalk_eval_at_point p' f z) : p = p' := by
  obtain ⟨V, hV, m, -⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top (derivative_region p))
  obtain ⟨φ, hφ⟩ := ((s X V L).1 p).1 m
  have k : ∀ g, stalk_value_at_closed_point p g (φ g) := fun g => ((hφ g).1 _).2 rfl
  exact ((s X V L).2 hV φ).unique k fun g => ((v X L p').2.1 V (generic_point_in_cover_component m) g _ (e ▸ m)).1
    (h _ _ (((v X L p).2.1 V (generic_point_in_cover_component m) g _ m).2 (k g)))

end

variable {F : Type} [Field F] {C : smooth_proper_integral_curve F}

structure valuation_subring_bundle (W : C.X → ValuationSubring C.field) : Prop where
  mem : ∀ x f, f ∈ stalk_image_subring x ↔ f ∈ W x
  base : ∀ x, Over F (W x)
  inj : Function.Injective W
  surjective_cover : ∀ V, Over F V → ∃ x, W x = V
  closed : ∀ x, x ≠ genericPoint C.X → IsClosed {x} ∧ ∀ y, W y ≤ W x → y = x
  const : ∀ f, (∀ V : ValuationSubring C.field, Over F V → f ∈ V) ↔ ∃ c, algebraMap F C.field c = f
  centre : ∀ x y : C.pointed_stalk_hom, x.sequence_term = y.sequence_term → x = y
  point : ∀ V ∈ nonempty_extension_existence_valuation_ideal_multiplicative_properties F C.field, ∃ x : C.pointed_stalk_hom, W x.sequence_term = V

theorem existence_valuation_subring_bundle [PerfectField F] (b : main_structure) (C : smooth_proper_integral_curve F) : ∃ W, valuation_subring_bundle (C := C) W := by
  obtain ⟨h, e, he⟩ := b.valuation_local_props F C
  obtain ⟨-, p, -, q⟩ := b.ramification_filtration F C.field h
  obtain ⟨r, hr⟩ := b.opaque_main_result_conclusion F C
  have inj : Function.Injective fun x => (e x).1 := fun x y h => e.injective (Subtype.ext h)
  have top : (e (genericPoint C.X)).1 = ⊤ := by_contra fun h => ((he _).2 h).2 rfl
  refine ⟨fun x => (e x).1, fun x f => by rw [← (he x).1]; rfl, fun x => (e x).2, inj,
    fun V v => ⟨e.symm ⟨V, v⟩, by simp⟩, fun x hx => ?_, fun f => ⟨fun h => b.alg_lift F C f ((p f).1 h), ?_⟩,
    fun x y h => r.injective (Subtype.ext (ValuationSubring.toSubring_injective (by rw [hr, hr, h]))),
    fun V v => ⟨r.symm ⟨V, v⟩, ValuationSubring.toSubring_injective (by rw [(he _).1, ← hr]; simp)⟩⟩
  · have n : (e x).1 ≠ ⊤ := fun h => hx (inj (h.trans top.symm))
    refine ⟨((he x).2 n).1, fun y hy => inj ?_⟩
    have n' : (e y).1 ≠ ⊤ := fun h => n (top_le_iff.1 (h ▸ hy))
    exact (hy.eq_or_lt).resolve_right fun h => n (((q _ (e y).2).1 n').2.2 _ h)
  · rintro ⟨c, rfl⟩ V v
    exact v c

variable {W : C.X → ValuationSubring C.field} (w : valuation_subring_bundle W) {u : C.field}
include w

theorem valuation_subring_bundle.stdBasis_x (x f) : regular_and_invertible x f ↔ (W x).valuation f = 1 := by rw [valuation_unit_iff_not_less_than_one, regular_and_invertible, w.mem, w.mem]

theorem valuation_subring_bundle.lower_tail_sup {x f} (h : f ∈ stalk_image_subring x) : (W x).valuation f < 1 ↔ ¬ regular_and_invertible x f := by
  rw [w.stdBasis_x, lt_iff_le_and_ne, and_iff_right (((W x).valuation_le_one_iff _).2 ((w.mem _ _).1 h))]

theorem valuation_subring_bundle.zero_2 (v : evaluation_at_maximal_ideal) {L : Type} [Field L] {p : Spec (.of L) ⟶ C.X} {f}
    (h : (W (derivative_region p)).valuation f < 1) : stalk_eval_at_point p f 0 := by
  obtain ⟨a, ha⟩ := stalk_image_subring_reduction_compatibility ((w.mem _ _).2 (div_by_val_lt_mem_V h))
  rwa [not_not.1 (mt (exists_nonzero_coefficient_reduction_compatible v ha).1 ((w.lower_tail_sup (scaled_element_in_ring ha)).1 h))] at ha

theorem valuation_subring_bundle.finite_2 {O : C.X.Opens} {y} (h : y ∈ O) : ((O : Set C.X)ᶜ).Finite := by
  have := LocallyOfFiniteType.isLocallyNoetherian C.hom
  have := QuasiCompact.compactSpace_of_compactSpace C.hom
  have : IsNoetherian C.X := {}
  obtain ⟨S, h1, h2, h3, e⟩ := NoetherianSpace.exists_finite_set_isClosed_irreducible O.2.isClosed_compl
  have e' : (O : Set C.X)ᶜ = ⋃₀ S := e
  refine e' ▸ h1.sUnion fun t ht => ?_
  obtain ⟨x, hx⟩ := QuasiSober.sober (h3 t ht) (h2 t ht)
  have n : x ≠ genericPoint C.X := by
    rintro rfl
    exact (e'.ge ⟨t, ht, hx.mem⟩) (generic_point_in_cover_component h)
  rw [← hx.def, (w.closed x n).1.closure_eq]
  exact Set.finite_singleton x

theorem valuation_subring_bundle.composition_is_well_behaved (hu : F⟮u⟯ = ⊤) {c : C.X → C.field} {η : C.field} (h0 : η ≠ 0)
    (hc : ∀ z, (W z).valuation (c z) = (W z).valuation η * max 1 ((W z).valuation u)) : integral_closeness_condition C.hom c := by
  intro O y hy
  obtain ⟨m, hm, g, h1, h2, h3⟩ := approximation_valuation_subrings_valuation_pullback_construction hu (w.base y) _ ((w.finite_2 hy).image W) (by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨w.base z, fun h => hz ((w.closed z (by rintro rfl; exact hz (generic_point_in_cover_component hy))).2 y h ▸ hy)⟩)
  have pos : ∀ z, 0 < max 1 ((W z).valuation u) ^ m := fun z => pow_pos (lt_max_of_lt_left one_pos) m
  have e : ∀ z, (W z).valuation (η ^ m * g / c z ^ m) = (W z).valuation g / max 1 ((W z).valuation u) ^ m := fun z => by
    rw [map_div₀, map_mul, map_pow, map_pow, hc, mul_pow, mul_div_mul_left _ _ (pow_ne_zero _ (by simpa using h0))]
  refine ⟨m, hm, ⊤, η ^ m * g, trivial, by rw [w.stdBasis_x, e, h2, div_self (pos y).ne'], fun z _ => ⟨?_, fun h => ?_⟩⟩
  · rw [w.mem, ← ValuationSubring.valuation_le_one_iff, e]
    exact div_le_one_of_le₀ (h1 _ (w.base z)) zero_le
  · rw [w.stdBasis_x, e, div_eq_one_iff_eq (pos z).ne'] at h
    exact by_contra fun n => (h3 _ ⟨z, n, rfl⟩).ne h

omit w in
theorem prime_ideal_to_alg_closed_field (x : C.pointed_stalk_hom) : IsClosedImmersion x.1 ∧ IsClosed {x.sequence_term} := by
  have : IsClosedImmersion (x.1 ≫ C.hom) := by rw [x.2]; infer_instance
  have : IsClosedImmersion x.1 := .of_comp _ C.hom
  exact ⟨this, (Set.image_singleton (f := x.1)).subst
    (x.1.isClosedEmbedding.isClosedMap _ (isClosed_singleton (x := IsLocalRing.closedPoint F)))⟩

theorem valuation_subring_bundle.variable_index_exponent {n : ℕ} (y : Fin n → C.pointed_stalk_hom) (hy : Function.Injective y) : ∃ (Z : Scheme.{0}) (z : Z ⟶ C.X),
    IsClosedImmersion z ∧ Etale (z ≫ C.hom) ∧ IsReduced Z ∧ Set.range z = Set.range fun j => (y j).sequence_term := by
  let g : Fin n → Scheme.{0} := fun _ => Spec (.of F)
  let z : ∐ g ⟶ C.X := Sigma.desc fun j => (y j).1
  have cl := fun j => (prime_ideal_to_alg_closed_field (y j)).1
  have mk_valuation_data_entropy_decomposition_determinant : ∀ j, z (Sigma.ι g j (IsLocalRing.closedPoint F)) = (y j).sequence_term := fun j =>
    congrArg (fun q : Spec (.of F) ⟶ C.X => q (IsLocalRing.closedPoint F)) (Sigma.ι_comp_desc (fun j => (y j).1) j)
  have all : ∀ s, ∃ j, s = Sigma.ι g j (IsLocalRing.closedPoint F) := fun s => by
    obtain ⟨j, x, rfl⟩ := (sigmaOpenCover g).exists_eq s
    exact ⟨j, congrArg (Sigma.ι g j) (Subsingleton.elim (α := PrimeSpectrum F) _ _)⟩
  have hs : SurjectiveOnStalks z := IsZariskiLocalAtSource.sigmaDesc fun j => inferInstance
  refine ⟨_, z, ⟨.of_continuous_injective_isClosedMap z.continuous (fun s t h => ?_) fun T _ => ?_⟩, ?_, ?_, ?_⟩
  · obtain ⟨j, rfl⟩ := all s
    obtain ⟨k, rfl⟩ := all t
    rw [mk_valuation_data_entropy_decomposition_determinant, mk_valuation_data_entropy_decomposition_determinant] at h
    rw [hy (w.centre _ _ h)]
  · have : z '' T = ⋃ j ∈ {j | Sigma.ι g j (IsLocalRing.closedPoint F) ∈ T}, {(y j).sequence_term} := by
      ext x
      simp only [Set.mem_iUnion, Set.mem_singleton_iff, exists_prop]
      refine ⟨?_, fun ⟨j, h, e⟩ => ⟨_, h, (mk_valuation_data_entropy_decomposition_determinant j).trans e.symm⟩⟩
      rintro ⟨s, h, rfl⟩
      obtain ⟨j, rfl⟩ := all s
      exact ⟨j, h, mk_valuation_data_entropy_decomposition_determinant j⟩
    exact this ▸ (Set.toFinite _).isClosed_biUnion fun j _ => (prime_ideal_to_alg_closed_field (y j)).2
  · have : z ≫ C.hom = Limits.Sigma.desc (f := g) fun _ => 𝟙 (Spec (.of F)) := Sigma.hom_ext _ _ fun j => by
      rw [Sigma.ι_comp_desc_assoc, Sigma.ι_comp_desc, (y j).2]
    have _ : IsZariskiLocalAtSource @Etale.{0} := HasRingHomProperty.instIsZariskiLocalAtSource (Q := RingHom.Etale)
    rw [this]
    exact IsZariskiLocalAtSource.sigmaDesc (P := @Etale) fun j => inferInstanceAs (Etale (𝟙 (Spec (.of F))))
  · exact @IsReduced.of_openCover _ (sigmaOpenCover g) fun _ => inferInstanceAs (IsReduced (Spec (.of F)))
  · refine Set.ext fun x => ⟨?_, fun ⟨j, e⟩ => ⟨_, (mk_valuation_data_entropy_decomposition_determinant j).trans e⟩⟩
    rintro ⟨s, rfl⟩
    obtain ⟨j, rfl⟩ := all s
    exact ⟨j, (mk_valuation_data_entropy_decomposition_determinant j).symm⟩

omit w in
theorem eqn_poly (l : valuation_ring_axioms_integral_scheme) (s : divisor_class_properties) {Z : Scheme.{0}} [IsReduced Z] (z : Z ⟶ C.X) [IsClosedImmersion z]
    (f : C.field) (pair_zero_eq_encode_decode_state : f ≠ 0) (O : C.X.Opens) (y) (hy : y ∈ O) (h : ∀ x ∈ O, f ∈ stalk_image_subring x ∧
      (x ∈ Set.range z → ¬ regular_and_invertible x f) ∧ ∀ b ∈ stalk_image_subring x, (x ∈ Set.range z → ¬ regular_and_invertible x b) → b / f ∈ stalk_image_subring x) :
    ∃ (U : C.X.affineOpens) (h : genericPoint C.X ∈ U.1) (a : Γ(C.X, U.1)), y ∈ U.1 ∧ U.1 ≤ O ∧
      z.ker.ideal U = Ideal.span {a} ∧ C.X.presheaf.germ U.1 _ h a = f := by
  obtain ⟨U, hU, m, le⟩ := exists_isAffineOpen_mem_and_subset hy
  have g := generic_point_in_cover_component m
  have S := (s F C.X C.hom U g).2.1
  obtain ⟨_, a, ha⟩ := (S f).2 fun x hx => (h x (le hx)).1
  have K : ∀ b : Γ(C.X, U), b ∈ z.ker.ideal ⟨U, hU⟩ ↔
      ∀ x ∈ U, x ∈ Set.range z → ¬ regular_and_invertible x (C.X.presheaf.germ U _ g b) := fun b => by
    rw [z.ker_apply, RingHom.mem_ker]
    refine (basicOpen_eq_bot_iff _).symm.trans ?_
    rw [← Scheme.preimage_basicOpen, eq_bot_iff]
    refine ⟨?_, fun H t ht => H _ (C.X.basicOpen_le b ht) ⟨t, rfl⟩
      (((l C.X).2.2 U g b _ (C.X.basicOpen_le b ht)).2.2 ht)⟩
    rintro H _ hx ⟨t, rfl⟩ e
    exact H (((l C.X).2.2 U g b _ hx).2.1 e)
  refine ⟨⟨U, hU⟩, g, a, m, le, le_antisymm (fun b hb => ?_) ?_, ha⟩
  · obtain ⟨_, c, hc⟩ := (S (C.X.presheaf.germ U _ g b / f)).2 fun x hx =>
      (h x (le hx)).2.2 _ ((l C.X).2.2 U g b x hx).1 ((K b).1 hb x hx)
    refine Ideal.mem_span_singleton'.2 ⟨c, germ_injective_of_isIntegral C.X _ g ?_⟩
    rw [map_mul, hc, ha]
    exact div_mul_cancel₀ (G₀ := C.field) _ pair_zero_eq_encode_decode_state
  · rw [Ideal.span_singleton_le_iff_mem, K, ha]
    exact fun x hx => (h x (le hx)).2.1

section
variable (hF : ∀ (L : Type) [Field L], Subsingleton (F →+* L)) (v : evaluation_at_maximal_ideal) {L : Type} [Field L]
  {p : Spec (.of L) ⟶ C.X} {a : L}
include hF v

theorem valuation_subring_bundle.product_ball (h : stalk_eval_at_point p u a) (σ : F →+* L) (q : F[X]) : stalk_eval_at_point p (aeval u q) (q.eval₂ σ a) := by
  obtain ⟨φ, h1, -⟩ := (v C.X L p).1
  have c : ∀ x, stalk_eval_at_point p (algebraMap F C.field x) (σ x) := fun x => (h1 _ _).2 ⟨(w.mem _ _).2 (w.base _ x),
    DFunLike.congr_fun ((hF L).elim (φ.comp ((algebraMap F C.field).codRestrict _
      fun x => (w.mem _ _).2 (w.base _ x))) σ) x⟩
  induction q using Polynomial.induction_on with
  | C x => simpa using c x
  | add p q hp hq => simpa [eval₂_add] using eval_neg_add hp hq
  | monomial n x H => simpa [pow_succ, mul_assoc] using place_evaluation_multiplicative H h

theorem valuation_subring_bundle.derivation_quotient_rule_derivation_quotient_extension (hu : F⟮u⟯ = ⊤) (h : stalk_eval_at_point p u a) (σ : F →+* L) {f z} (hf : stalk_eval_at_point p f z) : ∃ r q : F[X],
    q.eval₂ σ a ≠ 0 ∧ f * aeval u q = aeval u r ∧ z * q.eval₂ σ a = r.eval₂ σ a := by
  obtain ⟨r, q, hq, e⟩ := fraction_ring_representation hu (w.base _) ((w.mem _ _).1 (scaled_element_in_ring h)) ((w.mem _ _).1 (scaled_element_in_ring hf))
  rw [eq_div_iff (valuation_unit_iff_not_less_than_one.1 hq).1] at e
  exact ⟨r, q, (exists_nonzero_coefficient_reduction_compatible v (w.product_ball hF v h σ q)).2 ((w.stdBasis_x _ _).2 hq), e,
    valuation_point_uniqueness (e ▸ place_evaluation_multiplicative hf (w.product_ball hF v h σ q)) (w.product_ball hF v h σ r)⟩

theorem valuation_subring_bundle.ext (s : affine_open_valuation_axioms) (hu : F⟮u⟯ = ⊤) {p' : Spec (.of L) ⟶ C.X} (h : stalk_eval_at_point p u a) (h' : stalk_eval_at_point p' u a) :
    p = p' := by
  let σ : F →+* L := (Spec.preimage (p ≫ C.hom)).hom
  have le : ∀ {p p' : Spec (.of L) ⟶ C.X}, stalk_eval_at_point p u a → stalk_eval_at_point p' u a → W (derivative_region p) ≤ W (derivative_region p') := fun h h' =>
    le_of_log_le_log hu (w.base _) (w.base _) ((w.mem _ _).1 (scaled_element_in_ring h)) ((w.mem _ _).1 (scaled_element_in_ring h')) fun q e =>
      (w.stdBasis_x _ _).1 ((exists_nonzero_coefficient_reduction_compatible v (w.product_ball hF v h' σ q)).1 ((exists_nonzero_coefficient_reduction_compatible v (w.product_ball hF v h σ q)).2 ((w.stdBasis_x _ _).2 e)))
  have e := w.inj (le_antisymm (le h h') (le h' h))
  refine hom_ext_gen v s e fun f z hf => ?_
  obtain ⟨z', hz⟩ := stalk_image_subring_reduction_compatibility (p := p') (e ▸ scaled_element_in_ring hf)
  obtain ⟨r, q, n, e1, e2⟩ := w.derivation_quotient_rule_derivation_quotient_extension hF v hu h σ hf
  have eval_one_neg_three_sum_twelve := valuation_point_uniqueness (e1 ▸ place_evaluation_multiplicative hz (w.product_ball hF v h' σ q)) (w.product_ball hF v h' σ r)
  rwa [mul_right_cancel₀ n (e2.trans eval_one_neg_three_sum_twelve.symm)]

end

end bounded_height_framework.smooth_proper_integral_curve.extended_curve_data.full_equivalence_data
