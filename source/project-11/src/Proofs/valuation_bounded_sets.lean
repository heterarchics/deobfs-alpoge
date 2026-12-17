module
public import Proofs.valuation_transcendence_bounds

@[expose] public section

open Module IntermediateField
open scoped WithZero NNReal
noncomputable section
namespace valuation_derivation_degree.V

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [transcendental_extension_class_valuation_derivation_degree k F]

omit [IsAlgClosed k] [transcendental_extension_class_valuation_derivation_degree k F] in
theorem mem_bounded_iff_valuation_bound {D : valuation_finsupp_type k F} {f : F} : f ∈ bounded_element_submodule D ↔ ∀ P, P.1 f ≤ WithZero.exp (D P) := Iff.rfl

omit [IsAlgClosed k] [transcendental_extension_class_valuation_derivation_degree k F] in
theorem mem_bounded_iff_valuation_lower_bound {D : valuation_finsupp_type k F} {f : F} (hf : f ≠ 0) : f ∈ bounded_element_submodule D ↔ ∀ P, -D P ≤ P.to_fin_conversion f := forall_congr' fun P => by
  change P.1 f ≤ _ ↔ _
  rw [place_type_measure_minkowski_constructions.to_fin_conversion, neg_le_neg_iff, WithZero.log_le_iff_le_exp ((map_ne_zero _).2 hf)]

omit [IsAlgClosed k] [transcendental_extension_class_valuation_derivation_degree k F] in
theorem valuation_set_monotone_valuation_derivation_degree {D E : valuation_finsupp_type k F} (h : D ≤ E) : bounded_element_submodule D ≤ bounded_element_submodule E := fun _ hf P => (hf P).trans (WithZero.exp_le_exp.2 (h P))

omit [IsAlgClosed k] [transcendental_extension_class_valuation_derivation_degree k F] in
theorem valuation_set_mul_closed_valuation_derivation_degree {D E : valuation_finsupp_type k F} {f g : F} (hf : f ∈ bounded_element_submodule D) (hg : g ∈ bounded_element_submodule E) :
    f * g ∈ bounded_element_submodule (D + E) := fun v => by
  change v.1 (f * g) ≤ _
  rw [map_mul, Finsupp.add_apply, WithZero.exp_add]
  exact mul_le_mul' (hf v) (hg v)

omit [IsAlgClosed k] [transcendental_extension_class_valuation_derivation_degree k F] in
theorem place_type_measure_minkowski_constructions.v_as_polynomial_in_V (P : place_type_measure_minkowski_constructions k F) {f : F} (hf : f ≠ 0) : P.1 f = WithZero.exp (-P.to_fin_conversion f) := by
  rw [place_type_measure_minkowski_constructions.to_fin_conversion, neg_neg, WithZero.exp_log ((map_ne_zero _).2 hf)]

omit [IsAlgClosed k] [transcendental_extension_class_valuation_derivation_degree k F] in
theorem place_type_measure_minkowski_constructions.valuation_mul_valuation_padic_decomposition (P : place_type_measure_minkowski_constructions k F) {f g : F} (hf : f ≠ 0) (hg : g ≠ 0) :
    P.to_fin_conversion (f * g) = P.to_fin_conversion f + P.to_fin_conversion g := by
  rw [place_type_measure_minkowski_constructions.to_fin_conversion, map_mul, WithZero.log_mul ((map_ne_zero _).2 hf) ((map_ne_zero _).2 hg), neg_add]
  rfl

omit [IsAlgClosed k] [transcendental_extension_class_valuation_derivation_degree k F] in
theorem place_type_measure_minkowski_constructions.valuation_pow_additive_valuation_derivation_degree (P : place_type_measure_minkowski_constructions k F) (f : F) (n : ℤ) : P.to_fin_conversion (f ^ n) = n * P.to_fin_conversion f := by
  rw [place_type_measure_minkowski_constructions.to_fin_conversion, map_zpow₀, WithZero.log_zpow, place_type_measure_minkowski_constructions.to_fin_conversion, smul_eq_mul, mul_neg]

omit [IsAlgClosed k] [transcendental_extension_class_valuation_derivation_degree k F] in
theorem place_type_measure_minkowski_constructions.valuation_base_field_trivial (P : place_type_measure_minkowski_constructions k F) (a : k) : P.to_fin_conversion (algebraMap k F a) = 0 := by
  rcases eq_or_ne a 0 with rfl | h
  · simp [place_type_measure_minkowski_constructions.to_fin_conversion]
  · simp [place_type_measure_minkowski_constructions.to_fin_conversion, P.2.2 a h]

omit [IsAlgClosed k] [transcendental_extension_class_valuation_derivation_degree k F] in
theorem place_type_measure_minkowski_constructions.nonneg_int_valuation_when_val_le_one (P : place_type_measure_minkowski_constructions k F) (f : F) : 0 ≤ P.to_fin_conversion f ↔ P.1 f ≤ 1 := by
  rcases eq_or_ne f 0 with rfl | h
  · simp [place_type_measure_minkowski_constructions.to_fin_conversion]
  · rw [P.v_as_polynomial_in_V h, ← WithZero.exp_zero, WithZero.exp_le_exp, neg_nonpos]

omit [IsAlgClosed k] [transcendental_extension_class_valuation_derivation_degree k F] in
theorem place_type_measure_minkowski_constructions.int_valuation_of_residue_char_positive (P : place_type_measure_minkowski_constructions k F) {f : F} (hf : f ≠ 0) : 0 < P.to_fin_conversion f ↔ P.1 f < 1 := by
  rw [P.v_as_polynomial_in_V hf, ← WithZero.exp_zero, WithZero.exp_lt_exp, neg_lt_zero]

omit [IsAlgClosed k] [transcendental_extension_class_valuation_derivation_degree k F] in
theorem place_type_measure_minkowski_constructions.valuation_uniformizer_properties (P : place_type_measure_minkowski_constructions k F) : P.1 P.u = WithZero.exp (-1) ∧ P.to_fin_conversion P.u = 1 ∧ P.u ≠ 0 := ⟨valuation_unit_value P, by rw [place_type_measure_minkowski_constructions.to_fin_conversion, valuation_unit_value, WithZero.log_exp, neg_neg], valuation_unit_nonzero_valuation_derivation_degree_2 P⟩

omit [IsAlgClosed k] [transcendental_extension_class_valuation_derivation_degree k F] in
theorem place_type_measure_minkowski_constructions.valuation_extensionality_valuation_derivation_degree_3 {P Q : place_type_measure_minkowski_constructions k F} (h : ∀ f, P.1 f ≤ 1 → Q.1 f ≤ 1) : P = Q := valuation_extensionality_valuation_derivation_degree_2 h

omit [transcendental_extension_class_valuation_derivation_degree k F] in
theorem transcendental_iff_not_in_range {f : F} : Transcendental k f ↔ f ∉ Set.range (algebraMap k F) := ⟨fun h ⟨a, e⟩ => h (e ▸ isAlgebraic_algebraMap a), fun h => algebraically_closed_transcendental fun a e => h ⟨a, e⟩⟩

omit [IsAlgClosed k] in
theorem transcendental_finite_dimensional_valuation_derivation_degree {t : F} (ht : Transcendental k t) : FiniteDimensional k⟮t⟯ F := finite_dimensional_adjoin_transcendental_valuation_derivation_degree ht

theorem homogeneous_vector_delta_existence : ∃ t : F, Transcendental k t ∧ Algebra.IsSeparable k⟮t⟯ F := exists_transcendental_separable_valuation_derivation_degree_2

theorem valuation_one_implies_separable (P : place_type_measure_minkowski_constructions k F) {t : F} (ht : P.to_fin_conversion t = 1) : Algebra.IsSeparable k⟮t⟯ F := by
  have t0 : t ≠ 0 := fun e => by simp [e, place_type_measure_minkowski_constructions.to_fin_conversion] at ht
  refine separable_from_no_pth_root (transcendental_from_valuation_condition_valuation_derivation_degree P t0 ((P.int_valuation_of_residue_char_positive t0).1 (by omega)).ne) fun p hp x e => hp ?_
  rw [← e, ← zpow_natCast, place_type_measure_minkowski_constructions.valuation_pow_additive_valuation_derivation_degree] at ht
  exact_mod_cast Int.eq_one_of_mul_eq_one_right (Int.natCast_nonneg p) ht

theorem place_type_measure_minkowski_constructions.valuation_sub_algebra_map_lt_one (P : place_type_measure_minkowski_constructions k F) {f : F} (hf : P.1 f ≤ 1) :
    P.1 (f - algebraMap k F (P.ev f)) < 1 := by
  rw [place_type_measure_minkowski_constructions.ev, dif_pos (shift_valuation_below_one P hf)]
  exact (shift_valuation_below_one P hf).choose_spec

omit [IsAlgClosed k] [transcendental_extension_class_valuation_derivation_degree k F] in
theorem place_type_measure_minkowski_constructions.valuation_residue_unique (P : place_type_measure_minkowski_constructions k F) {f : F} {a : k} (ha : P.1 (f - algebraMap k F a) < 1) :
    P.ev f = a := by
  rw [place_type_measure_minkowski_constructions.ev, dif_pos ⟨a, ha⟩]
  exact valuation_ball_uniqueness P (Exists.choose_spec (p := fun a : k => P.1 (f - algebraMap k F a) < 1) ⟨a, ha⟩) ha

omit [IsAlgClosed k] [transcendental_extension_class_valuation_derivation_degree k F] in
theorem place_type_measure_minkowski_constructions.ev_eq_zero_of_val_gt_one (P : place_type_measure_minkowski_constructions k F) {f : F} (hf : 1 < P.1 f) : P.ev f = 0 := dif_neg fun ⟨_, h⟩ => hf.not_ge (valuation_element_bound P h)

theorem place_type_measure_minkowski_constructions.ev_eq_zero_iff_val_lt_one (P : place_type_measure_minkowski_constructions k F) {f : F} (hf : P.1 f ≤ 1) : P.ev f = 0 ↔ P.1 f < 1 :=
  ⟨fun e => by simpa [e] using P.valuation_sub_algebra_map_lt_one hf, fun e => P.valuation_residue_unique (by simpa using e)⟩

theorem place_type_measure_minkowski_constructions.ev_add_tree_pullback_submodule (P : place_type_measure_minkowski_constructions k F) {f g : F} (hf : P.1 f ≤ 1) (hg : P.1 g ≤ 1) :
    P.ev (f + g) = P.ev f + P.ev g := P.valuation_residue_unique (by
  rw [map_add, add_sub_add_comm]
  exact P.1.map_add_lt (place_type_measure_minkowski_constructions.valuation_sub_algebra_map_lt_one P hf) (place_type_measure_minkowski_constructions.valuation_sub_algebra_map_lt_one P hg))

theorem place_type_measure_minkowski_constructions.ev_mul_valuation_derivation_degree (P : place_type_measure_minkowski_constructions k F) {f g : F} (hf : P.1 f ≤ 1) (hg : P.1 g ≤ 1) :
    P.ev (f * g) = P.ev f * P.ev g := P.valuation_residue_unique (by
  rw [map_mul, show f * g - _ = (f - algebraMap k F (P.ev f)) * g +
    algebraMap k F (P.ev f) * (g - algebraMap k F (P.ev g)) by ring]
  refine P.1.map_add_lt ?_ ?_ <;> rw [map_mul]
  · exact (mul_le_of_le_one_right' hg).trans_lt (place_type_measure_minkowski_constructions.valuation_sub_algebra_map_lt_one P hf)
  · exact (mul_le_of_le_one_left' (valuation_unit_bound_valuation_derivation_degree P _)).trans_lt (place_type_measure_minkowski_constructions.valuation_sub_algebra_map_lt_one P hg))

theorem place_type_measure_minkowski_constructions.ev_factors_through_ring_hom (P : place_type_measure_minkowski_constructions k F) : ∃ φ : P.1.valuationSubring →+* k, ∀ f, φ f = P.ev f :=
  ⟨{ toFun f := P.ev f
     map_one' := P.valuation_residue_unique (by simp)
     map_zero' := P.valuation_residue_unique (by simp)
     map_mul' f g := P.ev_mul_valuation_derivation_degree f.2 g.2
     map_add' f g := P.ev_add_tree_pullback_submodule f.2 g.2 }, fun _ => rfl⟩

theorem place_type_measure_minkowski_constructions.ev_aeval_mvPolynomial (P : place_type_measure_minkowski_constructions k F) {σ : Type} (f : σ → F) (hf : ∀ i, P.1 (f i) ≤ 1)
    (G : MvPolynomial σ k) : P.1 (MvPolynomial.aeval f G) ≤ 1 ∧
      P.ev (MvPolynomial.aeval f G) = MvPolynomial.eval (fun i => P.ev (f i)) G := by
  induction G using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.aeval_C, MvPolynomial.eval_C]
    exact ⟨valuation_unit_bound_valuation_derivation_degree P a, P.valuation_residue_unique (by simp)⟩
  | add p q hp hq =>
    rw [map_add (MvPolynomial.aeval f), map_add (MvPolynomial.eval _)]
    exact ⟨P.1.map_add_le hp.1 hq.1, by rw [place_type_measure_minkowski_constructions.ev_add_tree_pullback_submodule P hp.1 hq.1, hp.2, hq.2]⟩
  | mul_X p i hp =>
    rw [map_mul, map_mul (MvPolynomial.eval _), MvPolynomial.aeval_X, MvPolynomial.eval_X]
    exact ⟨(map_mul P.1 _ _).trans_le (mul_le_one' hp.1 (hf i)), by
      rw [place_type_measure_minkowski_constructions.ev_mul_valuation_derivation_degree P hp.1 (hf i), hp.2]⟩

theorem valuation_subring_gives_place (O : ValuationSubring F) (hO : O ≠ ⊤) (hk : ∀ a : k, algebraMap k F a ∈ O) :
    ∃ P : place_type_measure_minkowski_constructions k F, ∀ f, f ∈ O ↔ P.1 f ≤ 1 := by
  obtain ⟨t, ht, _⟩ := homogeneous_vector_delta_existence (k := k) (F := F)
  have := finite_dimensional_adjoin_transcendental_valuation_derivation_degree ht
  suffices ∃ P : place_type_measure_minkowski_constructions k F, P.1.valuationSubring = O from this.imp fun P e f => by rw [← e]; rfl
  rcases O.mem_or_inv_mem t with h | h
  · exact valuation_subring_existence_valuation_derivation_degree ht O hO hk h
  · have e : k⟮t⁻¹⟯ = k⟮t⟯ := le_antisymm
      (adjoin_simple_le_iff.2 (inv_mem (mem_adjoin_simple_self k t)))
      (adjoin_simple_le_iff.2 (inv_mem_iff.1 (mem_adjoin_simple_self k t⁻¹)))
    have ht' : Transcendental k t⁻¹ := fun c => ht (IsAlgebraic.inv_iff.1 c)
    have := finite_dimensional_adjoin_transcendental_valuation_derivation_degree ht'
    have : Algebra.IsSeparable k⟮t⁻¹⟯ F := by rwa [e]
    exact valuation_subring_existence_valuation_derivation_degree ht' O hO hk h

theorem ideal_gives_place (A : Subalgebra k F) (I : Ideal A) (h0 : I ≠ ⊥) (h1 : I ≠ ⊤) :
    ∃ P : place_type_measure_minkowski_constructions k F, (∀ f ∈ A, P.1 f ≤ 1) ∧ ∀ f ∈ I, P.1 (f : F) < 1 := by
  obtain ⟨O, h2, h3⟩ := Ideal.image_subset_nonunits_valuationSubring (A := A.toSubring) I h1
  have h4 : ∀ f ∈ I, (f : F) ≠ 0 → (f : F)⁻¹ ∉ O := fun f hf h =>
    (O.mem_nonunits_iff_or.1 (h3 ⟨f, hf, rfl⟩)).resolve_left h
  obtain ⟨x, hx, x0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
  obtain ⟨P, hP⟩ := valuation_subring_gives_place (k := k) O (fun e => h4 x hx (fun c => x0 (Subtype.ext c))
    (e ▸ trivial)) fun a => h2 (A.algebraMap_mem a)
  refine ⟨P, fun f hf => (hP f).1 (h2 hf), fun f hf => ?_⟩
  rcases eq_or_ne (f : F) 0 with e | e
  · simp [e]
  · have := h4 f hf e
    rwa [hP, not_le, map_inv₀, one_lt_inv₀ (zero_lt_iff.2 ((map_ne_zero _).2 e))] at this

theorem transcendental_element_gives_place {t : F} (ht : Transcendental k t) (a : k) :
    ∃ P : place_type_measure_minkowski_constructions k F, P.1 (t - algebraMap k F a) < 1 := by
  have h0 : t - algebraMap k F a ≠ 0 := fun e => ht (sub_eq_zero.1 e ▸ isAlgebraic_algebraMap a)
  let x : Algebra.adjoin k {t} := ⟨t - algebraMap k F a,
    sub_mem (Algebra.self_mem_adjoin_singleton k t) (Subalgebra.algebraMap_mem _ a)⟩
  obtain ⟨P, -, h⟩ := ideal_gives_place (Algebra.adjoin k {t}) (Ideal.span {x})
    (fun e => h0 (congrArg Subtype.val (Ideal.span_singleton_eq_bot.1 e))) fun e => by
      obtain ⟨⟨y, hy⟩, e⟩ := (Ideal.span_singleton_eq_top.1 e).exists_right_inv
      rw [Algebra.adjoin_singleton_eq_range_aeval] at hy
      obtain ⟨q, rfl⟩ := hy
      have : (Polynomial.X - Polynomial.C a) * q = 1 := transcendental_iff_injective.1 ht (by
        simpa using congrArg Subtype.val e)
      simpa using congrArg (Polynomial.eval a) this
  exact ⟨P, h x (Ideal.mem_span_singleton_self x)⟩

instance places_infinite_instance : Infinite (place_type_measure_minkowski_constructions k F) := by
  obtain ⟨t, ht, -⟩ := transcendental_extension_class_valuation_derivation_degree.ex (k := k) (F := F)
  choose P hP using transcendental_element_gives_place ht
  exact Infinite.of_injective P fun a b e => valuation_ball_uniqueness (P b) (e ▸ hP a) (hP b)

theorem lead (D : valuation_finsupp_type k F) (P : place_type_measure_minkowski_constructions k F) : ∃ l : bounded_element_submodule D →ₗ[k] k,
    (∀ f : bounded_element_submodule D, l f = P.ev (f * P.u ^ (D P))) ∧
      ∀ f : bounded_element_submodule D, l f = 0 ↔ (f : F) ∈ bounded_element_submodule (D - embed_pair_at_index P) := by
  classical
  have e : ∀ f, P.1 (f * P.u ^ D P) = P.1 f / WithZero.exp (D P) := fun f => by
    rw [map_mul, map_zpow₀, valuation_unit_value P, ← WithZero.exp_zsmul, smul_eq_mul, mul_neg_one,
      WithZero.exp_neg, div_eq_mul_inv]
  have ceil_t_pow : ∀ f : bounded_element_submodule D, P.1 (f * P.u ^ D P) ≤ 1 := fun f => by
    rw [e, div_le_one₀ WithZero.exp_pos]
    exact mem_bounded_iff_valuation_bound.1 f.2 P
  refine ⟨⟨⟨fun f => P.ev (f * P.u ^ D P), fun f g => by
    rw [Submodule.coe_add, add_mul, place_type_measure_minkowski_constructions.ev_add_tree_pullback_submodule P (ceil_t_pow f) (ceil_t_pow g)]⟩, fun a f => by
      dsimp only
      rw [Submodule.coe_smul, Algebra.smul_def, mul_assoc, place_type_measure_minkowski_constructions.ev_mul_valuation_derivation_degree P (valuation_unit_bound_valuation_derivation_degree P a) (ceil_t_pow f),
        P.valuation_residue_unique (a := a) (by simp)]
      rfl⟩, fun _ => rfl, fun f => ?_⟩
  refine (place_type_measure_minkowski_constructions.ev_eq_zero_iff_val_lt_one P (ceil_t_pow f)).trans ?_
  rw [e, div_lt_one₀ WithZero.exp_pos, mem_bounded_iff_valuation_bound]
  refine ⟨fun c v => ?_, fun c => (c P).trans_lt (WithZero.exp_lt_exp.2 (by simp))⟩
  rcases eq_or_ne v P with rfl | boolean_component_weight
  · rw [← WithZero.lt_mul_exp_iff_le WithZero.exp_ne_zero, ← WithZero.exp_add]
    simpa using c
  · simpa [Finsupp.single_eq_of_ne boolean_component_weight] using mem_bounded_iff_valuation_bound.1 f.2 v

omit [IsAlgClosed k] [transcendental_extension_class_valuation_derivation_degree k F] in
theorem approx (S : Finset (place_type_measure_minkowski_constructions k F)) (a : place_type_measure_minkowski_constructions k F → F) (n : place_type_measure_minkowski_constructions k F → ℤ) :
    ∃ f : F, ∀ P ∈ S, P.1 (f - a P) = WithZero.exp (n P) := simultaneous_valuation_prescription S a n

theorem integral_criterion_via_places (A : Subalgebra k F) {f : F}
    (h : ∀ P : place_type_measure_minkowski_constructions k F, (∀ a ∈ A, P.1 a ≤ 1) → P.1 f ≤ 1) (hA : ∃ t ∈ A, Transcendental k t) :
    IsIntegral A f := by
  have h1 : f ∈ (integralClosure (Subring.closure (A : Set F)) F).toSubring := by
    rw [← iInf_valuationSubring_superset, Subring.mem_iInf]
    rintro ⟨O, hO⟩
    rcases eq_or_ne O ⊤ with rfl | c
    · trivial
    obtain ⟨P, hP⟩ := valuation_subring_gives_place (k := k) O c fun a => hO (A.algebraMap_mem a)
    exact (hP f).2 (h P fun a ha => (hP a).1 (hO ha))
  rw [show Subring.closure (A : Set F) = A.toSubring from Subring.closure_eq A.toSubring] at h1
  exact h1

end valuation_derivation_degree.V

end
