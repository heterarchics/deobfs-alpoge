import Proofs.transcendental_derivation_valuation

section

noncomputable section

open valuation_derivation_degree.V IntermediateField
open scoped WithZero

namespace multivariate_polynomial_homogeneous.valuation_trace_derivations

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [transcendental_extension_class_valuation_derivation_degree k F]

theorem derivation_at_smooth_point_evaluates_to_one {x : F} (hx : transcendental_separable_char_p_frobenius_coefficients k x) : dual_derivation k x x = 1 := by
  have := hx.2
  have h : ∃ d : Derivation k F F, d x = 1 := existence_of_derivation_sending_transcendental_to_one hx.1
  unfold dual_derivation
  split_ifs
  exact h.choose_spec

theorem derivation_decomposition_at_smooth_point {x : F} (hx : transcendental_separable_char_p_frobenius_coefficients k x) (d : Derivation k F F) :
    d = d x • dual_derivation k x :=
  sub_eq_zero.1 (separable_derivation_vanishes_valuation_derivation_degree hx.2 _ (by simp [derivation_at_smooth_point_evaluates_to_one hx]))

theorem derivation_chain_rule_valuation_trace_derivations {x t : F} (hx : transcendental_separable_char_p_frobenius_coefficients k x) (ht : transcendental_separable_char_p_frobenius_coefficients k t) (f : F) :
    dual_derivation k x f = dual_derivation k x t * dual_derivation k t f := by
  simpa using
    congrArg (fun d : Derivation k F F => d f) (derivation_decomposition_at_smooth_point ht (dual_derivation k x))

omit [IsAlgClosed k] [transcendental_extension_class_valuation_derivation_degree k F] in
private theorem p_power_in_frobenius_range {p : ℕ} [ExpChar F p] (y : F) :
    y ^ p ∈ (frobenius F p).fieldRange :=
  ⟨y, rfl⟩

private theorem separability_from_no_p_th_root {p : ℕ} [hp : Fact p.Prime] [CharP k p] {t : F}
    (ht : Transcendental k t) (h : ∀ y : F, y ^ p ≠ t) : Algebra.IsSeparable k⟮t⟯ F := by
  open Polynomial in
  have := transcendental_finite_dimensional_valuation_derivation_degree ht
  have : ExpChar k p := .prime hp.out
  have : CharP F p := .of_ringHom_of_ne_zero (algebraMap k F) p hp.out.ne_zero
  have : ExpChar F p := .prime hp.out
  obtain ⟨s, -, _⟩ := homogeneous_vector_delta_existence (k := k) (F := F)
  let E : Subfield F := (frobenius F p).fieldRange
  have mem : ∀ y : F, y ^ p ∈ E := p_power_in_frobenius_range
  have root : ∀ y : F, aeval y (X ^ p - C (⟨_, mem y⟩ : E)) = 0 := fun y => by
    rw [map_sub, map_pow, aeval_X, aeval_C]
    exact sub_self _
  have int : ∀ y : F, IsIntegral E y := fun y => ⟨_, monic_X_pow_sub_C _ hp.out.ne_zero, root y⟩
  have span_eq_top_x : E⟮s⟯ = ⊤ := eq_top_iff.2 fun y _ => by
    have base : ∀ z : k⟮s⟯, (z : F) ∈ E⟮s⟯ := fun z =>
      (adjoin_simple_le_iff (K := E⟮s⟯.toSubfield.toIntermediateField (K := k) fun a => by
        obtain ⟨b, rfl⟩ := IsAlgClosed.exists_pow_nat_eq a hp.out.pos
        rw [map_pow]
        exact E⟮s⟯.algebraMap_mem ⟨_, mem _⟩)).2 (mem_adjoin_simple_self E s) z.2
    have hy : y ∈ adjoin k⟮s⟯ Set.univ := subset_adjoin _ _ trivial
    rw [adjoin_eq_adjoin_pow_expChar_of_isSeparable' k⟮s⟯ F Set.univ p] at hy
    refine (adjoin_le_iff (T := E⟮s⟯.toSubfield.toIntermediateField base)).2 ?_ hy
    rintro _ ⟨z, -, rfl⟩
    exact E⟮s⟯.algebraMap_mem ⟨_, mem _⟩
  have : FiniteDimensional E (⊤ : IntermediateField E F) :=
    span_eq_top_x ▸ adjoin.finiteDimensional (int s)
  have irreducible_of_monic_mod_maximal : Irreducible (X ^ p - C (⟨_, mem t⟩ : E)) :=
    X_pow_sub_C_irreducible_of_prime hp.out fun b e => by
      obtain ⟨y, hy⟩ := b.2
      refine h y ((frobenius F p).injective ?_)
      rw [← frobenius_def, hy]
      exact congrArg Subtype.val e
  have h_minpoly_deg : (minpoly E t).natDegree = p := by
    rw [← minpoly.eq_of_irreducible_of_monic irreducible_of_monic_mod_maximal (root t) (monic_X_pow_sub_C _ hp.out.ne_zero),
      natDegree_X_pow_sub_C]
  have h_deg_le_2 : (minpoly E s).natDegree ≤ p := (natDegree_le_natDegree (minpoly.min E s
    (monic_X_pow_sub_C _ hp.out.ne_zero) (root s))).trans natDegree_X_pow_sub_C.le
  have Top_t_pow_t : E⟮t⟯ = ⊤ := eq_of_le_of_finrank_le le_top (by
    rwa [← span_eq_top_x, adjoin.finrank (int s), adjoin.finrank (int t), h_minpoly_deg])
  have gen : ∀ M : Subfield F, (∀ y, y ^ p ∈ M) → t ∈ M → ∀ y, y ∈ M := fun M hM h_tm_bound y =>
    (adjoin_simple_le_iff (K := M.toIntermediateField (K := E) fun ⟨_, z, e⟩ => e ▸ hM z)).2 h_tm_bound
      (Top_t_pow_t.ge trivial)
  let K := separableClosure k⟮t⟯ F
  have all : ∀ n, (∀ y : F, y ^ p ^ n ∈ K) → ∀ y, y ∈ K := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      refine fun hn => ih (gen (K.toSubfield.comap (iterateFrobenius F p n)) (fun y => ?_) ?_)
      · change (y ^ p) ^ p ^ n ∈ K
        rw [← pow_mul, ← pow_succ']
        exact hn y
      · exact pow_mem (K.algebraMap_mem (AdjoinSimple.gen k t)) _
  have : ExpChar K p := expChar_of_injective_ringHom ((algebraMap k⟮t⟯ K).comp
    (algebraMap k k⟮t⟯)).injective p
  refine (separableClosure.eq_top_iff _ _).1 (eq_top_iff.2 fun y _ =>
    all (IsPurelyInseparable.exponent K F) (fun z => ?_) y)
  obtain ⟨w, hw⟩ := IsPurelyInseparable.exponent_def' K p z
  exact hw ▸ w.2

theorem smooth_point_nonvanishing_derivatives {x t : F} (hx : transcendental_separable_char_p_frobenius_coefficients k x) :
    transcendental_separable_char_p_frobenius_coefficients k t ↔ dual_derivation k x t ≠ 0 := by
  refine ⟨fun ht e => ?_, fun h => ?_⟩
  · have := derivation_chain_rule_valuation_trace_derivations hx ht x
    rw [derivation_at_smooth_point_evaluates_to_one hx, e, zero_mul] at this
    exact one_ne_zero this
  have tr : Transcendental k t := transcendental_iff_not_in_range.2 fun ⟨a, e⟩ => h (e ▸ (dual_derivation k x).map_algebraMap a)
  refine ⟨tr, ?_⟩
  have := transcendental_finite_dimensional_valuation_derivation_degree tr
  obtain _ | ⟨p, hp, _⟩ := CharP.exists' k
  · infer_instance
  have : CharP F p := .of_ringHom_of_ne_zero (algebraMap k F) p hp.out.ne_zero
  refine separability_from_no_p_th_root tr fun y e => h ?_
  rw [← e, Derivation.leibniz_pow, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]

theorem unit_of_regular_function_is_smooth (P : place_type_measure_minkowski_constructions k F) : transcendental_separable_char_p_frobenius_coefficients k P.u :=
  ⟨unit_implies_transcendental P P.valuation_uniformizer_properties.2.1, valuation_one_implies_separable P P.valuation_uniformizer_properties.2.1⟩

theorem existence_of_tangent_vector : ∃ x : F, transcendental_separable_char_p_frobenius_coefficients k x :=
  homogeneous_vector_delta_existence

end multivariate_polynomial_homogeneous.valuation_trace_derivations
