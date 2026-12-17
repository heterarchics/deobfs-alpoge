import Proofs.field_valuation_structure

noncomputable section

namespace bounded_height_framework.smooth_proper_integral_curve

open height_bound_conjectures_2

namespace trace_derivation_equivalence_main

open Polynomial IntermediateField
open scoped IntermediateField.algebraAdjoinAdjoin

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem shift_flow_instance {t : K} (ht : Transcendental k t) : IsIntegrallyClosed (Algebra.adjoin k {t}) := by
  have : IsPrincipalIdealRing (Algebra.adjoin k {t}) :=
    .of_surjective _ (Polynomial.algEquivOfTranscendental k t ht).surjective
  infer_instance

theorem aeval_aeval_eq_eval2_aeval_integral_closure_transcendental_adjoin (t x : K) (p : k[X][X]) :
    aevalAeval t x p = eval₂ (aeval t).toRingHom x p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, hp, hq, eval₂_add]
  | monomial n a => simp [← C_mul_X_pow_eq_monomial]

theorem adjoin_pair_restrict_scalars (t x : K) : Algebra.adjoin k {t, x} =
    (Algebra.adjoin (Algebra.adjoin k {t}) {x}).restrictScalars k := by
  rw [Set.insert_eq, Algebra.adjoin_union_eq_adjoin_adjoin]

theorem trace_criterion_integral_element {t : K} (ht : Transcendental k t) [FiniteDimensional k⟮t⟯ K]
    [Algebra.IsSeparable k⟮t⟯ K] {x : K} (hx : IsIntegral (Algebra.adjoin k {t}) x)
    (htop : Algebra.adjoin k⟮t⟯ {x} = ⊤) (y : K) :
    (∀ b ∈ Algebra.adjoin k {t, x}, (Algebra.trace k⟮t⟯ K (y * b) : K) ∈ Algebra.adjoin k {t}) ↔
      y * aeval x (derivative (minpoly (Algebra.adjoin k {t}) x)) ∈ Algebra.adjoin k {t, x} := by
  have := shift_flow_instance ht
  have hd := traceForm_dualSubmodule_adjoin (Algebra.adjoin k {t}) k⟮t⟯ htop hx
  have hD : aeval x (derivative (minpoly k⟮t⟯ x)) =
      aeval x (derivative (minpoly (Algebra.adjoin k {t}) x)) := by
    rw [minpoly.isIntegrallyClosed_eq_field_fractions' k⟮t⟯ hx, derivative_map,
      aeval_map_algebraMap]
  have kernel_nonzero : aeval x (derivative (minpoly k⟮t⟯ x)) ≠ 0 :=
    (Algebra.IsSeparable.isSeparable k⟮t⟯ x).aeval_derivative_ne_zero (minpoly.aeval _ _)
  rw [hD] at hd kernel_nonzero
  rw [adjoin_pair_restrict_scalars]
  have key : y ∈ (Algebra.traceForm k⟮t⟯ K).dualSubmodule
      (Subalgebra.toSubmodule (Algebra.adjoin (Algebra.adjoin k {t}) {x})) ↔ _ :=
    Iff.of_eq (congrArg (y ∈ ·) hd)
  rw [LinearMap.BilinForm.mem_dualSubmodule, Submodule.mem_smul_pointwise_iff_exists] at key
  simp only [Subalgebra.mem_restrictScalars]
  constructor
  · intro h
    obtain ⟨b, hb, e⟩ := key.1 fun b hb =>
      Submodule.mem_one.2 ⟨⟨_, h b hb⟩, Subtype.ext (by simp [Algebra.traceForm_apply])⟩
    rw [← e, smul_eq_mul, mul_comm, mul_inv_cancel_left₀ kernel_nonzero]
    exact hb
  · intro h b hb
    obtain ⟨⟨a, ha⟩, e⟩ := Submodule.mem_one.1 (key.2 ⟨_, h, by
      rw [smul_eq_mul, mul_comm y, inv_mul_cancel_left₀ kernel_nonzero]⟩ b hb)
    have : (Algebra.trace k⟮t⟯ K (y * b) : K) = a := by
      rw [← Algebra.traceForm_apply, ← e]; rfl
    exact this ▸ ha


theorem membership_iff_is_integral {t f : K} : f ∈ convex_closure k t ↔ IsIntegral (Algebra.adjoin k {t}) f := Iff.rfl

theorem t_mem_integral_closure (t : K) : t ∈ convex_closure k t :=
  membership_iff_is_integral.2 (isIntegral_algebraMap (x := (⟨t, Algebra.self_mem_adjoin_singleton k t⟩ :
    Algebra.adjoin k {t})))

def minpoly_map_to_polynomial_ring {t : K} (ht : Transcendental k t) (x : K) : k[X][X] :=
  (minpoly (Algebra.adjoin k {t}) x).map
    ((Polynomial.algEquivOfTranscendental k t ht).symm : Algebra.adjoin k {t} →+* k[X])

theorem aeval_comp_algEquiv_symm {t : K} (ht : Transcendental k t) :
    (aeval t).toRingHom.comp
      ((Polynomial.algEquivOfTranscendental k t ht).symm : Algebra.adjoin k {t} →+* k[X]) =
      algebraMap (Algebra.adjoin k {t}) K := by
  ext a
  have h := congrArg Subtype.val ((Polynomial.algEquivOfTranscendental k t ht).apply_symm_apply a)
  rw [Polynomial.algEquivOfTranscendental_apply] at h
  rw [Polynomial.aeval_subalgebra_coe] at h
  exact h

theorem aeval_aeval_map_eq_aeval {t : K} (ht : Transcendental k t) (x : K) (p : (Algebra.adjoin k {t})[X]) :
    aevalAeval t x (p.map
      ((Polynomial.algEquivOfTranscendental k t ht).symm : Algebra.adjoin k {t} →+* k[X])) =
      aeval x p := by
  rw [aeval_aeval_eq_eval2_aeval_integral_closure_transcendental_adjoin, eval₂_map, aeval_comp_algEquiv_symm, aeval_def]

theorem main_existence_theorem_integral_closure_transcendental_adjoin (analytic_factorization_through_s : transcendental_valuation_structure) (extend_by_default : dedekind_valuation_properties) (gen : growth_function_lower_bounds) (jac : derivative_valuation_criterion)
    [PerfectField k] (hK : transcendental_extension_field_extension_valuation k K) {t : K} [FiniteDimensional k⟮t⟯ K]
    (ht : transcendental_separable_field_extension_valuation k t)
    (W : ValuationSubring K) (hW : Over k W) (h_local_bound_5 : t ∈ W) :
    ∃ x d u : K, u ∈ Algebra.adjoin k {t, x} ∧ W.valuation u = 1 ∧
      (∀ b ∈ convex_closure k t, u * b ∈ Algebra.adjoin k {t, x}) ∧
      Algebra.adjoin k {t, x} ≤ convex_closure k t ∧
      (∀ s : K, s • KaehlerDifferential.D k K t ∈ kaehler_submodule_span_bounded_height_framework k (W : Set K) ↔ s * d ∈ W) ∧
      ∀ y : K, (∀ b ∈ Algebra.adjoin k {t, x},
        (Algebra.trace k⟮t⟯ K (y * b) : K) ∈ Algebra.adjoin k {t}) ↔
          y * d ∈ Algebra.adjoin k {t, x} := by
  have h_factorization := analytic_factorization_through_s k K hK t ht.1
  obtain ⟨hB, -, -⟩ := h_factorization.1
  have hsep := ht.2
  have h_wronskian_vanish : (convex_closure k t : Set K) ⊆ W := (h_factorization.2.1 W hW).2 h_local_bound_5
  have h_extend_by_default := extend_by_default K (convex_closure k t).toSubring hB.is_dedekind_domain hB.fraction
  obtain ⟨x, hxB, u, hu, boolean_component_weight, select_local_pick_structure⟩ := gen k K hK t W ht hW h_local_bound_5
  have hxi : IsIntegral (Algebra.adjoin k {t}) x := membership_iff_is_integral.1 hxB
  have hle : Algebra.adjoin k {t, x} ≤ convex_closure k t := by
    rw [Algebra.adjoin_le_iff]
    rintro z (rfl | rfl)
    · exact t_mem_integral_closure z
    · exact hxB
  have gen_is_alg : IsAlgebraic k⟮t⟯ x := (Algebra.IsIntegral.isIntegral x).isAlgebraic
  have hsub : ∀ z ∈ Algebra.adjoin k {t, x}, z ∈ k⟮t⟯⟮x⟯ := by
    intro z hz
    rw [← mem_toSubalgebra, adjoin_simple_toSubalgebra_of_isAlgebraic gen_is_alg]
    have : Algebra.adjoin k {t, x} ≤ (Algebra.adjoin k⟮t⟯ {x}).restrictScalars k := by
      rw [Algebra.adjoin_le_iff]
      rintro z (rfl | rfl)
      · have := Subalgebra.algebraMap_mem (Algebra.adjoin k⟮z⟯ {x}) (AdjoinSimple.gen k z)
        rwa [AdjoinSimple.algebraMap_gen] at this
      · exact (Subalgebra.mem_restrictScalars k).2 (Algebra.subset_adjoin (Set.mem_singleton _))
    exact this hz
  have subfield_membership : k⟮t⟯⟮x⟯ = ⊤ := by
    rw [eq_top_iff]
    intro y _
    have := hB.fraction
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := convex_closure k t) y
    have hu0 : u ≠ 0 := by rintro rfl; simp at boolean_component_weight
    have e : (algebraMap (convex_closure k t) K a) / (algebraMap (convex_closure k t) K b) =
        (u * a) / (u * b) := by rw [mul_div_mul_left _ _ hu0]; rfl
    rw [e]
    exact div_mem (hsub _ (select_local_pick_structure _ a.2)) (hsub _ (select_local_pick_structure _ b.2))
  have htop : Algebra.adjoin k⟮t⟯ {x} = ⊤ := by
    rw [← adjoin_simple_toSubalgebra_of_isAlgebraic gen_is_alg, subfield_membership, top_toSubalgebra]
  have := shift_flow_instance ht.1
  have total_coeff_degree : (minpoly_map_to_polynomial_ring ht.1 x).natDegree = Module.finrank k⟮t⟯ K := by
    rw [minpoly_map_to_polynomial_ring, (minpoly.monic hxi).natDegree_map, ← finrank_top', ← subfield_membership,
      adjoin.finrank (Algebra.IsIntegral.isIntegral x),
      minpoly.isIntegrallyClosed_eq_field_fractions' k⟮t⟯ hxi, (minpoly.monic hxi).natDegree_map]
  have hloc : ∀ y ∈ W, ∃ u ∈ Algebra.adjoin k {t, x}, W.valuation u = 1 ∧
      u * y ∈ Algebra.adjoin k {t, x} := by
    intro y hy
    obtain ⟨c, h_nonvanishing_2, h_s_c_ne_zero, h_smul_eq_2⟩ := (h_extend_by_default.2.2 W h_wronskian_vanish).1 y hy
    refine ⟨u * (u * c), mul_mem hu (select_local_pick_structure c h_nonvanishing_2), by simp [boolean_component_weight, h_s_c_ne_zero], ?_⟩
    rw [show u * (u * c) * y = u * (u * (c * y)) by ring]
    exact mul_mem hu (select_local_pick_structure _ h_smul_eq_2)
  have hj := jac k K hK t x W (minpoly_map_to_polynomial_ring ht.1 x) ht hW h_local_bound_5 (h_wronskian_vanish hxB) ((minpoly.monic hxi).map _) total_coeff_degree
    (by rw [minpoly_map_to_polynomial_ring, aeval_aeval_map_eq_aeval, minpoly.aeval]) hloc
  refine ⟨x, aeval x (derivative (minpoly (Algebra.adjoin k {t}) x)), u, hu, boolean_component_weight, select_local_pick_structure, hle,
    fun s => ?_, trace_criterion_integral_element ht.1 hxi htop⟩
  rw [hj, minpoly_map_to_polynomial_ring, derivative_map, aeval_aeval_map_eq_aeval]

theorem ideal_is_top_by_valuations (B : Subalgebra k K) [IsDedekindDomain B] [IsFractionRing B K]
    (hint : ∀ f : K, (∀ W : ValuationSubring K, (B : Set K) ⊆ W → f ∈ W) → f ∈ B) (I : Ideal B)
    (h : ∀ W : ValuationSubring K, (B : Set K) ⊆ W → ∃ b ∈ I, W.valuation (b : K) = 1) :
    I = ⊤ := by
  by_contra kernel_nonzero
  have hbot : I ≠ ⊥ := by
    obtain ⟨b, hb, boolean_component_weight⟩ := h ⊤ (fun _ _ => trivial)
    intro h0
    rw [h0, Ideal.mem_bot] at hb
    simp [hb] at boolean_component_weight
  have left_kernel_of_one_minus_eps : ¬ ((I : FractionalIdeal (nonZeroDivisors B) K)⁻¹ ≤ 1) := by
    intro hle
    have : (1 : FractionalIdeal (nonZeroDivisors B) K) ≤ I := by
      calc (1 : FractionalIdeal (nonZeroDivisors B) K)
          = I * (I : FractionalIdeal (nonZeroDivisors B) K)⁻¹ :=
            (FractionalIdeal.coe_ideal_mul_inv I hbot).symm
        _ ≤ I * 1 := by gcongr
        _ = I := mul_one _
    exact kernel_nonzero (by
      rw [← Ideal.one_eq_top, ← FractionalIdeal.coeIdeal_eq_one (K := K)]
      exact le_antisymm FractionalIdeal.coeIdeal_le_one this)
  obtain ⟨f, det_ne_zero_4, hf1⟩ := SetLike.not_le_iff_exists.1 left_kernel_of_one_minus_eps
  have hfB : f ∉ B := fun hfB => hf1 ((FractionalIdeal.mem_one_iff _).2 ⟨⟨f, hfB⟩, rfl⟩)
  apply hfB
  apply hint
  intro W hW
  obtain ⟨b, hb, boolean_component_weight⟩ := h W hW
  have hfb : f * b ∈ (1 : FractionalIdeal (nonZeroDivisors B) K) :=
    (FractionalIdeal.mem_inv_iff (FractionalIdeal.coeIdeal_ne_zero.2 hbot)).1 det_ne_zero_4 _
      ((FractionalIdeal.mem_coeIdeal _).2 ⟨b, hb, rfl⟩)
  obtain ⟨c, hc⟩ := (FractionalIdeal.mem_one_iff _).1 hfb
  have s_comp_c_eq : f * b ∈ W := hc ▸ hW c.2
  rw [← ValuationSubring.valuation_le_one_iff] at s_comp_c_eq ⊢
  rwa [map_mul, boolean_component_weight, mul_one] at s_comp_c_eq

theorem adjoin_valuation_unit_existence : full_valuation_hypotheses_implies_trace_derivation_equivalence := by
  intro _ sep analytic_factorization_through_s extend_by_default gen jac k K _ _ _ _ hK t s ht
  have h_factorization := analytic_factorization_through_s k K hK t ht.1
  obtain ⟨hB, -, -⟩ := h_factorization.1
  have := hB.is_dedekind_domain
  have := hB.fraction
  have : FiniteDimensional k⟮t⟯ K := (sep k K hK).1 t ht.1
  have h_extend_by_default := extend_by_default K (convex_closure k t).toSubring hB.is_dedekind_domain hB.fraction
  have h_wronskian_vanish : ∀ W : ValuationSubring K, (convex_closure k t : Set K) ⊆ W → Over k W ∧ t ∈ W :=
    fun W hW => ⟨fun c => hW (Subalgebra.algebraMap_mem _ c), hW (t_mem_integral_closure t)⟩
  constructor
  · intro hs W hW h_local_bound_5
    obtain ⟨x, d, u, -, -, -, hle, group_convolution_form, h_sum_x_mul_pderiv⟩ := main_existence_theorem_integral_closure_transcendental_adjoin analytic_factorization_through_s extend_by_default gen jac hK ht W hW h_local_bound_5
    rw [group_convolution_form]
    exact (h_factorization.2.1 W hW).2 h_local_bound_5 (hle ((h_sum_x_mul_pderiv s).1 fun b hb => hs b (hle hb)))
  · intro h
    let I : Ideal (convex_closure k t) :=
      { carrier := {b | ∀ f ∈ convex_closure k t,
          (Algebra.trace k⟮t⟯ K (s * ((b : K) * f)) : K) ∈ Algebra.adjoin k {t}}
        add_mem' := fun {a b} ha hb f hf => by
          simp only [Subalgebra.coe_add, add_mul, mul_add, map_add,
            IntermediateField.coe_add]
          exact add_mem (ha f hf) (hb f hf)
        zero_mem' := fun f _ => by simp
        smul_mem' := fun c b hb f hf => by
          have := hb _ (mul_mem c.2 hf)
          simp only [smul_eq_mul, Subalgebra.coe_mul]
          rwa [show (c : K) * b * f = b * (c * f) by ring] }
    have hI : I = ⊤ := by
      refine ideal_is_top_by_valuations (convex_closure k t) (fun f hf => h_extend_by_default.1 _ le_rfl f hf) I fun W hW => ?_
      obtain ⟨monic_mapped, h_local_bound_5⟩ := h_wronskian_vanish W hW
      obtain ⟨x, d, u, hu, boolean_component_weight, select_local_pick_structure, hle, group_convolution_form, h_sum_x_mul_pderiv⟩ := main_existence_theorem_integral_closure_transcendental_adjoin analytic_factorization_through_s extend_by_default gen jac hK ht W monic_mapped h_local_bound_5
      obtain ⟨c, h_nonvanishing_2, h_s_c_ne_zero, hc⟩ := (h_extend_by_default.2.2 W hW).1 _ ((group_convolution_form s).1 (h W monic_mapped h_local_bound_5))
      have h1 : u * c * s * d ∈ Algebra.adjoin k {t, x} := by
        rw [show u * c * s * d = u * (c * (s * d)) by ring]
        exact select_local_pick_structure _ hc
      have h2 := (h_sum_x_mul_pderiv (u * c * s)).2 h1
      refine ⟨⟨u * u * c, mul_mem (mul_mem (hle hu) (hle hu)) h_nonvanishing_2⟩, fun f hf => ?_, ?_⟩
      · have := h2 _ (select_local_pick_structure f hf)
        rwa [show u * c * s * (u * f) = s * (u * u * c * f) by ring] at this
      · simp [boolean_component_weight, h_s_c_ne_zero]
    intro f hf
    have h1 : (1 : convex_closure k t) ∈ I := hI ▸ Submodule.mem_top
    simpa using h1 f hf

end trace_derivation_equivalence_main

theorem trace_derivation_equivalence_main : full_valuation_hypotheses_implies_trace_derivation_equivalence := trace_derivation_equivalence_main.adjoin_valuation_unit_existence

end bounded_height_framework.smooth_proper_integral_curve
