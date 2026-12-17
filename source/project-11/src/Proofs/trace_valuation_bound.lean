import Proofs.valuation_poly_approximation

section

noncomputable section

open valuation_derivation_degree.V IntermediateField Polynomial
open scoped WithZero

namespace multivariate_polynomial_homogeneous.valuation_trace_derivations

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [transcendental_extension_class_valuation_derivation_degree k F]

theorem trace_valuation_bound_char_p_frobenius_coefficients {x : F} [transcendental_extension_class_valuation_derivation_degree k k⟮x⟯] (w : k⟮x⟯) (hwK : transcendental_separable_char_p_frobenius_coefficients k w)
    (h_aeval_eq_map : transcendental_separable_char_p_frobenius_coefficients k (w : F)) (b : place_type_measure_minkowski_constructions k k⟮x⟯) (hb : b.to_fin_conversion w = 1) (h : F)
    (hh : ∀ Q : place_type_measure_minkowski_constructions k F, (field_extension_with_base_equiv.linear_2 (IntermediateField.val k⟮x⟯)).project_x Q = b →
      Q.1 (h * dual_derivation k Q.u (w : F)) ≤ 1) :
    b.1 (Algebra.trace k⟮x⟯ F h) ≤ 1 := by
  classical
  clear hwK
  change ∀ Q : place_type_measure_minkowski_constructions k F, (adjoin_simple_to_algebraic_closure x).project_x Q = b → _ at hh
  set m := adjoin_simple_to_algebraic_closure (k := k) x
  set S := (m.mmap_fiber_finite b).toFinset
  have hS : ∀ {Q}, Q ∈ S ↔ m.project_x Q = b := (m.mmap_fiber_finite b).mem_toFinset
  obtain ⟨c, hc⟩ : ∃ c : place_type_measure_minkowski_constructions k F → k, Set.InjOn c S := by
    let ι := Infinite.natEmbedding k
    refine ⟨fun Q => if h : Q ∈ S then ι (S.equivFin ⟨Q, h⟩) else 0, fun Q hQ Q' hQ' e => ?_⟩
    simp only [Finset.mem_coe] at hQ hQ'
    simp only [hQ, hQ', ↓reduceDIte] at e
    exact congrArg Subtype.val (S.equivFin.injective (Fin.ext (ι.injective e)))
  obtain ⟨y, hy⟩ := approx S (fun Q => algebraMap k F (c Q)) fun _ => -1
  have hy' : ∀ Q, m.project_x Q = b → Q.1 (y - algebraMap k F (c Q)) = WithZero.exp (-1) :=
    fun Q hQ => hy Q (hS.2 hQ)
  obtain ⟨hG, total_coeff_degree⟩ := minpoly_coefficients_and_degree b hc hy'
  have htop := adjoin_singleton_is_top_char_p_frobenius_coefficients b hc hy'
  have : FiniteDimensional k⟮x⟯ F := instance_inference_lemma_2 m
  have : Algebra.IsSeparable k⟮x⟯ F := by
    have hle : k⟮(w : F)⟯ ≤ k⟮x⟯ := IntermediateField.adjoin_simple_le_iff.2 w.2
    let := (IntermediateField.inclusion hle).toRingHom.toAlgebra
    have : IsScalarTower k⟮(w : F)⟯ k⟮x⟯ F := .of_algebraMap_eq fun _ => rfl
    have := h_aeval_eq_map.2
    exact Algebra.isSeparable_tower_top_of_isSeparable k⟮(w : F)⟯ k⟮x⟯ F
  have hyi : IsIntegral k⟮x⟯ y := .of_finite _ _
  set G := minpoly k⟮x⟯ y
  set g' := aeval y (derivative G)
  have hg0 : g' ≠ 0 := (Algebra.IsSeparable.isSeparable k⟮x⟯ y).aeval_derivative_ne_zero
    (minpoly.aeval _ _)
  have hreg : ∀ Q, m.project_x Q = b → Q.1 (g' * h) ≤ 1 := fun Q hQ => by
    have hu := unit_of_regular_function_is_smooth Q
    have hδ : dual_derivation k Q.u ≠ 0 := fun e => by
      have := derivation_at_smooth_point_evaluates_to_one hu
      rw [e] at this
      simp at this
    have hyc : Q.to_fin_conversion (y - algebraMap k F (c Q)) = 1 := by
      rw [valuation_component_from_exp_value (hy' Q hQ)]
      rfl
    have h_nu_exists : Q.1 (dual_derivation k Q.u y) = 1 := by
      have := (derivation_of_unit_nonzero_val hδ Q hyc).2
      rwa [map_sub, Derivation.map_algebraMap, sub_zero, derivation_at_smooth_point_evaluates_to_one hu, map_one] at this
    have key := derivation_valuation_bound_char_p_frobenius_coefficients h_aeval_eq_map Q (by rw [hQ]; exact hb) (p := G)
      (by rw [hQ]; exact hG) (valuation_le_one_from_eq b hy' Q hQ) (minpoly.aeval _ _)
    rw [map_mul, h_nu_exists, mul_one] at key
    calc Q.1 (g' * h) = Q.1 g' * Q.1 h := map_mul _ _ _
      _ ≤ Q.1 (dual_derivation k Q.u (w : F)) * Q.1 h := mul_le_mul' key le_rfl
      _ = Q.1 (h * dual_derivation k Q.u (w : F)) := by rw [map_mul, mul_comm]
      _ ≤ 1 := hh Q hQ
  set O := b.1.valuationSubring
  let : Algebra O F := ((algebraMap k⟮x⟯ F).comp (algebraMap O k⟮x⟯)).toAlgebra
  have : IsScalarTower O k⟮x⟯ F := .of_algebraMap_eq fun _ => rfl
  have hlift : ∀ p : k⟮x⟯[X], (∀ i, b.1 (p.coeff i) ≤ 1) → p ∈ lifts (algebraMap O k⟮x⟯) :=
    fun p hp => (lifts_iff_coeff_lifts p).2 fun n => ⟨⟨p.coeff n, hp n⟩, rfl⟩
  obtain ⟨q, hq, -, hqm⟩ := lifts_and_natDegree_eq_and_monic (hlift G hG) (minpoly.monic hyi)
  have h_key_input : IsIntegral O y :=
    ⟨q, hqm, by rw [← aeval_def, ← aeval_map_algebraMap k⟮x⟯, hq, minpoly.aeval]⟩
  have hz : g' * h ∈ Algebra.adjoin O {y} := by
    obtain ⟨p, hp⟩ : g' * h ∈ (aeval y : k⟮x⟯[X] →ₐ[k⟮x⟯] F).range := by
      rw [← Algebra.adjoin_singleton_eq_range_aeval, htop]
      trivial
    have hr : aeval y (p %ₘ G) = g' * h := by
      rw [aeval_modByMonic_eq_self_of_root (minpoly.aeval _ _)]
      exact hp
    have h_r_bound : ((p %ₘ G).natDegree : ℤ) < m.field_extension_degree := by
      rw [← total_coeff_degree]
      exact_mod_cast natDegree_modByMonic_lt p (minpoly.monic hyi) (minpoly.ne_one _ _)
    obtain ⟨r, hr'⟩ := (mem_lifts _).1 (hlift _ (coeff_valuation_le_one_low_degree b hc hy' h_r_bound
      fun Q hQ => hr ▸ hreg Q hQ))
    rw [Algebra.adjoin_singleton_eq_range_aeval]
    exact ⟨r, by rw [← hr, ← hr', aeval_map_algebraMap]; rfl⟩
  have hmem : h ∈ (Algebra.traceForm k⟮x⟯ F).dualSubmodule
      (Subalgebra.toSubmodule (Algebra.adjoin O {y})) := by
    rw [traceForm_dualSubmodule_adjoin O k⟮x⟯ htop h_key_input, Submodule.mem_smul_pointwise_iff_exists]
    exact ⟨g' * h, hz, by rw [smul_eq_mul, inv_mul_cancel_left₀ hg0]⟩
  obtain ⟨r, hr⟩ := Submodule.mem_one.1
    ((LinearMap.BilinForm.mem_dualSubmodule _).1 hmem 1 (Subalgebra.one_mem _))
  rw [Algebra.traceForm_apply, mul_one] at hr
  rw [← hr]
  exact r.2

end multivariate_polynomial_homogeneous.valuation_trace_derivations
