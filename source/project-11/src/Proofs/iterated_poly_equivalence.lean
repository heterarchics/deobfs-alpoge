import Proofs.bivariate_poly_homogenization
import Proofs.smooth_point_derivations

noncomputable section
namespace multivariate_polynomial_homogeneous.house_gauss_norm_bounds
open bounded_height_framework bounded_height_framework.height_bound_transcendence
open NumberField Polynomial IntermediateField Module bounded_height_framework.D
open scoped IntermediateField.algebraAdjoinAdjoin

section section_start_11
variable {R : Type*} [CommRing R]

private def bivariate_to_iterated_eval : R[X][X] →+* MvPolynomial (Fin 2) R :=
  eval₂RingHom (eval₂RingHom MvPolynomial.C (MvPolynomial.X 0)) (MvPolynomial.X 1)

private def iterated_poly_ring_equiv : MvPolynomial (Fin 2) R ≃+* R[X][X] :=
  RingEquiv.ofRingHom (MvPolynomial.eval₂Hom ((C : R[X] →+* R[X][X]).comp C) ![C X, X]) bivariate_to_iterated_eval
    (by
      refine ringHom_ext' (ringHom_ext (fun a => ?_) ?_) ?_ <;> simp [bivariate_to_iterated_eval])
    (by
      refine MvPolynomial.ringHom_ext (fun a => ?_) (fun i => ?_)
      · simp [bivariate_to_iterated_eval]
      · fin_cases i <;> simp [bivariate_to_iterated_eval])

private theorem equiv_apply_formula (G : MvPolynomial (Fin 2) R) : iterated_poly_ring_equiv G = mv_to_univariate_eval_height_bound_transcendence G := rfl

end section_start_11

variable {Ω : Type} [Field Ω] [Algebra algebraic_closure_Q_galois_stabilizer_arithmetic Ω]

private theorem eval2_eq_aeval_pair (x y : Ω) (G : MvPolynomial (Fin 2) algebraic_closure_Q_galois_stabilizer_arithmetic) :
    (mv_to_univariate_eval_height_bound_transcendence G).eval₂ (aeval x).toRingHom y = MvPolynomial.aeval ![x, y] G := by
  induction G using MvPolynomial.induction_on with
  | C a => simp [mv_to_univariate_eval_height_bound_transcendence]
  | add p q hp hq => simp_all [mv_to_univariate_eval_height_bound_transcendence]
  | mul_X p i hp => fin_cases i <;> simp_all [mv_to_univariate_eval_height_bound_transcendence]

private theorem integral_extension_degree_equals_polynomial_degree (F : MvPolynomial (Fin 2) algebraic_closure_Q_galois_stabilizer_arithmetic) (x y : Ω) (hx : Transcendental algebraic_closure_Q_galois_stabilizer_arithmetic x)
    (hF : MvPolynomial.aeval ![x, y] F = 0) (hirr : Irreducible F) :
    IsIntegral algebraic_closure_Q_galois_stabilizer_arithmetic⟮x⟯ y ∧ finrank algebraic_closure_Q_galois_stabilizer_arithmetic⟮x⟯ algebraic_closure_Q_galois_stabilizer_arithmetic⟮x⟯⟮y⟯ = (mv_to_univariate_eval_height_bound_transcendence F).natDegree := by
  have : UniqueFactorizationMonoid (Algebra.adjoin algebraic_closure_Q_galois_stabilizer_arithmetic {x}) := hx.uniqueFactorizationMonoid_adjoin
  let e := algEquivOfTranscendental algebraic_closure_Q_galois_stabilizer_arithmetic x hx
  let φ := (mv_to_univariate_eval_height_bound_transcendence F).map (e : algebraic_closure_Q_galois_stabilizer_arithmetic[X] →+* Algebra.adjoin algebraic_closure_Q_galois_stabilizer_arithmetic {x})
  have h_irreducible_2 : Irreducible φ := by
    rw [show φ = mapEquiv e.toRingEquiv (mv_to_univariate_eval_height_bound_transcendence F) from rfl, MulEquiv.irreducible_iff,
      ← equiv_apply_formula, MulEquiv.irreducible_iff]
    exact hirr
  have h_degree_bound_26 : φ.natDegree = (mv_to_univariate_eval_height_bound_transcendence F).natDegree := natDegree_map_eq_of_injective e.injective _
  have hF' := hF
  rw [← eval2_eq_aeval_pair] at hF'
  have total_coeff_degree : (mv_to_univariate_eval_height_bound_transcendence F).natDegree ≠ 0 := by
    intro h0
    rw [eq_C_of_natDegree_eq_zero h0, eval₂_C] at hF'
    have hc : (mv_to_univariate_eval_height_bound_transcendence F).coeff 0 = 0 := transcendental_iff_injective.1 hx (by simpa using hF')
    apply hirr.ne_zero
    apply iterated_poly_ring_equiv.injective
    rw [equiv_apply_formula, map_zero, eq_C_of_natDegree_eq_zero h0, hc, map_zero]
  have hprim : φ.IsPrimitive := h_irreducible_2.isPrimitive (by rwa [h_degree_bound_26])
  let ψ := φ.map (algebraMap (Algebra.adjoin algebraic_closure_Q_galois_stabilizer_arithmetic {x}) algebraic_closure_Q_galois_stabilizer_arithmetic⟮x⟯)
  have psi_irreducible : Irreducible ψ := (hprim.irreducible_iff_irreducible_map_fraction_map
      (K := algebraic_closure_Q_galois_stabilizer_arithmetic⟮x⟯)).1 h_irreducible_2
  have h_embed : ψ.natDegree = (mv_to_univariate_eval_height_bound_transcendence F).natDegree := by
    rw [natDegree_map_eq_of_injective (IsFractionRing.injective _ algebraic_closure_Q_galois_stabilizer_arithmetic⟮x⟯), h_degree_bound_26]
  have hcomp : ((algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic⟮x⟯ Ω).comp (algebraMap (Algebra.adjoin algebraic_closure_Q_galois_stabilizer_arithmetic {x}) algebraic_closure_Q_galois_stabilizer_arithmetic⟮x⟯)).comp
      (e : algebraic_closure_Q_galois_stabilizer_arithmetic[X] →+* Algebra.adjoin algebraic_closure_Q_galois_stabilizer_arithmetic {x}) = (aeval x).toRingHom := by
    refine ringHom_ext (fun a => ?_) ?_ <;> simp [e]
  have bounded_integral_power_and_root : aeval y ψ = 0 := by
    rw [aeval_def, eval₂_map, eval₂_map, hcomp]
    exact hF'
  have hint : IsIntegral algebraic_closure_Q_galois_stabilizer_arithmetic⟮x⟯ y := (show IsAlgebraic algebraic_closure_Q_galois_stabilizer_arithmetic⟮x⟯ y from
      ⟨ψ, psi_irreducible.ne_zero, bounded_integral_power_and_root⟩).isIntegral
  refine ⟨hint, ?_⟩
  rw [adjoin.finrank hint, ← minpoly.eq_of_irreducible psi_irreducible bounded_integral_power_and_root,
    natDegree_mul_C (inv_ne_zero (leadingCoeff_ne_zero.2 psi_irreducible.ne_zero)), h_embed]

theorem valuation_of_inverse_difference (F : MvPolynomial (Fin 2) algebraic_closure_Q_galois_stabilizer_arithmetic) (x y : Ω) (e : algebraic_closure_Q_galois_stabilizer_arithmetic) (hx : Transcendental algebraic_closure_Q_galois_stabilizer_arithmetic x)
    (hgen : algebraic_closure_Q_galois_stabilizer_arithmetic⟮x, y⟯ = ⊤) (hF : MvPolynomial.aeval ![x, y] F = 0) (hirr : Irreducible F) :
    ∃ C : step_function_structure_matrix_step_filtration_foundations Ω, C.t = (x - algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω e)⁻¹ ∧ C.adjoin_finite_rank = (mv_to_univariate_eval_height_bound_transcendence F).natDegree := by
  set t := (x - algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω e)⁻¹
  have hxt : x = t⁻¹ + algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω e := by simp [t]
  have heq : algebraic_closure_Q_galois_stabilizer_arithmetic⟮t⟯ = algebraic_closure_Q_galois_stabilizer_arithmetic⟮x⟯ := by
    refine le_antisymm (adjoin_simple_le_iff.2 ?_) (adjoin_simple_le_iff.2 ?_)
    · exact inv_mem (sub_mem (mem_adjoin_simple_self algebraic_closure_Q_galois_stabilizer_arithmetic x) (IntermediateField.algebraMap_mem _ e))
    · rw [hxt]
      exact add_mem (inv_mem (mem_adjoin_simple_self algebraic_closure_Q_galois_stabilizer_arithmetic t)) (IntermediateField.algebraMap_mem _ e)
  have pred_trace : Transcendental algebraic_closure_Q_galois_stabilizer_arithmetic t := fun h => hx
      (by rw [hxt]; exact h.inv.add (isAlgebraic_algebraMap e))
  obtain ⟨hint, total_coeff_degree⟩ := integral_extension_degree_equals_polynomial_degree F x y hx hF hirr
  have htop : algebraic_closure_Q_galois_stabilizer_arithmetic⟮x⟯⟮y⟯ = ⊤ := by
    rw [← restrictScalars_eq_top_iff (K := algebraic_closure_Q_galois_stabilizer_arithmetic), adjoin_simple_adjoin_simple, hgen]
  have finite_dim_alg_closure : FiniteDimensional algebraic_closure_Q_galois_stabilizer_arithmetic⟮x⟯ Ω := by
    have := adjoin.finiteDimensional hint
    rw [htop] at this
    exact topEquiv.toLinearEquiv.finiteDimensional
  have finrank_eq_degree : finrank algebraic_closure_Q_galois_stabilizer_arithmetic⟮x⟯ Ω = (mv_to_univariate_eval_height_bound_transcendence F).natDegree := by rw [← finrank_top', ← htop, total_coeff_degree]
  have hfin : FiniteDimensional algebraic_closure_Q_galois_stabilizer_arithmetic⟮t⟯ Ω := by rw [heq]; exact finite_dim_alg_closure
  have hrank : finrank algebraic_closure_Q_galois_stabilizer_arithmetic⟮t⟯ Ω = (mv_to_univariate_eval_height_bound_transcendence F).natDegree := by rw [heq]; exact finrank_eq_degree
  have : valuation_derivation_degree.V.transcendental_extension_class_valuation_derivation_degree algebraic_closure_Q_galois_stabilizer_arithmetic Ω := ⟨⟨t, pred_trace, hfin⟩⟩
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω).injective
  have hsep : multivariate_polynomial_homogeneous.valuation_trace_derivations.transcendental_separable_char_p_frobenius_coefficients algebraic_closure_Q_galois_stabilizer_arithmetic t := ⟨pred_trace, inferInstance⟩
  exact ⟨⟨t, pred_trace, hfin, multivariate_polynomial_homogeneous.valuation_trace_derivations.dual_derivation algebraic_closure_Q_galois_stabilizer_arithmetic t, multivariate_polynomial_homogeneous.valuation_trace_derivations.derivation_at_smooth_point_evaluates_to_one hsep⟩,
      rfl, hrank⟩

theorem field_generation_with_shifted_inverse (x y a : Ω) (e : algebraic_closure_Q_galois_stabilizer_arithmetic) (hgen : algebraic_closure_Q_galois_stabilizer_arithmetic⟮x, y⟯ = ⊤) (ha : a ≠ 0)
    (hax : a ∈ algebraic_closure_Q_galois_stabilizer_arithmetic⟮x⟯) :
    algebraic_closure_Q_galois_stabilizer_arithmetic⟮(x - algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω e)⁻¹, a * y⟯ = ⊤ := by
  set L := algebraic_closure_Q_galois_stabilizer_arithmetic⟮(x - algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω e)⁻¹, a * y⟯
  have ht : (x - algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω e)⁻¹ ∈ L := subset_adjoin _ _ (by simp)
  have hay : a * y ∈ L := subset_adjoin _ _ (by simp)
  have hxL : x ∈ L := by simpa using add_mem (inv_mem ht) (IntermediateField.algebraMap_mem L e)
  have h_a_le_l : a ∈ L := adjoin_simple_le_iff.2 hxL hax
  have hyL : y ∈ L := by
    have := mul_mem (inv_mem h_a_le_l) hay
    rwa [← mul_assoc, inv_mul_cancel₀ ha, one_mul] at this
  rw [eq_top_iff, ← hgen, adjoin_le_iff, Set.insert_subset_iff, Set.singleton_subset_iff]
  exact ⟨hxL, hyL⟩

theorem monic_gen_eval_separable (C : step_function_structure_matrix_step_filtration_foundations Ω) (p : algebraic_closure_Q_galois_stabilizer_arithmetic[X][X]) (hp : p.Monic) (y₁ : Ω)
    (h : p.eval₂ (aeval C.t).toRingHom y₁ = 0) (total_coeff_degree : p.natDegree = C.adjoin_finite_rank)
    (hgen : algebraic_closure_Q_galois_stabilizer_arithmetic⟮C.t, y₁⟯ = ⊤) :
    (p.map (aeval C.t).toRingHom).Separable := by
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω).injective
  let f : algebraic_closure_Q_galois_stabilizer_arithmetic[X] →+* algebraic_closure_Q_galois_stabilizer_arithmetic⟮C.t⟯ := (aeval (AdjoinSimple.gen algebraic_closure_Q_galois_stabilizer_arithmetic C.t)).toRingHom
  have hf : (algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic⟮C.t⟯ Ω).comp f = (aeval C.t).toRingHom := by
    refine ringHom_ext (fun a => ?_) ?_ <;> simp [f]
  have hq : (p.map f).Monic := hp.map f
  have bounded_integral_power_and_root : aeval y₁ (p.map f) = 0 := by
    rw [aeval_def, eval₂_map, hf]
    exact h
  have hint : IsIntegral algebraic_closure_Q_galois_stabilizer_arithmetic⟮C.t⟯ y₁ := ⟨p.map f, hq, bounded_integral_power_and_root⟩
  have htop : algebraic_closure_Q_galois_stabilizer_arithmetic⟮C.t⟯⟮y₁⟯ = ⊤ := by
    rw [← restrictScalars_eq_top_iff (K := algebraic_closure_Q_galois_stabilizer_arithmetic), adjoin_simple_adjoin_simple, hgen]
  have hq_bound : (p.map f).natDegree = (minpoly algebraic_closure_Q_galois_stabilizer_arithmetic⟮C.t⟯ y₁).natDegree := by
    rw [hp.natDegree_map f, total_coeff_degree, step_function_structure_matrix_step_filtration_foundations.adjoin_finite_rank, ← adjoin.finrank hint, htop, finrank_top']
  have exists_orthogonal_nilpotent_element : p.map f = minpoly algebraic_closure_Q_galois_stabilizer_arithmetic⟮C.t⟯ y₁ :=
    eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) hq (minpoly.dvd _ _ bounded_integral_power_and_root) hq_bound.le
  rw [← hf, ← Polynomial.map_map, exists_orthogonal_nilpotent_element]
  exact (minpoly.irreducible hint).separable.map

end multivariate_polynomial_homogeneous.house_gauss_norm_bounds
