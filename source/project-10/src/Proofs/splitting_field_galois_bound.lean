module
public import Proofs.relation_polynomial_evaluation

@[expose] public section

noncomputable section
namespace bounded_height_framework.height_bound_implications.algebraic_height_bounds_4
open bounded_height_framework.height_bound_implications.Core MvPolynomial functional_relations_and_evaluation_identities

theorem splitting_field_bound_implies_galois_construction : prop_g_implies_h := by
  intro hS X b₀ b n s d F _ _ x₀ σ t 𝔽 S f R 𝓜 hF hn hP hH hδ hx hζ
  have mon : ∀ y : integral_closure_of_poly_in_alg_closure s, (minpoly (mv_poly_over_int s) y).Monic := fun y => minpoly.monic (integralClosure.isIntegral y)
  obtain ⟨L, fin, gal_action_on_points, card, root, emb⟩ := hS F ((minpoly (mv_poly_over_int s) 𝔽.Θ).map (aeval t).toRingHom)
    ((mon _).map _).ne_zero
  have approx_construction : NumberField L := { to_charZero := inferInstance, to_finiteDimensional := fin }
  obtain ⟨χ₀, hχ₀⟩ : ∃ χ₀ : mv_poly_over_int s →+* ℂ, χ₀ = 𝔽.χ.comp poly_to_integral_closure_map := ⟨_, rfl⟩
  have ring_of_integers_equiv_primitive_recursive_computability : (algebraMap ℚ ℂ).comp (aeval t).toRingHom = χ₀ :=
    MvPolynomial.ringHom_ext (fun a => by rw [eq_intCast, map_intCast, map_intCast]) fun i => by
      rw [hχ₀, RingHom.comp_apply, RingHom.comp_apply, 𝔽.hχ]
      simp
  have eL : (algebraMap L ℂ).comp (aeval fun i => (t i : L)).toRingHom = χ₀ :=
    MvPolynomial.ringHom_ext (fun a => by rw [eq_intCast, map_intCast, map_intCast]) fun i => by
      rw [hχ₀, RingHom.comp_apply, RingHom.comp_apply, 𝔽.hχ]
      simp
  have inj := (algebraMap L ℂ).injective
  have laurent_eval_linear_map : ∀ (q : Polynomial (mv_poly_over_int s)) (y : L),
      algebraMap L ℂ (q.eval₂ (aeval fun i => (t i : L)).toRingHom y) = q.eval₂ χ₀ (algebraMap L ℂ y) := fun q y => by
    rw [Polynomial.hom_eval₂, eL]
  have h_aeval_eq_eval : ∀ q : Polynomial (mv_poly_over_int s), 𝔽.χ (Polynomial.aeval 𝔽.Θ q) = q.eval₂ χ₀ (𝔽.χ 𝔽.Θ) := fun q => by
    rw [Polynomial.aeval_def, Polynomial.hom_eval₂, hχ₀]
  have frame_e_is_root_of_cubic : ∀ z : ℂ, (minpoly (mv_poly_over_int s) 𝔽.Θ).eval₂ χ₀ z = 0 → ∃ y : L, algebraMap L ℂ y = z := fun z hz =>
    ⟨⟨z, root z (by rwa [Polynomial.aeval_def, Polynomial.eval₂_map, ring_of_integers_equiv_primitive_recursive_computability])⟩, rfl⟩
  have kronecker_delta_index : (minpoly (mv_poly_over_int s) 𝔽.Θ).eval₂ χ₀ (𝔽.χ 𝔽.Θ) = 0 := by rw [← h_aeval_eq_eval, minpoly.aeval, map_zero]
  obtain ⟨ϑ, h_threshold_pos⟩ := frame_e_is_root_of_cubic _ kronecker_delta_index
  have weighted_sum_with_log_term : aeval t R.dl ≠ 0 := ne_zero_of_dvd_ne_zero hδ (map_dvd _ R.ne.2)
  have ne : ∀ {P : mv_poly_over_int s}, aeval t P ≠ 0 → χ₀ P ≠ 0 := fun h => ring_of_integers_equiv_primitive_recursive_computability ▸ (map_ne_zero (algebraMap ℚ ℂ)).2 h
  have algebra_map_eq_chi : algebraMap L ℂ (aeval (fun i => (t i : L)) R.dl) = χ₀ R.dl := DFunLike.congr_fun eL _
  have lie_algebra_map_abbrev : aeval (fun i => (t i : L)) R.dl ≠ 0 := fun h => ne weighted_sum_with_log_term (by rw [← algebra_map_eq_chi, h, map_zero])
  have sep := R.sep 𝔽.χ (by have := ne hδ; rwa [hχ₀] at this)
  rw [← hχ₀] at sep
  have cone_correction : (minpoly (mv_poly_over_int s) 𝔽.Θ).eval₂ (aeval fun i => (t i : L)).toRingHom ϑ = 0 :=
    inj (by rw [laurent_eval_linear_map, h_threshold_pos, kronecker_delta_index, map_zero])
  have val : ∀ φ, aeval (fun i => (t i : L)) R.dl * 𝓜.val Empty.elim t ϑ φ =
      (R.el φ).eval₂ (aeval fun i => (t i : L)).toRingHom ϑ := fun φ => by
    rw [auxiliary_structure_system_frame.val, hP.el, hP.dl, eval_rename_map_eq_eval, eval_rename_pointwise_identity, mul_div_cancel₀ _ lie_algebra_map_abbrev]
  have h_integral_closure_property : ∀ φ (y : integral_closure_of_poly_in_alg_closure s) (g : ℤ), (g : algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s) * f φ = y →
      g * algebraMap L ℂ (𝓜.val Empty.elim t ϑ φ) = 𝔽.χ y := fun φ y g h => by
    have h1 : (g : integral_closure_of_poly_in_alg_closure s) * Polynomial.aeval 𝔽.Θ (R.el φ) = poly_to_integral_closure_map R.dl * y := Subtype.ext (by
      rw [MulMemClass.coe_mul, MulMemClass.coe_mul, SubringClass.coe_intCast, ← R.rel, ← h, mul_left_comm])
    have h2 := congrArg 𝔽.χ h1
    have h3 : 𝔽.χ (poly_to_integral_closure_map R.dl) = χ₀ R.dl := by rw [hχ₀, RingHom.comp_apply]
    rw [map_mul, map_mul, map_intCast, h_aeval_eq_eval, ← h_threshold_pos, ← laurent_eval_linear_map, ← val, map_mul, algebra_map_eq_chi, h3, mul_left_comm] at h2
    exact mul_left_cancel₀ (ne weighted_sum_with_log_term) h2
  have split : ∀ q : Polynomial (mv_poly_over_int s), (∀ z, (q.map χ₀).IsRoot z → ∃ y : L, algebraMap L ℂ y = z) →
      ((q.map (rename .inr).toRingHom).map (mv_eval_with_integer_and_ring_vars Empty.elim fun i => (t i : L))).Splits := fun q h => by
    rw [Polynomial.map_map, aeval_empty_elim_comp_eq_aeval]
    refine Polynomial.Splits.of_splits_map (algebraMap L ℂ) (IsAlgClosed.splits _) fun z hz => h z ?_
    rw [Polynomial.map_map, eL] at hz
    exact Polynomial.isRoot_of_mem_roots hz
  obtain ⟨Γ, hΓ, -, boolean_component_weight⟩ := subring_existence_from_resultant R lie_algebra_map_abbrev.isUnit cone_correction val
  let e : (F →ₐ[ℚ] ℂ) ≃ (F →ₐ[ℚ] L) :=
    { toFun := fun τ => τ.codRestrict L.toSubalgebra (emb τ)
      invFun := fun τ => L.val.comp τ
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  refine ⟨L, inferInstance, approx_construction, gal_action_on_points, σ.trans e, ϑ, Γ, ⟨hH, ?_, fun φ => ?_, ?_, ⟨?_, fun φ => ?_⟩, ?_⟩, hΓ, boolean_component_weight,
    fun i => inj ?_, IsPrimitiveRoot.of_map_of_injective (f := algebraMap L ℂ) ?_ inj⟩
  · rwa [hP.dl, eval_rename_pointwise_identity]
  · rw [hP.mp, Polynomial.map_map, aeval_empty_elim_comp_eq_aeval, ← Polynomial.separable_map (algebraMap ℚ ℂ), Polynomial.map_map, ring_of_integers_equiv_primitive_recursive_computability]
    exact (sep φ).1
  · refine card.trans ((Nat.factorial_le ?_).trans hn)
    exact Nat.add_le_add (Polynomial.natDegree_map_le.trans 𝔽.hΘ.2) hF.le
  · rw [hP.W]
    exact split _ fun z hz => frame_e_is_root_of_cubic z (by rwa [Polynomial.IsRoot, Polynomial.eval_map] at hz)
  · rw [hP.mp]
    refine split _ fun z hz => ?_
    obtain ⟨u, hu, rfl⟩ := (sep φ).2 z hz
    obtain ⟨y, rfl⟩ := frame_e_is_root_of_cubic u (by rwa [Polynomial.IsRoot, Polynomial.eval_map] at hu)
    exact ⟨_, laurent_eval_linear_map _ y⟩
  · rwa [hP.W, eval_rename_map_eq_eval]
  · have g_at_base : (𝔽.g₀ : algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s) ≠ 0 := Int.cast_ne_zero.2 𝔽.hg.1
    have h1 := h_integral_closure_property (base_variable_index i) (𝔽.y i) 𝔽.g₀ (by
      rw [hx, generator_data_structure.conj]
      push_cast
      exact mul_div_cancel₀ _ g_at_base)
    rw [(𝔽.hy i).2.2] at h1
    exact mul_left_cancel₀ (Int.cast_ne_zero.2 𝔽.hg.1) h1
  · have h1 := h_integral_closure_property root_of_unity_index 𝔽.ζ 1 (by rw [hζ, Int.cast_one, one_mul]; rfl)
    rw [Int.cast_one, one_mul] at h1
    exact h1 ▸ 𝔽.hζ.2.2

end bounded_height_framework.height_bound_implications.algebraic_height_bounds_4
