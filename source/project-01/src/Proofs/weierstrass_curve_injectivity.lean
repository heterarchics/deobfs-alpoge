import Mathlib
import Proofs.cm_elliptic_torsion
import Proofs.hecke_zero_set_factorization
import Proofs.complex_embedding_extension
import Proofs.elliptic_curve_tangent_ratio

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace abc_analytic_foundation.G.torsion_dimension_growth_bound

open WeierstrassCurve.Affine

noncomputable section

theorem induced_hom (tau_le_W matrix_determinant_diophantine_approximation : WeierstrassCurve.Affine ℂ) (e : tau_le_W = matrix_determinant_diophantine_approximation) :
    ∃ m : tau_le_W.Point →+ matrix_determinant_diophantine_approximation.Point, Function.Injective m ∧
      ∀ (x y : ℂ) (h : tau_le_W.Nonsingular x y), ∃ h' : matrix_determinant_diophantine_approximation.Nonsingular x y,
        m (.some x y h) = .some x y h' := by
  subst e
  exact ⟨AddMonoidHom.id _, Function.injective_id, fun x y h => ⟨h, rfl⟩⟩

theorem cast_nonsingular_point_eq (a b : ℂ) (e : a = b) (x y : ℂ) (h : (elliptic_torsion_conjecture.augmented_label a).toAffine.Nonsingular x y) :
    ∃ h' : (elliptic_torsion_conjecture.augmented_label b).toAffine.Nonsingular x y,
      cast (congrArg (fun m : ℂ => (elliptic_torsion_conjecture.augmented_label m).toAffine.Point) e) (Point.some x y h) =
        Point.some x y h' := by
  subst e
  exact ⟨h, rfl⟩

theorem affine_weierstrass_base_change_id (F : IntermediateField ℚ ℂ) (l : F) :
    ((elliptic_torsion_conjecture.augmented_label l).toAffine⁄ℂ) = (elliptic_torsion_conjecture.augmented_label (l : ℂ)).toAffine := by
  ext <;> simp [elliptic_torsion_conjecture.augmented_label, elliptic_torsion_conjecture.a_le_t_minus_invR_times_J_t_eq_one, WeierstrassCurve.baseChange, WeierstrassCurve.map]

theorem alg_closure_surj_onto_alg_elem (F : IntermediateField ℚ ℂ) (ι : AlgebraicClosure F →ₐ[F] ℂ) (z : ℂ)
    (hz : IsAlgebraic F z) : ∃ z0 : AlgebraicClosure F, ι z0 = z := by
  have hi : IsIntegral F z := hz.isIntegral
  set f := (minpoly F z).map (algebraMap F (AlgebraicClosure F)) with hf
  have hs : f.Splits := IsAlgClosed.splits f
  have rational_in_zmultiples_implies_zero : f ≠ 0 := Polynomial.map_ne_zero (minpoly.ne_zero hi)
  have hr : (f.map (ι : AlgebraicClosure F →+* ℂ)).IsRoot z := by
    rw [hf, Polynomial.map_map, AlgHom.comp_algebraMap_of_tower]
    rw [Polynomial.IsRoot, Polynomial.eval_map_algebraMap]
    exact minpoly.aeval F z
  obtain ⟨z0, norm_nonneg_z⟩ := hs.mem_range_of_isRoot rational_in_zmultiples_implies_zero hr
  exact ⟨z0, norm_nonneg_z⟩

theorem point_some_eq_of_eq {W : WeierstrassCurve.Affine ℂ} {x y x' y' : ℂ} (hx : x = x') (hy : y = y')
    (h : W.Nonsingular x y) : ∃ h' : W.Nonsingular x' y', Point.some x y h = Point.some x' y' h' := by
  subst hx hy
  exact ⟨h, rfl⟩

theorem deriv_ideal_of_power_series_main_torsion_dimension_growth_bound : abc_analytic_foundation.G.scaled_convexity_bound := by
  intro F hF l _ _ T N hN hT hstab
  classical
  let ι : AlgebraicClosure F →ₐ[F] ℂ := IsAlgClosed.lift
  have hE := affine_weierstrass_base_change_id F l
  obtain ⟨rho_inv_mul_eq_one, h_approx, approx_bounds⟩ := induced_hom _ _ hE
  let m : elliptic_torsion_conjecture.valuation_ring_structure (elliptic_torsion_conjecture.augmented_label l) →+ (elliptic_torsion_conjecture.augmented_label (l : ℂ)).toAffine.Point :=
    rho_inv_mul_eq_one.comp (Point.map (W' := (elliptic_torsion_conjecture.augmented_label l).toAffine) ι)
  have hmi : Function.Injective m := h_approx.comp (Point.map_injective _)
  have hms : ∀ (x0 residual_vector : AlgebraicClosure F)
      (h : ((elliptic_torsion_conjecture.augmented_label l).toAffine⁄(AlgebraicClosure F)).Nonsingular x0 residual_vector),
      ∃ h', m (.some x0 residual_vector h) = .some (ι x0) (ι residual_vector) h' := by
    intro x0 residual_vector h
    obtain ⟨h', e⟩ := approx_bounds _ _ ((WeierstrassCurve.Affine.baseChange_nonsingular
      (W := (elliptic_torsion_conjecture.augmented_label l).toAffine) ι.injective x0 residual_vector).mpr h)
    exact ⟨h', by
      show rho_inv_mul_eq_one (Point.map ι (.some x0 residual_vector h)) = _
      rw [Point.map_some]
      exact e⟩
  rcases T with _ | ⟨x, y, hxy⟩
  · change addOrderOf (0 : (elliptic_torsion_conjecture.augmented_label (l : ℂ)).toAffine.Point) = N at hT
    rw [addOrderOf_zero] at hT
    subst hT
    refine ⟨0, addOrderOf_zero, fun σ => ?_⟩
    rw [map_zero]
    exact AddSubgroup.zero_mem _
  · have hl' : IsAlgebraic ℚ (l : ℂ) :=
      IsAlgebraic.algHom F.val (Algebra.IsAlgebraic.isAlgebraic l)
    have add_order_eq_n_2 : addOrderOf (Point.some x y hxy : (elliptic_torsion_conjecture.augmented_label (l : ℂ)).toAffine.Point) ≠ 0 := by
      rw [hT]; omega
    obtain ⟨hx, hy⟩ := elliptic_torsion_conjecture.weierstrass_period_bounds.sub_result_instance (l : ℂ) hl' x y hxy add_order_eq_n_2
    obtain ⟨x0, rfl⟩ := alg_closure_surj_onto_alg_elem F ι x (hx.extendScalars (algebraMap ℚ F).injective)
    obtain ⟨residual_vector, rfl⟩ := alg_closure_surj_onto_alg_elem F ι y (hy.extendScalars (algebraMap ℚ F).injective)
    have h0 : ((elliptic_torsion_conjecture.augmented_label l).toAffine⁄(AlgebraicClosure F)).Nonsingular x0 residual_vector :=
      (WeierstrassCurve.Affine.baseChange_nonsingular (W := (elliptic_torsion_conjecture.augmented_label l).toAffine)
        ι.injective x0 residual_vector).mp (hE ▸ hxy)
    obtain ⟨k_nonneg_2, hm0⟩ := hms x0 residual_vector h0
    have h_applied_15 : m (.some x0 residual_vector h0) = .some (ι x0) (ι residual_vector) hxy := hm0
    refine ⟨.some x0 residual_vector h0, ?_, fun σ => ?_⟩
    · rw [← addOrderOf_injective m hmi, h_applied_15, hT]
    · obtain ⟨τ, hτ⟩ := abc_analytic_foundation.C.embedding_extension_property_unconditional F (AlgebraicClosure F) ι (ι.comp (σ : AlgebraicClosure F →ₐ[F] AlgebraicClosure F))
      have hF' : ∀ z ∈ F, (τ : ℂ →+* ℂ) z = z := fun z hz => by
        have := τ.commutes ⟨z, hz⟩
        simpa using this
      have hs := hstab (τ : ℂ →+* ℂ) hF'
      obtain ⟨h1, e1⟩ := abc_analytic_foundation.G.ring_hom_preserves_nonsingular_cm_elliptic_curves_and_torsion_bounds (τ : ℂ →+* ℂ) (l : ℂ) (ι x0) (ι residual_vector) hxy
      obtain ⟨h2, e2⟩ := cast_nonsingular_point_eq _ _ (hF' (l : ℂ) l.2) _ _ h1
      have hx' : (τ : ℂ →+* ℂ) (ι x0) = ι (σ x0) := by
        have := congrArg (fun g : AlgebraicClosure F →ₐ[F] ℂ => g x0) hτ
        simpa using this
      have hy' : (τ : ℂ →+* ℂ) (ι residual_vector) = ι (σ residual_vector) := by
        have := congrArg (fun g : AlgebraicClosure F →ₐ[F] ℂ => g residual_vector) hτ
        simpa using this
      obtain ⟨h3, phi_preserves_sum_condition⟩ := point_some_eq_of_eq hx' hy' h2
      have hg0 : ((elliptic_torsion_conjecture.augmented_label l).toAffine⁄(AlgebraicClosure F)).Nonsingular (σ x0) (σ residual_vector) :=
        (WeierstrassCurve.Affine.baseChange_nonsingular (W := (elliptic_torsion_conjecture.augmented_label l).toAffine)
          (σ : AlgebraicClosure F →ₐ[F] AlgebraicClosure F).injective x0 residual_vector).mpr h0
      have h_gal_action_eq : elliptic_torsion_conjecture.implies_4 (elliptic_torsion_conjecture.augmented_label l) σ (.some x0 residual_vector h0) = .some (σ x0) (σ residual_vector) hg0 := rfl
      obtain ⟨h4, bounded_rational_projection_from_linear_map⟩ := hms (σ x0) (σ residual_vector) hg0
      have h_extra_63 : m (elliptic_torsion_conjecture.implies_4 (elliptic_torsion_conjecture.augmented_label l) σ (.some x0 residual_vector h0)) =
          abc_analytic_foundation.G.ring_hom_fixed_point_map (τ : ℂ →+* ℂ) (l : ℂ) (hF' (l : ℂ) l.2) (.some (ι x0) (ι residual_vector) hxy) := by
        rw [h_gal_action_eq, bounded_rational_projection_from_linear_map]
        unfold abc_analytic_foundation.G.ring_hom_fixed_point_map
        rw [e1, e2, phi_preserves_sum_condition]
      obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp hs
      rw [AddSubgroup.mem_zmultiples_iff]
      refine ⟨k, hmi ?_⟩
      rw [map_zsmul, h_applied_15, hk, ← h_extra_63]

end

end abc_analytic_foundation.G.torsion_dimension_growth_bound

namespace abc_analytic_foundation.G

theorem deriv_ideal_of_power_series_namespace_K : abc_analytic_foundation.G.scaled_convexity_bound := abc_analytic_foundation.G.torsion_dimension_growth_bound.deriv_ideal_of_power_series_main_torsion_dimension_growth_bound

end abc_analytic_foundation.G
