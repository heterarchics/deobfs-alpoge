import Proofs.elliptic_curve_dual_construction

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations.Dual

open AlgebraicGeometry NumberField smooth_frame_approximation_height_bounds galois_stabilizer_arithmetic kz_exponential_property vanishing_ideal_cone_geometry

namespace dual_cube_root_28

def cube_root_of_28_in_algebraic_closure : algebraic_closure_Q_galois_stabilizer_arithmetic := Classical.choose (IsAlgClosed.exists_pow_nat_eq (28 : algebraic_closure_Q_galois_stabilizer_arithmetic) (by norm_num : 0 < 3))

theorem cube_root_of_28_cubed : cube_root_of_28_in_algebraic_closure ^ 3 = 28 :=
  Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq (28 : algebraic_closure_Q_galois_stabilizer_arithmetic) (by norm_num : 0 < 3))

abbrev adjoin_cube_root_28 : intermediate_field_Q_galois_stabilizer_arithmetic := IntermediateField.adjoin ℚ {cube_root_of_28_in_algebraic_closure}

instance : NumberField adjoin_cube_root_28 where
  to_finiteDimensional :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsAlgebraic.isAlgebraic cube_root_of_28_in_algebraic_closure).isIntegral

def cube_root_28_in_field : adjoin_cube_root_28 := ⟨cube_root_of_28_in_algebraic_closure, IntermediateField.mem_adjoin_simple_self ℚ cube_root_of_28_in_algebraic_closure⟩

theorem field_cube_root_28_cubed : cube_root_28_in_field ^ 3 = 28 := by
  apply Subtype.ext
  rw [SubmonoidClass.coe_pow]
  exact cube_root_of_28_cubed.trans (map_ofNat (algebraMap adjoin_cube_root_28 algebraic_closure_Q_galois_stabilizer_arithmetic) 28).symm

def cube_root_28_integral : 𝓞 adjoin_cube_root_28 :=
  ⟨cube_root_28_in_field, by
    refine IsIntegral.of_pow (by norm_num : 0 < 3) ?_
    rw [field_cube_root_28_cubed]
    have h_is_integral_22 := (28 : 𝓞 adjoin_cube_root_28).isIntegral_coe
    rwa [map_ofNat] at h_is_integral_22⟩

theorem integral_cube_root_28_cubed : cube_root_28_integral ^ 3 = 28 := by
  apply RingOfIntegers.ext
  push_cast
  exact field_cube_root_28_cubed

def weierstrass_curve_from_cube_root : WeierstrassCurve.Projective (𝓞 adjoin_cube_root_28) := ⟨cube_root_28_integral, 0, 1, 0, 0⟩

theorem weierstrass_curve_discriminant_one : weierstrass_curve_from_cube_root.Δ = 1 := by
  have h := integral_cube_root_28_cubed
  simp only [weierstrass_curve_from_cube_root, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈]
  linear_combination h

def weierstrass_curve_over_field : WeierstrassCurve.Projective adjoin_cube_root_28 :=
  weierstrass_curve_from_cube_root.map (algebraMap (𝓞 adjoin_cube_root_28) adjoin_cube_root_28)

instance : weierstrass_curve_over_field.IsElliptic :=
  ⟨by rw [weierstrass_curve_over_field, WeierstrassCurve.map_Δ, weierstrass_curve_discriminant_one, map_one]; exact isUnit_one⟩

end dual_cube_root_28

open dual_cube_root_28 in
theorem dual_invariant_property_holds : dual_cube_root_28 := by
  intro hUp h_param_10 intro_hypothesis_2 h_intro_var_9 valuation_transfer_data h_tau_6 h_intro_g g
  obtain ⟨E, c, hdim, hc⟩ := valuation_transfer_data intro_hypothesis_2 h_intro_var_9 adjoin_cube_root_28 weierstrass_curve_over_field
  have hE : abelian_variety_realizable (⟨E.X, E.grp, E.proper, E.integral⟩ : geometrically_integral_proper_over_spec adjoin_cube_root_28) :=
    h_intro_g h_tau_6 adjoin_cube_root_28 weierstrass_curve_from_cube_root E c (by rw [weierstrass_curve_discriminant_one]; exact isUnit_one)
      (by rw [← WeierstrassCurve.Projective.map_polynomial]; exact hc)
  have key (n : ℕ) : ∃ B : geometrically_integral_proper_over_spec adjoin_cube_root_28, B.dim = n ∧ abelian_variety_realizable B := by
    induction n with
    | zero => exact (h_param_10 adjoin_cube_root_28).1
    | succ n ih =>
      obtain ⟨B, hB, b_le_approximation⟩ := ih
      obtain ⟨C, hC, index_membership⟩ := (h_param_10 adjoin_cube_root_28).2 B _ b_le_approximation hE
      exact ⟨C, hC.trans (by rw [hB]; exact congrArg (n + ·) hdim), index_membership⟩
  obtain ⟨A, hA, h_key_result⟩ := key g
  refine ⟨adjoin_cube_root_28, inferInstance, A, hA, fun L _ _ a => ?_⟩
  obtain ⟨A', ψ, hψ, 𝒩, h_up_result⟩ := hUp adjoin_cube_root_28 L a A h_key_result
  exact ⟨A', ψ, 𝒩, hψ, h_up_result⟩

end bounded_height_framework.gaussian_theta_transformations.Dual
