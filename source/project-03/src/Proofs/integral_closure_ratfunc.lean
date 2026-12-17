module
public import Proofs.unit_denominator_minor
import Proofs.homogeneous_laurent_eval
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental

public section

namespace bounded_height_framework.gaussian_theta_transformations.valuation_ring_division_transfer

open bounded_height_framework.graded_localization_algebra MvPolynomial

private theorem integral_closure_bot : adjoin_inverse_eval (RatFunc ℚ) (1 : ℤ) = ⊥ := by
  simp [adjoin_inverse_eval]

private noncomputable def integral_closure_bot_equiv : ℤ ≃ₐ[ℤ] adjoin_inverse_eval (RatFunc ℚ) (1 : ℤ) :=
  (Algebra.botEquivOfInjective (algebraMap ℤ (RatFunc ℚ)).injective_int).symm.trans
    (Subalgebra.equivOfEq _ _ integral_closure_bot.symm)

private theorem integral_closure_bot_surjective :
    Function.Surjective (algebraMap ℤ (adjoin_inverse_eval (RatFunc ℚ) (1 : ℤ))) := fun b ↦
  ⟨integral_closure_bot_equiv.symm b, by
    rw [← integral_closure_bot_equiv.commutes, Algebra.algebraMap_self_apply, AlgEquiv.apply_symm_apply]⟩

private instance integral_closure_bot_noetherian : IsNoetherianRing (adjoin_inverse_eval (RatFunc ℚ) (1 : ℤ)) :=
  isNoetherianRing_of_surjective ℤ _ (algebraMap ℤ _) integral_closure_bot_surjective

private theorem adjoin_X_bot (c : Unit) :
    adjoin_subalgebra (adjoin_inverse_eval (RatFunc ℚ) (1 : ℤ)) (fun _ : Unit ↦ (RatFunc.X : RatFunc ℚ)) c = ⊥ := by
  simp [adjoin_subalgebra, div_self (RatFunc.X_ne_zero (K := ℚ)), Set.range_const, Algebra.adjoin_singleton_one]

private noncomputable def adjoin_X_bot_equiv (c : Unit) :
    adjoin_inverse_eval (RatFunc ℚ) (1 : ℤ) ≃ₐ[adjoin_inverse_eval (RatFunc ℚ) (1 : ℤ)]
      adjoin_subalgebra (adjoin_inverse_eval (RatFunc ℚ) (1 : ℤ)) (fun _ : Unit ↦ (RatFunc.X : RatFunc ℚ)) c :=
  ((Subalgebra.equivOfEq _ _ (adjoin_X_bot c)).trans
    (Algebra.botEquivOfInjective Subtype.val_injective)).symm

private theorem adjoin_X_surjective (c : Unit) :
    Function.Surjective (algebraMap (adjoin_inverse_eval (RatFunc ℚ) (1 : ℤ))
      (adjoin_subalgebra (adjoin_inverse_eval (RatFunc ℚ) (1 : ℤ)) (fun _ : Unit ↦ (RatFunc.X : RatFunc ℚ)) c)) := fun x ↦
  ⟨(adjoin_X_bot_equiv c).symm x, by
    rw [← (adjoin_X_bot_equiv c).commutes, Algebra.algebraMap_self_apply, AlgEquiv.apply_symm_apply]⟩

private theorem x_is_transcendental_over_ratfunc :
    Transcendental (adjoin_inverse_eval (RatFunc ℚ) (1 : ℤ)) (RatFunc.X : RatFunc ℚ) := by
  intro h
  have hq : IsAlgebraic ℚ (RatFunc.X : RatFunc ℚ) :=
    (IsAlgebraic.of_ringHom_of_comp_eq (a := (RatFunc.X : RatFunc ℚ)) (algebraMap ℤ _)
      (RingHom.id _) h integral_closure_bot_surjective Function.injective_id
      (RingHom.ext_int _ _)).ringHom_of_comp_eq (algebraMap ℤ ℚ) (RingHom.id _)
      (algebraMap ℤ ℚ).injective_int (RingHom.ext_int _ _)
  exact RatFunc.transcendental_X (K := ℚ) (by convert hq; exact Subsingleton.elim _ _)

private theorem x_is_algebraically_independent :
    algebraically_independent_graded_localization_algebra (adjoin_inverse_eval (RatFunc ℚ) (1 : ℤ)) fun _ : Unit ↦ (RatFunc.X : RatFunc ℚ) := by
  intro G hG m
  rw [(algebraicIndependent_unique_type_iff.2 x_is_transcendental_over_ratfunc).eq_zero_of_aeval_eq_zero
    G hG]
  simp

private theorem filter_of_powers_eq_span (m : ℕ) :
    span_power (adjoin_inverse_eval (RatFunc ℚ) (1 : ℤ)) (fun _ : Unit ↦ (RatFunc.X : RatFunc ℚ)) m =
      Submodule.span _ {RatFunc.X ^ m} := by
  rw [span_power, Set.range_const, Submodule.span_pow, Set.singleton_pow]

private noncomputable def filter_m_linear_equiv_to_span (m : ℕ) :
    span_power (adjoin_inverse_eval (RatFunc ℚ) (1 : ℤ)) (fun _ : Unit ↦ (RatFunc.X : RatFunc ℚ)) m
      ≃ₗ[adjoin_inverse_eval (RatFunc ℚ) (1 : ℤ)] adjoin_inverse_eval (RatFunc ℚ) (1 : ℤ) :=
  (LinearEquiv.ofEq _ _ (filter_of_powers_eq_span m)).trans
    (LinearEquiv.toSpanNonzeroSingleton _ _ _ (pow_ne_zero m RatFunc.X_ne_zero)).symm

private theorem filter_m_maps_x_pow_m_to_one {m : ℕ}
    (s : span_power (adjoin_inverse_eval (RatFunc ℚ) (1 : ℤ)) (fun _ : Unit ↦ (RatFunc.X : RatFunc ℚ)) m)
    (hs : (s : RatFunc ℚ) = RatFunc.X ^ m) : filter_m_linear_equiv_to_span m s = 1 := by
  rw [filter_m_linear_equiv_to_span, LinearEquiv.trans_apply, LinearEquiv.symm_apply_eq]
  ext
  simp [hs]

private noncomputable def trivial_smooth_structure :
    structure_data_graded_localization_algebra (adjoin_inverse_eval (RatFunc ℚ) (1 : ℤ)) Unit 0 fun _ : Unit ↦ (RatFunc.X : RatFunc ℚ) where
  deriv j := j.elim0
  grading_map _ j := j.elim0
  volume := 1
  minor _ := 1
  minor_determinant_eq _ := by simp
  h_span_eq_top := by simp
  wronskian _ _ := by
    convert Submodule.zero_mem _ using 1
  gradient _ _ := by
    convert Submodule.zero_mem _ using 1

private theorem trivial_smooth_faithful (c : Unit) : trivial_smooth_structure.kaehler_condition c := by
  intro m u v _
  have := KaehlerDifferential.subsingleton_of_surjective _ _ (adjoin_X_surjective c)
  exact Subsingleton.elim _ _

private theorem x_is_smooth (c : Unit) :
    Algebra.Smooth (adjoin_inverse_eval (RatFunc ℚ) (1 : ℤ))
      (adjoin_subalgebra (adjoin_inverse_eval (RatFunc ℚ) (1 : ℤ)) (fun _ : Unit ↦ (RatFunc.X : RatFunc ℚ)) c) :=
  Algebra.Smooth.of_equiv (adjoin_X_bot_equiv c)

private theorem ratfunc_formally_smooth_over_int : Algebra.FormallySmooth ℤ (adjoin_inverse_eval (RatFunc ℚ) (1 : ℤ)) :=
  Algebra.FormallySmooth.of_equiv integral_closure_bot_equiv

private noncomputable def trivial_geometry_instance (h : hahn_series_homogeneous.nakayama_uniform_bound_statement) :
    geometric_data_bundle ℤ (RatFunc ℚ) 0 where
  base_type := Unit
  base_type_2 := Unit
  Open := Unit
  monic_homogeneous_degree_condition := Unit
  Frame := Empty
  Member := Empty
  injective := (algebraMap ℤ (RatFunc ℚ)).injective_int
  scale := RingHom.id _
  exists_sum r := ⟨1, fun d ↦ if d = 0 then r else 0, fun d ↦ by
    rcases eq_or_ne d 0 with rfl | hd <;> simp [*], by simp⟩
  coord _ := RatFunc.X
  nonzero_determinant_implies_nonzero_entry_matrix_determinant_and_linear_system _ := RatFunc.X_ne_zero
  scale_coord_eq _ := rfl
  origin := ()
  den _ := 1
  den_ne_zero _ := one_ne_zero
  scale_den_power_two _ := ⟨0, by simp⟩
  deriv j := j.elim0
  grading_map _ j := j.elim0
  volume := 1
  minor _ := 1
  natural_number_field := 0
  degree_field := 0
  scale_commutes_deriv j := j.elim0
  scale_power_relation _ j := j.elim0
  scale_volume_eq := by simp
  graded_localization _ := trivial_smooth_structure
  deriv_eq_2 _ j := j.elim0
  h_invariant _ := rfl
  volume_eq _ := rfl
  minor_eq _ _ := (map_one _).symm
  smooth _ := x_is_smooth
  faithful _ := trivial_smooth_faithful
  cohomology_at_zero _ := x_is_algebraically_independent
  order := (uniform_bound_on_fiber_powers h (fun _ ↦ RatFunc.X_ne_zero) x_is_algebraically_independent
    x_is_smooth).choose
  pull_zero _ := (uniform_bound_on_fiber_powers h (fun _ ↦ RatFunc.X_ne_zero) x_is_algebraically_independent
    x_is_smooth).choose_spec
  rank := 0
  projective _ := .of_equiv' (filter_m_linear_equiv_to_span _).symm
  finrank_eq _ := by rw [(filter_m_linear_equiv_to_span _).finrank_eq, Module.finrank_self]
  witt_vector_coefficient_evaluation _ _ := 1
  helper_composition_qt := 0
  forall_l_gamma _ _ := by simp
  form _ _ := (filter_m_linear_equiv_to_span _).toLinearMap
  form_eq _ _ _ := by
    rw [map_one]
    exact filter_m_maps_x_pow_m_to_one _ (by simp [finsupp_single_sum])
  span_decomposition _ := ⟨fun _ ↦ (filter_m_linear_equiv_to_span _).symm 1, fun t ↦ by
    simp only [Finset.univ_unique, Finset.sum_singleton, LinearEquiv.coe_coe, ← map_smul,
      smul_eq_mul, mul_one, LinearEquiv.symm_apply_apply]⟩
  option_condition := 1
  independent _ _ _ _ _ := ⟨fun b ↦ b.elim0, linearIndependent_empty_type⟩
  exists_point _ _ _ x := ⟨x.comp ((adjoin_X_bot_equiv ()).symm : _ →+* _), fun b ↦ by simp⟩
  frame f := f.elim
  jacobian f := f.elim
  dim_nat := 0
  scale_frame_eq f := f.elim
  scale_jacobian_eq f := f.elim
  formally_smooth_2 _ := by
    convert ratfunc_formally_smooth_over_int
    exact Subsingleton.elim _ _
  comm_ring_polynomial_derivative_structure _ f := f.elim

private noncomputable def trivial_graded_algebra_instance (h : hahn_series_homogeneous.nakayama_uniform_bound_statement) (k : Type) [Field k] :
    (trivial_geometry_instance h).extension_data_valuation_ring_integral_closure k where
  Red := MvPolynomial Empty k
  red := Int.castRingHom _
  grade := homogeneousSubmodule Empty k
  cohomology_at_zero := MvPolynomial.gradedAlgebra
  adjoin_range_eq_top := eq_top_iff.2 fun p _ ↦ by
    obtain ⟨a, rfl⟩ := C_surjective Empty p
    exact (Algebra.adjoin k _).algebraMap_mem a
  red_in_teichmuller_prod d r hr := by
    rcases eq_or_ne r 0 with rfl | hr0
    · simp
    have hx : algebraMap ℤ (RatFunc ℚ) r ≠ 0 := by simpa using hr0
    have h2 : (2 : RatFunc ℚ) ^ d = 1 := mul_right_cancel₀ hx (hr.symm.trans (one_mul _).symm)
    have hd : 2 ^ d = 1 := by exact_mod_cast h2
    obtain rfl : d = 0 := by simpa using hd
    change (r : MvPolynomial Empty k) ∈ homogeneousSubmodule Empty k 0
    rw [mem_homogeneousSubmodule, ← map_intCast (C : k →+* MvPolynomial Empty k)]
    exact isHomogeneous_C Empty (r : k)
  h_option_nonzero := by simp [trivial_geometry_instance]
  h_red_den_ne_zero _ := by simp [trivial_geometry_instance]
  jacobian_nonzero f := f.elim
  dvr_characterization_of_range u v _ hu := by simpa [trivial_geometry_instance] using (hu ()).choose_spec
  regular := by
    intro i L _ _ _ _ _ a c
    have h1 : (⟨_, ratio_in_valuation_ring_graded_localization_algebra (trivial_geometry_instance h).coord a c⟩ :
        adjoin_subalgebra (adjoin_inverse_eval (RatFunc ℚ) ((trivial_geometry_instance h).den i)) (trivial_geometry_instance h).coord c) = 1 :=
      Subtype.ext (div_self RatFunc.X_ne_zero)
    rw [h1, ← Algebra.TensorProduct.one_def]
    exact one_mem _

theorem main_result_valuation_ring_division_transfer_4 : implies_unit_denominator := fun h ↦
  ⟨trivial_geometry_instance h, (), finZeroElim, mul_one 1, fun k _ ↦ ⟨trivial_graded_algebra_instance h k⟩⟩

end bounded_height_framework.gaussian_theta_transformations.valuation_ring_division_transfer
