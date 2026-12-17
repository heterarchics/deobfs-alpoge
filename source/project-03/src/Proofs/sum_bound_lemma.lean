import Proofs.discriminant_height_bounds_3
import Proofs.height_bound_extension

namespace matrix_quadratic_forms

open discriminant_bound_number_field NumberField Module Real galois_stabilizer_arithmetic lattice_reindexing_linear_maps lattice_reindexing_linear_maps.galois_lattice_torsion sigma_decomposition_and_lattice bounded_height_framework.gaussian_theta_transformations

theorem bound_via_sum_gmd :
    bounded_height_framework.gaussian_theta_transformations.height_discriminant_degree_bounds.field_extension_existence_property fun g M d => degree_bound_explicit (g + M + d) := by
  intro g M hM z_sub_x_ne_zero d
  beta_reduce
  rintro K _ B S σ U t u hK rfl good x
  let A : galois_stabilizer_spec.proper_integral_group_object_galois_stabilizer_arithmetic K := ⟨B.toOver, B.grp, B.proper, B.integral⟩
  obtain ⟨e, rfl⟩ : ∃ e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ, e.comp (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic) = σ := by
    let _ := σ.toAlgebra
    have : Algebra.IsAlgebraic ℚ algebraic_closure_Q_galois_stabilizer_arithmetic := AlgebraicClosure.isAlgebraic ℚ
    have : Algebra.IsAlgebraic K algebraic_closure_Q_galois_stabilizer_arithmetic := .tower_top (K := ℚ) K
    exact ⟨_, (IsAlgClosed.lift : algebraic_closure_Q_galois_stabilizer_arithmetic →ₐ[K] ℂ).comp_algebraMap⟩
  obtain ⟨ε, hε⟩ := lattice_reindexing_linear_maps.K.exists_rational_lift_of_complex_ex e
  obtain ⟨_, _, X, ρ, k⟩ := number_field_bracketing_existence (g := galois_stabilizer_spec.dim A) (pair_to_fin2 A) hε rfl
  obtain ⟨W, φ, l, ψ, χ, z, z₁, z₂, z₃, h_sl2_point, h_evaluation, sl2_eval_result⟩ := evaluation_of_sl2_at_point (n := Fin (8 * galois_stabilizer_spec.dim A)) k
    (Fintype.equivOfCardEq (by simp))
  obtain ⟨N, P, p₁, p₂, p₃⟩ := matrix_factorization_kernel_characterization k z.sg z₂ z₃ h_evaluation h_sl2_point sl2_eval_result (U := U) (t := t) (u := u)
    ⟨x.1, x.2, x.3, x.4⟩
  obtain ⟨L, _, y, rfl, deg, le, fix⟩ := number_field_extension_with_bounded_degree_number_field_discriminant_bounds_3 (A := A) (n := galois_stabilizer_spec.dim A + M + d) (S := S)
    (hK.trans (by omega)) (by omega) hM.ne' (by omega) z_sub_x_ne_zero (fun w hw γ ⟨F, h⟩ n Q nd =>
      good w hw (.ofRingEquiv (f := γ.1) (map_ratCast γ.1)) (fun z => γ.2 z z.2) ⟨F.p, F.prime, F.e, F.above,
        fun z q => (congrArg (‖F.e <| γ.1 z - ·‖) (pow_one z)).ge.trans_lt (h z q)⟩ n Q
        fun c => nd ((Int.cast_natCast (R := 𝓞 K) n).symm ▸ c :)) z (by omega) one_ne_zero (by omega)
    fun γ a b => z₁ γ ⟨b, a⟩
  obtain ⟨v, boolean_component_weight, -⟩ := y.exists_same_logheight_preimage hM.ne'
  refine ⟨L, ‹_›, y.i, y.Ω, v, N, P, le, y.symm_implies, boolean_component_weight, deg, ⟨p₁, p₂, p₃⟩, fun w hw nd γ hγ ⟨p, _, ι, a, h⟩ => ?_⟩
  simpa using fix w hw (fun c => nd (Int.cast_natCast (R := 𝓞 K) _ ▸ c)) ⟨γ.toRingEquiv, fun z m => hγ ⟨z, m⟩⟩
    ⟨⟨p, ι, a⟩, fun z q => (congrArg (‖ι <| γ z - ·‖) (pow_one z)).trans_lt (h z q)⟩


end matrix_quadratic_forms

