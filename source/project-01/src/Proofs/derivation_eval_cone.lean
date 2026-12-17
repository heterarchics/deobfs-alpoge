import Proofs.smooth_cone_poly
import Proofs.dual_submodule_membership
import Proofs.cone_point_properties
import Proofs.derivation_span_omega
import Proofs.homogeneous_polynomial_lift

noncomputable section

open MvPolynomial bounded_height_framework_2.V.extended_scheme_height_properties

namespace bounded_height_framework_2.main_multivariable_approximation.cone_bound_implication_chain.witt_vector_dual_submodule

variable {k : Type} [Field k] [Algebra k ℂ] {N : ℕ}

omit [Algebra k ℂ] in
theorem derivation_with_scalar_distributes_over_finset_sum {K : Type} [Field K] [Algebra k K] {ι : Type} (t : Finset ι) (c : ι → K)
    (w : ι → derivation_with_scalar_type k K) (y : K) :
    apply_derivation_with_scalar (∑ i ∈ t, c i • w i) y = ∑ i ∈ t, c i * apply_derivation_with_scalar (w i) y := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [apply_derivation_with_scalar]
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
    simp only [apply_derivation_with_scalar, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      Derivation.add_apply, Derivation.smul_apply, smul_eq_mul]
    ring

theorem eval_map_eq_aeval_algebraic_evaluation_inductive_step (y : Fin N → ℂ) (F : MvPolynomial (Fin N) k) :
    MvPolynomial.eval y (map (algebraMap k ℂ) F) = aeval y F := by
  rw [MvPolynomial.eval_map, aeval_def]

end bounded_height_framework_2.main_multivariable_approximation.cone_bound_implication_chain.witt_vector_dual_submodule

namespace bounded_height_framework_2.main_multivariable_approximation.cone_bound_implication_chain

open witt_vector_dual_submodule

theorem main_combinatorial_geometric_existence_cone_bound_implication_chain_3 : combinatorial_geometric_existence_from_fiber_and_cone := by
  intro orbit_separation _ height_bound_witness formally_smooth_6 k K _ _ _ _ Y₀ Y n s d g hK hg nonvanishing_log_representation
  have : CharZero k := (algebraMap k ℂ).charZero
  choose eval_homogeneous_scaling_integral_nullstellensatz b₀ hb₀ hloc using fun b => smooth_transcendence_witness.local nonvanishing_log_representation b
  have hS : torsion_valuation_setup Y₀ Y g d n b₀ := ⟨hK, hg, eval_homogeneous_scaling_integral_nullstellensatz, hb₀, hloc⟩
  obtain ⟨D⟩ := nonempty_solution_set_witt_vector_dual_submodule hS height_bound_witness formally_smooth_6
  obtain ⟨C₀, G, hG, scaled_denominator_result, hC₀⟩ := smooth_cone_polynomial_existence Y hK eval_homogeneous_scaling_integral_nullstellensatz
  have h_cone_admissibility : ∀ y ∈ C₀.matrix_factorization_consequence, y ≠ 0 ∧ ∀ (F : MvPolynomial (Fin (Y.M + 1)) k) (e : ℕ),
      F.IsHomogeneous e → aeval Y.x F = 0 → aeval y F = 0 := fun y hy => (hC₀ y).1 hy
  have term_ykgmvw : ∀ i l, ∃ A : Fin D.S → MvPolynomial (Fin (Y.M + 1)) ℂ, ∀ y ∈ C₀.matrix_factorization_consequence,
      MvPolynomial.eval y (∑ j, map (algebraMap k ℂ) (D.σ i j) *
        pderiv j (map (algebraMap k ℂ) (D.B l))) =
      MvPolynomial.eval y (∑ l', A l' * map (algebraMap k ℂ) (D.B l')) := by
    intro i l
    obtain ⟨A, hA, hAx⟩ := D.lift_preserves i l
    refine ⟨fun l' => map (algebraMap k ℂ) (A l'), fun y hy => ?_⟩
    have hH : (∑ j, D.σ i j * pderiv j (D.B l) - ∑ l', A l' * D.B l').IsHomogeneous
        (D.e + D.eB - 1) := by
      have h1 := D.e_at_least_one
      have h2 := D.h_one_le_e_b
      refine IsHomogeneous.sub ?_ ?_
      · refine IsHomogeneous.sum _ _ _ fun j _ => ?_
        have := (D.is_homogeneous i j).mul ((D.b_is_homogeneous_2 l).pderiv (i := j))
        convert this using 1
        omega
      · refine IsHomogeneous.sum _ _ _ fun l' _ => ?_
        have := (hA l').mul (D.b_is_homogeneous_2 l')
        convert this using 1
        omega
    have := (h_cone_admissibility y hy).2 _ _ hH (by rw [map_sub, hAx, sub_self])
    rw [map_sub, sub_eq_zero] at this
    have e1 : (∑ j, map (algebraMap k ℂ) (D.σ i j) * pderiv j (map (algebraMap k ℂ) (D.B l))) =
        map (algebraMap k ℂ) (∑ j, D.σ i j * pderiv j (D.B l)) := by
      simp only [map_sum, map_mul, pderiv_map]
    have e2 : (∑ l', map (algebraMap k ℂ) (A l') * map (algebraMap k ℂ) (D.B l')) =
        map (algebraMap k ℂ) (∑ l', A l' * D.B l') := by
      simp only [map_sum, map_mul]
    rw [e1, e2, eval_map_eq_aeval_algebraic_evaluation_inductive_step, eval_map_eq_aeval_algebraic_evaluation_inductive_step]
    exact this
  let C : Pair (Y.M + 1) n :=
    { toCone := C₀, R := D.R, P := D.P, s := D.S, e := D.e, k := D.kf
      field := fun i l => map (algebraMap k ℂ) (D.σ i l)
      value := fun i a => map (algebraMap k ℂ) (D.θ i a)
      euler := fun a => map (algebraMap k ℂ) (D.u a)
      iterated_boundary_list := fun l => map (algebraMap k ℂ) (D.B l)
      degrees := ⟨fun i l => (D.is_homogeneous i l).map _, fun i a => (D.theta_homogeneous i a).map _,
        fun a => (D.homogeneous_2 a).map _⟩
      lift_preserves := term_ykgmvw
      fibre := cone_point_properties orbit_separation hS D C₀ G hG scaled_denominator_result hC₀ }
  refine ⟨C, fun a => (D.ω a).comp (LinearMap.inl K _ _), fun a => D.ω a (0, 1),
    ⟨hC₀, D.σ, D.θ, D.u, fun i l => rfl, fun i a => rfl, fun a => ⟨rfl, (D.valuation_of_one_minus_product a).symm⟩, ?_⟩,
    bounded_filtration_property hS D, ?_⟩
  · intro E
    obtain ⟨c, hc⟩ := derivation_in_span_nu hS D E
    refine ⟨c, fun l => ?_, fun a => ?_⟩
    · have := congrArg (fun w : derivation_with_scalar_type k K => apply_derivation_with_scalar w (Y.x l)) hc
      simp only [derivation_with_scalar_distributes_over_finset_sum] at this
      simp only [D.witt_vector_eval_eq]
      rw [this]
      simp [apply_derivation_with_scalar]
    · rw [show ((D.ω a).comp (LinearMap.inl K _ _)) E = D.ω a (E, 0) from rfl, ← hc, map_sum]
      simp only [D.aeval_theta_eq_omega, map_smul, smul_eq_mul]
      rfl
  · rintro y ⟨hy, hB⟩
    exact valuation_group_fundamental hS D y (h_cone_admissibility y hy).2 (h_cone_admissibility y hy).1 hB

end bounded_height_framework_2.main_multivariable_approximation.cone_bound_implication_chain
