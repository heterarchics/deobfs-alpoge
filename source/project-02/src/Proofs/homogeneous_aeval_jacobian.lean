import Proofs.schanuel_main_implications
import Proofs.local_kahler_smooth
import Proofs.homogeneous_euler_identity

noncomputable section

open MvPolynomial bounded_height_framework.V.extended_scheme_height_properties bounded_height_framework.height_valuation_transfer bounded_height_framework.main_multivariable_approximation bounded_height_framework.schneider_transcendence_height.homogenization_and_fraction_representation

namespace bounded_height_framework.schanuel_main

variable {L K : Type} [Field L] [Field K] [Algebra L K]

theorem div_power_in_localization (X : auxiliary_polynomial_system_height_bound_transcendence L K) (b : Fin (X.M + 1)) {A : MvPolynomial (Fin (X.M + 1)) L} {d : ℕ}
    (hA : A.IsHomogeneous d) : aeval X.x A / X.x b ^ d ∈ X.local_deriv_bound b := by
  have h : aeval X.x A / X.x b ^ d = aeval (fun i => X.x i / X.x b) A := by
    simp_rw [div_eq_inv_mul]
    rw [aeval_homogeneous_scaling_valuation_preservation_and_aeval_scaling hA, inv_pow]
  rw [h, auxiliary_polynomial_system_height_bound_transcendence.local_deriv_bound, Algebra.adjoin_range_eq_range_aeval]
  exact ⟨A, rfl⟩

theorem division_elimination_bound (X : auxiliary_polynomial_system_height_bound_transcendence L K) (T : Finset K) : ∃ (g : MvPolynomial (Fin (X.M + 1)) L) (d : ℕ),
    g.IsHomogeneous d ∧ aeval X.x g ≠ 0 ∧ ∀ a ∈ T, ∃ A : MvPolynomial (Fin (X.M + 1)) L, A.IsHomogeneous d ∧
      a * aeval X.x g = aeval X.x A := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨1, 0, isHomogeneous_one _ _, by simp, by simp⟩
  | insert a T _ ih =>
    obtain ⟨g, d, hg, hg0, hT⟩ := ih
    have ha : a ∈ IntermediateField.adjoin L (Set.range X.x) := X.adjoin_eq_top_4 ▸ trivial
    obtain ⟨P, Q, rfl⟩ := (IntermediateField.mem_adjoin_range_iff L X.x a).1 ha
    by_cases hQ : aeval X.x Q = 0
    · refine ⟨g, d, hg, hg0, fun c hc => (Finset.mem_insert.1 hc).elim (fun h => ?_) (hT c)⟩
      exact ⟨0, isHomogeneous_zero _ _ _, by simp [h, hQ]⟩
    have hP' := (homogenize_is_homogeneous_homogenization_and_fraction_representation P).mul (isHomogeneous_X_pow (R := L) (0 : Fin (X.M + 1)) Q.totalDegree)
    have hQ' := (isHomogeneous_X_pow (R := L) (0 : Fin (X.M + 1)) P.totalDegree).mul (homogenize_is_homogeneous_homogenization_and_fraction_representation Q)
    refine ⟨_, _, hg.mul hQ', by simp [homogenize_agrees_when_x0_is_one X.x_zero, X.x_zero, hg0, hQ], fun c hc => ?_⟩
    rcases Finset.mem_insert.1 hc with rfl | hc
    · refine ⟨_, hg.mul hP', ?_⟩
      simp only [map_mul, map_pow, aeval_X, homogenize_agrees_when_x0_is_one X.x_zero, X.x_zero, one_pow, one_mul, mul_one]
      rw [mul_left_comm, div_mul_cancel₀ _ hQ]
    · obtain ⟨A, hA, h⟩ := hT c hc
      exact ⟨_, hA.mul hQ', by rw [map_mul, map_mul _ A, ← h, mul_assoc]⟩

theorem kaehler_differential_span_property_instance : kaehler_differential_span_property := by
  rintro L K _ _ _ _ n T ⟨X₀⟩ hn
  obtain ⟨g, d, hg, hg0, hT⟩ := division_elimination_bound X₀ T
  obtain ⟨X, hX⟩ := cone_bound_implication_chain.prop_def_b_holds cone_bound_implication_chain.iterated_kernel_preserves_property_cone_bound_implication_chain cone_bound_implication_chain.local_smooth_cover_for_ideal_cone_bound_implication_chain_3 existence_of_scheme_covering_main_multivariable_approximation_2
    (cone_bound_implication_chain.ideal_generation_implies_chart_cover_refinement_cone_bound_implication_chain_2 ideal_generation_property_holds) L K X₀ n 1 d (fun _ => g) hn (fun _ => hg) ⟨0, hg0⟩
  refine ⟨X, fun b => (hX b).1, fun b q hq => ?_⟩
  obtain ⟨-, b₀, hb₀, h⟩ := hX b
  obtain ⟨z, e, l, hz, hD, -, hm, -⟩ := h q hq
  refine ⟨z, fun i => (hz i).1, hD, fun O hO hu a ha => ?_⟩
  obtain ⟨A, hA, h_succ_le_pow_two⟩ := hT a ha
  have hx := X₀.x_ne b₀
  have norm_nonneg_z : ∏ i, z i ^ e i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (hz i).2.1
  have h1 : (∏ i, z i ^ e i)⁻¹ ∈ O := (O.valuation_le_one_iff _).1 (by simp [map_prod, hu])
  have h2 : a = aeval X₀.x A / X₀.x b₀ ^ d * ((∏ i, z i ^ e i) / (aeval X₀.x g / X₀.x b₀ ^ d)) * (∏ i, z i ^ e i)⁻¹ := by
    rw [← h_succ_le_pow_two]
    field_simp
  rw [h2]
  exact mul_mem (mul_mem (hO (element_in_localization_at_prime q (hb₀ (div_power_in_localization X₀ b₀ hA)))) (hO hm)) h1

theorem jacobian_criterion_property_instance : spec_map_vanishing := by
  intro K _ _ X n hn hX
  obtain ⟨C, hC⟩ := cone_existence_for_smooth_main_multivariable_approximation_2 ℂ K n X hn hX
  exact ⟨C.count, C.cone_dim, C.eqn, C.dim, C.homogeneous, fun y => (hC y).symm, fun y hy =>
    C.smooth y hy.1 ((hC y).2 hy).2⟩

end bounded_height_framework.schanuel_main
