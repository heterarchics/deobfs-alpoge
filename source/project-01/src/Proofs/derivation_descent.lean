import Proofs.derivation_matrix_repr
import Proofs.homogeneous_poly_solutions
import Proofs.lift_matrix_equation
import Proofs.linear_map_descent
import Proofs.hodge_point_existence_2
import Proofs.linear_dependence_transcendental
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option pp.maxSteps 9

namespace height_chain_conjectures.frame_data_structures
open MvPolynomial hiding funext
open IntermediateField Matrix reduction_valuation_roth
noncomputable section

variable {k ι : Type} [Field k] [IsAlgClosed k] [CharZero k] [Fintype ι] [DecidableEq ι] {d : ℕ} {F : ι → MvPolynomial ι k}
  {k₀ : Subfield k}
theorem holds_number_theoretic_transfer_3 : iterate_property_transfer := fun k ι _ _ _ _ _ k₀ d e l F G hc hF integral_operator_analytic hG ⟨g, G', g_at_base, h1, h2, h3⟩ => by
  refine hF.reduction_map_lift_addMonoidHom hc g_at_base fun c ⟨a, b, lt, p⟩ i => hc.mem_2 fun D hD => ?_
  have z : ∀ j, card_ge_three_bound D (G' j) = 0 := fun j => MvPolynomial.ext _ _ fun α => (coeffwise_derivation_coeff D _ α).trans (hD _ (h2 j α))
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' lt.le
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero integral_operator_analytic.ne'
  have q : Function.IsPeriodicPt (term_app F) n ((term_app F)^[b] (g *ᵥ c)) := (Function.iterate_add_apply _ _ _ _).symm.trans p
  exact h1.derivation_vanishes_on_solutions D z c ((exterior_clifford_module_structure.conj g_at_base h3 c).1 ⟨n + b, b, lt, by
    rw [hG, ← Function.iterate_mul, ← Function.iterate_mul, mul_add, Function.iterate_add_apply, add_one_mul l b,
      Function.iterate_add_apply]
    exact (q.apply_iterate _).const_mul _⟩) i

section
variable {τ Ω : Type} [Field Ω] [IsAlgClosed Ω] [Algebra k Ω] {x : ι → Ω} {φ : Ω →ₐ[k] Ω} {v : τ → Ω}
theorem Lift.reduction_map_lift_addMonoidHom [Nontrivial ι] (l : Lift F x φ) (h : homogeneous_injective_system d F) (hc : algebraically_closed_in_subfield k₀)
    (ratio_le_sum_cross : ∀ r ∈ ratio_in_field x, IsAlgebraic (adjoin k (Set.range v)) r) (H : ∀ D, CompatibleResidueMapClass k₀ D → ∃ E : derivation_on_ideal_derivation_extension_algebraic Ω,
      (∀ c, E (algebraMap k Ω c) = algebraMap k Ω (D c)) ∧ ((∀ c, (conjugate_clm (RingEquiv.ofBijective φ (l.lift_bijective_x h)) E - E)
        (algebraMap k Ω c) = 0) → ∀ i, (conjugate_clm (RingEquiv.ofBijective φ (l.lift_bijective_x h)) E - E) (v i) = 0)) : reducible_to_good_system k₀ d F := by
  haveI := charZero_of_injective_algebraMap (algebraMap k Ω).injective
  refine h.desc' hc fun D hD => ?_
  obtain ⟨E, e1, e2⟩ := H D hD
  have phi_preserves_sum_condition : ∀ c, (conjugate_clm (RingEquiv.ofBijective φ (l.lift_bijective_x h)) E - E) (algebraMap k Ω c) = 0 := fun c => (conjugate_minus_original_iff _ _ _ _).2 (by
    rw [zero_add]
    show E (φ (algebraMap k Ω c)) = φ (E (algebraMap k Ω c))
    rw [φ.commutes, e1, φ.commutes])
  obtain ⟨u, u1, primrec_snd_unpair⟩ := l.lift_matrix_equation h D E e1 fun r hr => by
    have := (conjugate_minus_original_iff _ _ _ _).1 (power_product_in _ phi_preserves_sum_condition (Set.forall_mem_range.2 (e2 phi_preserves_sum_condition)) (ratio_le_sum_cross r hr))
    rw [zero_add] at this
    exact this
  obtain ⟨η, h1, h2⟩ := h.height_aeval_T _ (fun i => coeffwise_derivation_preserves_homogeneity D (h.hom i)) u u1 primrec_snd_unpair
  exact h.coeff_in_B_if_eval_in_B D η h1 h2
end

theorem jet_galois_equivariance_local_derivations_and_polynomial_descent : derivative_integral_vanishing := fun k ι τ Ω _ _ _ _ _ _ _ _ _ k₀ d F x φ v hc h l ratio_le_sum_cross hp => by
  haveI := charZero_of_injective_algebraMap (algebraMap k Ω).injective
  refine l.reduction_map_lift_addMonoidHom h hc ratio_le_sum_cross fun D hD => (hp.ext hD).imp fun E e => ⟨e.1, fun _ i => (conjugate_minus_original_iff _ _ _ _).2 ?_⟩
  rw [show E (v i) = 0 from e.2 (.inl i), add_zero, map_zero]
  exact e.2 (.inr i)

theorem derivation_compatibility_under_update_derivations_and_polynomial_descent : godel_class_exists := fun k ι τ Ω _ _ _ _ _ _ _ _ _ k₀ d F x φ v hc h l ratio_le_sum_cross hp hk ht ⟨s, s0, hs⟩ => by
  haveI := charZero_of_injective_algebraMap (algebraMap k Ω).injective
  by_cases c : ∀ ξ : derivation_on_ideal_derivation_extension_algebraic Ω, (∀ c, ξ (algebraMap k Ω c) = 0) → (∀ i, ∃ c : k, ξ (v i) = c • v i) → ∀ i, ξ (v i) = 0
  · refine .inl (l.reduction_map_lift_addMonoidHom h hc ratio_le_sum_cross fun D hD => (hp.ext hD).imp fun E e => ⟨e.1, fun z => c _ z fun i => ?_⟩)
    obtain ⟨j, a, ha⟩ := hk i
    refine ⟨D a / a, (conjugate_minus_original_iff _ _ _ _).2 ?_⟩
    have a0 : D a / a * a = D a := div_mul_cancel_of_imp fun z => by rw [z, map_zero]
    rw [e.2 i, add_zero]
    show E (φ (v i)) = φ ((D a / a) • v i)
    have m : φ ((D a / a) • v i) = (D a / a) • φ (v i) := φ.toLinearMap.map_smul _ _
    rw [m, ha, smul_smul, a0, Algebra.smul_def, Algebra.smul_def, E.leibniz, e.2, e.1, smul_zero, zero_add,
      smul_eq_mul, mul_comm]
  push Not at c
  obtain ⟨ξ, x1, C0prime_lower_bound, i₀, n0_cubed_le_n⟩ := c
  obtain ⟨u, u1, primrec_snd_unpair, witt_vector_generator_root_height_bounds_3_2⟩ := transcendental_element_from_semilinear_map ht s s0 hs ξ x1 C0prime_lower_bound i₀ n0_cubed_le_n
  exact .inr ⟨u, u1, primrec_snd_unpair, witt_vector_generator_root_height_bounds_3_2 (RingEquiv.ofBijective φ (l.lift_bijective_x h)) (.refl k) φ.commutes hk, witt_vector_generator_root_height_bounds_3_2⟩

end
end height_chain_conjectures.frame_data_structures
