import Proofs.valuation_transcendence_3
import Proofs.infinite_specialization_points
import Proofs.integral_over_adjoin_inverse
import Proofs.transcendental_adjoin_integrality
import Proofs.dual_basis_integrality
import Proofs.kaehler_differential_trace
import Proofs.adjoin_transcendental
import Proofs.joint_field_extension
import Proofs.bivariate_eval_deriv
import Proofs.finite_place_valuation_2
import Proofs.abelian_variety_uniform_bound
import Proofs.height_bound_step_combine
import Proofs.valuation_transcendence_main

noncomputable section

namespace bounded_height_framework.valuation_transcendence

open Polynomial IntermediateField Module V V.algebraic_independence_bounding valuation_height_bounds_4.heights_valuations_kahler

theorem bounded_valuations_implies_structure_valuation_transcendence : valuation_derivation_framework.bounded_valuations_implies_structure_valuation_derivation_framework :=
  have h := opaque_namespace_conjunction_result integral_basis_existence_holds_heights_valuations_kahler kaehler_trace_equivalence_holds (main_result_heights_valuations_kahler_3 kaehler_trace_equivalence_holds)
  valuation_derivation_framework.valuation_ring_filtration h.2 fun k K _ _ _ _ f t y hf hd ⟨h1, h2, h3, h4⟩ => by
    have hn : (X ^ 2 - C f : k[X][X]).natDegree = 2 := natDegree_X_pow_sub_C
    exact (h.1 k K f t y hf hd ⟨h1, h2, by simp [h3], by omega, by rw [hn, h4]⟩).2

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem transcendence_degree_at_least_two [CharZero k] (L : Type) [Field L] [CharZero L] [IsAlgClosed L] [Algebra.IsAlgebraic ℚ L]
    [Algebra k L] (h : transcendental_extension_class_derivation_conductor_valuation k K) {ι : Type} [Fintype ι] (x : ι → K) (i₀ : ι) (hx : Transcendental k (x i₀))
    (ρ : MvPolynomial ι ℤ) (hρ : MvPolynomial.aeval x ρ ≠ 0) (fin : ∀ (F : Type) [Field F] [NumberField F],
      {z : ι → F | val_in_adjoin x z ∧ MvPolynomial.aeval z ρ ≠ 0}.Finite) : 2 ≤ defect_of_curve k K := by
  by_contra! lt
  obtain ⟨𝓑, hB, -⟩ := integral_basis_existence_holds_heights_valuations_kahler k K h _ hx
  have := valuation_derivation_framework.valuation_ring_filtration.transcendental_implies_finite_dimensional_valuation_ring_filtration h _ hx
  have : CharZero k⟮x i₀⟯ := charZero_of_injective_algebraMap (algebraMap k _).injective
  obtain ⟨u, hu⟩ := Field.exists_primitive_element k⟮x i₀⟯ K
  have int : IsIntegral k⟮x i₀⟯ u := Algebra.IsIntegral.isIntegral u
  obtain ⟨G, -, deg, root⟩ := implies_integral_eq hx int
  have hG : entropy_axioms_full G (x i₀) u := ⟨hx, by rw [← adjoin_simple_adjoin_simple, hu, restrictScalars_top], root,
    deg ▸ minpoly.natDegree_pos int, by rw [deg, ← adjoin.finrank int, hu, finrank_top']⟩
  obtain ⟨E, _, _, _, _, emb, hE, adj, lin, shift_deriv⟩ := joint_field_extension_property_instance k K L h
  obtain ⟨D, D₁, D₂⟩ := shift_deriv 0 𝓑.D
  have hGE := bivariate_eval_derivation.map_preserved_bivariate_eval_derivation emb lin hE adj D (fun c => by rw [D₁]; simp) 𝓑.D D₂ (hB ▸ 𝓑.det_t_eq_one) hG
  obtain ⟨Γ, hΓ⟩ := valuation_transcendence_main.prop_triple_implies_valuation_transcendence_main (integral_basis_to_valuation_existence integral_basis_existence_holds_heights_valuations_kahler kaehler_trace_equivalence_holds) (main_result_heights_valuations_kahler_3 kaehler_trace_equivalence_holds) def_structured_instance
    valuation_transcendence_main.borel_step k K G _ u h hG
  let z : pointed_stalk_hom k L := ⟨⊤, (algebraMap k L).comp (⊤ : Subring k).subtype⟩
  have eq : defect_of_curve L E = defect_of_curve k K := hΓ L z ⟨fun _ _ => Subring.mem_top _, fun _ => Subring.mem_top _⟩ E _ _
    (by rw [bivariate_eval_derivation.spec_eval_map z fun c => by simp [pointed_stalk_hom.val, z]]; exact hGE)
  have val : ∀ H : MvPolynomial ι ℤ, MvPolynomial.aeval (fun i => emb (x i)) H = emb (MvPolynomial.aeval x H) :=
    fun H => (MvPolynomial.comp_aeval_apply x emb.toRingHom.toIntAlgHom H).symm
  obtain ⟨F, hF, inf⟩ := from_sum_elim_card_bound (bounded_valuations_implies_structure_valuation_transcendence L E hE (show defect_of_curve L E ≤ 1 by omega) (valuation_subring_nonempty_alg_closed hE))
    (fun i => emb (x i)) i₀ hGE.transcendental ρ (by rw [val]; simpa using hρ)
  have : NumberField F := @NumberField.mk F _ _ hF
  exact inf ((fin F).subset fun z hz => ⟨fun H hH => hz.1 H (by rw [val, hH, map_zero]), hz.2⟩)

theorem kaehler_derivation_nondegeneracy_property_valuation_transcendence_3 : kaehler_differential_generators := by
  intro k K _ _ _ _ _ ι _ x i ρ hC ht hρ fin
  have : Algebra.IsAlgebraic ℚ (AlgebraicClosure k) := Algebra.IsAlgebraic.trans ℚ k _
  obtain ⟨𝓑, hB, -⟩ := integral_basis_existence_holds_heights_valuations_kahler k K hC _ ht
  obtain ⟨s₁, s₂, h⟩ := finite_place_valuation_bounds.exists_two_nonproportional_nonzero_elements (main_result_heights_valuations_kahler_3 kaehler_trace_equivalence_holds) 𝓑
    (transcendence_degree_at_least_two (AlgebraicClosure k) hC x i ht ρ hρ fin)
  rw [← hB]
  exact ⟨𝓑.D, s₁, s₂, 𝓑.det_t_eq_one, h⟩

end bounded_height_framework.valuation_transcendence
