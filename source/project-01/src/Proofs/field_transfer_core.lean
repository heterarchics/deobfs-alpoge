import Proofs.transcendence_witness
import Proofs.polynomial_vanishing_valuation

set_option autoImplicit false
namespace transcendence_main_conjectures.valuation_ring_hom_transfer
open MvPolynomial IntermediateField
theorem top : transcendence_main_conjectures.final_contradiction := fun ⟨D, continuous_sum_fderiv_complex_part_sq, lifted_data⟩ ⟨c, cc, core⟩ => by
  refine ⟨fun σ => c (4 * σ + D σ), cc.comp (Primrec.nat_add.to_comp.comp (Primrec.nat_mul.to_comp.comp (.const 4) .id) continuous_sum_fderiv_complex_part_sq), fun k _ _ _ σ N l t ht F hF X cut dom => ?_⟩
  obtain ⟨α, a⟩ := bound_span F hF
  obtain ⟨K, L, _, _, _, _, j, ξ, κ, r, left_right_mul, m, lm, η, f, fourier_transform_sum_a_identity, s, g⟩ := (lifted_data σ).2 k N l X α cut dom
  have nz : ∀ P, aeval ξ P ≠ 0 → ∃ x ∈ X, eval x P ≠ 0 := fun P o => by_contra fun u => o ((g P).2 fun x m => not_not.1 fun w => u ⟨x, m, w⟩)
  obtain o | o := (derivation_approximation_framework.field_data.morphism_group (F : Set k) X).eq_empty_or_nonempty
  · exact ⟨1, totalDegree_one.trans_le (Nat.zero_le _), nz 1 (by simp), fun x m => (o.le m).elim⟩
  obtain ⟨x, max_valuation, hx⟩ := lift_homogeneous_polynomial_sequence o (b := N + 2) (by simp) (by omega)
  obtain ⟨e, he⟩ := tensor_product_sum κ x fun i j => Submodule.span_mono s (a _ ((max_valuation i).2 j))
  have poly_range_in_domain : ∀ i, scaled_y0 N κ (algebraMap (adjoin ℚ t) k ∘ e) i = x i := fun i => funext (he i)
  obtain ⟨n, ln, P, p, d, z⟩ := core (4 * σ + D σ) k K L j m _ N σ r κ ξ η f trivial (by omega) fourier_transform_sum_a_identity (adjoin ℚ t) (algebraMap _ k) e
    (fun S => (matrix_factorization_consequence (algebraMap (adjoin ℚ t) k) ht Subtype.prop S).map fun f => f.toRingHom.toRatAlgHom) fun i P p => by
      rw [poly_range_in_domain]
      exact (g P).1 p _ (max_valuation i).1
  exact ⟨P, d.trans ln, nz P p, (hx n P d).1 (Set.forall_mem_image.2 fun i w => poly_range_in_domain i ▸ z i w)⟩
end transcendence_main_conjectures.valuation_ring_hom_transfer
