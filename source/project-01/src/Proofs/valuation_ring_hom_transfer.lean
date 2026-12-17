import Proofs.transcendence_witness
import Proofs.polynomial_vanishing_valuation

set_option autoImplicit false
namespace transcendence_main_conjectures.valuation_ring_hom_transfer
open MvPolynomial
theorem preserved_under_map_commutation_under_algebra_map {K L : Type} [Field K] [Field L] (φ : K →+* L) {m C N s r : ℕ} {κ : Fin C → K} {ξ : Fin N → K} {η : Fin s ⊕ Fin r → K} {f : Option (Fin r) → K} (h : graded_data_structure m κ ξ η f) :
    graded_data_structure m (φ ∘ κ) (φ ∘ ξ) (φ ∘ η) (φ ∘ f) := ⟨h.1, h.2.1, (map_ne_zero φ).2 h.2.2.1, fun o => ⟨(Sum.comp_elim φ κ (η ∘ .inr)).subst (motive := fun y => derivation_frame_existence.primcodable_structure.polynomial_data_structure C y (φ (η o))) (adjoin_algebraic_of_algebraically_independent φ (h.2.2.2.1 o).1),
      (Sum.comp_elim φ κ ξ).subst (motive := fun y => derivation_frame_existence.primcodable_structure.scaled_val_at_bound C y (φ (η o))) (isomorphic_extension_criterion φ (h.2.2.2.1 o).2)⟩, fun o => (Sum.comp_elim φ κ η).subst (motive := fun y => derivation_frame_existence.primcodable_structure.scaled_val_at_bound C y (φ (f o))) (isomorphic_extension_criterion φ (h.2.2.2.2 o))⟩
theorem snd (computable_field_resolution_restated : transcendence_main_conjectures.computable_field_has_resolution) (resolution_transfer_to_subfield : transcendence_main_conjectures.subgroup_bound_via_pairing) (lq : transcendence_main_conjectures.exists_computable_resolution_of_rationals_transcendence_main_conjectures) (grw_implies : transcendence_main_conjectures.resolution_negation_characterization_transcendence_main_conjectures) (coeffs_union_of_finset : transcendence_main_conjectures.range_and_degree_bound_property_transcendence_main_conjectures) (transcendence_basis_transfer_under_embedding : transcendence_main_conjectures.transcendence_basis_transfer_transcendence_main_conjectures) : transcendence_main_conjectures.subgroup_order_bound := fun qs => by
  obtain ⟨E, pi_form_sum, lq⟩ := lq
  obtain ⟨R, kl⟩ := computable_field_resolution_restated E pi_form_sum
  refine (qs E R kl).imp fun c h => ⟨h.1, fun σ k _ _ _ K L _ _ _ _ j m C N s r κ ξ η f ⟨φ⟩ l fourier_transform_sum_a_identity Ω _ _ ρ e p g => ?_⟩
  let χ : K →+* ℂ := φ.comp j
  let ψ : k →+* ℂ := χ.comp (algebraMap k K)
  have h_homogeneous_psi : ψ = φ.comp (algebraMap k L) := RingHom.ext fun a => congrArg φ (j.commutes a)
  have H : graded_data_structure m (ψ ∘ κ) (φ ∘ ξ) (χ ∘ η) (χ ∘ f) := by
    rw [h_homogeneous_psi]
    exact preserved_under_map_commutation_under_algebra_map φ fourier_transform_sum_a_identity.2.2.2.1
  obtain ⟨n, ln, o⟩ := h.2 σ m C N s r _ (ψ ∘ ρ ∘ e) _ _ _ H l
  have eval_mv_poly_map : Sum.elim (ψ ∘ κ) (pre (ψ ∘ ρ ∘ e) n) = ψ ∘ Sum.elim κ (pre (ρ ∘ e) n) := (Sum.comp_elim ψ κ (pre (ρ ∘ e) n)).symm
  have poly_range_in_domain : ∀ i, scaled_y0 N (ψ ∘ κ) (ψ ∘ ρ ∘ e) i = ψ ∘ scaled_y0 N κ (ρ ∘ e) i := fun i => funext fun _ => by simp only [scaled_y0, Function.comp, map_sum, map_mul]
  have cf := (coeffs_union_of_finset k K χ _ (Sum.elim κ (pre (ρ ∘ e) n))).2
  have e0 := fun x Q => eval_constant_coeff (ι := Fin N) ψ (ψ := ψ) (RingHom.comp_id ψ).symm x Q
  simp only [conclusion_hypotheses, eval_mv_poly_map, poly_range_in_domain] at o
  obtain ⟨A, a, b, o⟩ | ⟨u, o⟩ | ⟨P, b, o⟩ | ⟨b, -, a, o⟩ := o
  · obtain ⟨Q, -, rfl⟩ := (cf _).1 n A b
    refine (a ?_).elim
    rw [fourier_transform_sum_a_identity.2.2.1.eq_zero_of_aeval_eq_zero Q ((eval_constant_coeff χ rfl _ Q).1 ((congrArg (eval · _) (funext fun i => map_div₀ χ _ _)).trans o)), map_zero]
  · exact (fourier_transform_sum_a_identity.2.2.2.2 u (transcendence_basis_transfer_under_embedding k K χ _ _ s r η n m (f u) fourier_transform_sum_a_identity.1 fourier_transform_sum_a_identity.2.1 o)).elim
  · obtain ⟨Q, d, rfl⟩ := (cf _).1 n P b
    obtain ⟨a, i, -, o⟩ | ⟨a, o⟩ := o
    · exact (o ((e0 _ Q).2 (g i ((eval_constant_coeff φ h_homogeneous_psi ξ Q).1 a)))).elim
    · exact ⟨n, ln, Q, fun z => a ((eval_constant_coeff φ h_homogeneous_psi ξ Q).2 z), d, fun i w => (e0 _ Q).1 (o i w)⟩
  · rw [((kl.2 b).1 n).resolve_left a] at o
    exact ((grw_implies E Ω ℂ (ψ.comp ρ) e).1 b n o (resolution_transfer_to_subfield E Ω ℚ (fun S => (p S).map fun f => f.toRingHom.toRatAlgHom) lq)).elim
end transcendence_main_conjectures.valuation_ring_hom_transfer
