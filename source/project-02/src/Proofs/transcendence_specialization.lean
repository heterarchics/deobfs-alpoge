import Proofs.localization_subalgebra
import Proofs.valuation_transfer_chains

noncomputable section

namespace bounded_height_framework.height_valuation_transfer

open bounded_height_framework.V.extended_scheme_height_properties

theorem uniqueness_of_invariant {L E : Type} [Field L] [Field E] [Algebra L E] {p p' : ℕ}
    (h : has_transcendence_basis L E p) (h' : has_transcendence_basis L E p') : p = p' := by
  obtain ⟨s, hs⟩ := h
  obtain ⟨s', hs'⟩ := h'
  have := hs.cardinalMk_eq hs'
  simpa using this

theorem alg_indep_coe_intermediate_field {L K : Type} [Field L] [Field K] [Algebra L K]
    {E : IntermediateField L K} {p : ℕ} {τ : Fin p → E}
    (h : AlgebraicIndependent L fun a => (τ a : K)) : AlgebraicIndependent L τ :=
  (AlgHom.algebraicIndependent_iff E.val Subtype.val_injective).mp h

theorem characterization_of_property (hD : gluing_data_structure_effective_nullstellensatz_projective) (h_subalgebra_le : main_valuation_theorem_height_valuation_transfer) (spectral_torsion_free : intermediate_field_structure_transfer)
    (h_intro_var_49 : algebraic_independence_valuation_equivalence) (h_equivariant_perm : transfer_property_main_height_valuation_transfer) (effective_transfer_property_holds : algebraic_dependence_transfer_height_valuation_transfer) (h_mem_t_5 : diagram_relation_equivalence)
    {L K : Type} [Field L] [CharZero L] [Field K] [Algebra L K] (X : auxiliary_polynomial_system_height_bound_transcendence L K) (Δ : delta_structure X)
    (n : ℕ) (hΔ : admissible_system Δ n) (E : IntermediateField L K) (p : ℕ) (hE : Nonempty (auxiliary_polynomial_system_height_bound_transcendence L E))
    (hp : has_transcendence_basis L E p) : has_dense_specialization Δ E ↔ ∃ (m : ℕ) (τ : Fin p → E)
      (f : Fin (p + 1) → E), joint_solvability_condition Δ n m (fun i => (τ i : K)) fun i => (f i : K) := by
  constructor
  · rintro ⟨-, p', h_eq_pair, hp', h_det_norm_lower_bound⟩
    obtain rfl := uniqueness_of_invariant hp hp'
    obtain ⟨Y, hY, h_main_5⟩ := spectral_torsion_free L K X E hΔ.2.1 hE
    obtain ⟨m, ω, hω, intertwining_structured_decomposition_partition_3⟩ := h_det_norm_lower_bound Y hY
    obtain ⟨τ, hτ⟩ := hp
    have house_pow_le_pow_house := ((hD L E p).2.1 τ hτ).2 m
    choose f hf using fun i => house_pow_le_pow_house (ω i)
    have h_funext_eq : (fun i => omega_tprod L m τ (f i)) = ω := funext fun i => (hf i).symm
    refine ⟨m, τ, f, h_eq_pair, (h_intro_var_49 L K E p m τ f hτ.1).1 (h_funext_eq ▸ hω), fun i b q hq => ?_⟩
    obtain ⟨z, ι, hz⟩ := hΔ.2.2.2 b q hq
    have hi : has_good_reduction_property Y (valuation_invariant_height_valuation_transfer X (valuation_bound_height_valuation_transfer Δ) E) (omega_tprod L m τ (f i)) := by
      rw [← hf i]; exact intertwining_structured_decomposition_partition_3 i
    exact ⟨z, ι, hz, h_equivariant_perm L K X Δ n p m E Y τ (f i) b q z ι hΔ h_main_5 hτ hi hq hz⟩
  · rintro ⟨m, τ, f, hf⟩
    have last_component_3 := (h_mem_t_5 L K X Δ n p m _ _ hΔ).1 hf
    have hind : AlgebraicIndependent L τ :=
      alg_indep_coe_intermediate_field (h_subalgebra_le L K X Δ p m _ _ last_component_3).1
    exact ⟨hE, p, hf.1, hp, fun Y _ => ⟨m, fun i => omega_tprod L m τ (f i),
      (h_intro_var_49 L K E p m τ f hind).2 hf.2.1, effective_transfer_property_holds L K X Δ p m E Y τ f hp last_component_3⟩⟩

theorem expansion_condition_chain_holds : implication_chain_eight_hypotheses_to_diophantine_characterization := by
  intro hD h_subalgebra_le spectral_torsion_free h_intro_var_49 h_equivariant_perm effective_transfer_property_holds effective_transfer_hyp_2 h_mem_t_5 L K _ _ _ _ X Δ n hΔ
  have two := characterization_of_property hD h_subalgebra_le spectral_torsion_free h_intro_var_49 h_equivariant_perm effective_transfer_property_holds h_mem_t_5 X Δ n hΔ
  refine ⟨⟨fun hs => ?_, fun hno => ?_⟩, two⟩
  · rintro ⟨p, m, τ, f, hf⟩
    have last_component_3 := (h_mem_t_5 L K X Δ n p m τ f hΔ).1 hf
    obtain ⟨E, τ₀, f₀, hE, hc, h_tau0_nonneg, hτ, hf₀⟩ := effective_transfer_hyp_2 L K X Δ p m τ f last_component_3
    have e1 : (fun i => (τ₀ i : K)) = τ := funext hτ
    have e2 : (fun i => (f₀ i : K)) = f := funext hf₀
    refine hs E hc ((two E p hE ⟨τ₀, h_tau0_nonneg⟩).2 ⟨m, τ₀, f₀, ?_⟩)
    rw [e1, e2]
    exact hf
  · intro E _ hE
    obtain ⟨h_k_exists, p, -, hp, -⟩ := id hE
    obtain ⟨m, τ, f, h⟩ := (two E p h_k_exists hp).1 hE
    exact hno ⟨p, m, _, _, h⟩

end bounded_height_framework.height_valuation_transfer
