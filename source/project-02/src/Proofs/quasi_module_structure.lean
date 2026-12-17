import Proofs.forcing_extension
noncomputable section
namespace bounded_height_framework.algebraic_independence_bounding
open reduced_basis_valuation valuation_algebraic_properties

theorem quasi_module_structure_from_hypotheses : theorem_yielding_quasi_module := by
  intro L dl drop_prefix_x pl fd rep rel kl
  constructor
  · intro Γ C Q φ hc hQ hφ
    obtain ⟨n, pairwise_sup_bound, hn⟩ := hc.1
    obtain ⟨e, cartan_element_bracket_action, he⟩ := hφ.1
    have cubic_expansion_param : admissible_growth fun π => e π + (n π + 1) ^ 2 := cartan_element_bracket_action.add ((pairwise_sup_bound.add (.const 1)).pow (.const 2))
    refine norm_decomposition.congr (R := fun π x => ∃ y : Bool × ℕ × ℕ → ℂ,
        φ π x = (C π x).submodule_of_sub (e π + (n π + 1) ^ 2) y ∧ (Q π x).upper_tail_sup 1 ((C π x).submodule_of_sub (e π + (n π + 1) ^ 2) y))
      (dl.h_congr_2 fun Γ' ρ a ha => ?_) fun π x => ⟨fun h => ?_, fun ⟨y, hy, h⟩ => hy ▸ h⟩
    · exact dl.and (kl.eq (hc.pull ρ) (hφ.pull ρ) (kl.el (hc.pull ρ) (cubic_expansion_param.comp ρ.chain_from_atTop_convergence) ha))
        (dl.subst (R := fun π x y => (Q (ρ.par π) (ρ.pt x)).upper_tail_sup 1
          ((C (ρ.par π) (ρ.pt x)).submodule_of_sub (e (ρ.par π) + (n (ρ.par π) + 1) ^ 2) y))
          (norm_decomposition.pull hQ ((ρ.lift_nat_indexed (cubic_expansion_param.comp ρ.chain_from_atTop_convergence)).color_count fun _ => Bool × ℕ × ℕ)) ha)
    · obtain ⟨y, hy⟩ := (rep (C π x) (n π) (hn π x)).2 (φ π x) _ (Nat.add_le_add_right (he π x) _)
      exact ⟨y, hy, hy ▸ h⟩
  · intro Γ C W R hc hW hR
    obtain ⟨n, pairwise_sup_bound, hn⟩ := hc.1
    obtain ⟨g, tg, hg⟩ := kl.base_degree_dominates_2 hc
    have cubic_expansion_param : admissible_growth fun π => bound_g_plus_n_squared (g π) (n π) :=
      (tg.add (.const 1)).add ((pairwise_sup_bound.add (.const 1)).pow (.const 2))
    have h := forcing_existence_of_witness (W := W) fd rep hn hg
    refine norm_decomposition.congr (dl.h_congr_step (Y := forcing_index_type Γ C W) (W := forcing_condition_index Γ W) (r := probability_x Γ C W _) (h := h)
      (R := fun π x a => R π x (ULift.down a)) ?_ ?_)
      fun π x => ⟨fun ⟨Q, hQ⟩ => ⟨⟨Q⟩, hQ⟩, fun ⟨a, ha⟩ => ⟨_, ha⟩⟩
    · refine norm_decomposition.congr (Γ := Γ.color_count (forcing_condition_index Γ W)) (R := fun π x => ∀ w : W π, ∃ P : valuation_subring_data_reduced_basis_valuation ℂ (C π x.1).K, ∀ Q,
          Q.upper_tail_sup 1 ((C π x.1).submodule_of_sub (bound_g_plus_n_squared (g π) (n π)) fun m => x.2 (w, m)) ↔ Q = P)
        (dl.h_defs_field hW fun Γ' ρ j => ?_) fun π x => ⟨fun ⟨a, ha⟩ w => ⟨_, ha w⟩, fun hx => ?_⟩
      · exact unique_valuation_family L dl drop_prefix_x fd rep rel kl ((hc.pull (Hom.incl_extended Γ _)).pull ρ)
          (kl.el ((hc.pull (Hom.incl_extended Γ _)).pull ρ) (cubic_expansion_param.comp ρ.chain_from_atTop_convergence)
            (same_unitary_orbit_pullback ((dl.var (forcing_condition_index Γ W)).pull ρ) fun π m => (j π, m)))
      · choose P hP using hx
        exact ⟨⟨P⟩, hP⟩
    · exact hR _ (Hom.incl_extended_general Γ _ _ _ h) _ (forcing_existence_from_coverage dl drop_prefix_x rel kl hc cubic_expansion_param h)

end bounded_height_framework.algebraic_independence_bounding
