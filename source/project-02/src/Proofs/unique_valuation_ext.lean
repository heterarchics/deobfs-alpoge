import Proofs.unitary_orbit_relation
noncomputable section
namespace bounded_height_framework.algebraic_independence_bounding.valuation_algebraic_properties
open reduced_basis_valuation

def bound_g_plus_n_squared (g n : ℕ) : ℕ := g + 1 + (n + 1) ^ 2

theorem unique_valuation_iff_z_condition (L : conjecture_bundle_reduced_basis_valuation) (fd : frame_properties_hold) (rep : homogeneous_eval_membership_relation) {C : two_generator_field_structure} {n g : ℕ} (hn : C.filtered_ring_structure_witt_verschiebung_filtration n)
    (hg : genus_2 ℂ C.K ≤ g) (u : C.K) :
    (∃ P : valuation_subring_data_reduced_basis_valuation ℂ C.K, ∀ Q, Q.upper_tail_sup 1 u ↔ Q = P) ↔ Z u u ∧ ∀ y, C.submodule_of_sub (bound_g_plus_n_squared g n) y ≠ 0 →
      Z u (C.submodule_of_sub (bound_g_plus_n_squared g n) y) → ¬Z u (C.submodule_of_sub (bound_g_plus_n_squared g n) y)⁻¹ ∧
        ∀ a : ℂ, a ≠ 0 → ¬Z u (C.submodule_of_sub (bound_g_plus_n_squared g n) y - algebraMap ℂ C.K a) := by
  constructor
  · rintro ⟨P, hP⟩
    refine ⟨⟨P, (hP P).2 rfl, (hP P).2 rfl⟩, fun y hy ⟨Q, q_rewrite, hQf⟩ => ⟨?_, ?_⟩⟩
    · rintro ⟨Q', h_q_prop, h_q_prime⟩
      have e : Q' = Q := ((hP Q').1 h_q_prop).trans ((hP Q).1 q_rewrite).symm
      rw [e] at h_q_prime
      rw [le_of_val_iff_le_val Q hy] at hQf
      rw [le_of_val_iff_le_val Q (inv_ne_zero hy), valuation_inv_negates L Q hy] at h_q_prime
      omega
    · rintro a ha ⟨Q', h_q_prop, h_q_prime⟩
      have e : Q' = Q := ((hP Q').1 h_q_prop).trans ((hP Q).1 q_rewrite).symm
      rw [e] at h_q_prime
      have := val_sub_valuation_algebraic_properties_3 L Q hQf h_q_prime
      rw [sub_sub_cancel] at this
      exact val_one_not L Q ha this
  · rintro ⟨⟨P, surj_witness, -⟩, h⟩
    refine ⟨P, fun Q => ⟨fun hQ => ?_, fun e => e ▸ surj_witness⟩⟩
    by_contra kernel_nonzero
    obtain ⟨f, hfd, hf⟩ := (fd ℂ C.K).single P
    obtain ⟨y, rfl⟩ := (rep C n hn).2 f (bound_g_plus_n_squared g n)
      (Nat.add_le_add_right (hfd.trans (Nat.add_le_add_right hg 1)) _)
    have rational_in_zmultiples_implies_zero : C.submodule_of_sub (bound_g_plus_n_squared g n) y ≠ 0 := fun h0 => kernel_nonzero ((hf Q).1 (Or.inl h0))
    obtain ⟨h1, h2⟩ := h y rational_in_zmultiples_implies_zero ⟨P, surj_witness, (hf P).2 rfl⟩
    have hQf : ¬Q.upper_tail_sup 1 (C.submodule_of_sub (bound_g_plus_n_squared g n) y) := fun h' => kernel_nonzero ((hf Q).1 h')
    by_cases h0 : Q.upper_tail_sup 0 (C.submodule_of_sub (bound_g_plus_n_squared g n) y)
    · have frame_derivative_formula := L.val_residue_approx ℂ C.K Q _ h0
      by_cases ha : Q.val (C.submodule_of_sub (bound_g_plus_n_squared g n) y) = 0
      · rw [ha, map_zero, sub_zero] at frame_derivative_formula
        exact hQf frame_derivative_formula
      · exact h2 _ ha ⟨Q, hQ, frame_derivative_formula⟩
    · refine h1 ⟨Q, hQ, Or.inr ?_⟩
      rw [valuation_inv_negates L Q rational_in_zmultiples_implies_zero]
      rw [le_of_val_iff_le_val Q rational_in_zmultiples_implies_zero] at h0
      omega

theorem unique_valuation_family (L : conjecture_bundle_reduced_basis_valuation) (dl : forcing_relation_axioms) (drop_prefix_x : definable_complex_functions_axioms) (fd : frame_properties_hold) (rep : homogeneous_eval_membership_relation)
    (rel : integral_degree_bound) (kl : extended_defining_structure) {Γ : reduction_problem_data} {C : ∀ π, Γ.X π → two_generator_field_structure} {u : ∀ π x, (C π x).K}
    (hc : transcendental_extension_transcendental_valuation_approximation_2 Γ C) (hu : bounded_and_interpolates Γ C u) :
    norm_decomposition Γ fun π x => ∃ P : valuation_subring_data_reduced_basis_valuation ℂ (C π x).K, ∀ Q, Q.upper_tail_sup 1 (u π x) ↔ Q = P := by
  obtain ⟨n, pairwise_sup_bound, hn⟩ := hc.1
  obtain ⟨g, tg, hg⟩ := kl.base_degree_dominates_2 hc
  have cubic_expansion_param : admissible_growth fun π => bound_g_plus_n_squared (g π) (n π) :=
    (tg.add (.const 1)).add ((pairwise_sup_bound.add (.const 1)).pow (.const 2))
  refine norm_decomposition.congr ?_ fun π x => unique_valuation_iff_z_condition L fd rep (hn π x) (hg π x) (u π x)
  refine dl.and (same_unitary_orbit_of_valid_data dl drop_prefix_x rel kl hc hu hu) (dl.h_wide_submodule fun Γ' ρ a ha => ?_)
  have hc' := hc.pull ρ
  have hf := kl.el hc' (cubic_expansion_param.comp ρ.chain_from_atTop_convergence) ha
  refine dl.imp (dl.not (kl.eq hc' hf (kl.zero hc'))) (dl.imp (same_unitary_orbit_of_valid_data dl drop_prefix_x rel kl hc' (hu.pull ρ) hf)
    (dl.and (dl.not (same_unitary_orbit_of_valid_data dl drop_prefix_x rel kl hc' (hu.pull ρ) (kl.inv hc' hf)))
      (dl.h_congr fun Γ'' ρ' b hb => ?_)))
  have h_constant_bound := hc'.pull ρ'
  exact dl.imp (drop_prefix_x.ne hb drop_prefix_x.zero) (dl.not (same_unitary_orbit_of_valid_data dl drop_prefix_x rel kl h_constant_bound ((hu.pull ρ).pull ρ')
    (kl.sub h_constant_bound (hf.pull ρ') (kl.const h_constant_bound hb))))

end bounded_height_framework.algebraic_independence_bounding.valuation_algebraic_properties
