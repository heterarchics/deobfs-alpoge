module
public import Proofs.p_adic_lattice_points

@[expose] public section

namespace valuation_height_bounds_4.main_result_and_hypothesis_chain.polynomial_coefficient_valuation_bounds

open diophantine_approximation_height_bounds Matrix MvPolynomial

namespace galois_fixed_implies_algebraic_integrality

variable {p : ℕ}

noncomputable def recursive_p_elementary_symmetric_def (u : hypothesis_bundle_discriminant_height_main)
    (x y : (Fin 2 → ZMod 2) → (Fin 2 → ZMod p) → hypothesis_bundle_discriminant_height_main) : p_adic_index_type p → hypothesis_bundle_discriminant_height_main
  | none => u / 2
  | some (false, h, a) => x h a
  | some (true, h, a) => y h a

theorem recursive_eval_matches_weierstrass (Λ : PeriodPair) (u : hypothesis_bundle_discriminant_height_main)
    (x y : (Fin 2 → ZMod 2) → (Fin 2 → ZMod p) → hypothesis_bundle_discriminant_height_main) (hu : (u : ℂ) = Λ.g₂)
    (hxy : ∀ h a, (x h a : ℂ) = Λ.weierstrassP (sum_of_two_lattice_shifts Λ h a) ∧
      (y h a : ℂ) = Λ.derivWeierstrassP (sum_of_two_lattice_shifts Λ h a))
    (P : MvPolynomial (p_adic_index_type p) ℤ) :
    ((aeval (recursive_p_elementary_symmetric_def u x y) P : hypothesis_bundle_discriminant_height_main) : ℂ) = aeval (period_pair_eval Λ) P := by
  have fatou_component : (fun v => ((recursive_p_elementary_symmetric_def u x y v : hypothesis_bundle_discriminant_height_main) : ℂ)) = period_pair_eval Λ := by
    funext v
    rcases v with _ | ⟨_ | _, h, a⟩
    · simp only [recursive_p_elementary_symmetric_def, period_pair_eval, IntermediateField.coe_div, hu]
      rfl
    · exact (hxy h a).1
    · exact (hxy h a).2
  rw [← fatou_component]
  exact comp_aeval_apply (recursive_p_elementary_symmetric_def u x y)
    (IntermediateField.val (algebraicClosure ℚ ℂ)).toRingHom.toIntAlgHom P

theorem sigma_commutes_with_recursive_eval (σ : hypothesis_bundle_discriminant_height_main ≃ₐ[ℚ] hypothesis_bundle_discriminant_height_main) (u : hypothesis_bundle_discriminant_height_main)
    (x y : (Fin 2 → ZMod 2) → (Fin 2 → ZMod p) → hypothesis_bundle_discriminant_height_main) (g : Matrix (Fin 2) (Fin 2) (ZMod p))
    (hu : σ u = u) (hg : ∀ h a, σ (x h a) = x h (a ᵥ* g) ∧ σ (y h a) = y h (a ᵥ* g))
    (P : MvPolynomial (p_adic_index_type p) ℤ) :
    σ (aeval (recursive_p_elementary_symmetric_def u x y) P) = aeval (recursive_p_elementary_symmetric_def u x y) (rename (matrix_action_on_points g) P) := by
  have fatou_component : (fun v => σ (recursive_p_elementary_symmetric_def u x y v)) = recursive_p_elementary_symmetric_def u x y ∘ matrix_action_on_points g := by
    funext v
    rcases v with _ | ⟨_ | _, h, a⟩
    · simp [recursive_p_elementary_symmetric_def, matrix_action_on_points, hu, map_ofNat]
    · exact (hg h a).1
    · exact (hg h a).2
  rw [aeval_rename, ← fatou_component]
  exact comp_aeval_apply (recursive_p_elementary_symmetric_def u x y) σ.toAlgHom.toRingHom.toIntAlgHom P

end galois_fixed_implies_algebraic_integrality

open galois_fixed_implies_algebraic_integrality in
theorem composite_proposition_chain : galois_fixed_implies_algebraic_integrality := by
  intro hfix hshift p _ L j Λ A Q N S b a k hL hS
  obtain ⟨-, -, ⟨u, -, hu, -⟩, x, y, hxy, hσ⟩ := hL
  set P := composed_polynomial Q S b a k
  have hmem : aeval (recursive_p_elementary_symmetric_def (u : hypothesis_bundle_discriminant_height_main) x y) P ∈ L := by
    refine hfix L _ fun σ h_sigma_f_alg_map => ?_
    obtain ⟨g, hgA, hunit, hg⟩ := hσ σ h_sigma_f_alg_map
    have hu' : σ (u : hypothesis_bundle_discriminant_height_main) = u := (IntermediateField.mem_fixingSubgroup_iff _ σ).mp h_sigma_f_alg_map u u.2
    rw [sigma_commutes_with_recursive_eval σ _ x y g hu' hg,
      hshift p Q N S b a k g hunit fun i m => hS i m g hgA hunit]
  exact ⟨⟨_, hmem⟩, recursive_eval_matches_weierstrass Λ _ x y hu hxy P⟩

end valuation_height_bounds_4.main_result_and_hypothesis_chain.polynomial_coefficient_valuation_bounds
