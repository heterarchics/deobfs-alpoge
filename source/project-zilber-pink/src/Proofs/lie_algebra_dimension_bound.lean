import Proofs.lie_algebra_weight_bounds

set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra.lie_ideal_dimension_bounds
open matrix_quadratic_form_bounds Matrix MvPolynomial good_triples_height
open approximation_growth_bounds (growth_param_conditions E definable_set_via_polynomials complex_structure_matrix Le approximate_function le_one_of_le_enum E_geq_R_monotone_lower_bound E_mono_left E_add_cancel)
open matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds (integer_matrix_properties)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

theorem error_bound_for_injective_evaluation (G : composite_prop_bundle) (l : symplectic_orbit_axioms_bundle) (k : transcendence_rank_axioms_bundle) (b : frobenius_lift_theta_axioms_bundle) (bl' : prop_forall_lambda_zero) (al : valuation_subadditivity_lie_ideal_dimension_bounds) {j M M' v D : ℕ} (L : lifting_condition_integrality_embedding_bounded g M) (L' : lifting_condition_integrality_embedding_bounded g M')
    (h_proximity : ∀ i ≤ j, lifting_condition_integrality_embedding_bounded (g * i) M') {ι : coefficient_sum_type g r M → coefficient_sum_type g r M'} (hι : ∀ T k, co M T k = co M' T (ι k)) {V : Set (triplet_structure (g + r))}
    {𝔩 : Lie (g + r)} {τ₀} (n : compatible_tau_lie 𝔩 τ₀) (hV : V ⊆ jet_universe_contains_special_set (star_preserves_lie_bracket g r M) (shifted_set 𝔩 τ₀)) (K : Subfield ℂ) [Countable K]
    {y : triplet_structure (g + r) → Fin v → ℂ} {ok : triplet_structure (g + r) → Prop} (prime_count_in_interval : ∀ φ, matrix_entries_are_polynomials_of_degree_le D φ → (∃ u, φ u ≠ 0) → ∃ W, vector_weight_support M W ∧ W ⊆ V ∧
      relation_monotone_zero_level M W < relation_monotone_zero_level M V ∧ ∃ (Θ : MvPolynomial (coefficient_sum_type g r M) ℂ) (e : ℕ), Θ.IsHomogeneous e ∧ (∃ T ∈ W, eval (co M T) Θ ≠ 0) ∧
        ∀ T, eval (co M T) Θ ≠ 0 → ok T ∧ φ (y T) ≠ 0) : ∀ m ≤ j, ∀ Φ : (Fin m × Fin v → ℂ) → ℂ, matrix_entries_are_polynomials_of_degree_le D Φ → (∃ u, Φ u ≠ 0) →
      ∃ p : Fin m → triplet_structure (g + r), (∀ i, p i ∈ V ∧ p i ∈ shifted_set 𝔩 τ₀ ∧ ok (p i)) ∧ Φ (fun x => y (p x.1) x.2) ≠ 0 ∧
        ∑ i, product_height (𝔩 ⊓ minimal_sub_object (p i)) (p i) + m * (good_dim M V + 1) ≤ m * product_height 𝔩 τ₀ + rank_in_subset K (co M' (reindex_family_via_equiv_structure_transfer_via_reindexing m p)) := by
  obtain ⟨⟨𝒯, monomial_to_poly⟩, -⟩ := b.exists_reduction_family_2 g r M _ _ L.good
  obtain ⟨⟨hl_bound, h_exists_13⟩, -⟩ := b.exists_reduction_family_2 g r M' _ _ L'.good
  intro m
  induction m with
  | zero => exact fun _ Φ _ ⟨u, hu⟩ => ⟨Fin.elim0, fun i => i.elim0, (congrArg Φ (funext fun x => x.1.elim0)).trans_ne hu, by simp⟩
  | succ m ih =>
    rintro hm Φ hΦ ⟨u, hu⟩
    obtain ⟨p, p1, p2, two_pow_le_ack_three⟩ := ih (by omega) _ ((degree_preservation_under_split hΦ).1 _) ⟨_, (congrArg Φ (split_reconstruction_identity u)).trans_ne hu⟩
    obtain ⟨W, w_of_EE_identity, w_of_WEx_identity, W_cubed_zero, Θ, e, t1, ⟨T, t2, sum_bounded_by_next_growth⟩, opaque_implication_3⟩ := prime_count_in_interval _ ((degree_preservation_under_split hΦ).2 _) ⟨_, p2⟩
    obtain ⟨π, hπ⟩ := (bl' g r m M').1
    have ms := (hπ p fun i => (p1 i).2.1.1).1
    have := C.countable_field_generated_by_ratios K (co M' (reindex_family_via_equiv_structure_transfer_via_reindexing m p))
    have large_bound_formula := alg_closure_adjoin_countable (K := pair_action_identity K (co M' (reindex_family_via_equiv_structure_transfer_via_reindexing m p))) (Set.countable_range fun d => Θ.coeff d)
    obtain ⟨q', q_bracket_bound, pm_identity⟩ := (G.f.lie_adjoint_bilinear_forms _ _ _ _ _ monomial_to_poly).1 W _ w_of_EE_identity (Set.countable_coe_iff.1 large_bound_formula)
    obtain ⟨γ, hγ, q, hq, rfl⟩ := hV (w_of_WEx_identity q_bracket_bound)
    have pr := (((b.ps_val_galois g r M _ _ L.good).mem γ).1 hγ).2 q hq.1
    rw [equivalent_theta_same_fiber _ pr] at pm_identity
    have ev_negation_identity := (theta_series_lie_algebra.siegel_parabolic_covering.F_equivalence_transfer w_of_EE_identity.1 hq.1 (theta_series_lie_algebra.siegel_parabolic_covering.v_subset_x w_of_EE_identity.1 q_bracket_bound) pr).1 q_bracket_bound
    obtain ⟨one_le_I_one, one_le_two_pow_nat⟩ := opaque_implication_3 q fun z => sum_bounded_by_next_growth ((pm_identity t2).2 _ ⟨e, Θ, t1, fun d => alg_closure_adjoin_contains_S ⟨d, rfl⟩, rfl⟩ z)
    obtain ⟨-, g2, eta2_over_eta3_cubed⟩ := L.gen r (is_alg_closed_of (pair_action_identity K (co M' (reindex_family_via_equiv_structure_transfer_via_reindexing m p))) (Set.range fun d => Θ.coeff d)) inferInstance q hq.1
    have r1 := eta2_over_eta3_cubed W ev_negation_identity pm_identity
    have r2 : good_dim M W ≤ _ := ((G.f.height_bound_implies_2 _ _ _ (G.f.dimension_equals_height _ _ _ _ _ monomial_to_poly).1).2.2.2.1 _ _ pm_identity).trans (g2.le.trans
      ((((k.hRK _ _ _ _ _ (monomial_to_poly.ne q hq.1) (monomial_to_poly.ne q hq.1)).2.2.2 _ alg_closure_adjoin_contains_K).1).trans
      (valuation_inequality_under_relation k.hRK (h_exists_13.ne q hq.1) (monomial_to_poly.ne q hq.1) fun c c' => element_of_subfield_is_algebraic (by rw [hι, hι]; exact ratio_in_multiplicative_set _ _ _ _))))
    have minimum_exponential_sum_implies_zero_derivative := al.2 _ _ g r M' K (h_proximity m (by omega)) L' _ ms q hq.1
    have fin24_to_fin4_integer_table := build_triple l L n hV hq
    refine ⟨Fin.snoc p q, fun i => ?_, ?_, ?_⟩
    · induction i using Fin.lastCases with
      | last => rw [Fin.snoc_last]; exact ⟨w_of_WEx_identity ev_negation_identity, hq, one_le_I_one⟩
      | cast i => rw [Fin.snoc_castSucc]; exact p1 i
    · rw [← split_reconstruction_identity fun x => _]
      simpa only [Fin.snoc_last, Fin.snoc_castSucc] using one_le_two_pow_nat
    · have : reindex_family_via_equiv_structure_transfer_via_reindexing (m + 1) (Fin.snoc p q) = combine_integrals (reindex_family_via_equiv_structure_transfer_via_reindexing m p) q := by rw [reindex_family_via_equiv_structure_transfer_via_reindexing, Fin.init_snoc, Fin.snoc_last]
      have etale_lifting_2 : rank_in_subset K (co M' (reindex_family_via_equiv_structure_transfer_via_reindexing m p)) + rank_in_subset (pair_action_identity K (co M' (reindex_family_via_equiv_structure_transfer_via_reindexing m p))) (co M' q) ≤ rank_in_subset K (co M' (reindex_family_via_equiv_structure_transfer_via_reindexing (m + 1) (Fin.snoc p q))) := by
        rw [this]; exact minimum_exponential_sum_implies_zero_derivative
      simp only [Fin.sum_univ_castSucc, Fin.snoc_last, Fin.snoc_castSucc,    Nat.succ_mul]
      omega

end theta_series_lie_algebra.lie_ideal_dimension_bounds
