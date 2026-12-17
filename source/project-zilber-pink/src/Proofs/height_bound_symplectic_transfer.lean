import Proofs.height_pairing_transfer

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.Top.height_pairing_transfer
open MvPolynomial Module Matrix almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.transfer_structure_congruence almost_complex_lattice_automorphic.transfer_structure_congruence.p_adic_density_averaging
open matrix_quadratic_form_bounds (valid_params_probabilistic_independence_bounds)
open matrix_quadratic_form_bounds.F (algebraic_closure_Q_in_C)

variable {D D' : data_bundle_almost_complex_lattice_automorphic} {α : Matrix (Fin D'.n) (Fin D.n) ℚ} {z : vec_2 D'.n ℝ}
theorem section_agrees_on_neighborhood (fib : pushout_property) (field_special_element_in_closure : F.special_element_in_closure) (pd : matrix_entries_are_polynomials_of_degree_le) (lp : direct_sum_preserves_structure) (direct_sum_submodule_correspondence_instance : direct_sum_submodule_correspondence) (sp : step_2_commutator_property) (p_lifts_to_ring : all_decomposable) (C : D.galois_descent_data_approximation_admissibility) (C' : D'.galois_descent_data_approximation_admissibility)
    (lie : ∀ x, α * ad D.L ℚ x = ad D'.L ℚ (α *ᵥ x) * α)
    (exists_commute : ad D'.L ℝ z * map_to_real_x α = 0 ∧ D'.shift_deriv (D'.minimal_sub_object z) = ⊥) (mem : ∀ y ∈ D.X, map_to_real_x α *ᵥ y + z ∈ D'.X) :
    ∃ c : ℕ, ∀ y ∈ D.X, ∀ (k : filtration_structure_filtration_weight_decomposition) η, FiniteDimensional ℚ k → 0 ≤ η → lattice_reindexing_linear_maps k η (C.θ 3 y) → ∃ k' : filtration_structure_filtration_weight_decomposition, k ≤ k' ∧
      FiniteDimensional ℚ k' ∧ finrank ℚ k' ≤ c * finrank ℚ k ∧ lattice_reindexing_linear_maps k' (c * (η + 1)) (C'.θ 3 (map_to_real_x α *ᵥ y + z)) := by
  obtain ⟨E, e, perm_cond_apply⟩ := pd D D'
  obtain ⟨U, -, -, hU⟩ := (sp D).1
  obtain ⟨G, to_onnf_abbrev⟩ := (direct_sum_submodule_correspondence_instance D D' E e perm_cond_apply).1 U α
  have g_bound := ((direct_sum_submodule_correspondence_instance D D' E e perm_cond_apply).2.2 U α G to_onnf_abbrev).2.1
  obtain ⟨y₁, -, cm⟩ := closure_nonempty_iff.1 ⟨_, (field_special_element_in_closure D).2.2 ⊤ D.y₀
    ⟨mem_connectedComponentIn D.mem, fun _ _ _ _ => trivial, mem_real_span_top⟩⟩
  obtain ⟨bounded_index_implies_property, nat_literal_bound⟩ := adjointed_module_structure_transfer lie exists_commute cm (mem _ cm.1) (hU _ cm.1).1
  obtain ⟨⟨⟨T, t1, t2⟩, -⟩, relation_monotone_zero_level⟩ := p_lifts_to_ring D D' E e perm_cond_apply C C' 3 U α G y₁ _ three_pos dvd_rfl nat_literal_bound to_onnf_abbrev
  replace relation_monotone_zero_level := relation_monotone_zero_level cm bounded_index_implies_property
  have f1 := lead_from_matrix (z := z) e lp perm_cond_apply g_bound y₁
  have f2 : ∀ y ∈ D.X, probability_x e y (map_to_real_x α *ᵥ y + z) ∈ jet_universe_contains_special_set (E.tag_of 3) (E.shifted_set G (probability_x e y₁ (map_to_real_x α *ᵥ y₁ + z))) := fun y hy => by
    refine bounded_lattice_approximation.subset_of_saturation _ _ ⟨(perm_cond_apply.2.1 _ _).2 ⟨hy, mem y hy⟩, ?_⟩
    rw [degree_six_exceptional_bound, g_bound, add_sub_add_right_eq_sub, mulVec_sub]
    exact ⟨sub_mem (hU y hy).2.1 (hU _ cm.1).2.1, rfl⟩
  generalize jet_universe_contains_special_set (E.tag_of 3) (E.shifted_set G (probability_x e y₁ (map_to_real_x α *ᵥ y₁ + z))) = W at t2 relation_monotone_zero_level f1 f2
  replace t2 : ∀ τ, τ ∈ W ↔ τ ∈ E.X ∧ ∀ f ∈ T, f τ = 0 := fun τ => by rw [t2]; rfl
  obtain ⟨π, π', p1, p2, two_pow_le_ack_three⟩ : ∃ (π : vec_2 E.n ℝ → vec_2 D.n ℝ) (π' : vec_2 E.n ℝ → vec_2 D'.n ℝ), (∀ x x', π (probability_x e x x') = x ∧
      π' (probability_x e x x') = x') ∧ (∀ w, probability_x e (π w) (π' w) = w) ∧
        slice_by_index e (C.θ 3) (C'.θ 3) = fun w => reindexed_product_function (C.θ 3 (π w)) (C'.θ 3 (π' w)) :=
    ⟨fun w i => w (e (.inl i)), fun w i => w (e (.inr i)), fun x x' => ⟨coprod_map_apply_inl e x x', coprod_map_apply_inr e x x'⟩, pairing_surjective e, pairing_function_extension e _ _⟩
  rw [two_pow_le_ack_three] at relation_monotone_zero_level t1
  have hW : ∀ τ ∈ W, π τ ∈ D.X ∧ π' τ ∈ D'.X := fun τ h => (perm_cond_apply.2.1 _ _).1 (by rw [p2]; exact ((t2 τ).1 h).1)
  obtain ⟨c, hc⟩ := index_type_constructor fib (C.base 3 three_pos dvd_rfl).1.model (C'.base 3 three_pos dvd_rfl).1.model hW relation_monotone_zero_level fun x hx => by
    refine (f1 x).mono ?_
    rintro x' ⟨h1, h2⟩
    refine Set.mem_setOf.2 ((t2 (probability_x e x x')).2 ⟨(perm_cond_apply.2.1 x x').2 ⟨hx, h1⟩, fun f hf => ?_⟩)
    have b := fun τ b => ((t2 τ).1 b).2 f hf
    obtain ⟨k, P, a, -, rfl⟩ := t1 hf
    simp only [p1]
    exact h2 k P a b
  refine ⟨c, fun y hy => ?_⟩
  simpa only [p1] using hc _ (f2 y hy)

open IntermediateField in
theorem height_bound_transfer_abstract (fib : pushout_property) (field_special_element_in_closure : F.special_element_in_closure) (pd : matrix_entries_are_polynomials_of_degree_le) (lp : direct_sum_preserves_structure) (direct_sum_submodule_correspondence_instance : direct_sum_submodule_correspondence) (sp : step_2_commutator_property) (p_lifts_to_ring : all_decomposable) (C : D.galois_descent_data_approximation_admissibility) (C' : D'.galois_descent_data_approximation_admissibility)
    (lie : ∀ x, α * ad D.L ℚ x = ad D'.L ℚ (α *ᵥ x) * α)
    (exists_commute : ad D'.L ℝ z * map_to_real_x α = 0 ∧ D'.shift_deriv (D'.minimal_sub_object z) = ⊥) (mem : ∀ y ∈ D.X, map_to_real_x α *ᵥ y + z ∈ D'.X) :
    ∃ c : ℕ, ∀ y k η, C.monotone_predicate_le k y → C.bounded_growth_embeddings k y η → ∃ k', k ≤ k' ∧ finrank ℚ k' ≤ c * finrank ℚ k ∧
      C'.monotone_predicate_le k' (map_to_real_x α *ᵥ y + z) ∧ C'.bounded_growth_embeddings k' (map_to_real_x α *ᵥ y + z) (c * (η + 1)) := by
  obtain ⟨c, hc⟩ := section_agrees_on_neighborhood fib field_special_element_in_closure pd lp direct_sum_submodule_correspondence_instance sp p_lifts_to_ring C C' lie exists_commute mem
  have hζ := (C'.base 3 three_pos dvd_rfl).2
  have := adjoin.finiteDimensional hζ.isIntegral
  refine ⟨c * finrank ℚ ℚ⟮C'.ζ 3⟯, fun y k η ⟨hy, derive_transcendence_axioms_from_chain, _, _⟩ ⟨h0, s, s0, hs⟩ => ?_⟩
  have h1 := add_nonneg h0 zero_le_one
  obtain ⟨k', bound_iterated, k_leq_R_bound, card_le_two_pow_T, s', s1, block_matrix_assembly⟩ := hc y hy (ℚ⟮C'.ζ 3⟯ ⊔ k) η inferInstance h0 ⟨s, s0, fun i => ⟨le_sup_right (b := k) (hs i).1, (hs i).2⟩⟩
  have l : c ≤ c * finrank ℚ ℚ⟮C'.ζ 3⟯ := Nat.le_mul_of_pos_right c finrank_pos
  refine ⟨k', le_sup_right.trans bound_iterated, card_le_two_pow_T.trans ((Nat.mul_le_mul_left c (finrank_sup_le _ _)).trans_eq (mul_assoc _ _ _).symm),
    ⟨mem y hy, k_leq_R_bound, bound_iterated (le_sup_left (b := k) (mem_adjoin_simple_self _ _)), fun i j => ?_⟩,
      mul_nonneg (Nat.cast_nonneg _) h1, s', s1, fun i => ⟨(block_matrix_assembly i).1, (block_matrix_assembly i).2.1, fun σ => ((block_matrix_assembly i).2.2 σ).trans
        (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (Nat.cast_le.2 l) h1))⟩⟩
  rw [← mul_div_mul_left _ _ s1]
  exact div_mem (block_matrix_assembly i).1 (block_matrix_assembly j).1

theorem digit_weighted_with_piecewise_gamma (fib : pushout_property) (field_special_element_in_closure : F.special_element_in_closure) (pd : matrix_entries_are_polynomials_of_degree_le) (lp : direct_sum_preserves_structure) (direct_sum_submodule_correspondence_instance : direct_sum_submodule_correspondence) (sp : step_2_commutator_property) (p_lifts_to_ring : all_decomposable) : height_transfer_under_map :=
  fun _ _ C C' _ _ h => height_bound_transfer_abstract fib field_special_element_in_closure pd lp direct_sum_submodule_correspondence_instance sp p_lifts_to_ring C C' h.lie h.exists_commute h.mem

end almost_complex_lattice_automorphic.Top.height_pairing_transfer
