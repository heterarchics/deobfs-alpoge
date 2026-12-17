import Proofs.bounded_degree_implications
import Proofs.interpolation_degree_bounds
import Proofs.witt_ideal_algebraic_independence
set_option autoImplicit false

noncomputable section
namespace transcendence_main_conjectures.ideal_mem_independence.Y
open MvPolynomial IntermediateField Set GT
open special_subvariety_dynamical_conjectures (dual_algebraic_closure_Q)
open reduction_valuation_roth (witt_ideal)
open effective_complexity_bounds (monomial_product_eval_multilinear_expansion_and_weighted_bounds bounded_degree_ideal_with_card_condition ideal_generated_by_bounded_degree_elements_effective_complexity_bounds U U_lower_bound)
open transcendence_main_conjectures.Y (zero_set_of_polynomials)
open Fintype (card)
theorem span_power_is_aeval_image (y_module_result : transcendence_main_conjectures.Y.prop_optimal_tuple_existence) (eval_witness_bounded_height : transcendence_main_conjectures.Y.prop_field_generation_by_ratios) (lw : transcendence_main_conjectures.Y.filtration_structure_module_map_teichmuller_2) (sub : derivation_approximation_framework.height_transfer_through_algebraic_map_derivation_approximation_framework) (down : derivation_approximation_framework.height_property_simplified_transfer) (to_function : derivation_approximation_framework.height_property_existence_and_transfer_derivation_approximation_framework) (binomial_poly_def : effective_complexity_bounds.ranking_property) (arbitrary_element_extension : effective_complexity_bounds.effective_transfer_property) (sigma_tendsto_at_top : effective_complexity_bounds.height_reduction_statement)
    (h_effective_transcendence : effective_complexity_bounds.effective_transcendence_bounds) : transcendence_main_conjectures.Y.prop_rational_vanishing_polynomial := by
  intro monomial_weight wp
  obtain ⟨C₁, b₁, h₁⟩ := y_module_result monomial_weight wp
  obtain ⟨C₂, b₂, h₂⟩ := eval_witness_bounded_height monomial_weight
  obtain ⟨C₃, b₃, h₃⟩ := lw
  obtain ⟨G₀, G₂, h_comp_bound_2, hg⟩ := word_map_in_power transcendence_main_conjectures.valuation_approximation_interpolation.W.U_bound_by b₁ b₂ b₃
  refine ⟨fun s => U 71 (h_comp_bound_2 s), fun s => (hg s).2.2.2, fun s K ι _ _ _ _ _ N T η cd hT joint_filter dom => ?_⟩
  obtain ⟨n, hn, ξ, m, gen, W, le, trivial_type_class, gt⟩ := h₁ s K ι N T η cd hT joint_filter dom
  obtain ⟨e0, e2, bounded_rational_projection_with_lifting_main_implication_chains, -⟩ := hg s
  beta_reduce
  generalize G₀ s = g₀ at e0 e2
  generalize G₂ s = g₂ at e2 bounded_rational_projection_with_lifting_main_implication_chains
  generalize h_comp_bound_2 s = g₄ at bounded_rational_projection_with_lifting_main_implication_chains
  have l1 := U_lower_bound 25 g₀
  have q_times_H1_times_exp_le_H1_pi := U_lower_bound 1 (C₂ (U 25 g₀) + U 25 g₀)
  have H1_pi_plus_terms_le_exp_T := U_lower_bound 35 g₂
  have cp_log_q_times_H1_pi_le_q_times := U_lower_bound 71 g₄
  have degree_param : card (ι ⊕ Fin n × Fin N) ≤ s + C₁ s * s := by
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    have := Nat.mul_le_mul hn (show N ≤ s by omega)
    omega
  have c0 : card Empty = 0 := Fintype.card_empty
  have h_homogeneous_dynamics := Fintype.card_fin (card (ι ⊕ Fin n × Fin N) + 1)
  have c1 := Fintype.card_sum (α := ι ⊕ Fin n × Fin N) (β := Fin (card (ι ⊕ Fin n × Fin N) + 1))
  obtain ⟨I, equiv_via_e6⟩ : ∃ I : Ideal (MvPolynomial (ι ⊕ Fin n × Fin N) dual_algebraic_closure_Q),
    I = Ideal.span (rename Sum.inl '' {A ∈ witt_ideal dual_algebraic_closure_Q η | monomial_product_eval_multilinear_expansion_and_weighted_bounds s A} ∪ ⋃ i, rename (Sum.map id fun l => (i, l)) '' T) := ⟨_, rfl⟩
  have hI : ideal_generated_by_bounded_degree_elements_effective_complexity_bounds g₀ I := effective_complexity_bounds.ideal_generated_by_bounded_degree_elements_effective_complexity_bounds.of_fintype_sum equiv_via_e6 (by
    rintro _ (⟨A, a, rfl⟩ | h)
    · exact (a.2.mono (by omega)).multi_poly_index_map (by omega) Sum.inl_injective
    · obtain ⟨i, A, a, rfl⟩ := mem_iUnion.1 h
      exact ((hT A a).mono (by omega)).multi_poly_index_map (by omega) (Sum.map_injective.2 ⟨Function.injective_id, fun _ _ e => congrArg Prod.snd e⟩))
  have ev : ∀ (M : Type) [Field M] [Algebra dual_algebraic_closure_Q M] (κ : ι → M) (x : Fin n × Fin N → M) i (A : MvPolynomial (ι ⊕ Fin N) dual_algebraic_closure_Q),
      aeval (Sum.elim κ x) (rename (Sum.map id fun l => (i, l)) A) = aeval (Sum.elim κ fun l => x (i, l)) A := fun M _ _ κ x i A => by
    rw [aeval_rename, Sum.elim_comp_map]
    rfl
  have large_exponent_constant : ∀ (M : Type) [Field M] [Algebra dual_algebraic_closure_Q M] (κ : ι → M) (x : Fin n × Fin N → M), witt_ideal dual_algebraic_closure_Q η ≤ witt_ideal dual_algebraic_closure_Q κ → (∀ i, (fun l => x (i, l)) ∈ zero_set_of_polynomials T κ) →
      I ≤ witt_ideal dual_algebraic_closure_Q (Sum.elim κ x) := fun M _ _ κ x u v => equiv_via_e6.le.trans (Ideal.span_le.2 (by
    rintro _ (⟨A, a, rfl⟩ | h)
    · exact (aeval_rename _ _ A).trans (u a.1)
    · obtain ⟨i, A, a, rfl⟩ := mem_iUnion.1 h
      exact (ev M κ x i A).trans (v i A a)))
  have mp := vanishing_ideal_minimal_prime_membership sigma_tendsto_at_top (large_exponent_constant K η ξ le_rfl m) (fun A a => joint_filter.2.le (J := I.comap (rename Sum.inl : _ →ₐ[dual_algebraic_closure_Q] _)) (fun A a p => equiv_via_e6.ge (Ideal.subset_span (.inl ⟨A, ⟨a, p⟩, rfl⟩))) a)
    fun x h => gen x fun i A a => (ev K η x i A).symm.trans (h (equiv_via_e6.ge (Ideal.subset_span (.inr (mem_iUnion.2 ⟨i, A, a, rfl⟩)))))
  obtain ⟨K₀, _, _, z, i, u, pair_to_vector_embedding, top, u0⟩ := eval_state_grade _ le trivial_type_class
  rw [← pair_to_vector_embedding] at mp
  obtain ⟨L, _, _, _, _, j, independent_2, val_polynomial_sup⟩ := up K to_function (K := K₀) (by
    have := fg_adjoin_of_finite (F := dual_algebraic_closure_Q) (finite_range z)
    rwa [top] at this)
  have ids := (h_effective_transcendence K (ι ⊕ Fin n × Fin N) Empty g₀ (by omega)).2.1 I hI _ mp
  have e := Fintype.equivFin (ι ⊕ Fin n × Fin N)
  have inverse_and_lift_in_subring := derivation_approximation_framework.transcendence_basis_module_bounds.transfer_to_adjoin (F := K) sub (j.comp i) gt
  obtain ⟨a, ha, a0, hW⟩ := h₂ (U 25 g₀) K Empty _ (rename (Sum.inr ∘ e) '' {A ∈ witt_ideal dual_algebraic_closure_Q z | monomial_product_eval_multilinear_expansion_and_weighted_bounds (U 25 g₀) A}) Empty.elim (by omega)
    (by
      rintro _ ⟨A, a, rfl⟩
      exact a.2.multi_poly_index_map (by omega) (Sum.inr_injective.comp e.injective)) L (j ∘ (z ∘ e.symm))
    (fun P => (val_polynomial_sup _ _ P).trans (forall_congr' fun x => imp_congr_left ⟨fun h => by
      rintro _ ⟨A, a, rfl⟩
      have := transcendence_degree_comap_rename h e
      rw [Function.comp_assoc, e.symm_comp_self] at this
      exact (aeval_rename _ _ A).trans (this a.1), fun h => by
      have := transcendence_degree_comap_rename (ids.le (J := witt_ideal dual_algebraic_closure_Q (x ∘ e)) fun A a p => (aeval_rename (Sum.inr ∘ e) (Sum.elim Empty.elim x) A).symm.trans (h _ ⟨A, ⟨a, p⟩, rfl⟩)) e.symm
      rwa [Function.comp_assoc x, e.self_comp_symm] at this⟩)) (adjoin K (range (j.comp i)))
    (by
      rw [range_comp j, e.symm.surjective.range_comp, ← derivation_approximation_framework.derivation_determinant_coefficient_transfer.adjoin_image_composition, top]
      exact adjoin.mono _ _ _ (range_subset_iff.2 fun a => ⟨i a, mem_top, rfl⟩)) inverse_and_lift_in_subring
  choose b hb matrix_dim using fun o => lift (g := g₂) ((ha o).1.trans (by omega)) fun α => by
    obtain ⟨P, p, r, a', r'⟩ := (ha o).2 α
    obtain ⟨c, v, e⟩ := complex_e_root binomial_poly_def (g := C₂ (U 25 g₀) + U 25 g₀) (by omega) (p.mono (by omega)) r r'
    exact ⟨c, v.mono e2, e⟩
  have idempotent_commutes_with_a : ∀ o, aeval (j ∘ (z ∘ e.symm)) (a o) = j (aeval z (rename e.symm (b o))) := fun o => by rw [← matrix_dim, eval_comp_ring_hom, aeval_rename]
  have hb' : ∀ o, monomial_product_eval_multilinear_expansion_and_weighted_bounds g₂ (rename e.symm (b o)) := fun o => (hb o).multi_poly_index_map (by omega) e.symm.injective
  have index_three : aeval z (rename e.symm (b none)) ≠ 0 := fun h => a0 (by rw [idempotent_commutes_with_a, h, map_zero])
  obtain ⟨w, hw, hW'⟩ : ∃ w : Fin (card (ι ⊕ Fin n × Fin N) + 1) → K₀, (∀ l, aeval z (rename e.symm (b none)) * w l = aeval z (rename e.symm (b (some l)))) ∧
      adjoin K (range (j.comp i)) = adjoin K (range (j ∘ w)) :=
    ⟨fun l => aeval z (rename e.symm (b (some l))) / aeval z (rename e.symm (b none)), fun l => mul_div_cancel₀ _ index_three,
      hW.trans (congrArg (fun v => adjoin K (range v)) (funext fun l => by rw [idempotent_commutes_with_a, idempotent_commutes_with_a, Function.comp_apply, map_div₀]))⟩
  rw [hW'] at inverse_and_lift_in_subring
  obtain ⟨prod_X_over_list, kronecker_delta_index⟩ := lift_2 down j independent_2 w inverse_and_lift_in_subring u0 (hW'.le (subset_adjoin _ _ ⟨u, rfl⟩))
  obtain ⟨Q, q0, hQ, theta_term_vanishing_ideal_cone_geometry⟩ := h₃ (U 35 g₂) K₀ _ w ((h_effective_transcendence K₀ _ _ g₂ (by omega)).1 z w ⟨by omega, ids.mono (by omega)⟩ fun l => ⟨_, _, hb' _, hb' _, index_three, hw l⟩) prod_X_over_list kronecker_delta_index
  obtain ⟨P, p0, hP, pair_zmod_lift⟩ := fin arbitrary_element_extension h_effective_transcendence (g := g₄) (by omega) (by omega) (hI.mono (by omega)) mp (fun o => (hb' o).mono (by omega)) index_three hw q0 (hQ.mono (by omega))
    (bounded_ackermann_dependence_framework.galois_stability_and_eigenvalue_rigidity (U 35 g₂)) (fun o α => (((hb' o).2 α).mono H1_pi_plus_terms_le_exp_T).mem_2) theta_term_vanishing_ideal_cone_geometry
  refine ⟨n, by omega, P, hP, ⟨ξ, m, fun h => p0 (pair_to_vector_embedding.ge h)⟩, fun κ x c v => pair_zmod_lift _ (fun o => SubfieldClass.ratCast_mem _ _) ?_⟩
  have := large_exponent_constant dual_algebraic_closure_Q (fun i => (κ i : dual_algebraic_closure_Q)) (fun i => (x i : dual_algebraic_closure_Q)) c v
  convert this using 2
  ext o
  cases o <;> rfl
end transcendence_main_conjectures.ideal_mem_independence.Y
