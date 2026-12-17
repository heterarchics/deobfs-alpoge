module

public import Proofs.le_act_box_mod_quotient
public import Proofs.tower_transform_y_functional
public import Proofs.finset_sum_pairing_identities
public import Proofs.independence_factorization
public import Proofs.independence_norm_bounds
public import Proofs.box_reindex_surjection
public import Proofs.uniform_independence_norm
public import Proofs.product_metric_decomp
public import Proofs.row_update_equidistribution
public import Proofs.zmod_lift_independence
public import Proofs.coboundary_entropy

@[expose] public section

open scoped NNReal

noncomputable section

namespace spectral_character_approximation.canonical_submodule_pair.main_equidistribution_and_entropy_bounds.product_span_distance_approximation

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.canonical_submodule_pair spectral_character_approximation.canonical_submodule_pair.box_surjectivity_constructions spectral_character_approximation.box_zmod_reindexing

theorem product_distance_triangle {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {ι : Type} (s : Finset ι) (u u' : ι → w.A.M.F) :
    dist (span_of_finset_pairwise s u) (span_of_finset_pairwise s u') ≤ ∑ i ∈ s, dist (u i) (u' i) := by
  unfold span_of_finset_pairwise
  rw [← Finset.sum_map_toList]
  induction s.toList with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (op_lipschitz _ _ _ _).trans (add_le_add le_rfl ih)

theorem product_decomposition_product_span_distance_approximation {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {Pl h_pl_type : Type} [Fintype Pl] [Fintype h_pl_type] {K : Set w.A.M.F}
    (hK : convex_hull_like_set K) (x : Pl → w.A.M.F) (y : h_pl_type → w.A.M.F) (hx : ∀ π, x π ∈ K) (hy : ∀ i, y i ∈ K) :
    span_of_finset_pairwise Finset.univ (Sum.elim x y) = span_of_finset_pairwise Finset.univ x ⊞₂ span_of_finset_pairwise Finset.univ y := by
  have hxK : span_of_finset_pairwise Finset.univ x ∈ K := additive_combinatorics_sieve.cone_sum_in_cone hK _ fun π _ => hx π
  have y_hyp : span_of_finset_pairwise Finset.univ y ∈ K := additive_combinatorics_sieve.cone_sum_in_cone hK _ fun i _ => hy i
  have h2 := fin_two_sum_eq_pair_add ![span_of_finset_pairwise Finset.univ x, span_of_finset_pairwise Finset.univ y]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at h2
  rw [← h2]
  refine hK.sum_equality_from_pairing (fun β _ => ?_) (fun k _ => ?_) fun z hz => ?_
  · rcases β with π | i
    · exact hx π
    · exact hy i
  · fin_cases k
    · exact hxK
    · exact y_hyp
  · rw [Fintype.sum_sum_type, Fin.sum_univ_two]
    simp only [Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    rw [convex_finset_sum_and_digit_independence.pairing_with_sum hK hz fun π _ => hx π, convex_finset_sum_and_digit_independence.pairing_with_sum hK hz fun i _ => hy i]

def elim_extension {σ Pl h_pl_type : Type} (e : root_continuity_and_factorization Pl h_pl_type σ) : Pl ⊕ h_pl_type → σ :=
  Sum.elim (fun π => e.up π) (fun i => e (Sum.inr i))

theorem product_approximation_bound_product_span_distance_approximation {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {σ Pl h_pl_type : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]
    [Fintype h_pl_type] {e : root_continuity_and_factorization Pl h_pl_type σ} {Q : σ → ℕ} [∀ α, NeZero (Q α)] {a : ℕ} [∀ α, NeZero (e.rescale_modulus a Q α)]
    (h_log_deriv : e.parameter_constraints_modular_lift_approximations a Q) (J' : ∀ α, approximation_data_field_sieve_construction w (ZMod (e.rescale_modulus a Q α))) (h_approx_cond_12 : ∀ π, approximation_data_field_sieve_construction w (ZMod (Q (e.lo π))))
    {e₁ : ℝ} (he₁ : 0 ≤ e₁)
    (h : ∀ X : product_finite_type → Box (e.rescale_modulus a Q), uniform_random_variable X → ∀ π,
      dist (((J' (e.up π)).Y (fun o => X o (e.up π)) ⊞₂ (h_approx_cond_12 π).Y (fun o => lifted_coordinate_map e a π (X o))) ⊞₂
          kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o => X o (e.up π)))
        (((J' (e.up π)).Y (fun o => X o (e.up π)) ⊞₂ (J' (e.lo π)).Y (fun o => X o (e.lo π))) ⊞₂
          kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o => X o (e.up π))) ≤ e₁) :
    corner_distance_structure (perturbed_element_construction 1 e.zero_at_special_indices (encoding_sum_construction e h_log_deriv J' h_approx_cond_12)) (perturbed_element_construction 1 e.zero_at_special_indices (approximation_data_field_sieve_construction.iInf_mem_x J')) (Fintype.card Pl * e₁) := by
  classical
  intro X hX
  have hU := (indep_pi_iff (E := fun α o => X o α)).mp hX
  have h_analytic_at_2 : ∀ α, uniform_random_variable fun o => X o α := hU.1
  have hG : uniform_random_variable fun o => box_to_family e (e.rescale_modulus a Q) (X o) := independent_family_measure.indep_equiv_map hX (box_equiv_family e (e.rescale_modulus a Q))
  have hB := (indep_pi_iff (E := fun β o => box_to_family e (e.rescale_modulus a Q) (X o) β)).mp hG
  set Z : ∀ β, product_finite_type → partition_block e (e.rescale_modulus a Q) β := fun β o => box_to_family e (e.rescale_modulus a Q) (X o) β with z_def_4
  have h_depends_on_7 : mutually_independent Z := hB.2
  have h_stabilizer_40 : ∀ π, measurable_wrt (fun o => X o (e.up π)) (Z (.inl π)) := fun π ω ω' hω =>
    congrFun hω (Sum.inl ((), 0))
  have h_measurable_wrt_5 : ∀ π, measurable_wrt (fun o => X o (e.lo π)) (Z (.inl π)) := fun π ω ω' hω =>
    congrFun hω (Sum.inl ((), 1))
  have h_measurable_lifted : ∀ π, measurable_wrt (fun o => lifted_coordinate_map e a π (X o)) (Z (.inl π)) := fun π ω ω' hω => by
    have h1 : X ω (e.up π) = X ω' (e.up π) := h_stabilizer_40 π ω ω' hω
    have h2 : X ω (e.lo π) = X ω' (e.lo π) := h_measurable_wrt_5 π ω ω' hω
    simp only [lifted_coordinate_map, root_continuity_and_factorization.lifted_coordinate, h1, h2]
  have fId : ∀ i, measurable_wrt (fun o => X o (e (Sum.inr i))) (Z (.inr i)) := fun i ω ω' hω => hω
  set u : σ → w.A.M.F := fun α => (J' α).Y fun o => X o α with hu_def
  set interleaved_element_construction : Pl → w.A.M.F := fun π => (h_approx_cond_12 π).Y fun o => lifted_coordinate_map e a π (X o) with h_interleaved_def
  have stabilizer_fixed_point_3 : ∀ α, stabilizer_of_coloring (fun o => X o α) (u α) := fun α => (J' α).fix _ (h_analytic_at_2 α)
  have hum : ∀ α, (u α).step_mean = 0 := fun α => (J' α).mean _ (h_analytic_at_2 α)
  have h_proper_analytic_44 : ∀ π, uniform_random_variable fun o => lifted_coordinate_map e a π (X o) := fun π =>
    composition_preserves_property_predicate_height_bounds (lifted_coordinate_surjective e h_log_deriv π) X hX
  have h_destruct_3 : ∀ π, stabilizer_of_coloring (fun o => lifted_coordinate_map e a π (X o)) (interleaved_element_construction π) := fun π => (h_approx_cond_12 π).fix _ (h_proper_analytic_44 π)
  set fr : Pl ⊕ h_pl_type → w.A.M.F := Sum.elim (fun π => u (e.up π) ⊞₂ interleaved_element_construction π) (fun i => u (e (Sum.inr i)))
    with span_distance_rewrite
  set pr : Pl ⊕ h_pl_type → w.A.M.F := Sum.elim (fun π => u (e.up π) ⊞₂ u (e.lo π)) (fun i => u (e (Sum.inr i)))
    with with_context
  have hfr : ∀ β, (fr β).step_mean = 0 ∧ stabilizer_of_coloring (Z β) (fr β) := by
    rintro (π | i)
    · exact ⟨(add (preimage_2 (proj (e.up π)) (box_projection_surjective_box_surjectivity_constructions _) (J' (e.up π)))
          (preimage_2 (lifted_coordinate_map e a π) (lifted_coordinate_surjective e h_log_deriv π) (h_approx_cond_12 π))).mean X hX,
        (fixed_set_of_cocycle_nonempty_closed _).1.box _ ((stabilizer_fixed_point_3 _).mono (h_stabilizer_40 π)) _ ((h_destruct_3 π).mono (h_measurable_lifted π))⟩
    · exact ⟨hum _, (stabilizer_fixed_point_3 _).mono (fId i)⟩
  have hpr : ∀ β, (pr β).step_mean = 0 ∧ stabilizer_of_coloring (Z β) (pr β) := by
    rintro (π | i)
    · exact ⟨(add (preimage_2 (proj (e.up π)) (box_projection_surjective_box_surjectivity_constructions _) (J' (e.up π)))
          (preimage_2 (proj (e.lo π)) (box_projection_surjective_box_surjectivity_constructions _) (J' (e.lo π)))).mean X hX,
        (fixed_set_of_cocycle_nonempty_closed _).1.box _ ((stabilizer_fixed_point_3 _).mono (h_stabilizer_40 π)) _ ((stabilizer_fixed_point_3 _).mono (h_measurable_wrt_5 π))⟩
    · exact ⟨hum _, (stabilizer_fixed_point_3 _).mono (fId i)⟩
  have h_not_is_lo : ∀ π, ¬ e.is_lo (e.up π) := by
    rintro π ⟨π', hπ'⟩
    simp [root_continuity_and_factorization.lo, root_continuity_and_factorization.up] at hπ'
  have h_not_lo : ∀ i, ¬ e.is_lo (e (Sum.inr i)) := by
    rintro i ⟨π', hπ'⟩
    simp [root_continuity_and_factorization.lo] at hπ'
  have h_covering_condition : ∀ π, e.is_lo (e.lo π) := fun π => ⟨π, rfl⟩
  set V : ∀ β, product_finite_type → ZMod (e.rescale_modulus a Q (elim_extension e β)) := fun β o => X o (elim_extension e β) with h_eval_2
  have loc_instance_2 : ∀ β, Loc (V β) := fun β => hU.2.1 (elim_extension e β)
  have trans_basis_struct : ∀ β, measurable_wrt (V β) (Z β) := by
    rintro (π | i)
    · exact h_stabilizer_40 π
    · exact fId i
  have h_field_cond_2 : mutually_independent V := mutually_independent.equidistribution_transfer_additive_combinatorics_sieve h_depends_on_7 trans_basis_struct
  set normalized_ratio_power : Pl ⊕ h_pl_type → w.A.M.F := fun β => kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (V β) with h_norm_ratio_power
  have h_normalized_ratio : ∀ β, (normalized_ratio_power β).step_mean = 0 ∧ stabilizer_of_coloring (Z β) (normalized_ratio_power β) := fun β =>
    ⟨localized_coboundary_vanishes w.A.toadmissible_structure_entropy_decomposition_determinant (loc_instance_2 β), (W_Z_satisfies_predicate (loc_instance_2 β)).mono (trans_basis_struct β)⟩
  have spectrum_map_composition_2 : kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o => e.zero_at_special_indices (X o)) = kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o β => V β o) := by
    refine row_update_energy_increment.equidistribution_implies_equal_expectation (fun ω ω' hω => ?_) (fun ω ω' hω => ?_)
    · funext α
      obtain ⟨x, rfl⟩ := e.surjective α
      rcases x with ⟨π, k⟩ | i
      · obtain rfl | rfl : k = 0 ∨ k = 1 := by fin_cases k <;> simp
        · show e.zero_at_special_indices (X ω) (e.up π) = e.zero_at_special_indices (X ω') (e.up π)
          simp only [root_continuity_and_factorization.zero_at_special_indices, if_neg (h_not_is_lo π)]
          exact congrFun hω (Sum.inl π)
        · show e.zero_at_special_indices (X ω) (e.lo π) = e.zero_at_special_indices (X ω') (e.lo π)
          simp only [root_continuity_and_factorization.zero_at_special_indices, if_pos (h_covering_condition π)]
      · show e.zero_at_special_indices (X ω) (e (Sum.inr i)) = e.zero_at_special_indices (X ω') (e (Sum.inr i))
        simp only [root_continuity_and_factorization.zero_at_special_indices, if_neg (h_not_lo i)]
        exact congrFun hω (Sum.inr i)
    · funext β
      rcases β with π | i
      · show X ω (e.up π) = X ω' (e.up π)
        have h1 := congrFun hω (e.up π)
        simp only [root_continuity_and_factorization.zero_at_special_indices, if_neg (h_not_is_lo π)] at h1
        exact h1
      · show X ω (e (Sum.inr i)) = X ω' (e (Sum.inr i))
        have h1 := congrFun hω (e (Sum.inr i))
        simp only [root_continuity_and_factorization.zero_at_special_indices, if_neg (h_not_lo i)] at h1
        exact h1
  have zmod_two_2 : kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o β => V β o) = span_of_finset_pairwise Finset.univ normalized_ratio_power := (product_of_local_spaces w.A h_field_cond_2 loc_instance_2).symm
  have hframe : (encoding_sum_construction e h_log_deriv J' h_approx_cond_12).Y X = span_of_finset_pairwise Finset.univ fr := by
    obtain ⟨K, hK, hmem, -⟩ := exists_normed_set_containing_family h_depends_on_7 (x := fr) fun β => ⟨zero_norm_implies_special_property (hfr β).1, (hfr β).2⟩
    rw [span_distance_rewrite, product_decomposition_product_span_distance_approximation hK (fun π => u (e.up π) ⊞₂ interleaved_element_construction π) (fun i => u (e (Sum.inr i)))
      (fun π => hmem (.inl π)) (fun i => hmem (.inr i))]
    show (finite_sum_fold _).Y X ⊞₂ (finite_sum_fold _).Y X = _
    rw [product_family_eval_eq_sum, product_family_eval_eq_sum]
    rfl
  have H_product_rule : (approximation_data_field_sieve_construction.iInf_mem_x J').Y X = span_of_finset_pairwise Finset.univ pr := by
    obtain ⟨K, hK, hmem, -⟩ := exists_normed_set_containing_family hU.2 (x := u) fun α => ⟨zero_norm_implies_special_property (hum α), stabilizer_fixed_point_3 α⟩
    show span_of_finset_pairwise Finset.univ u = _
    refine hK.sum_equality_from_pairing (fun α _ => hmem α) ?_ fun z hz => ?_
    · rintro (π | i) _
      · show u (e.up π) ⊞₂ u (e.lo π) ∈ K
        exact hK.box _ (hmem _) _ (hmem _)
      · exact hmem _
    · rw [← Equiv.sum_comp e, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type]
      refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun π _ => ?_) (Finset.sum_congr rfl fun i _ => rfl)
      rw [Fin.sum_univ_two]
      exact (hK.add _ (hmem _) _ (hmem _) _ hz).symm
  have r1 := (block_2 h_depends_on_7 hfr h_normalized_ratio).1
  have r2 := (block_2 h_depends_on_7 hpr h_normalized_ratio).1
  show dist ((encoding_sum_construction e h_log_deriv J' h_approx_cond_12).Y X ⊞₂ (1 : ℝ≥0) • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o => e.zero_at_special_indices (X o)))
      ((approximation_data_field_sieve_construction.iInf_mem_x J').Y X ⊞₂ (1 : ℝ≥0) • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o => e.zero_at_special_indices (X o))) ≤ _
  rw [one_smul, spectrum_map_composition_2, zmod_two_2, hframe, H_product_rule, r1, r2]
  refine (product_distance_triangle _ _ _).trans ?_
  rw [Fintype.sum_sum_type]
  calc _ ≤ ∑ h_perm : Pl, e₁ + ∑ _i : h_pl_type, (0 : ℝ) :=
        add_le_add (Finset.sum_le_sum fun π _ => h X hX π)
          (Finset.sum_le_sum fun i _ => (dist_self _).le)
    _ = Fintype.card Pl * e₁ := by simp [Finset.sum_const, Finset.card_univ]

end spectral_character_approximation.canonical_submodule_pair.main_equidistribution_and_entropy_bounds.product_span_distance_approximation
