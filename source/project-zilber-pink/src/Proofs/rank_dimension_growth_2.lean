import Proofs.rank_dimension_growth
set_option autoImplicit false

namespace approximation_growth_bounds.X
open matrix_quadratic_form_bounds
variable {g : ℕ} {𝓕 : Set (triplet_structure g → ℂ)} {Γ : Subgroup (multiplicative_submultiplicative g)}

theorem bdd_above_of_rank_function (h : structural_properties 𝓕 Γ) (W : Set (triplet_structure g)) : BddAbove (irreducible_chain_indices 𝓕 W) :=
  h.2.2.1.bddAbove.mono (by
    rintro _ ⟨c, c1, c2⟩
    refine ⟨c, c1, fun i => ⟨(c2 i).1, ?_⟩⟩
    obtain ⟨T, -, e⟩ := (c2 i).1.1
    rw [e]; exact Set.sep_subset _ _)

theorem dim_monotone (h : structural_properties 𝓕 Γ) (W W' : Set (triplet_structure g)) (s : W ⊆ W') : dim 𝓕 W ≤ dim 𝓕 W' :=
  csSup_le_csSup' (bdd_above_of_rank_function h W') fun _ ⟨c, c1, c2⟩ => ⟨c, c1, fun i => ⟨(c2 i).1, (c2 i).2.trans s⟩⟩

theorem strict_subset_increases_dim (h : structural_properties 𝓕 Γ) (W W' : Set (triplet_structure g)) (hW : is_irreducible_component_irreducible_component_dimension_3 𝓕 W) (hW' : is_irreducible_component_irreducible_component_dimension_3 𝓕 W') (s : W ⊂ W') :
    dim 𝓕 W < dim 𝓕 W' := by
  obtain ⟨c, c1, c2⟩ : dim 𝓕 W ∈ irreducible_chain_indices 𝓕 W := Nat.sSup_mem
    ⟨0, fun _ => W, Subsingleton.strictMono (α := Fin 1) _, fun _ => ⟨hW, subset_rfl⟩⟩ (bdd_above_of_rank_function h W)
  refine le_csSup (bdd_above_of_rank_function h W') ⟨Fin.snoc c W', Fin.strictMono_iff_lt_succ.2 fun i => ?_, fun i => ?_⟩
  · induction i using Fin.lastCases with
    | last => rw [Fin.succ_last, Fin.snoc_castSucc, Fin.snoc_last]; exact (c2 _).2.trans_ssubset s
    | cast i => rw [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]; exact c1 Fin.castSucc_lt_succ
  · induction i using Fin.lastCases with
    | last => rw [Fin.snoc_last]; exact ⟨hW', subset_rfl⟩
    | cast i => rw [Fin.snoc_castSucc]; exact ⟨(c2 i).1, (c2 i).2.trans s.subset⟩

theorem rank_bound_by_dim_difference_rank_dimension_growth {W T : Set (triplet_structure g)} (hT : schneider_transcendence_height Γ T) (h_witness_103 : W ⊆ T) :
    codimension_irreducible_component_dimension_3 𝓕 Γ W ≤ (dim 𝓕 T : ℤ) - dim 𝓕 W := by
  unfold codimension_irreducible_component_dimension_3
  have h : sInf {n | ∃ S, schneider_transcendence_height Γ S ∧ W ⊆ S ∧ dim 𝓕 S = n} ≤ dim 𝓕 T :=
    Nat.sInf_le ⟨T, hT, h_witness_103, rfl⟩
  omega

theorem exists_minimal_complement_realizing_rank
    (hmono : ∀ W W', W ⊆ W' → dim 𝓕 W ≤ dim 𝓕 W')
    (h_cover_4 : ∀ W, is_irreducible_component_irreducible_component_dimension_3 𝓕 W → ∃ S, IsLeast {S | schneider_transcendence_height Γ S ∧ W ⊆ S} S) {W : Set (triplet_structure g)}
    (hW : is_irreducible_component_irreducible_component_dimension_3 𝓕 W) :
    ∃ T, schneider_transcendence_height Γ T ∧ W ⊆ T ∧ (∀ T', schneider_transcendence_height Γ T' → W ⊆ T' → T ⊆ T') ∧
      codimension_irreducible_component_dimension_3 𝓕 Γ W = (dim 𝓕 T : ℤ) - dim 𝓕 W := by
  obtain ⟨T, ⟨hT, h_witness_103⟩, diag_conjugator_low_eigenvalue⟩ := h_cover_4 W hW
  refine ⟨T, hT, h_witness_103, fun T' h₁ h₂ => diag_conjugator_low_eigenvalue ⟨h₁, h₂⟩, ?_⟩
  unfold codimension_irreducible_component_dimension_3
  have kernel_nonzero : ({n | ∃ S, schneider_transcendence_height Γ S ∧ W ⊆ S ∧ dim 𝓕 S = n} : Set ℕ).Nonempty :=
    ⟨_, T, hT, h_witness_103, rfl⟩
  obtain ⟨S, hS, h_tau_3, hSn⟩ := Nat.sInf_mem kernel_nonzero
  have h₁ : sInf {n | ∃ S, schneider_transcendence_height Γ S ∧ W ⊆ S ∧ dim 𝓕 S = n} ≤ dim 𝓕 T :=
    Nat.sInf_le ⟨T, hT, h_witness_103, rfl⟩
  have h₂ : dim 𝓕 T ≤ dim 𝓕 S := hmono _ _ (diag_conjugator_low_eigenvalue ⟨hS, h_tau_3⟩)
  have h₃ : sInf {n | ∃ S, schneider_transcendence_height Γ S ∧ W ⊆ S ∧ dim 𝓕 S = n} = dim 𝓕 T := by omega
  rw [h₃]

theorem diophantine_union (h : structural_properties 𝓕 Γ) {S V : Set (triplet_structure g)} (hS : schneider_transcendence_height Γ S) (h_moment_condition : V ⊆ S) :
    ∀ W, defect_condition 𝓕 Γ S V W → ∃ Q, (is_maximal_irreducible_in 𝓕 Γ V Q ∧ defect_condition 𝓕 Γ S V Q) ∧ W ⊆ Q := by
  have hmono := dim_monotone h
  have hlt := strict_subset_increases_dim h
  rintro W ⟨T, hT, -, h_witness_100, hdim⟩
  have hW : is_irreducible_component_irreducible_component_dimension_3 𝓕 W := h_witness_100.prop.1
  have hWV : W ⊆ V := fun x hx => (h_witness_100.prop.2 hx).1
  have h_witness_103 : W ⊆ T := fun x hx => (h_witness_100.prop.2 hx).2
  have h_inner_sum_lt_dim : codimension_irreducible_component_dimension_3 𝓕 Γ W < (dim 𝓕 S : ℤ) - dim 𝓕 V := by
    have := rank_bound_by_dim_difference_rank_dimension_growth (𝓕 := 𝓕) hT h_witness_103
    omega
  set D : Set ℕ := {d | ∃ W', is_irreducible_component_irreducible_component_dimension_3 𝓕 W' ∧ W ⊆ W' ∧ W' ⊆ V ∧
    codimension_irreducible_component_dimension_3 𝓕 Γ W' ≤ codimension_irreducible_component_dimension_3 𝓕 Γ W ∧ dim 𝓕 W' = d}
  have h_d_nonempty : D.Nonempty := ⟨_, W, hW, subset_rfl, hWV, le_rfl, rfl⟩
  have h_bdd_above : BddAbove D := ⟨dim 𝓕 V, by
    rintro _ ⟨W', -, -, h_witness_31, -, rfl⟩
    exact hmono _ _ h_witness_31⟩
  obtain ⟨U, hU, hWU, hUV, h_ssup_mem, hdU⟩ := Nat.sSup_mem h_d_nonempty h_bdd_above
  have h_alg_independent_2 : is_maximal_irreducible_in 𝓕 Γ V U := by
    refine ⟨hU, hUV, fun U' hU' hUU' h_covering => ?_⟩
    by_contra hcon
    rw [not_lt] at hcon
    have hmem : dim 𝓕 U' ∈ D := ⟨U', hU', hWU.trans hUU'.subset, h_covering, hcon.trans h_ssup_mem, rfl⟩
    have h₁ := le_csSup h_bdd_above hmem
    have h₂ := hlt _ _ hU hU' hUU'
    omega
  obtain ⟨T', hT', hUT', h_cover_4, minimal_complement_rank⟩ := exists_minimal_complement_realizing_rank hmono h.2.2.2 hU
  refine ⟨U, ⟨h_alg_independent_2, T', hT', h_cover_4 S hS (hUV.trans h_moment_condition),
    ⟨⟨hU, Set.subset_inter hUV hUT'⟩, ?_⟩, ?_⟩, hWU⟩
  · rintro Y ⟨hY, h_witness_70⟩ hUY
    by_contra hermitian_diag_result
    have hss : U ⊂ Y := ⟨hUY, hermitian_diag_result⟩
    have h₁ := h_alg_independent_2.2.2 Y hY hss (h_witness_70.trans Set.inter_subset_left)
    have h₂ := rank_bound_by_dim_difference_rank_dimension_growth (𝓕 := 𝓕) hT'
      (h_witness_70.trans Set.inter_subset_right)
    have h₃ := hlt _ _ hU hY hss
    omega
  · omega

theorem rank_condition_implies_growth_condition {M κ : ℕ} {C : ℕ → ℕ → ℕ}
    (hs : ∀ Γ : Subgroup (multiplicative_submultiplicative g), (∀ γ : multiplicative_submultiplicative g, approx_mod_integer M γ.1 1 → γ ∈ Γ) → structural_properties (eval_family_on_support Γ) Γ) (h : height_bounded_by g M C κ) :
    uniform_bound_property_rank_dimension_growth g M C κ := fun Γ hΓ S V hS hV h_moment_condition δ D e K he hK hc => by
  obtain ⟨f1, f2, l_fixes_vector_c⟩ := (h Γ hΓ V hV).2 δ D e K he hK hc
  exact ⟨{Q | is_maximal_irreducible_in (eval_family_on_support Γ) Γ V Q ∧ defect_condition (eval_family_on_support Γ) Γ S V Q}, f1.subset fun _ a => a.1,
    le_trans (Nat.cast_le.2 (Set.ncard_le_ncard (fun _ a => a.1) f1)) f2, fun Q a => ⟨a.2, l_fixes_vector_c Q a.1⟩,
    diophantine_union (hs Γ hΓ) hS h_moment_condition⟩

theorem trivial_implication_rank_dimension_growth (one_point_weighted_sum_probabilistic_independence_bounds : main_subgroup_property) (h : reduction_axioms) : main_theorem_statement_rank_dimension_growth := fun g M h0 h1 =>
  rank_condition_implies_growth_condition (fun Γ hΓ => (one_point_weighted_sum_probabilistic_independence_bounds g Γ ⟨M, h0, hΓ⟩).1) (h g M h0 h1)

end approximation_growth_bounds.X
