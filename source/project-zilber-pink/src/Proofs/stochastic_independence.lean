module

public import Proofs.probabilistic_independence_bounds_5

@[expose] public section

open scoped NNReal

noncomputable section

namespace entropy_decomposition_determinant.probabilistic_independence_bounds.renaming_stabilizer_and_projections

open normed_smul_metric_space katet_metric_space

variable {Γ Δ Θ : Type}

theorem Z_independent_of_itself (Z : saturation_set → Γ) : measurable_wrt Z Z := fun _ _ h => h
theorem array_satisfies_property_with_shift (Z : saturation_set → Γ) (Z' : saturation_set → Δ) : measurable_wrt Z (pair_height_add Z Z') :=
  fun _ _ h => congrArg Prod.fst h
theorem Z_satisfies_property_with_shift (Z : saturation_set → Γ) (Z' : saturation_set → Δ) : measurable_wrt Z' (pair_height_add Z Z') :=
  fun _ _ h => congrArg Prod.snd h
theorem measurable_function_is_renaming (f : Γ → Δ) (Z : saturation_set → Γ) : measurable_wrt (fun ω => f (Z ω)) Z :=
  fun _ _ => congrArg f
theorem indep_of_indep_pair_fst {Z : saturation_set → Γ} {Y : saturation_set → Δ} {Y' : saturation_set → Θ} (h : Indep Z (pair_height_add Y Y')) :
    Indep Z Y := h.mono (Z_independent_of_itself Z) (array_satisfies_property_with_shift Y Y')
theorem indep_of_indep_pair_snd {Z : saturation_set → Γ} {Y : saturation_set → Δ} {Y' : saturation_set → Θ} (h : Indep Z (pair_height_add Y Y')) :
    Indep Z Y' := h.mono (Z_independent_of_itself Z) (Z_satisfies_property_with_shift Y Y')

theorem exists_disjoint_pair {Z : saturation_set → Γ} {Z' : saturation_set → Δ} (h : Indep Z Z') :
    ∃ (g : equiv_relabeling_as_monodromy_matrix) (I I' : Finset pair_index_type_entropy_decomposition_determinant),
    Disjoint I I' ∧ DependsOn (loc_action g Z) (I : Set pair_index_type_entropy_decomposition_determinant) ∧ DependsOn (loc_action g Z') (I' : Set pair_index_type_entropy_decomposition_determinant) :=
  let ⟨g, I, hI, not_indep_x⟩ := mutually_independent.exists_disjoint_pair (Γ := fun b : Bool => cond b Γ Δ)
    (Z := fun b => match b with | true => Z | false => Z') ⟨fun b => b.rec h.2.1 h.1, fun c => by
      rw [Fintype.prod_bool, ← h.2.2 (c true) (c false)]
      exact independent_family_measure.probability_congr fun ω => by simpa [Bool.forall_bool] using And.comm⟩
  ⟨g, I true, I false, hI (by decide), not_indep_x true, not_indep_x false⟩
theorem independent_preserves_dependence {Z : saturation_set → Γ} {Z' : saturation_set → Δ} {I : Set pair_index_type_entropy_decomposition_determinant} (h : DependsOn Z I)
    (h' : measurable_wrt Z' Z) : DependsOn Z' I := fun _ _ e => h' _ _ (h e)
theorem equivalence_preserved_under_group_action {Z : saturation_set → Γ} {Z' : saturation_set → Δ} (h : measurable_wrt Z' Z) (g : equiv_relabeling_as_monodromy_matrix) :
    measurable_wrt (loc_action g Z') (loc_action g Z) := fun _ _ e => h _ _ e

variable [Fintype Γ]

theorem equiv_basis_exists {E E' : saturation_set → Γ} {Z : saturation_set → Δ} (hE : proper_analytic_action_data E) (h_k_exists_3 : proper_analytic_action_data E') (h : Indep E Z)
    (h' : Indep E' Z) : ∃ g : equiv_relabeling_as_monodromy_matrix, loc_action g E = E' ∧ loc_action g Z = Z := by
  obtain ⟨g, hg⟩ := conj' (Loc.pair_height_add h.1 h.2.1) (Loc.pair_height_add h'.1 h'.2.1)
    fun c => by simp only [pair_height_add, Prod.ext_iff]; rw [h.2.2, h'.2.2, hE.2, h_k_exists_3.2]
  exact ⟨g, by simpa [funext_iff, Prod.ext_iff, forall_and, pair_height_add, loc_action] using hg⟩

theorem equiv_map_invariant_on_independent {K : Type} [Field K] {W : admissible_structure_entropy_decomposition_determinant K} {x : (saturation_set → Γ) → W.M.F} (hx : Eqv x)
    {E E' : saturation_set → Γ} (hE : proper_analytic_action_data E) (h_k_exists_3 : proper_analytic_action_data E') : p_adic_norm_formula (x E) = p_adic_norm_formula (x E') := by
  obtain ⟨g, hg⟩ := conj' hE.1 h_k_exists_3.1 fun c => by rw [hE.2, h_k_exists_3.2]
  have polar_point_near_0_8 : g • (0 : W.M.F) = 0 := by
    simpa only [normed_smul_metric_space.zero_smul'] using smul_comm g (0 : NNReal) (0 : W.M.F)
  rw [← hg, ← hx g E hE, p_adic_norm_formula, p_adic_norm_formula, ← dist_smul g (x E) 0, polar_point_near_0_8]

variable [AddCommGroup Γ]

theorem shift {E : saturation_set → Γ} {Z : saturation_set → Δ} (hE : proper_analytic_action_data E) (h : Indep E Z) (κ : Δ → Γ) :
    proper_analytic_action_data (fun ω => E ω + κ (Z ω)) ∧ Indep (fun ω => E ω + κ (Z ω)) Z :=
  h.apply_equiv_x hE fun z => Equiv.addRight (κ z)

structure independent_pair_structure (A D : saturation_set → Γ) (Z : saturation_set → Δ) : Prop where
  proper_action_data : proper_analytic_action_data A
  proper_action_data_3 : proper_analytic_action_data D
  indA : Indep A (pair_height_add D Z)
  derivation_poly_independence_multi : Indep D Z

theorem noetherian_nullstellensatz_transfer {A : saturation_set → Γ} {Z : saturation_set → Δ} (hA : proper_analytic_action_data A) (h : Indep A Z) :
    ∃ D, independent_pair_structure A D Z := by
  obtain ⟨D, hD, ind⟩ := integer_module_rank_bound Γ (Loc.pair_height_add hA.1 h.2.1)
  exact ⟨D, hA, hD, (ind.shift_associativity h).2, indep_of_indep_pair_snd ind⟩

namespace independent_pair_structure

variable {A D : saturation_set → Γ} {Z : saturation_set → Δ} (h : independent_pair_structure A D Z)

include h

omit [AddCommGroup Γ] in
theorem indep_pair_D_vs_AD_Z : Indep D (pair_height_add A Z) := (h.indA.shift_associativity h.derivation_poly_independence_multi).2
omit [AddCommGroup Γ] in
theorem indep_pair_A_vs_Z : Indep A Z := indep_of_indep_pair_snd h.indA
omit [AddCommGroup Γ] in
theorem equiv_extension_preserves_injectivity : proper_analytic_action_data (pair_height_add A D) := indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨h.proper_action_data, h.proper_action_data_3, indep_of_indep_pair_fst h.indA⟩

theorem left (κ : Γ × Δ → Γ) : independent_pair_structure (fun ω => A ω + κ (D ω, Z ω)) D Z :=
  have h' := shift h.proper_action_data h.indA κ; ⟨h'.1, h.proper_action_data_3, h'.2, h.derivation_poly_independence_multi⟩

theorem right (κ : Δ → Γ) : independent_pair_structure A (fun ω => D ω + κ (Z ω)) Z :=
  have h' := shift h.proper_action_data_3 h.derivation_poly_independence_multi κ
  ⟨h.proper_action_data, h'.1, h.indA.mono (Z_independent_of_itself A) fun _ _ e => by simp_all [pair_height_add], h'.2⟩

end independent_pair_structure

end entropy_decomposition_determinant.probabilistic_independence_bounds.renaming_stabilizer_and_projections
