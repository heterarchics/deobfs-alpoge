module

public import Proofs.probabilistic_independence_bounds_4

@[expose] public section

open scoped NNReal

noncomputable section

namespace entropy_decomposition_determinant.probabilistic_independence_bounds.renaming_stabilizer_and_projections

open normed_smul_metric_space katet_metric_space

variable {Γ Δ Θ : Type}

theorem indep_self (Z : product_finite_type → Γ) : measurable_wrt Z Z := fun _ _ h => h
theorem indep_left (Z : product_finite_type → Γ) (Z' : product_finite_type → Δ) : measurable_wrt Z (shifted_pair Z Z') :=
  fun _ _ h => congrArg Prod.fst h
theorem indep_right (Z : product_finite_type → Γ) (Z' : product_finite_type → Δ) : measurable_wrt Z' (shifted_pair Z Z') :=
  fun _ _ h => congrArg Prod.snd h
theorem loc_composed_measurable (f : Γ → Δ) (Z : product_finite_type → Γ) : measurable_wrt (fun ω => f (Z ω)) Z :=
  fun _ _ => congrArg f
theorem indep_of_indep_pair_fst {Z : product_finite_type → Γ} {Y : product_finite_type → Δ} {Y' : product_finite_type → Θ} (h : Indep Z (shifted_pair Y Y')) :
    Indep Z Y := h.mono (indep_self Z) (indep_left Y Y')
theorem indep_of_indep_pair_snd {Z : product_finite_type → Γ} {Y : product_finite_type → Δ} {Y' : product_finite_type → Θ} (h : Indep Z (shifted_pair Y Y')) :
    Indep Z Y' := h.mono (indep_self Z) (indep_right Y Y')

theorem cardinality_injection_bound {Z : product_finite_type → Γ} {Z' : product_finite_type → Δ} (h : Indep Z Z') :
    ∃ (g : equiv_relabeling_as_monodromy_matrix) (I I' : Finset pair_index_type_entropy_decomposition_determinant),
    Disjoint I I' ∧ DependsOn (loc_action g Z) (I : Set pair_index_type_entropy_decomposition_determinant) ∧ DependsOn (loc_action g Z') (I' : Set pair_index_type_entropy_decomposition_determinant) :=
  let ⟨g, I, hI, not_indep_x⟩ := mutually_independent.cardinality_injection_bound (Γ := fun b : Bool => cond b Γ Δ)
    (Z := fun b => match b with | true => Z | false => Z') ⟨fun b => b.rec h.2.1 h.1, fun c => by
      rw [Fintype.prod_bool, ← h.2.2 (c true) (c false)]
      exact independent_family_measure.probability_congr fun ω => by simpa [Bool.forall_bool] using And.comm⟩
  ⟨g, I true, I false, hI (by decide), not_indep_x true, not_indep_x false⟩
theorem independent_preserves_dependence {Z : product_finite_type → Γ} {Z' : product_finite_type → Δ} {I : Set pair_index_type_entropy_decomposition_determinant} (h : DependsOn Z I)
    (h' : measurable_wrt Z' Z) : DependsOn Z' I := fun _ _ e => h' _ _ (h e)
theorem equivalence_preserved_under_group_action {Z : product_finite_type → Γ} {Z' : product_finite_type → Δ} (h : measurable_wrt Z' Z) (g : equiv_relabeling_as_monodromy_matrix) :
    measurable_wrt (loc_action g Z') (loc_action g Z) := fun _ _ e => h _ _ e

variable [Fintype Γ]

theorem equiv_basis_exists {E E' : product_finite_type → Γ} {Z : product_finite_type → Δ} (hE : uniform_random_variable E) (h_k_exists_2 : uniform_random_variable E') (h : Indep E Z)
    (h' : Indep E' Z) : ∃ g : equiv_relabeling_as_monodromy_matrix, loc_action g E = E' ∧ loc_action g Z = Z := by
  obtain ⟨g, hg⟩ := conj' (Loc.shifted_pair h.1 h.2.1) (Loc.shifted_pair h'.1 h'.2.1)
    fun c => by simp only [shifted_pair, Prod.ext_iff]; rw [h.2.2, h'.2.2, hE.2, h_k_exists_2.2]
  exact ⟨g, by simpa [funext_iff, Prod.ext_iff, forall_and, shifted_pair, loc_action] using hg⟩

theorem equiv_map_invariant_on_independent {K : Type} [Field K] {W : admissible_structure_entropy_decomposition_determinant K} {x : (product_finite_type → Γ) → W.M.F} (hx : Eqv x)
    {E E' : product_finite_type → Γ} (hE : uniform_random_variable E) (h_k_exists_2 : uniform_random_variable E') : norm_from_origin (x E) = norm_from_origin (x E') := by
  obtain ⟨g, hg⟩ := conj' hE.1 h_k_exists_2.1 fun c => by rw [hE.2, h_k_exists_2.2]
  have polar_point_near_0_8 : g • (0 : W.M.F) = 0 := by
    simpa only [normed_smul_metric_space.zero_smul'] using smul_comm g (0 : NNReal) (0 : W.M.F)
  rw [← hg, ← hx g E hE, norm_from_origin, norm_from_origin, ← dist_smul g (x E) 0, polar_point_near_0_8]

variable [AddCommGroup Γ]

theorem shift {E : product_finite_type → Γ} {Z : product_finite_type → Δ} (hE : uniform_random_variable E) (h : Indep E Z) (κ : Δ → Γ) :
    uniform_random_variable (fun ω => E ω + κ (Z ω)) ∧ Indep (fun ω => E ω + κ (Z ω)) Z :=
  h.rel_update hE fun z => Equiv.addRight (κ z)

structure independent_pair_structure (A D : product_finite_type → Γ) (Z : product_finite_type → Δ) : Prop where
  proper_action_data_3 : uniform_random_variable A
  proper_action_data_6 : uniform_random_variable D
  indA : Indep A (shifted_pair D Z)
  derivation_poly_independence_multi : Indep D Z

theorem indep_implies_existence_of_decomposition {A : product_finite_type → Γ} {Z : product_finite_type → Δ} (hA : uniform_random_variable A) (h : Indep A Z) :
    ∃ D, independent_pair_structure A D Z := by
  obtain ⟨D, hD, ind⟩ := exists_independent_rename Γ (Loc.shifted_pair hA.1 h.2.1)
  exact ⟨D, hA, hD, (ind.associativity_x h).2, indep_of_indep_pair_snd ind⟩

namespace independent_pair_structure

variable {A D : product_finite_type → Γ} {Z : product_finite_type → Δ} (h : independent_pair_structure A D Z)

include h

omit [AddCommGroup Γ] in
theorem indep_pair_D_vs_AD_Z : Indep D (shifted_pair A Z) := (h.indA.associativity_x h.derivation_poly_independence_multi).2
omit [AddCommGroup Γ] in
theorem indep_pair_A_vs_Z : Indep A Z := indep_of_indep_pair_snd h.indA
omit [AddCommGroup Γ] in
theorem unit_interval_measure : uniform_random_variable (shifted_pair A D) := indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨h.proper_action_data_3, h.proper_action_data_6, indep_of_indep_pair_fst h.indA⟩

theorem left (κ : Γ × Δ → Γ) : independent_pair_structure (fun ω => A ω + κ (D ω, Z ω)) D Z :=
  have h' := shift h.proper_action_data_3 h.indA κ; ⟨h'.1, h.proper_action_data_6, h'.2, h.derivation_poly_independence_multi⟩

theorem right (κ : Δ → Γ) : independent_pair_structure A (fun ω => D ω + κ (Z ω)) Z :=
  have h' := shift h.proper_action_data_6 h.derivation_poly_independence_multi κ
  ⟨h.proper_action_data_3, h'.1, h.indA.mono (indep_self A) fun _ _ e => by simp_all [shifted_pair], h'.2⟩

end independent_pair_structure

end entropy_decomposition_determinant.probabilistic_independence_bounds.renaming_stabilizer_and_projections
