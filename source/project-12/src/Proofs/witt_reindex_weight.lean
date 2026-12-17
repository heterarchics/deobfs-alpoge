module
public import Proofs.witt_vector_polynomials_2

@[expose] public section

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.height_bound_implications.derivation_on_polynomial_ring
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework.height_bound_implications.shift_invariance_bounds

def reindex_family_witt_vector_filtration_and_weighted_graded {σ ι : Type} (n : ℕ) (e : σ → ι) (v : tree_node_tree_pullback_submodule fun _ : σ => n) : tree_node_tree_pullback_submodule fun _ : ι => n :=
  ⟨(e v.1.1, v.1.2), v.2⟩

theorem injective_reindex_embedding {σ ι : Type} {n : ℕ} {e : σ → ι} (he : Function.Injective e) :
    Function.Injective (reindex_family_witt_vector_filtration_and_weighted_graded n e) := by
  intro v w h
  have h₁ := congrArg (fun u : tree_node_tree_pullback_submodule fun _ : ι => n => u.1.1) h
  have h₂ := congrArg (fun u : tree_node_tree_pullback_submodule fun _ : ι => n => u.1.2) h
  exact Subtype.ext (Prod.ext (he h₁) h₂)

theorem weight_commutes_with_reindex (p : ℕ) {σ ι : Type} {n : ℕ} (e : σ → ι) (ω : ι → ℝ) (a : grid_index_type fun _ : σ => n) :
    dual_vector_sum_formula p ω (Finsupp.mapDomain (reindex_family_witt_vector_filtration_and_weighted_graded n e) a) = dual_vector_sum_formula p (ω ∘ e) a := by
  simp only [dual_vector_sum_formula, Finsupp.weight_apply]
  rw [Finsupp.sum_mapDomain_index (h := fun (i : tree_node_tree_pullback_submodule fun _ : ι => n) (c : ℕ) => c • (ω i.1.1 * monomial_weight p i))
    (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)]
  rfl

theorem support_of_rename_is_mapped {R : Type} [CommRing R] {σ ι : Type} {n : ℕ} {e : σ → ι}
    (he : Function.Injective e) {A : MvPolynomial (tree_node_tree_pullback_submodule fun _ : σ => n) R} {b : grid_index_type fun _ : ι => n}
    (hb : b ∈ (rename (reindex_family_witt_vector_filtration_and_weighted_graded n e) A).support) : ∃ a ∈ A.support, b = Finsupp.mapDomain (reindex_family_witt_vector_filtration_and_weighted_graded n e) a := by
  classical
  rw [support_rename_of_injective (injective_reindex_embedding he)] at hb
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hb
  exact ⟨a, ha, rfl⟩

section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {n : ℕ} {σ ι : Type}

theorem pull_preserves_weighted_approximation {e : σ → ι} (he : Function.Injective e) (ω : ι → ℝ) (γ : ℝ) {A : witt_mv_polynomial K n σ}
    (hA : A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K (ω ∘ e) γ) : rename (reindex_family_witt_vector_filtration_and_weighted_graded n e) A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K ω γ := by
  refine mem_closed_sublevel_iff.2 fun b hb => ?_
  obtain ⟨a, ha, rfl⟩ := support_of_rename_is_mapped he hb
  rw [weight_commutes_with_reindex]
  exact mem_closed_sublevel_iff.1 hA a ha

theorem pull_preserves_weighted_approximation_variant {e : σ → ι} (he : Function.Injective e) (ω : ι → ℝ) (γ : ℝ) {A : witt_mv_polynomial K n σ}
    (hA : A ∈ weight_ge_submodule_graded_ideal_witt_constructions_2 p _ K (ω ∘ e) γ) : rename (reindex_family_witt_vector_filtration_and_weighted_graded n e) A ∈ weight_ge_submodule_graded_ideal_witt_constructions_2 p _ K ω γ := by
  refine mem_closed_superlevel_iff.2 fun b hb => ?_
  obtain ⟨a, ha, rfl⟩ := support_of_rename_is_mapped he hb
  rw [weight_commutes_with_reindex]
  exact mem_closed_superlevel_iff.1 hA a ha

omit [Fact p.Prime] in
theorem rename_coeff_commutes {R : Type} [CommRing R] (e : σ → ι) (s : σ) (j : ℕ) :
    rename (reindex_family_witt_vector_filtration_and_weighted_graded n e) ((teichm_ller_lift p (fun _ : σ => n) R s).coeff j) = (teichm_ller_lift p (fun _ : ι => n) R (e s)).coeff j := by
  by_cases hj : j < n
  · simp only [teichm_ller_lift, WittVector.coeff_mk, hj, ↓reduceDIte]
    exact rename_X _ _
  · simp only [teichm_ller_lift, WittVector.coeff_mk, hj, ↓reduceDIte, map_zero]

omit [Fact p.Prime] in
theorem ring_map_coeff_commutes {R R' : Type} [CommRing R] [CommRing R'] (g : R →+* R') (s : σ) (j : ℕ) :
    MvPolynomial.map g ((teichm_ller_lift p (fun _ : σ => n) R s).coeff j) = (teichm_ller_lift p (fun _ : σ => n) R' s).coeff j := by
  by_cases hj : j < n
  · simp only [teichm_ller_lift, WittVector.coeff_mk, hj, ↓reduceDIte]
    exact map_X _ _
  · simp only [teichm_ller_lift, WittVector.coeff_mk, hj, ↓reduceDIte, map_zero]

omit [Fact p.Prime] in
theorem pull_eq_rename (e : σ → ι) : pull p K n e = rename (reindex_family_witt_vector_filtration_and_weighted_graded n e) := by
  refine algHom_ext fun v => ?_
  have boolean_component_weight : v.1.2 < n := v.2
  simp only [pull, ev, aeval_X, rename_X]
  simp only [teichm_ller_lift, WittVector.coeff_mk, boolean_component_weight, ↓reduceDIte]
  rfl

omit [Fact p.Prime] in
theorem ev_rename_eq {S : Type} [CommRing S] [Algebra K S] (e : σ → ι) (x : main_hypothesis_structure_valuation_geometric_conditions_2 p ι S) (A : witt_mv_polynomial K n σ) :
    ev K _ x (rename (reindex_family_witt_vector_filtration_and_weighted_graded n e) A) = ev K _ (x ∘ e) A := by
  simp only [ev, aeval_rename]
  rfl

theorem pull_commutes_with_witt_eval {κ : Type} (e : σ → ι) (r : main_hypothesis_structure_valuation_geometric_conditions_2 p κ (witt_mv_polynomial K n σ)) (F : witt_mv_polynomial K n κ) :
    pull p K n e (ev K _ r F) = ev K _ (fun i => WittVector.map (pull p K n e).toRingHom (r i)) F := by
  have key : (pull p K n e).comp (ev K (fun _ : κ => n) r) =
      ev K (fun _ : κ => n) fun i => WittVector.map (pull p K n e).toRingHom (r i) := by
    refine algHom_ext fun v => ?_
    simp only [AlgHom.comp_apply, ev, aeval_X, WittVector.map_coeff]
    rfl
  exact DFunLike.congr_fun key F

def ghost_map_reindex_ring_hom (e : σ → ι) : computable_with_exp_bound (witt_mv_polynomial K n σ) (fun _ : σ => n) →+* computable_with_exp_bound (witt_mv_polynomial K n ι) (fun _ : ι => n) :=
  (rename (R := witt_mv_polynomial K n ι) (reindex_family_witt_vector_filtration_and_weighted_graded n e)).toRingHom.comp (MvPolynomial.map (rename (R := K) (reindex_family_witt_vector_filtration_and_weighted_graded n e)).toRingHom)

theorem ghost_map_commutes_with_rename (e : σ → ι) (A : witt_mv_polynomial K n σ) :
    frobenius_composition p _ K (rename (reindex_family_witt_vector_filtration_and_weighted_graded n e) A) = ghost_map_reindex_ring_hom K e (frobenius_composition p _ K A) := by
  have h₁ : ∀ s : σ, WittVector.map (ghost_map_reindex_ring_hom K e) (main_hypothesis_structure_valuation_geometric_conditions_2.map (C : witt_mv_polynomial K n σ →+* computable_with_exp_bound (witt_mv_polynomial K n σ) (fun _ : σ => n))
      (teichm_ller_lift p (fun _ : σ => n) K) s) = main_hypothesis_structure_valuation_geometric_conditions_2.map (C : witt_mv_polynomial K n ι →+* computable_with_exp_bound (witt_mv_polynomial K n ι) (fun _ : ι => n))
      (teichm_ller_lift p (fun _ : ι => n) K) (e s) := by
    intro s
    ext j
    simp only [main_hypothesis_structure_valuation_geometric_conditions_2.map, WittVector.map_coeff, ghost_map_reindex_ring_hom, RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, map_C, rename_C, rename_coeff_commutes]
  have h₂ : ∀ s : σ, WittVector.map (ghost_map_reindex_ring_hom K e) (teichm_ller_lift p (fun _ : σ => n) (witt_mv_polynomial K n σ) s) =
      teichm_ller_lift p (fun _ : ι => n) (witt_mv_polynomial K n ι) (e s) := by
    intro s
    ext j
    simp only [WittVector.map_coeff, ghost_map_reindex_ring_hom, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [ring_map_coeff_commutes, rename_coeff_commutes]
  have key : (frobenius_composition p (fun _ : ι => n) K).toRingHom.comp (rename (reindex_family_witt_vector_filtration_and_weighted_graded n e)).toRingHom =
      (ghost_map_reindex_ring_hom K e).comp (frobenius_composition p (fun _ : σ => n) K).toRingHom := by
    refine ringHom_ext (fun r => ?_) (fun v => ?_)
    · simp [ghost_map_reindex_ring_hom, frobenius_composition, ev, MvPolynomial.algebraMap_apply]
    · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, rename_X, frobenius_composition, ev, aeval_X]
      rw [← WittVector.map_coeff (ghost_map_reindex_ring_hom K e), Pi.add_apply, Pi.add_apply, map_add, h₁, h₂]
      rfl
  exact DFunLike.congr_fun key A

theorem pull_commutes_with_derivative {e : σ → ι} (he : Function.Injective e) (I : grid_index_type fun _ : σ => n) (A : witt_mv_polynomial K n σ) :
    pull p K n e (D p K I A) = D p K (Finsupp.mapDomain (reindex_family_witt_vector_filtration_and_weighted_graded n e) I) (pull p K n e A) := by
  rw [pull_eq_rename]
  show rename (reindex_family_witt_vector_filtration_and_weighted_graded n e) ((frobenius_composition p _ K A).coeff I) = (frobenius_composition p _ K (rename (reindex_family_witt_vector_filtration_and_weighted_graded n e) A)).coeff _
  rw [ghost_map_commutes_with_rename]
  simp only [ghost_map_reindex_ring_hom, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  rw [coeff_rename_mapDomain _ (injective_reindex_embedding he), coeff_map]
  rfl

omit [Fact p.Prime] in
theorem pull_commutes_with_artin_hasse_derivation [Fintype σ] [Fintype ι] (e : σ → ι) (h : MvPolynomial σ K) :
    pull p K n e (map_stab p _ K h) = map_stab p _ K (rename e h) := by
  rw [pull_eq_rename]
  have key : (rename (reindex_family_witt_vector_filtration_and_weighted_graded n e)).comp (map_stab p (fun _ : σ => n) K) = (map_stab p (fun _ : ι => n) K).comp (rename e) := by
    refine algHom_ext fun s => ?_
    simp only [AlgHom.comp_apply, map_stab, aeval_X, rename_X, map_pow, rename_coeff_commutes]
  exact DFunLike.congr_fun key h

theorem witt_inequality_under_reindex {κ κ' : Type} (e : σ → ι) (e' : κ → κ') (r : main_hypothesis_structure_valuation_geometric_conditions_2 p κ (witt_mv_polynomial K n σ))
    (r' : main_hypothesis_structure_valuation_geometric_conditions_2 p κ' (witt_mv_polynomial K n ι)) (k : ℕ) (coroot_commutes_with_other_e : Function.Injective e')
    (hr : ∀ i, bounded_height_framework.height_bound_implications.Core.equation_index_type n (WittVector.map (pull p K n e).toRingHom (r i)) (r' (e' i))) :
    (bounded_height_framework.evaluation_submodule_bounded_height_framework p K n k r).map (pull p K n e).toLinearMap ≤ bounded_height_framework.evaluation_submodule_bounded_height_framework p K n k r' := by
  rintro _ ⟨_, ⟨F, hF, rfl⟩, rfl⟩
  have hF' := Submodule.mem_inf.1 hF
  refine ⟨rename (reindex_family_witt_vector_filtration_and_weighted_graded n e') F, Submodule.mem_inf.2 ⟨?_, ?_⟩, ?_⟩
  · exact pull_preserves_weighted_approximation_variant p K coroot_commutes_with_other_e 1 1 (by rw [Pi.one_comp]; exact hF'.1)
  · exact pull_preserves_weighted_approximation p K coroot_commutes_with_other_e 1 k (by rw [Pi.one_comp]; exact hF'.2)
  · simp only [AlgHom.toLinearMap_apply]
    rw [ev_rename_eq, pull_commutes_with_witt_eval]
    simp only [ev]
    exact congrArg (fun f => aeval f F) (funext fun v => (hr v.1.1 v.1.2 v.2).symm)

end

end bounded_height_framework.height_bound_implications.derivation_on_polynomial_ring

theorem bounded_height_framework.height_bound_implications.derivation_on_polynomial_ring.main_existence_result : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ),
    bounded_height_framework.height_bound_implications.shift_invariance_bounds.pullback_properties p K n := by
  intro p _ K _ _ n σ ι _ _ e he
  refine ⟨fun τ γ A hA => ?_, fun I => ⟨Finsupp.mapDomain (reindex_family_witt_vector_filtration_and_weighted_graded n e) I, ?_, fun A => pull_commutes_with_derivative p K he I A⟩,
    fun S _ _ x A => by rw [pull_eq_rename]; exact ev_rename_eq p K e x A, fun h => pull_commutes_with_artin_hasse_derivation p K e h,
    fun e' r r' k coroot_commutes_with_other_e hr => witt_inequality_under_reindex p K e e' r r' k coroot_commutes_with_other_e hr⟩
  · rw [pull_eq_rename]
    exact pull_preserves_weighted_approximation p K he τ γ hA
  · rw [weight_commutes_with_reindex, Pi.one_comp]
