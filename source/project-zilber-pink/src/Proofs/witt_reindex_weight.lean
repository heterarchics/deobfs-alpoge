module
public import Proofs.witt_vector_polynomials_3

@[expose] public section

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.height_bound_implications.principal_element_conditions
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework.height_bound_implications.rational_point_def

def finsupp_rename_of_embedding {σ ι : Type} (n : ℕ) (e : σ → ι) (v : tree_node_tree_pullback_submodule fun _ : σ => n) : tree_node_tree_pullback_submodule fun _ : ι => n :=
  ⟨(e v.1.1, v.1.2), v.2⟩

theorem finsupp_rename_injective {σ ι : Type} {n : ℕ} {e : σ → ι} (he : Function.Injective e) :
    Function.Injective (finsupp_rename_of_embedding n e) := by
  intro v w h
  have h₁ := congrArg (fun u : tree_node_tree_pullback_submodule fun _ : ι => n => u.1.1) h
  have h₂ := congrArg (fun u : tree_node_tree_pullback_submodule fun _ : ι => n => u.1.2) h
  exact Subtype.ext (Prod.ext (he h₁) h₂)

theorem weight_commutes_with_reindex (p : ℕ) {σ ι : Type} {n : ℕ} (e : σ → ι) (ω : ι → ℝ) (a : spanning_communicator_condition fun _ : σ => n) :
    degree_2 p ω (Finsupp.mapDomain (finsupp_rename_of_embedding n e) a) = degree_2 p (ω ∘ e) a := by
  simp only [degree_2, Finsupp.weight_apply]
  rw [Finsupp.sum_mapDomain_index (h := fun (i : tree_node_tree_pullback_submodule fun _ : ι => n) (c : ℕ) => c • (ω i.1.1 * dvd_map p i))
    (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)]
  rfl

theorem support_of_rename_is_mapped {R : Type} [CommRing R] {σ ι : Type} {n : ℕ} {e : σ → ι}
    (he : Function.Injective e) {A : MvPolynomial (tree_node_tree_pullback_submodule fun _ : σ => n) R} {b : spanning_communicator_condition fun _ : ι => n}
    (hb : b ∈ (rename (finsupp_rename_of_embedding n e) A).support) : ∃ a ∈ A.support, b = Finsupp.mapDomain (finsupp_rename_of_embedding n e) a := by
  classical
  rw [support_rename_of_injective (finsupp_rename_injective he)] at hb
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hb
  exact ⟨a, ha, rfl⟩

section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {n : ℕ} {σ ι : Type}

theorem pull_preserves_weighted_approximation {e : σ → ι} (he : Function.Injective e) (ω : ι → ℝ) (γ : ℝ) {A : local_chart_data_theta_series_lie_algebra K n σ}
    (hA : A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K (ω ∘ e) γ) : rename (finsupp_rename_of_embedding n e) A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K ω γ := by
  refine mem_closed_sublevel_iff.2 fun b hb => ?_
  obtain ⟨a, ha, rfl⟩ := support_of_rename_is_mapped he hb
  rw [weight_commutes_with_reindex]
  exact mem_closed_sublevel_iff.1 hA a ha

theorem pull_preserves_weighted_approximation_variant {e : σ → ι} (he : Function.Injective e) (ω : ι → ℝ) (γ : ℝ) {A : local_chart_data_theta_series_lie_algebra K n σ}
    (hA : A ∈ weight_ge_submodule_graded_ideal_witt_constructions_2 p _ K (ω ∘ e) γ) : rename (finsupp_rename_of_embedding n e) A ∈ weight_ge_submodule_graded_ideal_witt_constructions_2 p _ K ω γ := by
  refine mem_closed_superlevel_iff.2 fun b hb => ?_
  obtain ⟨a, ha, rfl⟩ := support_of_rename_is_mapped he hb
  rw [weight_commutes_with_reindex]
  exact mem_closed_superlevel_iff.1 hA a ha

omit [Fact p.Prime] in
theorem rename_coeff_commutes {R : Type} [CommRing R] (e : σ → ι) (s : σ) (j : ℕ) :
    rename (finsupp_rename_of_embedding n e) ((teichm_ller_lift p (fun _ : σ => n) R s).coeff j) = (teichm_ller_lift p (fun _ : ι => n) R (e s)).coeff j := by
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
theorem pull_eq_rename (e : σ → ι) : pull p K n e = rename (finsupp_rename_of_embedding n e) := by
  refine algHom_ext fun v => ?_
  have boolean_component_weight : v.1.2 < n := v.2
  simp only [pull, ev, aeval_X, rename_X]
  simp only [teichm_ller_lift, WittVector.coeff_mk, boolean_component_weight, ↓reduceDIte]
  rfl

omit [Fact p.Prime] in
theorem ev_rename_eq_ev {S : Type} [CommRing S] [Algebra K S] (e : σ → ι) (x : triplet_structure p ι S) (A : local_chart_data_theta_series_lie_algebra K n σ) :
    ev K _ x (rename (finsupp_rename_of_embedding n e) A) = ev K _ (x ∘ e) A := by
  simp only [ev, aeval_rename]
  rfl

theorem pull_commutes_with_witt_eval {κ : Type} (e : σ → ι) (r : triplet_structure p κ (local_chart_data_theta_series_lie_algebra K n σ)) (F : local_chart_data_theta_series_lie_algebra K n κ) :
    pull p K n e (ev K _ r F) = ev K _ (fun i => WittVector.map (pull p K n e).toRingHom (r i)) F := by
  have key : (pull p K n e).comp (ev K (fun _ : κ => n) r) =
      ev K (fun _ : κ => n) fun i => WittVector.map (pull p K n e).toRingHom (r i) := by
    refine algHom_ext fun v => ?_
    simp only [AlgHom.comp_apply, ev, aeval_X, WittVector.map_coeff]
    rfl
  exact DFunLike.congr_fun key F

def ghost_map_reindex_ring_hom (e : σ → ι) : main_hypotheses_bundle_automorphic_transfer_framework_2 (local_chart_data_theta_series_lie_algebra K n σ) (fun _ : σ => n) →+* main_hypotheses_bundle_automorphic_transfer_framework_2 (local_chart_data_theta_series_lie_algebra K n ι) (fun _ : ι => n) :=
  (rename (R := local_chart_data_theta_series_lie_algebra K n ι) (finsupp_rename_of_embedding n e)).toRingHom.comp (MvPolynomial.map (rename (R := K) (finsupp_rename_of_embedding n e)).toRingHom)

theorem ghost_map_commutes_with_rename (e : σ → ι) (A : local_chart_data_theta_series_lie_algebra K n σ) :
    distance_bound_for_approximants_probabilistic_independence_bounds p _ K (rename (finsupp_rename_of_embedding n e) A) = ghost_map_reindex_ring_hom K e (distance_bound_for_approximants_probabilistic_independence_bounds p _ K A) := by
  have h₁ : ∀ s : σ, WittVector.map (ghost_map_reindex_ring_hom K e) (triplet_structure.map (C : local_chart_data_theta_series_lie_algebra K n σ →+* main_hypotheses_bundle_automorphic_transfer_framework_2 (local_chart_data_theta_series_lie_algebra K n σ) (fun _ : σ => n))
      (teichm_ller_lift p (fun _ : σ => n) K) s) = triplet_structure.map (C : local_chart_data_theta_series_lie_algebra K n ι →+* main_hypotheses_bundle_automorphic_transfer_framework_2 (local_chart_data_theta_series_lie_algebra K n ι) (fun _ : ι => n))
      (teichm_ller_lift p (fun _ : ι => n) K) (e s) := by
    intro s
    ext j
    simp only [triplet_structure.map, WittVector.map_coeff, ghost_map_reindex_ring_hom, RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, map_C, rename_C, rename_coeff_commutes]
  have h₂ : ∀ s : σ, WittVector.map (ghost_map_reindex_ring_hom K e) (teichm_ller_lift p (fun _ : σ => n) (local_chart_data_theta_series_lie_algebra K n σ) s) =
      teichm_ller_lift p (fun _ : ι => n) (local_chart_data_theta_series_lie_algebra K n ι) (e s) := by
    intro s
    ext j
    simp only [WittVector.map_coeff, ghost_map_reindex_ring_hom, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [ring_map_coeff_commutes, rename_coeff_commutes]
  have key : (distance_bound_for_approximants_probabilistic_independence_bounds p (fun _ : ι => n) K).toRingHom.comp (rename (finsupp_rename_of_embedding n e)).toRingHom =
      (ghost_map_reindex_ring_hom K e).comp (distance_bound_for_approximants_probabilistic_independence_bounds p (fun _ : σ => n) K).toRingHom := by
    refine ringHom_ext (fun r => ?_) (fun v => ?_)
    · simp [ghost_map_reindex_ring_hom, distance_bound_for_approximants_probabilistic_independence_bounds, ev, MvPolynomial.algebraMap_apply]
    · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, rename_X, distance_bound_for_approximants_probabilistic_independence_bounds, ev, aeval_X]
      rw [← WittVector.map_coeff (ghost_map_reindex_ring_hom K e), Pi.add_apply, Pi.add_apply, map_add, h₁, h₂]
      rfl
  exact DFunLike.congr_fun key A

theorem pull_commutes_with_derivative {e : σ → ι} (he : Function.Injective e) (I : spanning_communicator_condition fun _ : σ => n) (A : local_chart_data_theta_series_lie_algebra K n σ) :
    pull p K n e (D p K I A) = D p K (Finsupp.mapDomain (finsupp_rename_of_embedding n e) I) (pull p K n e A) := by
  rw [pull_eq_rename]
  show rename (finsupp_rename_of_embedding n e) ((distance_bound_for_approximants_probabilistic_independence_bounds p _ K A).coeff I) = (distance_bound_for_approximants_probabilistic_independence_bounds p _ K (rename (finsupp_rename_of_embedding n e) A)).coeff _
  rw [ghost_map_commutes_with_rename]
  simp only [ghost_map_reindex_ring_hom, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  rw [coeff_rename_mapDomain _ (finsupp_rename_injective he), coeff_map]
  rfl

omit [Fact p.Prime] in
theorem pull_commutes_with_artin_hasse_derivation [Fintype σ] [Fintype ι] (e : σ → ι) (h : MvPolynomial σ K) :
    pull p K n e (conjugate_tau p _ K h) = conjugate_tau p _ K (rename e h) := by
  rw [pull_eq_rename]
  have key : (rename (finsupp_rename_of_embedding n e)).comp (conjugate_tau p (fun _ : σ => n) K) = (conjugate_tau p (fun _ : ι => n) K).comp (rename e) := by
    refine algHom_ext fun s => ?_
    simp only [AlgHom.comp_apply, conjugate_tau, aeval_X, rename_X, map_pow, rename_coeff_commutes]
  exact DFunLike.congr_fun key h

theorem witt_inequality_under_reindex {κ κ' : Type} (e : σ → ι) (e' : κ → κ') (r : triplet_structure p κ (local_chart_data_theta_series_lie_algebra K n σ))
    (r' : triplet_structure p κ' (local_chart_data_theta_series_lie_algebra K n ι)) (k : ℕ) (coroot_commutes_with_other_e : Function.Injective e')
    (hr : ∀ i, bounded_height_framework.height_bound_implications.Core.matrix_system_scalar n (WittVector.map (pull p K n e).toRingHom (r i)) (r' (e' i))) :
    (bounded_height_framework.evaluation_submodule_bounded_height_framework p K n k r).map (pull p K n e).toLinearMap ≤ bounded_height_framework.evaluation_submodule_bounded_height_framework p K n k r' := by
  rintro _ ⟨_, ⟨F, hF, rfl⟩, rfl⟩
  have hF' := Submodule.mem_inf.1 hF
  refine ⟨rename (finsupp_rename_of_embedding n e') F, Submodule.mem_inf.2 ⟨?_, ?_⟩, ?_⟩
  · exact pull_preserves_weighted_approximation_variant p K coroot_commutes_with_other_e 1 1 (by rw [Pi.one_comp]; exact hF'.1)
  · exact pull_preserves_weighted_approximation p K coroot_commutes_with_other_e 1 k (by rw [Pi.one_comp]; exact hF'.2)
  · simp only [AlgHom.toLinearMap_apply]
    rw [ev_rename_eq_ev, pull_commutes_with_witt_eval]
    simp only [ev]
    exact congrArg (fun f => aeval f F) (funext fun v => (hr v.1.1 v.1.2 v.2).symm)

end

end bounded_height_framework.height_bound_implications.principal_element_conditions

theorem bounded_height_framework.height_bound_implications.principal_element_conditions.main_existence_result : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ),
    bounded_height_framework.height_bound_implications.rational_point_def.pullback_properties p K n := by
  intro p _ K _ _ n σ ι _ _ e he
  refine ⟨fun τ γ A hA => ?_, fun I => ⟨Finsupp.mapDomain (finsupp_rename_of_embedding n e) I, ?_, fun A => pull_commutes_with_derivative p K he I A⟩,
    fun S _ _ x A => by rw [pull_eq_rename]; exact ev_rename_eq_ev p K e x A, fun h => pull_commutes_with_artin_hasse_derivation p K e h,
    fun e' r r' k coroot_commutes_with_other_e hr => witt_inequality_under_reindex p K e e' r r' k coroot_commutes_with_other_e hr⟩
  · rw [pull_eq_rename]
    exact pull_preserves_weighted_approximation p K he τ γ hA
  · rw [weight_commutes_with_reindex, Pi.one_comp]
