import Proofs.bounded_weight_finset

open scoped BigOperators
noncomputable section

namespace multivariate_polynomial_homogeneous.witt_vector_filtered_ring

open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

def reindex_family_witt_vector_filtration_and_weighted_graded {σ ι : Type} (n : ℕ) (e : σ → ι) (v : tree_node_tree_pullback_submodule fun _ : σ => n) : tree_node_tree_pullback_submodule fun _ : ι => n :=
  ⟨(e v.1.1, v.1.2), v.2⟩

private theorem injective_lift_preserves_injectivity {σ ι : Type} {n : ℕ} {e : σ → ι} (he : Function.Injective e) :
    Function.Injective (reindex_family_witt_vector_filtration_and_weighted_graded n e) := fun v w h => by
  have h₁ := congrArg (fun u : tree_node_tree_pullback_submodule fun _ : ι => n => u.1.1) h
  have h₂ := congrArg (fun u : tree_node_tree_pullback_submodule fun _ : ι => n => u.1.2) h
  exact Subtype.ext (Prod.ext (he h₁) h₂)

theorem weight_compatibility_with_rename (p : ℕ) {σ ι : Type} {n : ℕ} (e : σ → ι) (ω : ι → ℝ)
    (a : grid_index_type fun _ : σ => n) : field_extension_degree p ω (Finsupp.mapDomain (reindex_family_witt_vector_filtration_and_weighted_graded n e) a) = field_extension_degree p (ω ∘ e) a := by
  simp only [field_extension_degree, Finsupp.weight_apply]
  rw [Finsupp.sum_mapDomain_index
    (h := fun (i : tree_node_tree_pullback_submodule fun _ : ι => n) (c : ℕ) => c • (ω i.1.1 * monomial_weight p i))
    (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)]
  rfl

theorem rename_support_factorization_witt_vector_filtered_ring {R : Type} [CommRing R] {σ ι : Type} {n : ℕ}
    {e : σ → ι} (he : Function.Injective e) {A : MvPolynomial (tree_node_tree_pullback_submodule fun _ : σ => n) R}
    {b : grid_index_type fun _ : ι => n} (hb : b ∈ (rename (reindex_family_witt_vector_filtration_and_weighted_graded n e) A).support) :
    ∃ a ∈ A.support, b = Finsupp.mapDomain (reindex_family_witt_vector_filtration_and_weighted_graded n e) a := by
  classical
  rw [support_rename_of_injective (injective_lift_preserves_injectivity he)] at hb
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hb
  exact ⟨a, ha, rfl⟩

section

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {n : ℕ} {σ ι : Type}

theorem rename_preserves_bounded_set {e : σ → ι} (he : Function.Injective e) (ω : ι → ℝ) (γ : ℝ)
    {A : number_field_height_closure.witt_polynomial_ring K n σ} (hA : A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K (ω ∘ e) γ) : rename (reindex_family_witt_vector_filtration_and_weighted_graded n e) A ∈ weight_le_submodule_graded_ideal_witt_constructions_2
        p _ K ω γ := by
  refine mem_closed_sublevel_iff.2 fun b hb => ?_
  obtain ⟨a, ha, rfl⟩ := rename_support_factorization_witt_vector_filtered_ring he hb
  rw [weight_compatibility_with_rename]
  exact mem_closed_sublevel_iff.1 hA a ha

private theorem rename_preserves_membership_root_height_bound_homogenization {e : σ → ι} (he : Function.Injective e) (ω : ι → ℝ) (γ : ℝ)
    {A : number_field_height_closure.witt_polynomial_ring K n σ} (hA : A ∈ weight_ge_submodule_graded_ideal_witt_constructions_2 p _ K (ω ∘ e) γ) : rename (reindex_family_witt_vector_filtration_and_weighted_graded n e) A ∈ weight_ge_submodule_graded_ideal_witt_constructions_2
        p _ K ω γ := by
  refine mem_closed_superlevel_iff.2 fun b hb => ?_
  obtain ⟨a, ha, rfl⟩ := rename_support_factorization_witt_vector_filtered_ring he hb
  rw [weight_compatibility_with_rename]
  exact mem_closed_superlevel_iff.1 hA a ha

omit [Fact p.Prime] in
private theorem coeff_rename_commutes_witt_vector_filtered_ring {R : Type} [CommRing R] (e : σ → ι) (s : σ) (j : ℕ) :
    rename (reindex_family_witt_vector_filtration_and_weighted_graded n e) ((teichm_ller_lift p (fun _ : σ => n) R s).coeff j) =
      (teichm_ller_lift p (fun _ : ι => n) R (e s)).coeff j := by
  by_cases hj : j < n
  · simp only [teichm_ller_lift, WittVector.coeff_mk, hj, ↓reduceDIte]
    exact rename_X _ _
  · simp only [teichm_ller_lift, WittVector.coeff_mk, hj, ↓reduceDIte, map_zero]

omit [Fact p.Prime] in
private theorem coeff_map_commutes_witt_vector_filtered_ring {R R' : Type} [CommRing R] [CommRing R'] (g : R →+* R') (s : σ)
    (j : ℕ) : MvPolynomial.map g ((teichm_ller_lift p (fun _ : σ => n) R s).coeff j) =
      (teichm_ller_lift p (fun _ : σ => n) R' s).coeff j := by
  by_cases hj : j < n
  · simp only [teichm_ller_lift, WittVector.coeff_mk, hj, ↓reduceDIte]
    exact map_X _ _
  · simp only [teichm_ller_lift, WittVector.coeff_mk, hj, ↓reduceDIte, map_zero]

omit [Fact p.Prime] in
theorem is_rename (e : σ → ι) : number_field_height_closure.witt_poly_algebra_map p K n e = rename (reindex_family_witt_vector_filtration_and_weighted_graded n e) := by
  refine algHom_ext fun v => ?_
  have boolean_component_weight : v.1.2 < n := v.2
  simp only [number_field_height_closure.witt_poly_algebra_map, ev, aeval_X, rename_X, teichm_ller_lift, WittVector.coeff_mk, boolean_component_weight, ↓reduceDIte]
  rfl

omit [Fact p.Prime] in
theorem ev_rename_eq {S : Type} [CommRing S] [Algebra K S] (e : σ → ι) (x : witt_vector_family p ι S)
    (A : number_field_height_closure.witt_polynomial_ring K n σ) : ev K _ x (rename (reindex_family_witt_vector_filtration_and_weighted_graded n e) A) = ev K _ (x ∘ e) A := by
  simp only [ev, aeval_rename]
  rfl

private theorem wick_ev_commutes_with_map {κ : Type} (e : σ → ι) (r : witt_vector_family p κ (number_field_height_closure.witt_polynomial_ring K n σ)) (F :
    number_field_height_closure.witt_polynomial_ring K n κ) :
    number_field_height_closure.witt_poly_algebra_map p K n e (ev K _ r F) =
      ev K _ (fun i => WittVector.map (number_field_height_closure.witt_poly_algebra_map p K n e).toRingHom (r i)) F := by
  have key : (number_field_height_closure.witt_poly_algebra_map p K n e).comp (ev K (fun _ : κ => n) r) =
      ev K (fun _ : κ => n) fun i =>
        WittVector.map (number_field_height_closure.witt_poly_algebra_map p K n e).toRingHom (r i) := by
    refine algHom_ext fun v => ?_
    simp only [AlgHom.comp_apply, ev, aeval_X, WittVector.map_coeff]
    rfl
  exact DFunLike.congr_fun key F

private def mv_rename_wick_ring_hom (e : σ → ι) :
    computable_with_exp_bound (number_field_height_closure.witt_polynomial_ring K n σ)
        (fun _ : σ => n) →+* computable_with_exp_bound (number_field_height_closure.witt_polynomial_ring K n ι) (fun _ : ι => n) :=
  (rename (R := number_field_height_closure.witt_polynomial_ring K n ι) (reindex_family_witt_vector_filtration_and_weighted_graded n e)).toRingHom.comp
    (MvPolynomial.map (rename (R := K) (reindex_family_witt_vector_filtration_and_weighted_graded n e)).toRingHom)

private theorem wick_commutes_with_rename (e : σ → ι) (A : number_field_height_closure.witt_polynomial_ring K n σ) :
    frobenius_composition p _ K (rename (reindex_family_witt_vector_filtration_and_weighted_graded n e) A) = mv_rename_wick_ring_hom K e (frobenius_composition p _ K A) := by
  have h₁ (s : σ) : WittVector.map (mv_rename_wick_ring_hom K e)
      (witt_vector_family.map (C : number_field_height_closure.witt_polynomial_ring K n σ →+* computable_with_exp_bound (number_field_height_closure.witt_polynomial_ring K n σ)
          (fun _ : σ => n)) (teichm_ller_lift p (fun _ : σ => n) K) s) =
      witt_vector_family.map (C : number_field_height_closure.witt_polynomial_ring K n ι →+* computable_with_exp_bound (number_field_height_closure.witt_polynomial_ring K n ι)
          (fun _ : ι => n)) (teichm_ller_lift p (fun _ : ι => n) K)
        (e s) := by
    ext j
    simp only [witt_vector_family.map, WittVector.map_coeff, mv_rename_wick_ring_hom, RingHom.comp_apply,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_C, rename_C, coeff_rename_commutes_witt_vector_filtered_ring]
  have h₂ (s : σ) : WittVector.map (mv_rename_wick_ring_hom K e) (teichm_ller_lift p
      (fun _ : σ => n) (number_field_height_closure.witt_polynomial_ring K n σ) s) =
      teichm_ller_lift p (fun _ : ι => n) (number_field_height_closure.witt_polynomial_ring K n ι) (e s) := by
    ext j
    simp only [WittVector.map_coeff, mv_rename_wick_ring_hom, RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe]
    rw [coeff_map_commutes_witt_vector_filtered_ring, coeff_rename_commutes_witt_vector_filtered_ring]
  have key : (frobenius_composition p (fun _ : ι => n) K).toRingHom.comp (rename (reindex_family_witt_vector_filtration_and_weighted_graded n e)).toRingHom =
      (mv_rename_wick_ring_hom K e).comp (frobenius_composition p (fun _ : σ => n) K).toRingHom := by
    refine ringHom_ext (fun r => ?_) (fun v => ?_)
    · simp [mv_rename_wick_ring_hom, frobenius_composition, ev, MvPolynomial.algebraMap_apply]
    · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, rename_X, frobenius_composition, ev,
        aeval_X]
      rw [← WittVector.map_coeff (mv_rename_wick_ring_hom K e), Pi.add_apply, Pi.add_apply, map_add, h₁, h₂]
      rfl
  exact DFunLike.congr_fun key A

theorem wick_commutes_with_derivative {e : σ → ι} (he : Function.Injective e) (I : grid_index_type fun _ : σ => n)
    (A : number_field_height_closure.witt_polynomial_ring K n σ) :
    number_field_height_closure.witt_poly_algebra_map p K n e (D p K I A) = D p K (Finsupp.mapDomain (reindex_family_witt_vector_filtration_and_weighted_graded n e) I)
        (number_field_height_closure.witt_poly_algebra_map p K n e A) := by
  rw [is_rename]
  change rename (reindex_family_witt_vector_filtration_and_weighted_graded n e) ((frobenius_composition p _ K A).coeff I) = (frobenius_composition p _ K (rename (reindex_family_witt_vector_filtration_and_weighted_graded n e) A)).coeff _
  rw [wick_commutes_with_rename]
  simp only [mv_rename_wick_ring_hom, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  rw [coeff_rename_mapDomain _ (injective_lift_preserves_injectivity he), coeff_map]
  rfl

omit [Fact p.Prime] in
theorem wick_commutes_with_homogeneous_component (e : σ → ι) (h : MvPolynomial σ K) :
    number_field_height_closure.witt_poly_algebra_map p K n e (map_stab p _ K h) = map_stab p _ K (rename e h) := by
  rw [is_rename]
  have key : (rename (reindex_family_witt_vector_filtration_and_weighted_graded n e)).comp (map_stab p (fun _ : σ => n) K) =
      (map_stab p (fun _ : ι => n) K).comp (rename e) := by
    refine algHom_ext fun s => ?_
    simp only [AlgHom.comp_apply, map_stab, aeval_X, rename_X, map_pow, coeff_rename_commutes_witt_vector_filtered_ring]
  exact DFunLike.congr_fun key h

private theorem wick_image_inequality {κ κ' : Type} (e : σ → ι) (e' : κ → κ') (r : witt_vector_family p κ
    (number_field_height_closure.witt_polynomial_ring K n σ))
    (r' : witt_vector_family p κ' (number_field_height_closure.witt_polynomial_ring K n ι)) (k : ℕ) (coroot_commutes_with_other_e : Function.Injective e')
    (hr : ∀ i, number_field_height_closure.witt_vector_prefix_eq n (WittVector.map (number_field_height_closure.witt_poly_algebra_map p K n e).toRingHom (r i)) (r'
        (e' i))) :
    (bounded_height_framework.evaluation_submodule_bounded_height_framework p K n k r).map (number_field_height_closure.witt_poly_algebra_map p K n e).toLinearMap ≤ bounded_height_framework.evaluation_submodule_bounded_height_framework p
        K n k r' := by
  rintro _ ⟨_, ⟨F, hF, rfl⟩, rfl⟩
  obtain ⟨hF₁, hF₂⟩ := Submodule.mem_inf.1 hF
  refine ⟨rename (reindex_family_witt_vector_filtration_and_weighted_graded n e') F, Submodule.mem_inf.2 ⟨?_, ?_⟩, ?_⟩
  · exact rename_preserves_membership_root_height_bound_homogenization p K coroot_commutes_with_other_e 1 1 (by rwa [Pi.one_comp])
  · exact rename_preserves_bounded_set p K coroot_commutes_with_other_e 1 k (by rwa [Pi.one_comp])
  · simp only [AlgHom.toLinearMap_apply]
    rw [ev_rename_eq, wick_ev_commutes_with_map]
    exact congrArg (fun f => aeval f F) (funext fun v => (hr v.1.1 v.1.2 v.2).symm)

end

theorem wick_power_surjective (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) :
    number_field_height_closure.variable_inclusion_compat p K n := by
  intro σ ι _ _ e he
  refine ⟨fun τ γ A hA => ?_, fun I => ⟨Finsupp.mapDomain (reindex_family_witt_vector_filtration_and_weighted_graded n e) I, ?_, wick_commutes_with_derivative p K he I⟩,
    fun S _ _ x A => by rw [is_rename]; exact ev_rename_eq p K e x A, wick_commutes_with_homogeneous_component p K e,
    fun e' r r' k coroot_commutes_with_other_e hr => wick_image_inequality p K e e' r r' k coroot_commutes_with_other_e hr⟩
  · rw [is_rename]
    exact rename_preserves_bounded_set p K he τ γ hA
  · rw [weight_compatibility_with_rename, Pi.one_comp]

end multivariate_polynomial_homogeneous.witt_vector_filtered_ring
