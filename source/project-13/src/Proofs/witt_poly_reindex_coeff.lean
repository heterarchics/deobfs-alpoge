import Proofs.valuation_rigidity_diophantine
import Proofs.witt_vector_char_poly
import Proofs.good_model_mobius_branch

section

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.height_bound_implications.derivation_on_polynomial_ring
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework.height_bound_implications.shift_invariance_bounds

def finsupp_map_domain_reindex {σ ι : Type} (n : ℕ) (e : σ → ι) (v : tree_node_tree_pullback_submodule fun _ : σ => n) : tree_node_tree_pullback_submodule fun _ : ι => n :=
  ⟨(e v.1.1, v.1.2), v.2⟩

theorem finsupp_rename_injective {σ ι : Type} {n : ℕ} {e : σ → ι} (he : Function.Injective e) :
    Function.Injective (finsupp_map_domain_reindex n e) := by
  intro v w h
  have h₁ := congrArg (fun u : tree_node_tree_pullback_submodule fun _ : ι => n => u.1.1) h
  have h₂ := congrArg (fun u : tree_node_tree_pullback_submodule fun _ : ι => n => u.1.2) h
  exact Subtype.ext (Prod.ext (he h₁) h₂)

theorem mapDomain_compat (p : ℕ) {σ ι : Type} {n : ℕ} (e : σ → ι) (ω : ι → ℝ)
    (a : grid_index_type fun _ : σ => n) :
    degree_2 p ω (Finsupp.mapDomain (finsupp_map_domain_reindex n e) a) = degree_2 p (ω ∘ e) a := by
  simp only [degree_2, Finsupp.weight_apply]
  rw [Finsupp.sum_mapDomain_index (h := fun (i : tree_node_tree_pullback_submodule fun _ : ι => n) (c : ℕ) =>
      c • (ω i.1.1 * monomial_weight p i))
    (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)]
  rfl

theorem support_rename_factorization_witt_vector_filtration_and_weighted_graded {R : Type} [CommRing R] {σ ι : Type} {n : ℕ} {e : σ → ι}
    (he : Function.Injective e) {A : MvPolynomial (tree_node_tree_pullback_submodule fun _ : σ => n) R} {b : grid_index_type fun _ : ι => n}
    (hb : b ∈ (rename (finsupp_map_domain_reindex n e) A).support) : ∃ a ∈ A.support, b =
        Finsupp.mapDomain (finsupp_map_domain_reindex n e) a := by
  classical
  rw [support_rename_of_injective (finsupp_rename_injective he)] at hb
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hb
  exact ⟨a, ha, rfl⟩

section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {n : ℕ} {σ ι : Type}

theorem polynomial_renormunder_rename {e : σ → ι} (he : Function.Injective e) (ω : ι → ℝ) (γ : ℝ) {A : witt_mv_polynomial K n σ}
    (hA : A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K (ω ∘ e) γ) : rename (finsupp_map_domain_reindex n e) A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K ω γ := by
  refine mem_closed_sublevel_iff.2 fun b hb => ?_
  obtain ⟨a, ha, rfl⟩ := support_rename_factorization_witt_vector_filtration_and_weighted_graded he hb
  rw [mapDomain_compat]
  exact mem_closed_sublevel_iff.1 hA a ha

theorem rename_preserves_polynomial_ideal {e : σ → ι} (he : Function.Injective e) (ω : ι → ℝ) (γ : ℝ) {A : witt_mv_polynomial K n σ}
    (hA : A ∈ weight_ge_submodule_graded_ideal_witt_constructions_2 p _ K (ω ∘ e) γ) : rename (finsupp_map_domain_reindex n e) A ∈ weight_ge_submodule_graded_ideal_witt_constructions_2 p _ K ω γ := by
  refine mem_closed_superlevel_iff.2 fun b hb => ?_
  obtain ⟨a, ha, rfl⟩ := support_rename_factorization_witt_vector_filtration_and_weighted_graded he hb
  rw [mapDomain_compat]
  exact mem_closed_superlevel_iff.1 hA a ha

omit [Fact p.Prime] in
theorem coeff_rename_commutes_witt_vector_filtration_and_weighted_graded {R : Type} [CommRing R] (e : σ → ι) (s : σ) (j : ℕ) :
    rename (finsupp_map_domain_reindex n e) ((teichm_ller_lift p (fun _ : σ => n) R s).coeff j) =
        (teichm_ller_lift p (fun _ : ι => n) R (e s)).coeff j := by
  by_cases hj : j < n
  · simp only [teichm_ller_lift, WittVector.coeff_mk, hj, ↓reduceDIte]
    exact rename_X _ _
  · simp only [teichm_ller_lift, WittVector.coeff_mk, hj, ↓reduceDIte, map_zero]

omit [Fact p.Prime] in
theorem coeff_map_commutes_witt_vector_filtration_and_weighted_graded {R R' : Type} [CommRing R] [CommRing R'] (g : R →+* R') (s : σ) (j : ℕ) :
    MvPolynomial.map g ((teichm_ller_lift p (fun _ : σ => n) R s).coeff j) =
        (teichm_ller_lift p (fun _ : σ => n) R' s).coeff j := by
  by_cases hj : j < n
  · simp only [teichm_ller_lift, WittVector.coeff_mk, hj, ↓reduceDIte]
    exact map_X _ _
  · simp only [teichm_ller_lift, WittVector.coeff_mk, hj, ↓reduceDIte, map_zero]

omit [Fact p.Prime] in
theorem pull_eq_rename (e : σ → ι) : pull p K n e = rename (finsupp_map_domain_reindex n e) := by
  refine algHom_ext fun v => ?_
  have boolean_component_weight : v.1.2 < n := v.2
  simp only [pull, ev, aeval_X, rename_X]
  simp only [teichm_ller_lift, WittVector.coeff_mk, boolean_component_weight, ↓reduceDIte]
  rfl

omit [Fact p.Prime] in
theorem ev_rename_eq {S : Type} [CommRing S] [Algebra K S] (e : σ → ι) (x : tree_lift_data p ι S) (A : witt_mv_polynomial K n σ) :
    ev K _ x (rename (finsupp_map_domain_reindex n e) A) = ev K _ (x ∘ e) A := by
  simp only [ev, aeval_rename]
  rfl

theorem pull_eval_commutes {κ : Type} (e : σ → ι) (r : tree_lift_data p κ (witt_mv_polynomial K n σ)) (F : witt_mv_polynomial K n κ) :
    pull p K n e (ev K _ r F) = ev K _ (fun i =>
        WittVector.map (pull p K n e).toRingHom (r i)) F := by
  have key : (pull p K n e).comp (ev K (fun _ : κ => n) r) =
      ev K (fun _ : κ => n) fun i => WittVector.map (pull p K n e).toRingHom (r i) := by
    refine algHom_ext fun v => ?_
    simp only [AlgHom.comp_apply, ev, aeval_X, WittVector.map_coeff]
    rfl
  exact DFunLike.congr_fun key F

def witt_rename_ring_hom (e : σ → ι) : computable_with_exp_bound (witt_mv_polynomial K n σ) (fun _ : σ => n) →+* computable_with_exp_bound (witt_mv_polynomial K n ι) (fun _ : ι => n) :=
  (rename (R := witt_mv_polynomial K n ι) (finsupp_map_domain_reindex n e)).toRingHom.comp
      (MvPolynomial.map (rename (R := K) (finsupp_map_domain_reindex n e)).toRingHom)

theorem rename_commutes_with_coeff_map (e : σ → ι) (A : witt_mv_polynomial K n σ) :
    frobenius_composition p _ K (rename (finsupp_map_domain_reindex n e) A) = witt_rename_ring_hom K e (frobenius_composition p _ K A) := by
  have h₁ : ∀ s : σ, WittVector.map (witt_rename_ring_hom K e)
      (tree_lift_data.map (C : witt_mv_polynomial K n σ →+* computable_with_exp_bound (witt_mv_polynomial K n σ) (fun _ : σ => n))
      (teichm_ller_lift p (fun _ : σ => n) K) s) = tree_lift_data.map (C : witt_mv_polynomial K n ι →+* computable_with_exp_bound (witt_mv_polynomial K n ι) (fun _ : ι => n))
      (teichm_ller_lift p (fun _ : ι => n) K) (e s) := by
    intro s
    ext j
    simp only [tree_lift_data.map, WittVector.map_coeff, witt_rename_ring_hom, RingHom.comp_apply,
        AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, map_C, rename_C, coeff_rename_commutes_witt_vector_filtration_and_weighted_graded]
  have h₂ : ∀ s : σ, WittVector.map (witt_rename_ring_hom K e) (teichm_ller_lift p (fun _ : σ => n) (witt_mv_polynomial K n σ) s) =
      teichm_ller_lift p (fun _ : ι => n) (witt_mv_polynomial K n ι) (e s) := by
    intro s
    ext j
    simp only [WittVector.map_coeff, witt_rename_ring_hom, RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe]
    rw [coeff_map_commutes_witt_vector_filtration_and_weighted_graded, coeff_rename_commutes_witt_vector_filtration_and_weighted_graded]
  have key : (frobenius_composition p (fun _ : ι => n) K).toRingHom.comp (rename (finsupp_map_domain_reindex n e)).toRingHom =
      (witt_rename_ring_hom K e).comp (frobenius_composition p (fun _ : σ => n) K).toRingHom := by
    refine ringHom_ext (fun r => ?_) (fun v => ?_)
    · simp [witt_rename_ring_hom, frobenius_composition, ev, MvPolynomial.algebraMap_apply]
    · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, rename_X, frobenius_composition, ev,
          aeval_X]
      rw [← WittVector.map_coeff (witt_rename_ring_hom K e), Pi.add_apply, Pi.add_apply, map_add, h₁, h₂]
      rfl
  exact DFunLike.congr_fun key A

theorem pull_commutes_with_derivative {e : σ → ι} (he : Function.Injective e) (I : grid_index_type fun _ : σ => n) (A : witt_mv_polynomial K n σ) :
    pull p K n e (D p K I A) = D p K (Finsupp.mapDomain (finsupp_map_domain_reindex n e) I) (pull p K n e A) := by
  rw [pull_eq_rename]
  show rename (finsupp_map_domain_reindex n e) ((frobenius_composition p _ K A).coeff I) = (frobenius_composition p _ K (rename (finsupp_map_domain_reindex n e) A)).coeff _
  rw [rename_commutes_with_coeff_map]
  simp only [witt_rename_ring_hom, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  rw [coeff_rename_mapDomain _ (finsupp_rename_injective he), coeff_map]
  rfl

omit [Fact p.Prime] in
theorem pull_commutes_with_witt_polynomial [Fintype σ] [Fintype ι] (e : σ → ι) (h : MvPolynomial σ K) :
    pull p K n e (map_stab p _ K h) = map_stab p _ K (rename e h) := by
  rw [pull_eq_rename]
  have key : (rename (finsupp_map_domain_reindex n e)).comp (map_stab p (fun _ : σ => n) K) =
      (map_stab p (fun _ : ι => n) K).comp (rename e) := by
    refine algHom_ext fun s => ?_
    simp only [AlgHom.comp_apply, map_stab, aeval_X, rename_X, map_pow, coeff_rename_commutes_witt_vector_filtration_and_weighted_graded]
  exact DFunLike.congr_fun key h

theorem witt_inequality_under_reindex {κ κ' : Type} (e : σ → ι) (e' : κ → κ') (r : tree_lift_data p κ (witt_mv_polynomial K n σ))
    (r' : tree_lift_data p κ' (witt_mv_polynomial K n ι)) (k : ℕ) (coroot_commutes_with_other_e : Function.Injective e')
    (hr : ∀ i, bounded_height_framework.height_bound_implications.Core.witt_vector_truncation_agreement_core_diophantine_approximation n (WittVector.map (pull p K n e).toRingHom (r i)) (r' (e' i))) :
    (bounded_height_framework.evaluation_submodule_bounded_height_framework p K n k r).map (pull p K n e).toLinearMap ≤ bounded_height_framework.evaluation_submodule_bounded_height_framework p K n k r' := by
  rintro _ ⟨_, ⟨F, hF, rfl⟩, rfl⟩
  have hF' := Submodule.mem_inf.1 hF
  refine ⟨rename (finsupp_map_domain_reindex n e') F, Submodule.mem_inf.2 ⟨?_, ?_⟩, ?_⟩
  · exact rename_preserves_polynomial_ideal p K coroot_commutes_with_other_e 1 1 (by rw [Pi.one_comp]; exact hF'.1)
  · exact polynomial_renormunder_rename p K coroot_commutes_with_other_e 1 k (by rw [Pi.one_comp]; exact hF'.2)
  · simp only [AlgHom.toLinearMap_apply]
    rw [ev_rename_eq, pull_eval_commutes]
    simp only [ev]
    exact congrArg (fun f => aeval f F) (funext fun v => (hr v.1.1 v.1.2 v.2).symm)

end

end bounded_height_framework.height_bound_implications.derivation_on_polynomial_ring

theorem bounded_height_framework.height_bound_implications.derivation_on_polynomial_ring.main_theorem_statement_3 : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ),
    bounded_height_framework.height_bound_implications.shift_invariance_bounds.pullback_compatibility p K n := by
  intro p _ K _ _ n σ ι _ _ e he
  refine ⟨fun τ γ A hA => ?_, fun I => ⟨Finsupp.mapDomain (finsupp_map_domain_reindex n e) I, ?_, fun A =>
      pull_commutes_with_derivative p K he I A⟩,
    fun S _ _ x A => by rw [pull_eq_rename]; exact ev_rename_eq p K e x A, fun h => pull_commutes_with_witt_polynomial p K e h,
    fun e' r r' k coroot_commutes_with_other_e hr => witt_inequality_under_reindex p K e e' r r' k coroot_commutes_with_other_e hr⟩
  · rw [pull_eq_rename]
    exact polynomial_renormunder_rename p K he τ γ hA
  · rw [mapDomain_compat, Pi.one_comp]

end

end

section

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.height_bound_implications.derivation_on_polynomial_ring
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework.height_bound_implications.shift_invariance_bounds

def witt_p_weight (p : ℕ) {ι : Type} {dep : ι → ℕ} (I : grid_index_type dep) : ℕ :=
  Finsupp.weight (fun v : tree_node_tree_pullback_submodule dep => p ^ v.1.2) I

def bounded_weight_finset_witt_vector_filtration_and_weighted_graded (p : ℕ) [Fact p.Prime] {ι : Type} [Finite ι] (dep : ι → ℕ) (b : ℝ) : Finset (grid_index_type dep) :=
  (sublevel_set_finite_graded_ideal_witt_constructions_3 (p := p) (dep := dep) b).toFinset

def strict_weight_filter (p : ℕ) [Fact p.Prime] {ι : Type} [Finite ι] (dep : ι → ℕ) (t : ℝ) : Finset (grid_index_type dep) :=
  (bounded_weight_finset_witt_vector_filtration_and_weighted_graded p dep t).filter fun I => degree_2 p 1 I < t

section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ)

def ghost_component_map_witt_vector_filtration_and_weighted_graded {ζ : Type} (k : ℕ) (R : witt_mv_polynomial K n ζ) : witt_mv_polynomial K n (Option ζ) :=
  ∑ a ∈ R.support, R.coeff a • ((teichm_ller_lift p (fun _ : Option ζ => n) K none).coeff
      0 ^ (n * (p ^ (n - 1) * k - witt_p_weight p a)) *
    ev K _ (fun w => teichm_ller_lift p (fun _ : Option ζ => n) K (some w) * witt_vector_char_poly_partial_sum n
        (teichm_ller_lift p (fun _ : Option ζ => n) K none))
      (monomial a 1))

end

section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ)

variable {α β : Type} (den : MvPolynomial α (WittVector p K))
  (num : β → MvPolynomial α (WittVector p K))

end

end bounded_height_framework.height_bound_implications.derivation_on_polynomial_ring

end

end

section

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.height_bound_implications.derivation_on_polynomial_ring
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework.height_bound_implications.shift_invariance_bounds

section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) {α β : Type}

def eigenform_submodule_witt_vector_valuation_filtration_3 {ι κ : Type} (w : ℝ) (r : tree_lift_data p κ (witt_mv_polynomial K n ι)) : Submodule K (witt_mv_polynomial K n ι) :=
  (weight_eq_submodule p (fun _ : κ => n) K 1 w).map (ev K (fun _ : κ => n) r).toLinearMap

variable (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K))

def witt_vector_inl_embedding : WittVector p (witt_mv_polynomial K n (α ⊕ β)) := witt_vector_eval_hom p K (fun a => teichm_ller_lift p _ K (.inl a)) den

def witt_vector_right_component : tree_lift_data p (α ⊕ β) (witt_mv_polynomial K n (α ⊕ β)) :=
  Sum.elim 0 fun l => rel p K n den num l * -witt_vector_char_poly_partial_sum n (witt_vector_inl_embedding p K n den)

def frobenius_like_linear_map [Finite α] [Finite β] (t : ℕ) : witt_mv_polynomial K n (α ⊕ β) →ₗ[K] witt_mv_polynomial K n (α ⊕ β) :=
  ∑ I ∈ strict_weight_filter p (fun _ : α ⊕ β => n) t,
    LinearMap.mulRight K ((witt_vector_inl_embedding p K n den).coeff 0 ^ (n * (p ^ (n - 1) * t - witt_p_weight p I)) *
      ev K _ (witt_vector_right_component p K n den num) (monomial I 1)) ∘ₗ D p K I

end

end bounded_height_framework.height_bound_implications.derivation_on_polynomial_ring

end

end

section

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.height_bound_implications.derivation_on_polynomial_ring
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework.height_bound_implications.shift_invariance_bounds bounded_height_framework.height_bound_implications.Core

def teichmuller_power_congruence : Prop := ∀ (p : ℕ) [Fact p.Prime] (S : Type) [CommRing S] [CharP S p] (n : ℕ)
    (D : WittVector p S),
  witt_vector_truncation_agreement_core_diophantine_approximation n (D * witt_vector_char_poly_partial_sum n D) (WittVector.teichmuller p (D.coeff 0) ^ n)

def verschiebung_norm_bound : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ)
    (ι : Type) (ω : ι → ℝ) (γ : ℝ) (D : WittVector p (witt_mv_polynomial K n ι)),
  (∀ j < n, D.coeff j ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K ω (γ * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n))) →
  ∀ j < n, (witt_vector_char_poly_partial_sum n D).coeff j ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K ω
      (((n : ℝ) - 1) * γ * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n)) ∧
    (-witt_vector_char_poly_partial_sum n D).coeff j ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K ω (((n : ℝ) - 1) * γ * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n))

def homogeneous_degree_bounds_2 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ)
    (α β : Type)
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (c : ℕ)
  (τ : α ⊕ β → ℝ) (t₀ : ℝ),
  den.totalDegree ≤ c → (∀ l, (num l).totalDegree ≤ c) → 0 ≤ t₀ → (∀ l, 0 ≤ τ l ∧ τ l ≤ t₀) →
      ∀ j < n,
    (witt_vector_inl_embedding p K n (β := β) den).coeff j ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K τ
        (t₀ * c * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n)) ∧
    ∀ l, (rel p K n den num l).coeff j ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K τ
        (t₀ * (c + 1) * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n))

def scalar_mult_norm_bound : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ)
    (ι κ : Type) (r : tree_lift_data p κ (witt_mv_polynomial K n ι)) (i : κ)
  (Z : WittVector p (witt_mv_polynomial K n ι)) (ω : ι → ℝ) (γ : ℝ),
      (∀ j < n, Z.coeff j ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K ω (γ * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n))) →
  ∀ j < n, (r i * Z).coeff j ∈ eigenform_submodule_witt_vector_valuation_filtration_3 p K n ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) r * weight_le_submodule_graded_ideal_witt_constructions_2 p _ K ω
      (γ * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n))

def numerator_coefficient_norm_bound : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ)
    (α β : Type)
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (c : ℕ),
  den.totalDegree ≤ c → (∀ l, (num l).totalDegree ≤ c) → ∀ l, ∀ j < n,
    (witt_vector_right_component p K n den num (.inr l)).coeff j ∈
      eigenform_submodule_witt_vector_valuation_filtration_3 p K n ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) (rel p K n den num) * weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1
          (((n : ℝ) - 1) * c * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n))

def combined_witt_filtration_lemmas : Prop := verschiebung_norm_bound → homogeneous_degree_bounds_2 → scalar_mult_norm_bound → numerator_coefficient_norm_bound

def sum_vanishing_identity_witt_vector_filtration_and_weighted_graded : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ)
    (α β : Type) [Fintype α] [Fintype β]
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (b : ℕ)
  (A : witt_mv_polynomial K n (α ⊕ β)),
  0 < n → denominator_power_element p K n (β := β) den ≠ 0 → A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 b → vanishing_on_rational_points p K n den num A →
  ∑ I ∈ bounded_weight_finset_witt_vector_filtration_and_weighted_graded p (fun _ : α ⊕ β => n) b, D p K I A * ((witt_vector_inl_embedding p K n (β := β) den).coeff 0 ^
    (n * (p ^ (n - 1) * b - witt_p_weight p I)) * ev K _ (witt_vector_right_component p K n den num)
        (monomial I 1)) = 0

def teichmuller_implies_sum_identity : Prop := teichmuller_power_congruence → sum_vanishing_identity_witt_vector_filtration_and_weighted_graded

def pull_distributes_over_operator : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ)
    (α β : Type) [Fintype α] [Fintype β]
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (t : ℕ)
  (N : witt_mv_polynomial K n α) (A : witt_mv_polynomial K n (α ⊕ β)),
  frobenius_like_linear_map p K n den num t (pull p K n .inl N * A) =
      pull p K n .inl N * frobenius_like_linear_map p K n den num t A

def operator_at_one_equals_denom_power : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ)
    (α β : Type) [Fintype α] [Fintype β]
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (t : ℕ),
      0 < n → 0 < t →
  frobenius_like_linear_map p K n den num t 1 = denominator_power_element p K n (β := β) den ^ (n * t)

def operator_norm_bound_witt_vector_filtration_and_weighted_graded : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ)
    (α β : Type) [Fintype α] [Fintype β]
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (c t : ℕ),
      0 < n → den.totalDegree ≤ c → (∀ l, (num l).totalDegree ≤ c) →
  ∀ (τ : α ⊕ β → ℝ) (t₀ γ : ℝ) (A : witt_mv_polynomial K n (α ⊕ β)), 0 ≤ t₀ → (∀ l, 0 ≤ τ l ∧ τ l ≤ t₀) →
      A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K τ γ →
    frobenius_like_linear_map p K n den num t A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K τ (γ + t₀ * ((n * c + c + 1) * t : ℕ))

def combined_pullback_lemmas : Prop := verschiebung_norm_bound → homogeneous_degree_bounds_2 → operator_norm_bound_witt_vector_filtration_and_weighted_graded

def operator_scaled_norm_bound : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ)
    (α β : Type) [Fintype α] [Fintype β]
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (c t : ℕ),
      0 < n → 0 < t → den.totalDegree ≤ c →
  (∀ l, (num l).totalDegree ≤ c) → denominator_power_element p K n (β := β) den ≠ 0 →
  ∀ (b : ℕ) (A : witt_mv_polynomial K n (α ⊕ β)), t ≤ b → A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 b → vanishing_on_rational_points p K n den num A →
    denominator_power_element p K n (β := β) den ^ (n * (b - t)) * frobenius_like_linear_map p K n den num t A ∈
      perturbed_point p K n t b (rel p K n den num) * weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 (b + n * c * b : ℕ)

def composite_prop_witt_vector : Prop := sum_vanishing_identity_witt_vector_filtration_and_weighted_graded → numerator_coefficient_norm_bound → homogeneous_degree_bounds_2 → operator_scaled_norm_bound

end bounded_height_framework.height_bound_implications.derivation_on_polynomial_ring

end

end

section

noncomputable section
namespace bounded_height_framework.height_bound_implications.derivation_on_polynomial_ring
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework.height_bound_implications.shift_invariance_bounds bounded_height_framework.height_bound_implications.Core

theorem main_result_from_hypotheses_witt_vector_filtration_and_weighted_graded (hE : teichmuller_power_congruence) (hD : verschiebung_norm_bound) (hR : homogeneous_degree_bounds_2)
    (hW : scalar_mult_norm_bound)
    (hC : combined_witt_filtration_lemmas) (hT : teichmuller_implies_sum_identity) (hP : pull_distributes_over_operator) (h1 : operator_at_one_equals_denom_power)
    (h_nm : combined_pullback_lemmas) (hRT : composite_prop_witt_vector) :
    ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) (α β : Type) [Fintype α]
        [Fintype β] (den : MvPolynomial α (WittVector p K))
      (num : β → MvPolynomial α (WittVector p K)), main_existence_property_witt_vector_polynomial_idioms p K n den num := by
  intro p _ K _ _ n α β _ _ den num c t hn ht hden hnum scaled_eval_bound
  exact ⟨frobenius_like_linear_map p K n den num t, fun N A => hP p K n α β den num t N A,
      h1 p K n α β den num t hn ht,
    fun τ t₀ γ A h0 hτ hA => h_nm hD hR p K n α β den num c t hn hden hnum τ t₀ γ A h0 hτ hA,
    fun b A hb hA hV => hRT (hT hE) (hC hD hR hW) hR p K n α β den num c t hn ht hden hnum scaled_eval_bound b A
        hb hA hV⟩

theorem final_conclusion_witt_vector_filtration_and_weighted_graded
    (hR : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) (α β : Type) [Fintype α]
        [Fintype β] (den : MvPolynomial α (WittVector p K))
      (num : β → MvPolynomial α (WittVector p K)), main_existence_property_witt_vector_polynomial_idioms p K n den num)
    (hT : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ), derivative_filtration_bound p K n)
    (hB : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ), derivative_power_divisibility_witt_vector_polynomial_idioms p K n)
    (hP : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ), pullback_compatibility p K n)
    (hC : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ), option_extension_property_witt_vector_polynomial_idioms_3 p K n) : derivation_height_bounds :=
  fun p _ K _ _ n => ⟨fun α β _ _ den num => hR p K n α β den num, hT p K n, hB p K n, hP p K n,
      hC p K n⟩

end bounded_height_framework.height_bound_implications.derivation_on_polynomial_ring

end

end

section

noncomputable section
namespace bounded_height_framework.height_bound_implications.derivation_on_polynomial_ring
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions bounded_height_framework.height_bound_implications.shift_invariance_bounds bounded_height_framework.height_bound_implications.Core

theorem combined_witt_filtration_bounds : combined_witt_filtration_lemmas := by
  intro hInv polynomial_evaluation_main_result poly_eval_hypothesis p _ K _ _ n α β den num c hden hnum l j hj
  have hD : ∀ j < n, (witt_vector_inl_embedding p K n (β := β) den).coeff j ∈
      weight_le_submodule_graded_ideal_witt_constructions_2 p _ K (1 : α ⊕ β → ℝ) ((c : ℝ) * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n)) := by
    intro j hj
    have h := (polynomial_evaluation_main_result p K n α β den num c 1 1 hden hnum zero_le_one
      (fun _ => ⟨zero_le_one, le_rfl⟩) j hj).1
    rwa [one_mul] at h
  have morphism_evaluation_at_points := fun j hj => (hInv p K n (α ⊕ β) 1 c (witt_vector_inl_embedding p K n (β := β) den) hD j hj).2
  exact poly_eval_hypothesis p K n (α ⊕ β) β (rel p K n den num) l (-witt_vector_char_poly_partial_sum n (witt_vector_inl_embedding p K n (β := β) den)) 1
    (((n : ℝ) - 1) * c) morphism_evaluation_at_points j hj

end bounded_height_framework.height_bound_implications.derivation_on_polynomial_ring

end

end
