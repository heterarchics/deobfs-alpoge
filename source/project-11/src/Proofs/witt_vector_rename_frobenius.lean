import Proofs.eval_submodule_relations
import Proofs.weight_filtration_properties
import Proofs.witt_vector_valuation_rename

section

noncomputable section

namespace multivariate_polynomial_homogeneous.witt_vector_polynomial_bounds

open entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial multivariate_polynomial_homogeneous.graded_ideal_witt_constructions
open entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.witt_filtration_valuation_bound (reindex_dependency_map ev_rename_map_commute witt_vector_map_rename_coeff witt_vector_rename_preserves_valuation_bound
  witt_vector_finsupp_map_domain_valuation witt_vector_single_valuation)
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_2)

section Renaming

variable {p : ℕ} {ι κ : Type} {dep : ι → ℕ} {h_dep : κ → ℕ} {K : Type} [CommRing K]
  {S : Type} [CommRing S] [Algebra K S]

private theorem ev_rename_composition (φ : κ → ι) (h : ∀ k, h_dep k = dep (φ k)) (z : witt_vector_family p ι S) :
    ev K h_dep (fun k => z (φ k)) = (ev K dep z).comp (rename (reindex_dependency_map φ h)) :=
  MvPolynomial.algHom_ext fun _ => by simp only [AlgHom.comp_apply, rename_X, ev_witt_X_is_coeff]; rfl

private theorem rename_preserves_membership_root_height_bound_homogenization (φ : κ → ι) (h : ∀ k, h_dep k = dep (φ k)) {ω : ι → ℝ} {γ : ℝ}
    {Q : computable_with_exp_bound K h_dep} (hQ : Q ∈ weight_ge_submodule_graded_ideal_witt_constructions_2 p h_dep K (fun k => ω (φ k)) γ) :
    rename (reindex_dependency_map φ h) Q ∈ weight_ge_submodule_graded_ideal_witt_constructions_2 p dep K ω γ := by
  classical
  intro a ha
  obtain ⟨b, rfl, hb⟩ := coeff_rename_ne_zero _ _ _ (mem_support_iff.1 ha)
  change γ ≤ field_extension_degree p ω _
  rw [witt_vector_finsupp_map_domain_valuation]
  exact hQ (mem_support_iff.2 hb)

end Renaming

private theorem frobenius_coeff_zero_power (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (r m : ℕ)
    (f : MvPolynomial (bounded_height_framework.height_bound_monomial_system.index_type_convenience r) ℤ) :
    map_stab p (constant_dim_single_value r m) K (map (Int.castRingHom K) f) =
      (aeval (teichm_ller_lift p (constant_dim_single_value r m) K) f).coeff 0 ^ p ^ m := by
  have : CharP (computable_with_exp_bound K (constant_dim_single_value r m)) p :=
    charP_of_injective_algebraMap (MvPolynomial.C_injective _ K) p
  have : ExpChar (computable_with_exp_bound K (constant_dim_single_value r m)) p := ExpChar.prime Fact.out
  have h : (map_stab p (constant_dim_single_value r m) K).toRingHom.comp (map (Int.castRingHom K)) =
      (iterateFrobenius (computable_with_exp_bound K (constant_dim_single_value r m)) p m).comp
        (WittVector.constantCoeff.comp (aeval (teichm_ller_lift p (constant_dim_single_value r m) K)).toRingHom) :=
    MvPolynomial.ringHom_ext (fun a => by rw [eq_intCast C a, map_intCast, map_intCast]) fun l => by
      simp only [RingHom.coe_comp, Function.comp_apply, map_X, AlgHom.toRingHom_eq_coe,
        AlgHom.coe_toRingHom, aeval_X, iterateFrobenius_def, map_stab, Nat.add_sub_cancel]
      rfl
  have := RingHom.congr_fun h f
  simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
    AlgHom.coe_toRingHom, iterateFrobenius_def] at this
  exact this

theorem frobenius_image_in_ideal (p : ℕ) [Fact p.Prime] (r m k : ℕ) (j : Fin 7) (hk : 1 ≤ k) :
    map_stab p (constant_dim_single_value r m) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (map (Int.castRingHom _) (bounded_height_framework.height_bound_monomial_system.rel r j)) ∈
      evaluation_submodule_from_relations p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) r m k := by
  have : CharP (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)).injective p
  let v : tree_node_tree_pullback_submodule fun _ : Fin 7 => m + 1 := ⟨(j, 0), Nat.succ_pos m⟩
  have hsupp : (X v ^ p ^ m : computable_with_exp_bound (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : Fin 7 => m + 1).support =
      {Finsupp.single v (p ^ m)} :=
    support_X_pow v _
  have total_coeff_degree : field_extension_degree p 1 (Finsupp.single v (p ^ m)) = 1 := by
    have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
    rw [witt_vector_single_valuation, monomial_weight]
    simp [v, pow_succ]
    field_simp
  refine Submodule.mem_map.2 ⟨X v ^ p ^ m, Submodule.mem_inf.2 ⟨?_, ?_⟩, ?_⟩
  · refine (mem_closed_superlevel_iff (p := p)).2 fun a ha => ?_
    rw [hsupp, Finset.mem_singleton] at ha
    rw [ha, total_coeff_degree]
  · refine (mem_closed_sublevel_iff (p := p)).2 fun a ha => ?_
    rw [hsupp, Finset.mem_singleton] at ha
    rw [ha, total_coeff_degree]
    exact_mod_cast hk
  · rw [frobenius_coeff_zero_power, AlgHom.toLinearMap_apply, map_pow, ev_witt_X_is_coeff]
    rfl

section Copy

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (d r m : ℕ) (i : Fin d)

omit [Fact p.Prime] in
private theorem witt_vector_map_as_rename :
    alg_hom_extend_index p K d r m i = rename (reindex_dependency_map (fun y : bounded_height_framework.height_bound_monomial_system.index_type_convenience r => (y, i)) (h_dep := constant_dim_single_value r m)
      (dep := constant_dim_product_value d r m) fun _ => rfl) :=
  ev_rename_map_commute (p := p) _

private theorem witt_vector_map_commutes_witt_vector_polynomial_bounds_2 (y : bounded_height_framework.height_bound_monomial_system.index_type_convenience r) :
    WittVector.map (alg_hom_extend_index p K d r m i).toRingHom (teichm_ller_lift p (constant_dim_single_value r m) K y) =
      teichm_ller_lift p (constant_dim_product_value d r m) K (y, i) := by
  rw [witt_vector_map_as_rename]
  exact witt_vector_map_rename_coeff _ y

private theorem witt_vector_map_on_teichmuller :
    witt_vector_family.map (alg_hom_extend_index p K d r m i : computable_with_exp_bound K (constant_dim_single_value r m) →+* computable_with_exp_bound K (constant_dim_product_value d r m))
      (eval_map_fin7_relations p K r m) = fun j => eval_map_fin7_product_relations p K d r m (j, i) := by
  funext j
  unfold witt_vector_family.map eval_map_fin7_relations eval_map_fin7_product_relations
  rw [aeval_def, aeval_def, eval₂_comp_left,
    RingHom.ext_int ((WittVector.map _).comp (algebraMap ℤ _)) (algebraMap ℤ _)]
  congr 1
  funext y
  exact witt_vector_map_commutes_witt_vector_polynomial_bounds_2 p K d r m i y

end Copy

theorem witt_map_ideal_bound (p : ℕ) [Fact p.Prime] (d r m k : ℕ) (i : Fin d) :
    (evaluation_submodule_from_relations p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) r m k).map (alg_hom_extend_index p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) d r m i).toLinearMap ≤
      submodule_from_eval_product_at_k p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) d r m k := by
  rintro _ ⟨_, ⟨A, hA, rfl⟩, rfl⟩
  let φ := reindex_dependency_map (fun j : Fin 7 => (j, i)) (h_dep := fun _ : Fin 7 => m + 1)
    (dep := fun _ : Fin 7 × Fin d => m + 1) fun _ => rfl
  refine ⟨rename φ A, ⟨rename_preserves_membership_root_height_bound_homogenization (ω := 1) _ _ hA.1, witt_vector_rename_preserves_valuation_bound (ω := 1) _ hA.2⟩, ?_⟩
  rw [AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply, ev_map_commute,
    witt_vector_map_on_teichmuller, ev_rename_composition (h_dep := fun _ : Fin 7 => m + 1)
    (dep := fun _ : Fin 7 × Fin d => m + 1) (fun j : Fin 7 => (j, i)) (fun _ => rfl),
    AlgHom.comp_apply]

theorem witt_map_frobenius_compat (p : ℕ) [Fact p.Prime] (d r m : ℕ) (i : Fin d)
    (f : MvPolynomial (bounded_height_framework.height_bound_monomial_system.index_type_convenience r) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) :
    alg_hom_extend_index p _ d r m i (map_stab p (constant_dim_single_value r m) _ f) =
      map_stab p (constant_dim_product_value d r m) _ (rename (fun y => (y, i)) f) := by
  have key : (alg_hom_extend_index p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) d r m i).comp (map_stab p (constant_dim_single_value r m) _) =
      (map_stab p (constant_dim_product_value d r m) _).comp (rename fun y => (y, i)) := by
    refine MvPolynomial.algHom_ext fun y => ?_
    rw [AlgHom.comp_apply, AlgHom.comp_apply, rename_X, map_stab, map_stab, aeval_X, aeval_X, map_pow,
      ← witt_vector_map_commutes_witt_vector_polynomial_bounds_2 p _ d r m i y, WittVector.map_coeff]
    rfl
  exact DFunLike.congr_fun key f

theorem witt_map_preserves_membership (p : ℕ) [Fact p.Prime] (d r m : ℕ) (i : Fin d) (τ : bounded_height_framework.height_bound_monomial_system.index_type_convenience r → ℝ) (x :
    ℝ)
    (Q : computable_with_exp_bound (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (constant_dim_single_value r m)) (hQ : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (constant_dim_single_value r m) _ τ x) :
    alg_hom_extend_index p _ d r m i Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (constant_dim_product_value d r m) _ (fun y => τ y.1) x := by
  rw [witt_vector_map_as_rename]
  exact witt_vector_rename_preserves_valuation_bound (ω := fun y : bounded_height_framework.height_bound_monomial_system.index_type_convenience r × Fin d => τ y.1) _ hQ

end multivariate_polynomial_homogeneous.witt_vector_polynomial_bounds
