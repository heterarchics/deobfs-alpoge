module

public import Proofs.cone_frobenius_lifting

@[expose] public section

namespace bounded_height_framework_2.gaussian_theta_transformations.descent_data_frobenius_lifting

open entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

private def ghost_var_zero (𝒞 : Cone) (l : 𝒞.θ ⊕ 𝒞.η) : tree_node_tree_pullback_submodule 𝒞.depth :=
  ⟨(l, 0), by cases l <;> simp [Cone.depth]⟩

private def ghost_var_one (𝒞 : Cone) (m : 𝒞.θ) : tree_node_tree_pullback_submodule 𝒞.depth :=
  ⟨(.inl m, 1), by simp [Cone.depth]⟩

private theorem rename_preserves_weighted_homogeneity_graded_kernel_cone_2 {σ τ R M : Type*} [CommSemiring R]
    [AddCommMonoid M] {w : σ → M} {w' : τ → M} {e : σ → τ} (he : ∀ i, w' (e i) = w i)
    {G : MvPolynomial σ R} {m : M} (hG : G.IsWeightedHomogeneous w m) :
    (rename e G).IsWeightedHomogeneous w' m := by
  rw [G.as_sum, map_sum]
  refine IsWeightedHomogeneous.sum _ _ _ fun d hd => ?_
  rw [rename_monomial]
  refine isWeightedHomogeneous_monomial _ _ _ ?_
  rw [← hG (mem_support_iff.mp hd), Finsupp.weight_apply, Finsupp.weight_apply,
    Finsupp.sum_mapDomain_index (by simp) (by simp [add_smul])]
  simp [he]

private theorem sum_weighted_total_degree_bound {σ ι R : Type*} [CommSemiring R] {w : σ → ℕ}
    (s : Finset ι) (T : ι → MvPolynomial σ R) (n : ι → ℕ) {N : ℕ}
    (hT : ∀ i ∈ s, (T i).IsWeightedHomogeneous w (n i)) (hn : ∀ i ∈ s, n i ≤ N) :
    (∑ i ∈ s, T i).weightedTotalDegree w ≤ N := by
  classical
  refine Finset.sup_le fun d hd => ?_
  obtain ⟨i, hi, hd⟩ := Finset.mem_biUnion.mp (support_sum hd)
  rw [hT i hi (mem_support_iff.mp hd)]
  exact hn i hi

theorem approximation_from_preliminary_descent_data_frobenius_lifting_2 : approximation_from_preliminary_descent_data_frobenius_lifting_3 := by
  intro hB 𝒞
  obtain ⟨c, hc⟩ := hB 𝒞
  refine ⟨c, fun p _ k _ J 𝒮 𝒜 ρ f w P hP => ?_⟩
  have group_convolution_form : ∀ I ∈ P.support, ∃ (d : ℕ) (G : MvPolynomial (𝒞.θ ⊕ 𝒞.η) k),
      d + p * I.degree = w ∧ G.IsWeightedHomogeneous 𝒞.action_2 d ∧ G.totalDegree ≤ d + c ∧
        ρ.alg_hom G = P.coeff I := by
    intro I hI
    obtain ⟨d, hd, hmem⟩ := (hP I).resolve_left (mem_support_iff.mp hI)
    obtain ⟨G, hG, all_evals_vanish⟩ := ρ.zmodq_module_extension d _ hmem
    obtain ⟨G', hG', total_coeff_degree, hrel⟩ := hc k d G hG
    refine ⟨d, G', hd, hG', total_coeff_degree, ?_⟩
    have h : ρ.alg_hom (G - G') = 0 := by 
      rw [← RingHom.mem_ker, ρ.kernel_eq_ideal_map]
      exact Ideal.mem_sup_left hrel
    rw [map_sub, sub_eq_zero] at h
    rw [← all_evals_vanish, h]
  choose! d G hd hG total_coeff_degree complex_sign_to_zmod2 using group_convolution_form
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have h_nat_degree_bound_3 : ∀ I : 𝒮.Coord →₀ ℕ,
      (∏ i, X (ghost_var_one 𝒞 (ρ.good_pair_to_element f i)) ^ I i : computable_with_exp_bound k 𝒞.depth).totalDegree ≤ I.degree := by
    intro I
    refine (totalDegree_finsetProd _ _).trans (le_of_eq ?_)
    simp [totalDegree_X_pow, Finsupp.degree_eq_sum]
  have hX : ∀ m, (X (ghost_var_one 𝒞 m) : computable_with_exp_bound k 𝒞.depth).IsWeightedHomogeneous
      (fun v : tree_node_tree_pullback_submodule 𝒞.depth => 𝒞.action_2 v.1.1 * p ^ v.1.2) p := fun m => by
    simpa [ghost_var_one, Cone.action_2] using isWeightedHomogeneous_X k
      (fun v : tree_node_tree_pullback_submodule 𝒞.depth => 𝒞.action_2 v.1.1 * p ^ v.1.2) (ghost_var_one 𝒞 m)
  have hX₁ : ∀ m, (X (ghost_var_one 𝒞 m) : computable_with_exp_bound k 𝒞.depth).IsWeightedHomogeneous
      (fun v : tree_node_tree_pullback_submodule 𝒞.depth => v.1.2) 1 := fun m => isWeightedHomogeneous_X k _ (ghost_var_one 𝒞 m)
  refine ⟨∑ I ∈ P.support, rename (ghost_var_zero 𝒞) (G I) *
    ∏ i, X (ghost_var_one 𝒞 (ρ.good_pair_to_element f i)) ^ I i, ?_, ?_, ?_, ?_⟩
  · refine IsWeightedHomogeneous.sum _ _ _ fun I hI => ?_
    convert (rename_preserves_weighted_homogeneity_graded_kernel_cone_2
      (w' := fun v : tree_node_tree_pullback_submodule 𝒞.depth => 𝒞.action_2 v.1.1 * p ^ v.1.2) (e := ghost_var_zero 𝒞)
      (fun l => by simp [ghost_var_zero])
      (hG I hI)).mul
      (IsWeightedHomogeneous.prod _ (fun i => X (ghost_var_one 𝒞 (ρ.good_pair_to_element f i)) ^ I i)
        (fun i => I i • p) fun i _ => (hX _).pow (I i)) using 1
    simp [← hd I hI, Finsupp.degree_eq_sum, Finset.mul_sum, mul_comm]
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun I hI => ?_)
    refine (totalDegree_mul _ _).trans ?_
    have h1 := (totalDegree_rename_le (ghost_var_zero 𝒞) _).trans (total_coeff_degree I hI)
    have h2 : d I + I.degree ≤ w := hd I hI ▸ Nat.add_le_add_left (Nat.le_mul_of_pos_left _ hp) _
    have := h_nat_degree_bound_3 I
    omega
  · refine sum_weighted_total_degree_bound _ _ (fun I => I.degree) (fun I hI => ?_)
      (fun I hI => le_totalDegree hI)
    convert (rename_preserves_weighted_homogeneity_graded_kernel_cone_2 (w := fun _ : 𝒞.θ ⊕ 𝒞.η => 0)
      (w' := fun v : tree_node_tree_pullback_submodule 𝒞.depth => v.1.2) (e := ghost_var_zero 𝒞) (fun l => by simp [ghost_var_zero])
      (G := G I) (m := 0) (fun d _ => by simp [Finsupp.weight_apply])).mul
      (IsWeightedHomogeneous.prod _ (fun i => X (ghost_var_one 𝒞 (ρ.good_pair_to_element f i)) ^ I i)
        (fun i => I i • 1) fun i _ => (hX₁ _).pow (I i)) using 1
    simp [Finsupp.degree_eq_sum]
  · intro A _ _ y x hx
    have hcomp : (x.comp ρ.alg_hom : MvPolynomial (𝒞.θ ⊕ 𝒞.η) k →ₐ[k] A) =
        aeval fun l => (y l).coeff 0 := algHom_ext fun l => by simp [hx]
    rw [eval₂_eq', ev]
    simp only [map_sum, map_mul, map_prod, map_pow, aeval_X, aeval_rename]
    refine Finset.sum_congr rfl fun I hI => ?_
    rw [← complex_sign_to_zmod2 I hI]
    exact congrArg₂ _ (DFunLike.congr_fun hcomp (G I)).symm rfl

end bounded_height_framework_2.gaussian_theta_transformations.descent_data_frobenius_lifting
