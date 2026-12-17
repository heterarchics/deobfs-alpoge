module
public import Proofs.weighted_homogeneous_reduction_2

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations.equal_sums_powers_main

open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

private theorem cone_weight_zero_factorization {𝒞 : Cone} {p : ℕ} (hp : 0 < p)
    {v : tree_node_tree_pullback_submodule 𝒞.depth} (boolean_component_weight : 𝒞.action_2 v.1.1 * p ^ v.1.2 = 0) :
    ∃ y, 𝒞.wt y = 0 ∧ v = ghost_var_zero 𝒞 (.inr y) := by
  rcases cone_depth_classification v with ⟨l | y, rfl⟩ | ⟨m, rfl⟩
  · simp [ghost_var_zero, Cone.action_2] at boolean_component_weight
  · exact ⟨y, by simpa [ghost_var_zero, Cone.action_2] using boolean_component_weight, rfl⟩
  · simp [ghost_var_one, Cone.action_2, hp.ne'] at boolean_component_weight

theorem up_embedding_equals_lift_of_equiv : main_implication_chain_1_graded_kernel_cone := by
  classical
  intro h_integral sep_implies_finite 𝒞 c ⟨q, hq, hc⟩ p _ k D _ x g w P hx hP
  have hp : 0 < p := (Fact.out : p.Prime).pos
  let option_elim_nat : tree_node_tree_pullback_submodule 𝒞.depth → Polynomial ℤ :=
    fun v => Sum.elim (fun _ => 1) (fun y => (q y).map constantCoeff) v.1.1
  let s := (Finset.univ.filter (𝒞.wt · = 0)).image fun y => ghost_var_zero 𝒞 (.inr y)
  have hs : ∀ v : tree_node_tree_pullback_submodule 𝒞.depth, 𝒞.action_2 v.1.1 * p ^ v.1.2 = 0 →
      v ∈ s ∧ (option_elim_nat v).Monic ∧ v.1.2 = 0 := by
    intro v boolean_component_weight
    obtain ⟨y, hy, rfl⟩ := cone_weight_zero_factorization hp boolean_component_weight
    exact ⟨Finset.mem_image_of_mem _ (by simpa using hy), (hq y hy).1.map _, rfl⟩
  choose P' hhom total_coeff_degree h_pos_zero_two complex_sign_to_zmod2 using fun f =>
    h_integral _ k _ (fun v => v.1.2) option_elim_nat s hs w (P f) (hP.homogeneous f)
  have hsum : ∑ v ∈ s, (option_elim_nat v).natDegree ≤ c := by
    simp only [s]
    rw [Finset.sum_image fun _ _ _ _ h => Sum.inr_injective (cone_depth_inl_injective 𝒞 h)]
    exact (Finset.sum_le_sum fun y _ => Polynomial.natDegree_map_le).trans hc
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ (S : Type) [CommRing S] [Algebra k S] (y : tree_truncation_data p (𝒞.θ ⊕ 𝒞.η) S),
      (∀ G ∈ 𝒞.I, aeval (fun l => (y l).coeff 0) G = 0) →
        ∀ f, ev k _ y (P' f) = ev k _ y (P f) := by
    intro S _ _ y hy f
    rw [ev]
    refine complex_sign_to_zmod2 f S _ fun v boolean_component_weight => ?_
    obtain ⟨z, hz, rfl⟩ := cone_weight_zero_factorization hp boolean_component_weight
    exact sep_implies_finite 𝒞 z (q z) hz (hq z hz).2 S _ hy
  have existence_special_eigenvector : ∀ (S : Type) [CommRing S] (y : tree_truncation_data p (𝒞.θ ⊕ 𝒞.η) S), 𝒞.cone_good_point y →
      ∀ G ∈ 𝒞.I, aeval (fun l => (y l).coeff 0) G = 0 :=
    fun _ _ _ hy G hG => aeval_coeff_zero_vanishing_graded_kernel_cone (hy.1 G hG)
  refine ⟨P', ⟨hhom, fun f => (h_pos_zero_two f).trans (hP.iterate_monotone_exponent f), fun j => ?_, ?_, ?_⟩,
    fun f => (total_coeff_degree f).trans (Nat.add_le_add_left hsum w)⟩
  · obtain ⟨f, hf⟩ := hP.exists_ne_zero j
    exact ⟨f, by rwa [homogeneous_form_eval_diophantine_approximation_main_2 k (x j) (existence_special_eigenvector k _ (hx j))]⟩
  · intro S _ _ y hy f f'
    rw [homogeneous_form_eval_diophantine_approximation_main_2 S y (existence_special_eigenvector S y hy), homogeneous_form_eval_diophantine_approximation_main_2 S y (existence_special_eigenvector S y hy)]
    exact hP.cross S y hy f f'
  · intro S _ _ y hy f t ht
    rw [homogeneous_form_eval_diophantine_approximation_main_2 S _ (by simpa only [witt_unit_coeff_zero_mul ht] using existence_special_eigenvector S y hy), homogeneous_form_eval_diophantine_approximation_main_2 S y (existence_special_eigenvector S y hy)]
    exact hP.scale S y hy f t ht

end bounded_height_framework.gaussian_theta_transformations.equal_sums_powers_main
