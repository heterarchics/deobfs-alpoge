module
public import Proofs.witt_cone_weighted_degree
public import Proofs.trivial_cone_extension

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations.equal_sums_powers_main

open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial descent_data_frobenius_lifting.polynomial_formal_smoothness

theorem homogeneous_coefficient_property {p : ℕ} [Fact p.Prime] {k D : Type} [Field k]
    (x : D → tree_truncation_data p (trivial_cone_instance.θ ⊕ trivial_cone_instance.η) k) (g w : ℕ)
    (hx : ∀ j, (x j (.inl ())).coeff 0 ^ w ≠ 0) :
    trivial_cone_instance.cone_evaluation_cross_scale_structure x g w fun _ => rename (ghost_var_zero trivial_cone_instance) (X (.inl ()) ^ w) where
  homogeneous _ := rename_preserves_weighted_homogeneity_graded_kernel_cone_3 p <| by
    simpa [Cone.action_2] using (isWeightedHomogeneous_X k trivial_cone_instance.action_2 (.inl ())).pow w
  iterate_monotone_exponent _ := by
    refine le_trans (Finset.sup_le fun d hd => ?_) (Nat.zero_le g)
    exact (rename_is_weighted_homogeneous_zero _ (mem_support_iff.mp hd)).le
  exists_ne_zero j := ⟨(), (eval_rename_eq_aeval_coeff_zero (𝒞 := trivial_cone_instance) (x j) _).trans_ne (by
    simpa only [map_pow, aeval_X] using hx j)⟩
  cross _ _ _ _ _ _ _ := rfl
  scale _ _ _ y _ _ t ht := by
    refine (eval_rename_eq_aeval_coeff_zero (𝒞 := trivial_cone_instance) _ _).trans
      (Eq.trans ?_ (eval_rename_eq_aeval_coeff_zero (𝒞 := trivial_cone_instance) y _).symm)
    simp only [witt_unit_coeff_zero_mul ht]

theorem bounded_size_condition_at_one : trivial_cone_instance.bounded_size_condition 1 := by
  have house_one_le_one_house_function_and_theta_polynomials : ∀ a, |(1 : MvPolynomial (trivial_cone_instance.θ ⊕ trivial_cone_instance.η) ℤ).coeff a| ≤ ((1 : ℕ) : ℤ) := by
    intro a
    rw [coeff_one]
    split_ifs <;> simp
  refine ⟨∅, Empty.elim, by simp, by simp, by simp, fun y => y.elim, by simp, by simp, by simp,
    by simp, fun y => y.elim, by simp, fun _ => ⟨by simp, house_one_le_one_house_function_and_theta_polynomials⟩, fun _ => ⟨by simp, house_one_le_one_house_function_and_theta_polynomials⟩,
    fun _ i => by simp⟩

theorem trivial_case_graded_kernel_cone (g : ℕ) : trivial_cone_instance.cone_witt_vector_condition g 0 0 fun _ => 0 := by
  intro d p _ _ x _
  have h := homogeneous_coefficient_property x g 0 (by simp)
  exact ⟨_, fun f => ⟨by simpa using h.homogeneous f, by simp, h.iterate_monotone_exponent f⟩, h.exists_ne_zero,
    fun S _ _ y hy => ⟨h.cross S y hy, h.scale S y hy⟩⟩

theorem negation_at_one (g : ℕ) (p₀ : ℕ → ℕ) :
    ¬ trivial_cone_instance.cone_witt_vector_condition g 0 1 p₀ := by
  intro h
  obtain ⟨p, hp, hprime⟩ := Nat.exists_infinite_primes (p₀ 1 + 1)
  have : Fact p.Prime := ⟨hprime⟩
  obtain ⟨P, hP, kernel_nonzero, -⟩ := h 1 p hp (fun _ _ => 0)
    fun _ => ⟨fun G hG => by rw [Ideal.mem_bot.1 hG, map_zero], (), by simp⟩
  obtain ⟨f, hf⟩ := kernel_nonzero 0
  refine hf ?_
  have h0 : (P f).coeff 0 = 0 := by
    by_contra hc
    simpa using (hP f).1 hc
  have hz : (fun v : tree_node_tree_pullback_submodule trivial_cone_instance.depth =>
      (0 : WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)).coeff v.1.2) = fun _ => 0 := by
    funext v
    simp
  rw [ev, hz, aeval_zero', constantCoeff_eq, h0, map_zero]

end bounded_height_framework.gaussian_theta_transformations.equal_sums_powers_main
