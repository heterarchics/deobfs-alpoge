module

public import Proofs.weighted_homogeneous_reduction_2

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations.equal_sums_powers_main

open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

variable {𝒞 : Cone} {k : Type} [CommRing k]

private def linear_form_to_mv_polynomial (c : 𝒞.θ → k) : MvPolynomial (𝒞.θ ⊕ 𝒞.η) k :=
  ∑ a, C (c a) * X (.inl a)

private theorem linear_poly_weighted_homogeneous (c : 𝒞.θ → k) :
    (linear_form_to_mv_polynomial c).IsWeightedHomogeneous 𝒞.action_2 1 :=
  IsWeightedHomogeneous.sum _ _ _ fun a _ => by
    have h := (isWeightedHomogeneous_C 𝒞.action_2 (c a)).mul
      (isWeightedHomogeneous_X k 𝒞.action_2 (.inl a))
    rw [zero_add] at h
    exact h

private theorem aeval_linear_poly_evaluation {A : Type} [CommRing A] [Algebra k A] (c : 𝒞.θ → k)
    (z : 𝒞.θ ⊕ 𝒞.η → A) : aeval z (linear_form_to_mv_polynomial c) = ∑ a, c a • z (.inl a) := by
  simp [linear_form_to_mv_polynomial, Algebra.smul_def]

theorem nonvanishing_implies_degree_increment : main_implication_chain_3_graded_kernel_cone := by
  intro term_dpdddv 𝒞 p _ k D _ _ _ x g w m P hx hP
  obtain ⟨c, hc⟩ := term_dpdddv k 𝒞.θ D (fun _ => k) (fun j a => (x j (.inl a)).coeff 0)
    fun j h => (hx j).elim fun a ha => ha (congrFun h a)
  set L := rename (ghost_var_zero 𝒞) (linear_form_to_mv_polynomial c)
  have hL {S : Type} [CommRing S] [Algebra k S] (y : tree_truncation_data p (𝒞.θ ⊕ 𝒞.η) S) :
      ev k 𝒞.depth y L = ∑ a, c a • (y (.inl a)).coeff 0 := by
    rw [eval_rename_eq_aeval_coeff_zero, aeval_linear_poly_evaluation]
  refine ⟨fun f => L ^ m * P f, ⟨fun f => ?_, fun f => ?_, fun j => ?_, ?_, ?_⟩⟩
  · rw [add_comm]
    simpa using ((rename_preserves_weighted_homogeneity_graded_kernel_cone_3 p
      (linear_poly_weighted_homogeneous c)).pow m).mul (hP.homogeneous f)
  · exact (weighted_degree_mul_constant_homogeneous
      (by simpa using (rename_is_weighted_homogeneous_zero _).pow m) _).trans
      (hP.iterate_monotone_exponent f)
  · obtain ⟨f, hf⟩ := hP.exists_ne_zero j
    exact ⟨f, by rw [map_mul, map_pow, hL]; exact mul_ne_zero (pow_ne_zero _ (hc j)) hf⟩
  · intro S _ _ y hy f f'
    simp only [map_mul, map_pow]
    rw [mul_left_comm, hP.cross S y hy f f', mul_left_comm]
  · intro S _ _ y hy f t ht
    simp only [map_mul, map_pow, hL, witt_unit_coeff_zero_mul ht, hP.scale S y hy f t ht]

end bounded_height_framework.gaussian_theta_transformations.equal_sums_powers_main
