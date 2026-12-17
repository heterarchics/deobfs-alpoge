import Proofs.valuation_lattice_reduction_2

namespace bounded_height_framework.reduced_basis_valuation.lattice_reduction_core

open scoped Classical NNReal

theorem implication_chain_prop_conclusion : prop_hypothesis_chain_six := by
  intro cl ad convolution_shift_identity_witt_vector_measure instance_schmidt_bass_valuation_theory_3 bu L Ω F _ _ _ _ _ _ t ht hg C b ⟨S, M, hM, _, triv⟩
  obtain ⟨a2, -, ⟨r, e, he, li, inv, rat, -⟩, -⟩ := bu L Ω F t ht hg C 2 le_rfl
  obtain ⟨g, c, exponent_q_P, hon⟩ := (ad.degree L Ω t ht F F F).lift_relation_to_base_field C.N (C.ν 2) r e b li rat (he ▸ a2.1 b)
  have poly_ring : ∀ γ (a : Ω) f, C.ρ γ (a • f) = γ a • C.ρ γ f := fun γ a f => by
    rw [Algebra.smul_def, map_mul, C.aeval_intertwining, Algebra.smul_def]
  have lie_action_trivial_implies_in_group : ∀ (γ : Ω ≃ₐ[C.N.1] Ω), ∀ a ∈ C.N.1, γ a = a := fun γ a ha => γ.commutes ⟨a, ha⟩
  have projection_preserves_inverse : ∀ γ i, C.ρ γ (∑ j, g i j • e j) = ∑ j, g i j • e j := fun γ i => by
    simp only [map_sum, poly_ring, inv, lie_action_trivial_implies_in_group γ _ (exponent_q_P _ _)]
  have pm : ∀ i, ∑ j, g i j • e j ∈ C.X.R 2 0 := fun i =>
    he ▸ Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  generalize hp : (fun i => ∑ j, g i j • e j) = p' at *
  replace hp := fun i => congrFun hp i
  simp only [hp] at hon projection_preserves_inverse pm
  have h_rho_comm : ∀ γ f, C.ρ γ (C.X.D f) = C.X.D (C.ρ γ f) := fun γ f => by
    let δ : Derivation Ω F F := Derivation.mk'
      { toFun := fun f => (C.ρ γ).symm (C.X.D (C.ρ γ f))
        map_add' := by simp
        map_smul' := fun a f => (C.ρ γ).injective (by simp [poly_ring]) } (by simp)
    have := congrArg (fun D : Derivation Ω F F => D f) (cl.derivation_scaling_value Ω F C.X.D δ _ C.X.hD)
    exact ((C.ρ γ).symm_apply_eq.1 (by simpa [δ, C.fix, C.X.hD] using this)).symm
  have one : ∀ γ : Ω ≃ₐ[C.N.1] Ω, b.row_op_closed_property γ b → ∀ j, b.1 (γ (c j) - c j) < b.1 (c j) := fun γ hγ j => by
    have h1 := (orthonormal_basis_norm_bound hon).1 j
    rw [derivation_interpolation_data.ν, (instance_schmidt_bass_valuation_theory_3 L Ω F t ht hg C.X b S M hM).2.2.2.1 2 (by omega) _ (Submodule.smul_mem _ _ (pm j))] at h1
    obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup _ (Finset.univ_nonempty_iff.2 S.pos)
      fun i => M.minimal_bound_implies_main C.X 2 i (c j • p' j)
    rw [hi, reduction_problem_data.minimal_bound_implies_main] at h1
    have z0 := (convolution_shift_identity_witt_vector_measure.vertex L Ω F t ht C.X b S M hM.pre i).2.2
    have h2 := triv γ hγ i _ h1.le
    have h3 := (hM.shift_deriv i (node_image C.X (C.X.D (M.z i))⁻¹) (by simp) (by simp [z0]) _).trans_lt
      (triv γ hγ i _ (hM.frame i).1)
    rw [map_div₀ (C.ρ γ), map_zpow₀, poly_ring, projection_preserves_inverse, h_rho_comm] at h2
    rw [derivation_add_mul_simp, map_sub, mul_sub, inv_mul_cancel₀ z0] at h3
    obtain ⟨u, hu⟩ : ∃ u, C.X.D (C.ρ γ (M.z i)) = C.X.D (M.z i) * u := ⟨_, (mul_inv_cancel_left₀ z0 _).symm⟩
    rw [hu, inv_mul_cancel_left₀ z0] at h3
    have u1 : M.v i u = 1 := by simpa using (M.v i).map_one_add_of_lt h3
    have u0 : u ≠ 0 := fun h => by simp [h] at u1
    have e1 : (γ (c j) - c j) • (p' j / C.X.D (M.z i) ^ (2 : ℤ)) =
        u ^ 2 * (γ (c j) • p' j / (C.X.D (M.z i) * u) ^ (2 : ℤ) - c j • p' j / C.X.D (M.z i) ^ (2 : ℤ)) +
          (u - 1) * (u + 1) * (c j • p' j / C.X.D (M.z i) ^ (2 : ℤ)) := by
      simp only [Algebra.smul_def, map_sub, zpow_ofNat]
      field_simp
      ring
    have h4 : M.v i ((γ (c j) - c j) • (p' j / C.X.D (M.z i) ^ (2 : ℤ))) < 1 := by
      rw [e1]
      refine (M.v i).map_add_lt (by rw [map_mul, map_pow, u1, ← hu]; simpa using h2) ?_
      rw [map_mul, h1, mul_one, map_mul]
      exact mul_lt_one_of_nonneg_of_lt_one_left (by simp) h3 ((M.v i).map_add_le u1.le (by simp))
    rw [← h1, smul_div_assoc, hM.tocompatible_valuation_axioms.val_smul_valuation_order_reduction, hM.tocompatible_valuation_axioms.val_smul_valuation_order_reduction] at h4
    exact lt_of_mul_lt_mul_right h4 (by simp)
  have mean := ad.mean L Ω t ht
  obtain ⟨u0, ⟨w, h_integrability, hw⟩, -⟩ := mean.pair_AD_satisfies C.N b
  obtain ⟨N', -, cN, -⟩ := mean.level C.N (Finset.univ.image c)
  obtain ⟨m, u, ζ, γ, m0, hu, hζ, hγ, delta_2, -, affine_ratio_map, -⟩ := mean.chain_from_atTop_convergence C.N N' b w h_integrability hw
  have kronecker_delta_index : w ≠ 0 := fun h => by simp [← hw, h, neg_log] at u0
  have u0 : u ≠ 0 := fun h => kronecker_delta_index (by rw [← hu, h, zero_pow m0.ne'])
  have ex : ∀ j, ∃ a ∈ C.N.1, a ≠ 0 ∧ b.1 a = b.1 (c j) := fun j => by
    have c0 : b.1 (c j) ≠ 0 := (lt_of_le_of_lt (by simp) (one γ hγ j)).ne'
    obtain ⟨k, hk⟩ := affine_ratio_map _ (cN (c j) (by simp))
    have bu : b.1 (u ^ k) ≠ 0 := (map_ne_zero _).2 (zpow_ne_zero k u0)
    rw [← valuation_mul_pow, ← map_zpow₀] at hk
    have e1 : b.1 (u ^ k) = b.1 (c j) := le_antisymm ((valuation_antitone_reduced_basis_valuation_3 c0 bu).1 hk.le) ((valuation_antitone_reduced_basis_valuation_3 bu c0).1 hk.ge)
    obtain ⟨ε, hε⟩ : ∃ ε, c j = u ^ k * ε := ⟨_, (mul_inv_cancel_left₀ (zpow_ne_zero k u0) _).symm⟩
    have h_radius_5 : b.1 ε = 1 := mul_left_cancel₀ bu (by rw [← map_mul, ← hε, mul_one, e1])
    obtain ⟨l, hl⟩ := mean.residue b ε h_radius_5.le
    have relative_measure_of_cell_submodule : l ≠ 0 := fun h => by simp [h, h_radius_5] at hl
    have hl' : witt_congruence_pair b.1 (γ ε) l := by
      rw [hγ, map_sub, show γ (algebraMap L Ω l) = _ from γ.commutes (algebraMap L C.N.1 l)] at hl
      exact hl
    have h1 := one γ hγ j
    rw [← e1, hε, map_mul, map_zpow₀ γ, delta_2, mul_zpow, ← map_zpow₀, mul_comm _ (u ^ k), mul_assoc, ← mul_sub,
      map_mul, mul_lt_iff_lt_one_right (pos_iff_ne_zero.2 bu)] at h1
    have h2 : ζ ^ k * l - l = 0 := (((valuation_map_algebra_map _).mul hl').sub_2 hl).unique_2 (by simpa [witt_congruence_pair] using h1)
    obtain ⟨s, rfl⟩ := (hζ.zpow_eq_one_iff_dvd k).1 (mul_left_cancel₀ relative_measure_of_cell_submodule (by linear_combination h2))
    exact ⟨w ^ s, zpow_mem h_integrability s, zpow_ne_zero _ kronecker_delta_index, by rw [← e1, zpow_mul, zpow_natCast, hu]⟩
  choose a linear_factor_bound_expression_positivity a0 ha using ex
  have c0 : ∀ j, c j ≠ 0 := fun j h => a0 j (by simpa [h] using ha j)
  have h_eigen : orthogonal_basis b.1 (C.ν 2 b) fun j => a j • p' j := fun x => by
    have := hon fun j => x j * a j / c j
    simp only [smul_smul, div_mul_cancel₀ _ (c0 _), map_div₀, map_mul, ha,
      mul_div_cancel_right₀ _ ((map_ne_zero b.1).2 (c0 _))] at this ⊢
    exact this
  refine ⟨r, _, ?_, h_eigen, fun γ j => by rw [poly_ring, projection_preserves_inverse, lie_action_trivial_implies_in_group γ _ (linear_factor_bound_expression_positivity j)]⟩
  have : FiniteDimensional Ω (C.X.R 2 0) := cl.h_finite_dim_7 _ _ _
  refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.2 ?_) ?_
  · rintro _ ⟨j, rfl⟩
    exact Submodule.smul_mem _ _ (pm j)
  · rw [← he, finrank_span_eq_card li, finrank_span_eq_card (Fintype.linearIndependent_iff.2 fun x hx j => ?_)]
    have h1 := (orthonormal_basis_norm_bound h_eigen).2 x j
    have h2 := h_eigen 0
    simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, map_zero] at h2
    rw [hx, h2] at h1
    simpa using h1.trans (Finset.sup_le fun _ _ => le_rfl)

end bounded_height_framework.reduced_basis_valuation.lattice_reduction_core
