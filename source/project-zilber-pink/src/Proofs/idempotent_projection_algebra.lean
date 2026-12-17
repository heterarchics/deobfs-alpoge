import Proofs.adjugate_det_spectral

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.spectral_decomposition_core
open Matrix Filter Topology almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.transfer_structure_congruence
variable {n m : ℕ} {L : structure_alt_jac n}

section
variable {K : Type} [Field K] {T : Finset ℤ} {P : ℤ → sq_matrix n K} (h : orthogonal_idempotent_decomposition_spectral_decomposition_core L T P)
include h
theorem orthogonal_idempotent_decomposition_spectral_decomposition_core.P_idempotent (k : ℤ) : P k * P k = P k := by
  by_cases u : k ∈ T
  · conv_rhs => rw [← mul_one (P k), ← h.sum, Finset.mul_sum, Finset.sum_eq_single_of_mem k u fun l _ o => h.weight_equiv_negation k l o.symm]
  · rw [h.off k u, mul_zero]
theorem orthogonal_idempotent_decomposition_spectral_decomposition_core.left (c : ℤ → K) (k : ℤ) : P k * ∑ l ∈ T, c l • P l = c k • P k ∧ (∑ l ∈ T, c l • P l) * P k = c k • P k := by
  rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_eq_single k (fun l _ o => by rw [mul_smul_comm, h.weight_equiv_negation k l o.symm, smul_zero])
    fun u => by rw [h.off k u, zero_mul], Finset.sum_eq_single k (fun l _ o => by rw [smul_mul_assoc, h.weight_equiv_negation l k o, smul_zero])
    fun u => by rw [h.off k u, mul_zero], mul_smul_comm, smul_mul_assoc, h.P_idempotent]
  exact ⟨rfl, rfl⟩
theorem orthogonal_idempotent_decomposition_spectral_decomposition_core.ext {A B : sq_matrix n K} (e : ∀ k l, P k * A * P l = P k * B * P l) : A = B := by
  rw [← mul_one A, ← one_mul A, ← mul_one B, ← one_mul B, ← h.sum]
  simp only [Finset.mul_sum, Finset.sum_mul, e]
theorem orthogonal_idempotent_decomposition_spectral_decomposition_core.property_N {t : K} (t0 : t ≠ 0) : (∑ l ∈ T, t ^ l • P l) * ∑ l ∈ T, t ^ (-l) • P l = 1 ∧ parabolic_automorphism_structure L (∑ l ∈ T, t ^ l • P l) := by
  refine ⟨?_, fun x => h.ext fun k l => ?_⟩
  · rw [Finset.sum_mul, ← h.sum]
    exact Finset.sum_congr rfl fun k _ => by
      rw [smul_mul_assoc, (h.left _ k).1, smul_smul, ← zpow_add₀ t0, add_neg_cancel, zpow_zero, one_smul]
  · rw [← mul_assoc, (h.left _ k).1, mul_assoc (P k), mul_assoc (ad L K _), (h.left _ l).2]
    conv_lhs => rw [← one_mulVec x, ← h.sum]
    simp only [sum_mulVec, smul_mulVec, ad_eq_linear_map, map_sum, map_smul, Finset.mul_sum, Finset.sum_mul, smul_mul_assoc, mul_smul_comm,
      Finset.smul_sum, smul_smul, ← mul_assoc]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases o : k = j + l
    · rw [o, zpow_add₀ t0, mul_comm (t ^ j)]
    · rw [← ad_eq_linear_map, h.commutator_x j l k x o, smul_zero, smul_zero]
theorem orthogonal_idempotent_decomposition_spectral_decomposition_core.to_module_map {H : Set (sq_matrix n K)} : (∀ g ∈ H, step_function_structure_entropy_decomposition_determinant P g) ↔ ∀ k, filter_structure_shift_lift_convexity H (⨅ l < k, LinearMap.ker (P l).mulVecLin) := by
  simp only [filter_structure_shift_lift_convexity, Submodule.mem_iInf, LinearMap.mem_ker, mulVecLin_apply]
  refine ⟨fun f k g u w a l b => ?_, fun f g u k l b => ext_iff_mulVec.2 fun x => ?_⟩
  · rw [← one_mulVec w, ← h.sum, sum_mulVec, mulVec_sum, mulVec_sum]
    refine Finset.sum_eq_zero fun j _ => (lt_or_ge j k).elim (fun o => by rw [a j o, mulVec_zero, mulVec_zero]) fun o => ?_
    rw [mulVec_mulVec, mulVec_mulVec, f g u j l (b.trans_le o), zero_mulVec]
  · rw [← mulVec_mulVec, ← mulVec_mulVec, zero_mulVec]
    exact f k g u _ (fun j o => by rw [mulVec_mulVec, h.weight_equiv_negation j k o.ne, zero_mulVec]) l b
end

theorem main_structural_instance : vanishing_from_boundedness := fun S extract_witness_from_existential_bounded_field_degree_framework D ℓ p y m s T P h f x w k kappa_injective => by
  obtain ⟨c, hc⟩ := ((eventually_all_finset (insert k T)).2 fun l _ => eventually_neg_valuation (P l)).exists
  obtain ⟨B, b⟩ := extract_witness_from_existential_bounded_field_degree_framework D ℓ y m s (c + c)
  obtain ⟨r, A, -, height_zero_real, j, -⟩ := exists_common_denominator_for_two_vectors x x
  have p_adic_prime_nonzero : (ℓ : ℚ_[ℓ]) ≠ 0 := Nat.cast_ne_zero.2 p.out.ne_zero
  have z : (r : ℚ_[ℓ]) • (fun i => (x i : ℚ_[ℓ])) = fun i => (A i : ℚ_[ℓ]) := funext fun k => by
    simpa [cast_vec_int_to_rat] using congrArg (Rat.cast : ℚ → ℚ_[ℓ]) (congrFun j k).symm
  refine (smul_eq_zero.1 ((mulVec_smul _ _ _).symm.trans ?_)).resolve_left (Nat.cast_ne_zero.2 height_zero_real.ne' : (r : ℚ_[ℓ]) ≠ 0)
  rw [z]
  refine norm_le_zero_iff.1 (ge_of_tendsto' (by simpa using (to_transfer_data (ℓ := ℓ)).mul_const ((ℓ : ℝ) ^ (c : ℤ) * B)) fun t : ℕ => ?_)
  obtain ⟨a1, a2⟩ := h.property_N (zpow_ne_zero (t : ℤ) p_adic_prime_nonzero)
  have := ((hc k (Finset.mem_insert_self _ _)).fin_enum_to_poly_ring _).trans (mul_le_mul_of_nonneg_left (b _ ⟨IsUnit.of_mul_eq_one _ a1, a2⟩ (fun g u d => by
    rw [inv_eq_right_inv a1, ← add_sub_cancel 1 g, mul_add, add_mul, mul_one, a1, Finset.mul_sum, Finset.sum_mul]
    refine p_adic_valuation_bound_spectral_decomposition_core.add (padic_matrix_one_map (ℓ := ℓ) ▸ valuation_of_integer_matrix 1) (p_adic_valuation_bound_spectral_decomposition_core.height_sum_le_bounded_arithmetic_instances_3 fun i i_two_ge_one => ?_)
    rw [Finset.sum_mul]
    refine p_adic_valuation_bound_spectral_decomposition_core.height_sum_le_bounded_arithmetic_instances_3 fun l l1 => ?_
    rw [smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul, ← _root_.zpow_mul, ← _root_.zpow_mul, ← zpow_add₀ p_adic_prime_nonzero]
    rcases lt_or_ge l i with o | o
    · rw [mul_sub, sub_mul, f g u i l o, mul_one, h.weight_equiv_negation l i o.ne, sub_zero, smul_zero]
      exact fun _ _ => norm_zero.trans_le (by positivity)
    · refine ((((hc l (Finset.mem_insert_of_mem l1)).mul d).mul (hc i (Finset.mem_insert_of_mem i_two_ge_one))).smul _).mono ?_
      have := mul_nonneg (Int.natCast_nonneg t) (sub_nonneg.2 o)
      push_cast
      linarith) A (j ▸ Submodule.smul_mem _ _ w)) (by positivity))
  rw [mulVec_mulVec, (h.left _ k).1, smul_mulVec, norm_smul, ← _root_.zpow_mul, Padic.norm_p_zpow, neg_neg] at this
  rw [le_inv_mul_iff₀ (pow_pos (one_pos.trans height_one_inv_le_two) t), ← zpow_natCast, ← zpow_natCast]
  exact (mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ height_one_inv_le_two.le (by nlinarith [Int.natCast_nonneg t])) (norm_nonneg _)).trans this
theorem prime_in_base_ring : complex_vanishing_from_base := fun scaling_factor_existence modular_j_invariant_p_integrality_derivatives real_span_lie main_result_diagonalization_polynomial_relations S to_onnf_abbrev p0 D ℓ _ y m j e s T P h f => by
  classical
  obtain ⟨F, θ, f1, f2, l_fixes_vector_c, bracket_mul_vec_commute_phi, bracket_c_a_zero⟩ := scaling_factor_existence ℓ j e (insert 0 ((T ×ˢ Finset.univ).image fun q : _ × _ × _ => P q.1 q.2.1 q.2.2))
  obtain ⟨D₁, ι, Ω, b⟩ := modular_j_invariant_p_integrality_derivatives D F f1 (bracket_mul_vec_commute_phi.natDegree_pos.trans_le Polynomial.natDegree_map_le) f2
  obtain ⟨P₁, h1, h2, h3⟩ := real_span_lie ℓ j D D₁ F ι Ω θ T P b l_fixes_vector_c bracket_mul_vec_commute_phi h fun k x z => bracket_c_a_zero _ (by
    by_cases u : k ∈ T
    · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mk_mem_product u (Finset.mem_univ (x, z))))
    · rw [h.off k u]; exact Finset.mem_insert_self _ _)
  obtain ⟨g1, g2, -⟩ := to_onnf_abbrev D ℓ y m
  obtain ⟨s', d⟩ := g2 _ (one_le_pow_2 (ℓ := ℓ) 2)
  have m' := projection_satisfies_relation (b.hom.2 y m)
  have k : D.minimal_sub_object y ≤ (D₁.minimal_sub_object (map_to_real_x (map_int_to_rat ι) *ᵥ y)).comap (map_int_to_rat ι).mulVecLin := derivation_basis_structure.point_stabilizer_le_submodule ⟨m, fun x u z w => Submodule.mem_comap.2
    ((congrArg (· ∈ D₁.minimal_sub_object _) ((mulVec_mulVec _ _ _).trans ((congrArg (· *ᵥ z) (b.hom.1 x)).trans (mulVec_mulVec _ _ _).symm))).mpr
      (m'.2.1 _ u _ w)), toR_mem_span_toR.2 fun φ => Submodule.mem_comap.2 ((congrArg (· ∈ D₁.minimal_sub_object _) (qlinear_map_matrix_vecMul_commute φ _ y)).mp (toR_mem_span_toR.1 m'.2.2 φ))⟩
  refine h2 _ fun x w => p0 D₁ ℓ _ m'.1 (s ∪ s') T P₁ h1 (fun g₁ ⟨σ, v, a, v1, v2⟩ => ?_) x (Submodule.map_le_iff_le_comap.2 k w)
  · obtain ⟨u, u1, double_submodule_via_product⟩ := d σ fun z w => a z (Finset.mem_union_right _ w)
    obtain ⟨g, l, -⟩ := (g1 σ u u1).1
    have c := main_result_diagonalization_polynomial_relations D D₁ _ _ F ι Ω σ y u v b u1 v1
    exact h3 g g₁ (ultralimit_unique l v2 fun N q => (c N q).1) (ultralimit_unique v2 v2 fun N q => (c N q).2)
      (f g ⟨σ, u, fun z w => a z (Finset.mem_union_left _ w), u1, l⟩ (cauchy_unit_valuation l double_submodule_via_product))

end almost_complex_lattice_automorphic.spectral_decomposition_core
