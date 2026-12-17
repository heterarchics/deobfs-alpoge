import Proofs.lie_algebra_weight_support
import Proofs.integral_extension_automorphism_2
import Proofs.matrix_det_kernel_bounds
import Proofs.bilinear_form_lattice_realization
import Proofs.lie_algebra_embedding_2

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.differentiability_determinant
open Matrix Complex almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.LT almost_complex_lattice_automorphic.LT.A

theorem scaling_property_j (adjoin_computation_bound_from_galois : lie_adjugation_intertwining.main_claim_30) (cm : transfer_structure_congruence.commutant_extension_with_group_action) : transfer_data_structure_lie_adjugation_intertwining.prime_coprime_eigenvalue_property := fun D p hp y hy t h => by
  obtain ⟨c, hc⟩ := adjoin_computation_bound_from_galois D
  obtain ⟨B, hB⟩ := Finite.exists_le fun i => (t i).natAbs
  obtain ⟨G, q, m, ⟨m0, q0, -⟩, ⟨ring_int_embedding, delta_x_expansion_sum⟩, a⟩ := (hc y hy t B h).1 fun i => (Int.natCast_natAbs _).symm.trans_le (Int.ofNat_le.2 (hB i))
  rw [← Polynomial.coeff_zero_eq_eval_zero] at q0
  obtain ⟨z, N, z0, n1, n0, k⟩ := rational_inverse_and_kernel_transfer hp (mul_ne_zero (Int.natCast_ne_zero.2 m0.ne') q0) q0 ring_int_embedding delta_x_expansion_sum
  obtain ⟨a1, a2, a3⟩ := a z z0
  obtain ⟨matrix_right_inverse, matrix_left_inverse, unit_shift_lemma, pair_four_eq_neg_2⟩ := k _ rfl
  rw [show (ad D.L ℤ t).map Int.cast = ad D.L ℚ (cast_vec_int_to_rat t) from Matrix.ext fun i j => by
    simp only [ad, map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cast_vec_int_to_rat]; simp] at pair_four_eq_neg_2
  refine ⟨_, N, n1, K.iff_integral_extension_automorphism.2 ⟨n0, matrix_right_inverse, a1.2.2, ⟨parabolic_automorphism_structure.action_preserves_membership a1.2.2.1 matrix_right_inverse, fun x b => ?_⟩, matrix_left_inverse, unit_shift_lemma⟩, a2, pair_four_eq_neg_2 a3⟩
  obtain ⟨x, b, rfl⟩ := (cm D D _ a1).1.ge b
  show map_to_real_x _ *ᵥ _ ∈ _
  rwa [mulVec_mulVec, ← rat_det_mul, mul_eq_one_comm.1 matrix_right_inverse, coe_matrix_one, one_mulVec]

theorem scaled_cardinality {r : ℕ} {A : Matrix (Fin r) (Fin r) ℤ} (c : Lie.finite_type_cartan_matrix A) (s : Aᵀ = A) (h : 2 ≤ r) {μ : Fin r → ℤ} (z : μ ≠ 0) :
    ∃ μ', Lie.W_x_T_l A μ μ' ∧ μ' ≠ μ ∧ μ' ≠ -μ := by
  by_contra! k
  have w : ∀ i, μ i ≠ 0 → A *ᵥ Pi.single i (μ i) = μ + μ := fun i a => by
    have := k _ ⟨_, .s 0 i .z, rfl⟩ fun e => a (by simpa [c.two] using congrFun e i)
    rw [zero_vecMul, sub_zero, zero_add, sub_eq_iff_eq_add, eq_comm, neg_add_eq_iff_eq_add] at this
    exact this
  obtain ⟨i, a⟩ := Function.ne_iff.1 z
  obtain ⟨d, -, p⟩ := c.pos
  have := Fin.nontrivial_iff_two_le.2 h
  refine Set.singleton_ne_univ i (c.con {i} ⟨i, rfl⟩ ?_)
  rintro _ rfl j b
  have e : μ j ≠ 0 := fun e => b (by simpa [e, show μ _ ≠ 0 from a, show A j _ = A _ j from (congrFun₂ s j _).symm] using congrFun (w _ a) j)
  by_contra n
  have := eq_zero_of_mulVec_eq_zero (left_ne_zero_of_mul (det_mul A _ ▸ p.det_pos.ne')) ((mulVec_sub _ _ _).trans
    (sub_eq_zero.2 ((w j e).trans (w _ a).symm)))
  exact e (by simpa [Pi.single_eq_of_ne (show j ≠ _ from n)] using congrFun this j)

theorem opaque_lie_decomposition_result (p_lifts_to_ring : matrix_determinant_diophantine_approximation.all_decomposable) : transfer_data_structure_lie_adjugation_intertwining.lie_algebra_valuation_implication := by
  rintro D ⟨E, ⟨m, r, A, U, P, cm, ⟨s1, s2⟩, ty⟩, al⟩ ⟨n0, s_iota_equals_s_e_iota⟩
  have : Nonempty (Fin D.n) := ⟨⟨0, n0⟩⟩
  obtain ⟨j, u⟩ := not_forall.1 (mt iSup_eq_bot.2 (s1.trans_ne top_ne_bot))
  have hU : U j = ⊤ := (s_iota_equals_s_e_iota _ fun x y b => (show ⊤ ≤ (U j).comap (-(ad D.L ℚ y).mulVecLin) from s1.ge.trans (iSup_le fun i x a => by
    show -(ad D.L ℚ y *ᵥ x) ∈ U j
    by_cases e : i = j
    · subst e
      obtain ⟨φ, f⟩ := (Algebra.linearMap ℚ ℂ).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (algebraMap ℚ ℂ).injective)
      have := span_rational_characterization.1 ((P i).gen.1.1 _ (Submodule.subset_span ⟨y, b, rfl⟩) _ (Submodule.subset_span ⟨x, a, rfl⟩)) φ
      exact neg_mem (Eq.mp (congrArg (· ∈ U i) ((congrArg (φ ∘ ·) (ad_product_commutes_with_embedding y x).symm).trans (funext fun k => LinearMap.congr_fun f _))) this)
    · rw [mem_iff_ad_zero.1 (s2 i j e a) y b, neg_zero]; exact zero_mem _)) trivial |> Eq.mpr (congrArg (· ∈ U j) (ad_antisymmetric_simultaneous_diagonalization_lie x y))).resolve_left u
  replace al := al j
  obtain ⟨F, witt_trunc_lift, r2, σ, z⟩ := ty j
  dsimp only at al
  generalize P j = P at al F z
  generalize U j = U at hU P al F z
  subst hU
  have t := three_way_shifted_sum P
  refine p_lifts_to_ring D ⟨fun e => z (funext fun i => integer_scalar_injective ((eigenvalue_equation_for_P_e P σ i).symm.trans ?_) (s_nonzero_preservation (t.e0 i))), s_iota_equals_s_e_iota⟩ (by_contra fun b => ?_)
    ⟨_, mem_connectedComponentIn D.mem, E, _, _, P, cm, F, witt_trunc_lift, r2⟩
  · rw [show unit_conjugate D.y₀ = 0 from funext fun k => by simp [unit_conjugate, e]]; simp
  obtain ⟨μ', w, w_of_EE_identity, w_of_WEx_identity⟩ := scaled_cardinality P.eval_shift_hom.1 witt_trunc_lift r2 z
  obtain ⟨ρ, rfl⟩ := al σ _ w
  have p_is_nonunit : ¬ transcendental_witness E σ ρ := fun h => (h.iterate_R_ge_two cm).elim (fun h => w_of_EE_identity (mu_independent_on_E P h)) fun h => w_of_WEx_identity (mu_negates_under_star P h)
  obtain ⟨π, p1, p2, two_pow_le_ack_three, pow_four_le_two_pow, -⟩ := existence_of_commuting_projection D.mem P t cm
  have k : ∀ φ : ℂ →ₗ[ℚ] ℚ, ∃ q : ℚ, (LinearMap.toMatrix' π).map φ = q • 1 := fun φ => by_contra fun h => b ⟨_, fun z => by
    have : LinearMap.toMatrix' π * ad D.L ℂ (rational_to_complex_matrix_embedding _ z) = ad D.L ℂ (rational_to_complex_matrix_embedding _ z) * LinearMap.toMatrix' π := ext_iff_mulVec.2 fun v => by
      simp only [← mulVec_mulVec, LinearMap.toMatrix'_mulVec]; exact (pow_four_le_two_pow _ v).trans (two_pow_le_ack_three _ v)
    ext i j
    simpa [ad_rational_lift, mul_apply, mul_comm (π _ _), ← Rat.smul_def, mul_comm (φ _)] using congrArg φ (congrFun₂ this i j), not_exists.1 h⟩
  obtain ⟨o⟩ := this
  have e : LinearMap.toMatrix' π = LinearMap.toMatrix' π o o • 1 := Matrix.ext fun a a' => sub_eq_zero.1
    ((Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun φ => by
      obtain ⟨q, h⟩ := k φ
      have h : ∀ a a', φ (LinearMap.toMatrix' π a a') = (q • (1 : sq_matrix D.n ℚ)) a a' := congrFun₂ h
      generalize LinearMap.toMatrix' π = M at h
      by_cases e : a = a' <;> simp [e, h])
  generalize LinearMap.toMatrix' π o o = s at e
  have e' : ∀ x, π x = s • x := fun x => by rw [← LinearMap.toMatrix'_mulVec, e, smul_mulVec, one_mulVec]
  let i : Fin (r j) := ⟨0, P.eval_shift_hom.2⟩
  obtain rfl : s = 1 := smul_left_injective ℂ (t.e0 i) ((e' _).symm.trans ((p2 _ (e_i_in_minimal_lie_sub i)).trans (one_smul _ _).symm))
  have a : ∀ x, x ∈ vanishing_propagation D.L P.e P.f := fun x => by simpa [e'] using p1 x
  exact t.h_nonzero i (by simpa only [s_symm_inverse_left] using t.mapped_G_satisfies_condition F p_is_nonunit (a (S σ.symm (P.e i))) (a (S ρ.symm (P.f i))))

end almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.differentiability_determinant
