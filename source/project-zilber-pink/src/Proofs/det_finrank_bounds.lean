import Proofs.growth_bound_predicates
import Proofs.eigenvalue_submodule_operator
import Proofs.ramification_smooth_implication

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.H.eigenvalue_submodule_operator_bound
open Matrix almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.transfer_structure_congruence.modular_matrix_reduction fast_growing_bounds_algebraic.H.G
theorem det_nat_abs_bound (D : data_bundle_almost_complex_lattice_automorphic) : predicate_via_H_on_resultant_eval_hom D (((transpose_relation D.L ℤ).det.natAbs + 3) * D.n) := fun U V y N C_r2_times_combined_plus_T_pow O_leq_V_subring le id pf bounded_of_succ => by
  obtain ⟨v, predicate_from_base_condition⟩ := transfer_structure_congruence.existence_of_v_under_D bounded_of_succ
  obtain ⟨M, w, nat_poly_bound_growth_bound_predicates⟩ := existence_of_nonsingular_matrix O_leq_V_subring
  have M0 : (M : ℝ) ≠ 0 := (transfer_structure_congruence.bounded_approximation_properties.zeta_eval_pair nat_poly_bound_growth_bound_predicates).ne'
  have E : good_pair_structure_good_pair_approximation D (real_span_lie U) N (int_to_real_matrix_map v) := ⟨transfer_structure_congruence.bounded_approximation_properties.poly_q_is predicate_from_base_condition, fun a _ m => transfer_structure_congruence.bounded_approximation_properties.p_ne_two_jet_integral_uniqueness predicate_from_base_condition a m, nondegenerate_on_span C_r2_times_combined_plus_T_pow⟩
  have P0 : good_pair_structure_good_pair_approximation D (real_span_lie V) M (int_to_real_matrix_map w) := ⟨transfer_structure_congruence.bounded_approximation_properties.poly_q_is nat_poly_bound_growth_bound_predicates, fun a _ m => transfer_structure_congruence.bounded_approximation_properties.p_ne_two_jet_integral_uniqueness nat_poly_bound_growth_bound_predicates a m, nondegenerate_on_span O_leq_V_subring⟩
  have P : good_pair_structure_good_pair_approximation D (real_span_lie V) 1 ((M : ℝ)⁻¹ • int_to_real_matrix_map w) := ⟨fun a => by rw [smul_mulVec]; exact Submodule.smul_mem _ _ (P0.mem a),
    fun a z m => by rw [smul_mulVec, smul_dotProduct, P0.weight_equiv_negation a z m, smul_eq_mul, inv_mul_cancel_left₀ M0, one_mul], P0.nd⟩
  have scaling_factor_existence : ∀ S : sq_matrix D.n ℤ, (int_to_real_matrix_map S * ((M : ℝ)⁻¹ • int_to_real_matrix_map w)).trace = ((M : ℚ)⁻¹ * (S * w).trace : ℚ) := fun S => by
    rw [mul_smul_comm, trace_smul, ← map_mul, smul_eq_mul, Rat.cast_mul, Rat.cast_inv, Rat.cast_natCast, Rat.cast_intCast]
    exact congrArg _ (transfer_structure_congruence.bounded_approximation_properties.trace_int_cast_commutes _)
  generalize (M : ℝ)⁻¹ • int_to_real_matrix_map w = p at P scaling_factor_existence
  replace id : ∀ x ∈ real_span_lie U, ∀ z ∈ real_span_lie V, ad D.L ℝ x *ᵥ z ∈ real_span_lie V := ad_real_span_pair_closure fun x a z b => coe_mem_real_span (id x a z b)
  obtain ⟨G, hG⟩ : ∃ G : sq_matrix D.n ℝ, ∀ a b, a ⬝ᵥ G *ᵥ b = (ad D.L ℝ (int_to_real_matrix_map v *ᵥ a) * ad D.L ℝ (int_to_real_matrix_map v *ᵥ b) * p).trace :=
    ⟨toBilin'.symm (((LinearMap.mul ℝ _).compl₁₂ (ad_linear_map_simultaneous_diagonalization_lie D.L ℝ ∘ₗ (int_to_real_matrix_map v).mulVecLin) (ad_linear_map_simultaneous_diagonalization_lie D.L ℝ ∘ₗ (int_to_real_matrix_map v).mulVecLin)).compr₂
      (traceLinearMap _ ℝ ℝ ∘ₗ LinearMap.mulRight ℝ p)), fun a b => by
        rw [← toBilin'_apply', LinearEquiv.apply_symm_apply]; rfl⟩
  have gi : ∀ i j, ∃ g : ℤ, (g : ℝ) = G i j := fun i j => by
    have s : ∀ i, ad D.L ℝ (int_to_real_matrix_map v *ᵥ Pi.single i 1) = int_to_real_matrix_map (ad D.L ℤ (v *ᵥ Pi.single i 1)) := fun i => by
      rw [ad_cast_compat]
      exact congrArg _ (funext fun j => by simp [int_to_rat_coe, cast_vec_int_to_rat])
    have k := hG (Pi.single i 1) (Pi.single j 1)
    have c : p * (ad D.L ℝ (int_to_real_matrix_map v *ᵥ Pi.single i 1) * ad D.L ℝ (int_to_real_matrix_map v *ᵥ Pi.single j 1) * p) = _ * _ * p :=
      ext_iff_mulVec.2 fun a => by
        rw [← mulVec_mulVec a p, P.span_implies, one_smul]
        rw [← mulVec_mulVec, ← mulVec_mulVec]
        exact id _ (E.mem _) _ (id _ (E.mem _) _ (P.mem a))
    rw [s, s, ← map_mul] at c k
    rw [mulVec_single_one, single_one_dotProduct] at k
    exact (matrix_quadratic_form_bounds.rational_to_real_matrix_lie_algebra.integer_trace_rational _ p _ c (scaling_factor_existence _)).imp fun _ e => e.trans k.symm
  choose g hg using gi
  have val_D_L : int_to_real_matrix_map (transpose_relation D.L ℤ) = transpose_relation D.L ℝ := rfl
  obtain ⟨t1, t2, sum_bounded_by_next_growth, opaque_implication_3⟩ := index_type_constructor C_r2_times_combined_plus_T_pow O_leq_V_subring le id pf (T := int_to_real_matrix_map ((transpose_relation D.L ℤ).adjugate * of g)) (d := (transpose_relation D.L ℤ).det)
    (transfer_structure_congruence.bounded_approximation_properties.zeta_eval_pair predicate_from_base_condition).ne' (((Int.castRingHom ℝ).map_det _).trans_ne (M_nonsingular D.mem)) E P fun a b => by
      rw [mulVec_mulVec, ← val_D_L, ← map_mul, ← mul_assoc, mul_adjugate, smul_mul_assoc, one_mul, map_zsmul,
        show int_to_real_matrix_map (of g) = G from Matrix.ext hg, smul_mulVec, dotProduct_smul, hG, zsmul_eq_mul]
  generalize (transpose_relation D.L ℤ).adjugate * of g = T, (transpose_relation D.L ℤ).det = d at t1 t2 sum_bounded_by_next_growth opaque_implication_3 ⊢
  have k_leq_R_bound : (2 : ℝ) ≤ N + 2 := le_add_of_nonneg_left N.cast_nonneg
  obtain ⟨N', k, S, n0, n1, -, shift_two⟩ := matrix_quadratic_form_bounds.rational_to_real_matrix_lie_algebra.integer_matrix_annihilating_polynomial T ((N + 2) ^ (d.natAbs + 2)) (one_le_pow₀ (one_le_two.trans k_leq_R_bound))
    fun z hz => by
      obtain ⟨x, x0, hx⟩ := (matrix_quadratic_form_bounds.rational_to_real_matrix_lie_algebra.span_covers_top _ z).1 hz
      obtain ⟨A, A', δ, e1, -, e2⟩ := q_selfadjoint_factorization (posDef_simultaneous_diagonalization_lie (connectedComponentIn_subset _ _ C_r2_times_combined_plus_T_pow.1)) sum_bounded_by_next_growth
      have g_inverse_lipschitz := mul_eq_one_comm.1 e1
      obtain ⟨i, hi⟩ := Function.ne_iff.1 (show Complex.ofRealHom.mapMatrix A' *ᵥ x ≠ 0 from fun e => x0 (by
        rw [← one_mulVec x, ← map_one Complex.ofRealHom.mapMatrix, ← e1, map_mul, ← mulVec_mulVec, e, mulVec_zero]))
      have eventually_property_c_at_top := congrArg (fun x => (Complex.ofRealHom.mapMatrix A' *ᵥ x) i) hx
      simp only [show T.map (Int.castRingHom ℂ) = Complex.ofRealHom.mapMatrix (int_to_real_matrix_map T) from
        Matrix.ext fun i j => (Complex.ofReal_intCast _).symm] at eventually_property_c_at_top
      rw [mulVec_mulVec, ← map_mul, e2, ← mul_assoc, ← mul_assoc, g_inverse_lipschitz, one_mul, map_mul, ← mulVec_mulVec, mulVec_smul,
        RingHom.mapMatrix_apply _ (diagonal δ), diagonal_map (map_zero _), mulVec_diagonal] at eventually_property_c_at_top
      rw [← mul_right_cancel₀ hi eventually_property_c_at_top, Complex.ofRealHom_eq_coe, Complex.norm_real, Real.norm_eq_abs, pow_add]
      refine (opaque_implication_3 _ (A *ᵥ Pi.single i 1) (fun e => ?_) ?_).trans (mul_le_mul ?_ (by gcongr; linarith) (by positivity)
        (by positivity))
      · simpa [mulVec_mulVec, g_inverse_lipschitz, -mulVec_single] using congrArg (A' *ᵥ ·) e
      · rw [e2, mulVec_mulVec, mul_assoc, g_inverse_lipschitz, mul_one, ← mulVec_mulVec, ← mulVec_smul, diagonal_mulVec_single,
          ← Pi.single_smul, smul_eq_mul]
      · rw [← Int.cast_abs, ← Nat.cast_natAbs]
        exact (by exact_mod_cast Nat.lt_two_pow_self.le : _ ≤ (2 : ℝ) ^ d.natAbs).trans (by gcongr)
  have implies_four_properties : ∀ k c, int_to_real_matrix_map T ^ k *ᵥ c = 0 → p *ᵥ c = 0 := fun k => by
    induction k with
    | zero => exact fun c e => by rw [← one_mulVec c, ← pow_zero (int_to_real_matrix_map T), e, mulVec_zero]
    | succ k ih => exact fun c e => t2 c (by rw [← t1, ← mulVec_mulVec, ih _ (by rw [mulVec_mulVec, ← pow_succ, e])])
  refine ⟨N', (Nat.cast_le (α := ℝ)).1 (n1.trans ?_), n0, fun a => ⟨(T * S) *ᵥ a, coe_mem_real_span_iff.1 ?_, fun x m => ?_⟩⟩
  · rw [Fintype.card_fin, Nat.cast_pow, Nat.cast_add, Nat.cast_two, pow_mul, pow_succ' _ (d.natAbs + 2)]
    gcongr
  · rw [mul_integral_extension_automorphism_2, map_mul, ← t1, mul_assoc, ← mulVec_mulVec]
    exact P.mem _
  · have e := P.weight_equiv_negation (int_to_rat_coe (cast_vec_int_to_rat (((N' : ℤ) • (1 : sq_matrix D.n ℤ) - T * S) *ᵥ a))) _ (coe_mem_real_span m)
    rw [implies_four_properties k _ (by rw [mul_integral_extension_automorphism_2, mulVec_mulVec, ← map_pow, ← map_mul, shift_two, map_zero, zero_mulVec]), zero_dotProduct, one_mul,
      bounded_lattice_approximation.dot_prod_coe_commute, sub_mulVec, smul_mulVec, one_mulVec] at e
    exact (congrArg (· ⬝ᵥ _) (funext fun i => by simp [cast_vec_int_to_rat])).trans (Rat.cast_eq_zero.1 e.symm)
end almost_complex_lattice_automorphic.H.eigenvalue_submodule_operator_bound

namespace almost_complex_lattice_automorphic.group_action_analytic_chart_data.rho_structure
open Matrix Complex almost_complex_lattice_automorphic.data_bundle_almost_complex_lattice_automorphic almost_complex_lattice_automorphic.H Filter Topology Metric fast_growing_bounds_algebraic.H fast_growing_bounds_algebraic.H.G
open MvPolynomial (eval)
open matrix_quadratic_form_bounds.number_theoretic_transfer (shift_le_out relation_path_of_length well_separated_set weight_ker_subgroup matrix_compatibility_under_map weight_exception_sum_bound size_bound_class int_to_complex_polynomial zero_t sub_module_closure_inductive fraction_ring_embedding cocycle_like_condition p_adic_valuation_bound_spectral_decomposition_core bound_mul_matrix_product bound_matrix_monotone submodule_chain_stabilizes)
theorem theorem_X_main {n c₀ : ℕ} (hc₀ : opaque_predicate_via_fin_product n c₀) : let p := Fin n × Fin n
    h_apply_property_4 n ((Fintype.card p + 1) * Fintype.card p + 1 + c₀ + Fintype.card p) := by
  classical
  intro p G _ y A K B hA hy hB hb
  let u : sq_matrix n ℤ →+ (p → ℤ) := AddMonoidHom.mk' (fun z x => z x.1 x.2) fun _ _ => rfl
  let u' : (p → ℤ) →+ sq_matrix n ℤ := AddMonoidHom.mk' (fun z => Matrix.of fun a b => z (a, b)) fun _ _ => rfl
  have hu : ∀ z, u' (u z) = z := fun _ => rfl
  have hy' : cocycle_like_condition fun γ => u (y γ) := by
    intro γ
    obtain ⟨M, hM⟩ := hy γ
    refine ⟨u.comp (M.comp u'), fun δ => ?_⟩
    simp only [AddMonoidHom.comp_apply, hu, hM, map_add, map_nsmul]
  obtain ⟨w, hw, hs⟩ := matrix_quadratic_form_bounds.number_theoretic_transfer.to_nat_primrec matrix_quadratic_form_bounds.number_theoretic_transfer.one_point_determinant_nonzero matrix_quadratic_form_bounds.number_theoretic_transfer.divisor_x_is_variable G p _ A K hA hy'
  set ℓ := ((K + 1) ^ Fintype.card p + 1) ^ Fintype.card p with hℓ
  have hB1 : (1 : ℝ) ≤ B := by linarith
  have hB' : 2 ≤ B ^ (ℓ + 1) := hB.trans (le_self_pow₀ hB1 (Nat.succ_ne_zero _))
  have h1 := fun s : Finset (Fin K) => (hc₀ _ hB').2 ((fun j => u (y (w j))) '' s) (by
    rintro _ ⟨j, _, rfl⟩ a
    have := hb _ _ (hw j) a.1 a.2
    rwa [Int.norm_eq_abs] at this)
  choose Δ h0 hle hΔ using h1
  refine ⟨∏ s ∈ Finset.univ.powersetCard (Fintype.card p), Δ s, Finset.prod_pos fun s _ => h0 s, ?_, ?_⟩
  · rw [Nat.cast_prod]
    refine le_trans (b := ∏ _s ∈ (Finset.univ : Finset (Fin K)).powersetCard (Fintype.card p), (B ^ (ℓ + 1)) ^ c₀)
      (by gcongr with s; exact hle s) ?_
    rw [Finset.prod_const, ← pow_mul, ← pow_mul, ← mul_assoc]
    refine pow_le_pow_right₀ hB1 (le_trans (Nat.mul_le_mul_left _ ?_) (matrix_quadratic_form_bounds.number_theoretic_transfer.power_bound_inequality_number_theoretic_transfer K _ c₀))
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    exact Nat.choose_le_pow _ _
  intro l hl hN φ
  by_cases hF : ∀ γ, {j | φ (y (γ * w j)) = 0}.ncard ≤ Fintype.card p
  · exact Or.inr ⟨w, fun γ => (hF γ).trans (Nat.le_add_left _ _)⟩
  left
  obtain ⟨γ, hγ⟩ := not_forall.1 hF
  rw [Set.ncard_eq_toFinset_card'] at hγ
  obtain ⟨s, hsub, hcard⟩ := Finset.exists_subset_card_eq (not_le.1 hγ).le
  obtain ⟨M, hM⟩ := hy γ
  intro δ
  haveI := Fact.mk hl
  let ψ : (p → ℤ) →+ sq_matrix n (ZMod l) := φ.comp ((AddMonoidHom.id _ + 4 • M).comp u')
  have hψ : ∀ ε, ψ (u (y ε)) = φ (y (γ * ε)) := fun ε => by
    rw [hM]
    rfl
  have h4 : ψ _ = 0 := (Submodule.span_le (p := LinearMap.ker ψ.toIntLinearMap)).2 (by
    rintro _ ⟨j, hj, rfl⟩
    exact (hψ _).trans (Set.mem_toFinset.1 (hsub hj) :)) (hΔ s (u (y (γ⁻¹ * δ))) (by rw [Set.image_image]; exact hs s hcard.ge _))
  rw [map_zsmul, hψ, mul_inv_cancel_left, natCast_zsmul, ← Nat.cast_smul_eq_nsmul (ZMod l)] at h4
  exact (smul_eq_zero.1 h4).resolve_left fun h => hN (((ZMod.natCast_eq_zero_iff _ _).1 h).trans
    (Finset.dvd_prod_of_mem _ (Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, hcard⟩)))
theorem finrank_bound_derivation_property_equivalence (D : data_bundle_almost_complex_lattice_automorphic) : h_apply_property_3 D (Module.finrank ℝ (sq_matrix D.n ℝ) + 2 * (Fintype.card (Fin D.n) + 2)) := by
  have hmul : ∀ γ δ : D.tag_of 3, (γ * δ).1.1 = γ.1.1 * δ.1.1 := fun _ _ => rfl
  set N := Fintype.card (Fin D.n) with hN
  refine fun G _ σ σ' A y B hB hy hA hA' => ⟨?_, ?_⟩
  · have hB1 : 1 ≤ B := by linarith
    have hNB : (N : ℝ) ≤ B ^ N :=
      (by exact_mod_cast Nat.lt_two_pow_self.le : (N : ℝ) ≤ 2 ^ N).trans (pow_le_pow_left₀ zero_le_two hB N)
    have h1 : shift_le_out 1 (1 : sq_matrix D.n ℤ) := fun i j => by
      rw [one_apply]
      split_ifs <;> simp
    have word : ∀ τ : G →* D.tag_of 3, approx_condition_A τ A B → ∀ k γ, sub_module_closure_inductive A k γ →
        shift_le_out (B ^ ((N + 2) * k)) ((τ γ).1.1) ∧ shift_le_out (B ^ ((N + 2) * k)) ((τ γ)⁻¹.1.1) := by
      rintro τ hτ k _ ⟨L, hL, h_witness_60, rfl⟩
      suffices h : shift_le_out (B ^ ((N + 2) * L.length)) ((τ L.prod).1.1) ∧ shift_le_out (B ^ ((N + 2) * L.length)) ((τ L.prod)⁻¹.1.1) by
        have := pow_le_pow_right₀ hB1 (Nat.mul_le_mul_left (N + 2) hL)
        exact ⟨bound_matrix_monotone h.1 this, bound_matrix_monotone h.2 this⟩
      clear hL
      induction L with
      | nil =>
        rw [List.prod_nil, map_one, _root_.inv_one, List.length_nil, mul_zero, pow_zero]
        exact ⟨h1, h1⟩
      | cons δ L ih =>
        obtain ⟨h2, h3⟩ := ih fun x hx => h_witness_60 x (List.mem_cons_of_mem _ hx)
        obtain ⟨h4, h5⟩ := hτ δ (h_witness_60 δ List.mem_cons_self)
        have reduction_coordinate_height_dichotomy : N * (B ^ 2 * B ^ ((N + 2) * L.length)) ≤ B ^ ((N + 2) * (L.length + 1)) :=
          (mul_le_mul_of_nonneg_right hNB (by positivity)).trans_eq (by ring)
        rw [List.prod_cons, map_mul, _root_.mul_inv_rev, hmul, hmul, List.length_cons]
        exact ⟨bound_matrix_monotone (bound_mul_matrix_product (bound_matrix_monotone h4 (le_self_pow₀ hB1 two_ne_zero)) h2) reduction_coordinate_height_dichotomy,
          bound_matrix_monotone (bound_mul_matrix_product h3 (bound_matrix_monotone h5 (le_self_pow₀ hB1 two_ne_zero))) (by rwa [mul_comm _ (B ^ 2)])⟩
    intro k γ hγ
    obtain ⟨h2, h3⟩ := word σ hA k γ hγ
    obtain ⟨-, h4⟩ := word σ' hA' k γ hγ
    rw [← pow_mul]
    have h5 : B ^ ((N + 2) * k) ≤ B ^ ((Module.finrank ℝ (sq_matrix D.n ℝ) + 2 * (N + 2)) * (k + 1)) :=
      pow_le_pow_right₀ hB1 (Nat.mul_le_mul (by omega) (by omega))
    refine ⟨bound_matrix_monotone (bound_mul_matrix_product (bound_mul_matrix_product h2 hy) h4) ?_, fun _ e => Set.eq_of_mem_singleton e ▸ ⟨bound_matrix_monotone h2 h5, bound_matrix_monotone h3 h5⟩⟩
    calc (N : ℝ) * (N * (B ^ ((N + 2) * k) * B) * B ^ ((N + 2) * k))
        ≤ B ^ N * (B ^ N * (B ^ ((N + 2) * k) * B) * B ^ ((N + 2) * k)) := by gcongr
      _ = B ^ (2 * (N + 2) * k + 2 * N + 1) := by ring
      _ ≤ _ := pow_le_pow_right₀ hB1 (by nlinarith [Nat.zero_le (Module.finrank ℝ (sq_matrix D.n ℝ) * (k + 1))])
  set o : G → sq_matrix D.n ℤ := fun γ => (σ γ).1.1 * y * (σ' γ)⁻¹.1.1 with ho
  have tmul : ∀ a b : sq_matrix D.n ℤ, int_to_real_matrix (a * b) = int_to_real_matrix a * int_to_real_matrix b := fun a b => Matrix.map_mul (f := Int.castRingHom ℝ)
  let U : ℕ → Submodule ℝ (sq_matrix D.n ℝ) := fun k => Submodule.span ℝ (Set.range fun γ : {γ // sub_module_closure_inductive A k γ} => int_to_real_matrix (o γ))
  have equiv_gamma_in_lie_algebra : ∀ k m γ, k ≤ m → sub_module_closure_inductive A k γ → sub_module_closure_inductive A m γ := fun k m γ h ⟨L, h1, h2⟩ => ⟨L, h1.trans h, h2⟩
  obtain ⟨k, hk, hU⟩ := submodule_chain_stabilizes U fun k => Submodule.span_mono (by
    rintro _ ⟨γ, rfl⟩
    exact ⟨⟨γ.1, equiv_gamma_in_lie_algebra _ _ _ (Nat.le_succ k) γ.2⟩, rfl⟩)
  have reduce_polynomial_identity_to_S : ∀ a γ, int_to_real_matrix (o (a * γ)) = int_to_real_matrix ((σ a).1.1) * int_to_real_matrix (o γ) * int_to_real_matrix ((σ' a)⁻¹.1.1) := fun a γ => by
    simp only [ho, map_mul, _root_.mul_inv_rev, hmul, tmul, Matrix.mul_assoc]
  have cubic_diophantine_bound_for_helper_fn : ∀ γ ∈ Submonoid.closure A, int_to_real_matrix (o γ) ∈ U k := fun γ hγ => by
    induction hγ using Submonoid.closure_induction_left with
    | one => exact Submodule.subset_span ⟨⟨1, [], Nat.zero_le _, by simp, rfl⟩, rfl⟩
    | mul_left a ha γ _ ih =>
      rw [reduce_polynomial_identity_to_S]
      refine Submodule.span_le (p := (U k).comap ((LinearMap.mulRight ℝ (int_to_real_matrix ((σ' a)⁻¹.1.1))).comp
        (LinearMap.mulLeft ℝ (int_to_real_matrix ((σ a).1.1))))) |>.2 ?_ ih
      rintro _ ⟨⟨_, L, h1, h2, rfl⟩, rfl⟩
      refine hU (Submodule.subset_span ⟨⟨a * L.prod, a :: L, by simpa using h1, ?_, List.prod_cons⟩, reduce_polynomial_identity_to_S _ _⟩)
      intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      exacts [ha, h2 x hx]
  obtain ⟨κ, a, -, exists_integer_valued_element_sharing_kernel, hli⟩ := exists_linearIndependent' ℝ fun γ : {γ // sub_module_closure_inductive A k γ} => int_to_real_matrix (o γ)
  have : Finite κ := hli.finite
  have : Fintype κ := Fintype.ofFinite κ
  have hc := hli.fintype_card_le_finrank
  let e := (Fintype.equivFin κ).symm
  refine ⟨_, fun i => (a (e i)).1, by omega, fun i => equiv_gamma_in_lie_algebra _ _ _ (by omega) (a (e i)).2, hli.comp e e.injective,
    fun γ hγ => ?_⟩
  refine Submodule.span_mono ?_ (exists_integer_valued_element_sharing_kernel.symm.le (cubic_diophantine_bound_for_helper_fn γ hγ))
  rintro _ ⟨i, rfl⟩
  obtain ⟨i, rfl⟩ := e.surjective i
  exact ⟨_, ⟨i, rfl⟩, rfl⟩
end almost_complex_lattice_automorphic.group_action_analytic_chart_data.rho_structure
