import Proofs.cartan_weight_spectral_gap
import Proofs.ultrametric_valuation_frobenius
import Proofs.bilinear_form_lattice_realization
import Proofs.orbit_transfer_conclusion

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace almost_complex_lattice_automorphic.LT.A.K
open Matrix almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.Lie Complex Module
open almost_complex_lattice_automorphic.lie_adjugation_intertwining (is_symplectic_form wt of_lb_and top_divides_y0 is_ad_invariant is_rat_of reduction_data_lie_adjugation_intertwining pairing_condition_property)
variable {n : ℕ} {L : structure_alt_jac n} {J : vec_2 n ℝ}

section
variable {K K' : Type} [Field K] [Field K'] (τ : K ≃+* K') {U V : is_symplectic_form n K} {a h x y : vec_2 n K}
def pushforward_x : vec_2 n K →ₛₗ[τ.toRingHom] vec_2 n K' :=
  ⟨⟨fun x => τ ∘ x, fun _ _ => funext fun _ => map_add τ _ _⟩, fun _ _ => funext fun _ => map_mul τ _ _⟩
theorem matrix_map_equiv_inverse_left (x : vec_2 n K) : pushforward_x τ.symm (pushforward_x τ x) = x := funext fun _ => τ.symm_apply_apply _
theorem matrix_map_equiv_inverse_right (x : vec_2 n K') : pushforward_x τ (pushforward_x τ.symm x) = x := funext fun _ => τ.apply_symm_apply _
theorem matrix_map_equiv_surjective : Function.Surjective (pushforward_x (n := n) τ) := fun x => ⟨_, matrix_map_equiv_inverse_right τ x⟩
theorem matrix_map_equiv_injective : pushforward_x τ x = 0 ↔ x = 0 := ⟨fun e => by rw [← matrix_map_equiv_inverse_left τ x, e, map_zero], fun e => by rw [e, map_zero]⟩
theorem matrix_map_equiv_commutes_mulVec (M : sq_matrix n K) (x : vec_2 n K) : pushforward_x τ (M *ᵥ x) = M.map τ *ᵥ pushforward_x τ x := funext fun i =>
  show τ ((M *ᵥ x) i) = (M.map τ *ᵥ τ ∘ x) i by simp [mulVec, dotProduct]
theorem ad_map_equiv (x : vec_2 n K) : ad L K' (pushforward_x τ x) = (ad L K x).map τ := Matrix.ext fun i j =>
  show ad L K' (τ ∘ x) i j = _ by simp [ad, Matrix.sum_apply]
theorem ad_mulVec_map_equiv (x y : vec_2 n K) : ad L K' (pushforward_x τ x) *ᵥ pushforward_x τ y = pushforward_x τ (ad L K x *ᵥ y) := by rw [matrix_map_equiv_commutes_mulVec, ad_map_equiv]
theorem bilinear_form_map_equiv (x y : vec_2 n K) : kappa_abs_sum L (pushforward_x τ x) (pushforward_x τ y) = τ (kappa_abs_sum L x y) :=
  show (τ ∘ x) ⬝ᵥ transpose_relation L K' *ᵥ (τ ∘ y) = τ (x ⬝ᵥ transpose_relation L K *ᵥ y) by simp [transpose_relation, mulVec, dotProduct]
theorem eigenspace_map_forward (m : x ∈ of_lb_and L h) : pushforward_x τ x ∈ of_lb_and L (pushforward_x τ h) := Submodule.mem_comap.1 (connected_group_induction _ (fun i _ v e => Submodule.mem_comap.2
  (gv_minus_v_in_submodule.2 (eigenvector_in_weight_space (i := i) trivial (by rw [ad_mulVec_map_equiv, e, Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul, map_zsmul])))) (gv_minus_v_in_submodule.1 m))
theorem eigenspace_map_iff : pushforward_x τ x ∈ of_lb_and L (pushforward_x τ h) ↔ x ∈ of_lb_and L h := ⟨fun m => by simpa only [matrix_map_equiv_inverse_left] using eigenspace_map_forward τ.symm m, eigenspace_map_forward τ⟩
theorem same_charpoly_under_rep.map (e : same_charpoly_under_rep L x y) : same_charpoly_under_rep L (pushforward_x τ x) (pushforward_x τ y) := fun m ρ k => by
  obtain ⟨φ, f⟩ : ∃ φ : vec_2 n K →ₗ[K] sq_matrix m K, ∀ v, φ v = τ.symm.toRingHom.mapMatrix (ρ (pushforward_x τ v)) :=
    ⟨⟨⟨fun v => τ.symm.toRingHom.mapMatrix (ρ (pushforward_x τ v)), fun u v => by simp only [map_add]⟩, fun c v => Matrix.ext fun i j =>
      show τ.symm (ρ (pushforward_x τ (c • v)) i j) = c * τ.symm (ρ (pushforward_x τ v) i j) by
        rw [map_smulₛₗ, map_smul]; exact (map_mul τ.symm _ _).trans (congrArg (· * _) (τ.symm_apply_apply c))⟩, fun _ => rfl⟩
  have := e m φ fun u v => by rw [f, f, f, commutator_x, ← ad_mulVec_map_equiv, ← commutator_x, k, map_sub, map_mul, map_mul]
  rw [f, f, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply, charpoly_map, charpoly_map] at this
  exact Polynomial.map_injective _ τ.symm.injective this
variable (L U V a) in
structure minimal_idempotent_structure (ε : sq_matrix n K) : Prop where
  pr : ∀ x, ε *ᵥ x ∈ U ∧ (x ∈ U → ε *ᵥ x = x) ∧ ∀ y, ε *ᵥ ad L K x *ᵥ y = ad L K x *ᵥ ε *ᵥ y
  min : ∀ W : is_symplectic_form n K, (∀ x y, y ∈ W → ad L K x *ᵥ y ∈ W) → ∀ w, w ∈ W → w ∈ U → w = 0 ∨ ∀ x, x ∈ U → x ∈ W
  le : (∀ x, x ∈ V → x ∈ U) ∧ (¬ ∀ x, x ∈ U → x ∈ V) ∧ a ∈ U ∧ ∀ x y, x ∈ V → y ∈ V → ad L K x *ᵥ y ∈ V
  nd : ∀ x, x ∈ V → (∀ y, y ∈ V → kappa_abs_sum L x y = 0) → x = 0
  ad_orthogonality : ∀ x, (ad L K a *ᵥ ad L K a *ᵥ x = 0 → ad L K a *ᵥ x = 0) ∧
    ∀ y, x ∈ U → ad L K a *ᵥ x = 0 → ad L K a *ᵥ y = 0 → ad L K x *ᵥ y = 0
  max_bound_bounded_arithmetic_instances_3_2 : ∀ x, x ∈ V → (∀ y, y ∈ V → ad L K a *ᵥ y = 0 → ad L K x *ᵥ y = 0) → ad L K a *ᵥ x = 0
  sp : ∀ W : is_symplectic_form n K, (∀ s, s ∈ V → ad L K a *ᵥ s = 0 → (∀ v, v ∈ of_lb_and L s) → s ∈ W) → ∀ x, x ∈ V → ad L K a *ᵥ x = 0 → x ∈ W
theorem minimal_idempotent_structure.map {ε : sq_matrix n K} (p : minimal_idempotent_structure L U V a ε) : minimal_idempotent_structure L (U.comap (pushforward_x τ.symm)) (V.comap (pushforward_x τ.symm)) (pushforward_x τ a) (ε.map τ) := by
  refine ⟨?_, fun W => ?_, ?_, ?_, ?_, ?_, fun W => ?_⟩ <;>
    simp only [(matrix_map_equiv_surjective τ).forall, Submodule.mem_comap, ad_mulVec_map_equiv, ← matrix_map_equiv_commutes_mulVec τ ε, matrix_map_equiv_inverse_left, matrix_map_equiv_injective, bilinear_form_map_equiv, eigenspace_map_iff, map_eq_zero]
  exacts [fun x => ⟨(p.pr x).1, fun m => congrArg _ ((p.pr x).2.1 m), fun y => congrArg _ ((p.pr x).2.2 y)⟩,
    p.min (W.comap (pushforward_x τ)), p.le, p.nd, p.ad_orthogonality, p.max_bound_bounded_arithmetic_instances_3_2, p.sp (W.comap (pushforward_x τ))]
theorem minimal_idempotent_structure.commutator_x {ε : sq_matrix n K} (p : minimal_idempotent_structure L U V a ε) (x y : vec_2 n K) : ad L K (ε *ᵥ x) *ᵥ y = ε *ᵥ ad L K x *ᵥ y := by
  rw [ad_antisymmetric_simultaneous_diagonalization_lie, ← (p.pr y).2.2, ad_antisymmetric_simultaneous_diagonalization_lie x, mulVec_neg]
theorem minimal_idempotent_structure.ad_mul_vec_swap_right {ε : sq_matrix n K} (p : minimal_idempotent_structure L U V a ε) (x y : vec_2 n K) : ε *ᵥ ad L K x *ᵥ y = ad L K (ε *ᵥ x) *ᵥ ε *ᵥ y := by
  rw [p.commutator_x, (p.pr x).2.2, (p.pr x).2.2, (p.pr _).2.1 (p.pr y).1]
theorem minimal_idempotent_structure.identity_is_polynomial_growth {ε : sq_matrix n K} (p : minimal_idempotent_structure L U V a ε) : structure_idempotent_commutation L U := fun x y m => by rw [← (p.pr y).2.1 m, ← (p.pr x).2.2]; exact (p.pr _).1
variable (L U V a) in
def main_conjunction_structure : Prop := ∃ x, x ∈ V ∧ ad L K a *ᵥ x = 0 ∧ (¬ ∀ v, v ∈ U → v ∈ of_lb_and L x) ∧ ∃ W : is_symplectic_form n K, (∀ v, v ∈ W → v ∈ U ∧ v ∈ of_lb_and L x) ∧
  (∀ u v, u ∈ V → v ∈ W → ad L K u *ᵥ v ∈ W) ∧ ∃ z, z ∈ W ∧ ¬ z = 0 ∧ IsNilpotent (ad L K z)
theorem main_conjunction_structure.map (o : main_conjunction_structure L (U.comap (pushforward_x τ.symm)) (V.comap (pushforward_x τ.symm)) (pushforward_x τ a)) : main_conjunction_structure L U V a := by
  simp only [main_conjunction_structure, (matrix_map_equiv_surjective τ).forall, (matrix_map_equiv_surjective τ).exists, Submodule.mem_comap, ad_mulVec_map_equiv, matrix_map_equiv_inverse_left, matrix_map_equiv_injective, eigenspace_map_iff] at o
  obtain ⟨x, x1, c0_prime_bound, n0_times_c0_cubed_bound, W, w_of_EE_identity, w_of_WEx_identity, z, integer_matrix_one, total_scale, power_p_minus_one_in_closure⟩ := o
  exact ⟨x, x1, c0_prime_bound, n0_times_c0_cubed_bound, W.comap (pushforward_x τ), w_of_EE_identity, w_of_WEx_identity, z, integer_matrix_one, total_scale, (IsNilpotent.map_iff τ.mapMatrix.injective).1 (by rwa [ad_map_equiv] at power_p_minus_one_in_closure)⟩
variable [CharZero K] [IsAlgClosed K] (left_kernel_of_one_minus_eps : J ∈ special_mu_set L)
include left_kernel_of_one_minus_eps
theorem nilpotent_element_exists (s : ∀ v ∈ V, ad L K x *ᵥ v ∈ V) (m : x ∈ V) (m' : y ∈ V) (d : ad L K x *ᵥ y ≠ 0) :
    ∃ z, z ∈ V ∧ ¬ z = 0 ∧ IsNilpotent (ad L K z) := by
  have scaling_factor_existence : ∀ (w v : vec_2 n K) (μ : K), μ ≠ 0 → ad L K w *ᵥ v = μ • v → IsNilpotent (ad L K v) := fun w v μ m e =>
    positive_cone_element_is_nilpotent (h := μ⁻¹ • w) (eigenvector_in_weight_space (i := 1) one_pos (by rw [ad_smul_linear_bilinear_symplectic_bounds, smul_mulVec, e, inv_smul_smul₀ m, Int.cast_one, one_smul]))
  obtain ⟨_, ⟨u, u1, rfl⟩, u0, μ, e⟩ := invariant_subspace_has_eigenvector (A := ad L K x) (W := V.map (ad L K x).mulVecLin)
    (by rintro _ ⟨u, g, rfl⟩; exact ⟨_, s u g, rfl⟩) ⟨y, m', rfl⟩ d
  rw [mulVecLin_apply] at u0 e
  by_cases k : IsNilpotent (ad L K x)
  · exact ⟨x, m, fun z => d (by rw [z, ad_zero_simultaneous_diagonalization_lie, zero_mulVec]), k⟩
  refine ⟨_, s u u1, u0, (eq_or_ne μ 0).elim (fun z => ad_nilpotent_from_orthogonality left_kernel_of_one_minus_eps (N := K ∙ x) (fun v f => ?_) fun w f => ?_) fun z => scaling_factor_existence x _ μ z e⟩
  · obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 f
    rw [mulVec_smul, ad_orthogonal_symmetric (e.trans (by rw [z, zero_smul])), smul_zero]; exact zero_mem _
  · obtain ⟨t, g⟩ := Submodule.mem_span_singleton.1 (f x (Submodule.mem_span_singleton_self x))
    obtain rfl : t = 0 := by_contra fun z => k (scaling_factor_existence w x t z g.symm)
    rw [← neg_eq_zero, ← ad_skew_orthogonality, ad_orthogonal_symmetric (g.symm.trans (zero_smul K x)), zero_dotProduct]
theorem idempotent_decomposition_cartan_subalgebra_spectral {ε : sq_matrix n K} (e1 : ε * ε = ε) (e2 : ∀ a, ε * ad L K a = ad L K a * ε) (g_inverse_lipschitz : is_ad_invariant L (LinearMap.range ε.mulVecLin))
    (admissible_from_relation : a ∈ LinearMap.range ε.mulVecLin) (H : reduction_data_lie_adjugation_intertwining L (LinearMap.range ε.mulVecLin) U a h V) :
    ∃ c, minimal_idempotent_structure L (LinearMap.range ε.mulVecLin) V c ε ∧ ∀ x, x ∈ is_rat_of L (LinearMap.range ε.mulVecLin) a ↔ x ∈ V ∧ ad L K c *ᵥ x = 0 := by
  classical
  have pr : ∀ x, ε *ᵥ x ∈ LinearMap.range ε.mulVecLin ∧ (x ∈ LinearMap.range ε.mulVecLin → ε *ᵥ x = x) ∧
      ∀ y, ε *ᵥ ad L K x *ᵥ y = ad L K x *ᵥ ε *ᵥ y := fun x => ⟨⟨x, rfl⟩, fun ⟨y, e⟩ => by
    rw [← e, mulVecLin_apply, mulVec_mulVec, e1], fun y => by rw [mulVec_mulVec, e2, mulVec_mulVec]⟩
  generalize LinearMap.range ε.mulVecLin = I at *
  obtain ⟨⟨-, -, v1, v2, s⟩, -, nd, sp, tor, it⟩ := H
  have i := ad_stabilizer_top_iff_stable.1 g_inverse_lipschitz.prop.2
  obtain ⟨_, ⟨b, bound_iterated, rfl⟩, max_bound_bounded_arithmetic_instances_3_2⟩ := Set.exists_max_image ((fun b => (spectrum K (ad L K b)).ncard) '' (I ⊓ LinearMap.ker (matrix_block_diagonal_support L a) : is_symplectic_form n K))
    id ((Set.finite_le_nat (Fintype.card (Fin n))).subset (by
      rintro _ ⟨b, -, rfl⟩
      refine (Set.ncard_le_ncard (t := (ad L K b).charpoly.roots.toFinset) fun μ f => Multiset.mem_toFinset.2 ((Polynomial.mem_roots
        (charpoly_monic _).ne_zero).2 (mem_spectrum_iff_isRoot_charpoly.1 f))).trans ?_
      rw [Set.ncard_coe_finset, ← charpoly_natDegree_eq_dim (ad L K b)]
      exact (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' _))) ⟨_, 0, zero_mem _, rfl⟩
  obtain ⟨c, c1, c2, abs_le_one_cases⟩ := jordan_decomposition_alg_closed left_kernel_of_one_minus_eps b
  have action_preserves_C : ad L K c *ᵥ a = 0 := adjoin_preserves_annihilation left_kernel_of_one_minus_eps c1 (ad_orthogonal_symmetric bound_iterated.2)
  have nat_seq_to_real_seq := adjoin_stays_in_ideal left_kernel_of_one_minus_eps i bound_iterated.1 c1
  obtain ⟨M, m1, double_poly_map⟩ := (separable_minpoly_implies_diagonalizable sp).M_of
  have k : ∀ x ∈ I, ad L K a *ᵥ x = 0 → ad L K c *ᵥ x = 0 → x ∈ tau_condition L I c := fun x f g g' => by
    obtain ⟨t, t1, -, t2⟩ := ad_action_nilpotent_on_join left_kernel_of_one_minus_eps i c2 (w_exists := I ⊓ LinearMap.ker (matrix_block_diagonal_support L a)) inf_le_left ⟨nat_seq_to_real_seq, ad_orthogonal_symmetric action_preserves_C⟩ (fun y f =>
      (max_bound_bounded_arithmetic_instances_3_2 _ ⟨y, f, rfl⟩).trans_eq (congrArg Set.ncard (Set.ext fun μ => by
        simp only [mem_spectrum_iff_isRoot_charpoly, (nilpotent_diff_implies_equivalence left_kernel_of_one_minus_eps (adjoin_preserves_annihilation left_kernel_of_one_minus_eps c1 (ad_self_zero b)) abs_le_one_cases).ad]))) (fun y f => ⟨i c y f.1,
      show ad L K a *ᵥ ad L K c *ᵥ y = 0 by
        rw [twisted_discriminant, ad_orthogonal_symmetric action_preserves_C, show ad L K a *ᵥ y = 0 from f.2, ad_zero_simultaneous_diagonalization_lie, zero_mulVec, mulVec_zero, add_zero]⟩) x
      (Submodule.mem_sup_left ⟨f, g⟩) g'
    rwa [sub_eq_zero.1 (bilinear_form_zero_on_ideal_implies_zero left_kernel_of_one_minus_eps i _ (sub_mem f t1.1) fun y o => ?_)]
    rw [ad_killing_form_symmetric, ← sub_add_cancel y (M *ᵥ ad L K a *ᵥ y), map_add, LinearMap.add_apply, t2 _ (Submodule.mem_sup_left
      ⟨sub_mem o (lift_matrix_invariance m1 (i a) _ (i a y o)), (double_poly_map y).1⟩), (double_poly_map y).2, adjugate_relation_inverse, mulVec_sub, g, ad_orthogonal_symmetric (adjoin_preserves_annihilation left_kernel_of_one_minus_eps t1.2 action_preserves_C)]
    simp
  have ac : ∀ x, ad L K c *ᵥ x = 0 → ad L K a *ᵥ x = 0 := fun x => adjoin_preserves_annihilation left_kernel_of_one_minus_eps (k a admissible_from_relation (ad_self_zero a) action_preserves_C).2
  have q : ∀ x, x ∈ is_rat_of L I a ↔ x ∈ V ∧ ad L K c *ᵥ x = 0 := fun x => ⟨fun f => ⟨((tor x).1 f).1, ad_orthogonal_symmetric (adjoin_preserves_annihilation left_kernel_of_one_minus_eps f.2 (ad_orthogonal_symmetric action_preserves_C))⟩,
    fun f => (tor x).2 ⟨f.1, ac x f.2⟩⟩
  obtain ⟨N, -, shift_two⟩ := c2.action_preserves_membership 0
  simp only [zero_smul, sub_zero] at shift_two
  exact ⟨c, ⟨pr, fun W f w g g' => (em _).imp_right fun z x o => (g_inverse_lipschitz.le_of_le (y := W ⊓ I) ⟨fun e => z (e.le ⟨g, g'⟩),
    ad_stabilizer_top_iff_stable.2 fun x y e => ⟨f x y e.1, i x y e.2⟩⟩ inf_le_right o).1, ⟨fun x f => (v1 f).1, fun f => v2 (le_antisymm
      (v1.trans inf_le_left) f), nat_seq_to_real_seq, fun x y f g => s x f y g⟩, nd, fun x => ⟨fun f => by rw [← shift_two, f, mulVec_zero],
    fun y f g => adjoin_preserves_annihilation left_kernel_of_one_minus_eps (k x f (ac x g) g).2⟩, fun x f g => ((q x).1 ((tor x).2 ⟨f, ad_orthogonal_symmetric (g a
      ((tor a).1 ⟨admissible_from_relation, Algebra.self_mem_adjoin_singleton K _⟩).1 action_preserves_C)⟩)).2, fun W f x g g' => Submodule.span_le.2
    (fun t o => f t ((q t).1 o.1).1 ((q t).1 o.1).2 (Submodule.eq_top_iff'.1 o.2)) (it ((q x).2 ⟨g, g'⟩))⟩, q⟩
end

section
open LieAlgebra
variable (left_kernel_of_one_minus_eps : J ∈ special_mu_set L) {U V : is_symplectic_form n ℂ} {a : vec_2 n ℂ} {ε : sq_matrix n ℂ} (p : minimal_idempotent_structure L U V a ε)
include left_kernel_of_one_minus_eps p
theorem simple_lie_algebra_embedding {w : vec_2 n ℂ} (ne : ε *ᵥ w ≠ 0) : ∃ (G : Type) (_ : LieRing G) (_ : LieAlgebra ℂ G) (_ : FiniteDimensional ℂ G)
    (_ : IsSimple ℂ G) (_ : IsKilling ℂ G) (j : G →ₗ[ℂ] vec_2 n ℂ) (π : vec_2 n ℂ →ₗ[ℂ] G), (∀ x, π (j x) = x) ∧ (∀ v, j (π v) = ε *ᵥ v) ∧
      (∀ x y, j ⁅x, y⁆ = almost_complex_lattice_automorphic.ad L ℂ (j x) *ᵥ j y) ∧ ∀ x y, killingForm ℂ G x y = kappa_abs_sum L (j x) (j y) := by
  letI := LT.left_right_mul L ℂ
  letI := LT.la L ℂ
  have := membership_implies_lie_property L ℂ left_kernel_of_one_minus_eps
  let G : LieIdeal ℂ (vec_2 n ℂ) := ⟨U, fun {x y} => p.identity_is_polynomial_growth x y⟩
  let π : vec_2 n ℂ →ₗ[ℂ] G := ε.mulVecLin.codRestrict U fun x => (p.pr x).1
  have h_valuation_lt_one : ∀ x : G, π x = x := fun x => Subtype.ext ((p.pr _).2.1 x.2)
  have h_pi_prop : ∀ x y, π (almost_complex_lattice_automorphic.ad L ℂ x *ᵥ y) = ⁅π x, π y⁆ := fun x y => Subtype.ext (p.ad_mul_vec_swap_right x y)
  have exists_commute : ∀ x : G, (∀ y : G, ⁅x, y⁆ = 0) → x.1 = 0 := fun x f => ad_action_zero_on_ideal_implies_zero left_kernel_of_one_minus_eps p.identity_is_polynomial_growth x.2 fun y g => congrArg Subtype.val (f ⟨y, g⟩)
  have : IsSimple ℂ G := ⟨fun N => or_iff_not_imp_left.2 fun z => by
    obtain ⟨w, w_of_EE_identity, w_is_grade_zero⟩ : ∃ w ∈ N, w ≠ 0 := by simpa [LieSubmodule.eq_bot_iff] using z
    refine eq_top_iff.2 fun x _ => h_valuation_lt_one x ▸ (p.min (N.toSubmodule.comap π) (fun x y f => show π _ ∈ N by
      rw [h_pi_prop]; exact N.lie_mem f) w (show π _ ∈ N by rwa [h_valuation_lt_one]) w.2).resolve_left (fun f => w_is_grade_zero (Subtype.ext f)) x x.2,
    fun f => ne (exists_commute (π _) (f.trivial _))⟩
  exact ⟨G, inferInstance, inferInstance, inferInstance, this, Top.U.killing_form_is_killing_lie_algebra_intertwining G, U.subtype, π, h_valuation_lt_one, fun _ => rfl, fun _ _ => rfl,
    fun x y => (LinearMap.congr_fun₂ (G.killingForm_eq ℂ _) x y).trans (bracket_of_function_space_elements L ℂ _ _)⟩
theorem trace_nilpotency_bound (σ : fixed_weight_structure) {c : ℂ} (e : c ∈ spectrum ℂ (almost_complex_lattice_automorphic.ad L ℂ (ε *ᵥ S σ (-I • unit_conjugate J)))) : c ^ 3 = c := by
  obtain ⟨v, v0, g⟩ := spectrum_iff_eigenvalue_cartan_subalgebra_spectral.1 e
  have t : ∀ v, B L (-I • unit_conjugate J) (B L (-I • unit_conjugate J) (B L (-I • unit_conjugate J) v)) = B L (-I • unit_conjugate J) v := fun v => by
    simp only [map_smul, LinearMap.smul_apply, smul_smul]
    rw [b_eq_ad_mul_vec, b_eq_ad_mul_vec, b_eq_ad_mul_vec, mulVec_mulVec, mulVec_mulVec, ← pow_three' (almost_complex_lattice_automorphic.ad L ℂ _), ad_left_cubed_is_neg_self left_kernel_of_one_minus_eps, neg_mulVec, neg_mul_neg, I_mul_I]; module
  have t := congrArg (fun w => ε *ᵥ S σ w) (t (S σ.symm v))
  simp only [s_preserves_b, s_symm_inverse_left] at t
  rw [b_eq_ad_mul_vec, b_eq_ad_mul_vec, b_eq_ad_mul_vec, p.ad_mul_vec_swap_right, p.ad_mul_vec_swap_right, ← p.commutator_x, g, mulVec_smul, g, mulVec_smul, mulVec_smul, g, smul_smul, smul_smul] at t
  exact (pow_three' c).trans (smul_left_injective ℂ v0 t)
theorem from_conditions_cartan_subalgebra_spectral (left_right_mul : main_inductive_step_property) (product_height : m_property) {E r} {A : Matrix (Fin r) (Fin r) ℤ} (P : root_data_structure L J E A ⊤) (cm : matrix_entrywise_bounded_analytic E)
    (le_add_dup : ¬ Ab A (Set.range P.μ)) {σ₀ : fixed_weight_structure} (u : P.μ σ₀ ≠ 0) (ne : ∀ i, ε *ᵥ P.e i ≠ 0)
    (e : ∀ σ, ∃ x, x ∈ V ∧ almost_complex_lattice_automorphic.ad L ℂ a *ᵥ x = 0 ∧ same_charpoly_under_rep L (ε *ᵥ S σ (-I • unit_conjugate J)) x) : main_conjunction_structure L U V a := by
  obtain ⟨G, _, _, _, _, _, j, π, delta_x_expansion_sum, delta_eq_difference, h_main_implication, commutator_prop_imp⟩ := simple_lie_algebra_embedding left_kernel_of_one_minus_eps p (ne ⟨0, P.eval_shift_hom.2⟩)
  have inj : Function.Injective j := Function.LeftInverse.injective delta_x_expansion_sum
  have ring_int_embedding : ∀ x, j x = 0 ↔ x = 0 := fun x => map_eq_zero_iff j inj
  have unit_from_witt_vector : ∀ x, j x ∈ U := fun x => by rw [← delta_x_expansion_sum x, delta_eq_difference]; exact (p.pr _).1
  have trace_zero_sl2_subalgebra : ∀ v ∈ U, ∃ x, j x = v := fun v f => ⟨π v, (delta_eq_difference v).trans ((p.pr v).2.1 f)⟩
  have h_pi_prop : ∀ x y, π (almost_complex_lattice_automorphic.ad L ℂ x *ᵥ y) = ⁅π x, π y⁆ := fun x y => inj (by rw [h_main_implication, delta_eq_difference, delta_eq_difference, delta_eq_difference, p.ad_mul_vec_swap_right])
  obtain ⟨H, hH⟩ : ∃ H : LieSubalgebra ℂ G, ∀ x, x ∈ H ↔ almost_complex_lattice_automorphic.ad L ℂ a *ᵥ j x = 0 := ⟨⟨LinearMap.ker (matrix_block_diagonal_support L a ∘ₗ j), fun {x y} f g =>
    show almost_complex_lattice_automorphic.ad L ℂ a *ᵥ j ⁅x, y⁆ = 0 by rw [h_main_implication, (p.ad_orthogonality (j x)).2 (j y) (unit_from_witt_vector x) f g, mulVec_zero]⟩, fun _ => Iff.rfl⟩
  obtain ⟨W, hW⟩ : ∃ W : LieSubalgebra ℂ G, ∀ x, x ∈ W ↔ j x ∈ V := ⟨⟨V.comap j, fun {x y} f g =>
    show j ⁅x, y⁆ ∈ V by rw [h_main_implication]; exact p.le.2.2.2 _ _ f g⟩, fun _ => Iff.rfl⟩
  have hi : ∀ x, x ∈ W ⊓ H ↔ j x ∈ V ∧ almost_complex_lattice_automorphic.ad L ℂ a *ᵥ j x = 0 := fun x => by rw [LieSubalgebra.mem_inf, hW, hH]
  obtain ⟨k, ⟨b⟩⟩ := cartan_subalgebra_finite_dimensional (H := H) (fun x f y g => (ring_int_embedding _).1 ((h_main_implication x y).trans ((p.ad_orthogonality _).2 _ (unit_from_witt_vector x) ((hH x).1 f) ((hH y).1 g))))
    fun y f => by
      obtain ⟨c, rfl⟩ := trace_zero_sl2_subalgebra a p.le.2.2.1
      exact (hH y).2 ((p.ad_orthogonality _).1 (by rw [← h_main_implication, ← h_main_implication, f c ((hH c).2 (ad_self_zero _)), map_zero]))
  have proper_subgroup_existence : ∀ x v, v ∈ span_implies x ↔ j v ∈ of_lb_and L (j x) := fun x v => ⟨fun f => Submodule.mem_comap.1 (iSup_le (a := (of_lb_and L (j x)).comap j)
    (fun i w g => Submodule.mem_comap.2 (gv_minus_v_in_submodule.2 (eigenvector_in_weight_space (i := i) trivial (by
      rw [← h_main_implication, ← map_smul]; exact congrArg j (End.mem_eigenspace_iff.1 g))))) f), fun f => by
    rw [← delta_x_expansion_sum v]
    exact Submodule.mem_comap.1 (connected_group_induction _ (fun i _ w g => Submodule.mem_comap.2 (Submodule.mem_iSup_of_mem i
      (End.mem_eigenspace_iff.2 (by rw [ad_apply, ← delta_x_expansion_sum x, ← h_pi_prop, g, map_smul])))) (gv_minus_v_in_submodule.1 f))⟩
  have e' : ∀ σ, ∃ x ∈ W ⊓ H, same_charpoly_under_rep L (ε *ᵥ S σ (-I • unit_conjugate J)) (j x) := fun σ => by
    obtain ⟨x, x1, c0_prime_bound, n0_times_c0_cubed_bound⟩ := e σ
    obtain ⟨x, rfl⟩ := trace_zero_sl2_subalgebra x (p.le.1 x x1)
    exact ⟨x, (hi x).2 ⟨x1, c0_prime_bound⟩, n0_times_c0_cubed_bound⟩
  choose x x1 n0_times_c0_cubed_bound using e'
  have sp : ∀ σ c, c ∈ spectrum ℂ (almost_complex_lattice_automorphic.ad L ℂ (j (x σ))) ↔ c ∈ spectrum ℂ (almost_complex_lattice_automorphic.ad L ℂ (ε *ᵥ S σ (-I • unit_conjugate J))) := fun σ c => by
    simp only [mem_spectrum_iff_isRoot_charpoly, (n0_times_c0_cubed_bound σ).ad]
  choose μ m1 double_poly_map ad_J_is_idempotent_cubed using fun σ => negated_fin_embedding b ⟨x σ, (x1 σ).2⟩ fun c y y0_in_domain_X f =>
    trace_nilpotency_bound left_kernel_of_one_minus_eps p σ ((sp σ c).1 (spectrum_iff_eigenvalue_cartan_subalgebra_spectral.2 ⟨j y, mt (ring_int_embedding y).1 y0_in_domain_X, by rw [← h_main_implication, f, map_smul]⟩))
  have nd : ∀ σ, μ σ ∈ onepoint_image_finset_probabilistic_independence_bounds b W := fun σ => ⟨m1 σ, _, x1 σ, double_poly_map σ⟩
  have red : approximable_by_witness H W := by
    refine ⟨fun y f g => (ring_int_embedding y).1 (p.nd _ ((hW y).1 f) fun z o => ?_), fun y f g => (hH y).2 (p.max_bound_bounded_arithmetic_instances_3_2 _ ((hW y).1 f) fun z o o' => ?_),
      fun y f => ?_⟩
    · obtain ⟨z, rfl⟩ := trace_zero_sl2_subalgebra z (p.le.1 z o)
      exact (commutator_prop_imp y z).symm.trans (g z ((hW z).2 o))
    · obtain ⟨z, rfl⟩ := trace_zero_sl2_subalgebra z (p.le.1 z o)
      rw [← h_main_implication, g z ((hi z).2 ⟨o, o'⟩), map_zero]
    · rw [← delta_x_expansion_sum y]
      refine Submodule.mem_comap.1 (p.sp _ (fun z o o' g => ?_) _ ((hi y).1 f).1 ((hi y).1 f).2)
      obtain ⟨z, rfl⟩ := trace_zero_sl2_subalgebra z (p.le.1 z o)
      rw [Submodule.mem_comap, delta_x_expansion_sum]
      exact Submodule.subset_span ⟨(hi z).2 ⟨o, o'⟩, Submodule.eq_top_iff'.2 fun v => (proper_subgroup_existence z v).2 (g _)⟩
  obtain ⟨y, one_le_y_x, h_zero_set_cover, s, s1, s2, cancellation_mod_three, existence_bound_nat_param⟩ := left_right_mul G H k b W red (fun z => p.le.2.1 fun y f => by
      obtain ⟨y, rfl⟩ := trace_zero_sl2_subalgebra y f
      exact (hW y).1 (z.ge (LieSubalgebra.mem_top y))) ⟨_, nd σ₀.symm, fun z => u (funext fun i => by
      obtain ⟨v, v0, g⟩ := spectrum_iff_eigenvalue_cartan_subalgebra_spectral.1 ((sp σ₀.symm (P.μ σ₀ i)).2 (spectrum_iff_eigenvalue_cartan_subalgebra_spectral.2 ⟨_, ne i, by
        rw [← p.ad_mul_vec_swap_right, ← b_eq_ad_mul_vec, (cocycle_property P cm σ₀ i).1, mulVec_smul]⟩))
      rw [← delta_x_expansion_sum (x _), delta_eq_difference, p.commutator_x, ← delta_eq_difference, h_pi_prop, delta_x_expansion_sum, ad_J_is_idempotent_cubed _ z, map_zero] at g
      exact Int.cast_eq_zero.1 ((smul_eq_zero.1 g.symm).resolve_right v0))⟩ fun ⟨ϖ, w, t⟩ => by
      obtain ⟨l, ρ, r1, r2, minimum_exponential_sum_implies_zero_derivative⟩ := faithful_finite_dim_rep_of_simple_lie_algebra b product_height w
      have fin24_to_fin4_integer_table : ∀ u v, (ρ ∘ₗ π) (almost_complex_lattice_automorphic.ad L ℂ u *ᵥ v) = (ρ ∘ₗ π) u * (ρ ∘ₗ π) v - (ρ ∘ₗ π) v * (ρ ∘ₗ π) u := fun u v =>
        (congrArg ρ (h_pi_prop u v)).trans (r1 _ _)
      refine le_add_dup (abelian_range_conclusion P cm (ρ ∘ₗ π) (fun u v => (fin24_to_fin4_integer_table u v).symm) (fun i z => ne i ((delta_eq_difference _).symm.trans ((ring_int_embedding _).2 (r2 _ z)))) u fun σ => ?_)
      have f := minimum_exponential_sum_implies_zero_derivative _ (x1 σ).2 _ (double_poly_map σ) (t _ (nd σ))
      have g := n0_times_c0_cubed_bound σ l _ fin24_to_fin4_integer_table
      rw [← delta_eq_difference, LinearMap.comp_apply, LinearMap.comp_apply, delta_x_expansion_sum, delta_x_expansion_sum] at g
      simpa only [structure_equiv_lift, mem_spectrum_iff_isRoot_charpoly, ← g, LinearMap.comp_apply] using f
  obtain ⟨z, w, d⟩ : ∃ z w : s, ⁅z, w⁆ ≠ 0 := by
    by_contra! c
    exact s1 ((LieSubalgebra.eq_bot_iff s).2 fun z f => congrArg Subtype.val ((IsKilling.ker_killingForm_eq_bot ℂ s).le
      (x := ⟨z, f⟩) (LinearMap.ext fun w => by
        rw [killingForm_apply_apply, show LieAlgebra.ad ℂ s _ = 0 from LinearMap.ext (c _)]; simp)))
  refine ⟨j y, ((hi y).1 one_le_y_x).1, ((hi y).1 one_le_y_x).2, fun f => h_zero_set_cover (Submodule.eq_top_iff'.2 fun v => (proper_subgroup_existence y v).2 (f _ (unit_from_witt_vector v))),
    s.toSubmodule.map j, ?_, ?_, nilpotent_element_exists left_kernel_of_one_minus_eps ?_ ⟨_, z.2, rfl⟩ ⟨_, w.2, rfl⟩ fun f => d (Subtype.ext ((ring_int_embedding _).1 ((h_main_implication _ _).trans f)))⟩
  · rintro _ ⟨v, f, rfl⟩
    exact ⟨unit_from_witt_vector v, (proper_subgroup_existence y v).1 (existence_bound_nat_param f)⟩
  · rintro u _ f ⟨v, g, rfl⟩
    obtain ⟨u, rfl⟩ := trace_zero_sl2_subalgebra u (p.le.1 u f)
    exact ⟨_, (s.mem_normalizer_iff _).1 (cancellation_mod_three ((hW u).2 f)) v g, h_main_implication u v⟩
  · rintro _ ⟨v, g, rfl⟩
    exact ⟨_, s.lie_mem z.2 g, h_main_implication _ v⟩
end

variable {D : data_bundle_almost_complex_lattice_automorphic}
open scoped Matrix.Norms.Operator in
theorem ad_cubed_zero_pairing {Z : vec_2 D.n ℂ} (e : ad D.L ℂ Z ^ 3 = 0) (v : vec_2 D.n ℂ) : same_charpoly_under_rep D.L (D.e2 Z *ᵥ v) v := fun m ρ k => by
  have z : commutator_x D.L ℂ Z (commutator_x D.L ℂ Z (commutator_x D.L ℂ Z v)) = 0 := by
    rw [commutator_x, commutator_x, commutator_x, mulVec_mulVec, mulVec_mulVec, ← pow_three', e, zero_mulVec]
  have := ode_submodule_invariance (ρ Z) (φ := fun t : ℂ => ρ v + t • ρ (commutator_x D.L ℂ Z v) + ((2 : ℂ)⁻¹ * t ^ 2) • ρ (commutator_x D.L ℂ Z (commutator_x D.L ℂ Z v))) fun t =>
    ((((hasDerivAt_id' t).smul_const _).const_add _).fun_add (((hasDerivAt_pow 2 t).const_mul (2 : ℂ)⁻¹).smul_const _)).congr_deriv (by
      have a := k Z (commutator_x D.L ℂ Z (commutator_x D.L ℂ Z v))
      rw [z, map_zero] at a
      simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
      linear_combination (norm := module) k Z v + t • k Z (commutator_x D.L ℂ Z v) + ((2 : ℂ)⁻¹ * t ^ 2) • a)
  simp only [one_smul, one_pow, mul_one, zero_smul, zero_pow two_ne_zero, mul_zero, add_zero] at this
  rw [← this, charpoly_mul_comm, ← mul_assoc, mul_eq_one_comm.1 (euler_ode_trivial_solution ℂ (ρ Z)), one_mul, data_bundle_almost_complex_lattice_automorphic.e2, add_mulVec, add_mulVec, one_mulVec, smul_mulVec, sq,
    ← mulVec_mulVec, map_add, map_add, map_smul]; rfl
theorem pairing_on_real_form {x y : vec_2 D.n ℝ} (a : x ∈ D.X) (b : y ∈ D.X) : same_charpoly_under_rep D.L (-I • unit_conjugate y) (-I • unit_conjugate x) := by
  obtain ⟨v, c, rfl⟩ := (complexify_cone_eq_image (X_mem_domain_of_L b)).1.le ((on_X_is_X b).ge a)
  refine (positive_diff_implies_equivalence (y := -I • (unit_conjugate y + I • evaluated_family_in_kernel D.L y v)) (h := I • unit_conjugate y) (ext_implies_group_action_axioms le_rfl (by
    rw [ad_smul_linear_bilinear_symplectic_bounds, smul_mulVec, mulVec_smul, ad_self_zero, smul_zero, smul_zero])) ?_).symm.trans (positive_diff_implies_equivalence (ext_implies_group_action_axioms le_rfl (ad_self_zero _)) ?_)
  · rw [← smul_sub, add_sub_cancel_left]
    refine Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (eigenvector_in_weight_space (i := 1) one_pos ?_))
    rw [ad_smul_linear_bilinear_symplectic_bounds, smul_mulVec, show ad D.L ℂ (unit_conjugate y) *ᵥ _ = _ from eigenvalue_neg_I_lie c.1, smul_smul]; simp
  · rw [← smul_sub, ← neg_sub]
    refine Submodule.smul_mem _ _ (neg_mem (eigenvector_in_weight_space (i := 1) one_pos ?_))
    rw [ad_smul_linear_bilinear_symplectic_bounds, smul_mulVec, show ad D.L ℂ (unit_conjugate _) *ᵥ _ = _ from eigenvalue_I_of_shifted_vector (X_mem_domain_of_L b) c, smul_smul]; simp

theorem main_result_with_structural_hypotheses (l1 : matrix_quadratic_form_bounds.inverse_sq_list) (on : automorphic_forms_lie_algebra.local_trivialization_exists) (linear_form_in_ideal : coefficient_valuation_transfer) (block_to_move_alt : function_growth_property) (product_height : m_property) (left_right_mul : main_inductive_step_property) : pairing_condition_property := by
  intro D l _ ε U a admissible_from_relation h V y hy submatrix_2 implies_E ⟨e1, e2, g_inverse_lipschitz⟩ H ht
  obtain ⟨J, delta_x_expansion_sum, E, r, A, cm, P, -⟩ := linear_form_in_ideal D.n D.L D.y₀ D.mem ⟨Nat.pos_of_ne_zero fun z => submatrix_2.1
    (funext fun i => (Fin.cast z i).elim0), submatrix_2.2⟩
  have left_kernel_of_one_minus_eps := X_mem_domain_of_L delta_x_expansion_sum
  obtain ⟨eisenstein_lambert_series, le_add_dup⟩ := not_or.1 fun f => implies_E (((block_to_move_alt _ _ J left_kernel_of_one_minus_eps E r A P cm).1 f).imp fun g => Exists.imp fun m ⟨c⟩ =>
    Top.U.orbit_nonempty_transfer l1 on c ((on_X_is_X delta_x_expansion_sum).ge (mem_connectedComponentIn D.mem)))
  obtain ⟨σ₀, u⟩ := Top.U.nonzero_mu_component P left_kernel_of_one_minus_eps eisenstein_lambert_series
  obtain ⟨c, p, q⟩ := idempotent_decomposition_cartan_subalgebra_spectral left_kernel_of_one_minus_eps e1 e2 g_inverse_lipschitz admissible_from_relation H
  obtain ⟨τ, i, ne⟩ : ∃ (τ : lie_adjugation_intertwining.def_null_condition l ≃+* ℂ) (i : Fin r), ε.map τ *ᵥ P.e i ≠ 0 := by
    obtain ⟨τ⟩ := almost_complex_lattice_automorphic.E.ultrametric_frobenius_embedding.complex_padic_algcl_ring_equiv (p := l)
    by_contra! z
    have p' := p.map τ.symm
    refine p'.le.2.1 fun x f => ?_
    rw [← (p'.pr x).2.1 f, show ε.map τ.symm *ᵥ x = 0 from gen P (W := LinearMap.ker (ε.map τ.symm).mulVecLin)
      (fun v _ w (g : ε.map τ.symm *ᵥ w = 0) => ((p'.pr v).2.2 w).trans (by rw [g, mulVec_zero])) (fun σ i =>
        (matrix_map_equiv_injective σ.symm).1 ((s_matrix_compat σ.symm _ _).trans (by rw [s_symm_inverse_right]; exact z (τ.symm.trans σ.symm) i))) (Top.U.element_in_span_top x)]
    exact zero_mem _
  have p' := p.map τ
  obtain ⟨x, x1, c0_prime_bound, n0_times_c0_cubed_bound, W, w_of_EE_identity, w_of_WEx_identity, z, W_cubed_zero⟩ := (from_conditions_cartan_subalgebra_spectral left_kernel_of_one_minus_eps p' left_right_mul product_height P cm le_add_dup u (Set.eq_univ_iff_forall.1 (P.eval_shift_hom.1.con
    {i | ε.map τ *ᵥ P.e i ≠ 0} ⟨i, ne⟩ fun i f j g z => smul_ne_zero (Int.cast_ne_zero (α := ℂ).2 g) f (by
      rw [← mulVec_smul, ← (three_way_shifted_sum P).he, b_eq_ad_mul_vec, b_eq_ad_mul_vec, ← p'.commutator_x, ← p'.commutator_x, z, ad_zero_simultaneous_diagonalization_lie, zero_mulVec, ad_zero_simultaneous_diagonalization_lie, zero_mulVec]))) fun σ => by
    obtain ⟨s, Z, integer_matrix_one, total_scale⟩ := ht (σ.trans τ.symm)
    obtain ⟨x, x1, c0_prime_bound⟩ := charpoly_transfer_corollary _ D.L _ _ ⟨J, left_kernel_of_one_minus_eps⟩ g_inverse_lipschitz U a admissible_from_relation h V H _ total_scale
    have k : ∀ t : List (sq_matrix D.n ℂ), (∀ M ∈ t, ∀ v, same_charpoly_under_rep D.L (M *ᵥ v) v) → same_charpoly_under_rep D.L (t.prod *ᵥ (-I • unit_conjugate y)) (-I • unit_conjugate J) := fun t => by
      induction t with
      | nil => exact fun _ => by rw [List.prod_nil, one_mulVec]; exact pairing_on_real_form delta_x_expansion_sum hy
      | cons M t ih =>
        intro f
        rw [List.prod_cons, ← mulVec_mulVec]
        exact (f M List.mem_cons_self _).trans (ih fun N g => f N (List.mem_cons_of_mem _ g))
    have f := same_charpoly_under_rep.map τ c0_prime_bound
    rw [matrix_map_equiv_commutes_mulVec, show ∀ v : vec_2 D.n ℂ, pushforward_x τ (σ.trans τ.symm ∘ v) = pushforward_x σ v from fun v => matrix_map_equiv_inverse_right τ _] at f
    exact ⟨pushforward_x τ x, Submodule.mem_comap.2 (by rw [matrix_map_equiv_inverse_left]; exact ((q x).1 x1).1), by rw [ad_mulVec_map_equiv, ((q x).1 x1).2, map_zero],
      same_charpoly_under_rep.trans (fun m ρ g => (((k _ (List.forall_mem_ofFn_iff.2 fun i => ad_cubed_zero_pairing (integer_matrix_one i))).map σ) m (ρ ∘ₗ (ε.map τ).mulVecLin)
        fun v w => (congrArg ρ (p'.ad_mul_vec_swap_right v w)).trans (g _ _)).symm) f⟩).map τ
  exact ⟨x, (q x).2 ⟨x1, c0_prime_bound⟩, n0_times_c0_cubed_bound, W, w_of_EE_identity, fun v f => mem_ad_stabilizer_iff.2 fun w => w_of_WEx_identity v w f, z, W_cubed_zero⟩

end almost_complex_lattice_automorphic.LT.A.K
