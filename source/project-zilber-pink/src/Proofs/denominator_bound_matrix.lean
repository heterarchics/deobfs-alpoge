import Proofs.descent_approximation_framework
import Proofs.intertwining_eigenspace
import Proofs.adjoint_action_invariance
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.descent_approximation_framework.transfer_data_structure_weight_decomposition_proximity
open Matrix almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.galois_descent_framework.adjoint_action_invariant_subspace almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.A
open W (commutant_of_lie_element over_morphism_component_properties integrality_conditions_main irreducibility_and_nonzero theta_functoriality denominators_bounded_by root_system_parameters section_data multiplicative_submultiplicative)

section
variable {a b c N M : ℕ} {α α' : Matrix (Fin a) (Fin b) ℚ} {β : Matrix (Fin b) (Fin c) ℚ}
theorem integer_matrix_iff_scalar_multiple : denominators_bounded_by N α ↔ ∃ q : ℕ, 0 < q ∧ q ≤ N ∧ ∀ i j, (q : ℚ) * α i j ∈ (⊥ : Subring ℚ) :=
  exists_congr fun q => and_congr_right fun q0 => and_congr_right fun _ => forall₂_congr fun i j => by
    rw [Subring.mem_bot]
    refine ⟨fun ⟨k, h⟩ => ⟨(α i j).num * k, by rw [h]; push_cast; rw [← Rat.den_mul_eq_num]; ring⟩, fun ⟨z, h⟩ => ?_⟩
    have : α i j = Rat.divInt z q := by
      rw [Rat.divInt_eq_div, h, Int.cast_natCast, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 q0.ne')]
    exact Int.natCast_dvd_natCast.1 (this ▸ Rat.den_dvd z q)
theorem denominator_bound_monotone (h : denominators_bounded_by N α) (l : N ≤ M) : denominators_bounded_by M α := h.imp fun _ k => ⟨k.1, k.2.1.trans l, k.2.2⟩
theorem den_cocycle_identity (h : denominators_bounded_by N α) (k : denominators_bounded_by M β) : denominators_bounded_by (N * M) (α * β) := by
  obtain ⟨q, q0, q_bracket_bound, h⟩ := integer_matrix_iff_scalar_multiple.1 h
  obtain ⟨p, p0, p1, k⟩ := integer_matrix_iff_scalar_multiple.1 k
  refine integer_matrix_iff_scalar_multiple.2 ⟨q * p, Nat.mul_pos q0 p0, Nat.mul_le_mul q_bracket_bound p1, fun i j => ?_⟩
  rw [Matrix.mul_apply, Finset.mul_sum]
  exact sum_mem fun l _ => by rw [Nat.cast_mul, mul_mul_mul_comm]; exact mul_mem (h i l) (k l j)
theorem denominator_bound_additive (h : denominators_bounded_by N α) (k : denominators_bounded_by M α') : denominators_bounded_by (N * M) (α + α') := by
  obtain ⟨q, q0, q_bracket_bound, h⟩ := integer_matrix_iff_scalar_multiple.1 h
  obtain ⟨p, p0, p1, k⟩ := integer_matrix_iff_scalar_multiple.1 k
  refine integer_matrix_iff_scalar_multiple.2 ⟨q * p, Nat.mul_pos q0 p0, Nat.mul_le_mul q_bracket_bound p1, fun i j => ?_⟩
  convert add_mem (mul_mem (natCast_mem _ p) (h i j)) (mul_mem (natCast_mem _ q) (k i j)) using 1
  rw [Matrix.add_apply]; push_cast; ring
theorem scaled_aeval_is_integer (A : Matrix (Fin a) (Fin b) ℤ) : denominators_bounded_by 1 (A.map (Int.cast : ℤ → ℚ)) := ⟨1, one_pos, le_rfl, fun _ _ => by simp⟩
theorem transposed_property_preserved (h : denominators_bounded_by N α) : denominators_bounded_by N αᵀ := h.imp fun _ k => ⟨k.1, k.2.1, fun i j => k.2.2 j i⟩
theorem exists_rational_scalar_multiple_centralizer_extension (h : denominators_bounded_by N α) : ∃ q : ℕ, 0 < q ∧ q ≤ N ∧ ∀ x, ∃ y, cast_vec_int_to_rat y = (q : ℚ) • α *ᵥ cast_vec_int_to_rat x := by
  obtain ⟨q, q0, q_bracket_bound, h⟩ := integer_matrix_iff_scalar_multiple.1 h
  choose A hA using fun i j => Subring.mem_bot.1 (h i j)
  exact ⟨q, q0, q_bracket_bound, fun x => ⟨of A *ᵥ x, funext fun i => by simp [cast_vec_int_to_rat, mulVec, dotProduct, hA, Finset.mul_sum, mul_assoc]⟩⟩
theorem power_ge_self (K X : ℕ) : K ≤ (X + 2) ^ K := Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega) K)
end
variable {D₀ D : data_bundle_almost_complex_lattice_automorphic} {ι : Matrix (Fin D.n) (Fin D₀.n) ℚ} {N X : ℕ}
theorem e_is {ω : sq_matrix D.n ℚ} (h : ω ∈ commutant_of_lie_element D) : is_idempotent_adjoint_compatible D ω := fun z => (h z).symm
theorem real_inner_product_compatibility (D : data_bundle_almost_complex_lattice_automorphic) : transpose_relation D.L ℚ = (transpose_relation D.L ℤ).map (Int.cast : ℤ → ℚ) := rfl
theorem gen (b : theta_functoriality D₀ D ι N X) {P : nat_le_mul_class D.n} (h : ∀ ω ∈ commutant_of_lie_element D, ∀ x, ω *ᵥ ι *ᵥ x ∈ P) (v : vec_2 D.n ℚ) : v ∈ P :=
  (b.2.2.2.2.2.trans (Submodule.span_le.2 (by rintro _ ⟨ω, x, w, rfl⟩; exact h ω w x))) trivial
theorem is_lift_unique (b : theta_functoriality D₀ D ι N X) {s t : sq_matrix D.n ℚ} (hs : ∀ ω ∈ commutant_of_lie_element D, ω * s = s * ω) (ht : ∀ ω ∈ commutant_of_lie_element D, ω * t = t * ω)
    (e : s * ι = t * ι) : s = t := mulVec_injective (funext (gen b (P := LinearMap.eqLocus s.mulVecLin t.mulVecLin) fun ω w x => by
  change s *ᵥ _ = t *ᵥ _
  simp only [mulVec_mulVec, ← Matrix.mul_assoc, ← hs ω w, ← ht ω w]
  rw [Matrix.mul_assoc, e, Matrix.mul_assoc]))
theorem ext (s₀ : irreducibility_and_nonzero D₀) {s : sq_matrix D₀.n ℚ} (h : ∀ ω ∈ commutant_of_lie_element D₀, ω * s = s * ω) : ∃ c : ℕ, ∀ D ι N X, theta_functoriality D₀ D ι N X →
    ∃ t, t * ι = ι * s ∧ (∀ ω ∈ commutant_of_lie_element D, ω * t = t * ω) ∧ denominators_bounded_by ((N + 2) ^ c) t := by
  let R := Algebra.adjoin ℚ (Set.range fun x => toLinAlgEquiv' (ad D₀.L ℚ x))
  haveI : Nontrivial (vec_2 D₀.n ℚ) := by
    obtain ⟨i, -⟩ := Function.ne_iff.1 s₀.1
    haveI : Nonempty (Fin D₀.n) := ⟨i⟩
    infer_instance
  haveI : IsSimpleModule R (vec_2 D₀.n ℚ) := 
    { eq_bot_or_eq_top := fun U => Or.imp (Submodule.restrictScalars_eq_bot_iff _ _ _).1
        (Submodule.restrictScalars_eq_top_iff _ _ _).1
        (s₀.2 (U.restrictScalars ℚ) fun x y m => U.smul_mem (⟨_, Algebra.subset_adjoin ⟨x, rfl⟩⟩ : R) m) }
  obtain ⟨⟨r, hr⟩, e⟩ := jacobson_density (R := R) ⟨s.mulVecLin.toAddHom, fun φ v => by
    have k : ∀ v, LinearMap.toMatrix' (φ.restrictScalars ℚ) *ᵥ v = φ v := fun v => LinearMap.toMatrix'_mulVec _ v
    have := h (LinearMap.toMatrix' (φ.restrictScalars ℚ)) fun z => mulVec_injective (funext fun v => by
      rw [← mulVec_mulVec, ← mulVec_mulVec, k, k]
      exact φ.map_smul (⟨_, Algebra.subset_adjoin ⟨z, rfl⟩⟩ : R) v)
    change s *ᵥ φ v = φ (s *ᵥ v)
    rw [← k, ← k, mulVec_mulVec, mulVec_mulVec, this]⟩ (Finset.univ.image fun i => Pi.single i 1)
  obtain rfl : s = toLinAlgEquiv'.symm r := Matrix.ext fun i j => by
    have := congrFun (e _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))) i
    change (s *ᵥ _) i = r _ i at this
    rw [mulVec_single_one] at this
    refine this.trans (congrFun (congrArg r (funext fun k => by simp [Pi.single_apply])) i)
  clear e h
  induction hr using Algebra.adjoin_induction with
  | mem r m =>
    obtain ⟨x, rfl⟩ := m
    refine ⟨1 + ∏ k, (x k).den, fun D ι N X b => ⟨ad D.L ℚ (ι *ᵥ x), by rw [AlgEquiv.symm_apply_apply, b.2.2.1], fun ω w => w _, ?_⟩⟩
    obtain ⟨q, q0, q_bracket_bound, k⟩ := integer_matrix_iff_scalar_multiple.1 (den_cocycle_identity b.1 (β := of fun k (_ : Fin 1) => x k)
      ⟨_, Finset.prod_pos fun k _ => (x k).pos, le_rfl, fun i _ => Finset.dvd_prod_of_mem (fun k => (x k).den) (Finset.mem_univ i)⟩)
    refine integer_matrix_iff_scalar_multiple.2 ⟨q, q0, q_bracket_bound.trans (by rw [pow_add, pow_one]; exact Nat.mul_le_mul (by omega) (power_ge_self _ _)), fun i j => ?_⟩
    rw [ad, Matrix.sum_apply, Finset.mul_sum]
    exact sum_mem fun l _ => by
      rw [Matrix.smul_apply, smul_eq_mul, ← mul_assoc]; exact mul_mem (k l 0) (intCast_mem _ _)
  | algebraMap q => exact ⟨q.den, fun D ι N X b => ⟨q • 1, by simp [Algebra.algebraMap_eq_smul_one], fun ω _ => by simp,
      q.den, q.pos, power_ge_self _ _, fun i j => by rw [Matrix.smul_apply, Matrix.one_apply]; split_ifs <;> simp⟩⟩
  | add r r' _ _ p q =>
    obtain ⟨⟨c, p⟩, d, q⟩ := p, q
    refine ⟨c + d, fun D ι N X b => ?_⟩
    obtain ⟨⟨t, p1, p2, two_pow_le_ack_three⟩, t', q_bracket_bound, pm_identity, ev_negation_identity⟩ := p D ι N X b, q D ι N X b
    exact ⟨t + t', by rw [map_add, Matrix.add_mul, Matrix.mul_add, p1, q_bracket_bound], fun ω w => by rw [mul_add, add_mul, p2 ω w, pm_identity ω w],
      pow_add (N + 2) c d ▸ denominator_bound_additive two_pow_le_ack_three ev_negation_identity⟩
  | mul r r' _ _ p q =>
    obtain ⟨⟨c, p⟩, d, q⟩ := p, q
    refine ⟨c + d, fun D ι N X b => ?_⟩
    obtain ⟨⟨t, p1, p2, two_pow_le_ack_three⟩, t', q_bracket_bound, pm_identity, ev_negation_identity⟩ := p D ι N X b, q D ι N X b
    exact ⟨t * t', by rw [map_mul, Matrix.mul_assoc, q_bracket_bound, ← Matrix.mul_assoc, p1, Matrix.mul_assoc],
      fun ω w => by rw [← mul_assoc, p2 ω w, mul_assoc, pm_identity ω w, mul_assoc], pow_add (N + 2) c d ▸ den_cocycle_identity two_pow_le_ack_three ev_negation_identity⟩
theorem commuting_element_extension_main : commuting_element_extension_descent_approximation_framework := fun D₀ D ι N X t₀ s₀ _ b h => by
  choose c hc using fun i => ext s₀ (h i)
  choose t h1 h2 _ using fun i => hc i D ι N X b
  exact ⟨t, fun i => ⟨h1 i, h2 i⟩⟩
theorem exists_omega_conjugation (s₀ : irreducibility_and_nonzero D₀) (b : theta_functoriality D₀ D ι N X) {omega_singleton : sq_matrix D₀.n ℚ} (h : omega_singleton ∈ commutant_of_lie_element D₀) : ∃ ω ∈ commutant_of_lie_element D, ι * omega_singleton = ω * ι := by
  obtain ⟨c, k⟩ := ext s₀ fun ω w => (e_is w).special_perm_commutes_with_product (e_is h)
  obtain ⟨t, h1, h2, -⟩ := k D ι N X b
  refine ⟨t, gen b (P := LinearMap.eqLocus (LinearMap.mulLeft ℚ t ∘ₗ ad_linear_map_simultaneous_diagonalization_lie D.L ℚ) (LinearMap.mulRight ℚ t ∘ₗ ad_linear_map_simultaneous_diagonalization_lie D.L ℚ))
    fun ω w x => ?_, h1.symm⟩
  change t * ad D.L ℚ _ = ad D.L ℚ _ * t
  rw [(e_is w).ad, ← mul_assoc, ← h2 ω w, mul_assoc, mul_assoc]
  refine congrArg _ (is_lift_unique b (fun ω w => by rw [← mul_assoc, h2 ω w, mul_assoc, w, mul_assoc])
    (fun ω w => by rw [← mul_assoc, w, mul_assoc, h2 ω w, mul_assoc]) ?_)
  rw [Matrix.mul_assoc, ← b.2.2.1, ← Matrix.mul_assoc, h1, Matrix.mul_assoc, h, Matrix.mul_assoc, h1, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, b.2.2.1]
theorem lift_mul_invariance {α : sq_matrix D.n ℚ} : α.rank = D.n ↔ IsUnit α := ⟨fun e => mulVec_surjective_iff_isUnit.1
  (LinearMap.range_eq_top.1 (Submodule.eq_top_of_finrank_eq (S := LinearMap.range α.mulVecLin)
    (e.trans (Module.finrank_fin_fun ℚ).symm))), fun u => (rank_of_isUnit α u).trans (Fintype.card_fin _)⟩
theorem unit_mul_closed {α β : sq_matrix D.n ℚ} (a : D.matroid_isomorphism D α) (b : D.matroid_isomorphism D β) : D.matroid_isomorphism D (α * β) :=
  ⟨lift_mul_invariance.2 ((lift_mul_invariance.1 a.1).mul (lift_mul_invariance.1 b.1)), rfl, parabolic_automorphism_structure.mul a.2.2.1 b.2.2.1, fun y h =>
    ((congrArg (· *ᵥ y) (rat_det_mul α β)).trans (mulVec_mulVec y _ _).symm).symm ▸ a.2.2.2 _ (b.2.2.2 y h)⟩
theorem mul_inv_cancel_2 {α : sq_matrix D.n ℚ} (a : D.matroid_isomorphism D α) : α * α⁻¹ = 1 := mul_nonsing_inv α ((isUnit_iff_isUnit_det α).1 (lift_mul_invariance.1 a.1))
theorem is_fixed_by_l {α : sq_matrix D.n ℚ} (a : D.matroid_isomorphism D α) : Is D.L D.L (map_to_real_x α) (map_to_real_x α⁻¹) := ⟨by rw [← rat_det_mul, mul_inv_cancel_2 a, coe_matrix_one], hom_equivariance_of_ad a.2.2⟩
theorem inv_unit_closed {α : sq_matrix D.n ℚ} (a : D.matroid_isomorphism D α) : D.matroid_isomorphism D α⁻¹ := ⟨lift_mul_invariance.2 (isUnit_nonsing_inv_iff.2 (lift_mul_invariance.1 a.1)), rfl,
  parabolic_automorphism_structure.action_preserves_membership a.2.2.1 (mul_inv_cancel_2 a), fun y h => by
    obtain ⟨x, m, rfl⟩ := (equiv_implies_bijective_and_image_containment a).2 h
    exact ((is_fixed_by_l a).b_matrix_equality_from_gamma x).symm ▸ m⟩
theorem inv_bound_composition {α : sq_matrix D.n ℚ} (a : D.matroid_isomorphism D α) (k : |(transpose_relation D.L ℤ).det| ≤ X) (h : denominators_bounded_by N α) : denominators_bounded_by (X * N) α⁻¹ := by
  have u := M_nonsingular (R := ℚ) D.mem
  have e : (transpose_relation D.L ℚ).det = ((transpose_relation D.L ℤ).det : ℤ) := ((Int.castRingHom ℚ).map_det _).symm
  have : denominators_bounded_by X (transpose_relation D.L ℚ)⁻¹ := integer_matrix_iff_scalar_multiple.2 ⟨(transpose_relation D.L ℤ).det.natAbs, Int.natAbs_pos.2 fun z => u (by rw [e, z, Int.cast_zero]),
    by rwa [← Int.ofNat_le, Int.natCast_natAbs], fun i j => by
      have delta_x_expansion_sum : adjugate (transpose_relation D.L ℚ) i j = ((adjugate (transpose_relation D.L ℤ) i j : ℤ) : ℚ) :=
        (congrFun (congrFun ((Int.castRingHom ℚ).map_adjugate (transpose_relation D.L ℤ)) i) j).symm
      rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul, ← mul_assoc, delta_x_expansion_sum, Nat.cast_natAbs, Int.cast_abs, ← e]
      refine mul_mem ?_ (intCast_mem _ _)
      rcases abs_choice (transpose_relation D.L ℚ).det with c | c <;> simp [c, u]⟩
  rw [inv_eq_left_inv (show (transpose_relation D.L ℚ)⁻¹ * αᵀ * transpose_relation D.L ℚ * α = 1 by
    rw [mul_assoc, mul_assoc, ← mul_assoc αᵀ, parabolic_automorphism_structure.transpose_relation a.2.2.1 (mul_inv_cancel_2 a), nonsing_inv_mul _ u.isUnit])]
  exact mul_one (X * N) ▸ den_cocycle_identity (den_cocycle_identity this (transposed_property_preserved h)) (scaled_aeval_is_integer (transpose_relation D.L ℤ))
theorem scalar_smul_map_commutes {n : ℕ} (c : ℚ) (x : vec_2 n ℚ) : int_to_rat_coe (c • x) = (c : ℝ) • int_to_rat_coe x := funext fun _ => Rat.cast_mul _ _
theorem nonneg_centralizer_extension {y : vec_2 D.n ℝ} (h : y ∈ D.X) (v : vec_2 D.n ℝ) : 0 ≤ evaluation_norm_bound D y v := (posDef_simultaneous_diagonalization_lie (X_mem_domain_of_L h)).posSemidef.dotProduct_mulVec_nonneg v
theorem monotone_T_centralizer_extension_2 {T T' : ℕ} {y : vec_2 D.n ℝ} (h : section_data D T y) (l : T ≤ T') : section_data D T' y :=
  ⟨h.1, fun a n => (h.2 a n).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 l) (nonneg_centralizer_extension h.1 _))⟩
theorem approximation_level_monotone {T T' : ℕ} {y : vec_2 D.n ℝ} (h : multiplicative_submultiplicative D T y) (l : T ≤ T') : multiplicative_submultiplicative D T' y :=
  ⟨monotone_T_centralizer_extension_2 h.1 l, h.2.1, h.2.2.imp fun _ k => ⟨k.1.trans l, k.2⟩⟩
theorem scaled_by_alpha_centralizer_extension_2 {α : sq_matrix D.n ℚ} {T : ℕ} {y : vec_2 D.n ℝ} (a : D.matroid_isomorphism D α) (k : denominators_bounded_by N α⁻¹) (h : section_data D T y) :
    section_data D (T * N ^ 2) (integrality_conditions_main α y) := by
  obtain ⟨q, q0, q_bracket_bound, k⟩ := exists_rational_scalar_multiple_centralizer_extension k
  refine monotone_T_centralizer_extension_2 ⟨a.2.2.2 y h.1, fun x n => ?_⟩ (Nat.mul_le_mul_left T (Nat.pow_le_pow_left q_bracket_bound 2))
  obtain ⟨z, e⟩ := k x
  have e' : α *ᵥ cast_vec_int_to_rat z = (q : ℚ) • cast_vec_int_to_rat x := by rw [e, mulVec_smul, mulVec_mulVec, mul_inv_cancel_2 a, one_mulVec]
  have := h.2 z fun o => n (funext fun i => by simpa [o, cast_vec_int_to_rat, q0.ne', mulVec, dotProduct] using congrFun e' i)
  change 1 ≤ T * evaluation_norm_bound D y _ at this
  rw [← (is_fixed_by_l a).evaluation_norm_bound (m' := D.mem), coe_matrix_vecMul_commute, e', scalar_smul_map_commutes] at this
  refine this.trans_eq ?_
  simp only [evaluation_norm_bound, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  push_cast
  rw [pow_two, mul_assoc, mul_assoc]
  rfl
theorem scaled_by_alpha_centralizer_extension_3 {α : sq_matrix D.n ℚ} {T M : ℕ} {y : vec_2 D.n ℝ} (a : D.matroid_isomorphism D α) (k' : denominators_bounded_by M α) (k : denominators_bounded_by N α⁻¹) (h : multiplicative_submultiplicative D T y) :
    multiplicative_submultiplicative D (T * N ^ 2 * M) (integrality_conditions_main α y) := by
  obtain ⟨h1, h2, T', l, U, u1, double_submodule_via_product, triple_product_of_t_minus_one_is_zero, u4⟩ := h
  obtain ⟨p, p0, p1, k'⟩ := exists_rational_scalar_multiple_centralizer_extension k'
  obtain ⟨-, -, m1, double_poly_map, -⟩ := f_property D D α _ y a (strong_implies_weak_condition (projection_satisfies_relation h1.1))
  have n := (f_property D D α U y a (strong_implies_weak_condition u1)).1
  refine ⟨monotone_T_centralizer_extension_2 (scaled_by_alpha_centralizer_extension_2 a k h1) (Nat.le_mul_of_pos_right _ (by omega)), (congrArg (D.product_height · _) double_poly_map).trans (m1.trans h2), ?_⟩
  obtain ⟨q, q0, q_bracket_bound, k⟩ := exists_rational_scalar_multiple_centralizer_extension k
  refine ⟨T' * q * p, Nat.mul_le_mul (Nat.mul_le_mul l (q_bracket_bound.trans (Nat.le_self_pow two_ne_zero N))) p1, U.map α.mulVecLin,
    ⟨n.1, n.2.1, span_map_eq_map_span α ▸ Submodule.mem_map_of_mem u1.2.2⟩, ?_, by positivity, fun x => ?_⟩
  · rintro _ ⟨x, m, rfl⟩ _ ⟨x', m', rfl⟩
    exact double_poly_map.ge ⟨_, double_submodule_via_product x m x' m', parabolic_automorphism_structure.commutator_x a.2.2.1 x x'⟩
  obtain ⟨z, e⟩ := k x
  obtain ⟨w, w_of_EE_identity, w_of_WEx_identity⟩ := u4 z
  obtain ⟨v, e'⟩ := k' w
  refine ⟨v, e' ▸ Submodule.smul_mem _ _ ⟨_, w_of_EE_identity, rfl⟩, ?_⟩
  rintro _ ⟨u, m, rfl⟩
  have : ((T' * q * p : ℕ) : ℚ) • cast_vec_int_to_rat x - cast_vec_int_to_rat v = (p : ℚ) • α *ᵥ ((T' : ℚ) • cast_vec_int_to_rat z - cast_vec_int_to_rat w) := by
    rw [e', e, mulVec_sub, mulVec_smul, mulVec_smul, mulVec_mulVec, mul_inv_cancel_2 a, one_mulVec]; push_cast; module
  rw [this, smul_dotProduct, mulVecLin_apply, ← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec,
    parabolic_automorphism_structure.transpose_relation a.2.2.1 (mul_inv_cancel_2 a), w_of_WEx_identity u m, smul_zero]
theorem homomorphism_lift_via_surjection : unit_action_preservation := fun _ => ⟨6, fun D X _ _ k B α y T a h => by
  have i := inv_bound_composition a k h
  have l : T * (X * B) ^ 2 * B ≤ (X + B + T + 2) ^ 6 := by
    rw [show ∀ S : ℕ, S ^ 6 = S * (S * S) ^ 2 * S from fun S => by ring]
    gcongr <;> omega
  have e_base_sequence : 0 < B := h.elim fun _ k => k.1.trans_le k.2.1
  refine ⟨⟨⟨(isUnit_iff_isUnit_det _).1 (IsUnit.of_mul_eq_one _ (is_fixed_by_l a).e), (is_fixed_by_l a).h⟩, a.2.2.2⟩, inv_unit_closed a, denominator_bound_monotone i ?_,
    fun t => monotone_T_centralizer_extension_2 (scaled_by_alpha_centralizer_extension_2 a i t) ((Nat.le_mul_of_pos_right _ e_base_sequence).trans l), fun t => approximation_level_monotone (scaled_by_alpha_centralizer_extension_3 a h i t) l,
    fun e j => ⟨fun t => by simpa using scaled_by_alpha_centralizer_extension_2 a j t, fun t => by simpa [e] using scaled_by_alpha_centralizer_extension_3 a h j t⟩⟩
  exact (Nat.mul_le_mul (by omega) (by omega)).trans ((pow_two (X + B + 2)).ge.trans (Nat.pow_le_pow_right (by omega) (by omega)))⟩
end almost_complex_lattice_automorphic.descent_approximation_framework.transfer_data_structure_weight_decomposition_proximity
