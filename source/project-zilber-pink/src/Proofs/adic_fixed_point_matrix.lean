import Proofs.matrix_weight_support

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.filtration_structure_filtration_weight_decomposition
open Matrix
open frobenius_lift_framework (graded_structure)
open Lie (is_good_transform)
variable {n l p : ℕ} {H : graded_structure n l} {μ : Fin l → ℤ} {Λ : algebraic_group_decomposition.lie_algebra_basis_structure l} {A B : Type} [CommRing A] [CommRing B]
  {g g' f k : sq_matrix n A} {x y Z Z' : vec_2 n A}

theorem span_implies {ι : Type} (I : Ideal A) [IsAdicComplete I A] (T : (ι → A) → ι → A)
    (h : ∀ k v v', (∀ i, v i - v' i ∈ I ^ k) → ∀ i, T v i - T v' i ∈ I ^ (k + 1)) : ∃! v, T v = v := by
  have m : ∀ k (a b : A), a ≡ b [SMOD (I ^ k • ⊤ : Submodule A A)] ↔ a - b ∈ I ^ k := fun k a b => by
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
  have z : ∀ v v' : ι → A, (∀ k i, v i - v' i ∈ I ^ k) → v = v' := fun v v' e => funext fun i => sub_eq_zero.1
    (IsHausdorff.haus (I := I) inferInstance _ fun k => (m k _ _).2 ((sub_zero (v i - v' i)).symm ▸ e k i))
  have it : ∀ k v v' i, T^[k] v i - T^[k] v' i ∈ I ^ k := fun k v v' => by
    induction k with
    | zero => simp
    | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply']; exact h k _ _ ih
  choose v boolean_component_weight using fun i => IsPrecomplete.prec (I := I) inferInstance (f := fun k => T^[k] 0 i) fun {a b} e => (m _ _ _).2 (by
    obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le e
    rw [Function.iterate_add_apply]; exact it a _ _ i)
  have e : T v = v := z _ _ fun k i => Ideal.pow_le_pow_right k.le_succ (by
    have := sub_mem ((m _ _ _).1 (boolean_component_weight i (k + 1))) (h k _ _ (fun i => (m _ _ _).1 (boolean_component_weight i k)) i)
    rwa [Function.iterate_succ_apply', sub_sub_sub_cancel_left] at this)
  exact ⟨v, e, fun w q => z _ _ fun k i => by
    simpa only [Function.iterate_fixed q, Function.iterate_fixed e] using it k w v i⟩
theorem dual_rep {K P P' Q Q' : sq_matrix n A} (u : IsUnit K.det) (hP : Pᵀ * K = K * P') (hQ : Qᵀ * K = K * Q') (hg : gᵀ * K = K * g') :
    Q * (g * P) = g * P ↔ P' * g' * Q' = P' * g' := by
  have e1 : (g * P)ᵀ * K = K * (P' * g') := by rw [transpose_mul, mul_assoc, hg, ← mul_assoc, hP, mul_assoc]
  have e2 : (Q * (g * P))ᵀ * K = K * (P' * g' * Q') := by rw [transpose_mul, mul_assoc, hQ, ← mul_assoc, e1, mul_assoc]
  have v := (isUnit_iff_isUnit_det K).2 u
  exact ⟨fun h => v.mul_left_cancel (by rw [← e2, ← e1, h]), fun h => transpose_injective (v.mul_right_cancel (by rw [e2, e1, h]))⟩
theorem transpose_times_L_equals_L_times_inverse (a : weight_condition_and_lattice_diff H Λ g) : gᵀ * transpose_relation H.L A = transpose_relation H.L A * g⁻¹ :=
  (mul_nonsing_inv_cancel_right g _ (bounded_det_F a)).symm.trans (congrArg (· * g⁻¹) (L.parabolic_automorphism_structure.transpose_relation a.1.2 (mul_nonsing_inv _ (bounded_det_F a))))
theorem Z_is_fixed_vector (a : main_arithmetic_geometry_results H μ Λ Z) : matrix_mv_polynomial_entries H μ A *ᵥ Z = Z := funext fun i => by
  by_cases z : Z i = 0
  · simp [matrix_mv_polynomial_entries, mulVec_diagonal, z]
  · simp [matrix_mv_polynomial_entries, mulVec_diagonal, (a i z).1]
theorem fixed_vector_implies (e : matrix_mv_polynomial_entries H μ A *ᵥ Z = Z) (a : vector_weight_support H Λ Z) : main_arithmetic_geometry_results H μ Λ Z := fun i z =>
  ⟨by_contra fun c => z (by rw [← e]; simp [matrix_mv_polynomial_entries, mulVec_diagonal, c]), a i z⟩
theorem conjugation_relations : prod_X_sub_C H μ g * matrix_mv_polynomial_entries H μ A = matrix_mv_polynomial_entries H μ A * g * matrix_mv_polynomial_entries H μ A ∧ matrix_mv_polynomial_entries H μ A * prod_X_sub_C H μ g = matrix_mv_polynomial_entries H μ A * g * matrix_mv_polynomial_entries H μ A := by
  rw [prod_X_sub_C, add_mul, mul_add, sub_mul, mul_sub, mul_assoc _ _ (matrix_mv_polynomial_entries H μ A), ← mul_assoc (matrix_mv_polynomial_entries H μ A) (_ * g), ← mul_assoc _ _ g, matroid_structure_entropy_decomposition_determinant_4]
  simp
theorem map_ring_hom_weight_support_and_adic_conditions_4 (τ : A →+* B) : (matrix_mv_polynomial_entries H μ A).map τ = matrix_mv_polynomial_entries H μ B := (diagonal_map (map_zero τ)).trans (by simp [matrix_mv_polynomial_entries, apply_ite τ])
theorem prod_X_sub_C_map (τ : A →+* B) : (prod_X_sub_C H μ g).map τ = prod_X_sub_C H μ (g.map τ) := by
  have : τ.mapMatrix (matrix_mv_polynomial_entries H μ A) = matrix_mv_polynomial_entries H μ B := map_ring_hom_weight_support_and_adic_conditions_4 τ
  show τ.mapMatrix _ = _
  rw [prod_X_sub_C, map_add, map_mul, map_mul, map_sub, map_one, this]; rfl
theorem unit_preserved_under_map (u : IsUnit (prod_X_sub_C H μ g)) (τ : A →+* B) : IsUnit (prod_X_sub_C H μ (g.map τ)) := by
  rw [← prod_X_sub_C_map]; exact u.map τ.mapMatrix
theorem is_unit_mod_p_adic {I : Ideal A} (j : I ≤ Ideal.jacobson ⊥) {a : A} (h : IsUnit (Ideal.Quotient.mk I a)) : IsUnit a := by
  obtain ⟨b, e⟩ := h.exists_right_inv
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
  have := Ideal.mem_jacobson_bot.1 (j (Ideal.Quotient.eq.1 (show Ideal.Quotient.mk I (a * b) = Ideal.Quotient.mk I 1 from e))) 1
  exact isUnit_of_mul_isUnit_left (y := b) (by simpa using this)
variable (p H μ) in
def coprimality_of_Z_up (f : sq_matrix n A) : sq_matrix n A := of fun i j => (p : A) ^ (H.wt i ⬝ᵥ μ - H.wt j ⬝ᵥ μ).toNat * f i j
theorem weight_scaled_matrix_map_ring_hom (τ : A →+* B) : (coprimality_of_Z_up p H μ f).map τ = coprimality_of_Z_up p H μ (f.map τ) := Matrix.ext fun _ _ => by simp [coprimality_of_Z_up]
theorem mem_implies_mem_transformed {S} (a : multiplicative_submultiplicative H S f) : multiplicative_submultiplicative H S (coprimality_of_Z_up p H μ f) := fun i j e => a i j (right_ne_zero_of_mul e)
theorem det_product_identity_weight_support_and_adic_conditions : restricted_submatrix_determinant H μ (weight_condition_commute_frobenius p H μ A * g) = (prod_X_sub_C H (-μ) g).det := by
  rw [twoBlockTriangular_det _ (fun i => H.wt i ⬝ᵥ μ = 1) fun i a j b => by
    simp [prod_X_sub_C, matrix_mv_polynomial_entries, a, one_apply_ne (ne_of_apply_ne (H.wt · ⬝ᵥ μ) (b ▸ a)), diagonal_apply_ne _ (ne_of_apply_ne (H.wt · ⬝ᵥ μ) (b ▸ a))],
    show toSquareBlockProp (prod_X_sub_C H (-μ) g) (fun i => ¬ H.wt i ⬝ᵥ μ = 1) = 1 from Matrix.ext fun i j => by
      simp [prod_X_sub_C, matrix_mv_polynomial_entries, toSquareBlockProp_def, i.2, one_apply, diagonal_apply, Subtype.ext_iff], det_one, mul_one]
  exact congrArg det (Matrix.ext fun i j => by
    simp [prod_X_sub_C, matrix_mv_polynomial_entries, weight_condition_commute_frobenius, toSquareBlockProp_def, i.2, j.2, one_apply, diagonal_apply])

namespace hypothesis_structure_nonzero_weights
variable (G : hypothesis_structure_nonzero_weights H μ A)
include G
theorem pred_iff_two_sided_annihilation : strict_weight_vanishing H μ f ↔ matrix_mv_polynomial_entries H μ A * f * matrix_mv_polynomial_entries H μ A = matrix_mv_polynomial_entries H μ A * f ∧ matrix_mv_polynomial_entries H (-μ) A * (f * matrix_mv_polynomial_entries H (-μ) A) = f * matrix_mv_polynomial_entries H (-μ) A := by
  simp only [strict_weight_vanishing, ← Matrix.ext_iff, ← forall_and, matrix_mv_polynomial_entries, diagonal_mul, mul_diagonal, dotProduct_neg, neg_inj]
  refine forall₂_congr fun i j => ?_
  obtain ⟨a, b⟩ := abs_le.1 (G.w i)
  obtain ⟨c, d⟩ := abs_le.1 (G.w j)
  generalize H.wt i ⬝ᵥ μ = u at *
  generalize H.wt j ⬝ᵥ μ = v at *
  interval_cases u <;> interval_cases v <;> simp [eq_comm]
theorem acts_zero_on_Gh : matrix_mv_polynomial_entries H μ A *ᵥ G.h = 0 := funext fun i => by
  by_cases z : G.h i = 0
  · simp [matrix_mv_polynomial_entries, mulVec_diagonal, z]
  · simp [matrix_mv_polynomial_entries, mulVec_diagonal, show H.wt i = 0 from G.h_satisfies_weight_zero i z]
theorem pred_implies_annihilates_fGh (a : strict_weight_vanishing H μ f) : matrix_mv_polynomial_entries H μ A *ᵥ f *ᵥ G.h = 0 := by
  rw [mulVec_mulVec, ← (G.pred_iff_two_sided_annihilation.1 a).1, ← mulVec_mulVec, acts_zero_on_Gh, mulVec_zero]
theorem fixed_point_iff_commute_lift (a : weight_condition_and_lattice_diff H Λ f) (u : IsUnit (prod_X_sub_C H μ f)) (z : matrix_mv_polynomial_entries H μ A *ᵥ f *ᵥ G.h = 0) : strict_weight_vanishing H μ f := by
  have y : strict_weight_vanishing H μ (ad H.L A (f *ᵥ G.h)) := iff_nonneg.2 (vector_weight_support.ad fun i e => by
    have : H.wt i ⬝ᵥ μ ≠ -1 := fun c => e (by simpa [matrix_mv_polynomial_entries, mulVec_diagonal, c] using congrFun z i)
    have := abs_le.1 (G.w i)
    show 0 ≤ _ ⬝ᵥ μ
    omega)
  have one_le_y_x := (G.pred_iff_two_sided_annihilation.1 y).1
  have e := a.1.2 G.h
  rw [G.ad_h_maps_to_mu] at e
  have d : weight_diagonal_matrix H μ A * matrix_mv_polynomial_entries H μ A = -matrix_mv_polynomial_entries H μ A := by
    rw [weight_diagonal_matrix, matrix_mv_polynomial_entries, diagonal_mul_diagonal, diagonal_neg]; congr; ext i; split_ifs with c <;> simp [*]
  have y2 : matrix_mv_polynomial_entries H μ A * ad H.L A (f *ᵥ G.h) = -matrix_mv_polynomial_entries H μ A := u.mul_right_cancel (by
    rw [← one_le_y_x, mul_assoc, neg_mul, conjugation_relations.2, ← mul_assoc, ← mul_assoc, one_le_y_x, mul_assoc _ _ f, ← e, mul_assoc, mul_assoc, d,
      mul_neg, mul_neg, mul_assoc])
  have h_zero_set_cover : matrix_mv_polynomial_entries H μ A * f * weight_diagonal_matrix H μ A = -(matrix_mv_polynomial_entries H μ A * f) := by rw [mul_assoc, e, ← mul_assoc, y2, neg_mul]
  have def_delta_weighted_term : matrix_mv_polynomial_entries H μ A * f * matrix_mv_polynomial_entries H μ A = matrix_mv_polynomial_entries H μ A * f := by
    generalize matrix_mv_polynomial_entries H μ A * f = M at h_zero_set_cover
    ext i j
    have := congrFun₂ h_zero_set_cover i j
    obtain ⟨c, d⟩ := abs_le.1 (G.w j)
    simp only [weight_diagonal_matrix, matrix_mv_polynomial_entries, mul_diagonal, Matrix.neg_apply] at this ⊢
    generalize H.wt j ⬝ᵥ μ = v at *
    interval_cases v
    · simp
    · simpa [eq_comm] using this
    · rw [Int.cast_one] at this
      simp only [Int.reduceNeg, reduceCtorEq, reduceIte]
      linear_combination (-Ring.inverse 2) * this + M i j * G.iterate_R_ge_two
  refine G.pred_iff_two_sided_annihilation.2 ⟨def_delta_weighted_term, (dual_rep G.k transpose_sign_identity transpose_sign_identity (transpose_times_L_equals_L_times_inverse a)).2 (u.mul_left_cancel ?_)⟩
  rw [← mul_assoc, ← mul_assoc, conjugation_relations.1, def_delta_weighted_term, mul_nonsing_inv_cancel_right _ _ (bounded_det_F a), matroid_structure_entropy_decomposition_determinant_4]
theorem ex_times_equals (a : main_arithmetic_geometry_results H μ Λ Z) : ex H Z * matrix_mv_polynomial_entries H μ A = matrix_mv_polynomial_entries H μ A := Matrix.ext_of_mulVec_single fun j => by
  rw [← mulVec_mulVec]
  exact G.ex_properties (Λ := ⊤) (fun i e => ⟨(a i e).1, trivial⟩) (fixed_vector_implies (by rw [mulVec_mulVec, matroid_structure_entropy_decomposition_determinant_4]) fun _ _ => trivial)
theorem pred_g_times_ex_iff_det_eq (a : weight_condition_and_lattice_diff H Λ g) (u : IsUnit (prod_X_sub_C H μ g)) (z : main_arithmetic_geometry_results H μ Λ Z) :
    strict_weight_vanishing H μ (g * ex H Z) ↔ prod_X_sub_C H μ g *ᵥ Z = -(matrix_mv_polynomial_entries H μ A *ᵥ g *ᵥ G.h) := by
  have e : matrix_mv_polynomial_entries H μ A *ᵥ (g * ex H Z) *ᵥ G.h = prod_X_sub_C H μ g *ᵥ Z + matrix_mv_polynomial_entries H μ A *ᵥ g *ᵥ G.h := by
    rw [← mulVec_mulVec, G.ex_mul_vec_add_shift z, mulVec_add, mulVec_add, add_comm, ← Z_is_fixed_vector z, mulVec_mulVec Z (prod_X_sub_C H μ g), conjugation_relations.1,
      ← mulVec_mulVec, ← mulVec_mulVec]
  rw [eq_neg_iff_add_eq_zero, ← e]
  exact ⟨G.pred_implies_annihilates_fGh, G.fixed_point_iff_commute_lift (bounded_mul_F a (G.ex_mul_vec_eq_id z)) (by rwa [prod_X_sub_C, mul_assoc, mul_assoc, G.ex_times_equals z, ← mul_assoc])⟩
theorem inverse_times_satisfies (a : multiplicative_submultiplicative H Λ g) (u : IsUnit (prod_X_sub_C H μ g)) (b : multiplicative_submultiplicative H Λ k) : main_arithmetic_geometry_results H μ Λ ((prod_X_sub_C H μ g)⁻¹ *ᵥ matrix_mv_polynomial_entries H μ A *ᵥ k *ᵥ G.h) := by
  have d := (isUnit_iff_isUnit_det _).1 u
  have s : multiplicative_submultiplicative H Λ (matrix_mv_polynomial_entries H μ A) := diagonal_matrix_weight_support Λ.zero_mem _
  have q : ∀ a ∈ (Λ : Set (Fin l → ℤ)), ∀ b ∈ (Λ : Set (Fin l → ℤ)), a + b ∈ (Λ : Set (Fin l → ℤ)) :=
    fun _ s _ t => Λ.add_mem s t
  have s1 : multiplicative_submultiplicative H Λ (1 - matrix_mv_polynomial_entries H μ A) := by rw [matrix_mv_polynomial_entries, ← diagonal_one, diagonal_sub]; exact diagonal_matrix_weight_support Λ.zero_mem _
  have iterated_ack_right_bound : multiplicative_submultiplicative H Λ (prod_X_sub_C H μ g) := ((s.mul a q).mul s q).add s1
  have s2 : multiplicative_submultiplicative H Λ (prod_X_sub_C H μ g)⁻¹ := multiplicative_submultiplicative.action_preserves_membership Λ.toAddSubmonoid iterated_ack_right_bound d
  have cancellation_mod_three : vector_weight_support H Λ G.h := fun i h => by rw [show H.wt i = 0 from G.h_satisfies_weight_zero i h]; exact Λ.zero_mem
  have e : matrix_mv_polynomial_entries H μ A * ((prod_X_sub_C H μ g)⁻¹ * matrix_mv_polynomial_entries H μ A) = (prod_X_sub_C H μ g)⁻¹ * matrix_mv_polynomial_entries H μ A := u.mul_left_cancel (by
    rw [← mul_assoc, conjugation_relations.1.trans conjugation_relations.2.symm, mul_assoc, mul_nonsing_inv_cancel_left _ _ d, matroid_structure_entropy_decomposition_determinant_4])
  refine fixed_vector_implies ?_ (s2.map_submodule_by_linear (s.map_submodule_by_linear (b.map_submodule_by_linear cancellation_mod_three q) q) q)
  generalize k *ᵥ G.h = v
  rw [mulVec_mulVec v, mulVec_mulVec v, e]
theorem tower_one_lower_bound (a : weight_condition_and_lattice_diff H Λ g) (u : IsUnit (prod_X_sub_C H μ g)) : ∃! Z, main_arithmetic_geometry_results H μ Λ Z ∧ strict_weight_vanishing H μ (g * ex H Z) := by
  have d := (isUnit_iff_isUnit_det _).1 u
  have z : main_arithmetic_geometry_results H μ Λ _ := vector_weight_support.neg_2 (S := {s | s ⬝ᵥ μ = -1 ∧ s ∈ Λ}) (G.inverse_times_satisfies a.2 u a.2)
  have b := fun Z => G.pred_g_times_ex_iff_det_eq (Z := Z) a u
  generalize matrix_mv_polynomial_entries H μ A *ᵥ g *ᵥ G.h = v at z b
  refine ⟨_, ⟨z, (b _ z).2 (by rw [mulVec_neg, mulVec_mulVec, mul_nonsing_inv _ d, one_mulVec])⟩, fun Z h => ?_⟩
  rw [← mulVec_neg, ← (b Z h.1).1 h.2, mulVec_mulVec, nonsing_inv_mul _ d, one_mulVec]
theorem pred_implies_unit_det (a : weight_condition_and_lattice_diff H Λ g) (h : strict_weight_vanishing H μ g) : IsUnit (prod_X_sub_C H μ g) := (isUnit_iff_isUnit_det _).2 <| isUnit_det_of_right_inverse (B := prod_X_sub_C H μ g⁻¹) (by
  rw [prod_X_sub_C, prod_X_sub_C, (G.pred_iff_two_sided_annihilation.1 h).1, add_mul, mul_add, mul_add, ← mul_assoc, ← mul_assoc, (G.pred_iff_two_sided_annihilation.1 h).1,
    mul_nonsing_inv_cancel_right _ _ (bounded_det_F a), ← (G.pred_iff_two_sided_annihilation.1 h).1]
  simp only [mul_sub, sub_mul, one_mul, mul_one, ← mul_assoc, matroid_structure_entropy_decomposition_determinant_4, (G.pred_iff_two_sided_annihilation.1 h).1]
  abel)
theorem unit_mod_jacobson_lifts {I : Ideal A} (j : I ≤ Ideal.jacobson ⊥) (h : IsUnit (prod_X_sub_C H μ (g.map (Ideal.Quotient.mk I)))) : IsUnit (prod_X_sub_C H μ g) :=
  (isUnit_iff_isUnit_det _).2 (is_unit_mod_p_adic j (by
    rw [RingHom.map_det, RingHom.mapMatrix_apply, prod_X_sub_C_map]; exact (isUnit_iff_isUnit_det _).1 h))
theorem unit_det_neg_mu_implies_unit_inverse (a : weight_condition_and_lattice_diff H Λ g) (u : IsUnit (prod_X_sub_C H (-μ) g).det) : IsUnit (prod_X_sub_C H μ g⁻¹) := by
  have : (prod_X_sub_C H (-μ) g)ᵀ * transpose_relation H.L A = transpose_relation H.L A * prod_X_sub_C H μ g⁻¹ := by
    rw [prod_X_sub_C, prod_X_sub_C, transpose_add, transpose_mul, transpose_mul, transpose_sub, transpose_one, add_mul, sub_mul, mul_assoc, mul_assoc,
      transpose_sign_identity, ← mul_assoc gᵀ, transpose_times_L_equals_L_times_inverse a, ← mul_assoc, ← mul_assoc, transpose_sign_identity, mul_add, mul_sub, one_mul, mul_one, mul_assoc, mul_assoc, mul_assoc]
  have := congrArg det this
  rw [det_mul, det_mul, det_transpose, mul_comm] at this
  exact (isUnit_iff_isUnit_det _).2 (G.k.mul_left_cancel this ▸ u)
theorem unique_Z_mod_pi_exists {π : A} (r : IsRegular π) (j : π ∈ Ideal.jacobson ⊥) (a : weight_condition_and_lattice_diff H Λ g)
    (h : ∀ i j, H.wt i ⬝ᵥ μ < H.wt j ⬝ᵥ μ → π ∣ g i j) : ∃! Z, main_arithmetic_geometry_results H μ Λ Z ∧ strict_weight_vanishing H μ (g * ex H (π • Z)) := by
  have G' := G.map (Ideal.Quotient.mk (Ideal.span {π}))
  have h' : strict_weight_vanishing H μ (g.map (Ideal.Quotient.mk (Ideal.span {π}))) := fun i j e =>
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton.2 (h i j e))
  have u' := G'.pred_implies_unit_det (map_weight_support_and_adic_conditions_3 a _) h'
  obtain ⟨Z, ⟨z, e⟩, u⟩ := G.tower_one_lower_bound a (G.unit_mod_jacobson_lifts ((Ideal.span_singleton_le_iff_mem _).2 j) u')
  have := (G'.tower_one_lower_bound (map_weight_support_and_adic_conditions_3 a _) u').unique (y₂ := 0) ⟨vector_weight_support.map (S := {s | s ⬝ᵥ μ = -1 ∧ s ∈ Λ}) z _, by
    rw [← G.ex_base_change, ← Matrix.map_mul]; exact quotient_ker_map_first e _⟩ ⟨fun _ e => (e rfl).elim, by rwa [complex_exponential_at_zero_equals_one, mul_one]⟩
  choose Y hY using fun i => Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 (congrFun this i))
  obtain rfl : Z = π • Y := funext hY
  exact ⟨Y, ⟨fun i c => z i fun q => c (r.left.mul_left_eq_zero_iff.1 q), e⟩, fun Y' h => funext fun i => r.left
    (congrFun (u (π • Y') ⟨vector_weight_support.smul (S := {s | s ⬝ᵥ μ = -1 ∧ s ∈ Λ}) h.1 π, h.2⟩) i)⟩
theorem scalar_mul_ad_commute (x : vec_2 n A) : (p : A) • (weight_condition_commute_frobenius p H μ A * ad H.L A x) = ad H.L A (weight_condition_commute_frobenius p H μ A *ᵥ x) * weight_condition_commute_frobenius p H μ A := by
  rw [← smul_mul_assoc, weight_condition_commute_frobenius, ← diagonal_smul]
  refine diag_weight_shift (μ := μ) _ _ _ (fun q i j e => ?_) x
  have := abs_le.1 (G.w q); have := abs_le.1 (G.w i); have := abs_le.1 (G.w j)
  rw [Pi.smul_apply, smul_eq_mul, ← pow_succ', ← pow_add]
  congr 1; omega
theorem product_mu_neg_mu : weight_condition_commute_frobenius p H μ A * weight_condition_commute_frobenius p H (-μ) A = (p : A) ^ 2 • 1 := by
  rw [weight_condition_commute_frobenius, weight_condition_commute_frobenius, diagonal_mul_diagonal, smul_one_eq_diagonal]
  congr; ext i
  have := abs_le.1 (G.w i)
  rw [← pow_add, dotProduct_neg]; congr 1; omega
theorem pow_commute_weighted_ad_intertwining {s : ℤ} {a b : ℕ} (z : vector_weight_support H {v | v ⬝ᵥ μ = s} Z) (e : s + b = a) :
    (p : A) ^ a • (weight_condition_commute_frobenius p H μ A * ad H.L A Z) = (p : A) ^ b • (ad H.L A Z * weight_condition_commute_frobenius p H μ A) := Matrix.ext fun i j => by
  by_cases c : ad H.L A Z i j = 0
  · simp [weight_condition_commute_frobenius, c]
  have := z.ad i j c
  have := abs_le.1 (G.w i); have := abs_le.1 (G.w j)
  simp only [Set.mem_setOf, sub_dotProduct, weight_condition_commute_frobenius, Matrix.smul_apply, diagonal_mul, mul_diagonal, smul_eq_mul] at *
  rw [mul_comm (ad H.L A Z i j), ← mul_assoc, ← mul_assoc, ← pow_add, ← pow_add]
  congr 2; omega
theorem mul_ex_right (z : main_arithmetic_geometry_results H μ Λ Z) : weight_condition_commute_frobenius p H μ A * ex H Z = ex H ((p : A) • Z) * weight_condition_commute_frobenius p H μ A := by
  have := G.pow_commute_weighted_ad_intertwining (p := p) (a := 0) (b := 1) (fun i e => (z i e).1) rfl
  rw [pow_zero, one_smul, pow_one, ← smul_mul_assoc, ← L.ad_smul_linear_bilinear_symplectic_bounds] at this
  simp only [ex, sq, mul_add, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc, ← mul_assoc, this]
  rw [mul_assoc _ (weight_condition_commute_frobenius p H μ A), this, mul_assoc]
theorem ex_mul_left (z : main_arithmetic_geometry_results H (-μ) Λ Z) : ex H Z * weight_condition_commute_frobenius p H μ A = weight_condition_commute_frobenius p H μ A * ex H ((p : A) • Z) := by
  have := G.pow_commute_weighted_ad_intertwining (p := p) (s := 1) (a := 1) (b := 0) (fun i e => neg_inj.1 ((dotProduct_neg _ _).symm.trans (z i e).1)) rfl
  rw [pow_zero, one_smul, pow_one, ← mul_smul_comm, ← L.ad_smul_linear_bilinear_symplectic_bounds] at this
  simp only [ex, sq, mul_add, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc, ← mul_assoc, this]
  rw [mul_assoc _ (weight_condition_commute_frobenius p H μ A), this, mul_assoc]
theorem commute_with_element (a : strict_weight_vanishing H μ f) : f * weight_condition_commute_frobenius p H μ A = weight_condition_commute_frobenius p H μ A * coprimality_of_Z_up p H μ f := Matrix.ext fun i j => by
  rw [weight_condition_commute_frobenius, mul_diagonal, diagonal_mul, coprimality_of_Z_up, of_apply]
  by_cases c : H.wt i ⬝ᵥ μ < H.wt j ⬝ᵥ μ
  · simp [a i j c]
  have := abs_le.1 (G.w i); have := abs_le.1 (G.w j)
  rw [mul_comm, ← mul_assoc, ← pow_add]
  congr 2; omega
theorem regular_p_transfer_right_factor (r : IsRegular (p : A)) (a : weight_condition_and_lattice_diff H Λ g) (e : g * weight_condition_commute_frobenius p H μ A = weight_condition_commute_frobenius p H μ A * g') : weight_condition_and_lattice_diff H Λ g' := by
  have d := congrArg det e
  rw [det_mul, det_mul, mul_comm, weight_condition_commute_frobenius, det_diagonal, Finset.prod_pow_eq_pow_sum] at d
  refine ⟨⟨(isUnit_iff_isUnit_det _).2 ((r.pow _).left d ▸ bounded_det_F a), fun x => regular_element_cancellation_weight_support_and_adic_conditions (H := H) (μ := μ) r (regular_scalar_cancellation r ?_)⟩,
    fun i j c => a.2 i j fun z => c ((r.pow _).left.mul_left_eq_zero_iff.1 ((diagonal_mul _ g' i j).symm.trans
      ((congrFun₂ e i j).symm.trans ((mul_diagonal _ g i j).trans (by rw [z, zero_mul])))))⟩
  rw [← mul_assoc, ← e, mul_assoc, ← mul_smul_comm, G.scalar_mul_ad_commute, ← mul_assoc, a.1.2, mulVec_mulVec, mul_assoc, e, ← mul_assoc,
    ← mulVec_mulVec, ← G.scalar_mul_ad_commute, smul_mul_assoc, mul_assoc]
theorem regular_p_divisibility_factorization (r : IsRegular (p : A)) (j : (p : A) ∈ Ideal.jacobson ⊥) (a : weight_condition_and_lattice_diff H Λ g)
    (h : ∀ i j, H.wt i ⬝ᵥ μ < H.wt j ⬝ᵥ μ → (p : A) ∣ g i j) : ∃ g', weight_condition_and_lattice_diff H Λ g' ∧ g * weight_condition_commute_frobenius p H μ A = weight_condition_commute_frobenius p H μ A * g' := by
  obtain ⟨Z, ⟨z, e⟩, -⟩ := G.unique_Z_mod_pi_exists r j a h
  have := G.commute_with_element (p := p) e
  rw [mul_assoc, ← G.mul_ex_right z, ← mul_assoc] at this
  have := (mul_nonsing_inv_cancel_right _ _ (bounded_det_F (G.ex_mul_vec_eq_id z))).symm.trans ((congrArg (· * (ex H Z)⁻¹) this).trans (mul_assoc _ _ _))
  exact ⟨_, G.regular_p_transfer_right_factor r a this, this⟩
end hypothesis_structure_nonzero_weights

end almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.filtration_structure_filtration_weight_decomposition
