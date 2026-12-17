import Proofs.matrix_algebra_embedding

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace almost_complex_lattice_automorphic.valuation_integrality_spectral.separable_minpoly_eigenbounds
open Matrix Polynomial almost_complex_lattice_automorphic.L
open frobenius_lift_framework (map_int_to_rat is_clearable_by_scaling)
open matrix_determinant_diophantine_approximation (map_ofReal_formula)
open weight_decomposition_proximity (Val lifting_condition_integrality_embedding_bounded)
variable {n : ℕ}

theorem hensel_lemma_style {M B : sq_matrix n ℚ} {P : ℂ[X]} (h : aeval (map_ofReal_formula M) P = map_ofReal_formula B) : B ∈ Algebra.adjoin ℚ {M} := by
  obtain ⟨φ, e⟩ := (Algebra.linearMap ℚ ℂ).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (algebraMap ℚ ℂ).injective)
  have : B = ∑ k ∈ Finset.range (P.natDegree + 1), φ (P.coeff k) • M ^ k := by
    ext i j
    have a := congrArg (fun A => φ (A i j)) h
    simp only [aeval_eq_sum_range, Matrix.sum_apply, map_sum] at a
    rw [Matrix.sum_apply]
    refine (LinearMap.congr_fun e (B i j)).symm.trans (a.symm.trans (Finset.sum_congr rfl fun k _ => ?_))
    rw [← show map_ofReal_formula (M ^ k) = map_ofReal_formula M ^ k from map_pow matrix_algebra_map_rat_to_complex M k, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, mul_comm, mul_comm (φ _),
      ← smul_eq_mul ((M ^ k) i j), ← map_smul, Rat.smul_def]
    rfl
  exact this ▸ sum_mem fun k _ => Subalgebra.smul_mem _ (pow_mem (Algebra.self_mem_adjoin_singleton ℚ M) k) _
theorem M_of {A : sq_matrix n ℚ} (a : (minpoly ℚ A).Separable) : ∃ S : Finset ℂ, S.card ≤ n ∧ aeval (map_ofReal_formula A) (∏ z ∈ S, (X - C z)) = 0 := by
  obtain ⟨S, c, -, e⟩ := bounded_factorial_instance ((minpoly.monic (Matrix.isIntegral A)).map (algebraMap ℚ ℂ)) a.map
  refine ⟨S, c.trans (natDegree_map_le.trans (minpoly_degree_le_dim A)), ?_⟩
  rw [← e, aeval_map_algebraMap]
  exact (aeval_algHom_apply matrix_algebra_map_rat_to_complex A _).trans (by rw [minpoly.aeval, map_zero])
theorem algebraic_fixed_point {A B : sq_matrix n ℚ} (c : Commute A B) (a : (minpoly ℚ A).Separable) (b : (minpoly ℚ B).Separable) :
    ∃ k : ℕ, k ≤ n ^ 4 ∧ B ∈ Algebra.adjoin ℚ {A + (k : ℚ) • B} := by
  obtain ⟨S, cS, C_times_plus_T_pow⟩ := M_of a
  obtain ⟨T, c_k_in_T, eT⟩ := M_of b
  obtain ⟨s1, s2⟩ := nodal_derivative_expansion C_times_plus_T_pow
  obtain ⟨t1, t2⟩ := nodal_derivative_expansion eT
  obtain ⟨_, matrix_right_inverse, matrix_left_inverse⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := ((S ×ˢ T) ×ˢ (S ×ˢ T)).image fun q => (q.1.1 - q.2.1) / (q.2.2 - q.1.2))
    (t := (Finset.range (n ^ 4 + 1)).image (Nat.cast : ℕ → ℂ)) (by
      rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
      refine Nat.lt_succ_of_le (Finset.card_image_le.trans ?_)
      rw [Finset.card_product, Finset.card_product]
      exact (Nat.mul_le_mul (Nat.mul_le_mul cS c_k_in_T) (Nat.mul_le_mul cS c_k_in_T)).trans_eq (by ring))
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 matrix_right_inverse
  have j : Set.InjOn (fun q : ℂ × ℂ => q.1 + k * q.2) (S ×ˢ T : Finset _) := fun q h q' h' (e : q.1 + k * q.2 = q'.1 + k * q'.2) => by
    by_cases o : q'.2 - q.2 = 0
    · exact Prod.ext (by linear_combination e + k * o) (sub_eq_zero.1 o).symm
    · exact (matrix_left_inverse (Finset.mem_image.2 ⟨(q, q'), Finset.mem_product.2 ⟨h, h'⟩, by rw [div_eq_iff o]; linear_combination e⟩)).elim
  refine ⟨k, Nat.lt_succ_iff.1 (Finset.mem_range.1 hk), hensel_lemma_style (P := Lagrange.interpolate (S ×ˢ T) (fun q => q.1 + k * q.2) Prod.snd) ?_⟩
  have o : ∑ q ∈ S ×ˢ T, good_homomorphism_data S (map_ofReal_formula A) q.1 * good_homomorphism_data T (map_ofReal_formula B) q.2 = 1 := by
    rw [Finset.sum_product' (f := fun z w => good_homomorphism_data S (map_ofReal_formula A) z * good_homomorphism_data T (map_ofReal_formula B) w), ← Finset.sum_mul_sum, s1, t1, one_mul]
  refine (mul_one _).symm.trans (Eq.trans ?_ (mul_one _))
  rw [← o, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q h => ext_iff_mulVec.2 fun u => ?_
  obtain ⟨h1, h2⟩ := Finset.mem_product.1 h
  have e2 : map_ofReal_formula B * (good_homomorphism_data S (map_ofReal_formula A) q.1 * good_homomorphism_data T (map_ofReal_formula B) q.2) = q.2 • (good_homomorphism_data S (map_ofReal_formula A) q.1 * good_homomorphism_data T (map_ofReal_formula B) q.2) := by
    rw [← mul_assoc, (s2 _ h1).2 (map_ofReal_formula B) (c.symm.map matrix_algebra_map_rat_to_complex), mul_assoc]
    exact (congrArg _ (t2 _ h2).1).trans (mul_smul_comm _ _ _)
  rw [e2, ← mulVec_mulVec, ev (z := q.1 + k * q.2), Lagrange.eval_interpolate_at_node _ j h, smul_mulVec]
  rw [show map_ofReal_formula (A + (k : ℚ) • B) = map_ofReal_formula A + map_ofReal_formula ((k : ℚ) • B) from map_add matrix_algebra_map_rat_to_complex _ _, map_matrix_nat_smul, mulVec_mulVec, add_mul, smul_mul_assoc, e2,
    ← mul_assoc, (s2 _ h1).1, smul_mul_assoc, smul_smul, ← add_smul, smul_mulVec]

variable {D : data_bundle_almost_complex_lattice_automorphic} {𝔱 : nat_le_mul_class D.n} {x : vec_2 D.n ℝ}
theorem den (o : D.good_sequence_properties 𝔱 x) {δ : sq_matrix D.n ℚ} {N : ℕ} (h : D.Hom D δ) (d : is_clearable_by_scaling N δ) (fx : ∀ a, a ∈ 𝔱 ↔ δ *ᵥ a = a) :
    ∃ d ≤ (2 * N) ^ ((D.n + 1) * (D.n + 1)), D.valuation_divisibility_property_bounded_integer_matrix_constructions 𝔱 d := by
  obtain ⟨p, u, A, -, eA, -⟩ := d
  have f : map_to_real_x δ *ᵥ x = x := sub_eq_zero.1 (bounded_lattice_approximation.span_map_eq_map_span ((map_to_real_x δ).mulVecLin - LinearMap.id) ⊥
    (fun a m => sub_eq_zero.2 ((coe_matrix_vecMul_commute δ a).trans (congrArg int_to_rat_coe ((fx a).1 m)))) o.2.2)
  obtain ⟨s, b⟩ := lift_map_ring_equiv_compat o.1 h.1 u (by rw [hom_equivariance_of_ad h, f]) N
  obtain ⟨g, G, e⟩ := integral_element_height_bound_separable_minpoly_eigenbounds (eA ▸ (Matrix.isIntegral A).map matrix_algebra_map_int_to_rat) s b
  obtain ⟨k, K, r, e'⟩ := G.factorization_exponent_stability_result N (by simp)
  obtain ⟨d, d0, d1, v, w, e1⟩ := K.p_adic_norm_bound p
  have i := mul_nonsing_inv δ u.isUnit
  have q : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.2 p.ne'
  have c : ∀ a, cast_vec_int_to_rat (aeval A (k * C (w.eval (N : ℤ))) *ᵥ a) = aeval ((N : ℚ) • δ) (k * C (w.eval (N : ℤ))) *ᵥ cast_vec_int_to_rat a := fun a => by
    rw [bounded_lattice_approximation.embedding_mul_vec, ← eA]
    exact congrArg (· *ᵥ cast_vec_int_to_rat a) (aeval_algHom_apply matrix_algebra_map_int_to_rat A _).symm
  refine ⟨d, d1, d0, fun a => ⟨_, (congrArg (· ∈ 𝔱) (c a)).mpr ((fx _).2 ?_), fun y m => ?_⟩⟩
  · have := congrArg (fun p => aeval ((N : ℚ) • δ) (p * C (w.eval (N : ℤ))) *ᵥ cast_vec_int_to_rat a) e'
    beta_reduce at this
    rw [mul_assoc, mul_assoc g, map_mul, map_mul _ g, e, zero_mul, zero_mulVec, ← mulVec_mulVec, map_sub, aeval_X, aeval_C, sub_mulVec,
      sub_eq_zero, map_natCast, smul_mulVec, natCast_mulVec] at this
    exact smul_right_injective _ q this
  · have a1 : ((N : ℚ) • δ)ᵀ * transpose_relation D.L ℚ = transpose_relation D.L ℚ * (N : ℚ) • δ⁻¹ := by
      rw [transpose_smul, smul_mul_assoc, mul_smul_comm, ← mul_one (_ * transpose_relation D.L ℚ), ← i, ← mul_assoc, parabolic_automorphism_structure.transpose_relation h.1 i]
    have a2 : ((N : ℚ) • δ⁻¹) *ᵥ y = (N : ℚ) • y := by
      rw [smul_mulVec]
      congr 1
      conv_lhs => rw [← (fx y).1 m, mulVec_mulVec, mul_eq_one_comm.1 i, one_mulVec]
    have a3 : k.eval (N : ℤ) * w.eval (N : ℤ) = d := by
      have := congrArg (eval (N : ℤ)) e1
      simpa [mul_comm] using this
    rw [c, sub_dotProduct, neg_j_times_tau, val_adjugate a1, ← mulVec_mulVec, ← aeval_map_algebraMap ℚ, ev a2, mulVec_smul, dotProduct_smul, smul_dotProduct,
      eval_natCast_map, eval_mul, eval_C]
    exact sub_eq_zero.2 (congrArg (· • _) (((congrArg (algebraMap ℤ ℚ) a3).trans (map_natCast _ d)).symm))
theorem at_5 (o : D.good_sequence_properties 𝔱 x) (ce : D.exists_commute 𝔱 = 𝔱) {b : vec_2 D.n ℚ} (m : b ∈ 𝔱) : (minpoly ℚ (ad D.L ℚ b)).Separable := by
  have c : Commute (ad D.L ℝ (int_to_rat_coe b)) (ad D.L ℝ x) := by
    have := ad_antisymmetry_lie_algebra_adjoint_properties (L := D.L) x (int_to_rat_coe b)
    rw [mem_span_iff_ad_zero.1 (coe_mem_real_span (ce.ge m)) x o.2.2, ad_zero_simultaneous_diagonalization_lie] at this
    exact (sub_eq_zero.1 this.symm).symm
  refine minpoly_separable_from_intertwining (R' := -ad D.L ℝ (int_to_rat_coe b)) (bounded_lattice_approximation.posDef_bounded_lattice_approximation o.1) ?_ ?_ <;> rw [← ad_real_commutes_with_coe]
  · rw [data_bundle_almost_complex_lattice_automorphic.real_quadratic_operator, mul_neg, neg_mul_neg, ← mul_assoc, ad_transpose_anti_commute, neg_mul, neg_neg, mul_assoc, mul_assoc,
      ((Commute.one_right _).add_right ((c.pow_right 2).smul_right (2 : ℝ))).eq]
  · exact (Commute.refl _).neg_right

theorem low_range_reflection (gamma_existence_2 : self_referential_property) (monomial_inverse_map : def_integral_approximation_bound) : bounded_growth_subalgebra := fun D => by
  obtain ⟨c, PP, c0, R⟩ := gamma_existence_2 D
  choose C hC using fun P => transfer_structure_congruence.bounded_approximation_properties.existence_of_bounded_coefficients_bounded_approximation_properties_3 (D := D) monomial_inverse_map P c0
  obtain ⟨K, hK⟩ := (Set.finite_range fun q : Fin D.n × Fin D.n × Fin D.n => (D.L.c q.1 q.2.1 q.2.2).natAbs).bddAbove
  generalize hm : (D.n + 1) * (D.n + 1) = m
  generalize one_point_weighted_sum_probabilistic_independence_bounds : 2 * (D.n ^ 7 * K * PP.sup C + 1) = Z
  refine ⟨(Z + 4 * m) * m, fun 𝔱 x δ N o ce h bounded_of_succ fx => ?_⟩
  obtain ⟨d₁, b₁, indicator_vec⟩ := den o h bounded_of_succ fx
  obtain ⟨γ, hγ, P, hP, r⟩ := R x o.1
  have property_N := ((field_property_instance D 3).1 γ).1 hγ |>.1
  have fiber_norm_scaling := (bounded_lattice_approximation.transpose_2 field_property_instance f_property property_N (strong_implies_weak_condition o)).1
  obtain ⟨-, v, pj, bv⟩ := hC P _ _ _ r fiber_norm_scaling (bounded_lattice_approximation.map_preserves_dependence property_N indicator_vec)
  have ad_orthogonality : ∀ a ∈ 𝔱, ∀ b ∈ 𝔱, ad D.L ℚ a *ᵥ b = 0 := fun a p b q => mem_iff_ad_zero.1 (ce.ge q) a p
  have gi : ∀ y, int_vec_to_rat γ⁻¹ *ᵥ int_vec_to_rat γ *ᵥ y = y := fun y => by rw [mulVec_mulVec]; exact (congrArg (· *ᵥ y) (gl_int_to_matrix_R_inv γ).2).trans (one_mulVec y)
  have tm : ∀ w, cast_vec_int_to_rat (γ⁻¹.1 *ᵥ v *ᵥ w) ∈ 𝔱 := fun w => by
    obtain ⟨y, p, e⟩ := (pj.2 w).1
    rw [bounded_lattice_approximation.embedding_mul_vec, ← e]
    exact (congrArg (· ∈ 𝔱) (gi y)).mpr p
  have I : ∀ s : Finset (Fin D.n), ∃ w : vec_2 D.n ℤ, (∀ i, |((v *ᵥ w) i : ℝ)| ≤ s.card * (D.n ^ 4 * (C P * d₁ ^ 2 : ℕ))) ∧ ∀ j ∈ s,
      ad D.L ℚ (cast_vec_int_to_rat (γ⁻¹.1 *ᵥ v *ᵥ Pi.single j 1)) ∈ Algebra.adjoin ℚ {ad D.L ℚ (cast_vec_int_to_rat (γ⁻¹.1 *ᵥ v *ᵥ w))} := fun s => by
    induction s using Finset.induction_on with
    | empty => exact ⟨0, by simp, by simp⟩
    | insert j s excluded_index ih =>
      obtain ⟨w, place_log_bound, alpha_mul_w_zero⟩ := ih
      obtain ⟨k, make_tuple, ack_monotone_add⟩ := algebraic_fixed_point (sub_eq_zero.1 (by rw [← ad_antisymmetry_lie_algebra_adjoint_properties, ad_orthogonality _ (tm w) _ (tm (Pi.single j 1)), ad_zero_simultaneous_diagonalization_lie])) (at_5 o ce (tm w))
        (at_5 o ce (tm (Pi.single j 1)))
      refine ⟨w + (k : ℤ) • Pi.single j 1, fun i => ?_, ?_⟩
      · rw [mulVec_add, mulVec_smul, Finset.card_insert_of_notMem excluded_index, mulVec_single_one, Pi.add_apply, Int.cast_add, Nat.cast_succ,
          add_one_mul]
        refine (abs_add_le _ _).trans (add_le_add (place_log_bound i) ?_)
        rw [Pi.smul_apply, smul_eq_mul, Int.cast_mul, abs_mul, Int.cast_natCast, Nat.abs_cast]
        exact mul_le_mul (by exact_mod_cast make_tuple) (bv i j) (abs_nonneg _) (by positivity)
      · rw [show cast_vec_int_to_rat (γ⁻¹.1 *ᵥ v *ᵥ (w + (k : ℤ) • Pi.single j 1)) = cast_vec_int_to_rat (γ⁻¹.1 *ᵥ v *ᵥ w) + (k : ℚ) • cast_vec_int_to_rat (γ⁻¹.1 *ᵥ v *ᵥ Pi.single j 1) by
          rw [mulVec_add, mulVec_add, mulVec_smul, mulVec_smul]; ext i; simp only [cast_vec_int_to_rat, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; push_cast; rfl,
          ad_additive_adjoint_structure_constants, ad_smul_linear_bilinear_symplectic_bounds]
        refine Finset.forall_mem_insert _ _ _ |>.2 ⟨ack_monotone_add, fun i p => Algebra.adjoin_singleton_le ?_ (alpha_mul_w_zero i p)⟩
        exact (add_mem_cancel_right (Subalgebra.smul_mem _ ack_monotone_add (k : ℚ))).1 (Algebra.self_mem_adjoin_singleton ℚ _)
  obtain ⟨w, place_log_bound, alpha_mul_w_zero⟩ := I Finset.univ
  have ta := tm w
  have ga : γ.1 *ᵥ γ⁻¹.1 *ᵥ v *ᵥ w = v *ᵥ w := by rw [mulVec_mulVec, Units.mul_inv, one_mulVec]
  generalize γ⁻¹.1 *ᵥ v *ᵥ w = a at ta ga alpha_mul_w_zero
  have al : ∀ b ∈ 𝔱, ad D.L ℚ b ∈ Algebra.adjoin ℚ {ad D.L ℚ (cast_vec_int_to_rat a)} := fun b p => gi b ▸ transfer_structure_congruence.bounded_approximation_properties.computable_pred_nat_le_computable_function_closure_5 pj fiber_norm_scaling
    (W := (Algebra.adjoin ℚ {ad D.L ℚ (cast_vec_int_to_rat a)}).toSubmodule.comap (ad_linear_map_simultaneous_diagonalization_lie D.L ℚ ∘ₗ (int_vec_to_rat γ⁻¹).mulVecLin))
    (fun j => by have := alpha_mul_w_zero j (Finset.mem_univ j); rwa [bounded_lattice_approximation.embedding_mul_vec] at this) ⟨b, p, rfl⟩
  have zc : matrix_algebra_map_int_to_rat (ad D.L ℤ a) = ad D.L ℚ (cast_vec_int_to_rat a) := by
    ext i j; change ((ad D.L ℤ a i j : ℤ) : ℚ) = _; simp [ad, cast_vec_int_to_rat, Matrix.sum_apply, -zsmul_eq_mul]
  obtain ⟨g, G, e⟩ := integral_element_height_bound_separable_minpoly_eigenbounds (R := D.n ^ 7 * K * (C P * d₁ ^ 2) + 1) (zc ▸ (Matrix.isIntegral _).map matrix_algebra_map_int_to_rat) (at_5 o ce ta) fun z u ne e => by
    rw [show map_ofReal_formula (ad D.L ℚ (cast_vec_int_to_rat a)) = ad D.L ℂ fun i => a i by ext i j; simp [map_ofReal_formula, ad, cast_vec_int_to_rat, Matrix.sum_apply]] at e
    have e' : gl_int_to_matrix_R ℂ γ *ᵥ _ = gl_int_to_matrix_R ℂ γ *ᵥ _ := congrArg (gl_int_to_matrix_R ℂ γ *ᵥ ·) e
    rw [mulVec_mulVec, ad_int_equivariance property_N, ← mulVec_mulVec, mulVec_smul, show gl_int_to_matrix_R ℂ γ *ᵥ (fun i => (a i : ℂ)) = fun i => ((v *ᵥ w) i : ℂ) by
      rw [← ga]; ext i; simp [mulVec, dotProduct]] at e'
    refine (eigenvalue_norm_le_one (Y := D.n * (D.n * (D.n ^ 4 * (C P * d₁ ^ 2 : ℕ)) * K)) (by positivity) (fun i j => ?_) (fun z => ne ?_) e').trans ?_
    · rw [ad, Matrix.sum_apply]
      refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul Finset.univ _ (D.n * (D.n ^ 4 * (C P * d₁ ^ 2 : ℕ)) * K : ℝ) fun k _ => ?_).trans_eq
        (by simp))
      rw [Matrix.smul_apply, smul_eq_mul, norm_mul, Matrix.map_apply, Complex.norm_intCast, Complex.norm_intCast]
      refine mul_le_mul (by simpa using place_log_bound k) ?_ (abs_nonneg _) (by positivity)
      rw [← Int.cast_abs, ← Int.natCast_natAbs]
      exact_mod_cast hK ⟨(k, i, j), rfl⟩
    · rw [← one_mulVec u, ← (gl_int_to_matrix_R_inv γ).2, ← mulVec_mulVec, z, mulVec_zero]
    · push_cast; linarith
  obtain ⟨k, F, s, e'⟩ := G.factorization_exponent_stability_result 0 (by rw [Int.cast_zero, norm_zero]; positivity)
  obtain ⟨d, d0, d1, u, u', e1⟩ := F.p_adic_norm_bound (Nat.succ_pos _)
  have B : 2 * (D.n ^ 7 * K * (C P * d₁ ^ 2) + 1) ≤ (N + 2) ^ (Z + 4 * m) := by
    have a1 : d₁ ^ 2 ≤ (N + 2) ^ (4 * m) := (Nat.pow_le_pow_left (b₁.trans (Nat.pow_le_pow_left
      (show 2 * N ≤ (N + 2) ^ 2 by nlinarith) _)) 2).trans_eq (by rw [hm, ← pow_mul, ← pow_mul]; congr 1; omega)
    have a2 : Z ≤ (N + 2) ^ Z := (Nat.lt_pow_self (by omega)).le
    have a3 := Nat.mul_le_mul_left (D.n ^ 7 * K) (Nat.mul_le_mul_right (d₁ ^ 2) (Finset.le_sup (f := C) hP))
    have a_le_t_minus_invR_times_J_with_Q := Nat.pow_pos (n := 2) indicator_vec.1
    rw [pow_add]
    refine le_trans ?_ (Nat.mul_le_mul a2 a1)
    rw [← one_point_weighted_sum_probabilistic_independence_bounds]; nlinarith
  refine ⟨a, _, d, fun b => ⟨⟨ad_orthogonality _ ta b, fun z => ce.le (mem_iff_ad_zero.2 fun y p => ?_)⟩, al b⟩, ⟨F.monomial_to_poly, F.dg, by simp, ?_, fun z p => ?_⟩,
    d0, d1.trans ?_, Ideal.mem_span_pair.2 ⟨u, u', e1⟩⟩
  · obtain ⟨q, e⟩ := (Algebra.adjoin_singleton_eq_range_aeval ℚ _).le (al y p)
    have e : aeval (ad D.L ℚ (cast_vec_int_to_rat a)) q = ad D.L ℚ y := e
    have a1 := ev ((ad_orthogonality _ ta y p).trans (zero_smul ℚ y).symm) q
    have a2 := ev (z.trans (zero_smul ℚ b).symm) q
    rw [e] at a1 a2
    obtain h0 | rfl := smul_eq_zero.1 (a1.symm.trans (ad_self_zero y))
    · rw [a2, h0, zero_smul]
    · rw [ad_zero_simultaneous_diagonalization_lie, zero_mulVec]
  · refine Matrix.map_injective (Int.cast_injective (α := ℚ)) ((aeval_algHom_apply matrix_algebra_map_int_to_rat _ _).symm.trans (Eq.trans ?_ (map_zero matrix_algebra_map_int_to_rat).symm))
    rw [zc, e', map_mul, e, zero_mul]
  · refine (F.scaling_factor_existence z (aeval_eq_zero_of_mem_rootSet p)).trans (Nat.cast_le.2 ((Nat.le_mul_of_pos_left _ two_pos).trans (B.trans
      (Nat.pow_le_pow_right (by omega) (Nat.le_mul_of_pos_right _ (by rw [← hm]; positivity))))))
  · rw [hm, pow_mul]; exact Nat.pow_le_pow_left B m
end almost_complex_lattice_automorphic.valuation_integrality_spectral.separable_minpoly_eigenbounds
