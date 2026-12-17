import Proofs.matrix_modular_reduction

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.integral_extension_automorphism
open Matrix almost_complex_lattice_automorphic.matrix_degree_bounded
open L (ad_antisymmetric_simultaneous_diagonalization_lie ad_real_commutes_with_coe coe_matrix_vecMul_commute rat_det_mul)
namespace span_of_bilinear_pair
variable {D : data_bundle_almost_complex_lattice_automorphic} {C : D.galois_descent_data_approximation_admissibility} {d M N n : ℕ} {α β β' : sq_matrix D.n ℚ} {σ : ℂ ≃+* ℂ} {y y' x x' : vec_2 D.n ℝ} {u v : ℕ → sq_matrix D.n ℤ}
def r (N : ℕ) : sq_matrix n ℤ →+* sq_matrix n (ZMod N) := (Int.castRingHom (ZMod N)).mapMatrix
def int_to_real_add_hom (N : ℕ) (a : vec_2 n ℤ) : vec_2 n (ZMod N) := fun i => a i
theorem congruent_mod_N_iff_map_zmod {A B : sq_matrix n ℤ} : congruent_mod_n N A B ↔ r N A = r N B :=
  (forall₂_congr fun _ _ => (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).symm.trans eq_comm).trans Matrix.ext_iff
theorem vector_equiv_iff_reduction_eq {a b : vec_2 n ℤ} : (∀ i, (N : ℤ) ∣ (a - b) i) ↔ int_to_real_add_hom N a = int_to_real_add_hom N b :=
  (forall_congr' fun _ => (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).symm.trans eq_comm).trans funext_iff.symm
theorem mul_entropy_additive (A : sq_matrix n ℤ) (a : vec_2 n ℤ) : int_to_real_add_hom N (A *ᵥ a) = r N A *ᵥ int_to_real_add_hom N a := funext fun i => (Int.castRingHom _).map_mulVec A a i
theorem divisible_by_all_naturals_is_zero {a : ℤ} (h : ∀ N : ℕ, 0 < N → (N : ℤ) ∣ a) : a = 0 :=
  Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (h (a.natAbs + 1) (Nat.succ_pos _)) (by rw [Int.natAbs_natCast]; omega)
theorem congruent_mod_all_implies_eq {A B : sq_matrix n ℤ} (h : ∀ N, 0 < N → r N A = r N B) : A = B :=
  Matrix.ext fun i j => sub_eq_zero.1 (divisible_by_all_naturals_is_zero fun N p => congruent_mod_N_iff_map_zmod.2 (h N p) i j)
theorem action_preserves_membership (m : C.is_Galois_equivariant_pair σ y y' u) : ∃ u', C.is_Galois_equivariant_pair σ.symm y' y u' ∧ ∀ N, 0 < N → r N (u' N) * r N (u N) = 1 ∧ r N (u N) * r N (u' N) = 1 :=
  (C.inv _ _ _ _ m).imp fun _ h => ⟨h.1, fun N p => by
    have := congruent_mod_N_iff_map_zmod.1 (h.2 N p)
    rw [map_mul, map_one] at this
    exact ⟨this, mul_eq_one_comm.1 this⟩⟩
theorem cancel_unit_mod_N (m : C.is_Galois_equivariant_pair σ y y' u) (p : 0 < N) {A B : sq_matrix D.n (ZMod N)} (h : A * r N (u N) = B * r N (u N)) : A = B := by
  obtain ⟨u', -, i⟩ := action_preserves_membership m
  rw [← mul_one A, ← (i N p).2, ← mul_assoc, h, mul_assoc, (i N p).2, mul_one]
theorem teichmuller_downward {τ} (m : C.is_Galois_equivariant_pair σ y y' u) (m' : C.is_Galois_equivariant_pair τ x x' v) (p : 0 < N) (l : M ∣ N) (c : congruent_mod_n N (u N) (v N)) : congruent_mod_n M (u M) (v M) :=
  relation_M_transitive (lift_matches_truncation m p l) (relation_M_transitive (approx_cong_of_dvd l c) (relation_M_symmetric (lift_matches_truncation m' p l)))
theorem row_update_pair {e : ℕ} {A A₀ : sq_matrix D.n ℤ} (a : map_int_to_rat A = (d : ℚ) • α) (a₀ : map_int_to_rat A₀ = (e : ℚ) • α) : (e : ℤ) • A = (d : ℤ) • A₀ :=
  norm_injective (by rw [scales_with_integer_scalar, scales_with_integer_scalar, a, a₀, smul_comm])
variable (m : C.is_Galois_equivariant_pair σ y y' u) {A B : sq_matrix D.n ℤ}
include m
theorem exists_scaled_beta_from_alpha (l : canonical_submodule_pair u v α β) (a : map_int_to_rat A = (d : ℚ) • α) : ∃ B, map_int_to_rat B = (d : ℚ) • β := by
  obtain ⟨e, A₀, B₀, p, a₀, b₀, l⟩ := l
  obtain ⟨X, h⟩ := mod_four_characterization.1 (congruent_mod_N_iff_map_zmod.2 (cancel_unit_mod_N m p (A := r e ((d : ℤ) • B₀)) (B := r e 0) (by
    rw [← map_mul, smul_mul_assoc, map_zsmul, ← congruent_mod_N_iff_map_zmod.1 (l e p), ← map_zsmul, ← mul_smul_comm, ← row_update_pair a a₀, mul_smul_comm, ← map_mul,
      zero_mul]
    exact congruent_mod_N_iff_map_zmod.1 (mod_four_characterization.2 ⟨_, (zero_add _).symm⟩))))
  exact ⟨X, lift_factorization_existence (K := ℚ) p (by rw [← scales_with_integer_scalar, ← zero_add ((e : ℤ) • X), ← h, scales_with_integer_scalar, show map_int_to_rat B₀ = _ from b₀, smul_comm])⟩
theorem rank_multiplicative_identity (m' : C.is_Galois_equivariant_pair σ x x' v) (l : canonical_submodule_pair u v α β) (a : map_int_to_rat A = (d : ℚ) • α) (b : map_int_to_rat B = (d : ℚ) • β) (M : ℕ) (q : 0 < M) :
    r M (v M) * r M A = r M B * r M (u M) := by
  obtain ⟨e, A₀, B₀, p, a₀, b₀, l⟩ := l
  have t := mul_pos q p
  have k : congruent_mod_n (M * e) ((e : ℤ) • (v (M * e) * A)) ((e : ℤ) • (B * u (M * e))) := congruent_mod_N_iff_map_zmod.2 (by
    rw [← mul_smul_comm, ← smul_mul_assoc, row_update_pair a a₀, row_update_pair b b₀, mul_smul_comm, smul_mul_assoc, map_zsmul, map_zsmul, congruent_mod_N_iff_map_zmod.1 (l _ t)])
  rw [congruent_mod_N_iff_map_zmod.1 (lift_matches_truncation m t (dvd_mul_right M e)), congruent_mod_N_iff_map_zmod.1 (lift_matches_truncation m' t (dvd_mul_right M e)), ← map_mul, ← map_mul]
  refine congruent_mod_N_iff_map_zmod.1 fun i j => Int.dvd_of_mul_dvd_mul_left (Int.natCast_ne_zero.2 p.ne') ?_
  have := k i j
  rwa [← smul_sub, Nat.cast_mul, mul_comm] at this
theorem transformed_relation_unit_exists (fn : homomorphism_compatibility) (h : multiplier_structure D D d α) (m' : C.is_Galois_equivariant_pair σ (transpose_2 α y) x' v) : ∃ β, multiplier_structure D D d β ∧ canonical_submodule_pair u v α β ∧ x' = transpose_2 β y' := by
  obtain ⟨p, -, -, hi, ⟨A, a⟩, A', a'⟩ := iff_integral_extension_automorphism.1 h
  obtain ⟨β, bound_iterated, l, e⟩ := fn D D C C σ α y y' x' u v h.2.1 m m'
  obtain ⟨β', k_leq_R_bound, l', -⟩ := fn D D C C σ α⁻¹ _ x' y' v u hi m' (show C.is_Galois_equivariant_pair σ (transpose_2 α⁻¹ (transpose_2 α y)) y' u by rwa [← hom_composition_action, left_inv_2 h, hom_identity_action])
  obtain ⟨B, b⟩ := exists_scaled_beta_from_alpha m l a
  obtain ⟨B', b'⟩ := exists_scaled_beta_from_alpha m' l' a'
  have k : A' * A = (d : ℤ) • (d : ℤ) • 1 := norm_injective (by rw [mul_integral_extension_automorphism_2, scales_with_integer_scalar, scales_with_integer_scalar, a, a', smul_mul_assoc, mul_smul_comm, left_inv_2 h, norm_one_integral_extension_automorphism])
  have i : β' * β = 1 := lift_factorization_existence (K := ℚ) p (lift_factorization_existence (K := ℚ) p (by
    rw [← mul_smul_comm, ← smul_mul_assoc, ← b, ← b', ← mul_integral_extension_automorphism_2, ← norm_one_integral_extension_automorphism, ← scales_with_integer_scalar, ← scales_with_integer_scalar]
    refine congrArg _ (congruent_mod_all_implies_eq fun N q => cancel_unit_mod_N m q ?_)
    rw [map_mul, mul_assoc, ← rank_multiplicative_identity m m' l a b N q, ← mul_assoc, ← rank_multiplicative_identity m' m l' a' b' N q, mul_assoc, ← map_mul, k]
    simp only [map_zsmul, map_one, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]))
  exact ⟨β, ⟨p, bound_iterated, β', k_leq_R_bound, i, mul_eq_one_comm.1 i, fun i j => ⟨den_one_iff_int_mul.2 ⟨B, b⟩ i j, den_one_iff_int_mul.2 ⟨B', b'⟩ j i⟩⟩, l, e⟩
omit m
theorem annihilator_is_zero (h : multiplier_structure D D d α) {a : vec_2 D.n ℚ} (c : ∀ x ∈ D.X, transfer_structure_congruence.spectral_sl2_analytic D x a) : ∀ x ∈ D.X, transfer_structure_congruence.spectral_sl2_analytic D x (α *ᵥ a) := fun x m => by
  have e : x = map_to_real_x α *ᵥ transpose_2 α⁻¹ x := show x = transpose_2 α (transpose_2 α⁻¹ x) by rw [← hom_composition_action, right_inv_2 h, hom_identity_action]
  have k := c _ (action_preserves_X_integral_extension_automorphism (inv_integral_extension_automorphism h) m)
  rw [transfer_structure_congruence.spectral_sl2_analytic, ad_antisymmetric_simultaneous_diagonalization_lie, ad_real_commutes_with_coe, neg_eq_zero] at k ⊢
  rw [e, mulVec_mulVec, ← rat_det_mul, ← h.2.1.1, rat_det_mul, ← mulVec_mulVec, k, mulVec_zero]
theorem pointwise_scalar_mul_closed (c : ℚ) {a : vec_2 D.n ℚ} (h : transfer_structure_congruence.spectral_sl2_analytic D x a) : transfer_structure_congruence.spectral_sl2_analytic D x (c • a) := by
  rw [transfer_structure_congruence.spectral_sl2_analytic, show int_to_rat_coe (c • a) = (c : ℝ) • int_to_rat_coe a from funext fun _ => Rat.cast_mul _ _, mulVec_smul, h, smul_zero]
theorem embedding_mul_vec (A : sq_matrix n ℤ) (a : vec_2 n ℤ) : cast_vec_int_to_rat (A *ᵥ a) = map_int_to_rat A *ᵥ cast_vec_int_to_rat a := funext fun i => (Int.castRingHom ℚ).map_mulVec A a i
theorem den {ι κ : Type} [Fintype ι] [Fintype κ] (a : Matrix ι κ ℚ) : ∃ e : ℕ, 0 < e ∧ ∃ A : Matrix ι κ ℤ, ∀ i j, (A i j : ℚ) = e * a i j :=
  ⟨a.den, Nat.pos_of_ne_zero a.den_ne_zero, a.num, fun i j => by
    rw [← a.num_div_den i j, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 a.den_ne_zero)]⟩
end span_of_bilinear_pair
open span_of_bilinear_pair
theorem co_exp_ad_eq_xi (fn : homomorphism_compatibility) : period_axiom := fun D C σ d α y y' u h m => by
  obtain ⟨A, a⟩ := (iff_integral_extension_automorphism.1 h).2.2.2.2.1
  refine ⟨fun _ _ => transformed_relation_unit_exists m fn h, fun y'' y₁ v β m' l => ?_, fun β A B w M h' a b l abs_le_one_cases c => ?_⟩
  · obtain ⟨B, b⟩ := exists_scaled_beta_from_alpha m l a
    have k := rank_multiplicative_identity m m' l a b
    refine ⟨fun β' l' => ?_, fun x c => ?_, fun p j M e _ q c c' => ?_, fun A B a b M q => congruent_mod_N_iff_map_zmod.2 (by
      rw [map_mul, map_mul, rank_multiplicative_identity m m' l a b M q])⟩
    · obtain ⟨B', b'⟩ := exists_scaled_beta_from_alpha m l' a
      exact lift_factorization_existence (K := ℚ) h.1 (by rw [← b, ← b', congruent_mod_all_implies_eq fun N q => cancel_unit_mod_N m q ((k N q).symm.trans (rank_multiplicative_identity m m' l' a b' N q))])
    · obtain ⟨e, p, X, hx⟩ := den (of fun _ : Unit => x)
      have hx : cast_vec_int_to_rat (X ()) = (e : ℚ) • x := funext (hx ())
      have : B *ᵥ X () = A *ᵥ X () := funext fun i => sub_eq_zero.1 (divisible_by_all_naturals_is_zero fun N q => vector_equiv_iff_reduction_eq.2 ?_ i)
      · refine lift_factorization_existence (K := ℚ) p (lift_factorization_existence (K := ℚ) h.1 ?_)
        rw [← mulVec_smul β, ← mulVec_smul α, ← smul_mulVec, ← smul_mulVec, ← hx, ← a, ← b, ← embedding_mul_vec, ← embedding_mul_vec, this]
      have matrix_right_inverse := vector_equiv_iff_reduction_eq.1 (((C.wf _ _ _ _ m).2.2.2.2 N q (X ())).2 fun z t => hx ▸ pointwise_scalar_mul_closed e (c z t))
      have matrix_left_inverse := vector_equiv_iff_reduction_eq.1 (((C.wf _ _ _ _ m').2.2.2.2 N q (A *ᵥ X ())).2 fun z t => by
        rw [embedding_mul_vec, a, hx, smul_mulVec, mulVec_smul]
        exact pointwise_scalar_mul_closed _ (pointwise_scalar_mul_closed _ (annihilator_is_zero h c z t)))
      rw [← matrix_left_inverse, mul_entropy_additive, mul_entropy_additive, mul_entropy_additive, mulVec_mulVec, k N q, ← mulVec_mulVec, ← mul_entropy_additive (u N), matrix_right_inverse]
    · have := k M q
      rw [congruent_mod_N_iff_map_zmod.1 c, congruent_mod_N_iff_map_zmod.1 c', map_one, one_mul, mul_one] at this
      obtain ⟨X, t⟩ := mod_four_characterization.1 (congruent_mod_N_iff_map_zmod.2 this.symm)
      exact ⟨j, X, by rw [← Nat.cast_pow, ← e, smul_sub, ← a, ← b, t, map_add_compat, scales_with_integer_scalar, add_sub_cancel_left]⟩
  · obtain ⟨x', v, m', -⟩ := C_relation_eval_divisibility m three_pos dvd_rfl (action_preserves_X_integral_extension_automorphism h (C.wf _ _ _ _ m).1)
    obtain ⟨β₁, h₁, l₁, rfl⟩ := transformed_relation_unit_exists m fn h m'
    obtain ⟨B₁, b₁⟩ := exists_scaled_beta_from_alpha m l₁ a
    obtain ⟨v', mv, i⟩ := action_preserves_membership m'
    have t := mul_pos l.1 (pow_pos h.1 2)
    obtain ⟨G, g, cG⟩ := ratio_in_torus (M := M) (W := w * v' (M * d ^ 2)) h₁ b b₁ (congruent_mod_N_iff_map_zmod.2 (cancel_unit_mod_N m t (by
      rw [← map_mul, ← congruent_mod_N_iff_map_zmod.1 c, map_mul, map_mul, map_mul, mul_assoc, ← rank_multiplicative_identity m m' l₁ a b₁ _ t, mul_assoc, ← mul_assoc (r _ (v' _)),
        (i _ t).1, one_mul])))
    obtain ⟨γ, eta2_over_eta3_cubed, rfl⟩ := lift_to_set_member (M := 3) (mul_integral_extension_automorphism_3 h' (inv_integral_extension_automorphism h₁)) g (relation_M_transitive (approx_cong_of_dvd l.2 cG) (one_mul (1 : sq_matrix D.n ℤ) ▸ relation_M_multiplicative abs_le_one_cases
      (relation_M_transitive (relation_M_symmetric (lift_matches_truncation mv t (l.2.mul_right _))) (C.wf _ _ _ _ mv).2.2.1)))
    have e : map_int_to_rat γ.1 * β₁ = β := by rw [g, mul_assoc, left_inv_2 h₁, mul_one]
    refine ⟨fun N => γ.1 * v N, ?_, ⟨d, A, B, h.1, a, b, fun N q => congruent_mod_N_iff_map_zmod.2 ?_⟩, congruent_mod_N_iff_map_zmod.2 ?_⟩
    · rw [← e, hom_composition_action, hom_group_action_equiv]
      exact C_relation_left_action_scaling m' eta2_over_eta3_cubed
    · rw [map_mul, map_mul, mul_assoc, rank_multiplicative_identity m m' l₁ a b₁ N q, ← mul_assoc, ← map_mul, ← map_mul,
        show γ.1 * B₁ = B from norm_injective (by rw [mul_integral_extension_automorphism_2, b₁, b, mul_smul_comm, e])]
    · rw [map_mul, congruent_mod_N_iff_map_zmod.1 cG, map_mul, ← congruent_mod_N_iff_map_zmod.1 (lift_matches_truncation mv t (dvd_mul_right _ _)), mul_assoc, (i M l.1).1, mul_one]
end almost_complex_lattice_automorphic.integral_extension_automorphism
