module
public import Proofs.quadratic_relation_sl2z
public import Proofs.j_invariant_conjunction
public import Proofs.eisenstein_series_identities

@[expose] public section

open valuation_height_bounds_3 UpperHalfPlane Matrix
open scoped MatrixGroups Classical

namespace modular_forms_core.D
open H
variable {X Y B : int_matrix_2x2} {s t s' t' : ℍ} {σ : ℂ ≃+* ℂ}

theorem param_matrix (t : ℍ) : ∃ P : dual_pair_separation, P.τ = t :=
  let ⟨u, h⟩ := IsAlgClosed.exists_pow_nat_eq (discriminant_j_invariant t) (n := 6) (by norm_num); ⟨⟨t, u, h⟩, rfl⟩

theorem c4_cubed_equals_j_invariant (P : dual_pair_separation) : P.c₄ ^ 3 = modular_j_invariant_ratio P.τ := by
  rw [← j_invariant_two_definitions_agree, j_invariant_ratio, ← P.abbrev_polynomial_in_X, dual_pair_separation.c₄]; ring

theorem c6_squared_equals_j_minus_1728 (P : dual_pair_separation) : P.c₆ ^ 2 = modular_j_invariant_ratio P.τ - 1728 := by
  have := discriminant_nonzero_valuation_height_bounds_5_3 P.τ
  rw [← j_invariant_two_definitions_agree, j_invariant_ratio, dual_pair_separation.c₆, div_pow, ← pow_mul, P.abbrev_polynomial_in_X, div_sub' this]
  rw [discriminant_j_invariant]; ring

theorem tensor_decomposition_full {a b : ℂ} {n : ℕ} (h : a ^ (n + 1) = b ^ (n + 1)) : ∃ w, w ^ (n + 1) = 1 ∧ a = b / w := by
  rcases eq_or_ne a 0 with rfl | z
  · exact ⟨1, by simp, by simp [pow_eq_zero_iff n.succ_ne_zero |>.1 (h.symm.trans (by simp))]⟩
  have z' := pow_ne_zero (n + 1) z
  have : b ≠ 0 := fun e => z' (by simp [h, e])
  exact ⟨b / a, by rw [div_pow, ← h, div_self z'], by field_simp⟩

theorem implies_sieve_eventually (P : dual_pair_separation) (h : σ (modular_j_invariant_ratio P.τ) = modular_j_invariant_ratio t) : ∃ Q : dual_pair_separation, Q.τ = t ∧ σ P.c₄ = Q.c₄ ∧ σ P.c₆ = Q.c₆ := by
  obtain ⟨Q, rfl⟩ := param_matrix t
  obtain ⟨w, period_matrix_col0, between_points_inequality⟩ := tensor_decomposition_full (n := 2) (a := σ P.c₄) (b := Q.c₄) (by rw [← map_pow, c4_cubed_equals_j_invariant, c4_cubed_equals_j_invariant, h])
  obtain ⟨e, e1, e2⟩ := tensor_decomposition_full (n := 1) (a := σ P.c₆) (b := Q.c₆) (by
    rw [← map_pow, c6_squared_equals_j_minus_1728, c6_squared_equals_j_minus_1728, map_sub, h, map_ofNat])
  refine ⟨⟨Q.τ, Q.u * (e * w ^ 2), ?_⟩, rfl, between_points_inequality.trans ?_, e2.trans ?_⟩
  · rw [← Q.abbrev_polynomial_in_X]; grind
  · rw [dual_pair_separation.c₄, dual_pair_separation.c₄, div_div]; grind
  · rw [dual_pair_separation.c₆, dual_pair_separation.c₆, div_div]; grind

theorem mapped_sub (s : ℍ) (h : 0 < X.det) : ∃ t, perm_preserves_agreement_sets X s t := by
  have z : (X 1 0 : ℂ) * s + X 1 1 ≠ 0 := fun z => by
    have a : X 1 0 = 0 := by simpa [s.im_ne_zero] using congrArg Complex.im z
    have b : X 1 1 = 0 := by simpa [a] using z
    simp [det_fin_two, a, b] at h
  refine ⟨⟨(X 0 0 * s + X 0 1) / (X 1 0 * s + X 1 1), ?_⟩, h, (mul_div_cancel₀ _ z).symm⟩
  rw [Complex.div_im, ← sub_div]
  refine div_pos ((mul_pos (Int.cast_pos.2 h : (0 : ℝ) < _) s.im_pos).trans_eq ?_) (Complex.normSq_pos.2 z)
  simp [det_fin_two]; ring

theorem j_invariant_cubed_formula (h : perm_preserves_agreement_sets X s t) (e : X.det = 1) : modular_j_invariant_ratio s = modular_j_invariant_ratio t :=
  (j_invariant_surjectivity.2 _ _).2 ⟨⟨X, e⟩, target_unique (sl2z_matrix_congruence.sl2z_action_satisfies_relation ⟨X, e⟩ s) h⟩

theorem _root_.valuation_height_bounds_3.perm_preserves_agreement_sets.swap_sum_components (h : perm_preserves_agreement_sets X t t') (h' : perm_preserves_agreement_sets Y s t) : perm_preserves_agreement_sets (X * Y) s t' :=
  sl2z_matrix_congruence.perm_preserves_agreement_sets.mul h h'

theorem det_scalar_mult_2x2 (k : ℤ) (X : int_matrix_2x2) : (k • X).det = k ^ 2 * X.det := by rw [det_smul, Fintype.card_fin]

theorem identity_equivalence (s : ℍ) : perm_preserves_agreement_sets 1 s s := ⟨by simp, by simp⟩

theorem preservation_of_property_under_equivalence (c : no_nontrivial_self_pairs s) (h : perm_preserves_agreement_sets X s t) : no_nontrivial_self_pairs t := fun Y y => by
  obtain ⟨k, e⟩ := c _ ((relation_adjugate_swap h).swap_sum_components (y.swap_sum_components h))
  have e2 : X.det ^ 2 • Y = (X.det * k) • (1 : int_matrix_2x2) := by
    have := congrArg (fun Z => X * Z * X.adjugate) e
    simp only [← Matrix.mul_assoc, mul_adjugate, Matrix.mul_assoc _ X, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, Matrix.one_mul, smul_smul] at this
    rw [sq, this, mul_comm]
  have d := pow_ne_zero 2 h.1.ne'
  have a := congrFun (congrFun e2 0) 0
  exact ⟨Y 0 0, smul_right_injective _ d (by
    simp only [Matrix.smul_apply, smul_eq_mul, one_apply_eq, mul_one] at a
    simp only [e2, smul_smul, a])⟩

theorem uniqueness_up_to_scalar (c : no_nontrivial_self_pairs s) (pr : primitive X) (h : perm_preserves_agreement_sets X s t) (h' : perm_preserves_agreement_sets Y s t) :
    ∃ k : ℤ, Y = k • X ∧ Y.det = k ^ 2 * X.det :=
  let ⟨k, _, e⟩ := primitive_matrices_proportional c pr h h'; ⟨k, e, e ▸ det_scalar_mult_2x2 _ _⟩

theorem det_divisibility_under_equivalence (c : no_nontrivial_self_pairs s) (pr : primitive X) (h : perm_preserves_agreement_sets X s t) (h' : perm_preserves_agreement_sets Y s t) : X.det ∣ Y.det :=
  let ⟨_, _, e⟩ := uniqueness_up_to_scalar c pr h h'; e ▸ dvd_mul_left _ _

theorem weighted_by_measure (c : no_nontrivial_self_pairs s) (pr : primitive X) (h : perm_preserves_agreement_sets X s t) (h' : perm_preserves_agreement_sets Y s t) (d : Y.det = X.det) :
    Y = X ∨ Y = -X := by
  obtain ⟨k, e, f⟩ := uniqueness_up_to_scalar c pr h h'
  rw [d, eq_comm, mul_eq_right₀ h.1.ne', sq_eq_one_iff] at f
  exact f.imp (by simp [e, ·]) (by simp [e, ·])

theorem exists_relation_with (h : perm_preserves_agreement_sets X s t) : ∃ Y, primitive Y ∧ perm_preserves_agreement_sets Y s t := by
  obtain ⟨k, Y, a, b, rfl⟩ := primitive_decomposition_exists h.1.ne'
  exact ⟨Y, b, (relation_scalar_invariant a).1 h⟩

theorem adjugate_adjugate_eq_self_elliptic_equivalence_adjugate {R : Type} [CommRing R] (A : Matrix (Fin 2) (Fin 2) R) : A.adjugate.adjugate = A := by
  simp [adjugate_adjugate']

theorem adjugate_det_eq_det_elliptic_equivalence_adjugate : X.adjugate.det = X.det := by simp [det_adjugate]

theorem adjugate_preserves (h : primitive X) : primitive X.adjugate := fun k Y e =>
  h k Y.adjugate (by rw [← adjugate_adjugate_eq_self_elliptic_equivalence_adjugate X, e, adjugate_smul]; simp)

theorem squarefree_det_implies (h : Squarefree X.det) : primitive X := fun k Y e => h k ⟨Y.det, by rw [e, det_scalar_mult_2x2, sq]⟩

theorem transport_under_sigma (hC : frobenius_data_unitary_approximation_setup) (c : no_nontrivial_self_pairs s) (h : σ (modular_j_invariant_ratio s) = modular_j_invariant_ratio t) : no_nontrivial_self_pairs t := by
  obtain ⟨P, rfl⟩ := param_matrix s
  obtain ⟨Q, rfl, a, b⟩ := implies_sieve_eventually P h
  exact ((hC σ P).2 Q c a b).1

theorem move (hI : pair_compatibility_modular_forms_core) (c : no_nontrivial_self_pairs s) (h : perm_preserves_agreement_sets X s t) (a : σ (modular_j_invariant_ratio s) = modular_j_invariant_ratio s') (b : σ (modular_j_invariant_ratio t) = modular_j_invariant_ratio t') :
    ∃ Y, perm_preserves_agreement_sets Y s' t' ∧ Y.det = X.det ∧ (primitive X → primitive Y) := by
  obtain ⟨P, rfl⟩ := param_matrix s
  obtain ⟨Q, rfl⟩ := param_matrix t
  obtain ⟨P', rfl⟩ := param_matrix s'
  obtain ⟨Q', rfl⟩ := param_matrix t'
  exact (hI σ P Q P' Q' X c h a b).imp fun _ h => ⟨h.1, h.2.1, h.2.2.1⟩

theorem sigma_tau_consistency {P P' : dual_pair_separation} {N : ℕ} {M : mat2_zmod_p N} (h : uniform_shift_bound_section_bundle_quotient σ P P' N M) : σ (modular_j_invariant_ratio P.τ) = modular_j_invariant_ratio P'.τ := by
  rw [← c4_cubed_equals_j_invariant, map_pow, h.1, c4_cubed_equals_j_invariant]

variable {l : ℕ} [Fact l.Prime]

theorem T_r_determine_point {A U V : mat2_zmod_p l} (a : A ≠ 0) (u : U * A = 0) (v : V * A = 0) : U * V.adjugate = 0 := by
  obtain ⟨i, j, n⟩ : ∃ i j, A i j ≠ 0 := by
    by_contra! z
    exact a (ext z)
  have u0 := congrFun (congrFun u 0) j
  have u1 := congrFun (congrFun u 1) j
  have v0 := congrFun (congrFun v 0) j
  have v1 := congrFun (congrFun v 1) j
  simp only [mul_apply, Fin.sum_univ_two, Matrix.zero_apply] at u0 u1 v0 v1
  ext x y
  refine (mul_eq_zero_iff_left n).1 ?_
  fin_cases i <;> fin_cases x <;> fin_cases y <;> simp [adjugate_fin_two, mul_apply, -mul_eq_zero] <;> grind

theorem mod_l_zero_iff_l_multiple : subgroup_map l X = 0 ↔ ∃ W, X = (l : ℤ) • W :=
  ⟨fun h => ⟨fun i j => X i j / l, ext fun i j => (Int.mul_ediv_cancel'
    ((ZMod.intCast_zmod_eq_zero_iff_dvd _ l).1 (congrFun (congrFun h i) j))).symm⟩,
    by rintro ⟨W, rfl⟩; rw [reduction_mod_N_scalar_compat]; simp⟩

theorem negation_vector (l : ℕ) [h : Fact l.Prime] : Prime (l : ℤ) := Nat.prime_iff_prime_int.1 h.out

theorem implies_mod_l_nonzero (h : primitive X) : subgroup_map l X ≠ 0 := fun z => let ⟨W, e⟩ := mod_l_zero_iff_l_multiple.1 z; (negation_vector l).not_isUnit (h _ W e)

theorem scaled_difference (h : perm_preserves_agreement_sets X s t) (z : subgroup_map l X = 0) :
    ∃ W, perm_preserves_agreement_sets W s t ∧ X = (l : ℤ) • W ∧ X.det = l ^ 2 * W.det := by
  obtain ⟨W, rfl⟩ := mod_l_zero_iff_l_multiple.1 z
  exact ⟨W, (relation_scalar_invariant (negation_vector l).ne_zero).1 h, rfl, det_scalar_mult_2x2 _ _⟩

theorem mod_l_times_adjugate_zero_when_det_divisible (h : (l : ℤ) ∣ X.det) : subgroup_map l X * (subgroup_map l X).adjugate = 0 := by
  rw [mul_adjugate, reduction_mod_N_preserves_det, (ZMod.intCast_zmod_eq_zero_iff_dvd _ l).2 h, zero_smul]

theorem succ_construction {A : mat2_zmod_p l} (h : A.det = 0) : ∃ B : int_matrix_2x2, B.det = l ∧ subgroup_map l B 0 = 0 ∧ subgroup_map l B * A = 0 := by
  obtain ⟨w, n, e⟩ := exists_vecMul_eq_zero_iff.2 h
  have e := congrFun e
  simp only [vecMul, dotProduct, Fin.sum_univ_two, Pi.zero_apply] at e
  by_cases z : w 1 = 0
  · have : w 0 ≠ 0 := fun y => n (by ext i; fin_cases i <;> assumption)
    refine ⟨!![0, -l; 1, 0], by simp, by ext i; fin_cases i <;> simp, ext fun i j => ?_⟩
    have := e j
    fin_cases i <;> simp_all [mul_apply]
  · refine ⟨!![l, 0; (w 0 / w 1).val, 1], by simp, by ext i; fin_cases i <;> simp, ext fun i j => ?_⟩
    have := e j
    fin_cases i <;> simp [mul_apply]
    grind

theorem one_point_inversion (hC : frobenius_data_unitary_approximation_setup) (hI : pair_compatibility_modular_forms_core) {P P' : dual_pair_separation} {M : mat2_zmod_p l} (c : no_nontrivial_self_pairs P.τ) (h : perm_preserves_agreement_sets X P.τ t)
    (r : uniform_shift_bound_section_bundle_quotient σ P P' l M) (e : σ (modular_j_invariant_ratio t) = modular_j_invariant_ratio t') : ∃ (Q Q' : dual_pair_separation) (M' : mat2_zmod_p l) (Y : int_matrix_2x2) (k : ZMod l), Q.τ = t ∧
      Q'.τ = t' ∧ uniform_shift_bound_section_bundle_quotient σ Q Q' l M' ∧ perm_preserves_agreement_sets Y P'.τ t' ∧ Y.det = X.det ∧ k ≠ 0 ∧ M' * subgroup_map l X = k • (subgroup_map l Y * M) := by
  obtain ⟨Q, rfl⟩ := param_matrix t
  obtain ⟨Q', rfl, a, b⟩ := implies_sieve_eventually Q e
  obtain ⟨M', r', -⟩ := ((hC σ Q).2 Q' (preservation_of_property_under_equivalence c h) a b).2 l Fact.out
  obtain ⟨Y, y, d, -, f⟩ := hI σ P Q P' Q' X c h (sigma_tau_consistency r) e
  rcases f l M M' Fact.out r r' with f | f
  · exact ⟨Q, Q', M', Y, 1, rfl, rfl, r', y, d, by simp, by simp [f]⟩
  · exact ⟨Q, Q', M', Y, -1, rfl, rfl, r', y, d, by simp, by simp [f]⟩

theorem automorphism_same_tau_compatibility (hC : frobenius_data_unitary_approximation_setup) (hI : pair_compatibility_modular_forms_core) {P P' : dual_pair_separation} {M : mat2_zmod_p l} (c : no_nontrivial_self_pairs P.τ) (h : perm_preserves_agreement_sets X P.τ t)
    (pr : primitive X) (u : P'.τ = P.τ) (r : uniform_shift_bound_section_bundle_quotient σ P P' l M) (e : σ (modular_j_invariant_ratio t) = modular_j_invariant_ratio t) :
    ∃ (Q Q' : dual_pair_separation) (M' : mat2_zmod_p l) (k : ZMod l), Q.τ = t ∧ Q'.τ = t ∧ uniform_shift_bound_section_bundle_quotient σ Q Q' l M' ∧
      M' * subgroup_map l X = k • (subgroup_map l X * M) := by
  obtain ⟨Q, Q', M', Y, k, a, b, r', y, -, -, f⟩ := one_point_inversion hC hI c h r e
  obtain ⟨n, -, rfl⟩ := primitive_matrices_proportional c pr h (u ▸ y)
  exact ⟨Q, Q', M', k * n, a, b, r', by rw [f, reduction_mod_N_scalar_compat, Matrix.smul_mul, smul_smul]⟩

end modular_forms_core.D
