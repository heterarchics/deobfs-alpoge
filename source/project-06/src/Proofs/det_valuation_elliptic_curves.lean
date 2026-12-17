module
public import Proofs.modular_curve_j_invariant

@[expose] public section

open valuation_height_bounds_3 UpperHalfPlane Matrix Module
open scoped MatrixGroups Classical

namespace modular_forms_core.H
variable {P Q : dual_pair_separation} {σ ρ : ℂ ≃+* ℂ} {p N : ℕ} {O : ValuationSubring ℂ} {X Y Z : int_matrix_2x2} {τ : ℍ}

theorem det_valuation_eq_n (hp : p.Prime) {a n : ℕ} (h : X.det = (p ^ a * n : ℕ)) (hn : ¬p ∣ n) : sup_value p X = n := by
  rw [sup_value, h, Int.natAbs_natCast, Nat.ordCompl_pow_mul_of_not_dvd a hp hn]

theorem det_factorization_decomposition (p : ℕ) (h : 0 < X.det) : X.det = (p ^ X.det.natAbs.factorization p * sup_value p X : ℕ) := by
  rw [sup_value, Nat.ordProj_mul_ordCompl_eq_self, Int.natAbs_of_nonneg h.le]

theorem pair_satisfies (hp : p.Prime) (c : squarefree_det_condition p τ) {t : Fin 3 → ℍ} (ht : ∀ k, ∃ σ : ℂ ≃+* ℂ, σ (modular_j_invariant_ratio τ) = modular_j_invariant_ratio (t k))
    (a : primitive X) (b : primitive Y) (hX : perm_preserves_agreement_sets X (t 0) (t 1)) (hY : perm_preserves_agreement_sets Y (t 1) (t 2)) (e : Y.det = X.det)
    (k : ¬(p : ℤ) ∣ X.det ∨ ¬(p : ℤ) ^ 2 ∣ X.det ∧ subgroup_map p (Y * X) = 0) :
    ∃ g : SL(2, ℤ), Y * X = X.det • g.1 ∧ t 2 = g • t 0 := by
  have m := relation_trans_composition hY hX
  obtain ⟨l, Z, relative_measure_of_cell_submodule, pr, z⟩ := primitive_decomposition_exists m.1.ne'
  have morphism_evaluation_at_points := (relation_scalar_invariant relative_measure_of_cell_submodule).1 (z ▸ m)
  have d := congrArg det z
  rw [det_mul, e, det_smul, Fintype.card_fin] at d
  have q := (c t X Y Z ht a b pr hX hY morphism_evaluation_at_points).2
  rw [show sup_value p Y = sup_value p X by rw [sup_value, sup_value, e], Nat.gcd_self, sq, mul_eq_right₀ (mul_self_ne_zero.2
    (show sup_value p X ≠ 0 from (Nat.ordCompl_pos p (Int.natAbs_ne_zero.2 hX.1.ne')).ne'))] at q
  have pi := Nat.prime_iff_prime_int.1 hp
  have derivation_pair_in_closure : Z.det = 1 := by
    have f := det_factorization_decomposition p morphism_evaluation_at_points.1
    rw [q, mul_one] at f
    by_contra n
    have eqn_to_divisor : (p : ℤ) ∣ Z.det := f ▸ Int.natCast_dvd_natCast.2 (dvd_pow_self p fun z => n (by simpa [z] using f))
    have standard_derivative_on_ratfunc := (pi.dvd_or_dvd (d ▸ eqn_to_divisor.mul_left _)).elim id id
    obtain ⟨ceiling_quotient_formula, degree_formula_local_embedding_approximation⟩ := k.resolve_left (not_not.2 standard_derivative_on_ratfunc)
    have := Fact.mk hp
    rw [z, reduction_mod_N_scalar_compat, smul_eq_zero] at degree_formula_local_embedding_approximation
    rcases degree_formula_local_embedding_approximation with degree_formula_local_embedding_approximation | degree_formula_local_embedding_approximation
    · obtain ⟨l, rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 degree_formula_local_embedding_approximation
      obtain ⟨x, hx⟩ := standard_derivative_on_ratfunc
      rw [hx] at d ceiling_quotient_formula
      have : x * x = l ^ 2 * Z.det := mul_left_cancel₀ (pow_ne_zero 2 pi.ne_zero) (by linear_combination d)
      exact ceiling_quotient_formula (sq (p : ℤ) ▸ mul_dvd_mul_left _ ((pi.dvd_or_dvd (this ▸ eqn_to_divisor.mul_left _)).elim id id))
    · exact pi.not_unit (pr p (Z.map (· / (p : ℤ))) (Matrix.ext fun i j => (Int.mul_ediv_cancel'
        ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (congrFun (congrFun degree_formula_local_embedding_approximation i) j))).symm))
  rw [derivation_pair_in_closure, mul_one, sq] at d
  obtain ⟨g, rfl⟩ : ∃ g : SL(2, ℤ), g.1 = Z := ⟨⟨Z, derivation_pair_in_closure⟩, rfl⟩
  have := target_unique morphism_evaluation_at_points (sl2z_action_maps_tau g _)
  rcases mul_self_eq_mul_self_iff.1 d with d | d
  · exact ⟨g, d ▸ z, this⟩
  · exact ⟨-g, by rw [d, z, SpecialLinearGroup.coe_neg, neg_smul_neg], by rwa [ModularGroup.SL_neg_smul]⟩

theorem exists_equivalent_curve_same_j (n : 1 < N) {M : mat2_zmod_p N} (h : uniform_shift_bound_section_bundle_quotient σ P Q N M) {g : SL(2, ℤ)} (e : Q.τ = g • τ) :
    ∃ R : dual_pair_separation, R.τ = τ ∧ R.c₄ = Q.c₄ ∧ R.c₆ = Q.c₆ ∧ ∀ N M, 1 < N → uniform_shift_bound_section_bundle_quotient σ P Q N M → uniform_shift_bound_section_bundle_quotient σ P R N (subgroup_map N g.1.adjugate * M) := by
  obtain ⟨R, a, b⟩ := kernel_eq_image_pi_smul g⁻¹ Q
  exact ⟨R, by rw [a, e, inv_smul_smul], (b N n).1.symm, (b N n).2.1.symm, fun N M n h => isomorphism_composition h (b N n)⟩

variable (S : separates_points_by_algebra_maps) (C : frobenius_data_unitary_approximation_setup) (I : pair_compatibility_modular_forms_core) (hp : p.Prime) (c : squarefree_det_condition p P.τ) (cm : no_nontrivial_self_pairs P.τ) (pr : primitive X)
  (hX : perm_preserves_agreement_sets X P.τ Q.τ) (d : ¬(p : ℤ) ∣ X.det)
include C I hp c cm pr hX d

theorem det_and_inverse_germ_bound (h4 : σ P.c₄ = Q.c₄) (reduction_coordinate_height_dichotomy : σ P.c₆ = Q.c₆) : ∃ R : dual_pair_separation, R.τ = P.τ ∧ ∀ N M, 1 < N → IsUnit (X.det : ZMod N) →
    uniform_shift_bound_section_bundle_quotient σ P Q N M → ∃ B, uniform_shift_bound_section_bundle_quotient (σ.trans σ) P R N B ∧ ((subgroup_map N X.adjugate * M) ^ 2 = (X.det : ZMod N) • B ∨
      (subgroup_map N X.adjugate * M) ^ 2 = -((X.det : ZMod N) • B)) := by
  obtain ⟨Q', four_arg_typed_product, pointwise_has_witness⟩ := (C σ Q).1
  have j : σ (modular_j_invariant_ratio P.τ) = modular_j_invariant_ratio Q.τ := by rw [j_invariant_cubed_formula, j_invariant_cubed_formula, map_pow, h4]
  have j' : σ (modular_j_invariant_ratio Q.τ) = modular_j_invariant_ratio Q'.τ := by rw [j_invariant_cubed_formula, j_invariant_cubed_formula, map_pow, four_arg_typed_product]
  obtain ⟨Y, hY, e, indexed_family_pullback_along_sigma, k⟩ := I σ P Q Q Q' X cm hX j j'
  obtain ⟨g, g1, g2⟩ := pair_satisfies hp c (t := ![P.τ, Q.τ, Q'.τ]) (Fin.forall_fin_succ.2 ⟨⟨.refl _, rfl⟩,
    Fin.forall_fin_two.2 ⟨⟨σ, j⟩, σ.trans σ, (congrArg σ j).trans j'⟩⟩) pr (indexed_family_pullback_along_sigma pr) hX hY e (.inl d)
  obtain ⟨R, a, b⟩ := kernel_eq_image_pi_smul g⁻¹ Q'
  refine ⟨R, by rw [a, show Q'.τ = g • P.τ from g2, inv_smul_smul], fun N M n u h => ?_⟩
  have : NeZero N := ⟨by omega⟩
  obtain ⟨M', h', -⟩ := ((C σ Q).2 Q' ((C σ P).2 Q cm h4 reduction_coordinate_height_dichotomy).1 four_arg_typed_product pointwise_has_witness).2 N n
  refine ⟨subgroup_map N (g⁻¹).1 * (M' * M), (isomorphism_composition (isomorphism_composition h h') (b N n) :), ?_⟩
  have a1 : (subgroup_map N X).adjugate * (subgroup_map N Y).adjugate = (X.det : ZMod N) • subgroup_map N (g⁻¹).1 := by
    rw [← adjugate_mul_distrib, ← cast_zmod_mul, g1, reduction_mod_N_scalar_compat, adjugate_smul, ← reduction_mod_N_preserves_adjugate]; simp
  have a2 : (X.det : ZMod N) • (subgroup_map N X.adjugate * M) ^ 2 =
      (X.det : ZMod N) • (subgroup_map N (g⁻¹).1 * (subgroup_map N Y * M) * (subgroup_map N X).adjugate * M) := by
    rw [← smul_mul_assoc, ← smul_mul_assoc, ← smul_mul_assoc, ← a1, mul_assoc _ _ (_ * M), ← mul_assoc _ _ M,
      adjugate_mul, reduction_mod_N_preserves_det, e, reduction_mod_N_preserves_adjugate, sq]
    simp only [smul_mul_assoc, mul_smul_comm, one_mul, mul_assoc]
  rw [u.smul_left_cancel] at a2
  refine (k N M M' n h h').imp (fun k => ?_) fun k => ?_ <;>
    simp only [a2, k, mul_neg, neg_mul, mul_assoc, ← mul_assoc (subgroup_map N X), mul_adjugate, reduction_mod_N_preserves_det, smul_mul_assoc,
      mul_smul_comm, one_mul]

include S

theorem adjugate_power_24_nonroot [Fact p.Prime] {q : ℕ} [Fact q.Prime] (pm_identity : (2 : ZMod q) ≠ 0) (p2 : (2 : ZMod p) ≠ 0)
    (hq : X.det = 1 ∨ ¬IsSquare (X.det : ZMod q)) (o : (6 * (p * q : ℕ) : ℂ)⁻¹ ∈ O) (op : (6 * p : ℂ)⁻¹ ∈ O)
    (co : P.c₄ ∈ O) {M : mat2_zmod_p p} {M' : mat2_zmod_p (p * q)} (h : uniform_shift_bound_section_bundle_quotient σ P Q p M) (h' : uniform_shift_bound_section_bundle_quotient σ P Q _ M') (m : M'.det = 1)
    (choice_I2_lower_bound : isomorphism_nonunit_gap O σ P p) (choice_alpha_exponential_bound : isomorphism_nonunit_gap O (σ.trans σ) P p) (choice_lower_bound : isomorphism_nonunit_gap O (σ.trans σ) P (p * q))
    (ne : (Q.c₄, Q.c₆) ≠ (P.c₄, P.c₆)) :
    (subgroup_map p X.adjugate * M) ^ 24 = (X.det : ZMod p) ^ 12 • 1 ∧ ∀ k : ZMod p, subgroup_map p X.adjugate * M ≠ k • 1 := by
  have p1 := hp.one_lt
  have q0 := (Fact.out : q.Prime)
  have n1 : 1 < p * q := one_lt_mul'' p1 q0.one_lt
  have u : (X.det : ZMod p) ≠ 0 := mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 d
  obtain ⟨R, r, k⟩ := det_and_inverse_germ_bound C I hp c cm pr hX d h.1 h.2.1
  obtain ⟨B, exponential_size_bound, product_le_exponential⟩ := k p M p1 u.isUnit h
  obtain ⟨s1, s2⟩ := T_r_determine_point S p1 op co r exponential_size_bound choice_alpha_exponential_bound
  have mm := matrix_sign_uniqueness S p1 h (isomorphism_reduce_mod_pq hp.pos q0.pos h')
  have half_dim_intersection : M.det = 1 := by
    have := (ZMod.castHom (dvd_mul_right p q) (ZMod p)).map_det M'
    rw [m, map_one] at this
    rcases mm with e | e <;> rw [e] <;> simpa [det_neg] using this.symm
  refine ⟨?_, fun t e => ?_⟩
  · have : B ^ 12 = 1 := by rw [show 12 = 6 * 2 from rfl, pow_mul]; rcases s1 with e | e <;> simp [e]
    rw [show 24 = 2 * 12 from rfl, pow_mul]
    rcases product_le_exponential with e | e <;> simp only [e, Even.neg_pow (n := 12) (by decide), smul_pow, this]
  have t2 : (X.det : ZMod p) = t ^ 2 := by simpa [reduction_mod_N_preserves_adjugate, reduction_mod_N_preserves_det, half_dim_intersection, det_adjugate] using congrArg det e
  rcases hq with hq | hq
  · obtain ⟨R, a, b, f, g⟩ := exists_equivalent_curve_same_j p1 h (target_unique hX (sl2z_action_maps_tau ⟨X, hq⟩ _))
    rw [hq, Int.cast_one, eq_comm, sq_eq_one_iff] at t2
    obtain rfl := (T_r_determine_point S p1 op co a (g p M p1 h) choice_I2_lower_bound).2.2 (t2.imp (fun t => e.trans (by simp [t]))
      fun t => e.trans (by simp [t]))
    exact ne (Prod.ext b.symm f.symm)
  have e2 : (subgroup_map p X.adjugate * M) ^ 2 = (X.det : ZMod p) • 1 := by rw [e, smul_pow, one_pow, t2]
  obtain rfl := s2.2 (product_le_exponential.imp (fun b => (smul_right_injective _ u (e2.symm.trans b)).symm) fun b =>
    neg_eq_iff_eq_neg.1 (smul_right_injective _ u ((smul_neg _ _).trans (b.symm.trans e2))))
  have valuation_subalgebra_well_defined : (X.det : ZMod q) ≠ 0 := fun z => hq (z ▸ IsSquare.zero)
  obtain ⟨B', c1, c2⟩ := k _ M' n1 ((ZMod.coe_int_isUnit_iff_isCoprime _ _).2 (by
    push_cast
    exact ((Nat.prime_iff_prime_int.1 hp).coprime_iff_not_dvd.2 d).mul_left
      ((Nat.prime_iff_prime_int.1 q0).coprime_iff_not_dvd.2 (mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 valuation_subalgebra_well_defined)))) h'
  have matrix_divisibility_implies_subspace_preservation := (T_r_determine_point S n1 o co rfl c1 choice_lower_bound).2.1 rfl
  have mp : ∀ {r : ℕ} (f : ZMod (p * q) →+* ZMod r) (s : ℤ), (subgroup_map _ X.adjugate * M') ^ 2 = (s : ZMod (p * q)) • 1 →
      (subgroup_map r X.adjugate * M'.map f) ^ 2 = (s : ZMod r) • 1 := fun f s e => by
    have := congrArg f.mapMatrix e
    rw [map_pow, map_mul, Int.cast_smul_eq_zsmul, map_zsmul, map_one] at this
    rw [Int.cast_smul_eq_zsmul, ← this]
    congr 2; ext; simp
  have : (subgroup_map _ X.adjugate * M') ^ 2 = (X.det : ZMod (p * q)) • 1 ∨
      (subgroup_map _ X.adjugate * M') ^ 2 = ((-X.det : ℤ) : ZMod (p * q)) • 1 := by
    rcases c2 with a | a <;> rcases matrix_divisibility_implies_subspace_preservation with b | b <;> simp [a, b]
  rcases this with a | a
  · have a1 := mp (ZMod.castHom (dvd_mul_left q p) (ZMod q)) _ a
    have a2 : (subgroup_map q X.adjugate * M'.map (ZMod.castHom (dvd_mul_left q p) (ZMod q))).det = X.det := by
      have := (ZMod.castHom (dvd_mul_left q p) (ZMod q)).map_det M'
      rw [m, map_one, RingHom.mapMatrix_apply] at this
      simp [reduction_mod_N_preserves_adjugate, reduction_mod_N_preserves_det, ← this, det_adjugate]
    generalize subgroup_map q X.adjugate * _ = A at a1 a2
    rw [det_fin_two] at a2
    simp [sq, matrix_eq_iff_entrywise_eq, mul_apply] at a1
    exact hq ⟨(A 0 0 + A 1 1) / 2, by field_simp; linear_combination -a1.1 - a1.2.2.2 - 2 * a2⟩
  · have a1 := mp (ZMod.castHom (dvd_mul_right p q) (ZMod p)) _ a
    have : (X.det : ZMod p) • (1 : mat2_zmod_p p) = ((-X.det : ℤ) : ZMod p) • 1 := by
      rw [← a1, ← e2]; rcases mm with e | e <;> simp [e]
    have := (matrix_eq_iff_entrywise_eq.1 this).1
    simp only [Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_one, Int.cast_neg] at this
    exact mul_ne_zero p2 u (by linear_combination this)

end modular_forms_core.H
