import Proofs.matrix_quadratic_forms
import Proofs.matrix_trace_adjoint_embedding
import Proofs.factorial_bound_idempotent
import Proofs.integral_embedding_lattice

namespace matrix_quadratic_forms_2

open Matrix lattice_embedding_norm_bounds RealInnerProductSpace number_field_discriminant_height_bounds

open private lift_equiv_from_images from Proofs.matrix_trace_adjoint_embedding

section
variable {κ : Type} [Fintype κ] [DecidableEq κ] {j U U' V : Matrix κ κ ℝ} {E E' a b : Matrix κ κ ℤ} {k : ℕ}

private abbrev int_to_real_matrix_ring_hom_matrix_quadratic_forms : Matrix κ κ ℤ →+* Matrix κ κ ℝ := (Int.castRingHom ℝ).mapMatrix

private theorem dual_map_scalar_mul (ha : a ∈ integer_centralizer_subring j) (E : Matrix κ κ ℤ) :
    jᵀ * int_to_real_matrix_ring_hom_matrix_quadratic_forms (aᵀ * E) = (int_to_real_matrix_ring_hom_matrix_quadratic_forms a)ᵀ * (jᵀ * int_to_real_matrix_ring_hom_matrix_quadratic_forms E) := by
  rw [map_mul, ← mul_assoc, ← mul_assoc, ← transpose_mul, show j * int_to_real_matrix_ring_hom_matrix_quadratic_forms a = int_to_real_matrix_ring_hom_matrix_quadratic_forms a * j from (diag_iff_mem.2 ha).symm,
    transpose_mul]
  rfl

private theorem adjoint_exists (h : polarization_condition_matrix_quadratic_forms_2 j E k) (X : Matrix κ κ ℤ) : ∃ b, E * b = k • X := by
  obtain ⟨D, hD⟩ := h.exponent
  refine ⟨-Dᵀ * X, ?_⟩
  rw [← mul_assoc, mul_neg, ← neg_mul, ← h.alternating, ← transpose_mul, hD, transpose_smul, transpose_one,
    smul_mul_assoc, one_mul]

open scoped MatrixOrder in
private theorem evaluation_of_sl2_at_point (h : polarization_condition_matrix_quadratic_forms_2 j E k) : ∃ U, IsUnit U ∧ jᵀ * int_to_real_matrix_ring_hom_matrix_quadratic_forms E = Uᵀ * U :=
  CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.1 h.positive.isStrictlyPositive

private theorem transpose_intertwining_identity (hU : jᵀ * int_to_real_matrix_ring_hom_matrix_quadratic_forms E = Uᵀ * U) (hU' : jᵀ * int_to_real_matrix_ring_hom_matrix_quadratic_forms E' = U'ᵀ * U') (hV : U * V = 1)
    (ha : a ∈ integer_centralizer_subring j) (hb : E * b = k • (aᵀ * E')) : U * int_to_real_matrix_ring_hom_matrix_quadratic_forms b = k • ((U' * int_to_real_matrix_ring_hom_matrix_quadratic_forms a * V)ᵀ * U') := by
  have e := congrArg (fun X => Vᵀ * (jᵀ * int_to_real_matrix_ring_hom_matrix_quadratic_forms X)) hb
  simp only [map_nsmul, mul_smul_comm, dual_map_scalar_mul ha, hU'] at e
  rw [map_mul, ← mul_assoc jᵀ, hU, ← mul_assoc, ← mul_assoc, ← transpose_mul, hV, transpose_one, one_mul] at e
  simp only [e, transpose_mul, mul_assoc]

omit [DecidableEq κ] in
private theorem trace_bound_implies_pos_semidef {c : ℝ} (h : (V * Vᵀ).trace ≤ c) (U : Matrix κ κ ℝ) :
    (c • (Uᵀ * U) - (V * U)ᵀ * (V * U)).PosSemidef := by
  refine .of_dotProduct_mulVec_nonneg (by simp [IsHermitian, mul_assoc]) fun z => ?_
  rw [star_trivial, sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, ← mulVec_mulVec, ← mulVec_mulVec,
    dotProduct_mulVec, dotProduct_mulVec z, vecMul_transpose, vecMul_transpose, ← mulVec_mulVec, sub_nonneg]
  generalize U *ᵥ z = y
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h (Finset.sum_nonneg fun i _ => mul_self_nonneg (y i)))
  simp only [trace, diag, mul_apply, transpose_apply, dotProduct, mulVec, Finset.sum_mul Finset.univ (fun i => ∑ _l, _),
    ← sq]
  exact Finset.sum_le_sum fun i _ => Finset.sum_mul_sq_le_sq_mul_sq _ _ _

private theorem scaled_trace_inequality_pos_semidef (hU : jᵀ * int_to_real_matrix_ring_hom_matrix_quadratic_forms E = Uᵀ * U) (hU' : jᵀ * int_to_real_matrix_ring_hom_matrix_quadratic_forms E' = U'ᵀ * U') (hV : U * V = 1)
    (k₀ : k ≠ 0) (ha : a ∈ integer_centralizer_subring j) {c t : ℕ} (ht : Fintype.card κ ≤ t)
    (h : (k • (U' * int_to_real_matrix_ring_hom_matrix_quadratic_forms a * V) * (k • (U' * int_to_real_matrix_ring_hom_matrix_quadratic_forms a * V))ᵀ).trace ≤
      c * (k • (U * int_to_real_matrix_ring_hom_matrix_quadratic_forms 1 * V) * (k • (U * int_to_real_matrix_ring_hom_matrix_quadratic_forms 1 * V))ᵀ).trace) :
    (jᵀ * ((c * t) • E - aᵀ * E' * a).map ((↑) : ℤ → ℝ)).PosSemidef := by
  rw [show ∀ X : Matrix κ κ ℤ, X.map ((↑) : ℤ → ℝ) = int_to_real_matrix_ring_hom_matrix_quadratic_forms X from fun _ => rfl]
  have k₁ : (0 : ℝ) < k := Nat.cast_pos.2 k₀.bot_lt
  rw [map_one, mul_one, hV] at h
  generalize hW : U' * int_to_real_matrix_ring_hom_matrix_quadratic_forms a * V = W at h
  simp only [transpose_smul, smul_mul_assoc, mul_smul_comm, trace_smul, transpose_one, mul_one, trace_one] at h
  simp only [nsmul_eq_mul, mul_le_mul_iff_right₀ k₁] at h
  have e : W * U = U' * int_to_real_matrix_ring_hom_matrix_quadratic_forms a := by rw [← hW, mul_assoc, mul_eq_one_comm.1 hV, mul_one]
  have key := trace_bound_implies_pos_semidef (h.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.2 ht) c.cast_nonneg)) U
  rw [e, ← Nat.cast_mul, Nat.cast_smul_eq_nsmul, transpose_mul, ← mul_assoc, mul_assoc _ U'ᵀ] at key
  rwa [map_sub, map_nsmul, mul_sub, mul_smul_comm, hU, map_mul, ← mul_assoc, dual_map_scalar_mul ha, hU']

private theorem embedding_satisfies_bound {R : Subring (Matrix κ κ ℤ)} (le : R ≤ integer_centralizer_subring j) (h : polarization_condition_matrix_quadratic_forms_2 j E k)
    (h' : polarization_condition_matrix_quadratic_forms_2 j E' k) (k₀ : k ≠ 0) (hU : jᵀ * int_to_real_matrix_ring_hom_matrix_quadratic_forms E = Uᵀ * U) (hU' : jᵀ * int_to_real_matrix_ring_hom_matrix_quadratic_forms E' = U'ᵀ * U')
    (unit : IsUnit U') (hV : U * V = 1) (closed : ∀ a ∈ R, ∀ b, E' * b = aᵀ * E → b ∈ R)
    (dual : ∀ φ : R →+ ℤ, ∃ b : R, ∀ a : R, (a * b : Matrix κ κ ℤ).trace = k * φ a)
    {e : Matrix κ κ ℝ ≃ₗ[ℝ] EuclideanSpace ℝ (κ × κ)} (inner : ∀ A B, ⟪e A, e B⟫ = (A * Bᵀ).trace)
    {ι : R →+ EuclideanSpace ℝ (κ × κ)} (hι : ∀ a, ι a = e (k • (U' * int_to_real_matrix_ring_hom_matrix_quadratic_forms a * V))) :
    integral_embedding_with_dual_lattice_embedding_norm_bounds_2 ι (k ^ 4) := by
  have value (x y : R) (b) (hb : E * b = k • (y.1ᵀ * E')) : ⟪ι x, ι y⟫ = (k * (x.1 * b).trace : ℤ) := by
    rw [hι, hι, inner, smul_mul_assoc, trace_smul, mul_assoc, mul_assoc, trace_mul_comm, mul_assoc, mul_assoc,
      transpose_smul, smul_mul_assoc, ← transpose_intertwining_identity hU hU' hV (le y.2) hb, ← mul_assoc V, mul_eq_one_comm.1 hV, one_mul,
      ← map_mul, nsmul_eq_mul, Int.cast_mul, Int.cast_natCast]
    exact congrArg _ (AddMonoidHom.map_trace (Int.castRingHom ℝ) _).symm
  refine ⟨(injective_iff_map_eq_zero ι).2 fun a ha => ?_, fun x y => ?_, fun φ => ?_⟩
  · rw [hι, e.map_eq_zero_iff, ← Nat.cast_smul_eq_nsmul ℝ, smul_eq_zero_iff_right (Nat.cast_ne_zero.2 k₀),
      (IsUnit.of_mul_eq_one_right U hV).mul_left_eq_zero, unit.mul_right_eq_zero] at ha
    exact Subtype.ext (map_injective Int.cast_injective (ha.trans (map_zero int_to_real_matrix_ring_hom_matrix_quadratic_forms).symm))
  · exact (adjoint_exists h _).elim fun b hb => ⟨_, value x y b hb⟩
  obtain ⟨b, hb⟩ := dual φ
  obtain ⟨y, hy⟩ := adjoint_exists h' (b.1ᵀ * E)
  refine ⟨⟨y, closed _ (nsmul_mem b.2 k) y (by rw [hy, transpose_smul, smul_mul_assoc])⟩, fun x => ?_⟩
  rw [value x _ (k • k • b.1) (by
    have t := congrArg transpose hy
    rw [transpose_mul, transpose_smul, transpose_mul, transpose_transpose, h.alternating, h'.alternating, mul_neg,
      neg_mul, smul_neg, neg_inj] at t
    rw [t, mul_smul_comm, mul_smul_comm]), mul_smul_comm, mul_smul_comm, trace_smul, trace_smul, hb]
  simp only [nsmul_eq_mul]
  push_cast
  ring

end

private theorem additive_map_scalar_multiplication {R : Type} [Ring R] [Module.IsTorsionFree ℤ R] {u : R ≃+ R} {k n r : ℕ} (h : k * n ≠ 0)
    {x : Fin r → R} (span : ∀ m, ∃ c : Fin r → ℤ, n • m = ∑ i, c i • x i) (one : ∀ i, u (k • x i) = u 1 * k • x i)
    (m : R) : u m = u 1 * m := by
  obtain ⟨c, hc⟩ := span m
  refine smul_right_injective R (r := ((k * n : ℕ) : ℤ)) (Nat.cast_ne_zero.2 h) ?_
  simp only [natCast_zsmul, ← map_nsmul, ← mul_smul_comm, mul_smul, hc, Finset.smul_sum, smul_comm k (c _), map_sum,
    map_zsmul, one, Finset.mul_sum]

def inverse_flag (t : ℕ) : ℕ := t * t + t * t + (t.factorial ^ 4 + t.factorial ^ 4 * two_m_times_m_factorial (t * t))

private theorem bound_function_t_computable : Computable inverse_flag :=
  have s : Computable fun t : ℕ => t * t := prime_ideal_containment_set.mul .id .id
  have f : Computable fun t : ℕ => t.factorial ^ 4 := prime_ideal_containment_set.pow (prime_ideal_containment_set.computable_factorial_computable_function_closure_5 .id) (.const 4)
  have c : Computable fun t : ℕ => two_m_times_m_factorial (t * t) := computable_auxiliary_function.comp s
  prime_ideal_containment_set.add (prime_ideal_containment_set.add s s) (prime_ideal_containment_set.add f (prime_ideal_containment_set.mul f c))

def scaled_bound_function_definition (t : ℕ) : ℕ := lattice_isomorphism_bound (inverse_flag t) * t

theorem scaled_bound_function_computability : Computable scaled_bound_function_definition :=
  have h : Computable fun t => lattice_isomorphism_bound (inverse_flag t) := lattice_isomorphism_bound_computable.comp bound_function_t_computable
  prime_ideal_containment_set.mul h .id

theorem main_existence_pos_semidef : ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (j : Matrix κ κ ℝ)
    (R : Subring (Matrix κ κ ℤ)) (E E' : Matrix κ κ ℤ) (t : ℕ), Fintype.card κ ≤ t → R ≤ integer_centralizer_subring j →
    polarization_condition_matrix_quadratic_forms_2 j E t.factorial → polarization_condition_matrix_quadratic_forms_2 j E' t.factorial →
    (∀ a ∈ R, ∀ b, E * b = aᵀ * E → b ∈ R) → (∀ a ∈ R, ∀ b, E' * b = aᵀ * E → b ∈ R) →
    (∀ φ : R →+ ℤ, ∃ b : R, ∀ a : R, (a * b : Matrix κ κ ℤ).trace = t.factorial * φ a) →
    ∃ u ∈ R, IsUnit u ∧ (jᵀ * (scaled_bound_function_definition t • E - uᵀ * E' * u).map ((↑) : ℤ → ℝ)).PosSemidef := by
  intro κ _ _ j R E E' t hκ le h h' closed closed' dual
  unfold scaled_bound_function_definition
  have k₀ := t.factorial_ne_zero
  generalize hk : t.factorial = k at *
  obtain ⟨e, inner, norm⟩ := lift_equiv_from_images κ
  obtain ⟨U, unit, hU⟩ := evaluation_of_sl2_at_point h
  obtain ⟨U', unit', hU'⟩ := evaluation_of_sl2_at_point h'
  obtain ⟨V, hV, hV'⟩ := isUnit_iff_exists.1 unit
  let ρ (X : Matrix κ κ ℝ) : R →+ Matrix κ κ ℝ := .mk' (fun a => k • (X * int_to_real_matrix_ring_hom_matrix_quadratic_forms a * V)) fun a b => by
    rw [Subring.coe_add, map_add, mul_add, add_mul, smul_add]
  obtain ⟨ι, hι⟩ : ∃ ι : Matrix κ κ ℝ → R →+ EuclideanSpace ℝ (κ × κ), ∀ X a, ι X a = e (k • (X * int_to_real_matrix_ring_hom_matrix_quadratic_forms a * V)) :=
    ⟨fun X => e.toAddEquiv.toAddMonoidHom.comp (ρ X), fun _ _ => rfl⟩
  have emb := embedding_satisfies_bound le h h k₀ hU hU unit hV closed dual inner (hι U)
  have dim : Module.finrank ℝ (EuclideanSpace ℝ (κ × κ)) ≤ t * t := by
    rw [finrank_euclideanSpace, Fintype.card_prod]
    gcongr
  obtain ⟨r, hr, x, basis, n, n₀, span⟩ := emb.factor_matrix_trace_bound (pow_ne_zero 4 k₀) dim
  choose y hy using fun i => adjoint_exists h ((x i).1ᵀ * E)
  let w : Fin r ⊕ Fin r → R := Sum.elim (fun i => k • x i) fun i =>
    ⟨y i, closed _ (nsmul_mem (x i).2 k) _ (by rw [hy, transpose_smul, smul_mul_assoc])⟩
  have left (i) : U * int_to_real_matrix_ring_hom_matrix_quadratic_forms (w (.inl i)) * V = k • (U * int_to_real_matrix_ring_hom_matrix_quadratic_forms (x i) * V) := by
    rw [show (w (.inl i)).1 = k • (x i).1 from rfl, map_nsmul, mul_smul_comm, smul_mul_assoc]
  have right (i) : U * int_to_real_matrix_ring_hom_matrix_quadratic_forms (w (.inr i)) * V = (U * int_to_real_matrix_ring_hom_matrix_quadratic_forms (w (.inl i)) * V)ᵀ := by
    rw [left, show (w (.inr i)).1 = y i from rfl, transpose_intertwining_identity hU hU hV (le (x i).2) (hy i), smul_mul_assoc, mul_assoc, hV,
      mul_one, transpose_smul]
  have star (a) : U * int_to_real_matrix_ring_hom_matrix_quadratic_forms (w a.swap) * V = (U * int_to_real_matrix_ring_hom_matrix_quadratic_forms (w a) * V)ᵀ := by
    rcases a with i | i
    exacts [right i, by rw [right, transpose_transpose]; rfl]
  have small (a) : ‖e (U * int_to_real_matrix_ring_hom_matrix_quadratic_forms (w a) * V)‖ ≤ inverse_flag t := by
    have s (i) : ‖e (U * int_to_real_matrix_ring_hom_matrix_quadratic_forms (w (.inl i)) * V)‖ ≤ inverse_flag t := by
      rw [left, ← hι]
      exact (basis.short i).trans (Nat.cast_le.2 (hk ▸ le_add_left le_add_self))
    rcases a with i | i
    · exact s i
    · refine le_of_eq_of_le ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_) (s i)
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner, inner, right, transpose_transpose,
        trace_mul_comm]
  have act (X a) (m : R) : ι X (m * w a) = e.conj (LinearMap.mulRight ℝ (U * int_to_real_matrix_ring_hom_matrix_quadratic_forms (w a) * V)) (ι X m) := by
    simp only [hι, LinearEquiv.conj_apply_apply, e.symm_apply_apply, LinearMap.mulRight_apply, Subring.coe_mul, map_mul,
      smul_mul_assoc, mul_assoc]
    rw [← mul_assoc V U, hV', one_mul]
  have : Module.Finite ℤ R := .of_injective R.subtype.toAddMonoidHom.toIntLinearMap Subtype.val_injective
  have : Module.IsTorsionFree ℤ R :=
    Function.Injective.moduleIsTorsionFree R.subtype Subtype.val_injective fun _ _ => map_zsmul R.subtype _ _
  obtain ⟨u, comm, bound⟩ := lattice_isomorphism_norm_bound R _ _ (fun a => AddMonoidHom.mulRight (w a)) _ Sum.swap (ι U) (ι U') _
    (inverse_flag t)
    (dim.trans (le_add_right le_self_add)) (by
      rw [Fintype.card_sum, Fintype.card_fin]
      exact le_add_right (add_le_add hr hr)) (pow_ne_zero 4 k₀) (hk ▸ le_add_left le_self_add) emb
    (embedding_satisfies_bound le h h' k₀ hU hU' unit' hV closed' dual inner (hι U')) (act U) (act U')
    (fun a p q => by
      obtain ⟨p, rfl⟩ := e.surjective p
      obtain ⟨q, rfl⟩ := e.surjective q
      simp only [LinearEquiv.conj_apply_apply, e.symm_apply_apply, LinearMap.mulRight_apply, inner, star]
      rw [transpose_mul q, transpose_transpose, mul_assoc p])
    fun a p => by
      obtain ⟨p, rfl⟩ := e.surjective p
      rw [LinearEquiv.conj_apply_apply, e.symm_apply_apply, LinearMap.mulRight_apply, mul_comm]
      exact (norm _ _).trans (mul_le_mul_of_nonneg_left (small a) (norm_nonneg _))
  have mul := additive_map_scalar_multiplication (u := u) (mul_ne_zero k₀ n₀) span
    fun i => (congrArg u (one_mul _)).symm.trans (comm (.inl i) 1)
  generalize lattice_isomorphism_bound (inverse_flag t) = c at bound
  refine ⟨u 1, (u 1).2,
    .of_mul_eq_one (u.symm 1).1 (congrArg Subtype.val ((mul _).symm.trans (u.apply_symm_apply 1))), ?_⟩
  have key := bound 1
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, hι, hι, inner, inner] at key
  exact scaled_trace_inequality_pos_semidef hU hU' hV k₀ (le (u 1).2) hκ key

end matrix_quadratic_forms_2
