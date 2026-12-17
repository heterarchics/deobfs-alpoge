import Proofs.integral_embedding_lattice
import Proofs.matrix_quadratic_forms

section

open multivariate_polynomial_homogeneous.computable_height_bounds
namespace matrix_quadratic_forms

open Matrix lattice_embedding_norm_bounds RealInnerProductSpace

section
variable {κ : Type} [Fintype κ] [DecidableEq κ] {j U U' V : Matrix κ κ ℝ} {E E' a b : Matrix κ κ ℤ}
    {k : ℕ}

private abbrev int_to_real_matrix_ring_hom_matrix_quadratic_forms : Matrix κ κ ℤ →+* Matrix κ κ ℝ := (Int.castRingHom ℝ).mapMatrix

private theorem transpose_vmap_mul_commute (ha : a ∈ integer_centralizer_subring j) (E : Matrix κ κ ℤ) :
    jᵀ * int_to_real_matrix_ring_hom_matrix_quadratic_forms (aᵀ * E) = (int_to_real_matrix_ring_hom_matrix_quadratic_forms a)ᵀ * (jᵀ * int_to_real_matrix_ring_hom_matrix_quadratic_forms E) := by
  rw [map_mul, ← mul_assoc, ← mul_assoc, ← transpose_mul,
    show j * int_to_real_matrix_ring_hom_matrix_quadratic_forms a = int_to_real_matrix_ring_hom_matrix_quadratic_forms a * j from (centralizer_membership_iff.2 ha).symm,
    transpose_mul]
  rfl

private theorem exists_adjoint_wrt_form (h : polarization_condition_matrix_quadratic_forms_2 j E k) (X : Matrix κ κ ℤ) :
    ∃ b, E * b = k • X := by
  obtain ⟨D, hD⟩ := h.exponent
  refine ⟨-Dᵀ * X, ?_⟩
  rw [← mul_assoc, mul_neg, ← neg_mul, ← h.alternating, ← transpose_mul, hD, transpose_smul,
    transpose_one,
    smul_mul_assoc, one_mul]

open scoped MatrixOrder in
private theorem evaluation_of_sl2_at_point (h : polarization_condition_matrix_quadratic_forms_2 j E k) : ∃ U, IsUnit U ∧ jᵀ * int_to_real_matrix_ring_hom_matrix_quadratic_forms E = Uᵀ * U :=
  CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.1 h.positive.isStrictlyPositive

private theorem vmap_b_identity (hU : jᵀ * int_to_real_matrix_ring_hom_matrix_quadratic_forms E = Uᵀ * U) (hU' : jᵀ * int_to_real_matrix_ring_hom_matrix_quadratic_forms E' = U'ᵀ * U')
    (hV : U * V = 1)
    (ha : a ∈ integer_centralizer_subring j) (hb : E * b = k • (aᵀ * E')) :
      U * int_to_real_matrix_ring_hom_matrix_quadratic_forms b = k • ((U' * int_to_real_matrix_ring_hom_matrix_quadratic_forms a * V)ᵀ * U') := by
  have e := congrArg (fun X => Vᵀ * (jᵀ * int_to_real_matrix_ring_hom_matrix_quadratic_forms X)) hb
  simp only [map_nsmul, mul_smul_comm, transpose_vmap_mul_commute ha, hU'] at e
  rw [map_mul, ← mul_assoc jᵀ, hU, ← mul_assoc, ← mul_assoc, ← transpose_mul, hV, transpose_one,
    one_mul] at e
  simp only [e, transpose_mul, mul_assoc]

omit [DecidableEq κ] in
private theorem possemidef_from_trace_bound {c : ℝ} (h : (V * Vᵀ).trace ≤ c) (U : Matrix κ κ ℝ) :
    (c • (Uᵀ * U) - (V * U)ᵀ * (V * U)).PosSemidef := by
  refine .of_dotProduct_mulVec_nonneg (by simp [IsHermitian, mul_assoc]) fun z => ?_
  rw [star_trivial, sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, ← mulVec_mulVec,
    ← mulVec_mulVec,
    dotProduct_mulVec, dotProduct_mulVec z, vecMul_transpose, vecMul_transpose, ← mulVec_mulVec,
      sub_nonneg]
  generalize U *ᵥ z = y
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h (Finset.sum_nonneg fun i _ =>
    mul_self_nonneg (y i)))
  simp only [trace, diag, mul_apply, transpose_apply, dotProduct, mulVec,
    Finset.sum_mul Finset.univ (fun i => ∑ _l, _),
    ← sq]
  exact Finset.sum_le_sum fun i _ => Finset.sum_mul_sq_le_sq_mul_sq _ _ _

private theorem possemidef_main_estimate (hU : jᵀ * int_to_real_matrix_ring_hom_matrix_quadratic_forms E = Uᵀ * U)
    (hU' : jᵀ * int_to_real_matrix_ring_hom_matrix_quadratic_forms E' = U'ᵀ * U') (hV : U * V = 1)
    (k₀ : k ≠ 0) (ha : a ∈ integer_centralizer_subring j) {c t : ℕ} (ht : Fintype.card κ ≤ t)
    (h : (k • (U' * int_to_real_matrix_ring_hom_matrix_quadratic_forms a * V) * (k • (U' * int_to_real_matrix_ring_hom_matrix_quadratic_forms a * V))ᵀ).trace ≤
      c * (k • (U * int_to_real_matrix_ring_hom_matrix_quadratic_forms 1 * V) * (k • (U * int_to_real_matrix_ring_hom_matrix_quadratic_forms 1 * V))ᵀ).trace) :
    (jᵀ * ((c * t) • E - aᵀ * E' * a).map ((↑) : ℤ → ℝ)).PosSemidef := by
  rw [show ∀ X : Matrix κ κ ℤ, X.map ((↑) : ℤ → ℝ) = int_to_real_matrix_ring_hom_matrix_quadratic_forms X from fun _ => rfl]
  have k₁ : (0 : ℝ) < k := Nat.cast_pos.2 k₀.bot_lt
  rw [map_one, mul_one, hV] at h
  generalize hW : U' * int_to_real_matrix_ring_hom_matrix_quadratic_forms a * V = W at h
  simp only [transpose_smul, smul_mul_assoc, mul_smul_comm, trace_smul, transpose_one, mul_one,
    trace_one] at h
  simp only [nsmul_eq_mul, mul_le_mul_iff_right₀ k₁] at h
  have e : W * U = U' * int_to_real_matrix_ring_hom_matrix_quadratic_forms a := by rw [← hW, mul_assoc, mul_eq_one_comm.1 hV, mul_one]
  have key := possemidef_from_trace_bound (h.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.2 ht) c.cast_nonneg))
    U
  rw [e, ← Nat.cast_mul, Nat.cast_smul_eq_nsmul, transpose_mul, ← mul_assoc, mul_assoc _ U'ᵀ] at key
  rwa [map_sub, map_nsmul, mul_sub, mul_smul_comm, hU, map_mul, ← mul_assoc, transpose_vmap_mul_commute ha, hU']

private theorem bounded_duality_result {R : Subring (Matrix κ κ ℤ)} (le : R ≤ integer_centralizer_subring j)
    (h : polarization_condition_matrix_quadratic_forms_2 j E k)
    (h' : polarization_condition_matrix_quadratic_forms_2 j E' k) (k₀ : k ≠ 0) (hU : jᵀ * int_to_real_matrix_ring_hom_matrix_quadratic_forms E = Uᵀ * U)
      (hU' : jᵀ * int_to_real_matrix_ring_hom_matrix_quadratic_forms E' = U'ᵀ * U')
    (unit : IsUnit U') (hV : U * V = 1) (closed : ∀ a ∈ R, ∀ b, E' * b = aᵀ * E → b ∈ R)
    (dual : ∀ φ : R →+ ℤ, ∃ b : R, ∀ a : R, (a * b : Matrix κ κ ℤ).trace = k * φ a)
    {e : Matrix κ κ ℝ ≃ₗ[ℝ] EuclideanSpace ℝ (κ × κ)} (inner : ∀ A B, ⟪e A, e B⟫ = (A * Bᵀ).trace)
    {ι : R →+ EuclideanSpace ℝ (κ × κ)} (hι : ∀ a, ι a = e (k • (U' * int_to_real_matrix_ring_hom_matrix_quadratic_forms a * V))) :
    integral_embedding_with_dual_lattice_embedding_norm_bounds_3 ι (k ^ 4) := by
  have value (x y : R) (b) (hb : E * b = k • (y.1ᵀ * E')) :
    ⟪ι x, ι y⟫ = (k * (x.1 * b).trace : ℤ) := by
    rw [hι, hι, inner, smul_mul_assoc, trace_smul, mul_assoc, mul_assoc, trace_mul_comm, mul_assoc,
      mul_assoc,
      transpose_smul, smul_mul_assoc, ← vmap_b_identity hU hU' hV (le y.2) hb, ← mul_assoc V,
        mul_eq_one_comm.1 hV, one_mul,
      ← map_mul, nsmul_eq_mul, Int.cast_mul, Int.cast_natCast]
    exact congrArg _ (AddMonoidHom.map_trace (Int.castRingHom ℝ) _).symm
  refine ⟨(injective_iff_map_eq_zero ι).2 fun a ha => ?_, fun x y => ?_, fun φ => ?_⟩
  · rw [hι, e.map_eq_zero_iff, ← Nat.cast_smul_eq_nsmul ℝ,
      smul_eq_zero_iff_right (Nat.cast_ne_zero.2 k₀),
      (IsUnit.of_mul_eq_one_right U hV).mul_left_eq_zero, unit.mul_right_eq_zero] at ha
    exact Subtype.ext (map_injective Int.cast_injective (ha.trans (map_zero int_to_real_matrix_ring_hom_matrix_quadratic_forms).symm))
  · exact (exists_adjoint_wrt_form h _).elim fun b hb => ⟨_, value x y b hb⟩
  obtain ⟨b, hb⟩ := dual φ
  obtain ⟨y, hy⟩ := exists_adjoint_wrt_form h' (b.1ᵀ * E)
  refine ⟨⟨y, closed _ (nsmul_mem b.2 k) y (by rw [hy, transpose_smul, smul_mul_assoc])⟩, fun x =>
    ?_⟩
  rw [value x _ (k • k • b.1) (by
    have t := congrArg transpose hy
    rw [transpose_mul, transpose_smul, transpose_mul, transpose_transpose, h.alternating,
      h'.alternating, mul_neg,
      neg_mul, smul_neg, neg_inj] at t
    rw [t, mul_smul_comm, mul_smul_comm]), mul_smul_comm, mul_smul_comm, trace_smul, trace_smul, hb]
  simp only [nsmul_eq_mul]
  push_cast
  ring

end

private theorem torsion_free_ring_endomorphism {R : Type} [Ring R] [Module.IsTorsionFree ℤ R] {u : R ≃+ R}
    {k n r : ℕ} (h : k * n ≠ 0)
    {x : Fin r → R} (span : ∀ m, ∃ c : Fin r → ℤ, n • m = ∑ i, c i • x i) (one : ∀ i,
      u (k • x i) = u 1 * k • x i)
    (m : R) : u m = u 1 * m := by
  obtain ⟨c, hc⟩ := span m
  refine smul_right_injective R (r := ((k * n : ℕ) : ℤ)) (Nat.cast_ne_zero.2 h) ?_
  simp only [natCast_zsmul, ← map_nsmul, ← mul_smul_comm, mul_smul, hc, Finset.smul_sum,
    smul_comm k (c _), map_sum,
    map_zsmul, one, Finset.mul_sum]

private theorem computable_matrix_quadratic_forms_5 : Computable quartic_factorial_expression :=
  have s : Computable fun t : ℕ => t * t := computable_function_closure_alt.computable_mul_computable_function_closure_alt .id .id
  have f : Computable fun t : ℕ => t.factorial ^ 4 :=
    computable_function_closure_alt.computable_pow_computable_function_closure_alt (computable_function_closure_alt.computable_factorial_computable_function_closure_alt .id) (.const 4)
  have c : Computable fun t : ℕ => two_m_times_m_factorial (t * t) := computable_auxiliary_function.comp s
  computable_function_closure_alt.computable_add_computable_function_closure_alt (computable_function_closure_alt.computable_add_computable_function_closure_alt s s)
    (computable_function_closure_alt.computable_add_computable_function_closure_alt f (computable_function_closure_alt.computable_mul_computable_function_closure_alt f c))

theorem computable_matrix_quadratic_forms_6 : Computable scaled_bound_function_definition :=
  have h : Computable fun t => lattice_isomorphism_bound (quartic_factorial_expression t) :=
    lattice_isomorphism_bound_computable.comp computable_matrix_quadratic_forms_5
  computable_function_closure_alt.computable_mul_computable_function_closure_alt h .id

theorem main_existence_theorem_matrix_quadratic_forms_3 : ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (j : Matrix κ κ ℝ)
    (R : Subring (Matrix κ κ ℤ)) (E E' : Matrix κ κ ℤ) (t : ℕ), Fintype.card κ ≤ t → R ≤ integer_centralizer_subring j →
    polarization_condition_matrix_quadratic_forms_2 j E t.factorial → polarization_condition_matrix_quadratic_forms_2 j E' t.factorial →
    (∀ a ∈ R, ∀ b, E * b = aᵀ * E → b ∈ R) → (∀ a ∈ R, ∀ b, E' * b = aᵀ * E → b ∈ R) →
    (∀ φ : R →+ ℤ, ∃ b : R, ∀ a : R, (a * b : Matrix κ κ ℤ).trace = t.factorial * φ a) →
    ∃ u ∈ R, IsUnit u ∧ (jᵀ * (scaled_bound_function_definition t • E - uᵀ * E' * u).map ((↑) : ℤ → ℝ)).PosSemidef := by
  intro κ _ _ j R E E' t hκ le h h' closed closed' dual
  unfold scaled_bound_function_definition
  have k₀ := t.factorial_ne_zero
  generalize hk : t.factorial = k at *
  obtain ⟨e, inner, norm⟩ := subring_eq_implies_iso κ
  obtain ⟨U, unit, hU⟩ := evaluation_of_sl2_at_point h
  obtain ⟨U', unit', hU'⟩ := evaluation_of_sl2_at_point h'
  obtain ⟨V, hV, hV'⟩ := isUnit_iff_exists.1 unit
  let ρ (X : Matrix κ κ ℝ) : R →+ Matrix κ κ ℝ :=
    .mk' (fun a => k • (X * int_to_real_matrix_ring_hom_matrix_quadratic_forms a * V)) fun a b => by
    rw [Subring.coe_add, map_add, mul_add, add_mul, smul_add]
  obtain ⟨ι, hι⟩ : ∃ ι : Matrix κ κ ℝ → R →+ EuclideanSpace ℝ (κ × κ), ∀ X a,
    ι X a = e (k • (X * int_to_real_matrix_ring_hom_matrix_quadratic_forms a * V)) :=
    ⟨fun X => e.toAddEquiv.toAddMonoidHom.comp (ρ X), fun _ _ => rfl⟩
  have emb := bounded_duality_result le h h k₀ hU hU unit hV closed dual inner (hι U)
  have dim : Module.finrank ℝ (EuclideanSpace ℝ (κ × κ)) ≤ t * t := by
    rw [finrank_euclideanSpace, Fintype.card_prod]
    gcongr
  obtain ⟨r, hr, x, basis, n, n₀, span⟩ := emb.partial_encoding_roundtrip (pow_ne_zero 4 k₀) dim
  choose y hy using fun i => exists_adjoint_wrt_form h ((x i).1ᵀ * E)
  let w : Fin r ⊕ Fin r → R := Sum.elim (fun i => k • x i) fun i =>
    ⟨y i, closed _ (nsmul_mem (x i).2 k) _ (by rw [hy, transpose_smul, smul_mul_assoc])⟩
  have left (i) : U * int_to_real_matrix_ring_hom_matrix_quadratic_forms (w (.inl i)) * V = k • (U * int_to_real_matrix_ring_hom_matrix_quadratic_forms (x i) * V) := by
    rw [show (w (.inl i)).1 = k • (x i).1 from rfl, map_nsmul, mul_smul_comm, smul_mul_assoc]
  have right (i) : U * int_to_real_matrix_ring_hom_matrix_quadratic_forms (w (.inr i)) * V = (U * int_to_real_matrix_ring_hom_matrix_quadratic_forms (w (.inl i)) * V)ᵀ := by
    rw [left, show (w (.inr i)).1 = y i from rfl, vmap_b_identity hU hU hV (le (x i).2) (hy i),
      smul_mul_assoc, mul_assoc, hV,
      mul_one, transpose_smul]
  have star (a) : U * int_to_real_matrix_ring_hom_matrix_quadratic_forms (w a.swap) * V = (U * int_to_real_matrix_ring_hom_matrix_quadratic_forms (w a) * V)ᵀ := by
    rcases a with i | i
    exacts [right i, by rw [right, transpose_transpose]; rfl]
  have small (a) : ‖e (U * int_to_real_matrix_ring_hom_matrix_quadratic_forms (w a) * V)‖ ≤ quartic_factorial_expression t := by
    have s (i) : ‖e (U * int_to_real_matrix_ring_hom_matrix_quadratic_forms (w (.inl i)) * V)‖ ≤ quartic_factorial_expression t := by
      rw [left, ← hι]
      exact (basis.short i).trans (Nat.cast_le.2 (hk ▸ le_add_left le_add_self))
    rcases a with i | i
    · exact s i
    · refine le_of_eq_of_le ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_) (s i)
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner, inner, right,
        transpose_transpose,
        trace_mul_comm]
  have act (X a) (m : R) :
    ι X (m * w a) = e.conj (LinearMap.mulRight ℝ (U * int_to_real_matrix_ring_hom_matrix_quadratic_forms (w a) * V)) (ι X m) := by
    simp only [hι, LinearEquiv.conj_apply_apply, e.symm_apply_apply, LinearMap.mulRight_apply,
      Subring.coe_mul, map_mul,
      smul_mul_assoc, mul_assoc]
    rw [← mul_assoc V U, hV', one_mul]
  have : Module.Finite ℤ R :=
    .of_injective R.subtype.toAddMonoidHom.toIntLinearMap Subtype.val_injective
  have : Module.IsTorsionFree ℤ R :=
    Function.Injective.moduleIsTorsionFree R.subtype Subtype.val_injective fun _ _ =>
      map_zsmul R.subtype _ _
  obtain ⟨u, comm, bound⟩ :=
    existence_of_commuting_isomorphism_with_norm_bound R _ _ (fun a => AddMonoidHom.mulRight (w a)) _ Sum.swap (ι U) (ι U') _
    (quartic_factorial_expression t)
    (dim.trans (le_add_right le_self_add)) (by
      rw [Fintype.card_sum, Fintype.card_fin]
      exact le_add_right (add_le_add hr hr)) (pow_ne_zero 4 k₀) (hk ▸ le_add_left le_self_add) emb
    (bounded_duality_result le h h' k₀ hU hU' unit' hV closed' dual inner (hι U')) (act U) (act U')
    (fun a p q => by
      obtain ⟨p, rfl⟩ := e.surjective p
      obtain ⟨q, rfl⟩ := e.surjective q
      simp only [LinearEquiv.conj_apply_apply, e.symm_apply_apply, LinearMap.mulRight_apply, inner,
        star]
      rw [transpose_mul q, transpose_transpose, mul_assoc p])
    fun a p => by
      obtain ⟨p, rfl⟩ := e.surjective p
      rw [LinearEquiv.conj_apply_apply, e.symm_apply_apply, LinearMap.mulRight_apply, mul_comm]
      exact (norm _ _).trans (mul_le_mul_of_nonneg_left (small a) (norm_nonneg _))
  have mul := torsion_free_ring_endomorphism (u := u) (mul_ne_zero k₀ n₀) span
    fun i => (congrArg u (one_mul _)).symm.trans (comm (.inl i) 1)
  generalize lattice_isomorphism_bound (quartic_factorial_expression t) = c at bound
  refine ⟨u 1, (u 1).2,
    .of_mul_eq_one (u.symm 1).1 (congrArg Subtype.val ((mul _).symm.trans (u.apply_symm_apply 1))),
      ?_⟩
  have key := bound 1
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, hι, hι, inner, inner] at key
  exact possemidef_main_estimate hU hU' hV k₀ (le (u 1).2) hκ key

end matrix_quadratic_forms

end

namespace matrix_quadratic_forms

open Matrix

section
variable {κ G : Type} [Fintype κ] [DecidableEq κ] [Group G] {j : Matrix κ κ ℝ}

private def fixed_subring_of_action (α : G →* RingAut (integer_centralizer_subring j)) : Subring (Matrix κ κ ℤ) :=
  (⨅ s, RingHom.eqLocus (α s).toRingHom (RingHom.id _)).map (integer_centralizer_subring j).subtype

private theorem mem_fixed_subring_iff_matrix_quadratic_forms {α : G →* RingAut (integer_centralizer_subring j)} {a : Matrix κ κ ℤ} :
    a ∈ fixed_subring_of_action α ↔ ∃ h : a ∈ integer_centralizer_subring j, ∀ s, α s ⟨a, h⟩ = ⟨a, h⟩ := by
  simp [fixed_subring_of_action, Subring.mem_iInf, RingHom.mem_eqLocus]

private theorem group_action_duality [Fintype G] (α : G →* RingAut (integer_centralizer_subring j)) {d : ℕ}
    (dual : trace_pairing_representative j d)
    (trace : ∀ s a, (α s a : Matrix κ κ ℤ).trace = (a : Matrix κ κ ℤ).trace)
      (φ : fixed_subring_of_action α →+ ℤ) :
    ∃ b : fixed_subring_of_action α, ∀ a : fixed_subring_of_action α,
      (a * b : Matrix κ κ ℤ).trace = (Fintype.card G ^ 2 * d : ℕ) * φ a := by
  have mem (a : integer_centralizer_subring j) : ((∑ s, α s a : integer_centralizer_subring j) : Matrix κ κ ℤ) ∈ fixed_subring_of_action α :=
    mem_fixed_subring_iff_matrix_quadratic_forms.2 ⟨(∑ s, α s a).2, fun u => by
      change α u (∑ s, α s a) = ∑ s, α s a
      rw [map_sum]
      exact Fintype.sum_equiv (Equiv.mulLeft u) _ _ fun s => by simp⟩
  let T : integer_centralizer_subring j →+ fixed_subring_of_action α := .mk' (fun a => ⟨_, mem a⟩) fun a b => by
    ext1
    simp [Finset.sum_add_distrib]
  obtain ⟨b, hb⟩ := dual (φ.comp T)
  refine ⟨T b, fun a => ?_⟩
  obtain ⟨ha, fix⟩ := mem_fixed_subring_iff_matrix_quadratic_forms.1 a.2
  have one : T ⟨a, ha⟩ = Fintype.card G • a := by
    ext1
    simp [T, fix]
  have two (s : G) :
    ((a : Matrix κ κ ℤ) * (α s b : Matrix κ κ ℤ)).trace = d * (Fintype.card G * φ a) := by
    have := trace s (⟨a, ha⟩ * b)
    rw [map_mul, fix, Subring.coe_mul, Subring.coe_mul, hb, AddMonoidHom.comp_apply, one,
      map_nsmul] at this
    simpa using this
  change ((a : Matrix κ κ ℤ) * ((∑ s, α s b : integer_centralizer_subring j) : Matrix κ κ ℤ)).trace = _
  rw [AddSubmonoidClass.coe_finsetSum, Finset.mul_sum, trace_sum]
  simp only [two]
  simp
  ring

end

theorem bounding_function_computable_matrix_quadratic_forms_2 : Computable bounding_function_t_matrix_quadratic_forms_2 :=
  computable_matrix_quadratic_forms_6.comp (g := fun t : ℕ => t + ((16 ^ t) ^ t) ^ 2 * t.factorial) (by fun_prop)

theorem unit_congruence_positive_semidefinite : ∀ (κ G : Type) [Fintype κ] [DecidableEq κ] [Group G]
    (j : Matrix κ κ ℝ) (ρ : G →* Matrix κ κ modular_ring_type) (χ : G →* modular_ring_type) (E E' : Matrix κ κ ℤ)
      (t : ℕ),
    Fintype.card κ ≤ t → trace_pairing_representative j t.factorial → polarization_condition_matrix_quadratic_forms_2 j E t.factorial →
      polarization_condition_matrix_quadratic_forms_2 j E' t.factorial →
    (∀ s, modular_polarization_relation (ρ s) (χ s) E E) → (∀ s, modular_polarization_relation (ρ s) (χ s) E' E') →
    (∀ s a, intertwining_matrix j j a → ∃ a', intertwining_matrix j j a' ∧ conjugation_compatibility_theta_galois_modular (ρ s) (ρ s) a a') →
    ∃ u, IsUnit u ∧ intertwining_matrix j j u ∧ (∀ s, conjugation_compatibility_theta_galois_modular (ρ s) (ρ s) u u) ∧
      (jᵀ * (bounding_function_t_matrix_quadratic_forms_2 t • E - uᵀ * E' * u).map ((↑) : ℤ → ℝ)).PosSemidef := by
  intro κ G _ _ _ j ρ χ E E' t hκ dual q_cross_term computable_composed_eval_of_encoded_polynomial conj conj' lin
  obtain ⟨α, hα⟩ := ring_aut_from_conjugation lin
  have trace (s a) : (α s a : Matrix κ κ ℤ).trace = (a : Matrix κ κ ℤ).trace := by
    refine sub_eq_zero.1 (zero_dvd_iff.1 (modular_ring_type.int_div_coe_div (Dvd.intro 0 ?_)))
    have t (X : Matrix κ κ ℤ) : ((X.trace : ℤ) : modular_ring_type) = (X.map (↑)).trace := by
      simp [Matrix.trace]
    rw [Int.cast_sub, t, t, hα, trace_mul_cycle, ← map_mul, inv_mul_cancel, map_one, one_mul,
      sub_self, mul_zero]
  have adjoint {F} (hF : ∀ s, modular_polarization_relation (ρ s) (χ s) F F) (s) (a b : integer_centralizer_subring j)
      (e : F * b = (a : Matrix κ κ ℤ)ᵀ * E) : F * α s b = (α s a : Matrix κ κ ℤ)ᵀ * E :=
        modular_ring_type.map_injective_hahn_series_coefficients_and_embeddings (by
    rw [int_matrix_map_mul_matrix_quadratic_forms_3, int_matrix_map_mul_matrix_quadratic_forms_3, transpose_map, hα, hα, equivariance_modular_characterization.1 (hF s),
      equivariance_modular_characterization.1 (conj s), ← group_action_matrix_product, ← equivariance_action_transpose_product, ← transpose_map,
      ← int_matrix_map_mul_matrix_quadratic_forms_3, ← int_matrix_map_mul_matrix_quadratic_forms_3, e])
  let π : modular_ring_type →+* ZMod 16 := Pi.evalRingHom (fun N : ℕ+ => ZMod N) 16
  let φ := (π.mapMatrix.toMonoidHom.comp ρ).toHomUnits
  have ker {s} (hs : s ∈ φ.ker) : π.mapMatrix (ρ s) = 1 := congrArg Units.val hs
  have one (u) (hu : u ∈ φ.ker) : α u = 1 :=
    q_cross_term.ring_aut_triviality t.factorial_ne_zero (trace u) (adjoint conj u) fun a => by
      have := congrArg π.mapMatrix (hα u a)
      rw [map_mul, map_mul, ker hu, ker (inv_mem hu), one_mul, mul_one] at this
      exact this.symm
  have inj := Units.val_injective.comp (QuotientGroup.kerLift_injective φ)
  let _ := Fintype.ofInjective _ inj
  have card : Fintype.card (G ⧸ φ.ker) ≤ (16 ^ t) ^ t :=
    (Fintype.card_le_of_injective _ inj).trans (by
    rw [← Fintype.card_congr of, Fintype.card_fun, Fintype.card_fun, ZMod.card]
    exact (Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide) hκ) _).trans
      (Nat.pow_le_pow_right (by positivity) hκ))
  have d := Nat.factorial_dvd_factorial (le_self_add (a := t)
    (b := ((16 ^ t) ^ t) ^ 2 * t.factorial))
  let β := QuotientGroup.lift _ α one
  have closed {F} (F_j_maps_into_G : polarization_condition_matrix_quadratic_forms_2 j F t.factorial) (hF : ∀ s,
    modular_polarization_relation (ρ s) (χ s) F F) :
      ∀ a ∈ fixed_subring_of_action β, ∀ b, F * b = aᵀ * E → b ∈ fixed_subring_of_action β := fun a ha b e => by
    obtain ⟨ha, fix⟩ := mem_fixed_subring_iff_matrix_quadratic_forms.1 ha
    refine mem_fixed_subring_iff_matrix_quadratic_forms.2 ⟨F_j_maps_into_G.adjoint_membership_transfer q_cross_term ha e, ?_⟩
    rintro ⟨s⟩
    have := adjoint hF s ⟨a, ha⟩ ⟨b, F_j_maps_into_G.adjoint_membership_transfer q_cross_term ha e⟩ e
    rw [show α s ⟨a, ha⟩ = ⟨a, ha⟩ from fix s, ← e] at this
    obtain ⟨D, hD⟩ := F_j_maps_into_G.exponent
    have q := congrArg (D * ·) this
    simp only [← mul_assoc, hD, smul_mul_assoc, one_mul] at q
    exact Subtype.ext (Matrix.ext fun x y =>
      nsmul_right_injective t.factorial_ne_zero (congrFun₂ q x y))
  obtain ⟨u, hu, unit, pos⟩ := main_existence_theorem_matrix_quadratic_forms_3 κ j (fixed_subring_of_action β) E E' _ (hκ.trans le_self_add)
    (fun a ha => (mem_fixed_subring_iff_matrix_quadratic_forms.1 ha).1)
    (q_cross_term.congruence_divisibility_trans d) (computable_composed_eval_of_encoded_polynomial.congruence_divisibility_trans d) (closed q_cross_term conj) (closed computable_composed_eval_of_encoded_polynomial conj') fun ψ => by
      obtain ⟨m, hm⟩ : Fintype.card (G ⧸ φ.ker) ^ 2 * t.factorial ∣
          (t + ((16 ^ t) ^ t) ^ 2 * t.factorial).factorial :=
        Nat.dvd_factorial (Nat.mul_pos (pow_pos Fintype.card_pos _) t.factorial_pos)
          (le_add_left (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left card _)))
      refine (group_action_duality β dual (by rintro ⟨s⟩; exact trace s) (m • ψ)).imp fun b e a =>
        (e a).trans ?_
      simp [hm, mul_assoc]
  obtain ⟨hu, fix⟩ := mem_fixed_subring_iff_matrix_quadratic_forms.1 hu
  refine ⟨u, unit, centralizer_membership_iff.2 hu, fun s => ?_, pos⟩
  have := hα s ⟨u, hu⟩
  rw [show α s ⟨u, hu⟩ = ⟨u, hu⟩ from fix s] at this
  rw [conjugation_compatibility_theta_galois_modular]
  conv_rhs => rw [show u.map ((↑) : ℤ → modular_ring_type) = _ from this, mul_assoc, ← map_mul,
    inv_mul_cancel, map_one, mul_one]

end matrix_quadratic_forms
