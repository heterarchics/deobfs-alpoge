import Proofs.matrix_quadratic_forms
import Proofs.matrix_trace_adjoint_embedding
import Proofs.factorial_bound_idempotent
import Proofs.embedding_extension_bound

namespace matrix_quadratic_forms_2

open Matrix lattice_embedding_norm_bounds RealInnerProductSpace number_field_discriminant_height_bounds

variable {κ G : Type} [Fintype κ] [DecidableEq κ] [Group G] [Fintype G] [DecidableEq G] {j : Matrix κ κ ℝ}
  {α : G →* RingAut (integer_centralizer_subring j)} {E : G → Matrix κ κ ℤ} {k : ℕ}

omit [Fintype κ] [DecidableEq κ] in
private theorem smul_left_cancel_nnreal {X Y : Matrix κ κ ℤ} (k₀ : k ≠ 0) (e : k • X = k • Y) : X = Y :=
  Matrix.ext fun i l => nsmul_right_injective k₀ (congrFun (congrFun e i) l)

private theorem map_gl_mul_inv {E X Y : Matrix κ κ ℤ} (h : polarization_condition_matrix_quadratic_forms_2 j E k) (k₀ : k ≠ 0) (e : E * X = E * Y) : X = Y := by
  obtain ⟨E', hE⟩ := h.exponent
  have c := congrArg (E' * ·) e
  simp only [← mul_assoc, hE, smul_mul_assoc, one_mul] at c
  exact smul_left_cancel_nnreal k₀ c

private theorem right_inverse_from_left {E E' : Matrix κ κ ℤ} (h : polarization_condition_matrix_quadratic_forms_2 j E k) (k₀ : k ≠ 0) (hE : E' * E = k • 1) :
    E * E' = k • 1 := by
  refine transpose_injective (map_gl_mul_inv h k₀ (neg_injective ?_))
  rw [← neg_mul, ← neg_mul, ← h.alternating, ← transpose_mul, ← transpose_mul, mul_assoc, hE, mul_smul_comm,
    smul_mul_assoc, mul_one, one_mul]

private theorem transpose_map_commute {a : Matrix κ κ ℤ} (ha : a ∈ integer_centralizer_subring j) (E : Matrix κ κ ℤ) :
    jᵀ * (aᵀ * E).map ((↑) : ℤ → ℝ) = (a.map ((↑) : ℤ → ℝ))ᵀ * (jᵀ * E.map (↑)) := by
  rw [← mul_assoc, ← transpose_mul, ← diag_iff_mem.2 ha, transpose_mul, mul_assoc]
  exact congrArg (jᵀ * ·) (Matrix.map_mul (f := Int.castRingHom ℝ))

variable (E) in
private def equivariance_condition_matrix_quadratic_forms (A B : Matrix G G (integer_centralizer_subring j)) : Prop :=
  ∀ s u, E u * B u s = (A s u : Matrix κ κ ℤ)ᵀ * E s

variable (α E) in
private def equivariant_subring : Subring (Matrix G G (integer_centralizer_subring j)) where
  carrier := {A | (∀ γ s u, A (γ * s) (γ * u) = α γ (A s u)) ∧ ∃ B, equivariance_condition_matrix_quadratic_forms E A B}
  mul_mem' := by
    rintro A A' ⟨h, B, hB⟩ ⟨h', B', hB'⟩
    refine ⟨fun γ s u => ?_, B' * B, fun s u => ?_⟩
    · rw [mul_apply, mul_apply, map_sum, ← Equiv.sum_comp (Equiv.mulLeft γ)]
      simp [h, h']
    · simp only [mul_apply, AddSubmonoidClass.coe_finsetSum, Subring.coe_mul, transpose_sum, Finset.mul_sum,
        Finset.sum_mul, transpose_mul]
      exact Finset.sum_congr rfl fun v _ => by rw [← mul_assoc, hB', mul_assoc, hB, mul_assoc]
  one_mem' := ⟨fun γ s u => by simp [one_apply, apply_ite (α γ)], 1, fun s u => by
    rcases eq_or_ne s u with rfl | h
    · simp
    · simp [h, h.symm]⟩
  add_mem' := by
    rintro A A' ⟨h, B, hB⟩ ⟨h', B', hB'⟩
    exact ⟨fun γ s u => by simp [h, h'], B + B', fun s u => by simp [mul_add, add_mul, hB s u, hB' s u]⟩
  zero_mem' := ⟨by simp, 0, fun s u => by simp⟩
  neg_mem' := by
    rintro A ⟨h, B, hB⟩
    exact ⟨fun γ s u => by simp [h], -B, fun s u => by simp [hB s u]⟩

private theorem gen_sub_iterate (hE : ∀ s, polarization_condition_matrix_quadratic_forms_2 j (E s) k) (k₀ : k ≠ 0) :
    ∃ L : (G → integer_centralizer_subring j) →+ equivariant_subring α E, ∀ y s u, (L y).1 s u = k • α s (y (s⁻¹ * u)) := by
  choose E' h_k_exists_2 using fun s => (hE s).exponent
  have e : ∀ s u (a : integer_centralizer_subring j), E u * (E' u * a.1ᵀ * E s) = (k • a).1ᵀ * E s := fun s u a => by
    rw [← mul_assoc, ← mul_assoc, right_inverse_from_left (hE u) k₀ (h_k_exists_2 u), smul_mul_assoc, one_mul]
    rfl
  refine ⟨.mk' (fun y => ⟨of fun s u => k • α s (y (s⁻¹ * u)), fun γ s u => by simp [mul_assoc],
    of fun u s => ⟨_, (hE u).mem_under_E (hE s) (k • α s (y (s⁻¹ * u))).2 (e s u _)⟩, fun s u => e s u _⟩)
    fun y y' => Subtype.ext (Matrix.ext fun s u => ?_), fun _ _ _ => rfl⟩
  simp

omit [Group G] [DecidableEq κ] in
private theorem diagonal_posdef_comp {P : G → Matrix κ κ ℝ} (h : ∀ s, (P s).PosDef) :
    (comp G G κ κ ℝ (diagonal P)).PosDef := by
  refine .of_dotProduct_mulVec_pos (Matrix.ext fun ⟨s, i⟩ ⟨u, l⟩ => ?_) fun x hx => ?_
  · rcases eq_or_ne s u with rfl | c
    · simpa using (h s).1.apply i l
    · simp [c, c.symm]
  obtain ⟨⟨s, i⟩, hi⟩ := Function.ne_iff.1 hx
  refine (Finset.sum_pos' (fun u _ => (h u).posSemidef.dotProduct_mulVec_nonneg fun l => x (u, l))
    ⟨s, Finset.mem_univ s, (h s).dotProduct_mulVec_pos (Function.ne_iff.2 ⟨i, hi⟩)⟩).trans_eq ?_
  simp only [dotProduct, mulVec, Fintype.sum_prod_type, star_trivial]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun l _ => congrArg _ ?_
  rw [Finset.sum_eq_single u (fun v _ c => by simp [c.symm]) (by simp)]
  simp

private theorem zmodq_module_extension (hE : ∀ s, polarization_condition_matrix_quadratic_forms_2 j (E s) k) (k₀ : k ≠ 0)
    (tr : ∀ s a, (α s a : Matrix κ κ ℤ).trace = (a : Matrix κ κ ℤ).trace)
    (move : ∀ γ s u (a b : integer_centralizer_subring j), E u * b = (a : Matrix κ κ ℤ)ᵀ * E s →
      E (γ * u) * α γ b = (α γ a : Matrix κ κ ℤ)ᵀ * E (γ * s)) :
    ∃ F : ring_module_structure (equivariant_subring α E) (EuclideanSpace ℝ ((G × κ) × G × κ)), (∀ A, equivariance_condition_matrix_quadratic_forms E A.1 (F.adjoint A).1) ∧
      ∀ A C, ⟪F.embed A, F.embed (F.adjoint C)⟫ =
        (Fintype.card G * ∑ u, (A.1 1 u * C.1 u 1 : Matrix κ κ ℤ).trace : ℤ) := by
  choose B hB using fun A : equivariant_subring α E => A.2.2
  have back : ∀ A, equivariance_condition_matrix_quadratic_forms E (B A) A.1 := fun A u s => neg_injective <| by
    rw [← neg_mul, ← mul_neg, ← (hE s).alternating, ← (hE u).alternating, ← transpose_mul, hB, transpose_mul,
      transpose_transpose]
  have mem : ∀ A, B A ∈ equivariant_subring α E := fun A => ⟨fun γ u s => Subtype.ext <| map_gl_mul_inv (hE (γ * u)) k₀ <| by
    rw [hB, A.2.1, move γ s u _ _ (hB A s u)], _, back A⟩
  let r : equivariant_subring α E →+* Matrix (G × κ) (G × κ) ℤ :=
    (compRingEquiv G κ ℤ).toRingHom.comp ((integer_centralizer_subring j).subtype.mapMatrix.comp (equivariant_subring α E).subtype)
  obtain ⟨F, adjoint, inner⟩ := adjoint_embedding_existence r
    (fun A A' e => Subtype.ext (Matrix.ext fun s u => Subtype.ext (Matrix.ext fun i l =>
      congrFun (congrFun e (s, i)) (u, l))))
    (diagonal_posdef_comp fun s => (hE s).positive) (fun A => ⟨B A, mem A⟩) fun A => by
      refine ((compRingEquiv G κ ℝ).map_mul _ (of fun u s => (B A u s).1.map (↑))).symm.trans
        (Eq.trans (congrArg _ (Matrix.ext fun u s => ?_))
          ((compRingEquiv G κ ℝ).map_mul (of fun u s => ((A.1 s u).1.map (↑))ᵀ) _))
      rw [diagonal_mul, mul_diagonal, of_apply, of_apply, ← transpose_map_commute (A.1 s u).2, ← hB, mul_assoc]
      exact congrArg (jᵀ * ·) (Matrix.map_mul (f := Int.castRingHom ℝ)).symm
  refine ⟨F, fun A => adjoint ▸ hB A, fun A C => ?_⟩
  have LT_no_boundary_negative_pair : (⟨B ⟨B C, mem C⟩, mem _⟩ : equivariant_subring α E) = C :=
    Subtype.ext (Matrix.ext fun u s => Subtype.ext (map_gl_mul_inv (hE u) k₀ ((hB _ s u).trans (back C s u).symm)))
  rw [inner, adjoint, LT_no_boundary_negative_pair, ← map_mul, trace, Fintype.sum_prod_type, Int.cast_inj]
  have diagonal : ∀ s, ((A * C).1 s s : Matrix κ κ ℤ).trace = ((A * C).1 1 1 : Matrix κ κ ℤ).trace := fun s => by
    rw [← tr s ((A * C).1 1 1), ← (A * C).2.1, mul_one]
  refine (Finset.sum_congr rfl fun s _ => diagonal s).trans ?_
  simp [mul_apply, trace_sum]

private theorem exists_map_global {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {F : ring_module_structure (equivariant_subring α E) V}
    (inner : ∀ A C, ⟪F.embed A, F.embed (F.adjoint C)⟫ =
      (Fintype.card G * ∑ u, (A.1 1 u * C.1 u 1 : Matrix κ κ ℤ).trace : ℤ))
    {L : (G → integer_centralizer_subring j) →+ equivariant_subring α E} (hL : ∀ y s u, (L y).1 s u = k • α s (y (s⁻¹ * u))) (dual : trace_pairing_representative j k)
    (φ : equivariant_subring α E →+ ℤ) : ∃ C, ∀ A, ⟪F.embed A, F.embed C⟫ = (Fintype.card G * k * k * k : ℕ) * φ A := by
  choose b hb using fun u => dual ((φ.comp L).comp (AddMonoidHom.single (fun _ => integer_centralizer_subring j) u))
  refine ⟨F.adjoint (L fun v => α v (b v⁻¹)), fun A => ?_⟩
  have row : L (A.1 1) = k • A := Subtype.ext (Matrix.ext fun s u => by
    rw [hL, ← A.2.1, mul_one, mul_inv_cancel_left]
    rfl)
  have one : ∀ u, (A.1 1 u * (L fun v => α v (b v⁻¹)).1 u 1 : Matrix κ κ ℤ).trace =
      k * (k * φ (L (Pi.single u (A.1 1 u)))) := fun u => by
    rw [hL, mul_one, inv_inv, ← RingAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, RingAut.one_apply,
      AddSubmonoidClass.coe_nsmul, mul_smul_comm, trace_smul, hb, nsmul_eq_mul]
    rfl
  rw [inner, Finset.sum_congr rfl fun u _ => one u, ← Finset.mul_sum, ← Finset.mul_sum, ← map_sum, ← map_sum,
    Finset.univ_sum_single, row, map_nsmul, nsmul_eq_mul]
  push_cast
  ring

private theorem pair_has_inverse (hE : ∀ s, polarization_condition_matrix_quadratic_forms_2 j (E s) k) (k₀ : k ≠ 0) {r m : ℕ}
    {x y : Fin r → equivariant_subring α E} {w ε : equivariant_subring α E} (hε : ∀ s u, ε.1 s u = k • 1)
    (hy : ∀ i, equivariance_condition_matrix_quadratic_forms E (x i).1 (y i).1) (hx : ∀ i, x i * ε = (Fintype.card G * k) • x i)
    (hw : w * ∑ i, y i * x i = m • ε) : ∃ X : Matrix κ κ ℤ,
      X * ∑ i, ∑ s, (α s ((x i).1 1 1) : Matrix κ κ ℤ)ᵀ * E s * α s ((x i).1 1 1) = (m * k * k) • 1 := by
  have const : ∀ i s u, (x i).1 s u = α s ((x i).1 1 1) := fun i s u => by
    have e : ∀ u, ∑ v, k • (x i).1 s v = (Fintype.card G * k) • (x i).1 s u := fun u => by
      refine Eq.trans (Finset.sum_congr rfl fun v _ => ?_) (congrFun (congrFun (congrArg Subtype.val (hx i)) s) u)
      change _ = (x i).1 s v * ε.1 v u
      rw [hε, mul_smul_comm, mul_one]
    rw [← (x i).2.1, mul_one]
    exact Subtype.ext (smul_left_cancel_nnreal (mul_ne_zero Fintype.card_ne_zero k₀)
      (congrArg Subtype.val ((e u).symm.trans (e s))))
  generalize hS : ∑ i, ∑ s, (α s ((x i).1 1 1) : Matrix κ κ ℤ)ᵀ * E s * α s ((x i).1 1 1) = S
  choose E' h_k_exists_2 using fun s => (hE s).exponent
  have var_generator : ∀ u, E u * (∑ i, y i * x i).1 u 1 = S := fun u => by
    simp only [← hS, AddSubmonoidClass.coe_finsetSum, Subring.coe_mul, Matrix.sum_apply, mul_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun s _ => by
      rw [← mul_assoc, hy, const i s u, const i s 1]
  generalize ∑ i, y i * x i = h at hw var_generator
  have e : ∑ u, (w.1 1 u).1 * (h.1 u 1).1 = m • k • (1 : Matrix κ κ ℤ) := by
    have e := congrArg (fun A : equivariant_subring α E => (A.1 1 1).1) hw
    simpa only [Subring.coe_mul, mul_apply, AddSubmonoidClass.coe_finsetSum, AddSubmonoidClass.coe_nsmul,
      Matrix.smul_apply, hε, OneMemClass.coe_one] using e
  refine ⟨∑ u, w.1 1 u * E' u, ?_⟩
  rw [Finset.sum_mul, mul_comm, mul_smul, mul_smul, ← e, Finset.smul_sum]
  exact Finset.sum_congr rfl fun u _ => by
    rw [← var_generator u, mul_assoc, ← mul_assoc (E' u), h_k_exists_2, smul_mul_assoc, one_mul, mul_smul_comm]

omit [DecidableEq G] in
private theorem divisibility_from_matrix_identity (hE : ∀ s, polarization_condition_matrix_quadratic_forms_2 j (E s) k) {r m : ℕ} (m₀ : 0 < m)
    {y : Fin r → G → integer_centralizer_subring j} {X : Matrix κ κ ℤ}
    (key : X * ∑ i, ∑ s, (y i s : Matrix κ κ ℤ)ᵀ * E s * y i s = m • 1) :
    polarization_condition_matrix_quadratic_forms_2 j (∑ i, ∑ s, (y i s : Matrix κ κ ℤ)ᵀ * E s * y i s) m.factorial := by
  refine ⟨?_, (PosSemidef.posDef_iff_det_ne_zero ?_).2 ?_, ?_⟩
  · simp [transpose_sum, (hE _).alternating, mul_assoc]
  · change (jᵀ * (Int.castRingHom ℝ).mapMatrix _).PosSemidef
    simp only [map_sum, Finset.mul_sum]
    refine posSemidef_sum _ fun i _ => posSemidef_sum _ fun s _ => ?_
    rw [map_mul, ← mul_assoc, show jᵀ * (Int.castRingHom ℝ).mapMatrix _ = _ from transpose_map_commute (y i s).2 _]
    exact (hE s).positive.posSemidef.conjTranspose_mul_mul_same _
  · rw [det_mul]
    refine mul_ne_zero (left_ne_zero_of_mul ((det_mul jᵀ _).symm.trans_ne (hE 1).positive.det_pos.ne')) ?_
    rw [← Int.cast_det, Int.cast_ne_zero]
    refine right_ne_zero_of_mul (a := X.det) ?_
    rw [← det_mul, key, ← Nat.cast_smul_eq_nsmul ℤ, det_smul, det_one]
    positivity
  · obtain ⟨q, hq⟩ := Nat.dvd_factorial m₀ le_rfl
    exact ⟨q • X, by rw [smul_mul_assoc, key, smul_smul, mul_comm, ← hq]⟩

private def aux_t_factorial_chain (t : ℕ) : ℕ :=
  t * t.factorial * t.factorial * t.factorial * two_m_times_m_factorial (t * t * (t * t)) + (t * t * (t * t) + t * t.factorial)

private theorem aux_func_factorial_chain_computable : Computable aux_t_factorial_chain :=
  have hf : Computable fun t : ℕ => t.factorial := prime_ideal_containment_set.computable_factorial_computable_function_closure_5 .id
  have h4 : Computable fun t : ℕ => t * t * (t * t) := prime_ideal_containment_set.mul (prime_ideal_containment_set.mul .id .id) (prime_ideal_containment_set.mul .id .id)
  have hc : Computable fun t : ℕ => two_m_times_m_factorial (t * t * (t * t)) := computable_auxiliary_function.comp h4
  prime_ideal_containment_set.add (prime_ideal_containment_set.mul (prime_ideal_containment_set.mul (prime_ideal_containment_set.mul (prime_ideal_containment_set.mul .id hf) hf) hf) hc) (prime_ideal_containment_set.add h4 (prime_ideal_containment_set.mul .id hf))

theorem group_action_matrix_factorial_bound : bounded_quadratic_form_existence := by
  have hf : Computable fun t : ℕ => t.factorial := prime_ideal_containment_set.computable_factorial_computable_function_closure_5 .id
  have hs : Computable fun t : ℕ => factorial_bound_expression (aux_t_factorial_chain t) := computable_factorial_bound_lattice_embedding_norm_bounds.comp aux_func_factorial_chain_computable
  refine ⟨_, prime_ideal_containment_set.mul (prime_ideal_containment_set.mul (prime_ideal_containment_set.computable_factorial_computable_function_closure_5 hs) hf) hf, fun κ G _ _ _ _ j α E t hκ hG dual hE tr move => ?_⟩
  classical
  have k₀ := t.factorial_ne_zero
  have G₀ : Fintype.card G ≠ 0 := Fintype.card_ne_zero
  obtain ⟨L, hL⟩ := gen_sub_iterate (α := α) hE k₀
  obtain ⟨F, adjoint, inner⟩ := zmodq_module_extension hE k₀ tr move
  have dim : Module.finrank ℝ (EuclideanSpace ℝ ((G × κ) × G × κ)) ≤ t * t * (t * t) := by
    rw [finrank_euclideanSpace, Fintype.card_prod, Fintype.card_prod]
    gcongr
  have existence_from_bound : F.existence_property_with_lattice_matrix (aux_t_factorial_chain t) := fun A => by
    obtain ⟨n, n₀, hn⟩ := torsion_bound_via_dual dim ring_module_structure.integral_embedding_implies_isometry (by positivity) (exists_map_global inner hL dual) A
    refine ⟨n, n₀, AddSubgroup.closure_mono (fun b hb => ?_) hn⟩
    refine LE.le.trans (α := ℝ) hb (Nat.cast_le.2 (le_add_right ?_))
    gcongr
  have hε : ∀ s u, (L 1).1 s u = t.factorial • 1 := fun s u => by rw [hL, Pi.one_apply, map_one]
  obtain ⟨r, x, w, hx, hw⟩ := existence_from_bound.idempotent_factorization_bound (dim.trans (le_add_left le_self_add))
    (mul_ne_zero G₀ k₀) (le_add_left (le_add_left (Nat.mul_le_mul_right _ hG))) (e := L 1)
    (Subtype.ext (Matrix.ext fun s u => by
      rw [Subring.coe_mul, mul_apply, AddSubmonoidClass.coe_nsmul, Matrix.smul_apply]
      simp [hε, mul_assoc]))
  obtain ⟨X, key⟩ := pair_has_inverse hE k₀ hε (fun i => adjoint (x i)) hx hw
  exact ⟨r, fun i => (x i).1 1 1, divisibility_from_matrix_identity hE (by positivity) key⟩

end matrix_quadratic_forms_2
