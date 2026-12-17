import Proofs.matrix_entry_bound_powers
import Proofs.intertwining_subalgebra
import Proofs.idempotent_trace_decomposition

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.descent_approximation_framework.rank_bound_group_action
open Matrix Module Filter Topology affine_map_intertwining
variable {m : ℕ} {Q a E N F G : M m ℝ}

theorem commuting_idempotent_set_is_finite {S : Set (M m ℝ)} (i : ∀ x ∈ S, x * x = x) (c : ∀ x ∈ S, ∀ y ∈ S, x * y = y * x) : S.Finite := by
  obtain ⟨s, l, e⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R := ℝ) S).1 (IsNoetherian.noetherian _)
  refine .of_finite_image (f := fun x (k : s) => (⟨(x * k.1).rank, Nat.lt_succ_of_le (rank_le_width _)⟩ : Fin (m + 1))) (Set.toFinite _)
    fun x u y v h => ?_
  have t : ∀ x ∈ S, ∀ k ∈ s, (x * k).trace = (x * k).rank := fun x u k w => idempotent_trace_equals_rank_symplectic_intertwining (by
    rw [mul_assoc, ← mul_assoc k, c k (l w) x u, mul_assoc, i k (l w), ← mul_assoc, i x u])
  have z : ∀ w ∈ Submodule.span ℝ S, ((x - y) * w).trace = 0 := e ▸ (Submodule.span_le (p := LinearMap.ker
    (traceLinearMap _ ℝ ℝ ∘ₗ LinearMap.mulLeft ℝ (x - y)))).2 fun k w => show ((x - y) * k).trace = 0 by
      rw [sub_mul, trace_sub, t x u k w, t y v k w, show (x * k).rank = _ from congrArg Fin.val (congrFun h ⟨k, w⟩), sub_self]
  have q : (x - y) * (x - y) * (x - y) = x - y := by
    have a := i x u; have b := i y v; have d := c x u y v
    simp only [sub_mul, mul_sub, a, b, ← d, mul_assoc]
    rw [← mul_assoc x x y, a]; abel
  rw [← sub_eq_zero, ← q, (matroid_structure_entropy_decomposition_determinant_4.P_idempotent (by rw [← mul_assoc, q])).2 (z _ (sub_mem (Submodule.subset_span u) (Submodule.subset_span v))), zero_mul]
theorem rank_lower_semi_continuous (A : M m ℝ) : ∀ᶠ B in 𝓝 A, A.rank ≤ B.rank := by
  have r : ∀ B : M m ℝ, (toLin' B).rank = B.rank := fun B => (finrank_eq_rank ℝ _).symm
  have := ((isOpen_setOf_nat_le_rank A.rank).preimage (LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ
    toLin'.toLinearMap : M m ℝ →ₗ[ℝ] _).continuous_of_finiteDimensional).mem_nhds (x := A) (r A).ge
  exact mem_of_superset this fun B h => Nat.cast_le.1 (h.trans (r B).le)
variable (p : Q.PosDef)
include p
theorem lifting_with_nonvanishing {t : M m ℝ} {O} (h : O ∈ 𝓝 t) : ∃ η > 0, ∀ l, (∀ u, ((l - t) *ᵥ u) ⬝ᵥ Q *ᵥ (l - t) *ᵥ u ≤ η * (u ⬝ᵥ Q *ᵥ u)) → l ∈ O := by
  obtain ⟨B, b, rfl⟩ : ∃ B : M m ℝ, IsUnit B.det ∧ Q = Bᵀ * B := by
    open scoped MatrixOrder in obtain ⟨B, e⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 p.posSemidef.nonneg
    exact ⟨B, isUnit_of_mul_isUnit_right (det_mul _ B ▸ e ▸ p.det_pos.ne'.isUnit), e⟩
  have c : Continuous fun X : Fin m → Fin m → ℝ => t + B⁻¹ * of X := continuous_const.add (continuous_const.matrix_mul continuous_id)
  obtain ⟨ε, e0, e⟩ := Metric.mem_nhds_iff.1 (c.continuousAt.preimage_mem_nhds (x := 0) (by simpa using h))
  have T := p.posSemidef.trace_nonneg
  refine ⟨ε ^ 2 / ((Bᵀ * B).trace + 1), by positivity, fun l k => ?_⟩
  have := e (a := B * (l - t)) (mem_ball_zero_iff.2 ((pi_norm_lt_iff e0).2 fun i => (pi_norm_lt_iff e0).2 fun j =>
    abs_lt_of_sq_lt_sq ?_ e0.le))
  · rwa [← add_sub_cancel t l, ← nonsing_inv_mul_cancel_left B (l - t) b]
  have k := k (Pi.single j 1)
  rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, mulVec_mulVec, mulVec_single_one, mulVec_single_one, single_one_dotProduct] at k
  refine ((pow_two _).trans_le ((Finset.single_le_sum (fun i _ => mul_self_nonneg ((B * (l - t)) i j)) (Finset.mem_univ i)).trans k)).trans_lt ?_
  rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
  exact mul_lt_mul_of_pos_left ((Finset.single_le_sum (fun i _ => p.posSemidef.diag_nonneg (i := i)) (Finset.mem_univ j)).trans_lt
    (lt_add_one _)) (by positivity)
theorem total_scale (h : Fᵀ * Q * F + Gᵀ * Q * G = 0) : F = 0 := ext_iff_mulVec.2 fun v => by_contra fun n => by
  have e : ∀ F : M m ℝ, v ⬝ᵥ (Fᵀ * Q * F) *ᵥ v = star (F *ᵥ v) ⬝ᵥ Q *ᵥ F *ᵥ v := fun F => by
    rw [mul_assoc, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, ← mulVec_mulVec, star_trivial]
  have := congrArg (fun X => v ⬝ᵥ X *ᵥ v) h
  simp only [add_mulVec, dotProduct_add, e, zero_mulVec, dotProduct_zero] at this n
  exact (add_pos_of_pos_of_nonneg (p.dotProduct_mulVec_pos n) (p.posSemidef.dotProduct_mulVec_nonneg _)).ne' this
theorem finite_dual_decomposition (s : aᵀ * Q = -(Q * a)) (u : IsUnit a) (c_i_in_E : Commute a E) (cN : Commute a N) (i : N * N = N) (r : N.rank ≤ (E * N).rank + 2) :
    ∃ y y' f, Commute a y ∧ Commute a y' ∧ Commute a f ∧ y * E + y' * (1 - N) + f = 1 ∧
      ∀ b, Commute a b → ∃ c ∈ Algebra.adjoin ℝ {a}, f * b * f = c * f := by
  have d := p.det_pos.ne'.isUnit
  have witt_trunc_lift : Qᵀ = Q := p.1
  have ad : ∀ X, Commute a X → Commute a (Q⁻¹ * Xᵀ * Q) := fun X c => (isUnit_iff_isUnit_det Q).2 d |>.mul_left_cancel (neg_injective (by
    rw [← mul_assoc, ← neg_mul, ← s, mul_assoc, mul_assoc, mul_nonsing_inv_cancel_left _ _ d, mul_assoc, mul_nonsing_inv_cancel_left _ _ d,
      mul_assoc, ← mul_neg, ← s, ← mul_assoc, ← mul_assoc, ← transpose_mul, ← transpose_mul, c.eq]))
  have c1 := (Commute.one_right a).sub_right cN
  obtain ⟨T, e⟩ : ∃ T, T = Q⁻¹ * Eᵀ * Q * E + Q⁻¹ * (1 - N)ᵀ * Q * (1 - N) := ⟨_, rfl⟩
  have e' : Q * T = Eᵀ * Q * E + (1 - N)ᵀ * Q * (1 - N) := by simp only [e, mul_add, mul_assoc, mul_nonsing_inv_cancel_left _ _ d]
  have c_k_in_T : ∀ y ∈ Algebra.adjoin ℝ {T}, Commute a y := fun y h => Algebra.commute_of_mem_adjoin_singleton_of_commute h
    (e ▸ ((ad E c_i_in_E).mul_right c_i_in_E).add_right ((ad _ c1).mul_right c1))
  obtain ⟨f, auxiliary_complex_matrix_G_result, d_dx2, z, y, my, imag_part⟩ := integer_matrix_properties.nilpotent_vector_in_span T
  have integer_matrix_one : ∀ (k : ℕ) (F : M m ℝ), T ^ k * F = 0 → T * F = 0 := fun k => by
    induction k with
    | zero => exact fun F h => by rw [← one_mul F, ← pow_zero T, h, mul_zero]
    | succ k ih => exact fun F h => total_scale p (G := 0) (by
        have : Tᵀ * Q = Q * T := by rw [← witt_trunc_lift, ← transpose_mul, witt_trunc_lift, e']; simp only [transpose_add, transpose_mul, transpose_transpose, witt_trunc_lift, mul_assoc]
        rw [mul_zero, add_zero, transpose_mul, mul_assoc Fᵀ, this, mul_assoc, mul_assoc, ih _ (by rw [← mul_assoc, ← pow_succ, h]), mul_zero,
          mul_zero])
  have power_p_minus_one_in_closure : (E * f)ᵀ * Q * (E * f) + ((1 - N) * f)ᵀ * Q * ((1 - N) * f) = 0 := by
    rw [← mul_zero (fᵀ * Q), ← integer_matrix_one _ f z, mul_assoc fᵀ, ← mul_assoc Q, e']; simp only [transpose_mul, mul_add, add_mul, mul_assoc]
  have im : ∀ v, f *ᵥ v ∈ proj_second_component E N := fun v => (mem_proj_second_iff i).2 ⟨by
    rw [mulVec_mulVec, ← sub_eq_zero.1 ((one_sub_mul N f).symm.trans (total_scale p ((add_comm _ _).trans power_p_minus_one_in_closure)))], by rw [mulVec_mulVec, total_scale p power_p_minus_one_in_closure, zero_mulVec]⟩
  refine ⟨_, _, f, (c_k_in_T y my).mul_right (ad E c_i_in_E), (c_k_in_T y my).mul_right (ad _ c1), c_k_in_T f auxiliary_complex_matrix_G_result, by
    rw [mul_assoc, mul_assoc y, ← mul_add, ← e, imag_part, sub_add_cancel], fun b tuple_x => ?_⟩
  obtain rfl | f_i_nonzero := eq_or_ne f 0
  · exact ⟨0, zero_mem _, by simp⟩
  obtain ⟨v, n0⟩ := not_forall.1 (mt ext_iff_mulVec.2 f_i_nonzero)
  rw [zero_mulVec] at n0
  have h₁ := im v
  have h₂ := im (a *ᵥ v)
  rw [mulVec_mulVec, ← (c_k_in_T f auxiliary_complex_matrix_G_result).eq, ← mulVec_mulVec] at h₂
  generalize f *ᵥ v = n at n0 h₁ h₂
  have li : LinearIndependent ℝ ![n, a *ᵥ n] := (LinearIndependent.pair_iff' n0).2 fun r h => by
    have := congrArg (fun X => n ⬝ᵥ X *ᵥ n) s
    simp only [← mulVec_mulVec, dotProduct_mulVec n aᵀ, vecMul_transpose, neg_mulVec, ← h, mulVec_smul, dotProduct_neg, dotProduct_smul,
      smul_dotProduct, eq_neg_iff_add_eq_zero, add_self_eq_zero] at this
    rw [(smul_eq_zero.1 this).resolve_right (p.dotProduct_mulVec_pos n0).ne', zero_smul] at h
    exact n0 (mulVec_injective_of_isUnit u (h.symm.trans (mulVec_zero a).symm))
  have sp : Submodule.span ℝ {n, a *ᵥ n} = proj_second_component E N := Submodule.eq_of_le_of_finrank_le (Submodule.span_le.2 (Set.pair_subset h₁ h₂)) (by
    have := finrank_span_eq_card li
    rw [Matrix.range_cons_cons_empty] at this
    rw [this, Fintype.card_fin]; have := rank_decomposition_formula_affine_map_intertwining E N; omega)
  obtain ⟨r, t, h⟩ := Submodule.mem_span_pair.1 (sp.ge (im (b *ᵥ n)))
  have c : Commute a (r • 1 + t • a) := ((Commute.one_right a).smul_right r).add_right ((Commute.refl a).smul_right t)
  have h' : (f * b) *ᵥ n = (r • 1 + t • a) *ᵥ n := by rw [← mulVec_mulVec, ← h, add_mulVec, smul_mulVec, smul_mulVec, one_mulVec]
  refine ⟨r • 1 + t • a, add_mem (Subalgebra.smul_mem _ (one_mem _) r) (Subalgebra.smul_mem _ (Algebra.self_mem_adjoin_singleton ℝ a) t),
    ext_iff_mulVec.2 fun w => ?_⟩
  obtain ⟨r', t', k⟩ := Submodule.mem_span_pair.1 (sp.ge (im w))
  rw [← mulVec_mulVec, ← mulVec_mulVec w, ← k, mulVec_add, mulVec_add, mulVec_smul, mulVec_smul, mulVec_smul, mulVec_smul, h',
    mulVec_mulVec n, mulVec_mulVec n, ← c.eq, ← ((c_k_in_T f auxiliary_complex_matrix_G_result).mul_right tuple_x).eq, ← mulVec_mulVec, h', mulVec_mulVec]

end almost_complex_lattice_automorphic.descent_approximation_framework.rank_bound_group_action
