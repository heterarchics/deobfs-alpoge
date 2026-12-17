import Proofs.abelian_scheme_isogeny
import Proofs.tau_matrix_decomposition

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.descent_approximation_framework.symplectic_intertwining
open Matrix matrix_quadratic_form_bounds
open matrix_determinant_diophantine_approximation (transformed_trace_formula data_structure_height_bounds_and_theta_series_approximation monic_polynomial_separation)
variable {κ ι ν μ R R' : Type} [Fintype κ] [DecidableEq κ] [Fintype ι] [CommRing R] [CommRing R'] {g g' m N N' : ℕ}
section
variable {Ψ M M' A A' E E' : Matrix κ κ R} {S T : Matrix (fin_g_coproduct g) κ R} {S' T' : Matrix κ (fin_g_coproduct g) R} {φ φ' : matrix_over g R}
def adjoint_pair_integral_symplectic_embedding (Ψ M M' : Matrix κ κ R) : Prop := Mᵀ * Ψ = Ψ * M'
theorem adjoint_pair_integral_symplectic_embedding.mul (a : adjoint_pair_integral_symplectic_embedding Ψ M M') (b : adjoint_pair_integral_symplectic_embedding Ψ A A') : adjoint_pair_integral_symplectic_embedding Ψ (M * A) (A' * M') := by
  rw [adjoint_pair_integral_symplectic_embedding, transpose_mul, mul_assoc, a, ← mul_assoc, b, mul_assoc]
theorem adjoint_pair_integral_symplectic_embedding.one_2 : adjoint_pair_integral_symplectic_embedding Ψ 1 1 := by simp [adjoint_pair_integral_symplectic_embedding]
theorem adjoint_pair_integral_symplectic_embedding.sub_2 (a : adjoint_pair_integral_symplectic_embedding Ψ M M') (b : adjoint_pair_integral_symplectic_embedding Ψ A A') : adjoint_pair_integral_symplectic_embedding Ψ (M - A) (M' - A') := by rw [adjoint_pair_integral_symplectic_embedding, transpose_sub, sub_mul, mul_sub, a, b]
theorem adjoint_pair_integral_symplectic_embedding.pow (a : adjoint_pair_integral_symplectic_embedding Ψ M M') (k : ℕ) : adjoint_pair_integral_symplectic_embedding Ψ (M ^ k) (M' ^ k) := by
  induction k with
  | zero => exact .one_2
  | succ k ih => rw [pow_succ, pow_succ']; exact ih.mul a
theorem isometry_neg_iff : adjoint_pair_integral_symplectic_embedding Ψ M (-M) ↔ Mᵀ * Ψ + Ψ * M = 0 := by rw [adjoint_pair_integral_symplectic_embedding, mul_neg, eq_neg_iff_add_eq_zero]
theorem adjoint_pair_integral_symplectic_embedding.reindex_family_via_equiv_structure_transfer_via_reindexing {Φ B B' : Matrix ι ι R} (a : adjoint_pair_integral_symplectic_embedding Ψ M M') (b : Bᵀ * Φ = Φ * B') : (fromBlocks M 0 0 B)ᵀ * fromBlocks Ψ 0 0 (-Φ) =
    fromBlocks Ψ 0 0 (-Φ) * fromBlocks M' 0 0 B' := by simp [fromBlocks_transpose, fromBlocks_multiply, show _ = _ from a, b]
theorem norm_via_symplectic_trace (a : adjoint_pair_integral_symplectic_embedding (J (Fin g) R) φ φ') : transformed_trace_formula φ = (φ' * φ).trace := by
  rw [transformed_trace_formula, mul_assoc (J (Fin g) R), a, ← mul_assoc, J_squared, neg_mul, neg_mul, one_mul, trace_neg, neg_neg]
theorem quadratic_form_map_ring_hom_symplectic_intertwining (f : R →+* R') (φ : matrix_over g R) : transformed_trace_formula (φ.map f) = f (transformed_trace_formula φ) := by
  rw [transformed_trace_formula, transformed_trace_formula, map_neg, AddMonoidHom.map_trace, Matrix.map_mul, Matrix.map_mul, Matrix.map_mul, map_J, transpose_map]
theorem quadratic_form_smul_symplectic_intertwining (c : R) (φ : matrix_over g R) : transformed_trace_formula (c • φ) = c ^ 2 * transformed_trace_formula φ := by simp [transformed_trace_formula, sq, mul_assoc]
theorem trace_from_blocks_symplectic_intertwining (A : Matrix κ κ R) (B : Matrix ι ι R) : (fromBlocks A 0 0 B).trace = A.trace + B.trace := by
  simp [trace, Fintype.sum_sum_type]
variable (Ψ E S S') in
structure symplectic_change_of_basis : Prop where
  i : S * S' = 1
  e : S' * S = E
  a : S'ᵀ * Ψ = -(J (Fin g) R * S)
  b : Sᵀ * J (Fin g) R = -(Ψ * S')
variable (F : symplectic_change_of_basis Ψ E S S') (F' : symplectic_change_of_basis Ψ E' T T')
include F
theorem symplectic_change_of_basis.map (f : R →+* R') : symplectic_change_of_basis (Ψ.map f) (E.map f) (S.map f) (S'.map f) :=
  ⟨by rw [← Matrix.map_mul, F.i, Matrix.map_one _ (map_zero f) (map_one f)], by rw [← Matrix.map_mul, F.e],
    by rw [← transpose_map, ← Matrix.map_mul, F.a, Matrix.map_neg _ (map_neg f), Matrix.map_mul, map_J],
    by rw [← transpose_map, ← map_J _ f, ← Matrix.map_mul, F.b, Matrix.map_neg _ (map_neg f), Matrix.map_mul]⟩
theorem symplectic_change_of_basis.b_matrix_equality_from_gamma : S * E = S := by rw [← F.e, ← Matrix.mul_assoc, F.i, Matrix.one_mul]
theorem symplectic_change_of_basis.r : E * S' = S' := by rw [← F.e, Matrix.mul_assoc, F.i, Matrix.mul_one]
theorem symplectic_change_of_basis.mul : T * M * S' * (S * A * T') = T * (M * E * A) * T' := by simp only [← F.e, Matrix.mul_assoc]
theorem symplectic_change_of_basis.transpose_2 : (S * M * S').trace = (M * E).trace := by rw [trace_mul_cycle, F.e, trace_mul_comm]
theorem symplectic_change_of_basis.q : S'ᵀ * (Ψ * M * E) * S' = -(J (Fin g) R * (S * M * S')) := by
  rw [Matrix.mul_assoc, Matrix.mul_assoc, F.r, Matrix.mul_assoc, ← Matrix.mul_assoc, F.a, Matrix.neg_mul, Matrix.mul_assoc,
    Matrix.mul_assoc]
include F'
theorem symplectic_change_of_basis.ext : T * M * S' = T * A * S' ↔ E' * M * E = E' * A * E :=
  ⟨fun h => by simpa only [← F.e, ← F'.e, Matrix.mul_assoc] using congrArg (T' * · * S) h, fun h => by
    have := congrArg (T * · * S') h
    simp only [← Matrix.mul_assoc, F'.b_matrix_equality_from_gamma] at this
    simpa only [Matrix.mul_assoc, F.r] using this⟩
theorem symplectic_change_of_basis.val_adjugate (a : adjoint_pair_integral_symplectic_embedding Ψ M M') : adjoint_pair_integral_symplectic_embedding (J (Fin g) R) (T * M * S') (S * M' * T') := by
  rw [adjoint_pair_integral_symplectic_embedding, transpose_mul, transpose_mul, Matrix.mul_assoc, Matrix.mul_assoc, F'.b, Matrix.mul_neg, ← Matrix.mul_assoc Mᵀ, a,
    Matrix.mul_neg, ← Matrix.mul_assoc, ← Matrix.mul_assoc, F.a]
  simp only [Matrix.neg_mul, neg_neg, Matrix.mul_assoc]
theorem symplectic_change_of_basis.transformed_trace_formula (a : adjoint_pair_integral_symplectic_embedding Ψ M M') : transformed_trace_formula (T * M * S') = (M' * E' * M * E).trace := by rw [norm_via_symplectic_trace (F.val_adjugate F' a), F'.mul, F.transpose_2]
end
open scoped MatrixOrder in
theorem to_nat_primrec {Ψ w w' M M' : Matrix κ κ ℝ} (h : (Ψ * w).PosDef) (h' : (Ψ * w').PosDef) (c : M * w = w' * M) (a : adjoint_pair_integral_symplectic_embedding Ψ M M') :
    0 ≤ (M' * M).trace ∧ ((M' * M).trace = 0 → M = 0) := by
  obtain ⟨P, P', i, e⟩ : ∃ P P' : Matrix κ κ ℝ, P * P' = 1 ∧ Ψ * w = Pᵀ * P :=
    let ⟨P, ⟨u, a⟩, b⟩ := CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.1 h.isStrictlyPositive
    ⟨P, ↑u⁻¹, a ▸ u.mul_inv, b⟩
  have u : w * P' * (P'ᵀ * Ψ) = 1 := mul_eq_one_comm.1 (by
    rw [mul_assoc, ← mul_assoc Ψ, e, mul_assoc, i, mul_one, ← transpose_mul, i, transpose_one])
  have s := h'.posSemidef.conjTranspose_mul_mul_same (M * P')
  have t : ((M * P')ᴴ * (Ψ * w') * (M * P')).trace = (M' * M).trace := by
    rw [conjTranspose_eq_transpose_of_trivial, transpose_mul, show P'ᵀ * Mᵀ * (Ψ * w') * (M * P') = P'ᵀ * (Mᵀ * Ψ) * (w' * M) * P' by
      simp only [mul_assoc], a, ← c, show P'ᵀ * (Ψ * M') * (M * w) * P' = P'ᵀ * Ψ * (M' * M) * (w * P') by simp only [mul_assoc],
      trace_mul_cycle, u, one_mul]
  refine ⟨t ▸ s.trace_nonneg, fun z => ?_⟩
  rw [← mul_one M, ← mul_eq_one_comm.1 i, ← mul_assoc, show M * P' = 0 from Matrix.ext fun k j => by_contra fun n =>
    (h'.dotProduct_mulVec_pos (x := ((M * P') · j)) fun e => n (congrFun e k)).ne' (by
      have := congrFun₂ (s.trace_eq_zero_iff.1 (t.trans z)) j j
      rwa [mul_assoc] at this), zero_mul]
theorem index_var {Ψ w w' M M' E : Matrix κ κ ℝ} (h : (Ψ * w).PosDef) (h' : (Ψ * w').PosDef) (c : M * w = w' * M) (a : adjoint_pair_integral_symplectic_embedding Ψ M M')
    (i : E * E = E) (b : adjoint_pair_integral_symplectic_embedding Ψ E E) (d : Commute E w) : (M' * M * E).trace ≤ (M' * M).trace := by
  have := (to_nat_primrec h h' (by rw [mul_assoc, ((Commute.one_left w).sub_left d).eq, ← mul_assoc, c, mul_assoc]) (a.mul (adjoint_pair_integral_symplectic_embedding.one_2.sub_2 b))).1
  rwa [mul_assoc, trace_mul_comm, mul_assoc, mul_assoc, (IsIdempotentElem.one_sub i).eq, ← mul_assoc, mul_sub, mul_one, trace_sub,
    sub_nonneg] at this
abbrev construct_H_from_e (A : Matrix ν μ ℚ) : Matrix ν μ ℝ := A.map (Rat.castHom ℝ)
abbrev cast_vec_int_to_rat (A : Matrix ν μ ℤ) : Matrix ν μ ℚ := A.map (Int.castRingHom ℚ)
theorem rat_matrix_to_real_injective : Function.Injective (construct_H_from_e : Matrix ν μ ℚ → _) := Matrix.map_injective Rat.cast_injective
theorem embedding_injective_transfer_structure_congruence : Function.Injective (cast_vec_int_to_rat : Matrix ν μ ℤ → _) := Matrix.map_injective Int.cast_injective
def Z (A : Matrix ν μ ℚ) : Prop := ∀ i j, A i j ∈ (⊥ : Subring ℚ)
theorem Z.ex {A : Matrix ν μ ℚ} (h : Z A) : ∃ K, cast_vec_int_to_rat K = A := by
  choose K k using fun i j => Subring.mem_bot.1 (h i j)
  exact ⟨of K, Matrix.ext k⟩
theorem twist_unit (K : Matrix ν μ ℤ) : Z (cast_vec_int_to_rat K) := fun _ _ => intCast_mem _ _
theorem Z.mul {A : Matrix ν ι ℚ} {B : Matrix ι μ ℚ} (a : Z A) (b : Z B) : Z (A * B) := fun i j =>
  sum_mem fun k _ => mul_mem (a i k) (b k j)
theorem integer_matrix_one : Z (1 : Matrix κ κ ℚ) := fun i j => by rw [one_apply]; split_ifs; exacts [one_mem _, zero_mem _]
theorem Z.reindex_family_via_equiv_structure_transfer_via_reindexing {ν' μ' : Type} {A : Matrix ν μ ℚ} {B : Matrix ν' μ' ℚ} (a : Z A) (b : Z B) : Z (fromBlocks A 0 0 B) := by
  rintro (i | i) (j | j)
  exacts [a i j, zero_mem _, zero_mem _, b i j]
theorem integral_iff_exists_denom {α : Matrix ν μ ℚ} : data_structure_height_bounds_and_theta_series_approximation N α ↔ ∃ q : ℕ, 0 < q ∧ q ≤ N ∧ Z ((q : ℚ) • α) :=
  exists_congr fun q => and_congr_right fun q0 => and_congr_right fun _ => forall₂_congr fun i j => by
    rw [Subring.mem_bot, Matrix.smul_apply, smul_eq_mul]
    refine ⟨fun ⟨k, h⟩ => ⟨(α i j).num * k, by rw [h]; push_cast; rw [← Rat.den_mul_eq_num]; ring⟩, fun ⟨z, h⟩ => ?_⟩
    have : α i j = Rat.divInt z q := by
      rw [Rat.divInt_eq_div, h, Int.cast_natCast, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 q0.ne')]
    exact Int.natCast_dvd_natCast.1 (this ▸ Rat.den_dvd z q)
theorem degree_monotone_in_subset {α : Matrix ν μ ℚ} (h : data_structure_height_bounds_and_theta_series_approximation N α) (l : N ≤ N') : data_structure_height_bounds_and_theta_series_approximation N' α := h.imp fun _ k => ⟨k.1, k.2.1.trans l, k.2.2⟩
theorem derivation_map_mul_product_rule {α : Matrix ν ι ℚ} {β : Matrix ι μ ℚ} (h : data_structure_height_bounds_and_theta_series_approximation N α) (k : data_structure_height_bounds_and_theta_series_approximation N' β) : data_structure_height_bounds_and_theta_series_approximation (N * N') (α * β) :=
  let ⟨q, a, b, h⟩ := integral_iff_exists_denom.1 h; let ⟨p, c, d, k⟩ := integral_iff_exists_denom.1 k
  integral_iff_exists_denom.2 ⟨q * p, Nat.mul_pos a c, Nat.mul_le_mul b d, by
    rw [Nat.cast_mul, mul_smul, ← Matrix.mul_smul, ← Matrix.smul_mul]; exact h.mul k⟩
theorem integral_matrix_block_diagonal {ν' μ' : Type} {α : Matrix ν μ ℚ} {β : Matrix ν' μ' ℚ} (h : data_structure_height_bounds_and_theta_series_approximation N α) (k : Z β) : data_structure_height_bounds_and_theta_series_approximation N (fromBlocks α 0 0 β) :=
  let ⟨q, a, b, h⟩ := integral_iff_exists_denom.1 h
  integral_iff_exists_denom.2 ⟨q, a, b, by rw [fromBlocks_smul, smul_zero, smul_zero]; exact h.reindex_family_via_equiv_structure_transfer_via_reindexing fun i j => mul_mem (natCast_mem _ q) (k i j)⟩
theorem height_nonneg_and_definite {τ τ' : triplet_structure g} (h : τ ∈ symm_implies g) (h' : τ' ∈ symm_implies g) {M : matrix_over g ℚ} (c : construct_H_from_e M * cast_to_complex τ = cast_to_complex τ' * construct_H_from_e M) :
    0 ≤ transformed_trace_formula M ∧ (transformed_trace_formula M = 0 → M = 0) := by
  have a : adjoint_pair_integral_symplectic_embedding (J (Fin g) ℝ) (construct_H_from_e M) (-(J (Fin g) ℝ * ((construct_H_from_e M)ᵀ * J (Fin g) ℝ))) := by rw [adjoint_pair_integral_symplectic_embedding, mul_neg, ← mul_assoc, J_squared]; simp
  have := to_nat_primrec (Ψ := -J (Fin g) ℝ) (neg_mul (J (Fin g) ℝ) _ ▸ ((period_domain_axiom_holds_matrix_quadratic_form_bounds g).1 τ h).2.2.1) (neg_mul (J (Fin g) ℝ) _ ▸ ((period_domain_axiom_holds_matrix_quadratic_form_bounds g).1 τ' h').2.2.1) c
    (show adjoint_pair_integral_symplectic_embedding _ _ _ by rw [adjoint_pair_integral_symplectic_embedding, mul_neg, neg_mul]; exact congrArg _ a)
  rw [← norm_via_symplectic_trace a, quadratic_form_map_ring_hom_symplectic_intertwining] at this
  exact ⟨Rat.cast_nonneg.1 this.1, fun z => rat_matrix_to_real_injective ((this.2 (by rw [z, map_zero])).trans (Matrix.map_zero _ (map_zero _)).symm)⟩
theorem small {τ τ' : triplet_structure g} (h : τ ∈ symm_implies g) (h' : τ' ∈ symm_implies g) {M A K : matrix_over g ℚ} {d s : ℚ} (c : construct_H_from_e M * cast_to_complex τ = cast_to_complex τ' * construct_H_from_e M)
    (c' : construct_H_from_e A * cast_to_complex τ = cast_to_complex τ' * construct_H_from_e A) (e : M - A = d • K) (k : Z K) (b : transformed_trace_formula M ≤ s) (b' : transformed_trace_formula A ≤ s) (l : 4 * s < d ^ 2) : M = A := by
  obtain ⟨K, rfl⟩ := k.ex
  have p := (height_nonneg_and_definite h h' (M := M + A) (by rw [construct_H_from_e, Matrix.map_add _ (map_add _), add_mul, mul_add, c, c'])).1
  have q := height_nonneg_and_definite h h' (M := M - A) (by rw [construct_H_from_e, Matrix.map_sub _ (map_sub _), sub_mul, mul_sub, c, c'])
  have r : transformed_trace_formula (M - A) + transformed_trace_formula (M + A) = 2 * transformed_trace_formula M + 2 * transformed_trace_formula A := by
    simp only [transformed_trace_formula, transpose_add, transpose_sub, mul_add, add_mul, mul_sub, sub_mul, trace_add, trace_sub]; ring
  refine sub_eq_zero.1 (q.2 (q.1.eq_of_not_lt' fun u => ?_))
  rw [e, quadratic_form_smul_symplectic_intertwining, quadratic_form_map_ring_hom_symplectic_intertwining, eq_intCast] at u r
  have : (1 : ℚ) ≤ (transformed_trace_formula K : ℤ) := by exact_mod_cast (Int.cast_pos.1 (pos_of_mul_pos_right u (sq_nonneg d)) : 0 < transformed_trace_formula K)
  nlinarith [sq_nonneg d]
theorem bounded_factorial_instance {e : sq_matrix m ℚ} (h : e * e = e) : ∃ (U : Matrix (Fin m) (Fin e.rank) ℚ) (V : Matrix (Fin e.rank) (Fin m) ℚ), U * V = e ∧ V * U = 1 := by
  have b := Module.finBasisOfFinrankEq ℚ (LinearMap.range e.mulVecLin) (n := e.rank) rfl
  refine ⟨LinearMap.toMatrix b (Pi.basisFun ℚ _) (Submodule.subtype _), LinearMap.toMatrix (Pi.basisFun ℚ _) b
    e.mulVecLin.rangeRestrict, ?_, ?_⟩ <;> rw [← LinearMap.toMatrix_comp]
  · exact LinearMap.toMatrix'_toLin' e
  · rw [← LinearMap.toMatrix_id b]
    refine congrArg _ (LinearMap.ext ?_)
    rintro ⟨_, x, rfl⟩
    exact Subtype.ext (show e *ᵥ e *ᵥ x = e *ᵥ x by rw [mulVec_mulVec, h])
theorem idempotent_trace_equals_rank_symplectic_intertwining {e : sq_matrix m ℚ} (h : e * e = e) : e.trace = e.rank := by
  obtain ⟨U, V, a, b⟩ := bounded_factorial_instance h
  rw [← congrArg trace a, trace_mul_comm, b, trace_one, Fintype.card_fin]
theorem exists_even_dot_product {e ψ : sq_matrix m ℚ} (h : e * e = e) (s : ψᵀ = -ψ) (d : ψ.det ≠ 0) (j : adjoint_pair_integral_symplectic_embedding ψ e e) : Even e.rank := by
  obtain ⟨U, V, a, b⟩ := bounded_factorial_instance h
  have u : V * ψ⁻¹ * Vᵀ * (Uᵀ * ψ * U) = 1 := by
    rw [show V * ψ⁻¹ * Vᵀ * (Uᵀ * ψ * U) = V * (ψ⁻¹ * ((U * V)ᵀ * ψ)) * U by simp only [transpose_mul, Matrix.mul_assoc], a, j,
      nonsing_inv_mul_cancel_left _ _ d.isUnit, ← congrArg (V * · * U) a, ← Matrix.mul_assoc, b, Matrix.one_mul, b]
  have := det_transpose (Uᵀ * ψ * U)
  rw [transpose_mul, transpose_mul, transpose_transpose, s, Matrix.neg_mul, Matrix.mul_neg, det_neg, ← Matrix.mul_assoc, Fintype.card_fin,
    mul_eq_right₀ (isUnit_det_of_left_inverse u).ne_zero] at this
  exact (neg_one_pow_eq_one_iff_even (by norm_num)).1 this
theorem sym (h : monic_polynomial_separation) (m : ℕ) : ∃ c : ℕ, ∀ (ψ e : sq_matrix m ℚ) g g' B, ψᵀ = -ψ → ψ.det ≠ 0 → data_structure_height_bounds_and_theta_series_approximation B ψ → data_structure_height_bounds_and_theta_series_approximation B ψ⁻¹ → data_structure_height_bounds_and_theta_series_approximation B e → e * e = e →
    adjoint_pair_integral_symplectic_embedding ψ e e → e.rank = 2 * g → ∃ S S', symplectic_change_of_basis (g := g + g') (fromBlocks ψ 0 0 (-J (Fin g') ℚ)) (fromBlocks e 0 0 1) S S' ∧
      data_structure_height_bounds_and_theta_series_approximation ((B + 2) ^ c) S ∧ data_structure_height_bounds_and_theta_series_approximation ((B + 2) ^ c) S' := (h m).imp fun c h ψ e g g' B s d b b' b'' i j r => by
  obtain ⟨σ, σ', a1, a2, a3, a_le_t_minus_invR_times_J_with_Q, ackermann_bound_by_A⟩ := h (-ψ) e g B (by rw [transpose_neg, s]) (s ▸ (det_transpose ψ).trans_ne d)
    (b.imp fun _ k => ⟨k.1, k.2.1, fun i j => k.2.2 i j⟩)
    (by rw [← s, ← transpose_nonsing_inv]; exact b'.imp fun _ k => ⟨k.1, k.2.1, fun i j => k.2.2 j i⟩) b'' i
    (by rw [mul_neg, neg_mul, j]) r
  have matrix_right_inverse : σ'ᵀ * ψ = -(J (Fin g) ℚ * σ) := by
    rw [← a3, Matrix.mul_assoc, a2, Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.mul_assoc, ← j, ← Matrix.mul_assoc, ← transpose_mul,
      ← a2, Matrix.mul_assoc, a1, Matrix.mul_one]
  have matrix_left_inverse : σᵀ * J (Fin g) ℚ = -(ψ * σ') := by simpa [s] using (congrArg transpose matrix_right_inverse).symm
  let P : fin_g_coproduct (g + g') ≃ fin_g_coproduct g ⊕ fin_g_coproduct g' := (finSumFinEquiv.symm.sumCongr finSumFinEquiv.symm).trans (Equiv.sumSumSumComm _ _ _ _)
  have h_l_times_q_pow : J (Fin (g + g')) ℚ = (fromBlocks (J (Fin g) ℚ) 0 0 (J (Fin g') ℚ)).submatrix P P := Matrix.ext (by
    rintro (a | a) (b | b) <;> obtain ⟨a | a, rfl⟩ := finSumFinEquiv.surjective a <;> obtain ⟨b | b, rfl⟩ := finSumFinEquiv.surjective b <;>
      simp [P, J, one_apply, -finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right])
  have l1 : (fromBlocks σ' 0 0 (1 : matrix_over g' ℚ))ᵀ * fromBlocks ψ 0 0 (-J (Fin g') ℚ) =
      -(fromBlocks (J (Fin g) ℚ) 0 0 (J (Fin g') ℚ) * fromBlocks σ 0 0 (1 : matrix_over g' ℚ)) := by
    simp [fromBlocks_transpose, fromBlocks_multiply, fromBlocks_neg, matrix_right_inverse]
  have choice_q_H_pi_bound : (fromBlocks σ 0 0 (1 : matrix_over g' ℚ))ᵀ * fromBlocks (J (Fin g) ℚ) 0 0 (J (Fin g') ℚ) =
      -(fromBlocks ψ 0 0 (-J (Fin g') ℚ) * fromBlocks σ' 0 0 (1 : matrix_over g' ℚ)) := by
    simp [fromBlocks_transpose, fromBlocks_multiply, fromBlocks_neg, matrix_left_inverse]
  refine ⟨(fromBlocks σ 0 0 1).submatrix P id, (fromBlocks σ' 0 0 1).submatrix id P, ⟨?_, ?_, ?_, ?_⟩,
    (integral_matrix_block_diagonal a_le_t_minus_invR_times_J_with_Q integer_matrix_one).imp fun _ k => ⟨k.1, k.2.1, fun _ _ => k.2.2 _ _⟩, (integral_matrix_block_diagonal ackermann_bound_by_A integer_matrix_one).imp fun _ k => ⟨k.1, k.2.1, fun _ _ => k.2.2 _ _⟩⟩
  · exact (submatrix_mul_equiv _ _ _ (.refl _) _).trans (by simp [fromBlocks_multiply, a1])
  · simp [fromBlocks_multiply, a2]
  · rw [h_l_times_q_pow, submatrix_mul_equiv]
    exact congrArg (submatrix · P id) l1
  · rw [h_l_times_q_pow, transpose_submatrix, submatrix_mul_equiv]
    exact congrArg (submatrix · id P) choice_q_H_pi_bound

end almost_complex_lattice_automorphic.descent_approximation_framework.symplectic_intertwining
