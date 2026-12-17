import Proofs.matrix_congruence_mod_reduction
import Proofs.theta_series_torus
set_option autoImplicit false

namespace complex_torus_lattice.P.block_diag_matrix_ops
open Matrix matrix_quadratic_form_bounds matrix_quadratic_form_bounds.torus_fourier_theta_series Sum
section
variable {ι κ μ ι' κ' μ' ι'' type_var μ'' R R' : Type} [CommRing R] [CommRing R'] (e : ι ⊕ κ ≃ μ) (e' : ι' ⊕ κ' ≃ μ') (e'' : ι'' ⊕ type_var ≃ μ'')
  (A A' : Matrix ι ι' R) (B B' : Matrix κ κ' R)
def trace_ball : Matrix μ μ' R := (fromBlocks A 0 0 B).submatrix e.symm e'.symm
theorem blockDiag_map_block_diag_matrix_ops {f : R → R'} (h : f 0 = 0) : (trace_ball e e' A B).map f = trace_ball e e' (A.map f) (B.map f) := by
  rw [trace_ball, ← submatrix_map, fromBlocks_map, Matrix.map_zero _ h, Matrix.map_zero _ h, trace_ball]
theorem blockDiag_transpose_block_diag_matrix_ops : (trace_ball e e' A B)ᵀ = trace_ball e' e Aᵀ Bᵀ := by rw [trace_ball, transpose_submatrix, fromBlocks_transpose]; rfl
theorem blockDiag_add_x : trace_ball e e' A B + trace_ball e e' A' B' = trace_ball e e' (A + A') (B + B') :=
  congrArg (submatrix · e.symm e'.symm) ((fromBlocks_add A 0 0 B A' 0 0 B').trans (by rw [add_zero, add_zero]))
theorem blockDiag_smul_x (c : R) : c • trace_ball e e' A B = trace_ball e e' (c • A) (c • B) :=
  congrArg (submatrix · e.symm e'.symm) ((fromBlocks_smul c A 0 0 B).trans (by rw [smul_zero, smul_zero]))
theorem blockDiag_neg_x : -trace_ball e e' A B = trace_ball e e' (-A) (-B) := by simpa using blockDiag_smul_x e e' A B (-1)
theorem blockDiag_zero_x : trace_ball e e' (0 : Matrix ι ι' R) 0 = 0 := by simp [trace_ball]
theorem blockDiag_sub_dvd {N : R} (a : ∀ i j, N ∣ (A - A') i j) (b : ∀ i j, N ∣ (B - B') i j) (i : μ) (j : μ') : N ∣ (trace_ball e e' A B - trace_ball e e' A' B') i j := by
  rw [Matrix.sub_apply, trace_ball, trace_ball, submatrix_apply, submatrix_apply]
  rcases e.symm i with i | i <;> rcases e'.symm j with j | j
  exacts [a i j, by simp, by simp, b i j]
variable [Fintype ι'] [Fintype κ'] [Fintype μ']
theorem blockDiag_mul_block_diag_matrix_ops (C : Matrix ι' ι'' R) (D : Matrix κ' type_var R) : trace_ball e e' A B * trace_ball e' e'' C D = trace_ball e e'' (A * C) (B * D) := by
  simp [trace_ball, fromBlocks_multiply]
theorem bounded_finite_sum (x y : μ' → R) : x ⬝ᵥ y = x ∘ e' ∘ inl ⬝ᵥ y ∘ e' ∘ inl + x ∘ e' ∘ inr ⬝ᵥ y ∘ e' ∘ inr := (e'.sum_comp _).symm.trans (Fintype.sum_sum_type _)
theorem to_int_finsupp (y : μ' → R) : (trace_ball e e' A B *ᵥ y) ∘ e ∘ inl = A *ᵥ y ∘ e' ∘ inl ∧ (trace_ball e e' A B *ᵥ y) ∘ e ∘ inr = B *ᵥ y ∘ e' ∘ inr := by
  constructor <;> funext i <;> simp [trace_ball, submatrix_mulVec_equiv, fromBlocks_mulVec, Function.comp_def]
variable [DecidableEq ι'] [DecidableEq κ'] [DecidableEq μ']
theorem blockDiag_one_x : trace_ball e' e' (1 : Matrix ι' ι' R) 1 = 1 := by simp [trace_ball]
end
variable {g g' G : ℕ} (ε : Fin g ⊕ Fin g' ≃ Fin G) {τ : valuation_ring_structure g} {τ' : valuation_ring_structure g'}
def e_anticommutation : fin_g_coproduct g ⊕ fin_g_coproduct g' ≃ fin_g_coproduct G := (Equiv.sumSumSumComm _ _ _ _).trans (ε.sumCongr ε)
theorem blockDiag_fromBlocks {R : Type} [CommRing R] (a b c d : Matrix (Fin g) (Fin g) R) (a' b' c' d' : Matrix (Fin g') (Fin g') R) :
    trace_ball (e_anticommutation ε) (e_anticommutation ε) (fromBlocks a b c d) (fromBlocks a' b' c' d') = fromBlocks (trace_ball ε ε a a') (trace_ball ε ε b b') (trace_ball ε ε c c') (trace_ball ε ε d d') := by
  ext (i | i) (j | j) <;> obtain ⟨i | i, rfl⟩ := ε.surjective i <;> obtain ⟨j | j, rfl⟩ := ε.surjective j <;> simp [trace_ball, e_anticommutation]
theorem allOnes_blockDiag (R : Type) [CommRing R] : J (Fin G) R = trace_ball (e_anticommutation ε) (e_anticommutation ε) (J (Fin g) R) (J (Fin g') R) := by
  rw [J, J, J, blockDiag_fromBlocks, ← blockDiag_neg_x, blockDiag_one_x, blockDiag_zero_x]
variable (h : τ ∈ symm_implies g) (h' : τ' ∈ symm_implies g')
include h h'
theorem sign_of_bool : trace_ball ε ε τ τ' ∈ symm_implies G := by
  refine ⟨(blockDiag_transpose_block_diag_matrix_ops _ _ _ _).trans (by rw [h.1, h'.1]), ?_⟩
  rw [blockDiag_map_block_diag_matrix_ops _ _ _ _ Complex.zero_im]
  refine .of_dotProduct_mulVec_pos ((blockDiag_transpose_block_diag_matrix_ops _ _ _ _).trans (congrArg₂ _ h.2.1 h'.2.1)) fun x n => ?_
  rw [bounded_finite_sum ε, (to_int_finsupp _ _ _ _ _).1, (to_int_finsupp _ _ _ _ _).2]
  by_cases z : x ∘ ε ∘ inl = 0
  · exact add_pos_of_nonneg_of_pos (h.2.posSemidef.dotProduct_mulVec_nonneg _) (h'.2.dotProduct_mulVec_pos fun z' =>
      n (funext (ε.surjective.forall.2 (Sum.rec (congrFun z) (congrFun z')))))
  · exact add_pos_of_pos_of_nonneg (h.2.dotProduct_mulVec_pos z) (h'.2.posSemidef.dotProduct_mulVec_nonneg _)
theorem blockDiag_sign : cast_to_complex (trace_ball ε ε τ τ') = trace_ball (e_anticommutation ε) (e_anticommutation ε) (cast_to_complex τ) (cast_to_complex τ') := by
  have : (trace_ball ε ε (τ.map Complex.im) (τ'.map Complex.im))⁻¹ = trace_ball ε ε _ _ := inv_eq_right_inv (by
    rw [blockDiag_mul_block_diag_matrix_ops, mul_nonsing_inv _ h.2.det_pos.ne'.isUnit, mul_nonsing_inv _ h'.2.det_pos.ne'.isUnit, blockDiag_one_x])
  simp only [cast_to_complex, blockDiag_fromBlocks, blockDiag_map_block_diag_matrix_ops _ _ _ _ Complex.zero_im, blockDiag_map_block_diag_matrix_ops _ _ _ _ Complex.zero_re, this, blockDiag_mul_block_diag_matrix_ops, blockDiag_add_x, blockDiag_neg_x]
theorem witt_vector_measure_mul (y : fin_g_coproduct G → ℚ) : coefficient_true_branch (trace_ball ε ε τ τ') y = coefficient_true_branch τ (y ∘ e_anticommutation ε ∘ inl) * coefficient_true_branch τ' (y ∘ e_anticommutation ε ∘ inr) := by
  rw [formula_submodule_weight_bounds, formula_submodule_weight_bounds, formula_submodule_weight_bounds, base_scale_factor, base_scale_factor, base_scale_factor, tsum_mul_tsum_of_summable_norm (term_series_abs_summable h _) (term_series_abs_summable h' _),
    ← ((ε.arrowCongr (.refl ℤ)).symm.trans (.sumArrowEquivProdArrow _ _ _)).tsum_eq]
  refine tsum_congr fun n => Eq.trans (congrArg ex ?_) (ex_additive_law _ _)
  rw [bounded_finite_sum ε, bounded_finite_sum ε (_ - _), bounded_finite_sum ε (_ ∘ inr), (to_int_finsupp _ _ _ _ _).1, (to_int_finsupp _ _ _ _ _).2, add_div, add_div, add_add_add_comm (_ / 2), add_add_add_comm]
  rfl
omit h h'
theorem log_val_sum_bound {σ : ℂ ≃+* ℂ} {u : ℕ → real_matrix g ℤ} {u' : ℕ → real_matrix g' ℤ} (m : is_Galois_equivariant_pair σ τ τ u) (m' : is_Galois_equivariant_pair σ τ' τ' u') :
    is_Galois_equivariant_pair σ (trace_ball ε ε τ τ') (trace_ball ε ε τ τ') fun N => trace_ball (e_anticommutation ε) (e_anticommutation ε) (u N) (u' N) := by
  obtain ⟨⟨c, c0, v⟩, c', h_obtained_3, v'⟩ := And.intro m.val m'.val
  refine ⟨sign_of_bool ε m.src m'.src, sign_of_bool ε m.src m'.src, fun N N' a b => blockDiag_sub_dvd _ _ _ _ _ _ (m.zmod_cast_compatibility N N' a b) (m'.zmod_cast_compatibility N N' a b), fun N a => (m.mul N a).imp fun k p => ⟨p.1, ?_⟩,
    c * c', mul_ne_zero c0 h_obtained_3, fun N N' a b y => ?_⟩
  · obtain ⟨k', q, r⟩ := m'.mul N a
    rw [allOnes_blockDiag ε, blockDiag_transpose_block_diag_matrix_ops, blockDiag_mul_block_diag_matrix_ops, blockDiag_mul_block_diag_matrix_ops, blockDiag_smul_x]
    refine blockDiag_sub_dvd _ _ _ _ _ _ p.2 fun i j => ?_
    simpa only [sub_mul, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, sub_add_sub_cancel] using dvd_add (r i j) (((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (exp_rational_eq_implies_zmod_eq a (p.1.symm.trans q))).mul_right (J (Fin g') ℤ i j))
  · rw [witt_vector_measure_mul ε m.src m'.src, witt_vector_measure_mul ε m.src m'.src, map_mul, mul_mul_mul_comm]
    exact congrArg₂ _ ((v N N' a b (y ∘ e_anticommutation ε ∘ inl)).trans (by rw [← (to_int_finsupp (e_anticommutation ε) _ _ (u' N') y).1]; rfl)) ((v' N N' a b (y ∘ e_anticommutation ε ∘ inr)).trans (by rw [← (to_int_finsupp (e_anticommutation ε) _ (u N') _ y).2]; rfl))
end complex_torus_lattice.P.block_diag_matrix_ops
