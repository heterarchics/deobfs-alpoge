import Proofs.theta_series_modular_space

namespace matrix_quadratic_forms_2

open ring_automorphism_lifting.K vanishing_ideal_cone_geometry Matrix

variable {g h q : ℕ} {I : Type} [Fintype I] [DecidableEq I] (ε : Fin h ≃ Fin g × I) {Ω : I → Matrix (Fin g) (Fin g) ℂ}

def block_diag_submatrix_matrix_quadratic_forms (Ω : I → Matrix (Fin g) (Fin g) ℂ) : Matrix (Fin h) (Fin h) ℂ := (blockDiagonal Ω).submatrix ε ε

def weighted_homogeneous_decomp_weighted_dehomogenization_cone {R : Type} (i : I) (a : (Fin h → R) × (Fin h → R)) : (Fin g → R) × (Fin g → R) :=
  (fun k => a.1 (ε.symm (k, i)), fun k => a.2 (ε.symm (k, i)))

omit [DecidableEq I] in
theorem dot_product_via_invertible_matrix {R : Type} [CommRing R] (x y : Fin h → R) :
    x ⬝ᵥ y = ∑ i, (fun k => x (ε.symm (k, i))) ⬝ᵥ fun k => y (ε.symm (k, i)) := by
  simp only [dotProduct]
  rw [← ε.symm.sum_comp, Fintype.sum_prod_type_right]

theorem diagonal_block_action {R : Type} [CommRing R] (M : I → Matrix (Fin g) (Fin g) R) (x : Fin h → R) (i : I) :
    (fun k => ((blockDiagonal M).submatrix ε ε *ᵥ x) (ε.symm (k, i))) = M i *ᵥ fun k => x (ε.symm (k, i)) := by
  funext k
  simp only [mulVec, dotProduct]
  rw [← ε.symm.sum_comp, Fintype.sum_prod_type]
  simp [blockDiagonal_apply]

omit [Fintype I] [DecidableEq I] in
theorem slice_surjective {R : Type} (x : I → (Fin g → R) × (Fin g → R)) : ∃ a, ∀ i, weighted_homogeneous_decomp_weighted_dehomogenization_cone ε i a = x i :=
  ⟨(fun j => (x (ε j).2).1 (ε j).1, fun j => (x (ε j).2).2 (ε j).1), fun i => by simp [weighted_homogeneous_decomp_weighted_dehomogenization_cone]⟩

omit [Fintype I] [DecidableEq I] in
theorem membership_iff_slice_membership (a : pair_of_rational_vectors (Fin h)) : a ∈ growth_condition_transcendence_degree_bounds_6 (Fin h) ↔ ∀ i, weighted_homogeneous_decomp_weighted_dehomogenization_cone ε i a ∈ growth_condition_transcendence_degree_bounds_6 (Fin g) := by
  simp only [growth_condition_transcendence_degree_bounds_6, weighted_homogeneous_decomp_weighted_dehomogenization_cone, AddSubgroup.mem_prod, AddSubgroup.mem_pi, Set.mem_univ, forall_const]
  exact ⟨fun H i => ⟨fun k => H.1 _, fun k => H.2 _⟩, fun H =>
    ⟨fun j => by simpa using (H (ε j).2).1 (ε j).1, fun j => by simpa using (H (ε j).2).2 (ε j).1⟩⟩

theorem block_diag_preserves_property_matrix_quadratic_forms_2 (sym_implies : ∀ i, symmetric_positive_definite_imaginary (Ω i)) : symmetric_positive_definite_imaginary (block_diag_submatrix_matrix_quadratic_forms ε Ω) := by
  have hs : (block_diag_submatrix_matrix_quadratic_forms ε Ω).IsSymm := by
    refine IsSymm.submatrix ?_ ε
    rw [IsSymm, blockDiagonal_transpose]
    exact congrArg _ (funext fun i => (sym_implies i).1)
  refine ⟨hs, PosDef.of_dotProduct_mulVec_pos (IsHermitian.ext fun j k => by simp [hs.apply j k]) fun x hx => ?_⟩
  have e : (block_diag_submatrix_matrix_quadratic_forms ε Ω).map Complex.im = (blockDiagonal fun i => (Ω i).map Complex.im).submatrix ε ε := by
    rw [block_diag_submatrix_matrix_quadratic_forms, ← submatrix_map, blockDiagonal_map _ _ Complex.zero_im]
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hx
  rw [e, dot_product_via_invertible_matrix ε]
  simp only [diagonal_block_action]
  refine Finset.sum_pos' (fun i _ => (sym_implies i).2.posSemidef.dotProduct_mulVec_nonneg fun k => x (ε.symm (k, i)))
    ⟨(ε j).2, Finset.mem_univ _, (sym_implies _).2.dotProduct_mulVec_pos (x := fun k => x (ε.symm (k, (ε j).2))) fun h0 => hj ?_⟩
  simpa using congrFun h0 (ε j).1

omit [DecidableEq I] in
theorem bilinear_form_decomposition_matrix_quadratic_forms_2 (a b : pair_of_rational_vectors (Fin h)) : cross_term_matrix a b = ∑ i, cross_term_matrix (weighted_homogeneous_decomp_weighted_dehomogenization_cone ε i a) (weighted_homogeneous_decomp_weighted_dehomogenization_cone ε i b) := by
  simp only [cross_term_matrix, dot_product_via_invertible_matrix ε a.1, dot_product_via_invertible_matrix ε a.2, Finset.sum_sub_distrib, weighted_homogeneous_decomp_weighted_dehomogenization_cone]

omit [DecidableEq I] in
theorem sym_decomposition_matrix_quadratic_forms (a b : V (Fin h)) : sym a b = ∑ i, sym (weighted_homogeneous_decomp_weighted_dehomogenization_cone ε i a) (weighted_homogeneous_decomp_weighted_dehomogenization_cone ε i b) := by
  simp only [sym, dot_product_via_invertible_matrix ε a.1, dot_product_via_invertible_matrix ε a.2, Finset.sum_sub_distrib, weighted_homogeneous_decomp_weighted_dehomogenization_cone]

omit [DecidableEq I] in
theorem ex_sum_to_prod (t : I → ℂ) : ex (∑ i, t i) = ∏ i, ex (t i) := by
  simp only [ex, Finset.mul_sum, Complex.exp_sum]

omit [Fintype I] [DecidableEq I] in
theorem exists_quotient_ring_equiv_pi : ∃ Q : pair_of_rational_vectors (Fin h) ⧸ growth_condition_transcendence_degree_bounds_6 (Fin h) ≃+ (I → pair_of_rational_vectors (Fin g) ⧸ growth_condition_transcendence_degree_bounds_6 (Fin g)),
    ∀ (a : pair_of_rational_vectors (Fin h)) i, Q a i = (weighted_homogeneous_decomp_weighted_dehomogenization_cone ε i a : pair_of_rational_vectors (Fin g)) := by
  let φ : pair_of_rational_vectors (Fin h) →+ (I → pair_of_rational_vectors (Fin g) ⧸ growth_condition_transcendence_degree_bounds_6 (Fin g)) :=
    AddMonoidHom.mk' (fun a i => (weighted_homogeneous_decomp_weighted_dehomogenization_cone ε i a : pair_of_rational_vectors (Fin g))) fun a b => rfl
  have hφ : Function.Surjective φ := fun y => by
    obtain ⟨a, ha⟩ := slice_surjective ε fun i => (y i).out
    exact ⟨a, funext fun i => (congrArg _ (ha i)).trans (y i).out_eq⟩
  have hk : growth_condition_transcendence_degree_bounds_6 (Fin h) = φ.ker := AddSubgroup.ext fun a => by
    rw [membership_iff_slice_membership ε, AddMonoidHom.mem_ker, funext_iff]
    exact forall_congr' fun i => (QuotientAddGroup.eq_zero_iff _).symm
  exact ⟨QuotientAddGroup.liftEquiv _ hφ hk, fun a i => rfl⟩

theorem product_form_annihilator {F : I → V (Fin g) → ℂ} (hF : ∀ i, is_periodic_function_matrix_quadratic_forms (Ω i) (growth_condition_transcendence_degree_bounds_6 _) q (F i)) :
    is_periodic_function_matrix_quadratic_forms (block_diag_submatrix_matrix_quadratic_forms ε Ω) (growth_condition_transcendence_degree_bounds_6 _) q fun x => ∏ i, F i (weighted_homogeneous_decomp_weighted_dehomogenization_cone ε i x) := by
  choose f hf e using fun i => (hF i).1
  have hp (a : V (Fin h)) (i : I) :
      (fun k => affine_transform (block_diag_submatrix_matrix_quadratic_forms ε Ω) a (ε.symm (k, i))) = affine_transform (Ω i) (weighted_homogeneous_decomp_weighted_dehomogenization_cone ε i a) :=
    congrArg (· + cast_to_complex (weighted_homogeneous_decomp_weighted_dehomogenization_cone ε i a).2) (diagonal_block_action ε Ω (cast_to_complex a.1) i)
  refine ⟨⟨fun z => ∏ i, f i fun k => z (ε.symm (k, i)), ?_, fun a => ?_⟩, fun l hl => funext fun a => ?_⟩
  · have hd (i : I) : Differentiable ℂ fun z : Fin h → ℂ => f i fun k => z (ε.symm (k, i)) := by
      have := hf i
      fun_prop
    exact fun z => (HasFDerivAt.finsetProd fun i _ => (hd i z).hasFDerivAt).differentiableAt
  · simp only [e, hp, dot_product_via_invertible_matrix ε (cast_to_complex a.1), Finset.mul_sum, ex_sum_to_prod, Finset.prod_mul_distrib]
    rfl
  · simp only [sqrt_eight_lambda_eta, sym_decomposition_matrix_quadratic_forms ε, Complex.ofReal_sum, Finset.mul_sum, ex_sum_to_prod, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => congrFun ((hF i).2 _ ((membership_iff_slice_membership ε l).1 hl i)) (weighted_homogeneous_decomp_weighted_dehomogenization_cone ε i a)

omit [DecidableEq I] in
theorem product_of_nonzero_functions_nonzero_matrix_quadratic_forms {F : I → V (Fin g) → ℂ} (hF : ∀ i, F i ≠ 0) :
    (fun x : V (Fin h) => ∏ i, F i (weighted_homogeneous_decomp_weighted_dehomogenization_cone ε i x)) ≠ 0 := by
  choose x hx using fun i => Function.ne_iff.1 (hF i)
  obtain ⟨a, ha⟩ := slice_surjective ε x
  exact Function.ne_iff.2 ⟨a, Finset.prod_ne_zero_iff.2 fun i _ => by rw [ha]; exact hx i⟩

end matrix_quadratic_forms_2
