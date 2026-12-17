import Proofs.rational_matrix_complexify
set_option autoImplicit false

noncomputable section
namespace theta_series_lie_algebra.G
open Matrix Complex matrix_quadratic_form_bounds
open matrix_quadratic_form_bounds.torus_fourier_theta_series (base_scale_factor L separable_element symplectic_family_condition projective_three_points general_block_matrix ad_cubed_eq_ad operator_trace_invariance block_matrix_type cast_vec_int_to_rat construct_H_from_e map_ofReal_formula lifting_with_ring_hom three_way_index_sum_type zmod_matrix_equiv_iff congruence_iff_mod_reduction lattice_polarization_property equiv_iff_symplectic_conj theta_function_properties_trace_identities_and_valuation_bounds shift_le_out matrix_offdiag_left matrix_offdiag_right wittrig_evaluation_condition_instance)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ} {σ : ℂ ≃+* ℂ} {T T' : triplet_structure (g + r)} {u : ℕ → matrix_over (g + r) ℤ}
variable {g₁ r₁ : ℕ}

def pad_index_with_zeros (r : ℕ) (n : Fin g → ℤ) : Fin (g + r) → ℤ := Fin.addCases n fun _ => 0
theorem l_function_expansion_padded (T : triplet_structure (g + r)) (y : fin_g_coproduct (g + r) → ℚ) : filtration_matroid T y = ∑' n, torus_fourier_theta_series.term T (fun i => (y i : ℂ)) (pad_index_with_zeros r n) := by
  refine tsum_congr fun n => ?_
  have : (fun j => Fin.addCases (fun i => (n i : ℂ)) (fun _ => 0) j + -(y (.inr j) : ℂ)) =
      cast_vec_int_to_rat (pad_index_with_zeros r n) - (fun i => (y i : ℂ)) ∘ .inr := by
    ext j; refine Fin.addCases (fun i => ?_) (fun i => ?_) j <;> simp [pad_index_with_zeros, torus_fourier_theta_series.int_vec_to_complex_entry, sub_eq_add_neg]
  simp only [this, torus_fourier_theta_series.term]
  congr 1
  generalize cast_vec_int_to_rat (pad_index_with_zeros r n) - _ = w
  simp [dotProduct, sub_eq_add_neg, neg_div]
theorem summable_padded_terms (hT : T ∈ extended_siegel_domain g r) (y : fin_g_coproduct (g + r) → ℂ) : Summable fun n => ‖torus_fourier_theta_series.term T y (pad_index_with_zeros r n)‖ := by
  have : ∀ z n, torus_fourier_theta_series.gaussian_term_torus_fourier_theta_series T z (pad_index_with_zeros r n) = torus_fourier_theta_series.gaussian_term_torus_fourier_theta_series (delta_i T) (z ∘ Fin.castAdd r) n := fun z n => by
    simp [torus_fourier_theta_series.gaussian_term_torus_fourier_theta_series, dotProduct, mulVec, Fin.sum_univ_add, pad_index_with_zeros, delta_i, torus_fourier_theta_series.int_vec_to_complex_entry]
  simp only [torus_fourier_theta_series.symmetric_term_decomposition hT.1, norm_mul, this]; exact (torus_fourier_theta_series.theta_series_abs_summable_torus_fourier_theta_series hT.2 _).mul_left _
def unitary_embedding (g₁ r₁ g r : ℕ) : fin_g_coproduct (g₁ + r₁) ⊕ fin_g_coproduct (g + r) ≃ fin_g_coproduct ((g₁ + g) + (r₁ + r)) :=
  (Equiv.sumSumSumComm _ _ _ _).trans ((box_add_rearrangement g₁ r₁ g r).sumCongr (box_add_rearrangement g₁ r₁ g r))
theorem eq_up_add {R : Type} [Zero R] (A : matrix_over (g₁ + r₁) R) (B : matrix_over (g + r) R) (p q) :
    map_finset_sum_matrix A B (unitary_embedding g₁ r₁ g r p) (unitary_embedding g₁ r₁ g r q) = fromBlocks A 0 0 B p q := by
  change fromBlocks A 0 0 B ((unitary_embedding g₁ r₁ g r).symm _) ((unitary_embedding g₁ r₁ g r).symm _) = _
  simp
theorem block_reindex_inl_inl (i) : unitary_embedding g₁ r₁ g r (.inl (.inl i)) = .inl (box_add_rearrangement g₁ r₁ g r (.inl i)) := rfl
theorem block_reindex_inl_inr (i) : unitary_embedding g₁ r₁ g r (.inl (.inr i)) = .inr (box_add_rearrangement g₁ r₁ g r (.inl i)) := rfl
theorem block_reindex_inr_inl (i) : unitary_embedding g₁ r₁ g r (.inr (.inl i)) = .inl (box_add_rearrangement g₁ r₁ g r (.inr i)) := rfl
theorem block_reindex_inr_inr (i) : unitary_embedding g₁ r₁ g r (.inr (.inr i)) = .inr (box_add_rearrangement g₁ r₁ g r (.inr i)) := rfl
theorem l_function_multiplicativity {s : triplet_structure (g₁ + r₁)} (hs : s ∈ extended_siegel_domain g₁ r₁) (hT : T ∈ extended_siegel_domain g r) (y : fin_g_coproduct ((g₁ + g) + (r₁ + r)) → ℚ) :
    filtration_matroid (combine_integrals s T) y = filtration_matroid s (fun i => y (unitary_embedding g₁ r₁ g r (.inl i))) * filtration_matroid T fun i => y (unitary_embedding g₁ r₁ g r (.inr i)) := by
  rw [l_function_expansion_padded, l_function_expansion_padded, l_function_expansion_padded, tsum_mul_tsum_of_summable_norm (summable_padded_terms hs _) (summable_padded_terms hT _),
    ← (Fin.appendEquiv g₁ g).tsum_eq]
  refine tsum_congr fun n => ?_
  have e1 : ∀ i, pad_index_with_zeros (r₁ + r) (Fin.appendEquiv g₁ g n) (box_add_rearrangement g₁ r₁ g r (.inl i)) = pad_index_with_zeros r₁ n.1 i := fun i => by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp [pad_index_with_zeros, box_add_rearrangement]
  have e2 : ∀ i, pad_index_with_zeros (r₁ + r) (Fin.appendEquiv g₁ g n) (box_add_rearrangement g₁ r₁ g r (.inr i)) = pad_index_with_zeros r n.2 i := fun i => by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp [pad_index_with_zeros, box_add_rearrangement]
  simp only [torus_fourier_theta_series.term, ← torus_fourier_theta_series.exp_addition_formula, dotProduct, mulVec, ← (box_add_rearrangement g₁ r₁ g r).sum_comp, Fintype.sum_sum_type, combine_integrals,
    reindex_apply, submatrix_apply, Equiv.symm_apply_apply, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
    fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, zero_add, Pi.sub_apply, torus_fourier_theta_series.int_vec_to_complex_entry,
    Function.comp, e1, e2, block_reindex_inl_inl, block_reindex_inl_inr, block_reindex_inr_inl, block_reindex_inr_inr]
  congr 1; ring
theorem block_diag_congruence_matrix_block_congruence {N : ℕ} {A A' : matrix_over (g₁ + r₁) ℤ} {B B' : matrix_over (g + r) ℤ} (h : approx_mod_integer N A A') (h' : approx_mod_integer N B B') :
    approx_mod_integer N (map_finset_sum_matrix A B) (map_finset_sum_matrix A' B') := fun p q => by
  obtain ⟨p | p, rfl⟩ := (unitary_embedding g₁ r₁ g r).surjective p <;> obtain ⟨q | q, rfl⟩ := (unitary_embedding g₁ r₁ g r).surjective q <;>
    rw [Matrix.sub_apply, eq_up_add, eq_up_add]
  exacts [h p q, by simp, by simp, h' p q]
theorem block_diag_as_submatrix (A : matrix_over (g₁ + r₁) ℤ) (B : matrix_over (g + r) ℤ) :
    map_finset_sum_matrix A B = (fromBlocks A 0 0 B).submatrix (unitary_embedding g₁ r₁ g r).symm (unitary_embedding g₁ r₁ g r).symm := rfl
theorem block_diag_mul_matrix_block_congruence (A A' : matrix_over (g₁ + r₁) ℤ) (B B' : matrix_over (g + r) ℤ) : map_finset_sum_matrix A B * map_finset_sum_matrix A' B' = map_finset_sum_matrix (A * A') (B * B') := by
  rw [block_diag_as_submatrix, block_diag_as_submatrix, block_diag_as_submatrix, submatrix_mul_equiv, fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
theorem block_diag_transpose_matrix_block_congruence (A : matrix_over (g₁ + r₁) ℤ) (B : matrix_over (g + r) ℤ) : (map_finset_sum_matrix A B)ᵀ = map_finset_sum_matrix Aᵀ Bᵀ := by simp [map_finset_sum_matrix, fromBlocks_transpose]
theorem block_diag_all_ones (k : ℤ) : k • J (Fin ((g₁ + g) + (r₁ + r))) ℤ = map_finset_sum_matrix (k • J (Fin (g₁ + r₁)) ℤ) (k • J (Fin (g + r)) ℤ) := by
  ext p q
  obtain ⟨p, rfl⟩ := (unitary_embedding g₁ r₁ g r).surjective p
  obtain ⟨q, rfl⟩ := (unitary_embedding g₁ r₁ g r).surjective q
  rw [eq_up_add]
  rcases p with (p | p) | (p | p) <;> rcases q with (q | q) | (q | q) <;>
    simp [J, block_reindex_inl_inl, block_reindex_inl_inr, block_reindex_inr_inl, block_reindex_inr_inr, one_apply, -zsmul_eq_mul]
theorem modular_transform_preserves_relation (l1 : inverse_sq_list) (card_bound_2 : pair_product_compatibility_axioms) (bound_iterated : germ_valuation_axioms) (m : compatible_isomorphism_structure σ T T' u) {s s' : triplet_structure (g₁ + r₁)} {u₁ : ℕ → matrix_over (g₁ + r₁) ℤ}
    (m₁ : compatible_isomorphism_structure σ s s' u₁) : compatible_isomorphism_structure σ (combine_integrals s T) (combine_integrals s' T') fun N => map_finset_sum_matrix (u₁ N) (u N) := by
  have a := ((card_bound_2 g₁ r₁ g r).1 s T).1.2 ⟨m₁.src, m.src⟩
  have b := ((card_bound_2 g₁ r₁ g r).1 s' T').1.2 ⟨m₁.tgt, m.tgt⟩
  obtain ⟨κ, hκ, V⟩ := m.val
  obtain ⟨κ₁, hκ₁, V₁⟩ := m₁.val
  refine reduced_equiv_implies_equiv l1 bound_iterated a b (sufficient_conditions_for_equiv bound_iterated a b (fun N N' p q => block_diag_congruence_matrix_block_congruence (m₁.galois_equivariant_pair_implies_approx_sequence N N' p q) (m.galois_equivariant_pair_implies_approx_sequence N N' p q)) (fun N j => ?_)
    (fun N hN => ?_) ⟨κ₁ * κ, mul_ne_zero hκ₁ hκ, fun N N' p q y => ?_⟩)
  · have e1 : ∀ j, Sum.inr (Fin.natAdd (g₁ + g) (Fin.castAdd r j)) = unitary_embedding g₁ r₁ g r (.inl (.inr (Fin.natAdd g₁ j))) :=
      fun j => by simp [block_reindex_inl_inr, box_add_rearrangement]
    have e2 : ∀ j, Sum.inr (Fin.natAdd (g₁ + g) (Fin.natAdd r₁ j)) = unitary_embedding g₁ r₁ g r (.inr (.inr (Fin.natAdd g j))) :=
      fun j => by simp [block_reindex_inr_inr, box_add_rearrangement]
    ext x
    obtain ⟨x, rfl⟩ := (unitary_embedding g₁ r₁ g r).surjective x
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · rw [e1, eq_up_add]; rcases x with x | x <;> simp [m₁.row, Pi.single_apply]
    · rw [e2, eq_up_add]; rcases x with x | x <;> simp [m.row, Pi.single_apply]
  · obtain ⟨k, h1, h2⟩ := m.mul N hN
    obtain ⟨k₁, h3, h4⟩ := m₁.mul N hN
    refine ⟨k, h1, ?_⟩
    rw [block_diag_all_ones k, ← one_smul ℤ (J (Fin ((g₁ + g) + (r₁ + r))) ℤ), block_diag_all_ones, one_smul, one_smul, block_diag_transpose_matrix_block_congruence, block_diag_mul_matrix_block_congruence, block_diag_mul_matrix_block_congruence]
    exact block_diag_congruence_matrix_block_congruence (zmod_matrix_equiv_iff.2 ((zmod_matrix_equiv_iff.1 h4).trans (by
      rw [torus_fourier_theta_series.int_matrix_to_zmod_smul, torus_fourier_theta_series.int_matrix_to_zmod_smul, torus_fourier_theta_series.exp_rational_eq_implies_zmod_eq hN (h3.symm.trans h1)]))) h2
  · rw [l_function_multiplicativity m₁.src m.src, l_function_multiplicativity m₁.tgt m.tgt, map_mul, V₁ N N' p q fun i => y (unitary_embedding g₁ r₁ g r (.inl i)),
      V N N' p q fun i => y (unitary_embedding g₁ r₁ g r (.inr i)), mul_mul_mul_comm]
    congr 3 <;> ext i <;>
      simp only [mulVec, dotProduct, ← (unitary_embedding g₁ r₁ g r).sum_comp, eq_up_add, Fintype.sum_sum_type (α₁ := fin_g_coproduct (g₁ + r₁)),
        fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul,
        Finset.sum_const_zero, add_zero, zero_add]
theorem structured_object_existence_with_symplectic (l1 : inverse_sq_list) (choice_q_H_pi_bound : symplectic_action_axiom) (double_poly_map : symplectic_embedding_axioms) (ad_J_is_idempotent_cubed : orbit_decomposition_axioms) (card_bound_2 : pair_product_compatibility_axioms) (bound_iterated : germ_valuation_axioms) : relation_algebraic_properties_prop := by
  refine fun g r => ⟨fun σ T T' u m => ⟨?_, fun σ' T'' u' m' => reduced_equiv_implies_equiv l1 bound_iterated m.src m'.tgt ?_,
    fun _ _ _ _ _ m₁ => modular_transform_preserves_relation l1 card_bound_2 bound_iterated m m₁, fun _ D => matrix_factorization_lift l1 ad_J_is_idempotent_cubed bound_iterated m D⟩,
    fun γ a b _ hT => ring_equiv_pullback_property l1 choice_q_H_pi_bound double_poly_map ad_J_is_idempotent_cubed bound_iterated γ a b hT⟩
  · obtain ⟨W, a, b⟩ := (max_bound_bounded_arithmetic_instances_3_2 bound_iterated m).action_preserves_membership (lattice_polarization_property l1 m.pure.tgt)
    refine ⟨_, reindex_equiv_preservation l1 bound_iterated m.tgt m.src a, fun N hN => equiv_congruence_iff.1 (zmod_matrix_equiv_iff.2 ?_)⟩
    rw [bottom_right_submatrix_mul, bottom_right_submatrix_reindex_inverse, map_mul, (b N hN).1, cancellation_mod_three, submatrix_one_equiv, map_one]
  · simp only [bottom_right_submatrix_mul]
    exact ⟨(max_bound_bounded_arithmetic_instances_3_2 bound_iterated m).am.trans (max_bound_bounded_arithmetic_instances_3_2 bound_iterated m').am, fun N j => (((max_bound_bounded_arithmetic_instances_3_2 bound_iterated m').row N).mul _ j).trans ((max_bound_bounded_arithmetic_instances_3_2 bound_iterated m).row N j)⟩

end theta_series_lie_algebra.G
