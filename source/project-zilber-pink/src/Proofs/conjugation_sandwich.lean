import Proofs.symplectic_block_matrix_3

set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra.block_matrix_decomposition_2.T
open Matrix Complex matrix_quadratic_form_bounds
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {G g r : ℕ}

theorem toC_mul_real_matrices (A B : matrix_over G ℚ) : toC (A * B) = toC A * toC B := Matrix.map_mul (f := Rat.castHom ℂ)
theorem complexification_preserves_one : toC (1 : matrix_over G ℚ) = 1 := Matrix.map_one _ Rat.cast_zero Rat.cast_one
theorem int_to_rat_mul (A B : matrix_over G ℤ) : omega_is_good (A * B) = omega_is_good A * omega_is_good B := Matrix.map_mul (f := Int.castRingHom ℚ)
theorem ring_hom_one_matrix_quadratic_form_bounds_2 : omega_is_good (1 : matrix_over G ℤ) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
theorem gl_rep_one (T : triplet_structure G) : mobius_transform_matrix_quadratic_form_bounds 1 T = T := by
  rw [mobius_transform_matrix_quadratic_form_bounds, show (1 : matrix_over G ℚ).map (Rat.cast : ℚ → ℂ) = fromBlocks 1 0 0 1 from complexification_preserves_one.trans fromBlocks_one.symm,
    toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂]
  simp
theorem conjugate_sandwich_eq_id {M : Type} [Monoid M] {a b : M} (h : b * a = 1) (A : M) : b * (a * A * b) * a = A := by
  rw [← mul_assoc, ← mul_assoc, h, one_mul, mul_assoc, h, mul_one]
theorem sandwich_mul_distrib {M : Type} [Monoid M] {a b : M} (h : b * a = 1) (A B : M) : a * A * b * (a * B * b) = a * (A * B) * b := by
  rw [mul_assoc (a * A), ← mul_assoc b, ← mul_assoc b, h, one_mul, ← mul_assoc, mul_assoc a]

theorem sandwich_mem_span {K : Type} [Field K] {s : Set (matrix_over G K)} {U : Submodule K (matrix_over G K)} (a b : matrix_over G K)
    (h : ∀ A ∈ s, a * A * b ∈ U) {X : matrix_over G K} (hX : X ∈ Submodule.span K s) : a * X * b ∈ U :=
  (Submodule.span_le (p := U.comap (LinearMap.mulLeftRight K (a, b)))).2 h hX

theorem complexify_sandwich_lie {𝔩 coset_elem : Lie G} {a b : matrix_over G ℚ} (h : ∀ A ∈ 𝔩, a * A * b ∈ coset_elem) {X : matrix_over G ℂ} (hX : X ∈ cons_bit 𝔩) :
    toC a * X * toC b ∈ cons_bit coset_elem := sandwich_mem_span _ _ (by
  rintro _ ⟨A, hA, rfl⟩
  exact Submodule.subset_span ⟨_, h A hA, by rw [toC_mul_real_matrices, toC_mul_real_matrices]⟩) hX

theorem invertible_implies_two_sided_inv {α : matrix_over (g + r) ℚ} (h : stabilizes_low_vectors α) : stabilizes_low_vectors α⁻¹ ∧ α * α⁻¹ = 1 ∧ α⁻¹ * α = 1 := by
  have h1 := SymplecticGroup.symplectic_det h.1
  refine ⟨⟨?_, fun j => ?_⟩, mul_nonsing_inv _ h1, nonsing_inv_mul _ h1⟩
  · exact SymplecticGroup.coe_inv' (⟨α, h.1⟩ : symplecticGroup (Fin (g + r)) ℚ) ▸ Subtype.property _
  · conv_lhs => rw [← h.2 j, mulVec_mulVec, nonsing_inv_mul _ h1, one_mulVec]

theorem conjugate_preserves_rationality {α A : matrix_over (g + r) ℚ} (h : stabilizes_low_vectors α) (hA : is_block_upper_triangular A) : is_block_upper_triangular (α * A * α⁻¹) := by
  obtain ⟨h1, h2, -⟩ := invertible_implies_two_sided_inv h
  obtain ⟨h3, c, h4⟩ := hA
  refine ⟨?_, c, fun j => by rw [← mulVec_mulVec, ← mulVec_mulVec, h1.2, h4, mulVec_smul, h.2]⟩
  have h5 := SymplecticGroup.mem_iff'.1 h.1
  have reduction_coordinate_height_dichotomy : αᵀ * J (Fin (g + r)) ℚ = J (Fin (g + r)) ℚ * α⁻¹ := by
    conv_rhs => rw [← h5, mul_assoc, h2, mul_one]
  have h7 : J (Fin (g + r)) ℚ * α = α⁻¹ᵀ * J (Fin (g + r)) ℚ := by
    conv_rhs => rw [← h5, mul_assoc, ← mul_assoc, ← transpose_mul, h2, transpose_one, one_mul]
  have z_sub_x_ne_zero := congrArg (fun X => α⁻¹ᵀ * X * α⁻¹) h3
  simp only [mul_add, add_mul, mul_zero, zero_mul] at z_sub_x_ne_zero
  rw [anti_commutes_with_J, transpose_mul, transpose_mul, mul_assoc, mul_assoc, reduction_coordinate_height_dichotomy, ← mul_assoc (J _ _), ← mul_assoc (J _ _), h7, ← z_sub_x_ne_zero]
  simp only [mul_assoc]

theorem lift_factorization_existence {A : matrix_over G ℂ} (h : A.det ≠ 0) (B : Matrix (fin_g_coproduct G) (Fin G) ℂ) : A⁻¹ * (A * B) = B ∧ A * (A⁻¹ * B) = B := by
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, nonsing_inv_mul _ h.isUnit, mul_nonsing_inv _ h.isUnit, Matrix.one_mul]
  exact ⟨rfl, rfl⟩

theorem equiv_intertwiner_factorization {T T' : triplet_structure (g + r)} (h : (lifted_char_poly_eval T).det ≠ 0) (h' : (lifted_char_poly_eval T').det ≠ 0) {a : matrix_over (g + r) ℂ}
    (H : to_onnf_abbrev T' * a = a * to_onnf_abbrev T) : ∃ Y : triplet_structure (g + r), a * extract_row_from_torus T = extract_row_from_torus T' * Y := by
  have h1 : ∀ T : triplet_structure (g + r), extract_row_from_torus T = lifted_char_poly_eval T * fromRows (1 : triplet_structure (g + r)) (0 : triplet_structure (g + r)) := fun T => by
    rw [lifted_char_poly_eval, fromCols_mul_fromRows, Matrix.mul_one, Matrix.mul_zero, add_zero]
  have h2 : to_onnf_abbrev T * extract_row_from_torus T = I • extract_row_from_torus T := by
    rw [to_onnf_abbrev, h1, Matrix.mul_assoc, (lift_factorization_existence h _).1, Matrix.mul_assoc, ← Matrix.mul_smul]
    congr 1
    ext (i | i) j <;> simp [fromBlocks_mul_fromRows]
  obtain ⟨Y, hY⟩ : ∃ Y : Matrix (fin_g_coproduct (g + r)) (Fin (g + r)) ℂ, a * extract_row_from_torus T = lifted_char_poly_eval T' * Y := ⟨_, (lift_factorization_existence h' _).2.symm⟩
  have h3 : (fromBlocks (I • 1) 0 0 (-I • 1) : matrix_over (g + r) ℂ) * Y = I • Y := by
    have := congrArg (· * extract_row_from_torus T) H
    simp only [Matrix.mul_assoc] at this
    rw [h2, Matrix.mul_smul, hY, to_onnf_abbrev, Matrix.mul_assoc, (lift_factorization_existence h' _).1, Matrix.mul_assoc,
      ← Matrix.mul_smul] at this
    rw [← (lift_factorization_existence h' (I • Y)).1, ← this, (lift_factorization_existence h' _).1]
  refine ⟨Y.toRows₁, ?_⟩
  have h4 : Y.toRows₂ = 0 := by
    rw [← fromRows_toRows Y, fromBlocks_mul_fromRows] at h3
    ext i j
    have := congrFun (congrFun h3 (.inr i)) j
    simpa [neg_eq_iff_add_eq_zero, ← two_mul] using this
  rw [hY, h1, Matrix.mul_assoc, fromRows_mul, Matrix.one_mul, Matrix.zero_mul, ← h4, fromRows_toRows]

theorem dimension_monotone_in_submodule {T T' : triplet_structure (g + r)} (h : (lifted_char_poly_eval T).det ≠ 0) (h' : (lifted_char_poly_eval T').det ≠ 0) {a b : matrix_over (g + r) ℚ} (ad_orthogonality : a * b = 1)
    (H : to_onnf_abbrev T' * toC a = toC a * to_onnf_abbrev T) (H' : to_onnf_abbrev T * toC b = toC b * to_onnf_abbrev T') {𝔩 coset_elem : Lie (g + r)}
    (hl : ∀ A ∈ coset_elem, b * A * a ∈ 𝔩) : product_height coset_elem T' ≤ product_height 𝔩 T := by
  obtain ⟨Y, hY⟩ := equiv_intertwiner_factorization h h' H
  obtain ⟨Y', hY'⟩ := equiv_intertwiner_factorization h' h H'
  obtain ⟨k, hk⟩ : ∃ k : triplet_structure (g + r), tau_matrix T' * toC a = k * tau_matrix T := by
    have h1 : tau_matrix T' * toC a * extract_row_from_torus T = 0 := by
      rw [Matrix.mul_assoc, hY, ← Matrix.mul_assoc, tau_matrix, extract_row_from_torus, fromCols_mul_fromRows]; simp
    generalize tau_matrix T' * toC a = M at h1
    refine ⟨M.toCols₁, ?_⟩
    rw [← fromCols_toCols M, extract_row_from_torus, fromCols_mul_fromRows, Matrix.mul_one] at h1
    rw [tau_matrix, mul_fromCols, Matrix.mul_one, Matrix.mul_neg, ← eq_neg_of_add_eq_zero_right h1, fromCols_toCols]
  refine le_trans (Submodule.finrank_mono (Submodule.span_le.2 ?_))
    (Submodule.finrank_map_le (LinearMap.mulLeftRight ℂ (k, Y')) _)
  rintro _ ⟨A, hA, rfl⟩
  refine ⟨_, Submodule.subset_span ⟨_, hl A hA, rfl⟩, ?_⟩
  show k * (tau_matrix T * toC (b * A * a) * extract_row_from_torus T) * Y' = tau_matrix T' * toC A * extract_row_from_torus T'
  conv_rhs => rw [← conjugate_sandwich_eq_id ad_orthogonality A, toC_mul_real_matrices, toC_mul_real_matrices, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hk, Matrix.mul_assoc _ (toC b), hY']
  simp only [Matrix.mul_assoc]

theorem conjugation_preserves_lattice_membership_conjugation_sandwich_identities (h5 : orbit_stabilizer_axioms) {T T' : triplet_structure (g + r)} (hT : T' ∈ extended_siegel_domain g r) {a b : matrix_over (g + r) ℚ} (ad_orthogonality : a * b = 1)
    (mul_e2_eq_self : b * a = 1) (H : to_onnf_abbrev T = toC b * to_onnf_abbrev T' * toC a) {𝔲 : Sub r} (hu : ∀ A ∈ pair_well_formed g 𝔲, a * A * b = A) :
    ∀ A ∈ combined_lie_algebra 𝔲 T, a * A * b ∈ combined_lie_algebra 𝔲 T' := by
  let 𝔨 : Lie (g + r) :=
    { (combined_lie_algebra 𝔲 T').toSubmodule.comap (LinearMap.mulLeftRight ℚ (a, b)) with
      lie_mem' := fun {A B} (hA : a * A * b ∈ combined_lie_algebra 𝔲 T') (hB : a * B * b ∈ combined_lie_algebra 𝔲 T') => by
        have := (combined_lie_algebra 𝔲 T').lie_mem hA hB
        rw [Ring.lie_def, sandwich_mul_distrib mul_e2_eq_self, sandwich_mul_distrib mul_e2_eq_self, ← sub_mul, ← mul_sub] at this
        exact this }
  refine (sup_le (sInf_le ?_) fun A hA => ?_ : combined_lie_algebra 𝔲 T ≤ 𝔨)
  · show to_onnf_abbrev T ∈ cons_bit 𝔨
    rw [H]
    refine complexify_sandwich_lie (fun A hA => ?_) ((h5 g r).2.2 T' hT).1.2.2
    show a * (b * A * a) * b ∈ combined_lie_algebra 𝔲 T'
    rw [conjugate_sandwich_eq_id ad_orthogonality]
    exact (le_sup_left : minimal_sub_object T' ≤ _) hA
  · show a * A * b ∈ combined_lie_algebra 𝔲 T'
    rw [hu A hA]
    exact (le_sup_right : pair_well_formed g 𝔲 ≤ _) hA

theorem main_result_assembly_conjugation_sandwich_identities (h1 : seminorm_axioms) (h2 : symplectic_embedding_axioms) (h4 : complex_conjugation_axioms) (h5 : orbit_stabilizer_axioms) : symplectic_action_axioms_theta_series_lie_algebra := by
  intro g r α hα
  obtain ⟨hβ, ad_orthogonality, mul_e2_eq_self⟩ := invertible_implies_two_sided_inv hα
  have E0_mul_vanishes : toC α * toC α⁻¹ = 1 := by rw [← toC_mul_real_matrices, ad_orthogonality, complexification_preserves_one]
  have anticommute : toC α⁻¹ * toC α = 1 := by rw [← toC_mul_real_matrices, mul_e2_eq_self, complexification_preserves_one]
  have hg : ∀ T ∈ extended_siegel_domain g r, mobius_transform_matrix_quadratic_form_bounds α T ∈ extended_siegel_domain g r ∧ to_onnf_abbrev (mobius_transform_matrix_quadratic_form_bounds α T) = toC α * to_onnf_abbrev T * toC α⁻¹ := fun T hT =>
    ⟨((h4 g r T hT).2.2.2 α hα).1, by rw [((h4 g r T hT).2.2.2 α hα).2.1, inv_eq_right_inv E0_mul_vanishes]⟩
  obtain ⟨γ, hγ, b, c, -, he⟩ := (((h2 g r).1 ℚ).1 α).1 hα
  have slope_eq_lambda := (((h2 g r).1 ℚ).2.2 γ hγ b c).2.2
  rw [← he] at slope_eq_lambda
  have hu : ∀ 𝔲 : Sub r, ∀ A ∈ pair_well_formed g 𝔲, α * A * α⁻¹ = A := fun 𝔲 A hA => by
    obtain ⟨S, -, rfl⟩ := ((h1 g r).2.2.1 𝔲 A).1 hA
    rw [slope_eq_lambda 0 0 0 S (by simp [anti_commutes_with_J]), mul_assoc, ad_orthogonality, mul_one]
    simp [make_tuple]
  have hu' : ∀ 𝔲 : Sub r, ∀ A ∈ pair_well_formed g 𝔲, α⁻¹ * A * α = A := fun 𝔲 A hA => by
    conv_lhs => rw [← hu 𝔲 A hA, conjugate_sandwich_eq_id mul_e2_eq_self]
  have hp : ∀ A, is_block_upper_triangular A → submatrix_top_left_sum_type (α * A * α⁻¹) = γ * submatrix_top_left_sum_type A * γ⁻¹ := by
    rintro A ⟨a1, t, a2⟩
    obtain ⟨a, v, S, a3, -, rfl⟩ := ((h1 g r).2.1 ℚ A (-t)).1 ⟨a1, by simpa using a2⟩
    rw [slope_eq_lambda _ a v S a3, mul_assoc, ad_orthogonality, mul_one, ((h1 g r).1 ℚ _ 0 0 _ 0 _ 0 _ 0).2.2.1,
      ((h1 g r).1 ℚ _ 0 0 _ 0 _ 0 _ 0).2.2.1]
  have matrix_conjugate : ∀ 𝔩 coset_elem : Lie (g + r), compatible_data α 𝔩 coset_elem ↔ (∀ A ∈ 𝔩, α * A * α⁻¹ ∈ coset_elem) ∧ ∀ A ∈ coset_elem, α⁻¹ * A * α ∈ 𝔩 :=
    fun 𝔩 coset_elem => ⟨fun h => ⟨fun A hA => (h A).1 hA, fun A hA => (h _).2 ((conjugate_sandwich_eq_id ad_orthogonality A).symm ▸ hA)⟩,
      fun h A => ⟨h.1 A, fun hA => conjugate_sandwich_eq_id mul_e2_eq_self A ▸ h.2 _ hA⟩⟩
  refine ⟨hβ, fun 𝔲 => (matrix_conjugate _ _).2 ⟨fun A hA => (hu 𝔲 A hA).symm ▸ hA, fun A hA => (hu' 𝔲 A hA).symm ▸ hA⟩,
    fun 𝔲 T hT => (matrix_conjugate _ _).2 ⟨conjugation_preserves_lattice_membership_conjugation_sandwich_identities h5 (hg T hT).1 ad_orthogonality mul_e2_eq_self (by rw [(hg T hT).2, conjugate_sandwich_eq_id anticommute]) (hu 𝔲),
      conjugation_preserves_lattice_membership_conjugation_sandwich_identities h5 hT mul_e2_eq_self ad_orthogonality (hg T hT).2 (hu' 𝔲)⟩, fun 𝔩 coset_elem hc => ?_⟩
  obtain ⟨c1, c2⟩ := (matrix_conjugate _ _).1 hc
  have par : (∀ A ∈ 𝔩, is_block_upper_triangular A) → ∀ A ∈ coset_elem, is_block_upper_triangular A := fun h A hA => conjugate_sandwich_eq_id ad_orthogonality A ▸ conjugate_preserves_rationality hα (h _ (c2 A hA))
  refine ⟨?_, fun A hA hP => ⟨c1 A hA.1, ?_⟩, fun T hT => ⟨fun h => ⟨(hg T hT).1, par h.2.1, fun A hA => ?_⟩,
    fun h => ⟨(hg T hT).1, par h.2.1, (hg T hT).2 ▸ complexify_sandwich_lie c1 h.2.2⟩, Set.Subset.antisymm ?_ fun T' hT' => ?_, ?_⟩⟩
  · rintro δ rfl N ⟨δ', d1, d2⟩
    obtain ⟨P, hP⟩ := (h2 g r).2.1
    have d3 : fixes_low_vectors δ := fun j => funext fun i => by
      have := congrFun (hα.2 j) i
      simp only [low, mulVec_single_one, col_apply, omega_is_good, map_apply, Pi.single_apply] at this ⊢
      exact_mod_cast this
    have D4_vec_mul_injective : omega_is_good δ⁻¹.1 = (omega_is_good δ.1)⁻¹ := (inv_eq_right_inv (by
      rw [← int_to_rat_mul, ← Submonoid.coe_mul, mul_inv_cancel, Submonoid.coe_one, ring_hom_one_matrix_quadratic_form_bounds_2])).symm
    refine ⟨δ' * δ⁻¹, (hP _).1 (mul_mem ((hP _).2 d1) (inv_mem ((hP _).2 d3))), fun A hA => ?_⟩
    rw [← conjugate_sandwich_eq_id ad_orthogonality A]
    refine sandwich_mem_span _ _ ?_ (d2 (c2 A hA))
    rintro A ⟨a1, B, a2, a3⟩
    refine Submodule.subset_span ⟨c1 A a1, B, a2, ?_⟩
    rw [_root_.mul_inv_rev, inv_inv, Submonoid.coe_mul, Submonoid.coe_mul, int_to_rat_mul, int_to_rat_mul, D4_vec_mul_injective, a3, ← mul_assoc,
      mul_assoc (omega_is_good δ'.1) _ (_ * _), mul_assoc (omega_is_good δ'.1) (_ * _), conjugate_sandwich_eq_id mul_e2_eq_self]
  · rw [hp A (hP A hA.1)]
    refine sandwich_mem_span _ _ ?_ hA.2
    rintro _ ⟨A, hA, B, hB, rfl⟩
    refine Submodule.subset_span ⟨_, c1 A hA, _, c1 B hB, ?_⟩
    rw [sandwich_mul_distrib mul_e2_eq_self, sandwich_mul_distrib mul_e2_eq_self, ← sub_mul, ← mul_sub, hp _ (hP (A * B - B * A) (𝔩.lie_mem hA hB))]
  · have := complexify_sandwich_lie c1 (h.2.2 _ (c2 A hA))
    rwa [mul_sub, sub_mul, ← sandwich_mul_distrib anticommute, ← sandwich_mul_distrib anticommute, ← (hg T hT).2, ← toC_mul_real_matrices, ← toC_mul_real_matrices, conjugate_sandwich_eq_id ad_orthogonality] at this
  · rintro _ ⟨T', hT', rfl⟩
    refine ⟨(hg T' hT'.1).1, ?_⟩
    rw [(hg T' hT'.1).2, (hg T hT).2, ← sub_mul, ← mul_sub]
    exact complexify_sandwich_lie c1 hT'.2
  · obtain ⟨a1, a2, a3⟩ := (h4 g r T' hT'.1).2.2.2 _ hβ
    refine ⟨_, ⟨a1, ?_⟩, by rw [← a3 α hα, ad_orthogonality, gl_rep_one]⟩
    have := complexify_sandwich_lie c2 hT'.2
    rwa [mul_sub, sub_mul, (hg T hT).2, conjugate_sandwich_eq_id anticommute, ← inv_eq_right_inv anticommute, ← a2] at this
  · have a1 := (h4 g r T hT).1
    have a2 := (h4 g r _ (hg T hT).1).1
    have a3 : to_onnf_abbrev (mobius_transform_matrix_quadratic_form_bounds α T) * toC α = toC α * to_onnf_abbrev T := by rw [(hg T hT).2, mul_assoc, anticommute, mul_one]
    have a_le_t_minus_invR_times_J_with_Q : to_onnf_abbrev T * toC α⁻¹ = toC α⁻¹ * to_onnf_abbrev (mobius_transform_matrix_quadratic_form_bounds α T) := by
      rw [(hg T hT).2, ← mul_assoc, ← mul_assoc, anticommute, one_mul]
    exact le_antisymm (dimension_monotone_in_submodule a1 a2 ad_orthogonality a3 a_le_t_minus_invR_times_J_with_Q c2) (dimension_monotone_in_submodule a2 a1 mul_e2_eq_self a_le_t_minus_invR_times_J_with_Q a3 c1)

end theta_series_lie_algebra.block_matrix_decomposition_2.T
