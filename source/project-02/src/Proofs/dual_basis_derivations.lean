module
public import Proofs.perturbed_variable_systems
public import Proofs.derivation_extension_kernel
public import Proofs.derivation_independence

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.derivation_height_main.derivation_interpolation_setup.derivation_interpolation_data
open NumberField Height Module MvPolynomial bounded_height_framework.V.algebraic_independence_bounding

variable {g r p : ℕ} {γ K : Type} [Fintype γ] [DecidableEq γ] [Field K] [CharZero K] (X : derivation_interpolation_data r p γ K)

private theorem derivation_sum_linearity {ι : Type} (d : ι → Derivation ℚ K K) (s : Finset ι) (c : ι → K) (x : K) :
    (∑ a ∈ s, c a • d a) x = ∑ a ∈ s, c a * d a x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Derivation.add_apply, ih, Derivation.smul_apply, smul_eq_mul]

private theorem jacobian_criterion_algebraic_independence_perturbed_variable_systems {ι : Type} [Fintype ι] [DecidableEq ι] (y : ι → K)
    (d : ι → Derivation ℚ K K) (h : (Matrix.of fun a i => d a (y i)).det ≠ 0) : AlgebraicIndependent ℚ y := by
  set A := Matrix.of fun a i => d a (y i)
  have hu : IsUnit A.det := isUnit_iff_ne_zero.2 h
  have hd : ∀ c i, (∑ a, A⁻¹ c a • d a) (y i) = if c = i then 1 else 0 := by
    intro c i
    rw [derivation_sum_linearity]
    have h1 := congrFun (congrFun (Matrix.nonsing_inv_mul A hu) c) i
    rw [Matrix.mul_apply, Matrix.one_apply] at h1
    simpa [A] using h1
  set e := Fintype.equivFin ι
  have hw := bounded_height_framework.V.chart_data_matrix_quadratic_forms.algebraic_independent_via_derivations_height_bound_specialization (y ∘ e.symm)
    (fun j => ∑ a, A⁻¹ (e.symm j) a • d a) fun i j => by
      rw [Function.comp_apply, hd]
      by_cases hij : i = j
      · subst hij; simp
      · rw [if_neg fun h => hij (e.symm.injective h).symm, if_neg hij]
  have := hw.comp e e.injective
  convert this using 1
  funext i
  simp

private theorem cauchy_binet_formula_perturbed_variable_systems {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (Q : ι → κ → K) (E : κ → ι → K) :
    (Matrix.of fun t t' => ∑ l, Q t l * E l t').det =
      ∑ φ : ι → κ, (∏ t, Q t (φ t)) * (Matrix.of fun t t' => E (φ t) t').det := by
  calc (Matrix.of fun t t' => ∑ l, Q t l * E l t').det
      = Matrix.detRowAlternating (fun t => ∑ l, Q t l • E l) := by
        show Matrix.detRowAlternating _ = _
        congr 1
        ext t t'
        simp [Finset.sum_apply]
    _ = ∑ φ : ι → κ, Matrix.detRowAlternating (fun t => Q t (φ t) • E (φ t)) :=
        Matrix.detRowAlternating.toMultilinearMap.map_sum _
    _ = _ := by
        refine Finset.sum_congr rfl fun φ _ => ?_
        rw [show Matrix.detRowAlternating (fun t => Q t (φ t) • E (φ t)) =
          Matrix.detRowAlternating.toMultilinearMap (fun t => Q t (φ t) • E (φ t)) from rfl,
          MultilinearMap.map_smul_univ, smul_eq_mul]
        rfl

private theorem elements_are_algebraic (hX : X.valid_induction_hypothesis g) (i : γ ⊕ Fin (r + 1)) :
    IsAlgebraic (Algebra.adjoin ℚ (Set.range X.v)) (X.W i) := by
  obtain ⟨H, hH, -, h_alg_indep_apply⟩ := hX.size i
  have hn : ¬AlgebraicIndependent ℚ fun o : Option (X.U ⊕ X.T) => o.elim (X.W i) X.v := by
    intro h
    refine hH (MvPolynomial.map_injective _ (algebraMap ℤ ℚ).injective_int ?_)
    rw [map_zero]
    refine algebraicIndependent_iff.1 h _ ?_
    rw [MvPolynomial.aeval_map_algebraMap]
    exact h_alg_indep_apply
  rw [hX.indep.option_iff_transcendental] at hn
  by_contra h
  exact hn h

private theorem is_transcendence_basis_perturbed_variable_systems (hX : X.valid_induction_hypothesis g) : IsTranscendenceBasis ℚ X.v := by
  refine hX.indep.isTranscendenceBasis_iff_isAlgebraic.2 ?_
  rw [← IntermediateField.isAlgebraic_adjoin_iff_top]
  set L := IntermediateField.adjoin ℚ (Set.range X.v)
  have hgen : IntermediateField.adjoin L (Set.range X.W) = ⊤ := by
    refine eq_top_iff.2 fun z _ => ?_
    have hle : gen X.W ≤ (IntermediateField.adjoin L (Set.range X.W)).restrictScalars ℚ :=
      IntermediateField.adjoin_le_iff.2 fun x hx => IntermediateField.subset_adjoin L _ hx
    rw [hX.adjoin_eq_gen_when_ranges_equal] at hle
    exact hle IntermediateField.mem_top
  have hA := IntermediateField.isAlgebraic_adjoin (K := L) (S := Set.range X.W) (by
    rintro _ ⟨i, rfl⟩
    exact (IntermediateField.isAlgebraic_adjoin_iff.2 (X.elements_are_algebraic hX i)).isIntegral)
  rw [hgen] at hA
  exact ⟨fun z => (hA.isAlgebraic ⟨z, trivial⟩).algHom (⊤ : IntermediateField L K).val⟩

private theorem derivation_on_basis_elements (hX : X.valid_induction_hypothesis g) (t : X.T) (a : X.U ⊕ X.T) :
    X.D t (X.v a) = if Sum.inr t = a then 1 else 0 := by
  cases a with
  | inl j => simp [v, (hX.dual t).1 j]
  | inr t' =>
    have h := (hX.dual t).2 t'
    simp only [next_w] at h
    simp [v, h]

theorem dual_basis_exists_for_transcendence_basis (hX : X.valid_induction_hypothesis g) : ∃ shift_deriv : Basis (X.U ⊕ X.T) K (Derivation ℚ K K), X.dual_basis_prop shift_deriv := by
  classical
  have hT := X.is_transcendence_basis_perturbed_variable_systems hX
  obtain ⟨b, hb⟩ := derivation_extension_and_kernel_structure.dual_basis_existence_and_ratio (E := ℚ) (C := K) (K := K) hT
  refine ⟨b, fun j a => ?_, fun t => ?_⟩
  · rw [hb]
    by_cases h : a = .inl j
    · subst h; rw [if_pos rfl, if_pos rfl]
    · rw [if_neg (Ne.symm h), if_neg h]
  · have house_zero_eq_zero_house_function_and_theta_polynomials : X.D t - b (.inr t) = 0 := by
      ext x
      rw [Derivation.zero_apply]
      refine derivation_extension_and_kernel_structure.derivation_vanishes_on_adjoin_algebraic_derivation_extension_and_kernel_structure (E := ℚ) (C := K) (K := K) _ ?_
        (hT.isAlgebraic_field.isAlgebraic x)
      rintro _ ⟨a, rfl⟩
      rw [Derivation.sub_apply, hb, X.derivation_on_basis_elements hX]
      split_ifs <;> simp_all
    exact (sub_eq_zero.1 house_zero_eq_zero_house_function_and_theta_polynomials).symm

private theorem dual_basis_orthogonality (hX : X.valid_induction_hypothesis g) {shift_deriv : Basis (X.U ⊕ X.T) K (Derivation ℚ K K)} (homogeneous_poly_deriv_at_zero : X.dual_basis_prop shift_deriv)
    (c a : X.U ⊕ X.T) : shift_deriv c (X.v a) = if a = c then 1 else 0 := by
  cases c with
  | inl j =>
    have h := homogeneous_poly_deriv_at_zero.1 j a
    split_ifs at h ⊢ <;> simp_all
  | inr t =>
    rw [homogeneous_poly_deriv_at_zero.2 t, X.derivation_on_basis_elements hX]
    split_ifs <;> simp_all

private theorem wronskian_determinant_formula_perturbed_variable_systems (hX : X.valid_induction_hypothesis g) {shift_deriv : Basis (X.U ⊕ X.T) K (Derivation ℚ K K)}
    (homogeneous_poly_deriv_at_zero : X.dual_basis_prop shift_deriv) (b : Fin (r + 1)) (ε : Fin (r + 1) → Bool) (φ : X.T → Fin (r + 1)) :
    bounded_height_framework.V.wronskian_determinant_diophantine_approximation_framework_2_2 (fun a => shift_deriv a) (X.build_frame b ε φ) * ∏ j : X.U, X.W (.inl j) =
      (Matrix.of fun t t' : X.T => X.D t' (X.var_inr b ε (φ t)) / X.var_inr b ε (φ t)).det := by
  have hW : ∀ j : X.U, X.W (.inl j) ≠ 0 := fun j => hX.indep.ne_zero (.inl j)
  unfold bounded_height_framework.V.wronskian_determinant_diophantine_approximation_framework_2_2
  set M := Matrix.of fun a i => shift_deriv a (X.build_frame b ε φ i) / X.build_frame b ε φ i
  have h21 : M.toBlocks₂₁ = 0 := by
    ext t j
    simp [M, Matrix.toBlocks₂₁, build_frame, homogeneous_poly_deriv_at_zero.2 t, (hX.dual t).1 j]
  have hd_one_one : M.toBlocks₁₁ = Matrix.diagonal fun j : X.U => (X.W (.inl j))⁻¹ := by
    ext j j'
    have h := X.dual_basis_orthogonality hX homogeneous_poly_deriv_at_zero (.inl j) (.inl j')
    change shift_deriv (.inl j) (X.W (.inl j')) = _ at h
    simp only [M, Matrix.toBlocks₁₁, Matrix.of_apply, build_frame, Sum.elim_inl, Matrix.diagonal_apply, h]
    by_cases hj : j = j'
    · subst hj; simp
    · simp [hj, Ne.symm hj]
  have blocks_eq : M.toBlocks₂₂ =
      Matrix.transpose (Matrix.of fun t t' : X.T => X.D t' (X.var_inr b ε (φ t)) / X.var_inr b ε (φ t)) := by
    ext t t'
    simp [M, Matrix.toBlocks₂₂, build_frame, homogeneous_poly_deriv_at_zero.2 t]
  rw [← Matrix.fromBlocks_toBlocks M, h21, Matrix.det_fromBlocks_zero₂₁, hd_one_one, blocks_eq, Matrix.det_diagonal,
    Matrix.det_transpose, mul_comm, ← mul_assoc, ← Finset.prod_mul_distrib]
  simp [fun j => mul_inv_cancel₀ (hW j)]

private theorem coefficient_expansion_formula_perturbed_variable_systems (hX : X.valid_induction_hypothesis g) (b : Fin (r + 1)) (hb : X.next_w b ≠ 0) (ε : Fin (r + 1) → Bool)
    (i : Fin p) (t' : X.T) :
    X.v_aux i t' = ∑ l, (X.coeff b i l * X.masked_perturbed_ratio_flat_main_constructions b ε l) * (X.D t' (X.var_inr b ε l) / X.var_inr b ε l) := by
  rw [((hX.local_deriv_bound b hb).2 i t'), witt_derivation_formula]
  refine Finset.sum_congr rfl fun l _ => ?_
  have hr : X.next_w l / X.next_w b = X.ratio_def b l := rfl
  have h_analytic_5 : X.D t' (X.var_inr b ε l) = X.D t' (X.ratio_def b l) := by
    unfold var_inr
    split_ifs
    · rw [map_add, Derivation.map_one_eq_zero, zero_add]
    · rfl
  rw [hr, show aeval (Sum.elim (fun j => X.W (.inl j)) fun j => X.next_w j / X.next_w b) (X.q i b l) = X.coeff b i l from rfl]
  by_cases hl : l ∈ X.Λ b
  · have tuple_product_eq : X.var_inr b ε l = X.ratio_def b l := by simp [var_inr, hl]
    simp only [masked_perturbed_ratio_flat_main_constructions, if_pos hl, tuple_product_eq, mul_one]
  · simp only [masked_perturbed_ratio_flat_main_constructions, if_neg hl]
    rcases eq_or_ne (X.var_inr b ε l) 0 with h0 | h0
    · have : X.D t' (X.ratio_def b l) = 0 := by rw [← h_analytic_5, h0, map_zero]
      rw [this, h0]; simp
    · rw [mul_assoc, mul_div_cancel₀ _ h0, h_analytic_5]

theorem function_f_expansion (hX : X.valid_induction_hypothesis g) {shift_deriv : Basis (X.U ⊕ X.T) K (Derivation ℚ K K)} (homogeneous_poly_deriv_at_zero : X.dual_basis_prop shift_deriv)
    (b : Fin (r + 1)) (hb : X.next_w b ≠ 0) (ε : Fin (r + 1) → Bool) (s : Option X.T) :
    X.f s = ∑ φ : X.T → Fin (r + 1), (∏ t, X.coeff b (X.J s t) (φ t) * X.masked_perturbed_ratio_flat_main_constructions b ε (φ t)) *
      (∏ j : X.U, X.W (.inl j)) * bounded_height_framework.V.wronskian_determinant_diophantine_approximation_framework_2_2 (fun a => shift_deriv a) (X.build_frame b ε φ) := by
  have hf : X.f s = (Matrix.of fun t t' : X.T => ∑ l, (X.coeff b (X.J s t) l * X.masked_perturbed_ratio_flat_main_constructions b ε l) *
      (X.D t' (X.var_inr b ε l) / X.var_inr b ε l)).det := by
    simp only [f, X.coefficient_expansion_formula_perturbed_variable_systems hX b hb ε]
  rw [hf, cauchy_binet_formula_perturbed_variable_systems (fun t l => X.coeff b (X.J s t) l * X.masked_perturbed_ratio_flat_main_constructions b ε l)
    (fun l (t' : X.T) => X.D t' (X.var_inr b ε l) / X.var_inr b ε l)]
  refine Finset.sum_congr rfl fun φ _ => ?_
  rw [mul_assoc, mul_comm (∏ j : X.U, X.W (.inl j)), X.wronskian_determinant_formula_perturbed_variable_systems hX homogeneous_poly_deriv_at_zero b ε φ]

theorem evaluation_equals_wronskian (hX : X.valid_induction_hypothesis g) (shift_deriv : Basis (X.U ⊕ X.T) K (Derivation ℚ K K)) (b : Fin (r + 1))
    (ε : Fin (r + 1) → Bool) (φ : X.T → Fin (r + 1)) :
    (X.prod_mk_2 hX shift_deriv).determinant_ratio (X.pair_append_scaled hX shift_deriv b ε φ) = bounded_height_framework.V.wronskian_determinant_diophantine_approximation_framework_2_2 (fun a => shift_deriv a) (X.build_frame b ε φ) := by
  set e := Fintype.equivFin (X.U ⊕ X.T)
  set M := Matrix.of fun a i => shift_deriv a (X.build_frame b ε φ i) / X.build_frame b ε φ i
  change (Matrix.of fun i j => (shift_deriv.reindex e) j (X.build_frame b ε φ (e.symm i)) / X.build_frame b ε φ (e.symm i)).det = M.det
  refine Eq.trans ?_ ((Matrix.det_submatrix_equiv_self e.symm M.transpose).trans (Matrix.det_transpose M))
  congr 1
  ext i j
  simp [M, Basis.reindex_apply]

private theorem index_value_agreement (hX : X.valid_induction_hypothesis g) (a : X.U ⊕ X.T) : X.pad_with_one (X.index a) = X.v a := by
  have hva : X.W (Sum.map Subtype.val Subtype.val a) = X.v a := by cases a <;> rfl
  have kernel_nonzero : X.v a ≠ 0 := hX.indep.ne_zero a
  simp [pad_with_one, index, schanuel_main_existence_2.cons_one_nonzero_or_one, schanuel_main_existence_2.nonzero_or_one_schanuel_main_existence, hva, kernel_nonzero]

theorem derivation_from_matrix_inverse (hX : X.valid_induction_hypothesis g) {shift_deriv : Basis (X.U ⊕ X.T) K (Derivation ℚ K K)} (homogeneous_poly_deriv_at_zero : X.dual_basis_prop shift_deriv) :
    constructible_set_conclusion_bundle.pair_orthogonality_condition (X.prod_mk_2 hX shift_deriv) (X.index_map_x hX shift_deriv) := by
  set e := Fintype.equivFin (X.U ⊕ X.T)
  have key : ∀ i j : Fin (Fintype.card (X.U ⊕ X.T)),
      (shift_deriv.reindex e) j (X.pad_with_one (X.index (e.symm i))) = if i = j then 1 else 0 := by
    intro i j
    rw [Basis.reindex_apply, X.index_value_agreement hX, X.dual_basis_orthogonality hX homogeneous_poly_deriv_at_zero]
    by_cases hij : i = j
    · subst hij; simp
    · rw [if_neg fun h => hij (e.symm.injective h), if_neg hij]
  exact key

theorem algebraic_independence_via_sum_elim (hX : X.valid_induction_hypothesis g) :
    AlgebraicIndependent ℚ (Sum.elim (fun j : X.U => X.W (.inl j)) fun s : X.T => X.f (some s) / X.f none) := by
  obtain ⟨shift_deriv, homogeneous_poly_deriv_at_zero⟩ := X.dual_basis_exists_for_transcendence_basis hX
  refine jacobian_criterion_algebraic_independence_perturbed_variable_systems _ (fun a => shift_deriv a) ?_
  set N := Matrix.of fun a i => shift_deriv a (Sum.elim (fun j : X.U => X.W (.inl j))
    (fun s : X.T => X.f (some s) / X.f none) i)
  have h21 : N.toBlocks₂₁ = 0 := by
    ext t j
    simp [N, Matrix.toBlocks₂₁, homogeneous_poly_deriv_at_zero.2 t, (hX.dual t).1 j]
  have hd_one_one : N.toBlocks₁₁ = 1 := by
    ext j j'
    have h := X.dual_basis_orthogonality hX homogeneous_poly_deriv_at_zero (.inl j) (.inl j')
    change shift_deriv (.inl j) (X.W (.inl j')) = _ at h
    simp only [N, Matrix.toBlocks₁₁, Matrix.of_apply, Sum.elim_inl, h, Matrix.one_apply]
    by_cases hj : j = j'
    · subst hj; simp
    · simp [hj, Ne.symm hj]
  have blocks_eq : N.toBlocks₂₂ = Matrix.transpose (Matrix.of fun s t : X.T => X.D t (X.f (some s) / X.f none)) := by
    ext t s
    simp [N, Matrix.toBlocks₂₂, homogeneous_poly_deriv_at_zero.2 t]
  rw [← Matrix.fromBlocks_toBlocks N, h21, Matrix.det_fromBlocks_zero₂₁, hd_one_one, blocks_eq, Matrix.det_one, one_mul,
    Matrix.det_transpose]
  exact hX.jacobian

end valuation_height_bounds_3.derivation_height_main.derivation_interpolation_setup.derivation_interpolation_data
