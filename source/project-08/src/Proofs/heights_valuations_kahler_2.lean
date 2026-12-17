module
public import Proofs.height_valuation_lift_bounds

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.heights_valuations_kahler
open NumberField Module Polynomial IntermediateField bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding diophantine_approximation_height_bounds valuation_height_bounds_4.matrix_filtration_data

section Merge

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]

private lemma condition_monotone_in_parameters {t y f : K} {g g' : ℕ} {H H' : ℝ} (h : homogeneous_eval_membership_relation F t y g H f) (hg : g ≤ g') (hH : H ≤ H') :
    homogeneous_eval_membership_relation F t y g' H' f := by
  obtain ⟨A, B, hB, hA, h_l1_norm_height, h_remaining_5, h_m_bound, he⟩ := h
  exact ⟨A, B, hB, ⟨hA.1.trans hg, fun i => (hA.2 i).trans hg⟩, h_l1_norm_height.trans hg,
    fun i j => (h_remaining_5 i j).trans hH, fun j => (h_m_bound j).trans hH, he⟩

private lemma monotone_in_degree_composition (h_l1_norm_height : polynomial_l1_norm_height) {τ τ' L : Type} [CommRing L] {w : τ' → L} (e : τ → τ')
    {g g' : ℕ} {x : L} (h : bounded_rational_expression g (w ∘ e) x) (hg : g ≤ g') : bounded_rational_expression g' w x := by
  obtain ⟨a, b, ha, hb, corollary_Q, he⟩ := h
  have hr := fun (P : MvPolynomial τ ℤ) (hP : main_estimates_and_descent g P) =>
    (h_l1_norm_height τ' τ' g g' (MvPolynomial.rename e P) 0).1 hg ((h_l1_norm_height τ τ' g g' P 0).2.2.2.2.2.2.2.2.2.1 hP e)
  refine ⟨MvPolynomial.rename e a, MvPolynomial.rename e b, hr a ha, hr b hb, ?_, ?_⟩
  · rwa [MvPolynomial.aeval_rename]
  · rwa [MvPolynomial.aeval_rename, MvPolynomial.aeval_rename]

private lemma ht_nonneg_heights_valuations_kahler_3 (x : F) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private lemma nonneg_approximation_height_valuation (P : F[X][X]) : 0 ≤ bounded_level_bound P :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ht_nonneg_heights_valuations_kahler_3 _

end Merge

section Values

variable {L F : Type} [Field L] [Field F] (z : valuation_data_diophantine_approximation_framework_2 L F)

private lemma val_agrees_with_phi_valuation_filtration_derivatives {x : L} (h : x ∈ z.A) : z.val x = z.φ ⟨x, h⟩ := by
  simp [valuation_data_diophantine_approximation_framework_2.val, h]

private lemma nonzero_val_implies_in_A {x : L} (h : z.val x ≠ 0) : x ∈ z.A := by
  by_contra hx
  exact h (by simp [valuation_data_diophantine_approximation_framework_2.val, hx])

private lemma val_mul_on_A_heights_valuations_kahler {x y : L} (hx : x ∈ z.A) (hy : y ∈ z.A) : z.val (x * y) = z.val x * z.val y := by
  rw [val_agrees_with_phi_valuation_filtration_derivatives z hx, val_agrees_with_phi_valuation_filtration_derivatives z hy, val_agrees_with_phi_valuation_filtration_derivatives z (z.A.mul_mem hx hy), ← map_mul]
  rfl

private lemma val_sub_on_A {x y : L} (hx : x ∈ z.A) (hy : y ∈ z.A) : z.val (x - y) = z.val x - z.val y := by
  rw [val_agrees_with_phi_valuation_filtration_derivatives z hx, val_agrees_with_phi_valuation_filtration_derivatives z hy, val_agrees_with_phi_valuation_filtration_derivatives z (z.A.sub_mem hx hy), ← map_sub]
  rfl

private lemma val_mul_nonzero_heights_valuations_kahler {x y : L} (hx : z.val x ≠ 0) (hy : z.val y ≠ 0) : z.val (x * y) ≠ 0 := by
  rw [val_mul_on_A_heights_valuations_kahler z (nonzero_val_implies_in_A z hx) (nonzero_val_implies_in_A z hy)]
  exact mul_ne_zero hx hy

private lemma val_pow_nonzero {x : L} (hx : z.val x ≠ 0) (n : ℕ) : z.val (x ^ n) ≠ 0 := by
  induction n with
  | zero =>
    rw [pow_zero, val_agrees_with_phi_valuation_filtration_derivatives z z.A.one_mem]
    exact fun h => one_ne_zero ((map_one z.φ).symm.trans h)
  | succ n ih => rw [pow_succ]; exact val_mul_nonzero_heights_valuations_kahler z ih hx

private lemma val_inv_nonzero_heights_valuations_kahler (hinv : ∀ a ∈ z.A, z.val a ≠ 0 → a⁻¹ ∈ z.A) {x : L} (hx : z.val x ≠ 0) :
    z.val x⁻¹ ≠ 0 := by
  have hm := nonzero_val_implies_in_A z hx
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact hx ((val_agrees_with_phi_valuation_filtration_derivatives z z.A.zero_mem).trans (map_zero z.φ))
  have h := val_mul_on_A_heights_valuations_kahler z hm (hinv x hm hx)
  rw [mul_inv_cancel₀ hx0, val_agrees_with_phi_valuation_filtration_derivatives z z.A.one_mem] at h
  intro h0
  rw [h0, mul_zero] at h
  exact one_ne_zero ((map_one z.φ).symm.trans h)

private lemma val_div_nonzero (hinv : ∀ a ∈ z.A, z.val a ≠ 0 → a⁻¹ ∈ z.A) {x y : L} (hx : z.val x ≠ 0)
    (hy : z.val y ≠ 0) : z.val (x / y) ≠ 0 := by
  rw [div_eq_mul_inv]
  exact val_mul_nonzero_heights_valuations_kahler z hx (val_inv_nonzero_heights_valuations_kahler z hinv hy)

private lemma val_map_det {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι L) (h : ∀ b c, A b c ∈ z.A) :
    z.val A.det = (Matrix.of fun b c => z.val (A b c)).det := by
  let N : Matrix ι ι z.A := fun b c => ⟨_, h b c⟩
  have hN : z.A.subtype.mapMatrix N = A := by ext b c; rfl
  have hmem : A.det ∈ z.A := by rw [← hN, ← RingHom.map_det]; exact (N.det).2
  rw [val_agrees_with_phi_valuation_filtration_derivatives z hmem]
  have : (⟨A.det, hmem⟩ : z.A) = N.det := by
    apply Subtype.ext
    change A.det = z.A.subtype N.det
    rw [RingHom.map_det, hN]
  rw [this, RingHom.map_det]
  congr 1
  ext b c
  simp only [Matrix.of_apply, val_agrees_with_phi_valuation_filtration_derivatives z (h b c)]
  rfl

end Values

section interval_difference_bound

variable {F K : Type} [Field F] [Field K] [Algebra F K] {𝓑 : witt_polynomial_data F K} {M : Type} [DecidableEq M]
  (P : derivation_extension_data 𝓑.D (𝓑.witt_polynomial_data_index_type ⊕ M)) (j : 𝓑.witt_polynomial_data_index_type ↪ M)

private def coefficient_matrix_heights_valuations_kahler : Matrix 𝓑.witt_polynomial_data_index_type 𝓑.witt_polynomial_data_index_type P.L := Matrix.of fun b c => one_point_coords P (.inr (j c)) b

private def scaled_weighted_eval (a : 𝓑.witt_polynomial_data_index_type) (i : M) : P.L := ∑ b, (coefficient_matrix_heights_valuations_kahler P j).adjugate a b * one_point_coords P (.inr i) b

private def adjugate_x_sum (a : 𝓑.witt_polynomial_data_index_type) (i : M) : P.L :=
  ∑ b, (coefficient_matrix_heights_valuations_kahler P j).adjugate a b * P.x (.inr i) (𝓑.D (𝓑.s b))

private def kernel_derivation_subfield (δ : Derivation F P.L P.L) : Subring P.L where
  carrier := {a | δ a = 0}
  mul_mem' {a b} ha hb := by simp_all [Derivation.leibniz]
  one_mem' := δ.map_one_eq_zero
  add_mem' {a b} ha hb := by simp_all
  zero_mem' := δ.map_zero
  neg_mem' {a} ha := by simp_all

private lemma pd_inverse_det_times_cofactor (a : 𝓑.witt_polynomial_data_index_type) (i : M) :
    matrix_vector_product_heights_valuations_kahler P j a i = (coefficient_matrix_heights_valuations_kahler P j).det⁻¹ * scaled_weighted_eval P j a i := by
  simp only [matrix_vector_product_heights_valuations_kahler, matrix_entry_inverse, scaled_weighted_eval, coefficient_matrix_heights_valuations_kahler, Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply,
    smul_eq_mul, Finset.mul_sum, mul_assoc]

private lemma pd_adjugate_and_det_vanish {i : M} (hi : i ∉ Set.range j) (a b : 𝓑.witt_polynomial_data_index_type) :
    P.pd (.inr i) ((coefficient_matrix_heights_valuations_kahler P j).adjugate a b) = 0 ∧ P.pd (.inr i) (coefficient_matrix_heights_valuations_kahler P j).det = 0 := by
  let S := kernel_derivation_subfield P (P.pd (.inr i))
  have hmem : ∀ b c, coefficient_matrix_heights_valuations_kahler P j b c ∈ S := fun b c => by
    change P.pd (.inr i) (P.x (.inr (j c)) (𝓑.s b)) = 0
    rw [P.pd_diagonal]
    have : (Sum.inr i : 𝓑.witt_polynomial_data_index_type ⊕ M) ≠ .inr (j c) := fun h => hi ⟨c, (Sum.inr_injective h).symm⟩
    simp [this]
  let N : Matrix 𝓑.witt_polynomial_data_index_type 𝓑.witt_polynomial_data_index_type S := fun b c => ⟨_, hmem b c⟩
  have hN : S.subtype.mapMatrix N = coefficient_matrix_heights_valuations_kahler P j := by ext b c; rfl
  constructor
  · have h := congrFun (congrFun (RingHom.map_adjugate S.subtype N) a) b
    rw [hN] at h
    rw [← h]
    exact (N.adjugate a b).2
  · rw [← hN, ← RingHom.map_det]
    exact (N.det).2

private lemma pd_cofactor_equals_reduced {i : M} (hi : i ∉ Set.range j) (a : 𝓑.witt_polynomial_data_index_type) :
    P.pd (.inr i) (scaled_weighted_eval P j a i) = adjugate_x_sum P j a i := by
  simp [scaled_weighted_eval, adjugate_x_sum, map_sum, Derivation.leibniz, (pd_adjugate_and_det_vanish P j hi a _).1, one_point_coords, P.pd_diagonal]

private lemma pd_cofactor_offdiag_vanishes {i o : M} (hi : i ∉ Set.range j) (fiber_card_bound_2 : i ≠ o) (a : 𝓑.witt_polynomial_data_index_type) :
    P.pd (.inr i) (scaled_weighted_eval P j a o) = 0 := by
  have : (Sum.inr i : 𝓑.witt_polynomial_data_index_type ⊕ M) ≠ .inr o := fun h => fiber_card_bound_2 (Sum.inr_injective h)
  simp [scaled_weighted_eval, map_sum, Derivation.leibniz, (pd_adjugate_and_det_vanish P j hi a _).1, one_point_coords, P.pd_diagonal, this]

private lemma ratio_formula_single_index {o : M} {a₀ a : 𝓑.witt_polynomial_data_index_type} {i : M} (hd : (coefficient_matrix_heights_valuations_kahler P j).det ≠ 0)
    (h₁ : scaled_weighted_eval P j a o ≠ 0) (h₂ : scaled_weighted_eval P j a₀ i ≠ 0) (h₃ : scaled_weighted_eval P j a₀ o ≠ 0) :
    ratio_def P j o a₀ a i = scaled_weighted_eval P j a i * scaled_weighted_eval P j a₀ o / (scaled_weighted_eval P j a o * scaled_weighted_eval P j a₀ i) := by
  simp only [ratio_def, pd_inverse_det_times_cofactor]
  field_simp

private lemma ratio_formula_two_index {o i : M} {a₀ a₁ : 𝓑.witt_polynomial_data_index_type} (hi : i ∉ Set.range j) (fiber_card_bound_2 : i ≠ o)
    (hd : (coefficient_matrix_heights_valuations_kahler P j).det ≠ 0) (h₁ : scaled_weighted_eval P j a₁ o ≠ 0) (h₂ : scaled_weighted_eval P j a₀ i ≠ 0)
    (h₃ : scaled_weighted_eval P j a₀ o ≠ 0) :
    ratio_mod_p P j o a₀ a₁ i = (coefficient_matrix_heights_valuations_kahler P j).det * scaled_weighted_eval P j a₀ o *
      (adjugate_x_sum P j a₁ i * scaled_weighted_eval P j a₀ i - scaled_weighted_eval P j a₁ i * adjugate_x_sum P j a₀ i) /
        (scaled_weighted_eval P j a₁ o * scaled_weighted_eval P j a₀ i ^ 3) := by
  rw [ratio_mod_p, ratio_formula_single_index P j hd h₁ h₂ h₃, Derivation.leibniz_div, Derivation.leibniz, Derivation.leibniz,
    pd_cofactor_equals_reduced P j hi, pd_cofactor_equals_reduced P j hi, pd_cofactor_offdiag_vanishes P j hi fiber_card_bound_2, pd_cofactor_offdiag_vanishes P j hi fiber_card_bound_2, pd_inverse_det_times_cofactor]
  simp only [smul_eq_mul]
  field_simp
  ring

private lemma ratio_difference_formula {o i i' : M} {a₀ a₁ : 𝓑.witt_polynomial_data_index_type} (hd : (coefficient_matrix_heights_valuations_kahler P j).det ≠ 0)
    (h₁ : scaled_weighted_eval P j a₁ o ≠ 0) (h₂ : scaled_weighted_eval P j a₀ i ≠ 0) (h₂' : scaled_weighted_eval P j a₀ i' ≠ 0)
    (h₃ : scaled_weighted_eval P j a₀ o ≠ 0) :
    ratio_def P j o a₀ a₁ i - ratio_def P j o a₀ a₁ i' = scaled_weighted_eval P j a₀ o *
      (scaled_weighted_eval P j a₁ i * scaled_weighted_eval P j a₀ i' - scaled_weighted_eval P j a₁ i' * scaled_weighted_eval P j a₀ i) /
        (scaled_weighted_eval P j a₁ o * scaled_weighted_eval P j a₀ i * scaled_weighted_eval P j a₀ i') := by
  rw [ratio_formula_single_index P j hd h₁ h₂ h₃, ratio_formula_single_index P j hd h₁ h₂' h₃]
  field_simp

end interval_difference_bound

section approximation_condition_weighted_triple_approximation

variable (h_l1_norm_height : polynomial_l1_norm_height) {σ : Type}
include h_l1_norm_height

private lemma valuation_monotone_heights_valuations_kahler {g g' : ℕ} {p : MvPolynomial σ ℤ} (h : g ≤ g') (hp : main_estimates_and_descent g p) : main_estimates_and_descent g' p :=
  (h_l1_norm_height σ σ g g' p 0).1 h hp

private lemma coeff_wise_bound_zero (g : ℕ) : main_estimates_and_descent g (0 : MvPolynomial σ ℤ) := (h_l1_norm_height σ σ g g 0 0).2.1

private lemma valuation_X_heights_valuations_kahler (i : σ) : main_estimates_and_descent 1 (MvPolynomial.X i : MvPolynomial σ ℤ) := (h_l1_norm_height σ σ 0 0 0 0).2.2.1 i

private lemma valuation_one_heights_valuations_kahler : main_estimates_and_descent 1 (1 : MvPolynomial σ ℤ) := by
  simpa using (h_l1_norm_height σ σ 1 1 0 0).2.2.2.1 1 (by norm_num)

private lemma valuation_sub_heights_valuations_kahler {g : ℕ} {p q : MvPolynomial σ ℤ} (hp : main_estimates_and_descent g p) (hq : main_estimates_and_descent g q) :
    main_estimates_and_descent (g + 1) (p - q) := by
  rw [sub_eq_add_neg]
  exact (h_l1_norm_height σ σ g g p (-q)).2.2.2.2.2.1 hp ((h_l1_norm_height σ σ g g q 0).2.2.2.2.1 hq)

private lemma coeff_wise_bound_mul {g g' : ℕ} {p q : MvPolynomial σ ℤ} (hp : main_estimates_and_descent g p) (hq : main_estimates_and_descent g' q) :
    main_estimates_and_descent (g + g') (p * q) := (h_l1_norm_height σ σ g g' p q).2.2.2.2.2.2.1 hp hq

private lemma total_step_bound {ι : Type} {g : ℕ} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) (h : ∀ i ∈ s, main_estimates_and_descent g (f i)) :
    main_estimates_and_descent (g + s.card) (∑ i ∈ s, f i) := ((h_l1_norm_height σ ι g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 s f h).1

private lemma valuation_matrix_det_heights_valuations_kahler {ι : Type} [Fintype ι] [DecidableEq ι] {g : ℕ} (A : Matrix ι ι (MvPolynomial σ ℤ))
    (h : ∀ b c, main_estimates_and_descent g (A b c)) : main_estimates_and_descent (Fintype.card ι * (g + Fintype.card ι)) A.det :=
  (h_l1_norm_height σ ι g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1 A h

end approximation_condition_weighted_triple_approximation

section section_scope_4

variable {F K : Type} [Field F] [Field K] [Algebra F K] {𝓑 : witt_polynomial_data F K} {M : Type} [DecidableEq M]
  (P : derivation_extension_data 𝓑.D (𝓑.witt_polynomial_data_index_type ⊕ M)) (j : 𝓑.witt_polynomial_data_index_type ↪ M)

private def auxiliary_finset (p : M × (𝓑.witt_polynomial_data_index_type ⊕ 𝓑.witt_polynomial_data_index_type)) : P.L :=
  P.x (.inr p.1) (Sum.elim 𝓑.s (fun b => 𝓑.D (𝓑.s b)) p.2)

private def generic_matrix_heights_valuations_kahler : Matrix 𝓑.witt_polynomial_data_index_type 𝓑.witt_polynomial_data_index_type (MvPolynomial (M × (𝓑.witt_polynomial_data_index_type ⊕ 𝓑.witt_polynomial_data_index_type)) ℤ) :=
  Matrix.of fun b c => MvPolynomial.X (j c, .inl b)

private def adjugate_left_column_sum (a : 𝓑.witt_polynomial_data_index_type) (i : M) : MvPolynomial (M × (𝓑.witt_polynomial_data_index_type ⊕ 𝓑.witt_polynomial_data_index_type)) ℤ :=
  ∑ b, (generic_matrix_heights_valuations_kahler j).adjugate a b * MvPolynomial.X (i, .inl b)

private def adjugate_right_column_sum (a : 𝓑.witt_polynomial_data_index_type) (i : M) : MvPolynomial (M × (𝓑.witt_polynomial_data_index_type ⊕ 𝓑.witt_polynomial_data_index_type)) ℤ :=
  ∑ b, (generic_matrix_heights_valuations_kahler j).adjugate a b * MvPolynomial.X (i, .inr b)

private lemma aeval_generic_matrix_eq_target : (MvPolynomial.aeval (auxiliary_finset P)).mapMatrix (generic_matrix_heights_valuations_kahler j) = coefficient_matrix_heights_valuations_kahler P j := by
  ext b c
  simp [generic_matrix_heights_valuations_kahler, coefficient_matrix_heights_valuations_kahler, auxiliary_finset, one_point_coords]

private lemma aeval_matrix_det_commutes : MvPolynomial.aeval (auxiliary_finset P) (generic_matrix_heights_valuations_kahler j).det = (coefficient_matrix_heights_valuations_kahler P j).det := by
  rw [AlgHom.map_det, aeval_generic_matrix_eq_target]

private lemma aeval_adjugate_eq_target_adjugate (a b : 𝓑.witt_polynomial_data_index_type) :
    MvPolynomial.aeval (auxiliary_finset P) ((generic_matrix_heights_valuations_kahler j).adjugate a b) = (coefficient_matrix_heights_valuations_kahler P j).adjugate a b := by
  rw [← aeval_generic_matrix_eq_target P j, ← AlgHom.map_adjugate]
  rfl

private lemma aeval_adjugate_left_sum_eq_target (a : 𝓑.witt_polynomial_data_index_type) (i : M) :
    MvPolynomial.aeval (auxiliary_finset P) (adjugate_left_column_sum j a i) = scaled_weighted_eval P j a i := by
  simp [adjugate_left_column_sum, scaled_weighted_eval, aeval_adjugate_eq_target_adjugate, auxiliary_finset, one_point_coords]

private lemma aeval_adjugate_right_sum_eq_target (a : 𝓑.witt_polynomial_data_index_type) (i : M) :
    MvPolynomial.aeval (auxiliary_finset P) (adjugate_right_column_sum j a i) = adjugate_x_sum P j a i := by
  simp [adjugate_right_column_sum, adjugate_x_sum, aeval_adjugate_eq_target_adjugate, auxiliary_finset]

omit [DecidableEq M] in
private lemma degree_bound_adjugate_entries (h_l1_norm_height : polynomial_l1_norm_height) (a b : 𝓑.witt_polynomial_data_index_type) :
    main_estimates_and_descent (Fintype.card 𝓑.witt_polynomial_data_index_type * (1 + Fintype.card 𝓑.witt_polynomial_data_index_type)) ((generic_matrix_heights_valuations_kahler (M := M) j).adjugate a b) := by
  rw [Matrix.adjugate_apply]
  apply valuation_matrix_det_heights_valuations_kahler h_l1_norm_height
  intro r s
  by_cases hr : r = b
  · subst hr
    rw [Matrix.updateRow_self]
    by_cases hs : s = a
    · subst hs; simpa using valuation_one_heights_valuations_kahler h_l1_norm_height
    · simpa [Pi.single_apply, hs] using coeff_wise_bound_zero h_l1_norm_height 1
  · rw [Matrix.updateRow_ne hr]
    exact valuation_X_heights_valuations_kahler h_l1_norm_height _

omit [DecidableEq M] in
private lemma degree_bound_adjugate_column_sums (h_l1_norm_height : polynomial_l1_norm_height) (a : 𝓑.witt_polynomial_data_index_type) (i : M) :
    main_estimates_and_descent (Fintype.card 𝓑.witt_polynomial_data_index_type * (1 + Fintype.card 𝓑.witt_polynomial_data_index_type) + 1 + Fintype.card 𝓑.witt_polynomial_data_index_type) (adjugate_left_column_sum j a i) ∧
    main_estimates_and_descent (Fintype.card 𝓑.witt_polynomial_data_index_type * (1 + Fintype.card 𝓑.witt_polynomial_data_index_type) + 1 + Fintype.card 𝓑.witt_polynomial_data_index_type)
      (adjugate_right_column_sum j a i) := by
  constructor
  · simpa [adjugate_left_column_sum] using total_step_bound h_l1_norm_height Finset.univ _ fun b _ => coeff_wise_bound_mul h_l1_norm_height (degree_bound_adjugate_entries j h_l1_norm_height a b) (valuation_X_heights_valuations_kahler h_l1_norm_height _)
  · simpa [adjugate_right_column_sum] using total_step_bound h_l1_norm_height Finset.univ _ fun b _ => coeff_wise_bound_mul h_l1_norm_height (degree_bound_adjugate_entries j h_l1_norm_height a b) (valuation_X_heights_valuations_kahler h_l1_norm_height _)

end section_scope_4

section cone_module_product_expansion

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]

private lemma of_power {t y : K} {g m : ℕ} {H : ℝ} (hH : 0 ≤ H) (hm : m ≤ g) : homogeneous_eval_membership_relation F t y g H (t ^ m) := by
  have height_zero_one_bound : ∀ x : F, (x = 0 ∨ x = 1) → ht x ≤ H := by
    rintro x (rfl | rfl) <;> simp [diophantine_approximation_height_bounds.ht, hH]
  refine ⟨Polynomial.C (Polynomial.X ^ m), 1, one_ne_zero, ⟨by simp, fun i => ?_⟩, by simp, fun i j => ?_,
    fun j => ?_, by rw [map_one, one_mul, Polynomial.eval₂_C]; simp⟩
  · rw [Polynomial.coeff_C]
    split_ifs <;> simp [hm]
  · apply height_zero_one_bound
    rw [Polynomial.coeff_C]
    split_ifs
    · rw [Polynomial.coeff_X_pow]; split_ifs <;> simp
    · simp
  · apply height_zero_one_bound
    rw [Polynomial.coeff_one]
    split_ifs <;> simp

private lemma basis_elements (h_alg_indep_basis : growth_hierarchy_axioms_algebraic_independence_bounding) {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (hr_applied : main_theorem_statement_heights_valuations_kahler G) {𝓑 : witt_polynomial_data F K}
    {P₀ : F[X][X]} {y : K} {g : ℕ} {H₀ H : ℝ} (hS : basis_structure 𝓑 P₀ y g H₀) (hH : H₀ ≤ H) (b : 𝓑.witt_polynomial_data_index_type) :
    homogeneous_eval_membership_relation F 𝓑.t y (G^[10] g) (G^[10] g * (1 + H)) (𝓑.s b) ∧
      homogeneous_eval_membership_relation F 𝓑.t y (G^[10] g) (G^[10] g * (1 + H)) (𝓑.D (𝓑.s b)) := by
  obtain ⟨hlt, -, -, hmono, combined_real_ineq, -⟩ := h_alg_indep_basis G hG
  have h_mem_ideal : 0 ≤ H₀ := (nonneg_approximation_height_valuation P₀).trans hS.height_le
  have hm : (b.2 : ℕ) ≤ g := by have := b.2.2; have := hS.degree_index_bound b.1; omega
  have hs : homogeneous_eval_membership_relation F 𝓑.t y (G g) (G g * (1 + H₀)) (𝓑.s b) :=
    ((hr_applied F K P₀ 𝓑.t y 𝓑.D g H₀ hS.model 𝓑.det_t_eq_one hS.degree hS.height_le).2 _ _ (of_power h_mem_ideal hm)
      (hS.basis b.1).2).1 _ (Or.inr (Or.inl rfl))
  have h_thousand_le : (1 : ℝ) ≤ G g := by exact_mod_cast (show 1 ≤ G g by have := hlt g; omega)
  have total_coeff_degree : bounded_bivariate_polynomial P₀ (G g) := ⟨hS.degree.1.trans (hlt g).le, fun i => (hS.degree.2 i).trans (hlt g).le⟩
  have h_approx_bound_10 : bounded_level_bound P₀ ≤ G g * (1 + H₀) := hS.height_le.trans (by nlinarith)
  have hD : homogeneous_eval_membership_relation F 𝓑.t y (G (G g)) (G (G g) * (1 + G g * (1 + H₀))) (𝓑.D (𝓑.s b)) :=
    ((hr_applied F K P₀ 𝓑.t y 𝓑.D (G g) _ hS.model 𝓑.det_t_eq_one total_coeff_degree h_approx_bound_10).2 _ _ hs hs).1 _ (Or.inr (Or.inr (Or.inr rfl)))
  have h1 : G g ≤ G^[10] g := by simpa using hmono 1 10 g g (by norm_num) le_rfl
  have h2 : G (G g) ≤ G^[2] g := le_rfl
  have h3 : G (G g) * (1 + G g) ≤ G^[3] g :=
    (combined_real_ineq 2 g _ _ h2 (by have := hlt (G g); change 1 + G g ≤ G (G g); omega)).2.1
  have h4 : G^[3] g ≤ G^[10] g := hmono 3 10 g g (by norm_num) le_rfl
  constructor
  · exact condition_monotone_in_parameters hs h1 (mul_le_mul (by exact_mod_cast h1) (by linarith) (by linarith) (by positivity))
  · refine condition_monotone_in_parameters hD (h2.trans ((hmono 2 10 g g (by norm_num) le_rfl))) ?_
    have h5 : ((G (G g) * (1 + G g) : ℕ) : ℝ) ≤ G^[10] g := by exact_mod_cast h3.trans h4
    push_cast at h5
    have hA : (0 : ℝ) ≤ G (G g) := by positivity
    have reduction_coordinate_height_dichotomy : (G (G g) : ℝ) * (1 + G g * (1 + H₀)) ≤ G (G g) * (1 + G g) * (1 + H) := by
      nlinarith [mul_nonneg hA (mul_nonneg (Nat.cast_nonneg (G g)) (sub_nonneg.2 hH)),
        mul_nonneg hA (h_mem_ideal.trans hH)]
    exact reduction_coordinate_height_dichotomy.trans (mul_le_mul_of_nonneg_right h5 (by linarith))

private theorem main_existence_theorem_heights_valuations_kahler (h_alg_indep_basis : growth_hierarchy_axioms_algebraic_independence_bounding) (h_cast_nonneg : prolongation_matrix_nonsingular) (g_not_in_ideal : nondegeneracy_conditions_heights_valuations_kahler)
    (h_l1_norm_height : polynomial_l1_norm_height) {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (hr_applied : main_theorem_statement_heights_valuations_kahler G) (𝓑 : witt_polynomial_data F K) (P₀ : F[X][X]) (y : K)
    (g : ℕ) (H₀ H : ℝ) (q : 𝓑.witt_polynomial_data_index_type → upper_range_set F K) (M : Type) [Fintype M] [DecidableEq M]
    (P : derivation_extension_data 𝓑.D (𝓑.witt_polynomial_data_index_type ⊕ M)) (j : 𝓑.witt_polynomial_data_index_type ↪ M) (o : M) (a₀ a₁ : 𝓑.witt_polynomial_data_index_type) (hS : basis_structure 𝓑 P₀ y g H₀)
    (hind : LinearIndependent F 𝓑.s) (hM : Fintype.card M ≤ g) (ho : o ∉ Set.range j) (ha : a₀ ≠ a₁) :
    ∃ (n : ℕ) (Φ : Fin n → K) (𝒰 : Finset P.L), n + 𝒰.card ≤ G^[10] g ∧
      (∀ f, homogeneous_eval_membership_relation F 𝓑.t y (G^[10] g) (G^[10] g * (1 + H₀)) (Φ f)) ∧
      (∀ u ∈ 𝒰, u ≠ 0 ∧ bounded_rational_expression (G^[10] g) (fun p : M × Fin n => P.x (.inr p.1) (Φ p.2)) u) ∧
      ∀ (x : M → upper_range_set F K) (z : valuation_data_diophantine_approximation_framework_2 P.L F), (∀ i, witt_vector_construction 𝓑 y H (x i) ∧ ∀ f, Φ f ∈ (x i).1) →
        derivation_valuation_ring P z (Sum.elim q x) → (∀ u ∈ 𝒰, z.val u ≠ 0) →
          (Matrix.of fun b c => valuation_apply_x (x (j c)) (𝓑.s b)).det ≠ 0 ∧ (∀ a, z.val (matrix_vector_product_heights_valuations_kahler P j a o) ≠ 0) ∧
          ∀ i ∉ insert o (Set.range j), z.val (matrix_vector_product_heights_valuations_kahler P j a₀ i) ≠ 0 ∧ z.val (ratio_mod_p P j o a₀ a₁ i) ≠ 0 ∧
            ∀ i' ∉ insert o (Set.range j), i ≠ i' → z.val (ratio_def P j o a₀ a₁ i) ≠ z.val (ratio_def P j o a₀ a₁ i') := by
  classical
  obtain ⟨-, -, -, hmono, -, -⟩ := h_alg_indep_basis G hG
  have hK := hS.to_multilinear_map
  let e := Fintype.equivFin (𝓑.witt_polynomial_data_index_type ⊕ 𝓑.witt_polynomial_data_index_type)
  let Φ : Fin (Fintype.card (𝓑.witt_polynomial_data_index_type ⊕ 𝓑.witt_polynomial_data_index_type)) → K := fun f => Sum.elim 𝓑.s (fun b => 𝓑.D (𝓑.s b)) (e.symm f)
  have h_scalar_det_zero : (coefficient_matrix_heights_valuations_kahler P j).det ≠ 0 := by
    have h := h_cast_nonneg F K 𝓑.D (𝓑.witt_polynomial_data_index_type ⊕ M) 𝓑.witt_polynomial_data_index_type P (j.trans ⟨Sum.inr, Sum.inr_injective⟩) 𝓑.s hind
    rwa [← Matrix.det_transpose] at h
  have h_eval_ne_zero_6 : ∀ a, ∀ i ∉ Set.range j, scaled_weighted_eval P j a i ≠ 0 := fun a i hi h => by
    have := (g_not_in_ideal F K hK 𝓑 M P j).1 a i hi
    rw [pd_inverse_det_times_cofactor, h, mul_zero] at this
    exact this rfl
  have hout : ∀ {i}, i ∉ insert o (Set.range j) → i ∉ Set.range j ∧ i ≠ o := fun hi =>
    ⟨fun h => hi (Set.mem_insert_of_mem _ h), fun h => hi (h ▸ Set.mem_insert _ _)⟩
  have eventually_near_zero_2 : ∀ i ∉ insert o (Set.range j), ratio_mod_p P j o a₀ a₁ i = (coefficient_matrix_heights_valuations_kahler P j).det * scaled_weighted_eval P j a₀ o *
      (adjugate_x_sum P j a₁ i * scaled_weighted_eval P j a₀ i - scaled_weighted_eval P j a₁ i * adjugate_x_sum P j a₀ i) /
        (scaled_weighted_eval P j a₁ o * scaled_weighted_eval P j a₀ i ^ 3) := fun i hi =>
    ratio_formula_two_index P j (hout hi).1 (hout hi).2 h_scalar_det_zero (h_eval_ne_zero_6 a₁ o ho) (h_eval_ne_zero_6 a₀ i (hout hi).1) (h_eval_ne_zero_6 a₀ o ho)
  have h_log_height_nonneg : ∀ i ∉ insert o (Set.range j),
      adjugate_x_sum P j a₁ i * scaled_weighted_eval P j a₀ i - scaled_weighted_eval P j a₁ i * adjugate_x_sum P j a₀ i ≠ 0 := fun i hi h => by
    have := ((g_not_in_ideal F K hK 𝓑 M P j).2 o ho a₀ a₁ ha i hi).1
    rw [eventually_near_zero_2 i hi, h, mul_zero, zero_div] at this
    exact this rfl
  have h_ratio_in_oval : ∀ i ∉ insert o (Set.range j), ∀ i' ∉ insert o (Set.range j),
      ratio_def P j o a₀ a₁ i - ratio_def P j o a₀ a₁ i' = scaled_weighted_eval P j a₀ o *
        (scaled_weighted_eval P j a₁ i * scaled_weighted_eval P j a₀ i' - scaled_weighted_eval P j a₁ i' * scaled_weighted_eval P j a₀ i) /
          (scaled_weighted_eval P j a₁ o * scaled_weighted_eval P j a₀ i * scaled_weighted_eval P j a₀ i') := fun i hi i' hi' =>
    ratio_difference_formula P j h_scalar_det_zero (h_eval_ne_zero_6 a₁ o ho) (h_eval_ne_zero_6 a₀ i (hout hi).1) (h_eval_ne_zero_6 a₀ i' (hout hi').1) (h_eval_ne_zero_6 a₀ o ho)
  have r_nonneg : ∀ i ∉ insert o (Set.range j), ∀ i' ∉ insert o (Set.range j), i ≠ i' →
      scaled_weighted_eval P j a₁ i * scaled_weighted_eval P j a₀ i' - scaled_weighted_eval P j a₁ i' * scaled_weighted_eval P j a₀ i ≠ 0 := fun i hi i' hi' hii h => by
    have hsub := h_ratio_in_oval i hi i' hi'
    rw [h, mul_zero, zero_div, sub_eq_zero] at hsub
    have h1 := ((g_not_in_ideal F K hK 𝓑 M P j).2 o ho a₀ a₁ ha i' hi').2 i hi hii
    have h2 := ((g_not_in_ideal F K hK 𝓑 M P j).2 o ho a₀ a₁ ha i hi).1
    rw [ratio_mod_p, hsub, h1, zero_div] at h2
    exact h2 rfl
  let polynomial_decomposition_bounded_height_finiteness : M → MvPolynomial (M × (𝓑.witt_polynomial_data_index_type ⊕ 𝓑.witt_polynomial_data_index_type)) ℤ := fun i =>
    adjugate_right_column_sum j a₁ i * adjugate_left_column_sum j a₀ i - adjugate_left_column_sum j a₁ i * adjugate_right_column_sum j a₀ i
  let abelian_range_decomposition : M × M → MvPolynomial (M × (𝓑.witt_polynomial_data_index_type ⊕ 𝓑.witt_polynomial_data_index_type)) ℤ := fun p =>
    adjugate_left_column_sum j a₁ p.1 * adjugate_left_column_sum j a₀ p.2 - adjugate_left_column_sum j a₁ p.2 * adjugate_left_column_sum j a₀ p.1
  let poly : Unit ⊕ (𝓑.witt_polynomial_data_index_type × M) ⊕ M ⊕ (M × M) → MvPolynomial (M × (𝓑.witt_polynomial_data_index_type ⊕ 𝓑.witt_polynomial_data_index_type)) ℤ :=
    Sum.elim (fun _ => (generic_matrix_heights_valuations_kahler j).det) (Sum.elim (fun p => adjugate_left_column_sum j p.1 p.2) (Sum.elim polynomial_decomposition_bounded_height_finiteness abelian_range_decomposition))
  let valid : Unit ⊕ (𝓑.witt_polynomial_data_index_type × M) ⊕ M ⊕ (M × M) → Prop :=
    Sum.elim (fun _ => True) (Sum.elim (fun p => p.2 ∉ Set.range j) (Sum.elim (fun i => i ∉ insert o (Set.range j))
      fun p => p.1 ∉ insert o (Set.range j) ∧ p.2 ∉ insert o (Set.range j) ∧ p.1 ≠ p.2))
  let 𝒰 : Finset P.L := (Finset.univ.filter valid).image fun τ => MvPolynomial.aeval (auxiliary_finset P) (poly τ)
  have param_in_u : ∀ τ, valid τ → MvPolynomial.aeval (auxiliary_finset P) (poly τ) ∈ 𝒰 := fun τ h =>
    Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
  have hQ : ∀ i, MvPolynomial.aeval (auxiliary_finset P) (polynomial_decomposition_bounded_height_finiteness i) =
      adjugate_x_sum P j a₁ i * scaled_weighted_eval P j a₀ i - scaled_weighted_eval P j a₁ i * adjugate_x_sum P j a₀ i := fun i => by
    simp [polynomial_decomposition_bounded_height_finiteness, aeval_adjugate_left_sum_eq_target, aeval_adjugate_right_sum_eq_target]
  have hR : ∀ p : M × M, MvPolynomial.aeval (auxiliary_finset P) (abelian_range_decomposition p) =
      scaled_weighted_eval P j a₁ p.1 * scaled_weighted_eval P j a₀ p.2 - scaled_weighted_eval P j a₁ p.2 * scaled_weighted_eval P j a₀ p.1 := fun p => by
    simp [abelian_range_decomposition, aeval_adjugate_left_sum_eq_target]
  have kernel_nonzero : ∀ τ, valid τ → MvPolynomial.aeval (auxiliary_finset P) (poly τ) ≠ 0 := by
    rintro (_ | ⟨a, i⟩ | i | ⟨i, i'⟩) h
    · simpa [poly, aeval_matrix_det_commutes] using h_scalar_det_zero
    · simpa [poly, aeval_adjugate_left_sum_eq_target] using h_eval_ne_zero_6 a i h
    · simpa [poly, hQ] using h_log_height_nonneg i h
    · simpa [poly, hR] using r_nonneg i h.1 i' h.2.1 h.2.2
  have hc : Fintype.card 𝓑.witt_polynomial_data_index_type ≤ g := hS.card_le
  have norm_inv_two_complex_le_one : 2 ≤ Fintype.card 𝓑.witt_polynomial_data_index_type := Fintype.one_lt_card_iff.2 ⟨a₀, a₁, ha⟩
  have field_descent_to_valuation : (g + 2) ^ 3 ≤ G^[10] g := by
    have h1 : (g + 2) ^ 3 ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : G g ≤ G^[10] g := by simpa using hmono 1 10 g g (by norm_num) le_rfl
    exact h1.trans ((hG.2 g).trans h2)
  have hcg : Fintype.card 𝓑.witt_polynomial_data_index_type * (1 + Fintype.card 𝓑.witt_polynomial_data_index_type) ≤ g * (1 + g) := Nat.mul_le_mul hc (by omega)
  have m_ge_three : 2 * (g * (1 + g)) + 2 * g + 3 ≤ (g + 2) ^ 3 := by nlinarith [Nat.zero_le (g * g * g)]
  have hsize : Fintype.card 𝓑.witt_polynomial_data_index_type * (1 + Fintype.card 𝓑.witt_polynomial_data_index_type) + 1 + Fintype.card 𝓑.witt_polynomial_data_index_type +
      (Fintype.card 𝓑.witt_polynomial_data_index_type * (1 + Fintype.card 𝓑.witt_polynomial_data_index_type) + 1 + Fintype.card 𝓑.witt_polynomial_data_index_type) + 1 ≤ G^[10] g := by omega
  have coefficients_realizable_as_mvpolynomials : ∀ τ, main_estimates_and_descent (Fintype.card 𝓑.witt_polynomial_data_index_type * (1 + Fintype.card 𝓑.witt_polynomial_data_index_type) + 1 + Fintype.card 𝓑.witt_polynomial_data_index_type +
      (Fintype.card 𝓑.witt_polynomial_data_index_type * (1 + Fintype.card 𝓑.witt_polynomial_data_index_type) + 1 + Fintype.card 𝓑.witt_polynomial_data_index_type) + 1) (poly τ) := by
    rintro (_ | ⟨a, i⟩ | i | ⟨i, i'⟩)
    · exact valuation_monotone_heights_valuations_kahler h_l1_norm_height (by omega) (valuation_matrix_det_heights_valuations_kahler h_l1_norm_height (generic_matrix_heights_valuations_kahler (M := M) j) fun b c => valuation_X_heights_valuations_kahler h_l1_norm_height _)
    · exact valuation_monotone_heights_valuations_kahler h_l1_norm_height (by omega) (degree_bound_adjugate_column_sums j h_l1_norm_height a i).1
    · exact valuation_sub_heights_valuations_kahler h_l1_norm_height (coeff_wise_bound_mul h_l1_norm_height (degree_bound_adjugate_column_sums j h_l1_norm_height a₁ i).2 (degree_bound_adjugate_column_sums j h_l1_norm_height a₀ i).1)
        (coeff_wise_bound_mul h_l1_norm_height (degree_bound_adjugate_column_sums j h_l1_norm_height a₁ i).1 (degree_bound_adjugate_column_sums j h_l1_norm_height a₀ i).2)
    · exact valuation_sub_heights_valuations_kahler h_l1_norm_height (coeff_wise_bound_mul h_l1_norm_height (degree_bound_adjugate_column_sums j h_l1_norm_height a₁ i).1 (degree_bound_adjugate_column_sums j h_l1_norm_height a₀ i').1)
        (coeff_wise_bound_mul h_l1_norm_height (degree_bound_adjugate_column_sums j h_l1_norm_height a₁ i').1 (degree_bound_adjugate_column_sums j h_l1_norm_height a₀ i).1)
  have weighted_monomial_function : (fun p : M × Fin (Fintype.card (𝓑.witt_polynomial_data_index_type ⊕ 𝓑.witt_polynomial_data_index_type)) => P.x (.inr p.1) (Φ p.2)) ∘
      (fun p : M × (𝓑.witt_polynomial_data_index_type ⊕ 𝓑.witt_polynomial_data_index_type) => (p.1, e p.2)) = auxiliary_finset P := by
    funext p
    simp [Φ, auxiliary_finset]
  refine ⟨Fintype.card (𝓑.witt_polynomial_data_index_type ⊕ 𝓑.witt_polynomial_data_index_type), Φ, 𝒰, ?_, ?_, ?_, ?_⟩
  · have h1 : 𝒰.card ≤ Fintype.card (Unit ⊕ (𝓑.witt_polynomial_data_index_type × M) ⊕ M ⊕ (M × M)) :=
      Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans (by simp))
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_unit] at h1 ⊢
    have h2 : Fintype.card 𝓑.witt_polynomial_data_index_type * Fintype.card M ≤ g * g := Nat.mul_le_mul hc hM
    have h3 : Fintype.card M * Fintype.card M ≤ g * g := Nat.mul_le_mul hM hM
    have h4 : 2 * (g * g) + 3 * g + 1 ≤ (g + 2) ^ 3 := by nlinarith [Nat.zero_le (g * g * g)]
    omega
  · intro f
    change homogeneous_eval_membership_relation F 𝓑.t y _ _ (Sum.elim 𝓑.s (fun b => 𝓑.D (𝓑.s b)) (e.symm f))
    generalize e.symm f = s
    rcases s with b | b
    exacts [(basis_elements h_alg_indep_basis hG hr_applied hS le_rfl b).1, (basis_elements h_alg_indep_basis hG hr_applied hS le_rfl b).2]
  · intro u hu
    obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.1 hu
    have boolean_component_weight := (Finset.mem_filter.1 hτ).2
    refine ⟨kernel_nonzero τ boolean_component_weight, monotone_in_degree_composition h_l1_norm_height (fun p : M × (𝓑.witt_polynomial_data_index_type ⊕ 𝓑.witt_polynomial_data_index_type) => (p.1, e p.2)) ?_ hsize⟩
    rw [weighted_monomial_function]
    exact ⟨poly τ, 1, coefficients_realizable_as_mvpolynomials τ, valuation_monotone_heights_valuations_kahler h_l1_norm_height (by omega) (valuation_one_heights_valuations_kahler h_l1_norm_height), by simp, by simp⟩
  · intro x z hx hz hU
    have boolean_component_weight : ∀ τ, valid τ → z.val (MvPolynomial.aeval (auxiliary_finset P) (poly τ)) ≠ 0 := fun τ h => hU _ (param_in_u τ h)
    have det_valuation_bound_determinant_valuation_bounds_2 : z.val (coefficient_matrix_heights_valuations_kahler P j).det ≠ 0 := by
      have := boolean_component_weight (Sum.inl ()) trivial
      simpa [poly, aeval_matrix_det_commutes] using this
    have h_eval_ne_zero_5 : ∀ a, ∀ i ∉ Set.range j, z.val (scaled_weighted_eval P j a i) ≠ 0 := fun a i hi => by
      have := boolean_component_weight (Sum.inr (Sum.inl (a, i))) hi
      simpa [poly, aeval_adjugate_left_sum_eq_target] using this
    have term_bjafbl : ∀ i ∉ insert o (Set.range j), z.val (adjugate_x_sum P j a₁ i * scaled_weighted_eval P j a₀ i -
        scaled_weighted_eval P j a₁ i * adjugate_x_sum P j a₀ i) ≠ 0 := fun i hi => by
      have := boolean_component_weight (Sum.inr (Sum.inr (Sum.inl i))) hi
      simpa [poly, hQ] using this
    have mk_ring_element_from_cd : ∀ i ∉ insert o (Set.range j), ∀ i' ∉ insert o (Set.range j), i ≠ i' →
        z.val (scaled_weighted_eval P j a₁ i * scaled_weighted_eval P j a₀ i' - scaled_weighted_eval P j a₁ i' * scaled_weighted_eval P j a₀ i) ≠ 0 :=
      fun i hi i' hi' hii => by
        have := boolean_component_weight (Sum.inr (Sum.inr (Sum.inr (i, i')))) ⟨hi, hi', hii⟩
        simpa [poly, hR] using this
    refine ⟨?_, fun a => ?_, fun i hi => ⟨?_, ?_, fun i' hi' hii => ?_⟩⟩
    · have h_p_divides : ∀ b c, coefficient_matrix_heights_valuations_kahler P j b c ∈ z.A ∧ z.val (coefficient_matrix_heights_valuations_kahler P j b c) = valuation_apply_x (x (j c)) (𝓑.s b) :=
        fun b c => by
          have hs : 𝓑.s b ∈ (x (j c)).1 := by simpa [Φ] using (hx (j c)).2 (e (Sum.inl b))
          simpa [coefficient_matrix_heights_valuations_kahler, one_point_coords] using hz.mem (.inr (j c)) (𝓑.s b) hs
      have hm : (Matrix.of fun b c => z.val (coefficient_matrix_heights_valuations_kahler P j b c)) = Matrix.of fun b c => valuation_apply_x (x (j c)) (𝓑.s b) := by
        ext b c
        simp [(h_p_divides b c).2]
      intro h0
      apply det_valuation_bound_determinant_valuation_bounds_2
      rw [val_map_det z (coefficient_matrix_heights_valuations_kahler P j) fun b c => (h_p_divides b c).1, hm]
      exact h0
    · rw [pd_inverse_det_times_cofactor]
      exact val_mul_nonzero_heights_valuations_kahler z (val_inv_nonzero_heights_valuations_kahler z hz.inv det_valuation_bound_determinant_valuation_bounds_2) (h_eval_ne_zero_5 a o ho)
    · rw [pd_inverse_det_times_cofactor]
      exact val_mul_nonzero_heights_valuations_kahler z (val_inv_nonzero_heights_valuations_kahler z hz.inv det_valuation_bound_determinant_valuation_bounds_2) (h_eval_ne_zero_5 a₀ i (hout hi).1)
    · rw [eventually_near_zero_2 i hi]
      exact val_div_nonzero z hz.inv (val_mul_nonzero_heights_valuations_kahler z (val_mul_nonzero_heights_valuations_kahler z det_valuation_bound_determinant_valuation_bounds_2 (h_eval_ne_zero_5 a₀ o ho)) (term_bjafbl i hi))
        (val_mul_nonzero_heights_valuations_kahler z (h_eval_ne_zero_5 a₁ o ho) (val_pow_nonzero z (h_eval_ne_zero_5 a₀ i (hout hi).1) 3))
    · intro heq
      have hr : ∀ l ∉ insert o (Set.range j), z.val (ratio_def P j o a₀ a₁ l) ≠ 0 := fun l hl => by
        rw [ratio_formula_single_index P j h_scalar_det_zero (h_eval_ne_zero_6 a₁ o ho) (h_eval_ne_zero_6 a₀ l (hout hl).1) (h_eval_ne_zero_6 a₀ o ho)]
        exact val_div_nonzero z hz.inv (val_mul_nonzero_heights_valuations_kahler z (h_eval_ne_zero_5 a₁ l (hout hl).1) (h_eval_ne_zero_5 a₀ o ho))
          (val_mul_nonzero_heights_valuations_kahler z (h_eval_ne_zero_5 a₁ o ho) (h_eval_ne_zero_5 a₀ l (hout hl).1))
      have hd : z.val (ratio_def P j o a₀ a₁ i - ratio_def P j o a₀ a₁ i') ≠ 0 := by
        rw [h_ratio_in_oval i hi i' hi']
        exact val_div_nonzero z hz.inv (val_mul_nonzero_heights_valuations_kahler z (h_eval_ne_zero_5 a₀ o ho) (mk_ring_element_from_cd i hi i' hi' hii))
          (val_mul_nonzero_heights_valuations_kahler z (val_mul_nonzero_heights_valuations_kahler z (h_eval_ne_zero_5 a₁ o ho) (h_eval_ne_zero_5 a₀ i (hout hi).1)) (h_eval_ne_zero_5 a₀ i' (hout hi').1))
      rw [val_sub_on_A z (nonzero_val_implies_in_A z (hr i hi)) (nonzero_val_implies_in_A z (hr i' hi')), heq, sub_self] at hd
      exact hd rfl

private lemma linear_independent_from_predicate (h_approximation : ultrafilter_limit_field_axioms) {𝓑 : witt_polynomial_data F K} {y : K} {H : ℝ}
    {q : 𝓑.witt_polynomial_data_index_type → upper_range_set F K} (hq : separating_valuations_heights_valuations_kahler 𝓑 q) (hp : ∀ b, witt_vector_construction 𝓑 y H (q b)) :
    LinearIndependent F 𝓑.s := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have boolean_component_weight : Matrix.mulVec (Matrix.of fun r b => valuation_apply_x (q r) (𝓑.s b)) c = 0 := by
    funext r
    obtain ⟨φ, hφ, hconst, -⟩ := (h_approximation F K).1 (q r)
    have ht : 𝓑.t ∈ (q r).1 := ((hp r).2.2 𝓑.t (Or.inl rfl)).1
    have hs : ∀ a, 𝓑.s a ∈ (q r).1 := fun a =>
      mul_mem (pow_mem ht _) ((hp r).2.2 _ (Or.inr (Or.inr (Or.inr ⟨a.1, rfl⟩)))).1
    have preservation : ∀ a, algebraMap F K (c a) ∈ (q r).1 := fun a => (q r).2.1 (c a)
    let v : (q r).1 := ∑ a, ⟨algebraMap F K (c a), preservation a⟩ * ⟨𝓑.s a, hs a⟩
    have hvc : (v : K) = ∑ a, c a • 𝓑.s a := by simp [v, Algebra.smul_def]
    have cons_le_sum_pairs : v = 0 := Subtype.ext (by rw [hvc, hc]; rfl)
    have h := congrArg φ cons_le_sum_pairs
    rw [map_zero, map_sum] at h
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
    rw [← h]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_mul, hφ, hφ]
    simp only [hconst]
    ring
  intro b
  exact congrFun (Matrix.eq_zero_of_mulVec_eq_zero hq.2.2 boolean_component_weight) b

end cone_module_product_expansion

theorem main_result_heights_valuations_kahler_5 : lift_preserves_main_existence := by
  intro h_alg_indep_basis h_l1_norm_height h_approximation h_cast_nonneg g_not_in_ideal G G' hL hr_applied F K _ _ _ _ 𝓑 P₀ y g H₀ H q M _ _ P j o a₀ a₁ hS _ hq hn hM ho ha
  classical
  have hG : good_function_structure_probabilistic_independence_bounds G := hL.1
  obtain ⟨-, -, -, hmono, -, -⟩ := h_alg_indep_basis G hG
  have hle : G^[10] g ≤ G' g := (hmono 10 99 g g (by norm_num) le_rfl).trans (hL.2 g)
  have h_mem_ideal : 0 ≤ H₀ := (nonneg_approximation_height_valuation P₀).trans hS.height_le
  obtain ⟨n, Φ, 𝒰, hc, hR, hU, hA⟩ := main_existence_theorem_heights_valuations_kahler h_alg_indep_basis h_cast_nonneg g_not_in_ideal h_l1_norm_height hG hr_applied 𝓑 P₀ y g H₀ H q M P j o a₀ a₁
    hS (linear_independent_from_predicate h_approximation hn hq) hM ho ha
  refine ⟨n, Φ, 𝒰, ∅, hc.trans hle, fun f => condition_monotone_in_parameters (hR f) hle ?_, fun u hu => by
    obtain ⟨a, b, ha, hb, corollary_Q, he⟩ := (hU u hu).2
    exact ⟨(hU u hu).1, a, b, valuation_monotone_heights_valuations_kahler h_l1_norm_height hle ha, valuation_monotone_heights_valuations_kahler h_l1_norm_height hle hb, corollary_Q, he⟩, by simp, fun x z hx hz hu =>
      hA x z (fun i => (hx i).2) hz hu⟩
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hle) (by linarith)

end valuation_height_bounds_4.heights_valuations_kahler
