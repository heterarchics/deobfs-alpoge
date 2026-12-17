import Proofs.sieve_bilinear_implication

section

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_2)

section weighted_degree_support

variable {σ : Type} [Fintype σ] [DecidableEq σ] {R : Type*} [CommRing R]

private def matrix_support_subset (s : Finset σ) (g : Matrix σ σ R) : Prop :=
  ∀ i ∉ s, ∀ j, g i j = (1 : Matrix σ σ R) i j

private def row_ordering_condition (o : σ → ℕ) (g : Matrix σ σ R) : Prop := ∀ i j, g i j ≠ 0 → o i ≤ o j

private lemma left_transvection_cancellation {o : σ → ℕ} {Q : Matrix σ σ R → Prop}
    (hT : ∀ a b (x : R), a ≠ b → o a ≤ o b → Q (Matrix.transvection a b x))
    (hmul : ∀ g h, Q g → Q h → Q (g * h)) {a b : σ} (hab : a ≠ b) (neg_low_s : o a ≤ o b) (c : R)
    {g : Matrix σ σ R} (h : Q (Matrix.transvection a b c * g)) : Q g := by
  have := hmul _ _ (hT a b (-c) hab neg_low_s) h
  rwa [← Matrix.mul_assoc, Matrix.transvection_mul_transvection_same _ _ hab, neg_add_cancel,
    Matrix.transvection_zero, Matrix.one_mul] at this

private lemma right_transvection_cancellation {o : σ → ℕ} {Q : Matrix σ σ R → Prop}
    (hT : ∀ a b (x : R), a ≠ b → o a ≤ o b → Q (Matrix.transvection a b x))
    (hmul : ∀ g h, Q g → Q h → Q (g * h)) {a b : σ} (hab : a ≠ b) (neg_low_s : o a ≤ o b) (c : R)
    {g : Matrix σ σ R} (h : Q (g * Matrix.transvection a b c)) : Q g := by
  have := hmul _ _ h (hT a b (-c) hab neg_low_s)
  rwa [Matrix.mul_assoc, Matrix.transvection_mul_transvection_same _ _ hab, add_neg_cancel,
    Matrix.transvection_zero, Matrix.mul_one] at this

private lemma transvection_preserves_column_support {s : Finset σ} {g : Matrix σ σ R} (hg : matrix_support_subset s g) {a : σ}
    (ha : a ∈ s) (b : σ) (c : R) : matrix_support_subset s (Matrix.transvection a b c * g) := by
  intro i hi j
  rw [Matrix.transvection_mul_apply_of_ne _ _ _ _ (by rintro rfl; exact hi ha)]
  exact hg i hi j

private lemma left_transvection_preserves_ordering {o : σ → ℕ} {g : Matrix σ σ R} (hg : row_ordering_condition o g)
    {a b : σ} (hab : o a ≤ o b) (c : R) : row_ordering_condition o (Matrix.transvection a b c * g) := by
  intro i j h
  by_cases hi : i = a
  · subst hi
    rw [Matrix.transvection_mul_apply_same] at h
    by_cases h0 : g i j = 0
    · rw [h0, zero_add] at h
      exact hab.trans (hg b j (right_ne_zero_of_mul h))
    · exact hg i j h0
  · rw [Matrix.transvection_mul_apply_of_ne _ _ _ _ hi] at h
    exact hg i j h

private lemma right_transvection_preserves_ordering {o : σ → ℕ} {g : Matrix σ σ R} (hg : row_ordering_condition o g)
    {a b : σ} (hab : o a ≤ o b) (c : R) : row_ordering_condition o (g * Matrix.transvection a b c) := by
  intro i j h
  by_cases hj : j = b
  · subst hj
    rw [Matrix.mul_transvection_apply_same] at h
    by_cases h0 : g i j = 0
    · rw [h0, zero_add] at h
      exact (hg i a (right_ne_zero_of_mul h)).trans hab
    · exact hg i j h0
  · rw [Matrix.mul_transvection_apply_of_ne _ _ _ _ hj] at h
    exact hg i j h

private lemma transvection_left_det_eq_one {a b : σ} (hab : a ≠ b) (c : R) (g : Matrix σ σ R) :
    (Matrix.transvection a b c * g).det = g.det := by
  simp [Matrix.det_mul, hab]

private lemma transvection_mul_det_eq_det {a b : σ} (hab : a ≠ b) (c : R) (g : Matrix σ σ R) :
    (g * Matrix.transvection a b c).det = g.det := by
  simp [Matrix.det_mul, hab]

variable {K : Type*} [Field K]

private lemma det_one_via_ring_hom_implies_Q {o : σ → ℕ} {Q : Matrix σ σ R → Prop}
    (hT : ∀ a b (x : R), a ≠ b → o a ≤ o b → Q (Matrix.transvection a b x))
    (hmul : ∀ g h, Q g → Q h → Q (g * h)) (φ : R →+* K) (hφ : ∀ x, φ x ≠ 0 → IsUnit x) {k : σ}
    {s : Finset σ} (hk : k ∈ s) (exists_orthogonal_nilpotent_element : ∀ i ∈ s, o k ≤ o i)
    (H : ∀ g : Matrix σ σ R, matrix_support_subset s g → IsUnit g.det → row_ordering_condition o g → IsUnit (g k k) → Q g)
    (g : Matrix σ σ R) (hg : matrix_support_subset s g) (hd : IsUnit g.det) (ho : row_ordering_condition o g) : Q g := by
  obtain ⟨i, hi⟩ : ∃ i, φ (g i k) ≠ 0 := by
    by_contra h
    push Not at h
    have h1 := RingHom.map_det φ g
    rw [Matrix.det_eq_zero_of_column_eq_zero (A := φ.mapMatrix g) k fun i => by simpa using h i]
      at h1
    exact (hd.map φ).ne_zero h1
  by_cases degree_le_x : φ (g k k) = 0
  · have hik : i ≠ k := fun h => hi (h ▸ degree_le_x)
    have hmem : i ∈ s := by
      by_contra hn
      exact hi (by rw [hg i hn k, Matrix.one_apply_ne hik, map_zero])
    have neg_low_s : o k ≤ o i := exists_orthogonal_nilpotent_element i hmem
    apply left_transvection_cancellation hT hmul (Ne.symm hik) neg_low_s 1
    refine H _ (transvection_preserves_column_support hg hk _ _)
      (by rw [transvection_left_det_eq_one (Ne.symm hik)]; exact hd)
      (left_transvection_preserves_ordering ho neg_low_s _) (hφ _ ?_)
    rw [Matrix.transvection_mul_apply_same, map_add, degree_le_x, one_mul, zero_add]
    exact hi
  · exact H g hg hd ho (hφ _ degree_le_x)

omit [Field K] in
private lemma row_zero_induction {o : σ → ℕ} {Q : Matrix σ σ R → Prop}
    (hT : ∀ a b (x : R), a ≠ b → o a ≤ o b → Q (Matrix.transvection a b x))
    (hmul : ∀ g h, Q g → Q h → Q (g * h)) {k : σ} {s : Finset σ} (hk : k ∈ s) {u : R}
    (hu : IsUnit u)
    (H : ∀ g : Matrix σ σ R, matrix_support_subset s g → IsUnit g.det → row_ordering_condition o g → g k k = u →
      (∀ j, j ≠ k → g k j = 0) → Q g)
    (t : Finset σ) : ∀ g : Matrix σ σ R, matrix_support_subset s g → IsUnit g.det → row_ordering_condition o g →
      g k k = u → (∀ j, j ≠ k → j ∉ t → g k j = 0) → Q g := by
  induction t using Finset.induction_on with
  | empty =>
    exact fun g hg hd ho degree_le_x h0 => H g hg hd ho degree_le_x fun j hj => h0 j hj (Finset.notMem_empty j)
  | insert j t j_plus_one_le_t ih =>
    intro g hg hd ho degree_le_x h0
    by_cases hz : j = k ∨ g k j = 0
    · refine ih g hg hd ho degree_le_x fun l hl hlt => ?_
      by_cases hlj : l = j
      · subst hlj; exact hz.resolve_left hl
      · exact h0 l hl (by simp [hlj, hlt])
    push Not at hz
    have neg_low_s : o k ≤ o j := ho k j hz.2
    apply right_transvection_cancellation hT hmul (Ne.symm hz.1) neg_low_s (-(Ring.inverse u * g k j))
    have hcol : ∀ i b, b ≠ j →
        (g * Matrix.transvection k j (-(Ring.inverse u * g k j))) i b = g i b :=
      fun i b hb => Matrix.mul_transvection_apply_of_ne _ _ _ _ hb _ _
    refine ih _ ?_ (by rw [transvection_mul_det_eq_det (Ne.symm hz.1)]; exact hd)
      (right_transvection_preserves_ordering ho neg_low_s _) (by rw [hcol _ _ (Ne.symm hz.1), degree_le_x]) ?_
    · intro i hi b
      have hik : i ≠ k := fun h => hi (h ▸ hk)
      by_cases hb : b = j
      · subst hb
        rw [Matrix.mul_transvection_apply_same, hg i hi k, Matrix.one_apply_ne hik, mul_zero,
          add_zero]
        exact hg i hi _
      · rw [hcol _ _ hb]; exact hg i hi b
    · intro l hl hlt
      by_cases hlj : l = j
      · subst hlj
        rw [Matrix.mul_transvection_apply_same, degree_le_x, neg_mul, mul_right_comm,
          Ring.inverse_mul_cancel _ hu, one_mul, add_neg_cancel]
      · rw [hcol _ _ hlj]; exact h0 l hl (by simp [hlj, hlt])

omit [Field K] in
private lemma diagonal_base_case {o : σ → ℕ} {Q : Matrix σ σ R → Prop}
    (hD : ∀ d : σ → R, (∀ i, IsUnit (d i)) → Q (Matrix.diagonal d))
    (hmul : ∀ g h, Q g → Q h → Q (g * h)) {k : σ} {s : Finset σ}
    (H : ∀ g : Matrix σ σ R, matrix_support_subset (s.erase k) g → IsUnit g.det → row_ordering_condition o g → Q g)
    (g : Matrix σ σ R) (hg : matrix_support_subset s g) (hd : IsUnit g.det) (ho : row_ordering_condition o g)
    (hu : IsUnit (g k k)) (hr : ∀ j, j ≠ k → g k j = 0) : Q g := by
  set d : σ → R := Function.update 1 k (g k k) with d_finrank
  set e : σ → R := Function.update 1 k (Ring.inverse (g k k)) with e_def
  have hdU : ∀ i, IsUnit (d i) := fun i => by
    by_cases hi : i = k
    · subst hi; simpa [d] using hu
    · simp [d, hi]
  have heU : ∀ i, IsUnit (e i) := fun i => by
    by_cases hi : i = k
    · subst hi; simpa [e] using hu.ringInverse
    · simp [e, hi]
  have hde : (fun i => d i * e i) = fun _ => 1 := by
    funext i
    by_cases hi : i = k
    · subst hi; simp [d, e, Ring.mul_inverse_cancel _ hu]
    · simp [d, e, hi]
  have hrows : matrix_support_subset (s.erase k) (Matrix.diagonal e * g) := by
    intro i hi j
    rw [Matrix.diagonal_mul]
    by_cases hik : i = k
    · subst hik
      by_cases hj : j = i
      · subst hj; simp [e, Ring.inverse_mul_cancel _ hu]
      · simp [hr j hj, Matrix.one_apply_ne (Ne.symm hj)]
    · have his : i ∉ s := fun h => hi (Finset.mem_erase.2 ⟨hik, h⟩)
      simp [e, hik, hg i his j]
  have det_bound_divisibility : IsUnit (Matrix.diagonal e * g).det := by
    rw [Matrix.det_mul, Matrix.det_diagonal]
    exact (IsUnit.prod_univ_iff.2 heU).mul hd
  have h_row_ordering : row_ordering_condition o (Matrix.diagonal e * g) := by
    intro i j h
    rw [Matrix.diagonal_mul] at h
    exact ho i j (right_ne_zero_of_mul h)
  have := hmul _ _ (hD d hdU) (H _ hrows det_bound_divisibility h_row_ordering)
  rwa [← Matrix.mul_assoc, Matrix.diagonal_mul_diagonal, hde, Matrix.diagonal_one, Matrix.one_mul]
    at this

private theorem transvection_decomposition_main {o : σ → ℕ} {Q : Matrix σ σ R → Prop}
    (hT : ∀ a b (x : R), a ≠ b → o a ≤ o b → Q (Matrix.transvection a b x))
    (hD : ∀ d : σ → R, (∀ i, IsUnit (d i)) → Q (Matrix.diagonal d))
    (hmul : ∀ g h, Q g → Q h → Q (g * h)) (φ : R →+* K) (hφ : ∀ x, φ x ≠ 0 → IsUnit x)
    (g : Matrix σ σ R) (hd : IsUnit g.det) (ho : row_ordering_condition o g) : Q g := by
  suffices ∀ s : Finset σ, ∀ g : Matrix σ σ R, matrix_support_subset s g → IsUnit g.det → row_ordering_condition o g →
      Q g from
    this Finset.univ g (fun i hi => absurd (Finset.mem_univ i) hi) hd ho
  intro s
  induction s using Finset.strongInduction with
  | H s ih =>
    intro g hg hd ho
    rcases s.eq_empty_or_nonempty with rfl | kernel_nonzero
    · have : g = 1 := Matrix.ext fun i j => hg i (Finset.notMem_empty i) j
      subst this
      simpa using hD 1 fun _ => isUnit_one
    obtain ⟨k, hk, exists_orthogonal_nilpotent_element⟩ := s.exists_min_image o kernel_nonzero
    refine det_one_via_ring_hom_implies_Q hT hmul φ hφ hk exists_orthogonal_nilpotent_element (fun g hg hd ho hu => ?_) g hg hd ho
    refine row_zero_induction hT hmul hk hu (fun g hg hd ho degree_le_x hr => ?_) Finset.univ g hg hd ho rfl
      fun _ _ h => absurd (Finset.mem_univ _) h
    exact diagonal_base_case hD hmul (ih _ (Finset.erase_ssubset hk)) g hg hd ho (degree_le_x ▸ hu) hr

end weighted_degree_support

section Witt

variable {p : ℕ} [Fact p.Prime] [NeZero p]

omit [NeZero p] in
private lemma invertible_matrix_preserves_property_v2 {B σ : Type} [Fintype σ] [DecidableEq σ] {G : Matrix σ σ (witt_vector_over_Zp p)}
    (hG : IsUnit G.det) {M : Matrix σ B (witt_vector_over_Zp p)} (hM : matrix_submodule_retraction M) : matrix_submodule_retraction (G * M) := by
  let φ : witt_vector_over_Zp p →+* algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p := WittVector.constantCoeff
  have hc : ∀ x : witt_vector_over_Zp p, x.coeff 0 = φ x := fun _ => rfl
  have map_is_unit : IsUnit (G.map φ) := by
    rw [Matrix.isUnit_iff_isUnit_det, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact hG.map φ
  have h_lin_indep : LinearIndependent (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (M.map φ).row := hM
  have hinj : LinearMap.ker (Matrix.vecMulLinear (M.map φ)) = ⊥ :=
    LinearMap.ker_eq_bot.2 (Matrix.vecMul_injective_iff.2 h_lin_indep)
  have h := (Matrix.linearIndependent_rows_of_isUnit map_is_unit).map' _ hinj
  unfold matrix_submodule_retraction
  convert h using 1
  funext α l
  simp only [hc, Matrix.mul_apply, map_sum, map_mul]
  rfl

private theorem invariant_under_unit_matrix_main_estimates_and_descent {W : probabilistic_independence_bounds.alg_closure_zmod_p_probabilistic_independence_bounds p} {n : ℕ} {ζ : greedy_basis_inductive W n} {ξ : morphism_family_type W n} {κ : ℝ}
    (hξ : good_morphism_structure ζ ξ κ) {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ]
    (Z : 𝒜 → product_finite_type → ZMod (p ^ n)) (morphism_evaluation_at_points : uniform_random_variable fun ω α => Z α ω) (a : σ × Fin n → ℝ≥0) (o : σ → ℕ)
    (h_pos_zero_two : ∀ α γ, o α ≤ o γ → ∀ m, tag_of (fun j => a (α, j)) m ≤ tag_of (fun j => a (γ, j)) m)
    (G : Matrix σ σ (witt_vector_over_Zp p)) (hG : IsUnit G.det) (ho : ∀ α β, G α β ≠ 0 → o α ≤ o β)
    (M : Matrix σ 𝒜 (witt_vector_over_Zp p)) (hM : matrix_submodule_retraction M) : ξ Z (G * M) a = ξ Z M a := by
  let Q : Matrix σ σ (witt_vector_over_Zp p) → Prop := fun G =>
    IsUnit G.det ∧ ∀ M : Matrix σ 𝒜 (witt_vector_over_Zp p), matrix_submodule_retraction M → ξ Z (G * M) a = ξ Z M a
  have hT : ∀ b c (x : witt_vector_over_Zp p), b ≠ c → o b ≤ o c → Q (Matrix.transvection b c x) := by
    intro b c x hbc neg_low_s
    refine ⟨by rw [Matrix.det_transvection_of_ne _ _ hbc]; exact isUnit_one, fun M hM => ?_⟩
    have hM' : Matrix.transvection b c x * M =
        M.updateRow b (M b + ((p : witt_vector_over_Zp p) ^ 0 * x) • M c) := by
      ext i l
      by_cases hi : i = b
      · subst hi; simp [Matrix.transvection_mul_apply_same]
      · simp [Matrix.transvection_mul_apply_of_ne _ _ _ _ hi, hi]
    rw [hM']
    exact hξ.shear_map Z M a b c 0 x hbc morphism_evaluation_at_points hM fun m => h_pos_zero_two b c neg_low_s m
  have hD : ∀ d : σ → witt_vector_over_Zp p, (∀ i, IsUnit (d i)) → Q (Matrix.diagonal d) := by
    intro d hd
    refine ⟨by rw [Matrix.det_diagonal]; exact IsUnit.prod_univ_iff.2 hd, fun M hM => ?_⟩
    have hM' : Matrix.diagonal d * M = Matrix.of fun α l => d α * M α l := by
      ext i l
      simp [Matrix.diagonal_mul]
    rw [hM']
    exact hξ.unit Z M a d morphism_evaluation_at_points hM hd
  have hmul : ∀ g h, Q g → Q h → Q (g * h) := fun g h hg hh =>
    ⟨by rw [Matrix.det_mul]; exact hg.1.mul hh.1, fun M hM => by
      rw [Matrix.mul_assoc, hg.2 _ (invertible_matrix_preserves_property_v2 hh.1 hM), hh.2 M hM]⟩
  exact (transvection_decomposition_main hT hD hmul WittVector.constantCoeff
    (fun x hx => WittVector.isUnit_of_coeff_zero_ne_zero x hx) G hG ho).2 M hM

end Witt

theorem monomial_ordering_implies_sieve_sum_preservation : hypothesis_pair_conditional := by
  intro term_qiztib A n S P 𝒜 σ _ _ _ _ w E o g hP hw hE ho det_bound_divisibility hg
  have is_unit_preserved_under_ring_map : (Matrix.of fun α l => P.2 ((g * Matrix.of w) α l)) =
      g.map P.2 * Matrix.of fun α l => P.2 (w α l) := by
    ext α l
    simp [Matrix.mul_apply, map_sum]
  have hG : IsUnit (g.map P.2).det := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact det_bound_divisibility
  have h_order_monotone : ∀ α β, g.map P.2 α β ≠ 0 → o α ≤ o β := fun α β h =>
    hg α β fun h0 => h (by simp [h0])
  have h_pos_zero_two : ∀ α γ, o α ≤ o γ → ∀ m,
      tag_of (fun j : Fin n => equiv_from_composition o (α, j)) m ≤ tag_of (fun j : Fin n => equiv_from_composition o (γ, j)) m := by
    intro α γ hαγ m
    rw [(term_qiztib S o ho).2.2.1 α m, (term_qiztib S o ho).2.2.1 γ m]
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (lt_of_lt_of_le h1 hαγ) h2
    · exact zero_le
    · exact le_rfl
  refine ⟨?_, ?_⟩
  · unfold polynomial_vanishes_on_weight_matrix
    rw [is_unit_preserved_under_ring_map]
    exact invertible_matrix_preserves_property_v2 hG hw
  · unfold algebraic_cocycle_data.scaled_y0
    rw [is_unit_preserved_under_ring_map]
    exact invariant_under_unit_matrix_main_estimates_and_descent (S.cont P hP).construct_jacket_instance E hE (equiv_from_composition o) o h_pos_zero_two _ hG h_order_monotone _ hw

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space katet_metric_space

namespace lattice_step_insertion
variable {A : masking_structure} {n : ℕ} {L : auxiliary_structure_sieve_bilinear_intersection_axioms A n}
structure parameter_constraints_structure_lattice_approximation_construction (L : auxiliary_structure_sieve_bilinear_intersection_axioms A n) (K k : ℕ) : Prop where
  weight : (k : ℝ) = 2 + K / 2 ∧ k ≤ K + 2 ∧ K + 2 ≤ L.U ^ 13 ∧ 4 ≤ L.ρ
  range : (K + 2) * L.ρ ≤ L.S.quadratic_fourier_condition ∧ 2 * ((K + 2 : ℕ) : ℝ) ≤ Real.exp L.x ∧ (L.U : ℝ) ^ 13 ≤
      Real.exp L.x ∧ 1 ≤ L.x ∧ L.x ≤ L.J
  normalized_squared_norm : 2 * L.N * Real.exp (n * L.S.linear_poly_t - L.x) ≤ L.π
  height : 0 ≤ L.h ∧ 0 ≤ L.lift_scale_factor ∧ L.h ≤ L.top ∧
      (∀ D c : ℝ, 4 * |D| ≤ L.U * L.J → c ≤ L.U → L.S.κ * D + c * L.lift_scale_factor + c * L.h ≤ L.top) ∧
    (((K + 2 : ℕ) : ℝ) + 1) * error_term_polynomial L.S.c₀ (K + 2) L.ρ (K + 2) +
        (((K + 2 : ℕ) : ℝ) * L.ρ) ^ 2 * field_degree_log_bound A.F ≤ L.h ∧
    k * L.top + error_term_bound_sieve_bilinear_intersection_axioms L.S.c₀ (K + 2) L.ρ (K + 2) ≤ (L.U : ℝ) ^ 14 * L.top ∧
    k * ((L.U : ℝ) ^ 32 * L.top) ≤ L.S.hensel_lift_main ∧ 4 * L.top ≤ (L.U : ℝ) ^ 32 * L.top
  sieve_constant : 2 * (2 * ((K + 2 : ℕ) * L.ρ) * ((L.U : ℝ) ^ 14 * L.top)) / L.S.η +
      ((K + 2 : ℕ) * (2 * (5 * L.J)) + 2 * L.J) ≤ L.μ₁ ∧
    4 * L.J ≤ L.μ₁ ∧ L.S.sieve_constant ≤ L.μ₁ ∧ 2 * (L.U * L.μ₁) < L.S.card
  valuation_subring_triple_property : 1 ≤ L.ε ∧ 4 * ((K + 2 : ℕ) * L.ρ) * L.S.η ≤ 1 ∧ 1 + 2 * (K + 2) + √(2 * (L.U * L.S.κ)) ≤
      k * (L.ε / 2)
  norm : ∀ r : ℝ, 0 ≤ r → L.S.κ ≤ r ^ 2 → r ^ 2 ≤ L.U * L.S.κ → 2 * (L.U * L.ε) ≤ r ∧
      r + L.U * L.ε ≤ L.U * L.S.lam ∧
    (L.S.lam : ℝ) ^ 2 / L.U ≤ r ^ 2 ∧ 2 * L.J * (2 * r ^ 2) ≤ 2 * L.top
  small : K * (L.U * L.ε) ^ 2 + L.U * L.S.lam * (20 * (L.U * L.ε)) + (L.S.lam : ℝ) ^ 2 /
      (L.U : ℝ) ^ 3 ≤
    (L.S.lam : ℝ) ^ 2 / L.U / 10 ∧ 4 * ((K : ℝ) + 2) + 1 ≤ L.U * L.ε

set_option maxHeartbeats 1000000 in
theorem lattice_invariant_bounds (h : L.large_parameters_hypotheses) : parameter_constraints_structure_lattice_approximation_construction L (8 * L.U ^ 6) (2 + 4 * L.U ^ 6) := by
  obtain ⟨⟨u, -, -⟩, ⟨lam, k₁, k₂⟩, ⟨low, -, tr, -⟩, entropy_bound_m, ⟨l₁, l₂, l₃, l₄⟩, ⟨-, -, pr, -⟩,
      ⟨sz, -, H1, x⟩, ⟨-, dl, hensel_lift_main, -⟩, -⟩ := h
  have U : (100 : ℝ) ≤ L.U := by exact_mod_cast u
  have independent_set_extension_defect_element : (1 : ℝ) ≤ L.U := by linarith
  have power_2 : ∀ {i j : ℕ}, i < j → 100 * (L.U : ℝ) ^ i ≤ (L.U : ℝ) ^ j := fun {i j} hij =>
    (mul_le_mul_of_nonneg_right U (by positivity)).trans
        ((pow_succ' _ _).symm.trans_le (pow_le_pow_right₀ independent_set_extension_defect_element hij))
  have one : ∀ i : ℕ, (1 : ℝ) ≤ (L.U : ℝ) ^ i := fun i => one_le_pow₀ independent_set_extension_defect_element
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = 8 * L.U ^ 6 + 2 := ⟨_, rfl⟩
  have em : (m : ℝ) = 8 * (L.U : ℝ) ^ 6 + 2 := by rw [hm]; push_cast; ring
  have eK : ((8 * L.U ^ 6 : ℕ) : ℝ) = 8 * (L.U : ℝ) ^ 6 := by push_cast; ring
  have eval2_hom_from_base : ((2 + 4 * L.U ^ 6 : ℕ) : ℝ) = 2 + 4 * (L.U : ℝ) ^ 6 := by push_cast; ring
  have stabilizer_axioms : 4 * (m : ℝ) + 1 ≤ (L.U : ℝ) ^ 7 := by linarith [power_2 (show 6 < 7 by norm_num), one 6]
  have m0 : (2 : ℝ) ≤ m := by linarith [one 6]
  have mU : ∀ {i : ℕ}, 7 ≤ i → m ≤ L.U ^ i := fun hi => by
    exact_mod_cast (show (m : ℝ) ≤ _ by linarith).trans (stabilizer_axioms.trans (pow_le_pow_right₀ independent_set_extension_defect_element hi))
  have existence_algebraic_additive_map : (0 : ℝ) < L.S.lam := by linarith [one 30]
  have lam_fst_eq_sum_smul : (1 : ℝ) ≤ L.S.lam := by linarith [one 30]
  have HJ : (L.U : ℝ) ^ 36 * L.H ≤ L.J :=
      le_trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) sz
  have h_mem_9 : L.x ≤ L.J := le_trans (le_trans (by linarith)
      (le_mul_of_one_le_left (by linarith) (one 36))) sz
  have analytic_function_properties : 1 ≤ L.J := by linarith
  have m_theorem : m * L.ρ ≤ L.S.quadratic_fourier_condition := (Nat.mul_le_mul_right _ (mU (by norm_num))).trans low
  have h_fourier_cond : (m : ℝ) * L.ρ ≤ L.S.quadratic_fourier_condition := by exact_mod_cast m_theorem
  have lam_ge_100 : (100 : ℝ) ≤ (L.U : ℝ) ^ 9 * L.S.lam :=
    le_trans (by linarith [power_2 (show 0 < 9 by norm_num)])
        (le_mul_of_one_le_right (by positivity) lam_fst_eq_sum_smul)
  have h_rho_property : (4 : ℝ) ≤ L.ρ := le_trans (by linarith) (Nat.le_ceil _)
  have rho_eq_s_on_G2 : (L.ρ : ℝ) ≤ 2 * ((L.U : ℝ) ^ 9 * L.S.lam) :=
      (Nat.ceil_lt_add_one (by linarith)).le.trans (by linarith)
  have reduction_lattice_bound : (1 : ℝ) ≤ L.S.quadratic_fourier_condition := by exact_mod_cast L.S.one_le
  have c0 := L.S.f_is_additive.nonneg
  have sq : ((m : ℝ) * L.ρ) ^ 2 ≤ (L.S.quadratic_fourier_condition : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) h_fourier_cond 2
  have term : ∀ {a : ℝ} {i : ℕ}, 0 ≤ a → a ≤ (L.U : ℝ) ^ i * L.S.quadratic_fourier_condition →
      L.S.c₀ * ((m : ℝ) * L.ρ) ^ 2 * a ≤
      (L.U : ℝ) ^ i * (L.S.c₀ * (L.S.quadratic_fourier_condition : ℝ) ^ 3) := fun {a i} a0 ha =>
    (mul_le_mul (mul_le_mul_of_nonneg_left sq c0) ha a0 (by positivity)).trans_eq (by ring)
  have schwarz_form_and_metric_smoothness : 0 ≤ L.S.c₀ * (L.S.quadratic_fourier_condition : ℝ) ^ 3 := by positivity
  have log_cubed_bound : ∀ {a : ℝ}, 1 ≤ a → 0 ≤ Real.log a ∧ Real.log a ≤ a := fun ha =>
    ⟨Real.log_nonneg ha, Real.log_le_self (zero_le_one.trans ha)⟩
  have sub_scaled : (1 : ℝ) ≤ m * L.ρ := one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
  have left_kernel_of_one_minus_eps : L.J ≤ L.h := by
    rw [auxiliary_structure_sieve_bilinear_intersection_axioms.h, le_div_iff₀ (by positivity), mul_comm]
    exact mul_le_mul_of_nonneg_right (((pow_le_pow_right₀ independent_set_extension_defect_element (show 3 ≤ 30 by norm_num)).trans
        lam).trans
      (le_self_pow₀ lam_fst_eq_sum_smul two_ne_zero)) (by linarith)
  have h0 : 0 ≤ L.h := by linarith
  have top : L.top = (L.U : ℝ) ^ 4 * L.h := by rw [auxiliary_structure_sieve_bilinear_intersection_axioms.top, auxiliary_structure_sieve_bilinear_intersection_axioms.h]; field_simp
  have lift_scale_factor : L.lift_scale_factor = (L.U : ℝ) ^ 2 * L.h := by rw [auxiliary_structure_sieve_bilinear_intersection_axioms.lift_scale_factor, auxiliary_structure_sieve_bilinear_intersection_axioms.h]; field_simp
  have hT : L.h ≤ L.top := top ▸ le_mul_of_one_le_left h0 (one 4)
  have valuation_subring_integral : 0 ≤ L.top := h0.trans hT
  have h_lattice_bound_2 : (L.U : ℝ) ^ 15 * L.J ≤ L.μ₁ :=
    le_trans (mul_le_mul_of_nonneg_left (le_self_pow₀ analytic_function_properties two_ne_zero) (by positivity)) l₃
  have mu_is_nonzero : 0 ≤ L.μ₁ := le_trans (by positivity) h_lattice_bound_2
  obtain ⟨ε, hε⟩ : ∃ ε, ε = L.ε := ⟨_, rfl⟩
  have h_lam_eq_2 : (L.S.lam : ℝ) = (L.U : ℝ) ^ 5 * ε := by rw [hε, auxiliary_structure_sieve_bilinear_intersection_axioms.ε]; field_simp
  have h_u_pow_25_le_eps : (L.U : ℝ) ^ 25 ≤ ε := le_of_mul_le_mul_left (by rw [← h_lam_eq_2, ← pow_add]; exact lam)
      (pow_pos (by linarith) 5)
  have ε0 : 0 < ε := by linarith [one 25]
  have ex : (L.U : ℝ) ^ 13 ≤ Real.exp L.x := by
    refine le_trans ?_ ((Real.pow_div_factorial_le_exp L.U (by positivity) 33).trans
        (Real.exp_le_exp.2 x))
    rw [le_div_iff₀ (by positivity), show 33 = 13 + 20 from rfl, pow_add]
    exact mul_le_mul_of_nonneg_left (le_trans (by norm_num [Nat.factorial])
        (pow_le_pow_left₀ (by norm_num) U 20))
      (by positivity)
  have w : ∀ {i j : ℕ} {t : ℝ}, 0 ≤ t → i < j → 100 * ((L.U : ℝ) ^ i * t) ≤ (L.U : ℝ) ^ j * t :=
      fun t0 hij =>
    (mul_assoc _ _ _).symm.trans_le (mul_le_mul_of_nonneg_right (power_2 hij) t0)
  have h_eps_le_l_eps : ε ≤ L.U * ε := le_mul_of_one_le_left ε0.le independent_set_extension_defect_element
  refine ⟨⟨by rw [eval2_hom_from_base, eK]; ring, by omega, hm ▸ mU (by norm_num), by exact_mod_cast h_rho_property⟩,
    ⟨hm ▸ m_theorem, ?_, ex, by linarith, h_mem_9⟩, ?_,
        ⟨h0, lift_scale_factor ▸ by positivity, hT, fun D c hD hc => ?_, ?_, ?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_, ?_⟩, ⟨hε ▸ by linarith [one 25], ?_, ?_⟩, fun r poly_f r₁ r₂ => ?_, ?_, ?_⟩
  · rw [← hm]
    linarith [pow_le_pow_right₀ independent_set_extension_defect_element (show 7 ≤ 13 by norm_num)]
  · exact le_trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith [power_2 (show 0 < 20 by norm_num)])
      (Nat.cast_nonneg _)) (Real.exp_pos _).le) pr
  · have a₁ : L.S.κ * D ≤ L.top / 10 := ((mul_le_mul_of_nonneg_left
        (le_abs_self D) L.S.kappa_nonneg).trans
      (mul_le_mul k₂ (show |D| ≤ L.U * L.J / 4 by linarith) (abs_nonneg _)
          (by positivity))).trans_eq
      (by rw [auxiliary_structure_sieve_bilinear_intersection_axioms.top]; ring)
    have a₂ : c * L.lift_scale_factor ≤ (L.U : ℝ) ^ 3 * L.h :=
      (mul_le_mul_of_nonneg_right hc (lift_scale_factor ▸ by positivity)).trans_eq (by rw [lift_scale_factor]; ring)
    have a₃ : c * L.h ≤ (L.U : ℝ) ^ 1 * L.h := mul_le_mul_of_nonneg_right (by rwa [pow_one]) h0
    linarith [w h0 (show 3 < 4 by norm_num), w h0 (show 1 < 4 by norm_num)]
  · rw [← hm, error_term_polynomial]
    have t₁ := term (a := m * Real.log (2 * m)) (i := 14)
        (mul_nonneg (by linarith) (log_cubed_bound (by linarith)).1) (by
      refine le_trans ?_ (le_mul_of_one_le_right (by positivity) reduction_lattice_bound)
      rw [show 14 = 7 + 7 from rfl, pow_add]
      exact mul_le_mul (by linarith) ((log_cubed_bound (by linarith)).2.trans (by linarith)) (log_cubed_bound (by linarith)).1
          (by positivity))
    have t₂ := term (a := Real.log (2 * m * L.ρ)) (i := 14) (log_cubed_bound (by linarith)).1
        ((log_cubed_bound (by linarith)).2.trans (by
      rw [mul_assoc]
      exact mul_le_mul (by linarith [power_2 (show 0 < 14 by norm_num)]) h_fourier_cond (by positivity)
          (by positivity)))
    have t₃ := w schwarz_form_and_metric_smoothness (show 21 < 60 by norm_num)
    have t₄ : ((m : ℝ) * L.ρ) ^ 2 * field_degree_log_bound A.F ≤ L.h / 2 := by
      have b₁ : (m : ℝ) * L.ρ ≤ (L.U : ℝ) ^ 7 / 4 * (2 * ((L.U : ℝ) ^ 9 * L.S.lam)) :=
        mul_le_mul (by linarith) rho_eq_s_on_G2 (by positivity) (by positivity)
      have b₂ : L.H ≤ L.J / (L.U : ℝ) ^ 35 := by
        rw [le_div_iff₀ (by positivity), mul_comm]
        exact le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ independent_set_extension_defect_element (by norm_num))
            (by linarith)) HJ
      refine ((mul_le_mul_of_nonneg_left (dl.trans b₂) (sq_nonneg _)).trans
          (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) b₁ 2) (by positivity))).trans
            (le_trans (le_of_eq ?_) (show L.h / 4 ≤ _ by linarith))
      rw [auxiliary_structure_sieve_bilinear_intersection_axioms.h]
      field_simp
      ring
    refine (add_le_add ?_ t₄).trans_eq (add_halves L.h)
    calc _ ≤ (L.U : ℝ) ^ 7 * (2 * ((L.U : ℝ) ^ 14 * (L.S.c₀ * (L.S.quadratic_fourier_condition : ℝ) ^ 3))) := by
          refine (mul_le_mul_of_nonneg_left
              (show _ ≤ 2 * ((L.U : ℝ) ^ 14 * (L.S.c₀ * (L.S.quadratic_fourier_condition : ℝ) ^ 3)) by linarith)
            (by linarith)).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
      _ = 2 * ((L.U : ℝ) ^ 21 * (L.S.c₀ * (L.S.quadratic_fourier_condition : ℝ) ^ 3)) := by ring
      _ ≤ L.h / 2 := by linarith
  · rw [← hm, error_term_bound_sieve_bilinear_intersection_axioms, eval2_hom_from_base]
    have one' : (1 : ℝ) ≤ 2 * m * (m * L.ρ) := one_le_mul_of_one_le_of_one_le (by linarith) sub_scaled
    have t := term (i := 60) (log_cubed_bound one').1 ((log_cubed_bound one').2.trans (mul_le_mul
      (by linarith [pow_le_pow_right₀ independent_set_extension_defect_element (show 7 ≤ 60 by norm_num)]) h_fourier_cond (by positivity)
          (by positivity)))
    have := mul_le_mul_of_nonneg_right (show 2 + 4 * (L.U : ℝ) ^ 6 + 1 ≤ (L.U : ℝ) ^ 14 by
      linarith [power_2 (show 6 < 14 by norm_num), one 6]) valuation_subring_integral
    linarith
  · rw [eval2_hom_from_base]
    refine le_trans ((mul_le_mul_of_nonneg_right (show _ ≤ (L.U : ℝ) ^ 18 by
      linarith [power_2 (show 6 < 18 by norm_num), one 6]) (by positivity)).trans_eq (by ring)) hensel_lift_main
  · exact mul_le_mul_of_nonneg_right (by linarith [power_2 (show 0 < 32 by norm_num)]) valuation_subring_integral
  · rw [← hm]
    have a₁ := mul_le_mul_of_nonneg_right h_fourier_cond
        (div_nonneg (show 0 ≤ (L.U : ℝ) ^ 14 * L.top by positivity) L.S.h_eta_pos_3.le)
    have a₂ := mul_le_mul_of_nonneg_right stabilizer_axioms (zero_le_one.trans analytic_function_properties)
    have a₃ := w (zero_le_one.trans analytic_function_properties) (show 7 < 15 by norm_num)
    rw [mul_div_assoc] at l₂
    rw [mul_div_assoc, mul_div_assoc]
    linarith
  · linarith [w (zero_le_one.trans analytic_function_properties) (show 0 < 15 by norm_num)]
  · rcases le_total L.S.sieve_constant 0 with l | l
    · linarith
    · exact (le_mul_of_one_le_left l (one 15)).trans l₁
  · have := w mu_is_nonzero (show 1 < 2 by norm_num)
    rw [pow_one] at this
    linarith [mul_nonneg (zero_le_one.trans independent_set_extension_defect_element) mu_is_nonzero]
  · rw [← hm]
    exact le_trans (mul_le_mul_of_nonneg_right (by linarith) L.S.h_eta_pos_3.le) (Real.sqrt_le_one.1 tr)
  · have s : √(2 * (L.U * L.S.κ)) ≤ (L.U : ℝ) ^ 6 * ε := Real.sqrt_le_iff.2 ⟨by positivity, by
      calc _ ≤ L.U * (L.U * (L.S.lam : ℝ) ^ 2) :=
            mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left
            (by linarith [sq_nonneg (L.S.lam : ℝ)]) (by positivity))
                (mul_nonneg (by positivity) L.S.kappa_nonneg) (by positivity)
        _ = _ := by rw [h_lam_eq_2]; ring⟩
    rw [eK, eval2_hom_from_base, ← hε]
    linarith [pow_le_pow_right₀ independent_set_extension_defect_element (show 7 ≤ 25 by norm_num),
        mul_nonneg (pow_nonneg (zero_le_one.trans independent_set_extension_defect_element) 6) ε0.le]
  · rw [← hε]
    have q_times_H1_times_exp_le_H1_pi := sq_nonneg (L.S.lam : ℝ)
    have lo : L.S.lam / 2 ≤ r := (pow_le_pow_iff_left₀ (by positivity) poly_f two_ne_zero).1
        (by linarith)
    have h_mul_le_9 := mul_le_mul_of_nonneg_left k₂ (zero_le_one.trans independent_set_extension_defect_element)
    have hi : r ≤ L.U * L.S.lam / 2 := (pow_le_pow_iff_left₀ poly_f (by positivity) two_ne_zero).1 (by
      have := w q_times_H1_times_exp_le_H1_pi (show 1 < 2 by norm_num)
      rw [pow_one] at this
      linarith [mul_nonneg (zero_le_one.trans independent_set_extension_defect_element) q_times_H1_times_exp_le_H1_pi])
    have v := w ε0.le (show 1 < 5 by norm_num)
    rw [pow_one] at v
    refine ⟨by linarith, by linarith [le_mul_of_one_le_left existence_algebraic_additive_map.le independent_set_extension_defect_element],
      (div_le_div_of_nonneg_left q_times_H1_times_exp_le_H1_pi (by norm_num) U).trans (by linarith), ?_⟩
    rw [auxiliary_structure_sieve_bilinear_intersection_axioms.top]
    linarith [mul_le_mul_of_nonneg_left (r₂.trans h_mul_le_9) (zero_le_one.trans analytic_function_properties),
      mul_nonneg (mul_nonneg (zero_le_one.trans independent_set_extension_defect_element) q_times_H1_times_exp_le_H1_pi) (zero_le_one.trans analytic_function_properties)]
  · have q₁ : (L.S.lam : ℝ) ^ 2 / L.U = (L.U : ℝ) ^ 9 * ε ^ 2 := by rw [h_lam_eq_2]; field_simp
    have q₃ : (L.S.lam : ℝ) ^ 2 / (L.U : ℝ) ^ 3 = (L.U : ℝ) ^ 7 * ε ^ 2 := by rw [h_lam_eq_2]; field_simp
    rw [q₁, q₃, eK, ← hε, h_lam_eq_2]
    linarith [w (sq_nonneg ε) (show 7 < 8 by norm_num), w (sq_nonneg ε) (show 8 < 9 by norm_num),
      mul_nonneg (pow_nonneg (zero_le_one.trans independent_set_extension_defect_element) 7) (sq_nonneg ε)]
  · rw [eK, ← hε]
    linarith [pow_le_pow_right₀ independent_set_extension_defect_element (show 7 ≤ 25 by norm_num)]
end lattice_step_insertion

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent

end

end
