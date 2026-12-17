import Proofs.prime_ideal_norm_valuation
import Proofs.kernel_matrix_factorization
import Proofs.submodule_stability_eigenvalue

open scoped Kronecker
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant NumberField Module Matrix rank_preservation

namespace basis_change_frobenius_matrix

variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] (ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽))

theorem basis_change_identity_matrix {K : Type} [Field K] {ι : Type} [Fintype ι] [DecidableEq ι] (c : 𝓞 𝔽) :
    matrix_map_int_to_ring K (left_mul_matrix_block_algebraic_number_theory_minkowski_2 ω (c • (1 : Matrix ι ι (𝓞 𝔽)))) = (1 : Matrix ι ι K) ⊗ₖ left_mul_matrix_over_K ω c := by
  ext ⟨k, a⟩ ⟨i, j⟩
  by_cases h : k = i
  · subst h
    simp [left_mul_matrix_block_algebraic_number_theory_minkowski_2, matrix_map_int_to_ring, left_mul_matrix_over_K, Matrix.one_apply]
  · simp [left_mul_matrix_block_algebraic_number_theory_minkowski_2, matrix_map_int_to_ring, left_mul_matrix_over_K, Matrix.one_apply, h]

theorem matrix_det_basis_change {b : Basis (Fin (finrank ℚ 𝔽)) ℚ 𝔽} (hb : ∀ j, b j = ω j) {ι κ : Type} [Fintype ι]
    [Fintype κ] (t : Matrix κ ι (𝓞 𝔽)) : left_mul_matrix_block_algebraic_number_theory_minkowski_2 b (matrix_map_algebra_map_algebraic_number_theory_minkowski_2 t) = matrix_map_int_to_ring ℚ (left_mul_matrix_block_algebraic_number_theory_minkowski_2 ω t) := by
  ext ⟨k, a⟩ ⟨i, j⟩
  simp only [left_mul_matrix_block_algebraic_number_theory_minkowski_2, matrix_map_algebra_map_algebraic_number_theory_minkowski_2, matrix_map_int_to_ring, Matrix.of_apply, Matrix.map_apply, Algebra.leftMulMatrix_eq_repr_mul, hb]
  set y := t k i * ω j
  have hy : algebraMap (𝓞 𝔽) 𝔽 y = ∑ c, ((ω.repr y c : ℤ) : ℚ) • b c := by
    conv_lhs => rw [← ω.sum_repr y]
    simp [map_sum, hb, Int.cast_smul_eq_zsmul]
  have hy' : (algebraMap (𝓞 𝔽) 𝔽 (t k i)) * (ω j : 𝔽) = algebraMap (𝓞 𝔽) 𝔽 y := by simp [y]
  rw [hy', hy]
  simp [map_sum, Finsupp.single_apply]

theorem ring_hom_expansion_in_basis {K : Type} [Field K] (τ : 𝓞 𝔽 →+* K) (x : 𝓞 𝔽) :
    τ x = ∑ l, ((ω.repr x l : ℤ) : K) * τ (ω l) := by
  conv_lhs => rw [← ω.sum_repr x]
  simp [map_sum, zsmul_eq_mul]

theorem frobenius_conjugation_identity {K : Type} [Field K] (P : ℕ) [Fact P.Prime] [CharP K P] (τ : 𝓞 𝔽 →+* K) (f : ℕ)
    (c : 𝓞 𝔽) : power_tower_matrix P ω τ f * left_mul_matrix_over_K (K := K) ω c =
      diagonal (fun i : Fin f => τ c ^ P ^ (i : ℕ)) * power_tower_matrix P ω τ f := by
  refine Matrix.ext fun i j => ?_
  rw [diagonal_mul, Matrix.mul_apply]
  simp only [power_tower_matrix, left_mul_matrix_over_K, Matrix.of_apply, Matrix.map_apply, Algebra.leftMulMatrix_eq_repr_mul]
  rw [← mul_pow, ← map_mul, ring_hom_expansion_in_basis ω τ (c * ω j)]
  rw [← iterateFrobenius_def (R := K) (p := P), map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [RingHom.map_mul (iterateFrobenius K P i), map_intCast, iterateFrobenius_def, mul_comm]

end basis_change_frobenius_matrix

open basis_change_frobenius_matrix in
theorem trivial_word_implies_surjectivity_main : trivial_word_implies_surjectivity_algebraic_number_theory_minkowski_2 := by
  intro hprime eval2_homogeneous_scaling_compatible_embedding_lifting A 𝔽 _ _ ω E h_coeff_product π ι _ S
  classical
  obtain ⟨P, h_pi⟩ := π
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
  set τ : 𝓞 𝔽 →+* algebraic_closure_zmod P := Pair.project_x ⟨P, h_pi⟩ with hτ
  have hP : ((P : ℕ) : 𝓞 𝔽) ∉ RingHom.ker τ ^ 2 := (hprime 𝔽 P).1 h_pi
  obtain ⟨f, rational_in_zmultiples_implies_zero, hf⟩ := quotient_card_is_power_of_p (P : ℕ) τ
  obtain ⟨a, b, ha0, corollary_Q, comm_cond, hva, hvb, kernel_decomp_last⟩ := kernel_decomposition_elements (P : ℕ) τ hf hP
  obtain ⟨C, hC⟩ := kernel_element_matrix_factorization (P : ℕ) ω τ hf kernel_decomp_last
  set V := power_tower_matrix (P : ℕ) ω τ f with hV
  set X := A.red P (E.st.e ι S) with hX
  have smul_le : ∀ c : 𝓞 𝔽, S.map (matrix_map_algebra_map_algebraic_number_theory_minkowski_2 (c • (1 : Matrix ι ι (𝓞 𝔽)))) ≤ S := by
    intro c
    rintro _ ⟨x, hx, rfl⟩
    have e : matrix_map_algebra_map_algebraic_number_theory_minkowski_2 (c • (1 : Matrix ι ι (𝓞 𝔽))) = (algebraMap (𝓞 𝔽) 𝔽 c) • (1 : Matrix ι ι 𝔽) := by
      ext k i
      by_cases h : k = i <;> simp [matrix_map_algebra_map_algebraic_number_theory_minkowski_2, h]
    rw [e, matrix_toLin_smul_apply, mulVec_one_x]
    exact Submodule.smul_mem _ _ hx
  have smul_eq : ∀ c : 𝓞 𝔽, c ≠ 0 → S.map (matrix_map_algebra_map_algebraic_number_theory_minkowski_2 (c • (1 : Matrix ι ι (𝓞 𝔽)))) = S := by
    intro c hc
    refine le_antisymm (smul_le c) fun x hx => ?_
    have hc' : algebraMap (𝓞 𝔽) 𝔽 c ≠ 0 := by simpa using hc
    have e : matrix_map_algebra_map_algebraic_number_theory_minkowski_2 (c • (1 : Matrix ι ι (𝓞 𝔽))) = (algebraMap (𝓞 𝔽) 𝔽 c) • (1 : Matrix ι ι 𝔽) := by
      ext k i
      by_cases h : k = i <;> simp [matrix_map_algebra_map_algebraic_number_theory_minkowski_2, h]
    refine ⟨(algebraMap (𝓞 𝔽) 𝔽 c)⁻¹ • x, Submodule.smul_mem _ _ hx, ?_⟩
    rw [e, matrix_toLin_smul_apply, mulVec_one_x, smul_smul, mul_inv_cancel₀ hc', one_smul]
  have valuation_lt_iff_exists_z : ∀ c : 𝓞 𝔽, A.red P ((E.st.e ι S).map (matrix_map_int_to_ring ℚ (left_mul_matrix_block_algebraic_number_theory_minkowski_2 ω (c • (1 : Matrix ι ι (𝓞 𝔽)))))) =
      A.red P (E.st.e ι (S.map (matrix_map_algebra_map_algebraic_number_theory_minkowski_2 (c • (1 : Matrix ι ι (𝓞 𝔽)))))) := by
    intro c
    rw [E.st.map, matrix_det_basis_change ω E.b_eq]
  have hstab : ∀ c, filter_structure_shift_lift_convexity X (left_mul_matrix_over_K ω c) := by
    intro c
    rw [filter_structure_shift_lift_convexity, ← basis_change_identity_matrix]
    refine (A.transfer_map_matrix_compatibility P _ _).1.trans ?_
    rw [valuation_lt_iff_exists_z]
    exact (A.red P).monotone (OrderHomClass.mono (E.st.e ι) (smul_le c))
  have h_log_cubed_bound_2 : ∀ c : 𝓞 𝔽, c ≠ 0 → finite_strict_complete_distance.log_cubed_bound X - finite_strict_complete_distance.log_cubed_bound (X.map ((1 : Matrix ι ι (algebraic_closure_zmod P)) ⊗ₖ left_mul_matrix_over_K ω c)) ≤
      (padicValInt P (Algebra.norm ℤ c) : ℝ) * finite_strict_complete_distance.log_cubed_bound S := by
    intro c hc
    have h2 := (A.transfer_map_matrix_compatibility P (left_mul_matrix_block_algebraic_number_theory_minkowski_2 ω (c • (1 : Matrix ι ι (𝓞 𝔽)))) (E.st.e ι S)).2
    rw [valuation_lt_iff_exists_z, smul_eq c hc, basis_change_identity_matrix] at h2
    have hidx := eval2_homogeneous_scaling_compatible_embedding_lifting A 𝔽 ω E P ι S c trivial hc
    have h3 : (A.res P).M.rel X (X.map ((1 : Matrix ι ι (algebraic_closure_zmod P)) ⊗ₖ left_mul_matrix_over_K ω c)) ≤
        ENNReal.ofReal ((padicValInt P (Algebra.norm ℤ c) : ℝ) * finite_strict_complete_distance.log_cubed_bound S) := h2.trans hidx.le
    have hsplit := (A.res P).M.rel_add (A := X) (B := X.map ((1 : Matrix ι ι (algebraic_closure_zmod P)) ⊗ₖ left_mul_matrix_over_K ω c))
      (C := ⊥) bot_le (hstab c)
    have hlg : finite_strict_complete_distance.log_cubed_bound X = ((A.res P).M.rel X (X.map ((1 : Matrix ι ι (algebraic_closure_zmod P)) ⊗ₖ left_mul_matrix_over_K ω c))).toReal +
        finite_strict_complete_distance.log_cubed_bound (X.map ((1 : Matrix ι ι (algebraic_closure_zmod P)) ⊗ₖ left_mul_matrix_over_K ω c)) := by
      rw [finite_strict_complete_distance.log_cubed_bound, hsplit, ENNReal.toReal_add (finite_strict_complete_distance.rank_relation_finite _ _) (finite_strict_complete_distance.rank_relation_finite _ _)]
      rfl
    have hnn : 0 ≤ (padicValInt P (Algebra.norm ℤ c) : ℝ) * finite_strict_complete_distance.log_cubed_bound S :=
      mul_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg
    linarith [ENNReal.toReal_le_of_le_ofReal hnn h3]
  have h_log_cubed_eq_2 : finite_strict_complete_distance.log_cubed_bound X = (finrank ℚ 𝔽 : ℝ) * finite_strict_complete_distance.log_cubed_bound S := by
    rw [hX, A.preserves_lattice_configuration_box_element, E.st.log_cubed_bound, Fintype.card_fin]
  have h_log_bound_nonneg : 0 ≤ finite_strict_complete_distance.log_cubed_bound S := ENNReal.toReal_nonneg
  have height_bound_bilinear : ∀ i : ℕ, finite_strict_complete_distance.log_cubed_bound (X.map (block_diagonal_matrix_matrix_step_filtration_foundations ι (fun j => τ (ω j) ^ (P : ℕ) ^ i))) =
      finite_strict_complete_distance.log_cubed_bound (X.map (embedding_matrix ω ⟨P, h_pi⟩ ι)) := by
    intro i
    induction i with
    | zero =>
      congr 2
      ext k p
      simp [block_diagonal_matrix_matrix_step_filtration_foundations, embedding_matrix, hτ]
    | succ i ih =>
      rw [← ih, ← h_coeff_product P (block_diagonal_matrix_matrix_step_filtration_foundations ι (fun j => τ (ω j) ^ (P : ℕ) ^ i)) (E.st.e ι S)]
      congr 2
      ext k p
      simp only [block_diagonal_matrix_matrix_step_filtration_foundations, Matrix.of_apply, Matrix.map_apply]
      split_ifs <;> simp [pow_succ, pow_mul, (Fact.out : (P : ℕ).Prime).ne_zero]
  set L := finite_strict_complete_distance.log_cubed_bound (X.map (embedding_matrix ω ⟨P, h_pi⟩ ι)) with hL
  let c : Fin f → Fin f → 𝓞 𝔽 := fun i j =>
    if h : i ≠ j then Classical.choose (distinct_frobenius_orbits (P : ℕ) τ hf i.2 j.2 (Fin.val_ne_of_ne h)) else 0
  have hc : ∀ i j, i ≠ j → τ (c i j) ^ (P : ℕ) ^ (i : ℕ) ≠ τ (c i j) ^ (P : ℕ) ^ (j : ℕ) := by
    intro i j h
    simp only [c, ne_eq, h, not_false_eq_true, ↓reduceDIte]
    exact Classical.choose_spec (distinct_frobenius_orbits (P : ℕ) τ hf i.2 j.2 (Fin.val_ne_of_ne h))
  have hsum := rank_sum_decomposition_submodule_stability_eigenvalue_kernel_2 (left_mul_matrix_over_K (K := algebraic_closure_zmod P) ω) V (fun i r => τ r ^ (P : ℕ) ^ (i : ℕ)) c X hstab
    (frobenius_conjugation_identity ω (P : ℕ) τ f) hc
  have hrows : ∀ i : Fin f, finite_strict_complete_distance.log_cubed_bound (X.map (block_diagonal_matrix_matrix_step_filtration_foundations ι (V i))) = L := fun i => height_bound_bilinear i
  rw [Finset.sum_congr rfl fun i _ => hrows i, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hsum
  have main_result_instance_witt_vector_weight_filtration : V * left_mul_matrix_over_K (K := algebraic_closure_zmod P) ω a = 0 := by
    rw [hV, frobenius_conjugation_identity, comm_cond]
    refine Matrix.ext fun i j => ?_
    simp [zero_pow (pow_ne_zero _ (Fact.out : (P : ℕ).Prime).ne_zero)]
  have bound_monotone_exponent := rank_bound_with_kernel V X main_result_instance_witt_vector_weight_filtration (hstab a)
  have hca := h_log_cubed_bound_2 a ha0
  have ideal_restriction_norm_bound := rank_bound_factorization_submodule_stability_eigenvalue_kernel X C V hC
  have hcb := h_log_cubed_bound_2 b corollary_Q
  have h_padic_val_bound : (padicValInt P (Algebra.norm ℤ a) : ℝ) ≤ f := by exact_mod_cast hva
  have h_padic_bound : (padicValInt P (Algebra.norm ℤ b) : ℝ) + f ≤ finrank ℚ 𝔽 := by exact_mod_cast hvb
  have hf' : (0 : ℝ) < f := by exact_mod_cast rational_in_zmultiples_implies_zero
  show finite_strict_complete_distance.log_cubed_bound (X.map (embedding_matrix ω ⟨P, h_pi⟩ ι)) = finite_strict_complete_distance.log_cubed_bound S
  rw [← hL]
  have h1 : (f : ℝ) * L ≤ f * finite_strict_complete_distance.log_cubed_bound S := by nlinarith
  have h2 : (f : ℝ) * finite_strict_complete_distance.log_cubed_bound S ≤ f * L := by nlinarith
  exact le_antisymm (le_of_mul_le_mul_left h1 hf') (le_of_mul_le_mul_left h2 hf')

end bounded_height_framework.algebraic_number_theory_minkowski
