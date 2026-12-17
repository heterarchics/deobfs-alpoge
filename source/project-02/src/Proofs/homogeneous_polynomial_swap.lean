import Proofs.witt_vector_cross_product

noncomputable section
namespace bounded_height_framework.Flat.paired_orthogonality
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_2)

namespace construction_data_structure_matrix_quadratic_forms

section differential_operator_structure
variable {K : Type} [Field K]

lemma homogeneous_product_factor {σ : Type} {m n : ℕ} {g q : MvPolynomial σ K} (hg : g.IsHomogeneous m) (hg0 : g ≠ 0)
    (h : (g * q).IsHomogeneous (m + n)) : q.IsHomogeneous n := by
  have key : ∀ k, homogeneousComponent (m + k) (g * q) = g * homogeneousComponent k q := by
    intro k
    conv_lhs => rw [← sum_homogeneousComponent q]
    rw [Finset.mul_sum, map_sum]
    have log_height_bound : ∀ j ∈ Finset.range (q.totalDegree + 1),
        homogeneousComponent (m + k) (g * homogeneousComponent j q) =
          if k = j then g * homogeneousComponent k q else 0 := by
      intro j _
      rw [homogeneousComponent_of_mem (hg.mul (homogeneousComponent_isHomogeneous j q))]
      by_cases hjk : k = j
      · subst hjk; simp
      · rw [if_neg (by omega), if_neg hjk]
    rw [Finset.sum_congr rfl log_height_bound, Finset.sum_ite_eq]
    split_ifs with hk
    · rfl
    · rw [homogeneousComponent_eq_zero k q (by simp at hk; omega), mul_zero]
  intro d hd
  have total_coeff_degree : d.degree = (Finsupp.weight 1) d := by rw [Finsupp.degree_eq_weight_one]; rfl
  rw [← total_coeff_degree]
  by_contra kernel_nonzero
  have h1 : homogeneousComponent d.degree q = 0 := by
    have h0 : g * homogeneousComponent d.degree q = 0 := by
      rw [← key, homogeneousComponent_of_mem h, if_neg (by omega)]
    exact (mul_eq_zero.mp h0).resolve_left hg0
  have h2 := congrArg (fun P => P.coeff d) h1
  simp only [MvPolynomial.coeff_homogeneousComponent, if_pos rfl] at h2
  exact hd (by simpa using h2)

lemma homogeneous_bind_preserves_degree {n : ℕ} {P : MvPolynomial (Fin 2) K} (hP : P.IsHomogeneous n)
    {g : Fin 2 → MvPolynomial (Fin 2) K} (hg : ∀ i, (g i).IsHomogeneous 1) : (bind₁ g P).IsHomogeneous n := by
  have h := hP.aeval g hg
  rw [one_mul] at h
  exact h

lemma swap_vars_homogeneous : ∀ i, (![X 1, X 0] i : MvPolynomial (Fin 2) K).IsHomogeneous 1 := by
  intro i; fin_cases i
  · exact isHomogeneous_X K 1
  · exact isHomogeneous_X K 0

lemma swap_diff_vars_homogeneous : ∀ i, (![X 1, X 0 - X 1] i : MvPolynomial (Fin 2) K).IsHomogeneous 1 := by
  intro i; fin_cases i
  · exact isHomogeneous_X K 1
  · exact (isHomogeneous_X K 0).sub (isHomogeneous_X K 1)

variable {S : Type} [CommRing S] [Algebra K S]

lemma aeval_bind_swap (x y : S) (P : MvPolynomial (Fin 2) K) : aeval ![x, y] (bind₁ ![X 1, X 0] P) = aeval ![y, x] P := by
  have hf : (fun i => aeval ![x, y] (![X 1, X 0] i : MvPolynomial (Fin 2) K)) = ![y, x] := by
    funext i; fin_cases i <;> simp
  rw [aeval_bind₁, hf]

lemma aeval_bind_swap_diff (x y : S) (P : MvPolynomial (Fin 2) K) :
    aeval ![x, y] (bind₁ ![X 1, X 0 - X 1] P) = aeval ![y, x - y] P := by
  have hf : (fun i => aeval ![x, y] (![X 1, X 0 - X 1] i : MvPolynomial (Fin 2) K)) = ![y, x - y] := by
    funext i; fin_cases i <;> simp
  rw [aeval_bind₁, hf]

end differential_operator_structure

end construction_data_structure_matrix_quadratic_forms

open construction_data_structure_matrix_quadratic_forms in
theorem trivial_placeholder_prop_i : hermitian_matrix_identities := by
  intro hSC h_log_norm_identity p _ hp
  obtain ⟨h_derivation_rule_2, h_closed_bound⟩ := hSC p hp
  obtain ⟨B, A, c, hc, hBA, det_bound_divisibility⟩ := h_log_norm_identity p hp
  choose Q hQ using fun i => (hBA i).2
  have h_coeff_product : (X 0 + X 1 : MvPolynomial (Fin 2) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) ^ p = X 0 ^ p + X 1 ^ p := add_pow_char _ _ _
  refine ⟨fun i => ![B i, -bind₁ ![X 1, X 0] (B i), -bind₁ ![X 1, X 0 - X 1] (B i)],
    fun i => ![A i, bind₁ ![X 1, X 0] (A i), bind₁ ![X 1, X 0 - X 1] (Q i)], ?_, ?_, ?_⟩
  · intro i v
    obtain ⟨δ, hB, hA, h1, h2⟩ := (hBA i).1
    have hsum : (X 0 + X 1 : MvPolynomial (Fin 2) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)).IsHomogeneous 1 :=
      (isHomogeneous_X _ 0).add (isHomogeneous_X _ 1)
    have hg : ((X 0 + X 1 : MvPolynomial (Fin 2) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) ^ p).IsHomogeneous p := by
      have h := hsum.pow p
      rwa [one_mul] at h
    have hg0 : (X 0 + X 1 : MvPolynomial (Fin 2) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) ^ p ≠ 0 := by
      apply pow_ne_zero
      intro h
      have h' := congrArg (eval ![1, 0]) h
      simp at h'
    have log_height_bound_2 : (Q i).IsHomogeneous δ := by
      refine homogeneous_product_factor hg hg0 ?_
      rw [← hQ i]
      have h3 := (isHomogeneous_X_pow (R := algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (1 : Fin 2) p).mul hA
      have h4 := hB.mul h_derivation_rule_2
      rw [add_comm δ p] at h4
      exact h3.sub h4
    fin_cases v
    · exact ⟨δ, hB, hA, h1, h2⟩
    · exact ⟨δ, (homogeneous_bind_preserves_degree hB swap_vars_homogeneous).neg, homogeneous_bind_preserves_degree hA swap_vars_homogeneous, h1, h2⟩
    · exact ⟨δ, (homogeneous_bind_preserves_degree hB swap_diff_vars_homogeneous).neg, homogeneous_bind_preserves_degree log_height_bound_2 swap_diff_vars_homogeneous, h1, h2⟩
  · intro S _ _ a b i v
    fin_cases v
    · rfl
    · change witt_bilinear_form (-bind₁ ![X 1, X 0] (B i)) (bind₁ ![X 1, X 0] (A i)) b a = witt_bilinear_form (B i) (A i) a b
      simp only [witt_bilinear_form, witt_cross_product, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, map_neg, aeval_bind_swap]
      ring
    · change witt_bilinear_form (-bind₁ ![X 1, X 0 - X 1] (B i)) (bind₁ ![X 1, X 0 - X 1] (Q i)) (a + b) a =
        witt_bilinear_form (B i) (A i) a b
      have bound_add_diophantine_approximation_bounds_7 := ((h_closed_bound S a b).1)
      have hF : (a.coeff 0 + b.coeff 0) ^ p = a.coeff 0 ^ p + b.coeff 0 ^ p := by
        have h := congrArg (aeval ![a.coeff 0, b.coeff 0]) h_coeff_product
        simpa using h
      have h_q_exists_8 := congrArg (aeval ![a.coeff 0, b.coeff 0]) (hQ i)
      simp only [map_sub, map_mul, map_pow, map_add, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.head_cons] at h_q_exists_8
      simp only [witt_bilinear_form, witt_cross_product, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, map_neg, aeval_bind_swap_diff,
        WittVector.add_coeff_zero, add_sub_cancel_left, bound_add_diophantine_approximation_bounds_7]
      linear_combination (-(aeval ![a.coeff 0, b.coeff 0] (B i)) * a.coeff 1) * hF - a.coeff 0 ^ p * h_q_exists_8
  · intro a b hu
    by_contra kernel_nonzero
    push_neg at kernel_nonzero
    have ha : IsUnit a := isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_left hu)
    have hb : IsUnit b := isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_left hu)
    have hab : IsUnit (a + b) := isUnit_of_mul_isUnit_right hu
    have ha0 : a.coeff 0 ≠ 0 := (ha.map (WittVector.constantCoeff (p := p) (R := algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))).ne_zero
    have corollary_Q : b.coeff 0 ≠ 0 := (hb.map (WittVector.constantCoeff (p := p) (R := algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))).ne_zero
    have h_mul_eq_one : a.coeff 0 + b.coeff 0 ≠ 0 := by
      have h := (hab.map (WittVector.constantCoeff (p := p) (R := algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))).ne_zero
      rwa [WittVector.constantCoeff_apply, WittVector.add_coeff_zero] at h
    have e0 := kernel_nonzero 0
    have e1 := kernel_nonzero 1
    simp only [witt_bilinear_form, Matrix.cons_val_zero] at e0 e1
    have h_forall_k_j := congrArg (aeval ![a.coeff 0, b.coeff 0]) det_bound_divisibility
    simp only [map_sub, map_mul, map_pow, map_add, aeval_X, aeval_C, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Algebra.algebraMap_self, RingHom.id_apply] at h_forall_k_j
    have hz : a.coeff 0 ^ p * b.coeff 0 ^ p * c * (a.coeff 0 + b.coeff 0) ^ p = 0 := by
      linear_combination (aeval ![a.coeff 0, b.coeff 0] (B 1)) * e0 - (aeval ![a.coeff 0, b.coeff 0] (B 0)) * e1 -
        (a.coeff 0 ^ p * b.coeff 0 ^ p) * h_forall_k_j
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ ha0) (pow_ne_zero _ corollary_Q)) hc) (pow_ne_zero _ h_mul_eq_one) hz

end bounded_height_framework.Flat.paired_orthogonality
