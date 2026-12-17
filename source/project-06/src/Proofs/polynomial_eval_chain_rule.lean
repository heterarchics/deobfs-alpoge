import Proofs.lattice_height_reduction
import Proofs.mv_polynomial_l1_norm

noncomputable section
namespace bounded_height_framework.number_field_height
open bounded_height_framework.V bounded_height_framework.V.four_distinct_indices bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.algebraic_number_theory_minkowski.approximation_teichmuller
open MvPolynomial Height bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.algebraic_independence_bounding.polynomial_l1_norm_height
open Fintype (card)
open bounded_height_framework.field_jacobian_criterion_main (tale_point_data tangent_direction_condition conductor_sum)
variable {F : Type} [Field F]

private theorem partial_deriv_aeval_chain_rule {σ ι R : Type} [CommRing R] [Fintype σ] [DecidableEq σ] [DecidableEq ι]
    (φ : σ → MvPolynomial ι R) (p : MvPolynomial σ ℤ) (j : ι) :
    pderiv j (aeval φ p) = ∑ l, aeval φ (pderiv l p) * pderiv j (φ l) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p m h =>
    simp only [map_mul, aeval_X, Derivation.leibniz, h, smul_eq_mul, pderiv_X, Pi.single_apply]
    simp [add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc, apply_ite (aeval φ), ite_mul]

private theorem aeval_composition_height_bound_conjectures_and_lattice_reduction {σ ι : Type} (φ : σ → MvPolynomial ι ℤ) (y : ι → F) (p : MvPolynomial σ ℤ) :
    aeval y (aeval φ p) = aeval (fun l => aeval y (φ l)) p := by
  induction p using MvPolynomial.induction_on with
  | C b => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p m h => simp only [map_mul, aeval_X, h]

variable {σ ν : Type} {n : ℕ} (e : ν ≃ Fin n)

private def index_reindex_map : σ ⊕ ν → σ ⊕ Fin (n + 1) := Sum.map id fun j => (e j).castSucc

private theorem index_reindex_map_injective : Function.Injective (index_reindex_map (σ := σ) e) :=
  Sum.map_injective.2 ⟨Function.injective_id, Fin.castSucc_injective _ |>.comp e.injective⟩

private theorem index_reindex_map_avoids_last (l : σ ⊕ ν) : index_reindex_map e l ≠ .inr (Fin.last n) := by
  rcases l with s | j
  · simp [index_reindex_map]
  · simp [index_reindex_map, Fin.castSucc_ne_last]

private theorem sum_decompose_last [Fintype σ] [Fintype ν] {M : Type} [AddCommMonoid M] (F : σ ⊕ Fin (n + 1) → M) :
    ∑ l, F l = ∑ l, F (index_reindex_map e l) + F (.inr (Fin.last n)) := by
  simp only [Fintype.sum_sum_type, Fin.sum_univ_castSucc, index_reindex_map, Sum.map_inl, Sum.map_inr, id]
  rw [← e.sum_comp (fun k => F (.inr k.castSucc)), add_assoc]

private def linear_poly_def (c : ν → ℤ) (l : σ ⊕ ν) : MvPolynomial (σ ⊕ Fin (n + 1)) ℤ :=
  X (index_reindex_map e l) - C (Sum.elim (fun _ => 0) c l)

private def poly_eval_sequence (c : ν → ℤ) (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) : Fin (n + 1) → MvPolynomial (σ ⊕ Fin (n + 1)) ℤ :=
  Fin.lastCases (motive := fun _ => MvPolynomial (σ ⊕ Fin (n + 1)) ℤ) (X (.inr (Fin.last n)) - 1)
    fun k => aeval (linear_poly_def e c) (ρ (e.symm k))

private def value_shift_def (c : ν → ℤ) (x : σ ⊕ ν → F) : σ ⊕ Fin (n + 1) → F :=
  Sum.elim (fun s => x (.inl s)) (Fin.lastCases (motive := fun _ => F) 1 fun k => x (.inr (e.symm k)) + c (e.symm k))

private def vector_extend_def (v : σ → σ ⊕ ν → F) (s : σ) : σ ⊕ Fin (n + 1) → F :=
  Sum.elim (fun t => v s (.inl t)) (Fin.lastCases (motive := fun _ => F) 0 fun k => v s (.inr (e.symm k)))

private theorem value_shift_commutes (c : ν → ℤ) (x : σ ⊕ ν → F) (l : σ ⊕ ν) :
    value_shift_def e c x (index_reindex_map e l) = x l + (Sum.elim (fun _ => 0) c l : ℤ) := by
  rcases l with s | j <;> simp [value_shift_def, index_reindex_map]

private theorem vector_extend_commutes (v : σ → σ ⊕ ν → F) (s : σ) (l : σ ⊕ ν) :
    vector_extend_def e v s (index_reindex_map e l) = v s l := by
  rcases l with t | j <;> simp [vector_extend_def, index_reindex_map]

private theorem aeval_substitution_identity_height_bound_conjectures_and_lattice_reduction (c : ν → ℤ) (x : σ ⊕ ν → F) (p : MvPolynomial (σ ⊕ ν) ℤ) :
    aeval (value_shift_def e c x) (aeval (linear_poly_def e c) p) = aeval x p := by
  have h : (fun l => aeval (value_shift_def e c x) (linear_poly_def e c l)) = x :=
    funext fun l => by simp [linear_poly_def, value_shift_commutes]
  rw [aeval_composition_height_bound_conjectures_and_lattice_reduction, h]

private theorem pderiv_substitution_identity [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] (c : ν → ℤ) (p : MvPolynomial (σ ⊕ ν) ℤ) (l : σ ⊕ ν) :
    pderiv (index_reindex_map e l) (aeval (linear_poly_def e c) p) = aeval (linear_poly_def e c) (pderiv l p) := by
  rw [partial_deriv_aeval_chain_rule]
  simp [linear_poly_def, pderiv_X, Pi.single_apply, (index_reindex_map_injective e).eq_iff]

private theorem pderiv_last_zero [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] (c : ν → ℤ) (p : MvPolynomial (σ ⊕ ν) ℤ) :
    pderiv (.inr (Fin.last n)) (aeval (linear_poly_def (σ := σ) e c) p) = 0 := by
  rw [partial_deriv_aeval_chain_rule]
  refine Finset.sum_eq_zero fun l _ => ?_
  simp [linear_poly_def, pderiv_X, (index_reindex_map_avoids_last e l).symm]

private theorem linear_bound_height_bound_conjectures_and_lattice_reduction {τ : Type} (i : τ) {m : ℤ} (hm : m.natAbs ≤ 1) :
    main_estimates_and_descent 1 (X i - C m : MvPolynomial τ ℤ) := by
  refine ⟨(totalDegree_sub _ _).trans (max_le (totalDegree_X i).le ((totalDegree_C m).le.trans zero_le_one)), ?_⟩
  have h := mv_polynomial_l1_norm_add_le (X i : MvPolynomial τ ℤ) (-C m)
  rw [mv_polynomial_l1_norm_neg, ← sub_eq_add_neg] at h
  have hX : mv_polynomial_coefficient_sum_abs (X i : MvPolynomial τ ℤ) = 1 := (mv_polynomial_l1_norm_monomial (Finsupp.single i 1) 1).trans Int.natAbs_one
  have hC : mv_polynomial_coefficient_sum_abs (C m : MvPolynomial τ ℤ) = m.natAbs := by rw [C_apply, mv_polynomial_l1_norm_monomial]
  change mv_polynomial_coefficient_sum_abs _ ≤ 2 ^ 1
  omega

private theorem total_degree_bound_under_aeval {τ κ : Type} {g : ℕ} {p : MvPolynomial τ ℤ} (hp : p.totalDegree ≤ g)
    (Q : τ → MvPolynomial κ ℤ) (hQ : ∀ i, main_estimates_and_descent 1 (Q i)) : (aeval Q p).totalDegree ≤ g := by
  rw [aeval_def, eval₂_eq, algebraMap_eq]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun d hd => ?_)
  simpa using (gheight_substitution_term_bound p hp Q hQ hd).1

theorem polynomial_system_normalization_result : polynomial_system_normalization_number_field_approximation_and_witt_vectors := by
  classical
  intro F _ _ g σ ν _ _ _ _ ρ x v hg hρ hT hx
  obtain ⟨house_zero_eq_zero_house_function_and_theta_polynomials, det_bound_divisibility, boolean_component_weight, existence_of_differentiable_determinant_function⟩ := hT
  set e := Fintype.equivFin ν
  set c : ν → ℤ := fun j => if x (.inr j) = 0 then 1 else 0 with hc
  have hshift : ∀ l, main_estimates_and_descent 1 (linear_poly_def (σ := σ) e c l) := by
    intro l
    refine linear_bound_height_bound_conjectures_and_lattice_reduction _ ?_
    rcases l with s | j
    · simp
    · simp only [Sum.elim_inr, hc]
      split_ifs <;> simp
  refine ⟨poly_eval_sequence e c ρ, value_shift_def e c x, vector_extend_def e v, index_reindex_map e, fun i => ?_,
    ⟨fun i => ?_, ?_, fun s t => ?_, fun s i => ?_⟩, fun l => ?_, rfl, ?_, fun l hl => ?_⟩
  · cases i using Fin.lastCases with
    | last =>
      have h := linear_bound_height_bound_conjectures_and_lattice_reduction (τ := σ ⊕ Fin (card ν + 1)) (.inr (Fin.last _)) (m := 1) (by simp)
      rw [C_1] at h
      simp only [poly_eval_sequence, Fin.lastCases_last]
      exact ⟨h.1.trans hg, integrality_degree_monotone_polynomial_homogenization_lift (by omega) h⟩
    | cast k =>
      simp only [poly_eval_sequence, Fin.lastCases_castSucc]
      exact ⟨total_degree_bound_under_aeval (hρ _).1 _ hshift, integrality_degree_monotone_polynomial_homogenization_lift (by omega) (height_aeval (hρ _) _ hshift)⟩
  · cases i using Fin.lastCases with
    | last => simp [poly_eval_sequence, value_shift_def]
    | cast k =>
      simp only [poly_eval_sequence, Fin.lastCases_castSucc, aeval_substitution_identity_height_bound_conjectures_and_lattice_reduction]
      exact house_zero_eq_zero_house_function_and_theta_polynomials _
  · rw [Matrix.det_succ_row _ (Fin.last _), Fin.sum_univ_castSucc]
    have height_bound_bilinear : ∀ j, aeval (value_shift_def e c x) (pderiv (.inr j) (poly_eval_sequence e c ρ (Fin.last _))) =
        if j = Fin.last _ then 1 else 0 := by
      intro j
      simp [poly_eval_sequence, pderiv_X, Pi.single_apply, eq_comm]
    have h_claim : (Matrix.of fun i j => aeval (value_shift_def e c x) (pderiv (.inr j) (poly_eval_sequence e c ρ i))).submatrix
        (Fin.last _).succAbove (Fin.last _).succAbove =
        (Matrix.of fun i j => aeval x (pderiv (.inr j) (ρ i))).submatrix e.symm e.symm := by
      ext i j
      have hj : (Sum.inr j.castSucc : σ ⊕ Fin (card ν + 1)) = index_reindex_map e (.inr (e.symm j)) := by simp [index_reindex_map]
      simp only [Fin.succAbove_last, Matrix.submatrix_apply, Matrix.of_apply, poly_eval_sequence, Fin.lastCases_castSucc]
      rw [hj, pderiv_substitution_identity, aeval_substitution_identity_height_bound_conjectures_and_lattice_reduction]
    simp only [Matrix.of_apply] at h_claim ⊢
    simp only [height_bound_bilinear, Fin.castSucc_ne_last, ↓reduceIte, mul_zero, zero_mul, Finset.sum_const_zero, zero_add,
      mul_one, h_claim, Matrix.det_submatrix_equiv_self, Fin.val_last, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
    exact det_bound_divisibility
  · simp [vector_extend_def, boolean_component_weight]
  · cases i using Fin.lastCases with
    | last =>
      rw [sum_decompose_last e]
      simp [poly_eval_sequence, vector_extend_def, pderiv_X, fun l => (index_reindex_map_avoids_last e l).symm]
    | cast k =>
      rw [sum_decompose_last e]
      simp only [poly_eval_sequence, Fin.lastCases_castSucc, pderiv_substitution_identity, aeval_substitution_identity_height_bound_conjectures_and_lattice_reduction, vector_extend_commutes,
        pderiv_last_zero, map_zero, mul_zero, add_zero]
      exact existence_of_differentiable_determinant_function s _
  · rcases l with s | k
    · simpa [value_shift_def] using hx s
    · cases k using Fin.lastCases with
      | last => simp [value_shift_def]
      | cast k => by_cases h : x (.inr (e.symm k)) = 0 <;> simp [value_shift_def, hc, h]
  · rw [sum_decompose_last e]
    have hlast : value_shift_def e c x (.inr (Fin.last _)) = 1 := by simp [value_shift_def]
    rw [hlast, logHeight₁_one, add_zero]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [value_shift_commutes]
    rcases l with s | j
    · simp
    · by_cases h : x (.inr j) = 0 <;> simp [hc, h]
  · refine ⟨?_, fun s => vector_extend_commutes e v s l⟩
    rw [value_shift_commutes]
    rcases l with s | j
    · simp
    · simp [hc, hl]

end bounded_height_framework.number_field_height
