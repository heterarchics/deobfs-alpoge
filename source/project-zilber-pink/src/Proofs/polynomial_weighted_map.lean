module
public import Proofs.tensor_valuation_module
public import Proofs.rank_filtration_monotone
public import Proofs.matrix_polynomial_degree_bounds

@[expose] public section

open Polynomial TensorProduct
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.filtration_weighted_representation
open matrix_step_filtration_foundations
variable {K : Type} [Field K]

section Module
variable {W : Type} [AddCommGroup W] [Module K W]

private theorem poly_eval_smul_commute (c : K) (p : K[X]) : c • to_mvpolynomial p = to_mvpolynomial (c • p) :=
  (map_smul (IsScalarTower.toAlgHom K K[X] (RatFunc K)) c p).symm
private theorem poly_eval_coeff_decomposition {f : K[X]} {e : ℕ} (hf : f.degree < e) :
    ∑ r : Fin e, f.coeff r • to_mvpolynomial (X ^ (r : ℕ)) = to_mvpolynomial f := by
  rw [sum_fin (fun i a => a • to_mvpolynomial (X ^ i)) (by simp) hf, Polynomial.sum]
  simp only [poly_eval_smul_commute, smul_X_eq_monomial, ← map_sum]
  exact congrArg to_mvpolynomial (sum_monomial_eq f)
variable (K) in
def pair_shift (e : ℕ) : (Fin e → W) →ₗ[K] RatFunc K ⊗[K] W :=
  ∑ i : Fin e, TensorProduct.mk K (RatFunc K) W (to_mvpolynomial (X ^ (i : ℕ))) ∘ₗ LinearMap.proj i
theorem algebra_map (e : ℕ) (x : Fin e → W) : pair_shift K e x = ∑ i : Fin e, to_mvpolynomial (X ^ (i : ℕ) : K[X]) ⊗ₜ x i := by
  simp [pair_shift]

theorem matrix_linear_combination_filtration_weighted_representation {J : Type} [Fintype J] {e : ℕ} (f : J → K[X]) (t : Matrix (Fin e) J K)
    (ht : ∀ r j, t r j = (f j).coeff r) (x : J → W) (h : ∀ j, (f j).degree < e ∨ x j = 0) :
    pair_shift K e (multiplicative_action_instance W t x) = ∑ j, to_mvpolynomial (f j) ⊗ₜ x j := by
  simp only [algebra_map, mulVec_apply_x, tmul_sum, tmul_smul, ht]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases h j with hd | h0
  · simp only [smul_tmul', ← sum_tmul, poly_eval_coeff_decomposition hd]
  · simp [h0]

theorem polynomial_shift {q : K[X]} {e e' : ℕ} (h : e + q.natDegree ≤ e') (x : Fin e → W) :
    pair_shift K e' (multiplicative_action_instance W (poly_coeff_matrix_matrix_step_filtration_foundations q e e') x) = to_mvpolynomial q • pair_shift K e x := by
  rw [matrix_linear_combination_filtration_weighted_representation (fun j : Fin e => q * X ^ (j : ℕ)) (poly_coeff_matrix_matrix_step_filtration_foundations q e e') (fun _ _ => rfl) x
    fun j => Or.inl (growth_bound_structure.product_degree_bound_polynomial_basis_filtration_scaling_3 le_rfl (growth_bound_structure.monomial_degree_lt_polynomial_basis_filtration_scaling j.2) h), algebra_map, Finset.smul_sum]
  simp only [map_mul, smul_tmul', smul_eq_mul]

theorem binomial_expansion_filtration_weighted_representation (c : K) (e : ℕ) (u : Fin e → W) :
    pair_shift K e (multiplicative_action_instance W (left_J_negation (one_point_matrix_matrix_step_filtration_foundations (c : OnePoint K)) e) u) = ∑ j : Fin e, to_mvpolynomial ((X - C c) ^ (j : ℕ)) ⊗ₜ u j :=
  matrix_linear_combination_filtration_weighted_representation _ _ (fun r j => by simp [left_J_negation, one_point_matrix_matrix_step_filtration_foundations, matrix_row_to_poly, sub_eq_add_neg]) u
    fun j => Or.inl (growth_bound_structure.natDegree_lt_imp_degree_lt (by simp))

theorem vanishes_at_root (c : K) (e : ℕ) (x : Fin e → W) : approximation_at_point_probabilistic_independence_bounds c (pair_shift K e x) (multiplicative_action_instance W (row_vector_from_pair (c, 1) e) x ()) := by
  rw [algebra_map, mulVec_apply_x]
  exact eval_finset_sum_filtration_weighted_representation _ fun i _ => by simpa [row_vector_from_pair] using eval_poly_tensor c (X ^ (i : ℕ)) (x i)

theorem rational_function_reduction {e' : ℕ} (y : Fin e' → W) {q : K[X]} (hq : q ≠ 0) {c : ℤ} {e : ℕ}
    (he : (q.natDegree : ℤ) < c + e)
    (h : (RatFunc.X ^ c * (to_mvpolynomial q)⁻¹) • pair_shift K e' y ∈ regular_span_submodule OnePoint.infty (⊤ : Submodule K W)) :
    ∃ x : Fin e → W, pair_shift K e x = pair_shift K e' y := by
  have hy : ∀ i : Fin e', e ≤ (i : ℕ) → y i = 0 := fun i hi => by
    refine (Module.forall_dual_apply_eq_zero_iff K (y i)).1 fun φ => ?_
    have hc : (∑ j : Fin e', φ (y j) • (X : K[X]) ^ (j : ℕ)).coeff i = φ (y i) := by
      simp [finsetSum_coeff, coeff_X_pow, Fin.val_inj]
    rcases eq_or_ne (∑ j : Fin e', φ (y j) • (X : K[X]) ^ (j : ℕ)) 0 with h0 | h0
    · rw [← hc, h0, coeff_zero]
    have hm := co_output_in_cone φ h
    rw [LinearMap.map_smul, algebra_map, co_linear_combination, smul_eq_mul, mul_assoc, ← div_eq_inv_mul,
      X_pow_times_frac_infty_iff c h0 hq] at hm
    exact hc ▸ coeff_eq_zero_of_natDegree_lt (by omega)
  refine ⟨multiplicative_action_instance W (matrix_step_filtration_foundations.trunc K e e') y, ?_⟩
  rw [matrix_linear_combination_filtration_weighted_representation (fun j : Fin e' => X ^ (j : ℕ)) (matrix_step_filtration_foundations.trunc K e e') (fun r j => (coeff_X_pow _ _).symm) y
    fun j => (lt_or_ge (j : ℕ) e).imp growth_bound_structure.monomial_degree_lt_polynomial_basis_filtration_scaling (hy j), algebra_map]
end Module

variable {M : finite_strict_complete_distance.{0} K} {a : compatible_family_truncated_gauge_approximation M}

def is_integral_element_filtration_weighted_representation (a : compatible_family_truncated_gauge_approximation M) (w : RatFunc K ⊗[K] M.W) : Prop := ∃ e, ∃ y ∈ (a e).1, w = pair_shift K e y

theorem is_integral_element_filtration_weighted_representation.add_smul_filtration_weighted_representation (h : a.is_stable_under_polynomials) {w w'} (hw : is_integral_element_filtration_weighted_representation a w) (hw' : is_integral_element_filtration_weighted_representation a w') (q q' : K[X]) :
    is_integral_element_filtration_weighted_representation a (to_mvpolynomial q • w + to_mvpolynomial q' • w') := by
  obtain ⟨e, y, hy, rfl⟩ := hw
  obtain ⟨e', y', hy', rfl⟩ := hw'
  have h1 : e + q.natDegree ≤ e + q.natDegree + (e' + q'.natDegree) := by omega
  have h2 : e' + q'.natDegree ≤ e + q.natDegree + (e' + q'.natDegree) := by omega
  refine ⟨_, _, add_mem (growth_bound_structure.monotone_sequence_polynomial_transition h h1 (Submodule.mem_map_of_mem hy))
    (growth_bound_structure.monotone_sequence_polynomial_transition h h2 (Submodule.mem_map_of_mem hy')), ?_⟩
  rw [map_add, polynomial_shift h1, polynomial_shift h2]

theorem is_integral_element_filtration_weighted_representation.single_point_cancellation (h : a.truncation_cone_approximation) {c : K} {w} (hw : w ∈ regular_span_submodule (c : OnePoint K) (⊤ : Submodule K M.W))
    (h' : is_integral_element_filtration_weighted_representation a (teichm_ller_lift c • w)) : is_integral_element_filtration_weighted_representation a w := by
  obtain ⟨e, y, hy, he⟩ := h'
  have h0 : multiplicative_action_instance M.W (row_vector_from_pair (c, 1) e) y = 0 := by
    funext u; cases u
    exact ((he ▸ eval_scalar_mul_zero hw).lift_ae_eq_implies_eq (vanishes_at_root c e y)).symm
  cases e with
  | zero =>
    refine ⟨0, y, hy, smul_right_injective _ (ne_zero_filtration_weighted_representation c) ?_⟩
    simp [he, algebra_map]
  | succ e =>
    have hk : y ∈ (matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (M := M.tomatroid_structure_entropy_decomposition_determinant_4) (row_vector_from_pair (c, 1) (e + 1)) ⊥).1 :=
      Submodule.mem_comap.2 ((Submodule.mem_bot K).2 h0)
    rw [submodule_orthogonal_complement_eq_map (by simp) e] at hk
    obtain ⟨z, -, hz⟩ := hk
    dsimp only at hz
    have hl : (C 1 * X + C (-c) : K[X]) = X - C c := by simp [sub_eq_add_neg]
    refine ⟨e, z, ?_, ?_⟩
    · rw [← h 1 (-c) e (by simp)]
      exact Submodule.mem_comap.2 (hz ▸ hy)
    · refine smul_right_injective _ (ne_zero_filtration_weighted_representation c) ?_
      show teichm_ller_lift c • w = teichm_ller_lift c • pair_shift K e z
      rw [he, ← hz, linear_poly_trunc_eq, polynomial_shift (by have := natDegree_linear_le (a := (1 : K)) (b := -c); omega), hl,
        algebraic_map_linear_poly]

theorem is_integral_element_filtration_weighted_representation.approximation_cong_scalar [IsAlgClosed K] (h : a.truncation_cone_approximation) {q : K[X]} (hq : q ≠ 0) {w}
    (hw : ∀ c, q.eval c = 0 → w ∈ regular_span_submodule (c : OnePoint K) (⊤ : Submodule K M.W)) (h' : is_integral_element_filtration_weighted_representation a (to_mvpolynomial q • w)) :
    is_integral_element_filtration_weighted_representation a w := by
  induction hn : q.natDegree generalizing q with
  | zero =>
    obtain ⟨d, rfl⟩ := natDegree_eq_zero.1 hn
    have hd : d ≠ 0 := by rintro rfl; exact hq C_0
    obtain ⟨e, y, hy, he⟩ := h'
    refine ⟨e, d⁻¹ • y, Submodule.smul_mem _ _ hy, ?_⟩
    rw [map_smul, ← he, ← mul_one (C d), ← smul_eq_C_mul, ← poly_eval_smul_commute, map_one, smul_assoc, one_smul, smul_smul,
      inv_mul_cancel₀ hd, one_smul]
  | succ n ih =>
    obtain ⟨c, hc⟩ := IsAlgClosed.exists_root q (by rw [degree_eq_natDegree hq, hn]; exact_mod_cast n.succ_ne_zero)
    obtain ⟨q', rfl⟩ := dvd_iff_isRoot.2 hc
    have hq' : q' ≠ 0 := right_ne_zero_of_mul hq
    refine ih hq' (fun c' hc' => hw c' (by simp [hc']))
      (is_integral_element_filtration_weighted_representation.single_point_cancellation h (scalar_mul_module_closure (poly_in_local_ring c q') (hw c (by simp))) ?_) ?_
    · rwa [smul_smul, ← algebraic_map_linear_poly, ← map_mul]
    · rw [natDegree_mul (X_sub_C_ne_zero c) hq', natDegree_X_sub_C] at hn; omega

private theorem is_integral_element_filtration_weighted_representation.multiplicity_reduction_filtration_weighted_representation (h : a.truncation_cone_approximation) {c : K} {w} (hw : w ∈ regular_span_submodule (c : OnePoint K) (⊤ : Submodule K M.W))
    (q : K[X]) (k : ℕ) (h' : is_integral_element_filtration_weighted_representation a (to_mvpolynomial ((X - C c) ^ k * q) • w)) : is_integral_element_filtration_weighted_representation a (to_mvpolynomial q • w) := by
  induction k with
  | zero => simpa using h'
  | succ k ih =>
    refine ih (is_integral_element_filtration_weighted_representation.single_point_cancellation h (scalar_mul_module_closure (poly_in_local_ring c _) hw) ?_)
    rwa [smul_smul, ← algebraic_map_linear_poly, ← map_mul, ← mul_assoc, ← pow_succ']

def clear (h : a.is_stable_under_polynomials) : Submodule (RatFunc K) (RatFunc K ⊗[K] M.W) where
  carrier := {w | ∃ q : K[X], q ≠ 0 ∧ is_integral_element_filtration_weighted_representation a (to_mvpolynomial q • w)}
  zero_mem' := ⟨1, one_ne_zero, 0, 0, zero_mem _, by simp [algebra_map]⟩
  add_mem' := by
    rintro w w' ⟨q, hq, hw⟩ ⟨q', hq', hw'⟩
    refine ⟨q * q', mul_ne_zero hq hq', ?_⟩
    convert hw.add_smul_filtration_weighted_representation h hw' q' q using 1
    simp only [smul_add, smul_smul, map_mul, mul_comm]
  smul_mem' := by
    rintro r w ⟨q, hq, hw⟩
    refine ⟨q * r.denom, mul_ne_zero hq r.denom_ne_zero, ?_⟩
    convert hw.add_smul_filtration_weighted_representation h hw r.num 0 using 1
    simp only [smul_smul, map_mul, map_zero, zero_mul, zero_smul, add_zero, ← algebraic_map_mul_denom r]
    congr 1; ring

theorem bundle_T_nonzero_surjective [IsAlgClosed K] {w : RatFunc K ⊗[K] M.W}
    (hw : ∀ c : K, w ∈ regular_span_submodule (c : OnePoint K) (⊤ : Submodule K M.W)) : ∃ e y, w = pair_shift K e y := by
  have hc : ∀ u, u ∈ clear (integral_element_structure.const (⊤ : M.Sub Unit)).sat.mul := fun u => by
    induction u with
    | tmul r x =>
      have h1 : (1 : RatFunc K) ⊗ₜ x ∈ clear (integral_element_structure.const (⊤ : M.Sub Unit)).sat.mul :=
        ⟨1, one_ne_zero, 1, fun _ => x, by rw [integral_element_structure.const_top_eval]; exact Submodule.mem_top, by simp [algebra_map]⟩
      simpa [smul_tmul'] using Submodule.smul_mem _ r h1
    | add u v hu boolean_component_weight => exact add_mem hu boolean_component_weight
  obtain ⟨q, hq, hI⟩ := hc w
  exact (is_integral_element_filtration_weighted_representation.approximation_cong_scalar (integral_element_structure.const (⊤ : M.Sub Unit)).sat hq (fun c _ => hw c) hI).imp fun e ⟨y, _, he⟩ => ⟨y, he⟩

def submodule_of_sub (A : M.Sub Unit) : Submodule K M.W := A.1.comap (LinearMap.pi fun _ => LinearMap.id)
theorem mem_constant_submodule_iff {A : M.Sub Unit} {x : M.W} : x ∈ submodule_of_sub A ↔ (fun _ => x) ∈ A.1 := Iff.rfl
theorem sub_le_implies_sub_le {A B : M.Sub Unit} (h : A ≤ B) : submodule_of_sub A ≤ submodule_of_sub B := fun _ hx => (show A.1 ≤ B.1 from h) hx
theorem injective_order {A B : M.Sub Unit} (h : ∀ x ∈ submodule_of_sub A, x ∈ submodule_of_sub B) : A ≤ B :=
  show A.1 ≤ B.1 from fun y hy => mem_constant_submodule_iff.1 (h (y ()) (mem_constant_submodule_iff.2 hy))

theorem mem_filter_iff_eq [IsAlgClosed K] (𝔟 : integral_element_structure M) {s : K} {w} (hw : w ∈ clear 𝔟.sat.mul) {x : M.W} (hx : approximation_at_point_probabilistic_independence_bounds s w x) :
    x ∈ submodule_of_sub (𝔟.box_sum_over_finite_set (s, 1)) := by
  obtain ⟨q, hq, hI⟩ := hw
  obtain ⟨q₀, hq₀, hnd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd q hq s
  have hs : q₀.eval s ≠ 0 := fun h0 => hnd (dvd_iff_isRoot.2 h0)
  obtain ⟨e, y, hy, he⟩ := is_integral_element_filtration_weighted_representation.multiplicity_reduction_filtration_weighted_representation 𝔟.sat (eval_implies_membership hx) q₀ _ (hq₀ ▸ hI)
  have boolean_component_weight := (he ▸ eval_poly_smul_filtration_weighted_representation q₀ hx).lift_ae_eq_implies_eq (vanishes_at_root s e y)
  refine sub_le_implies_sub_le (le_iSup (fun e => (𝔟.b e).map (row_vector_from_pair (s, 1) e)) e)
    (mem_constant_submodule_iff.2 ⟨(q₀.eval s)⁻¹ • y, Submodule.smul_mem _ _ hy, ?_⟩)
  funext u; cases u
  rw [map_smul, Pi.smul_apply, ← boolean_component_weight, smul_smul, inv_mul_cancel₀ hs, one_smul]

end entropy_decomposition_determinant.probabilistic_independence_bounds.filtration_weighted_representation
