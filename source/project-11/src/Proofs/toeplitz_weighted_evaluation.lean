module

public import Proofs.dual_lift_valuation_span
public import Proofs.lattice_valuation_filtration
public import Proofs.poly_degree_bounds_3

@[expose] public section

open Polynomial TensorProduct
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.filtration_weighted_representation
open matrix_step_filtration_foundations
variable {K : Type} [Field K]

section Module
variable {W : Type} [AddCommGroup W] [Module K W]
variable (K) in
def pair_shift (e : ℕ) : (Fin e → W) →ₗ[K] RatFunc K ⊗[K] W :=
  ∑ i : Fin e, TensorProduct.mk K (RatFunc K) W (binomial_poly_def (X ^ (i : ℕ))) ∘ₗ LinearMap.proj i
theorem finsupp_of_poly_eval (e : ℕ) (x : Fin e → W) : pair_shift K e x = ∑ i : Fin e, binomial_poly_def (X ^ (i : ℕ) : K[X]) ⊗ₜ x i := by
  simp only [pair_shift, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply, mk_apply]

theorem matrix_polynomial_weighted_identity {J : Type} [Fintype J] {e : ℕ} (f : J → K[X]) (t : Matrix (Fin e) J K)
    (ht : ∀ r j, t r j = (f j).coeff r) (x : J → W) (h : ∀ j, (f j).degree < e ∨ x j = 0) :
    pair_shift K e (base_tag_true W t x) = ∑ j, binomial_poly_def (f j) ⊗ₜ x j := by
  simp only [finsupp_of_poly_eval, mulVec_apply_x, tmul_sum, ← smul_tmul, ht]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases h j with hj | hj
  · rw [← sum_tmul]
    congr 1
    conv_rhs => rw [← (f j).sum_C_mul_X_pow_eq, ← sum_fin _ (by simp) hj, map_sum]
    exact Finset.sum_congr rfl fun r _ => by rw [map_mul, RatFunc.algebraMap_C, RatFunc.smul_eq_C_mul]
  · simp [hj]

theorem eval_toeplitz_poly_smul {q : K[X]} {e e' : ℕ} (h : e + q.natDegree ≤ e') (x : Fin e → W) :
    pair_shift K e' (base_tag_true W (poly_shift_matrix q e e') x) = binomial_poly_def q • pair_shift K e x := by
  rw [matrix_polynomial_weighted_identity (fun i : Fin e => q * X ^ (i : ℕ)) (poly_shift_matrix q e e') (fun _ _ => rfl) x
    fun j => .inl (pair_valuation_existence.product_degree_bound_polynomial_basis_filtration_scaling_2 le_rfl (pair_valuation_existence.pow_degree_bound_polynomial_basis_filtration_scaling j.2) h), finsupp_of_poly_eval, Finset.smul_sum]
  simp only [map_mul, smul_tmul', smul_eq_mul]

theorem eval_toeplitz_linear_factor (c : K) (e : ℕ) (u : Fin e → W) :
    pair_shift K e (base_tag_true W (matrix_to_companion_matrix (one_point_to_matrix_matrix_step_filtration_foundations (c : OnePoint K)) e) u) = ∑ j : Fin e, binomial_poly_def ((X - C c) ^ (j : ℕ)) ⊗ₜ u j := by
  refine matrix_polynomial_weighted_identity _ _ (fun r j => ?_) u fun j => .inl (pair_valuation_existence.natDegree_lt_imp_degree_lt (by simp [natDegree_pow]))
  simp [matrix_to_companion_matrix, matrix_row_to_poly, one_point_to_matrix_matrix_step_filtration_foundations, sub_eq_add_neg]

theorem vanishes_at_root (c : K) (e : ℕ) (x : Fin e → W) : approximation_at_point_probabilistic_independence_bounds c (pair_shift K e x) (base_tag_true W (pair_to_monomial_matrix (c, 1) e) x ()) := by
  rw [finsupp_of_poly_eval, mulVec_apply_x]
  exact relation_finite_sum _ fun i _ => by simpa [pair_to_monomial_matrix] using tensor_eval_eigenrelation c (X ^ (i : ℕ)) (x i)

theorem extend_evaluation_vector {e' : ℕ} (y : Fin e' → W) {q : K[X]} (hq : q ≠ 0) {c : ℤ} {e : ℕ}
    (he : (q.natDegree : ℤ) < c + e)
    (h : (RatFunc.X ^ c * (binomial_poly_def q)⁻¹) • pair_shift K e' y ∈ regular_span_submodule OnePoint.infty (⊤ : Submodule K W)) :
    ∃ x : Fin e → W, pair_shift K e x = pair_shift K e' y := by
  refine ⟨base_tag_true W (poly_shift_matrix (1 : K[X]) e' e) y, ?_⟩
  rw [matrix_polynomial_weighted_identity (fun j : Fin e' => (X : K[X]) ^ (j : ℕ)) (poly_shift_matrix 1 e' e) (fun _ _ => by simp [poly_shift_matrix]) y, finsupp_of_poly_eval]
  intro j
  refine (lt_or_ge (j : ℕ) e).imp pair_valuation_existence.pow_degree_bound_polynomial_basis_filtration_scaling fun hj => (Module.forall_dual_apply_eq_zero_iff K _).1 fun φ => ?_
  have hφ := co_in_cone φ h
  rw [map_smul, finsupp_of_poly_eval, dual_lift_on_sum, smul_eq_mul, mul_assoc, mul_comm _⁻¹, ← div_eq_mul_inv] at hφ
  set p := ∑ i : Fin e', φ (y i) • (X ^ (i : ℕ) : K[X]) with hp
  have hc : p.coeff j = φ (y j) := by simp [hp, finsetSum_coeff, coeff_X_pow, Fin.val_inj]
  rw [← hc]
  rcases eq_or_ne p 0 with h₀ | h₀
  · simp [h₀]
  · have := (vanish_at_infty_iff_degree_bound c h₀ hq).1 hφ
    exact coeff_eq_zero_of_natDegree_lt (by omega)
end Module

variable {M : finite_strict_complete_distance.{0} K} {a : good_tuple_structure_truncated_gauge_approximation M}

def is_integral_element_filtration_weighted_representation (a : good_tuple_structure_truncated_gauge_approximation M) (w : RatFunc K ⊗[K] M.W) : Prop := ∃ e, ∃ y ∈ (a e).1, w = pair_shift K e y

theorem is_integral_element_filtration_weighted_representation.is_integral_element_add (h : a.is_stable_under_polynomials) {w w'} (hw : is_integral_element_filtration_weighted_representation a w) (hw' : is_integral_element_filtration_weighted_representation a w') (q q' : K[X]) :
    is_integral_element_filtration_weighted_representation a (binomial_poly_def q • w + binomial_poly_def q' • w') := by
  obtain ⟨e, y, hy, rfl⟩ := hw
  obtain ⟨e', y', hy', rfl⟩ := hw'
  have he : e + q.natDegree ≤ e + q.natDegree + (e' + q'.natDegree) := by omega
  have coroot_commutes_with_other_e : e' + q'.natDegree ≤ e + q.natDegree + (e' + q'.natDegree) := by omega
  exact ⟨_, _, add_mem (pair_valuation_existence.filtration_polynomial_inclusion h he ⟨y, hy, rfl⟩) (pair_valuation_existence.filtration_polynomial_inclusion h coroot_commutes_with_other_e ⟨y', hy', rfl⟩),
    by rw [map_add, eval_toeplitz_poly_smul he, eval_toeplitz_poly_smul coroot_commutes_with_other_e]⟩

theorem is_integral_element_filtration_weighted_representation.is_integral_element_cancel_scalar (h : a.truncation_cone_approximation) {c : K} {w} (hw : w ∈ regular_span_submodule (c : OnePoint K) (⊤ : Submodule K M.W))
    (h' : is_integral_element_filtration_weighted_representation a (teichm_ller_lift c • w)) : is_integral_element_filtration_weighted_representation a w := by
  obtain ⟨e, y, hy, he⟩ := h'
  have inj : ∀ {u u' : RatFunc K ⊗[K] M.W}, teichm_ller_lift c • u = teichm_ller_lift c • u' → u = u' := fun h =>
    smul_right_injective _ (ne_zero_filtration_weighted_representation c) h
  cases e with
  | zero => exact ⟨0, y, hy, inj (by simp [he, finsupp_of_poly_eval])⟩
  | succ e =>
    have h₀ : base_tag_true M.W (pair_to_monomial_matrix (c, 1) (e + 1)) y () = 0 := (he ▸ vanishes_at_root c _ y).unique_2 (nilpotent_action_gives_zero hw)
    have hk : y ∈ (matroid_structure_entropy_decomposition_determinant_2.Sub.reindex_T (M := M.tomatroid_structure_entropy_decomposition_determinant_2) (pair_to_monomial_matrix (c, 1) (e + 1)) ⊥).1 := funext fun _ => h₀
    rw [pair_kernel_is_line (by simp)] at hk
    obtain ⟨y', -, rfl⟩ := hk
    refine ⟨e, y', by rw [← h 1 (-c) e (by simp)]; exact hy, inj ?_⟩
    rw [he, binary_fn_equals_poly_fn, eval_toeplitz_poly_smul (Nat.add_le_add_left natDegree_linear_le e), ← eval_X_sub_C]
    simp [sub_eq_add_neg]

theorem is_integral_element_filtration_weighted_representation.approx_scalar_family [IsAlgClosed K] (h : a.truncation_cone_approximation) {q : K[X]} (hq : q ≠ 0) {w}
    (hw : ∀ c, q.eval c = 0 → w ∈ regular_span_submodule (c : OnePoint K) (⊤ : Submodule K M.W)) (h' : is_integral_element_filtration_weighted_representation a (binomial_poly_def q • w)) :
    is_integral_element_filtration_weighted_representation a w := by
  induction hn : q.natDegree generalizing q with
  | zero =>
    obtain ⟨r, rfl⟩ := natDegree_eq_zero.1 hn
    have := h'.is_integral_element_add h.mul h' (C r⁻¹) 0
    rwa [map_zero, zero_smul, add_zero, smul_smul, ← map_mul, ← C_mul, inv_mul_cancel₀ (C_ne_zero.1 hq), C_1, map_one,
      one_smul] at this
  | succ n ih =>
    obtain ⟨c, hc⟩ := IsAlgClosed.exists_root q (degree_ne_of_natDegree_ne (n := 0) (by omega))
    obtain ⟨q', rfl⟩ := dvd_iff_isRoot.2 hc
    have hq' : q' ≠ 0 := right_ne_zero_of_mul hq
    rw [map_mul, eval_X_sub_C, mul_smul] at h'
    refine ih hq' (fun c' hc' => hw c' (by simp [hc'])) (h'.is_integral_element_cancel_scalar h (scalar_mul_preserves_span_filtration_weighted_representation (eval_C_mem_subalgebra_at_point c q') (hw c hc))) ?_
    rw [natDegree_mul (X_sub_C_ne_zero c) hq', natDegree_X_sub_C] at hn
    omega

def clear (h : a.is_stable_under_polynomials) : Submodule (RatFunc K) (RatFunc K ⊗[K] M.W) where
  carrier := {w | ∃ q : K[X], q ≠ 0 ∧ is_integral_element_filtration_weighted_representation a (binomial_poly_def q • w)}
  zero_mem' := ⟨1, one_ne_zero, 0, 0, zero_mem _, by rw [smul_zero, map_zero]⟩
  add_mem' := by
    rintro w w' ⟨q, hq, hw⟩ ⟨q', hq', hw'⟩
    refine ⟨q * q', mul_ne_zero hq hq', ?_⟩
    convert hw.is_integral_element_add h hw' q' q using 1
    simp only [smul_add, smul_smul, map_mul, mul_comm]
  smul_mem' := by
    rintro r w ⟨q, hq, hw⟩
    refine ⟨q * r.denom, mul_ne_zero hq r.denom_ne_zero, ?_⟩
    convert hw.is_integral_element_add h hw r.num 0 using 1
    simp only [smul_smul, map_mul, map_zero, zero_mul, zero_smul, add_zero, ← denom_mul_ratFunc r]
    congr 1; ring

theorem pi_T_nonzero_implies_sigma [IsAlgClosed K] {w : RatFunc K ⊗[K] M.W}
    (hw : ∀ c : K, w ∈ regular_span_submodule (c : OnePoint K) (⊤ : Submodule K M.W)) : ∃ e y, w = pair_shift K e y := by
  have hs : good_tuple_structure_truncated_gauge_approximation.truncation_cone_approximation (M := M) fun _ => ⊤ := fun _ _ _ _ => matroid_structure_entropy_decomposition_determinant_2.Sub.sub_comap_top _
  have : w ∈ clear hs.mul := by
    clear hw
    induction w with
    | add _ _ h h' => exact add_mem h h'
    | tmul r x =>
      have : (1 : RatFunc K) ⊗ₜ[K] x ∈ clear hs.mul := ⟨1, one_ne_zero, 1, fun _ => x, trivial, by simp [finsupp_of_poly_eval]⟩
      simpa [smul_tmul'] using Submodule.smul_mem _ r this
  obtain ⟨q, hq, h⟩ := this
  obtain ⟨e, y, -, h⟩ := h.approx_scalar_family hs hq fun c _ => hw c
  exact ⟨e, y, h⟩

def submodule_of_sub (A : M.Sub Unit) : Submodule K M.W := A.1.comap (LinearMap.pi fun _ => LinearMap.id)
theorem mem_constant_submodule_iff {A : M.Sub Unit} {x : M.W} : x ∈ submodule_of_sub A ↔ (fun _ => x) ∈ A.1 := Iff.rfl
theorem sub_unit_le_implies_mem {A B : M.Sub Unit} (h : A ≤ B) : submodule_of_sub A ≤ submodule_of_sub B := Submodule.comap_mono h
theorem submodule_le_imp_sub_le {A B : M.Sub Unit} (h : ∀ x ∈ submodule_of_sub A, x ∈ submodule_of_sub B) : A ≤ B := fun x hx => h (x ()) hx

theorem mem_fiber_set [IsAlgClosed K] (𝔟 : integral_element_structure M) {s : K} {w} (hw : w ∈ clear 𝔟.sat.mul) {x : M.W} (hx : approximation_at_point_probabilistic_independence_bounds s w x) :
    x ∈ submodule_of_sub (𝔟.support_pair (s, 1)) := by
  obtain ⟨q, hq, h⟩ := hw
  obtain ⟨q', e', hq'⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd q hq s
  rw [e', map_mul, mul_smul] at h
  have boolean_component_weight := polynomial_smul_preserves_eigenrelation q' hx
  obtain ⟨e, y, hy, he⟩ := h.approx_scalar_family 𝔟.sat (pow_ne_zero _ (X_sub_C_ne_zero s)) fun c hc => by
    obtain rfl : c = s := by
      rw [eval_pow] at hc
      simpa [sub_eq_zero] using pow_eq_zero_iff'.1 hc |>.1
    exact has_eigenvalue_implies_in_eigenspace boolean_component_weight
  have hy' : base_tag_true M.W (pair_to_monomial_matrix (s, 1) e) y () ∈ submodule_of_sub (𝔟.support_pair (s, 1)) :=
    sub_unit_le_implies_mem (le_iSup (fun e => (𝔟.b e).map (pair_to_monomial_matrix (s, 1) e)) e) ⟨y, hy, rfl⟩
  rw [he] at boolean_component_weight
  rw [← boolean_component_weight.unique_2 (vanishes_at_root s e y)] at hy'
  exact (Submodule.smul_mem_iff _ fun h₀ => hq' (dvd_iff_isRoot.2 h₀)).1 hy'

end entropy_decomposition_determinant.probabilistic_independence_bounds.filtration_weighted_representation
