module

public import Proofs.polynomial_closure_family

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace entropy_decomposition_determinant
namespace matrix_step_filtration_foundations
namespace pair_valuation_existence
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K}

theorem natDegree_lt_imp_degree_lt {f : K[X]} {e : ℕ} (h : f.natDegree < e) : f.degree < e :=
  degree_le_natDegree.trans_lt (by exact_mod_cast h)

theorem degree_lt_of_conditional_natDegree {f : K[X]} {e : ℕ} (h : f ≠ 0 → f.natDegree < e) : f.degree < e := by
  rcases eq_or_ne f 0 with rfl | hf
  · exact WithBot.bot_lt_coe e
  · exact natDegree_lt_imp_degree_lt (h hf)

theorem product_degree_bound_polynomial_basis_filtration_scaling_2 {u f : K[X]} {e m e' : ℕ} (hu : u.natDegree ≤ m) (hf : f.degree < e) (h : e + m ≤ e') :
    (u * f).degree < e' := degree_lt_of_conditional_natDegree fun kernel_nonzero_3 => by
  have := (natDegree_lt_iff_degree_lt (right_ne_zero_of_mul kernel_nonzero_3)).2 hf
  have := natDegree_mul_le (p := u) (q := f)
  omega

theorem pow_degree_bound_polynomial_basis_filtration_scaling {i e : ℕ} (h : i < e) : (X ^ i : K[X]).degree < e := natDegree_lt_imp_degree_lt (by simpa using h)

theorem linear_form_degree_bound_charpoly_coeff_vector_truncation (g : Matrix (Fin 2) (Fin 2) K) (i : Fin 2) : (matrix_row_to_poly g i).natDegree ≤ 1 := natDegree_linear_le

theorem matrix_entry_power_degree_bound (g : Matrix (Fin 2) (Fin 2) K) (i : Fin 2) (n : ℕ) : (matrix_row_to_poly g i ^ n).natDegree ≤ n := by
  simpa using natDegree_pow_le_of_le n (linear_form_degree_bound_charpoly_coeff_vector_truncation g i)

def basis_poly_from_matrix_entry (g : Matrix (Fin 2) (Fin 2) K) (e j : ℕ) : K[X] := matrix_row_to_poly g 0 ^ j * matrix_row_to_poly g 1 ^ (e - 1 - j)

theorem degree_bound_of_entry_power (g : Matrix (Fin 2) (Fin 2) K) {e j : ℕ} (h : j < e) : (matrix_row_to_poly g 1 ^ (e - 1 - j)).degree < (e - j : ℕ) :=
  natDegree_lt_imp_degree_lt (by have := matrix_entry_power_degree_bound g 1 (e - 1 - j); omega)

theorem basis_poly_degree_lt_e (g : Matrix (Fin 2) (Fin 2) K) {e j : ℕ} (h : j < e) : (basis_poly_from_matrix_entry g e j).degree < e :=
  product_degree_bound_polynomial_basis_filtration_scaling_2 (matrix_entry_power_degree_bound g 0 j) (degree_bound_of_entry_power g h) (by omega)

theorem poly_spanned_by_basis_family {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {e : ℕ} {f : K[X]} (hf : f.degree < e) :
    ∃ c : Fin e → K, f = ∑ j, c j • basis_poly_from_matrix_entry g e j := by
  have hu : IsUnit (matrix_to_companion_matrix g e).det := (charpoly_det_nonzero hg e).isUnit
  refine ⟨(matrix_to_companion_matrix g e)⁻¹.mulVec fun i => f.coeff i, ?_⟩
  ext n
  rw [finsetSum_coeff]
  rcases lt_or_ge n e with hn | hn
  · have : (matrix_to_companion_matrix g e).mulVec ((matrix_to_companion_matrix g e)⁻¹.mulVec fun i => f.coeff i) ⟨n, hn⟩ = f.coeff n := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec]
    rw [← this, Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl fun j _ => by simp [matrix_to_companion_matrix, basis_poly_from_matrix_entry, mul_comm]
  · rw [(degree_lt_iff_coeff_zero f e).1 hf n hn]
    exact (Finset.sum_eq_zero fun j _ => by
      rw [coeff_smul, (degree_lt_iff_coeff_zero _ e).1 (basis_poly_degree_lt_e g j.2) n hn, smul_zero]).symm

def one_point_coords (e : ℕ) (f : K[X]) (w : M.W) : Fin e → M.W := fun r => f.coeff r • w
def linear_map_matrix_rep (T : K[X] →ₗ[K] K[X]) (e e' : ℕ) : Matrix (Fin e') (Fin e) K := fun r i => (T (X ^ (i : ℕ))).coeff r

theorem coeff_scalar_action_smul (e : ℕ) (c : K) (f : K[X]) (w : M.W) : one_point_coords e (c • f) w = c • one_point_coords e f w := by
  funext r; simp [one_point_coords, mul_smul]
theorem coeff_scalar_action_additive {J : Type*} (s : Finset J) (e : ℕ) (f : J → K[X]) (w : M.W) :
    one_point_coords e (∑ j ∈ s, f j) w = ∑ j ∈ s, one_point_coords e (f j) w := by
  funext r; simp [one_point_coords, finsetSum_coeff, Finset.sum_smul]

theorem mul_left_matrix_eq_linear_map_matrix (u : K[X]) (e e' : ℕ) : poly_shift_matrix u e e' = linear_map_matrix_rep (LinearMap.mulLeft K u) e e' := rfl

theorem linear_map_coeff_expansion_polynomial_basis_filtration_scaling (T : K[X] →ₗ[K] K[X]) {e : ℕ} {f : K[X]} (hf : f.degree < e) (r : ℕ) :
    ∑ i : Fin e, (T (X ^ (i : ℕ))).coeff r * f.coeff i = (T f).coeff r := by
  have : f = ∑ i : Fin e, f.coeff i • X ^ (i : ℕ) := by
    rw [sum_fin (fun i a => a • (X : K[X]) ^ i) (by simp) hf]
    simpa only [smul_eq_C_mul] using (sum_C_mul_X_pow_eq f).symm
  conv_rhs => rw [this]
  simp [finsetSum_coeff, mul_comm]

theorem matrix_action_compat_coeff (T : K[X] →ₗ[K] K[X]) {e : ℕ} (e' : ℕ) {f : K[X]} (hf : f.degree < e) (w : M.W) :
    base_tag_true M.W (linear_map_matrix_rep T e e') (one_point_coords e f w) = one_point_coords e' (T f) w := by
  funext r
  simp only [mulVec_apply_x, linear_map_matrix_rep, one_point_coords, ← mul_smul, ← Finset.sum_smul, linear_map_coeff_expansion_polynomial_basis_filtration_scaling T hf]

theorem matrix_rep_multiplicative_polynomial_basis_filtration_scaling (S T : K[X] →ₗ[K] K[X]) {e e' : ℕ} (e'' : ℕ) (h : ∀ i < e, (T (X ^ i)).degree < e') :
    linear_map_matrix_rep S e' e'' * linear_map_matrix_rep T e e' = linear_map_matrix_rep (S ∘ₗ T) e e'' := by
  ext r i
  exact linear_map_coeff_expansion_polynomial_basis_filtration_scaling S (h i i.2) r

theorem submodule_map_composition (S T : K[X] →ₗ[K] K[X]) {e e' : ℕ} (e'' : ℕ) (h : ∀ i < e, (T (X ^ i)).degree < e')
    (A : M.Sub (Fin e)) : (A.map (linear_map_matrix_rep T e e')).map (linear_map_matrix_rep S e' e'') = A.map (linear_map_matrix_rep (S ∘ₗ T) e e'') := by
  rw [matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_map, matrix_rep_multiplicative_polynomial_basis_filtration_scaling S T e'' h]

theorem mul_matrix_composition (u v : K[X]) {e e' : ℕ} (e'' : ℕ) (h : e + u.natDegree ≤ e') (A : M.Sub (Fin e)) :
    (A.map (poly_shift_matrix u e e')).map (poly_shift_matrix v e' e'') = A.map (poly_shift_matrix (v * u) e e'') := by
  rw [mul_left_matrix_eq_linear_map_matrix, mul_left_matrix_eq_linear_map_matrix, mul_left_matrix_eq_linear_map_matrix, submodule_map_composition _ _ _ fun i hi => product_degree_bound_polynomial_basis_filtration_scaling_2 le_rfl (pow_degree_bound_polynomial_basis_filtration_scaling hi) h,
    LinearMap.mulLeft_mul]

theorem identity_linear_map_matrix_is_one (e : ℕ) : linear_map_matrix_rep (LinearMap.id : K[X] →ₗ[K] K[X]) e e = 1 := by
  ext r i
  simp [linear_map_matrix_rep, coeff_X_pow, Matrix.one_apply, Fin.val_inj]

theorem matrix_rep_additive {J : Type*} (s : Finset J) (T : J → K[X] →ₗ[K] K[X]) (e e' : ℕ) :
    linear_map_matrix_rep (∑ j ∈ s, T j) e e' = ∑ j ∈ s, linear_map_matrix_rep (T j) e e' := by
  ext r i
  simp [linear_map_matrix_rep, finsetSum_coeff, Matrix.sum_apply]

theorem valuation_sum_distributive {ι κ J : Type} [Fintype ι] (s : Finset J) (t : J → Matrix κ ι K) (x : ι → M.W) :
    base_tag_true M.W (∑ j ∈ s, t j) x = ∑ j ∈ s, base_tag_true M.W (t j) x := by
  funext r
  simp only [mulVec_apply_x, Matrix.sum_apply, Finset.sum_smul, Finset.sum_apply]
  exact Finset.sum_comm

theorem valuation_of_block_matrix (g : Matrix (Fin 2) (Fin 2) K) (e : ℕ) (x : Fin e → M.W) :
    base_tag_true M.W (matrix_to_companion_matrix g e) x = ∑ i : Fin e, one_point_coords e (basis_poly_from_matrix_entry g e i) (x i) := by
  funext r
  simp only [mulVec_apply_x, Finset.sum_apply]
  rfl

def bool_injection (g : Matrix (Fin 2) (Fin 2) K) (A : ℕ → M.Sub Unit) (e : ℕ) : M.Sub (Fin e) :=
  (singletons_iInf fun j : Fin e => A j).map (matrix_to_companion_matrix g e)

theorem submodule_map_by_identity_matrix (A : ℕ → M.Sub Unit) (e : ℕ) : bool_injection 1 A e = singletons_iInf fun j : Fin e => A j := by
  rw [bool_injection, charpoly_one_x, matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_one]

theorem constant_vector_in_block_submodule (g : Matrix (Fin 2) (Fin 2) K) (A : ℕ → M.Sub Unit) {e j : ℕ} (hj : j < e) {w : M.W}
    (hw : (fun _ => w) ∈ (A j).1) : one_point_coords e (basis_poly_from_matrix_entry g e j) w ∈ (bool_injection g A e).1 := by
  refine ⟨Pi.single ⟨j, hj⟩ w, (pi_sub_mem_iff _ _).2 fun i => ?_, ?_⟩
  · by_cases h : i = ⟨j, hj⟩
    · simpa [h] using hw
    · rw [Pi.single_eq_of_ne h]; exact (A i).1.zero_mem
  · rw [valuation_of_block_matrix, Finset.sum_eq_single ⟨j, hj⟩ (fun i _ h => ?_) (by simp), Pi.single_eq_same]
    funext r; simp [one_point_coords, h]

theorem polynomial_shift_in_block_submodule {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (A : ℕ → M.Sub Unit) {e i : ℕ} {w : M.W}
    (hw : ∀ r, i ≤ r → (fun _ => w) ∈ (A r).1) {f : K[X]} (hf : f.degree < (e - i : ℕ)) :
    one_point_coords e (matrix_row_to_poly g 0 ^ i * f) w ∈ (bool_injection g A e).1 := by
  obtain ⟨c, rfl⟩ := poly_spanned_by_basis_family hg hf
  rw [Finset.mul_sum, coeff_scalar_action_additive]
  refine Submodule.sum_mem _ fun j _ => ?_
  have hj := j.2
  have : matrix_row_to_poly g 0 ^ i * basis_poly_from_matrix_entry g (e - i) j = basis_poly_from_matrix_entry g e (i + j) := by
    rw [basis_poly_from_matrix_entry, basis_poly_from_matrix_entry, pow_add, mul_assoc, show e - i - 1 - j = e - 1 - (i + j) by omega]
  rw [mul_smul_comm, coeff_scalar_action_smul, this]
  exact Submodule.smul_mem _ _ (constant_vector_in_block_submodule g A (by omega) (hw _ (by omega)))

theorem block_submodule_map_leq_bound (g : Matrix (Fin 2) (Fin 2) K) (A : ℕ → M.Sub Unit) (T : K[X] →ₗ[K] K[X]) {e e' : ℕ}
    {B : M.Sub (Fin e')} (h : ∀ i < e, ∀ w, (fun _ => w) ∈ (A i).1 → one_point_coords e' (T (basis_poly_from_matrix_entry g e i)) w ∈ B.1) :
    (bool_injection g A e).map (linear_map_matrix_rep T e e') ≤ B := by
  rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
  rw [valuation_of_block_matrix, map_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [matrix_action_compat_coeff T e' (basis_poly_degree_lt_e g i.2)]
  exact h i i.2 _ ((pi_sub_mem_iff _ _).1 hx i)

theorem block_submodule_map_between_matrices (g : Matrix (Fin 2) (Fin 2) K) {g' : Matrix (Fin 2) (Fin 2) K} (hg' : g'.det ≠ 0)
    {A A' : ℕ → M.Sub Unit} (T : K[X] →ₗ[K] K[X]) {e e' : ℕ} (σ : ℕ → ℕ) (hA : ∀ i r, σ i ≤ r → A i ≤ A' r)
    (h : ∀ i < e, ∃ f : K[X], f.degree < (e' - σ i : ℕ) ∧ T (basis_poly_from_matrix_entry g e i) = matrix_row_to_poly g' 0 ^ σ i * f) :
    (bool_injection g A e).map (linear_map_matrix_rep T e e') ≤ bool_injection g' A' e' := by
  refine block_submodule_map_leq_bound g A T fun i hi w hw => ?_
  obtain ⟨f, hf, e⟩ := h i hi
  rw [e]
  exact polynomial_shift_in_block_submodule hg' A' (fun r hr => hA i r hr hw) hf

theorem filtration_monotone_inclusion {a : good_tuple_structure_truncated_gauge_approximation M} (h : a.is_stable_under_polynomials) {e e' : ℕ} (he : e ≤ e') : (a e).map (poly_shift_matrix 1 e e') ≤ a e' := by
  induction e', he using Nat.le_induction with
  | base => rw [mul_left_matrix_eq_linear_map_matrix, LinearMap.mulLeft_one, identity_linear_map_matrix_is_one, matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_one]
  | succ n hn ih =>
    have := (matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_mono _ ih).trans (h 0 1 n)
    rw [binary_fn_equals_poly_fn, mul_matrix_composition _ _ _ (by simpa using hn)] at this
    simpa using this

theorem filtration_X_power_inclusion {a : good_tuple_structure_truncated_gauge_approximation M} (h : a.is_stable_under_polynomials) (i : ℕ) {e e' : ℕ} (he : e + i ≤ e') :
    (a e).map (poly_shift_matrix (X ^ i) e e') ≤ a e' := by
  induction i generalizing e with
  | zero => simpa using filtration_monotone_inclusion h he
  | succ i ih =>
    have := (matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_mono _ (h 1 0 e)).trans (ih (e := e + 1) (by omega))
    rw [binary_fn_equals_poly_fn, mul_matrix_composition _ _ _ (by simp)] at this
    simpa [pow_succ] using this

theorem filtration_polynomial_inclusion {a : good_tuple_structure_truncated_gauge_approximation M} (h : a.is_stable_under_polynomials) {u : K[X]} {e e' : ℕ} (he : e + u.natDegree ≤ e') :
    (a e).map (poly_shift_matrix u e e') ≤ a e' := by
  have : poly_shift_matrix u e e' = ∑ i ∈ Finset.range (u.natDegree + 1), u.coeff i • poly_shift_matrix (X ^ i) e e' := by
    ext r j
    conv_lhs => rw [poly_shift_matrix, u.as_sum_range_C_mul_X_pow, Finset.sum_mul, finsetSum_coeff]
    simp [Matrix.sum_apply, poly_shift_matrix, mul_assoc]
  rintro _ ⟨x, hx, rfl⟩
  rw [this, valuation_sum_distributive]
  refine Submodule.sum_mem _ fun i hi => ?_
  rw [matrix_toLin_smul_apply]
  exact Submodule.smul_mem _ _ (filtration_X_power_inclusion h i (by have := Finset.mem_range.1 hi; omega) ⟨x, hx, rfl⟩)

end pair_valuation_existence
end matrix_step_filtration_foundations
end entropy_decomposition_determinant
