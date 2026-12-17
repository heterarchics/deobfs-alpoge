module

public import Proofs.polynomial_closure_family

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace entropy_decomposition_determinant
namespace matrix_step_filtration_foundations
namespace growth_bound_structure
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K}

theorem natDegree_lt_imp_degree_lt {f : K[X]} {e : ℕ} (h : f.natDegree < e) : f.degree < e :=
  degree_le_natDegree.trans_lt (by exact_mod_cast h)

theorem natDegree_lt_implies_degree_lt {f : K[X]} {e : ℕ} (h : f ≠ 0 → f.natDegree < e) : f.degree < e := by
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  · exact natDegree_lt_imp_degree_lt (h hf)

theorem product_degree_bound_polynomial_basis_filtration_scaling_3 {u f : K[X]} {e m e' : ℕ} (hu : u.natDegree ≤ m) (hf : f.degree < e)
    (h : e + m ≤ e') :
    (u * f).degree < e' := by
  refine natDegree_lt_implies_degree_lt fun h0 => ?_
  have := (natDegree_lt_iff_degree_lt (right_ne_zero_of_mul h0)).2 hf
  have := natDegree_mul_le (p := u) (q := f)
  omega

theorem monomial_degree_lt_polynomial_basis_filtration_scaling {i e : ℕ} (h : i < e) : (X ^ i : K[X]).degree < e :=
  natDegree_lt_imp_degree_lt (by rw [natDegree_X_pow]; exact h)

theorem matrix_column_poly_degree_le_one (g : Matrix (Fin 2) (Fin 2) K) (i : Fin 2) : (matrix_row_to_poly g i).natDegree ≤ 1 :=
  natDegree_linear_le

theorem matrix_entry_polynomial_power_degree_bound (g : Matrix (Fin 2) (Fin 2) K) (i : Fin 2) (n : ℕ) :
    (matrix_row_to_poly g i ^ n).natDegree ≤ n :=
  by simpa using natDegree_pow_le_of_le n (matrix_column_poly_degree_le_one g i)

def ext_galois_basis (g : Matrix (Fin 2) (Fin 2) K) (e j : ℕ) : K[X] := matrix_row_to_poly g 0 ^ j * matrix_row_to_poly g 1 ^ (e - 1 - j)

theorem matrix_entry_power_degree_strict_bound (g : Matrix (Fin 2) (Fin 2) K) {e j : ℕ} (h : j < e) :
    (matrix_row_to_poly g 1 ^ (e - 1 - j)).degree < (e - j : ℕ) :=
  natDegree_lt_imp_degree_lt ((matrix_entry_polynomial_power_degree_bound g 1 _).trans_lt (by omega))

theorem basis_poly_degree_lt_e (g : Matrix (Fin 2) (Fin 2) K) {e j : ℕ} (h : j < e) : (ext_galois_basis g e j).degree < e :=
  product_degree_bound_polynomial_basis_filtration_scaling_3 (matrix_entry_polynomial_power_degree_bound g 0 j) (matrix_entry_power_degree_strict_bound g h) (by omega)

theorem poly_span_by_matrix_columns {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {e : ℕ} {f : K[X]}
    (hf : f.degree < e) :
    ∃ c : Fin e → K, f = ∑ j, c j • ext_galois_basis g e j := by
  classical
  obtain ⟨c, hc⟩ := Matrix.mulVec_surjective_iff_isUnit.2
    ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 (matrix_map_det_nonzero hg e)))
    fun i : Fin e => f.coeff i
  refine ⟨c, ext fun n => ?_⟩
  rw [finsetSum_coeff]
  simp only [coeff_smul, smul_eq_mul]
  by_cases hn : n < e
  · simp [← congrFun hc ⟨n, hn⟩, Matrix.mulVec, dotProduct, left_J_negation, ext_galois_basis, mul_comm]
  · have hn : (e : WithBot ℕ) ≤ n := by exact_mod_cast not_lt.1 hn
    simp [coeff_eq_zero_of_degree_lt (hf.trans_le hn),
      fun j : Fin e => coeff_eq_zero_of_degree_lt ((basis_poly_degree_lt_e g j.2).trans_le hn)]

def fin_enum_to_poly_ring (e : ℕ) (f : K[X]) (w : M.W) : Fin e → M.W := fun r => f.coeff r • w
def linear_map_coeff_matrix (T : K[X] →ₗ[K] K[X]) (e e' : ℕ) : Matrix (Fin e') (Fin e) K :=
  fun r i => (T (X ^ (i : ℕ))).coeff r

theorem eval_smul_linear_polynomial_basis_filtration_scaling (e : ℕ) (c : K) (f : K[X]) (w : M.W) : fin_enum_to_poly_ring e (c • f) w = c • fin_enum_to_poly_ring e f w := by
  funext r
  simp [fin_enum_to_poly_ring, mul_smul]

theorem eval_finset_sum_linear {J : Type*} (s : Finset J) (e : ℕ) (f : J → K[X]) (w : M.W) :
    fin_enum_to_poly_ring e (∑ j ∈ s, f j) w = ∑ j ∈ s, fin_enum_to_poly_ring e (f j) w := by
  funext r
  simp [fin_enum_to_poly_ring, finsetSum_coeff, Finset.sum_smul]

theorem mul_left_matrix_eq_linear_map_matrix (u : K[X]) (e e' : ℕ) : poly_coeff_matrix_matrix_step_filtration_foundations u e e' = linear_map_coeff_matrix (LinearMap.mulLeft K u) e e' := rfl

theorem coeff_of_linear_map_apply (T : K[X] →ₗ[K] K[X]) {e : ℕ} {f : K[X]} (hf : f.degree < e) (r : ℕ) :
    ∑ i : Fin e, (T (X ^ (i : ℕ))).coeff r * f.coeff i = (T f).coeff r := by
  by_cases h0 : f = 0
  · simp [h0]
  have hn := (natDegree_lt_iff_degree_lt h0).2 hf
  conv_rhs => rw [as_sum_range' f e hn]
  simp [finsetSum_coeff, Finset.sum_range, ← smul_X_eq_monomial, mul_comm]

theorem matrix_eval_commutes (T : K[X] →ₗ[K] K[X]) {e : ℕ} (e' : ℕ) {f : K[X]} (hf : f.degree < e)
    (w : M.W) :
    multiplicative_action_instance M.W (linear_map_coeff_matrix T e e') (fin_enum_to_poly_ring e f w) = fin_enum_to_poly_ring e' (T f) w := by
  funext r
  simp only [mulVec_apply_x, linear_map_coeff_matrix, fin_enum_to_poly_ring, smul_smul, ← Finset.sum_smul, coeff_of_linear_map_apply T hf]

theorem coeff_matrix_mul_composition (S T : K[X] →ₗ[K] K[X]) {e e' : ℕ} (e'' : ℕ)
    (h : ∀ i < e, (T (X ^ i)).degree < e') :
    linear_map_coeff_matrix S e' e'' * linear_map_coeff_matrix T e e' = linear_map_coeff_matrix (S ∘ₗ T) e e'' := by
  ext r i
  simp only [Matrix.mul_apply, linear_map_coeff_matrix, LinearMap.comp_apply]
  exact coeff_of_linear_map_apply S (h i i.2) r

theorem sub_module_map_composition (S T : K[X] →ₗ[K] K[X]) {e e' : ℕ} (e'' : ℕ)
    (h : ∀ i < e, (T (X ^ i)).degree < e')
    (A : M.Sub (Fin e)) :
    (A.map (linear_map_coeff_matrix T e e')).map (linear_map_coeff_matrix S e' e'') = A.map (linear_map_coeff_matrix (S ∘ₗ T) e e'') := by
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp, coeff_matrix_mul_composition S T e'' h]

theorem sub_module_map_mul_composition (u v : K[X]) {e e' : ℕ} (e'' : ℕ) (h : e + u.natDegree ≤ e')
    (A : M.Sub (Fin e)) :
    (A.map (poly_coeff_matrix_matrix_step_filtration_foundations u e e')).map (poly_coeff_matrix_matrix_step_filtration_foundations v e' e'') = A.map (poly_coeff_matrix_matrix_step_filtration_foundations (v * u) e e'') := by
  simp only [mul_left_matrix_eq_linear_map_matrix]
  rw [sub_module_map_composition _ _ e'' fun i hi => product_degree_bound_polynomial_basis_filtration_scaling_3 le_rfl (monomial_degree_lt_polynomial_basis_filtration_scaling hi) h]
  congr 2
  exact LinearMap.ext fun p => by simp

theorem coeff_matrix_id_is_one (e : ℕ) : linear_map_coeff_matrix (LinearMap.id : K[X] →ₗ[K] K[X]) e e = 1 := by
  ext r i
  simp [linear_map_coeff_matrix, Matrix.one_apply, coeff_X_pow, Fin.val_inj]

theorem coeff_matrix_sum {J : Type*} (s : Finset J) (T : J → K[X] →ₗ[K] K[X]) (e e' : ℕ) :
    linear_map_coeff_matrix (∑ j ∈ s, T j) e e' = ∑ j ∈ s, linear_map_coeff_matrix (T j) e e' := by
  ext r i
  simp [linear_map_coeff_matrix, Matrix.sum_apply, LinearMap.sum_apply, finsetSum_coeff]

theorem matrix_action_sum {ι κ J : Type} [Fintype ι] (s : Finset J) (t : J → Matrix κ ι K) (x : ι → M.W) :
    multiplicative_action_instance M.W (∑ j ∈ s, t j) x = ∑ j ∈ s, multiplicative_action_instance M.W (t j) x := by
  ext k
  simp only [mulVec_apply_x, Finset.sum_apply, Matrix.sum_apply, Finset.sum_smul]
  exact Finset.sum_comm

theorem matrix_action_via_eval (g : Matrix (Fin 2) (Fin 2) K) (e : ℕ) (x : Fin e → M.W) :
    multiplicative_action_instance M.W (left_J_negation g e) x = ∑ i : Fin e, fin_enum_to_poly_ring e (ext_galois_basis g e i) (x i) := by
  funext r
  rw [mulVec_apply_x, Finset.sum_apply]
  rfl

def sigma_w_bound (g : Matrix (Fin 2) (Fin 2) K) (A : ℕ → M.Sub Unit) (e : ℕ) : M.Sub (Fin e) :=
  (singletons_iInf fun j : Fin e => A j).map (left_J_negation g e)

theorem sub_module_iterated_eq_fin (A : ℕ → M.Sub Unit) (e : ℕ) : sigma_w_bound 1 A e = singletons_iInf fun j : Fin e => A j := by
  simp only [sigma_w_bound, matrix_fn_identity, matroid_structure_entropy_decomposition_determinant_4.Sub.map_one_eq_self]

theorem eval_column_in_submodule (g : Matrix (Fin 2) (Fin 2) K) (A : ℕ → M.Sub Unit) {e j : ℕ} (hj : j < e)
    {w : M.W}
    (hw : (fun _ => w) ∈ (A j).1) : fin_enum_to_poly_ring e (ext_galois_basis g e j) w ∈ (sigma_w_bound g A e).1 := by
  classical
  rw [sigma_w_bound, matroid_structure_entropy_decomposition_determinant_4.Sub.mem_map_iff_exists]
  refine ⟨Pi.single (⟨j, hj⟩ : Fin e) w, (pi_mem_iff_forall _ _).2 fun i => ?_, ?_⟩
  · rcases eq_or_ne i ⟨j, hj⟩ with rfl | hi
    · simpa using hw
    · convert (A i).1.zero_mem using 1
      exact funext fun _ => by simp [Pi.single_eq_of_ne hi]
  · rw [matrix_action_via_eval, Fintype.sum_eq_single (⟨j, hj⟩ : Fin e)]
    · simp
    exact fun i hi => funext fun r => by simp [fin_enum_to_poly_ring, Pi.single_eq_of_ne hi]

theorem shifted_eval_in_submodule {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (A : ℕ → M.Sub Unit)
    {e i : ℕ} {w : M.W}
    (hw : ∀ r, i ≤ r → (fun _ => w) ∈ (A r).1) {f : K[X]} (hf : f.degree < (e - i : ℕ)) :
    fin_enum_to_poly_ring e (matrix_row_to_poly g 0 ^ i * f) w ∈ (sigma_w_bound g A e).1 := by
  obtain ⟨c, rfl⟩ := poly_span_by_matrix_columns hg hf
  rw [Finset.mul_sum, eval_finset_sum_linear]
  refine (sigma_w_bound g A e).1.sum_mem fun k _ => ?_
  have hk : i + k < e := by have := k.2; omega
  have hb : matrix_row_to_poly g 0 ^ i * (c k • ext_galois_basis g (e - i) k) = c k • ext_galois_basis g e (i + k) := by
    simp only [mul_smul_comm, ext_galois_basis, ← mul_assoc, ← pow_add,
      show e - i - 1 - (k : ℕ) = e - 1 - (i + k) by omega]
  rw [hb, eval_smul_linear_polynomial_basis_filtration_scaling]
  exact (sigma_w_bound g A e).1.smul_mem _ (eval_column_in_submodule g A hk (hw _ (Nat.le_add_right i k)))

theorem map_submodule_bound_via_membership (g : Matrix (Fin 2) (Fin 2) K) (A : ℕ → M.Sub Unit) (T : K[X] →ₗ[K] K[X])
    {e e' : ℕ}
    {B : M.Sub (Fin e')}
    (h : ∀ i < e, ∀ w, (fun _ => w) ∈ (A i).1 → fin_enum_to_poly_ring e' (T (ext_galois_basis g e i)) w ∈ B.1) :
    (sigma_w_bound g A e).map (linear_map_coeff_matrix T e e') ≤ B := by
  rw [sigma_w_bound, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp, matroid_structure_entropy_decomposition_determinant_4.Sub.map_le_iff_le_comap_2, matroid_structure_entropy_decomposition_determinant_4.Sub.le_iff_forall_b_le]
  intro x hx
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.mem_preimage_iff_x, action_composition_group_action_height_bounds_2, matrix_action_via_eval, map_sum]
  refine B.1.sum_mem fun i _ => ?_
  rw [matrix_eval_commutes T e' (basis_poly_degree_lt_e g i.2)]
  exact h i i.2 _ ((pi_mem_iff_forall _ x).1 hx i)

theorem map_submodule_bound_via_degree_factorization (g : Matrix (Fin 2) (Fin 2) K) {g' : Matrix (Fin 2) (Fin 2) K}
    (hg' : g'.det ≠ 0)
    {A A' : ℕ → M.Sub Unit} (T : K[X] →ₗ[K] K[X]) {e e' : ℕ} (σ : ℕ → ℕ)
    (hA : ∀ i r, σ i ≤ r → A i ≤ A' r)
    (h : ∀ i < e, ∃ f : K[X], f.degree < (e' - σ i : ℕ) ∧ T (ext_galois_basis g e i) = matrix_row_to_poly g' 0 ^ σ i * f) :
    (sigma_w_bound g A e).map (linear_map_coeff_matrix T e e') ≤ sigma_w_bound g' A' e' := by
  refine map_submodule_bound_via_membership g A T fun i hi w hw => ?_
  obtain ⟨f, hf, hT⟩ := h i hi
  rw [hT]
  exact shifted_eval_in_submodule hg' A' (fun r hr => matroid_structure_entropy_decomposition_determinant_4.Sub.le_iff_forall_b_le.1 (hA i r hr) hw) hf

private theorem transition_matrix_one_is_identity (e : ℕ) : poly_coeff_matrix_matrix_step_filtration_foundations (1 : K[X]) e e = 1 := by
  rw [mul_left_matrix_eq_linear_map_matrix, LinearMap.mulLeft_one, coeff_matrix_id_is_one]

private theorem iterated_degree_one_transition_bound {a : compatible_family_truncated_gauge_approximation M} {v : K[X]} (boolean_component_weight : v.natDegree ≤ 1)
    (h : ∀ n, (a n).map (poly_coeff_matrix_matrix_step_filtration_foundations v n (n + 1)) ≤ a (n + 1)) (e d : ℕ) :
    (a e).map (poly_coeff_matrix_matrix_step_filtration_foundations (v ^ d) e (e + d)) ≤ a (e + d) := by
  induction d with
  | zero => rw [pow_zero, add_zero, transition_matrix_one_is_identity, matroid_structure_entropy_decomposition_determinant_4.Sub.map_one_eq_self]
  | succ d ih =>
    have := natDegree_pow_le_of_le d boolean_component_weight
    rw [pow_succ', ← sub_module_map_mul_composition (e' := e + d) _ _ _ (by omega)]
    exact (matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_mono _ ih).trans (h _)

theorem monotone_sequence_identity_transition {a : compatible_family_truncated_gauge_approximation M} (h : a.is_stable_under_polynomials) {e e' : ℕ} (he : e ≤ e') :
    (a e).map (poly_coeff_matrix_matrix_step_filtration_foundations 1 e e') ≤ a e' := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le he
  simpa using iterated_degree_one_transition_bound (v := 1) (by simp) (fun n => by simpa [linear_poly_trunc_eq] using h 0 1 n) e d

theorem monotone_sequence_X_power_transition {a : compatible_family_truncated_gauge_approximation M} (h : a.is_stable_under_polynomials) (i : ℕ) {e e' : ℕ} (he : e + i ≤ e') :
    (a e).map (poly_coeff_matrix_matrix_step_filtration_foundations (X ^ i) e e') ≤ a e' := by
  rw [← one_mul (X ^ i : K[X]), ← sub_module_map_mul_composition (e' := e + i) _ _ _ (by simp)]
  exact (matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_mono _ (iterated_degree_one_transition_bound natDegree_X_le
    (fun n => by simpa [linear_poly_trunc_eq] using h 1 0 n) e i)).trans (monotone_sequence_identity_transition h he)

theorem monotone_sequence_polynomial_transition {a : compatible_family_truncated_gauge_approximation M} (h : a.is_stable_under_polynomials) {u : K[X]} {e e' : ℕ} (he : e + u.natDegree ≤ e') :
    (a e).map (poly_coeff_matrix_matrix_step_filtration_foundations u e e') ≤ a e' := by
  have h_frobenius_defect_eq : poly_coeff_matrix_matrix_step_filtration_foundations u e e' =
      ∑ k ∈ Finset.range (u.natDegree + 1), u.coeff k • poly_coeff_matrix_matrix_step_filtration_foundations (X ^ k) e e' := by
    ext r i
    simp only [poly_coeff_matrix_matrix_step_filtration_foundations, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    conv_lhs => rw [u.as_sum_range_C_mul_X_pow]
    simp only [Finset.sum_mul, finsetSum_coeff, mul_assoc, coeff_C_mul]
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.map_le_iff_le_comap_2, matroid_structure_entropy_decomposition_determinant_4.Sub.le_iff_forall_b_le]
  intro x hx
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.mem_preimage_iff_x, h_frobenius_defect_eq, matrix_action_sum]
  refine (a e').1.sum_mem fun k hk => ?_
  rw [matrix_vec_mul_smul]
  refine (a e').1.smul_mem _
    (matroid_structure_entropy_decomposition_determinant_4.Sub.le_iff_forall_b_le.1 (monotone_sequence_X_power_transition h k ?_) (matroid_structure_entropy_decomposition_determinant_4.Sub.mem_map_iff_exists.2 ⟨x, hx, rfl⟩))
  have := Finset.mem_range.1 hk
  omega

end growth_bound_structure
end matrix_step_filtration_foundations
end entropy_decomposition_determinant
