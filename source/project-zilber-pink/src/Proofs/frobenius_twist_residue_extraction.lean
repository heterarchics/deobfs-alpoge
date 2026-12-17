module

public import Proofs.matrix_polynomial_degree_bounds

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace entropy_decomposition_determinant
namespace matrix_step_filtration_foundations
namespace growth_bound_structure
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} {q : ℕ}

def residue_extraction_map (K : Type) [Field K] (q r : ℕ) : K[X] →ₗ[K] K[X] :=
  (basisMonomials K).constr K fun i => if i % q = r then X ^ (i / q) else 0
def residue_composition_map (K : Type) [Field K] (q r : ℕ) : K[X] →ₗ[K] K[X] :=
  LinearMap.mulLeft K (X ^ r) ∘ₗ (expand K q).toLinearMap

theorem residue_composition_eq_mul_expand (r : ℕ) (f : K[X]) : residue_composition_map K q r f = X ^ r * expand K q f := rfl

theorem frobenius_twist_monomial (r i : ℕ) :
    residue_extraction_map K q r (X ^ i) = if i % q = r then X ^ (i / q) else 0 := by
  have h : (X ^ i : K[X]) = basisMonomials K i := by
    simp [coe_basisMonomials, monomial_one_right_eq_X_pow]
  rw [h, residue_extraction_map, Module.Basis.constr_basis]

theorem linear_map_eq_on_monomials {S T : K[X] →ₗ[K] K[X]} (h : ∀ i, S (X ^ i) = T (X ^ i)) : S = T :=
  (basisMonomials K).ext fun i => by
    simpa [coe_basisMonomials, monomial_one_right_eq_X_pow] using h i

theorem div_mod_decomposition_polynomial_basis_filtration_scaling {r : ℕ} (hr : r < q) (i j : ℕ) :
    i = q * j + r ↔ i % q = r ∧ j = i / q := by
  rw [eq_comm (a := j), and_comm, Nat.div_mod_unique (by omega)]
  omega

theorem frobenius_twist_coeff {r : ℕ} (hr : r < q) (f : K[X]) (j : ℕ) :
    (residue_extraction_map K q r f).coeff j = f.coeff (q * j + r) := by
  have key : (lcoeff K j).comp (residue_extraction_map K q r) = lcoeff K (q * j + r) :=
    (basisMonomials K).ext fun i => by
      simp only [coe_basisMonomials, monomial_one_right_eq_X_pow, LinearMap.comp_apply,
        lcoeff_apply, frobenius_twist_monomial]
      split_ifs with h <;> simp [coeff_X_pow, eq_comm (a := q * j + r), div_mod_decomposition_polynomial_basis_filtration_scaling hr, h]
  exact LinearMap.congr_fun key f

theorem degree_extract_eq_trunc {r : ℕ} (hr : r < q) (e : ℕ) : one_point_case_split_teichmuller_lift_aggregation K q r e = linear_map_coeff_matrix (residue_extraction_map K q r) e _ := by
  funext j i
  show (if (i : ℕ) = q * j + r then 1 else 0) = (residue_extraction_map K q r (X ^ (i : ℕ))).coeff j
  rw [frobenius_twist_coeff hr, coeff_X_pow]
  exact if_congr eq_comm rfl rfl

theorem index_bound_iff {r : ℕ} (hr : r < q) (e j : ℕ) : j < (e + q - 1 - r) / q ↔ q * j + r < e := by
  have hq : 0 < q := by omega
  rw [Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le hq, Nat.add_mul, Nat.one_mul, Nat.mul_comm j q]
  omega

theorem degree_extract_degree_bound {r : ℕ} (hr : r < q) {f : K[X]} {e e' : ℕ} (hf : f.degree < e)
    (h : ∀ j, q * j + r < e → j < e') : (residue_extraction_map K q r f).degree < e' := by
  rw [degree_lt_iff_coeff_zero] at hf ⊢
  exact fun m hm => (frobenius_twist_coeff hr f m).trans (hf _ (not_lt.1 fun h' => (h m h').not_ge hm))

theorem extract_mul_expand (hq : 0 < q) (r : ℕ) (a f : K[X]) :
    residue_extraction_map K q r (expand K q a * f) = a * residue_extraction_map K q r f := by
  have key (k i : ℕ) : residue_extraction_map K q r (expand K q (X ^ k) * X ^ i) = X ^ k * residue_extraction_map K q r (X ^ i) := by
    rw [map_pow, expand_X, ← pow_mul, ← pow_add, frobenius_twist_monomial, frobenius_twist_monomial, Nat.mul_add_mod,
      Nat.mul_add_div hq]
    split_ifs <;> simp [pow_add]
  have h1 : ∀ i : ℕ, ∀ b, residue_extraction_map K q r (expand K q b * X ^ i) = b * residue_extraction_map K q r (X ^ i) :=
    fun i b => LinearMap.congr_fun (linear_map_eq_on_monomials
      (S := residue_extraction_map K q r ∘ₗ LinearMap.mulRight K (X ^ i) ∘ₗ (expand K q).toLinearMap)
      (T := LinearMap.mulRight K (residue_extraction_map K q r (X ^ i)))
      fun k => by simpa [mul_comm] using key k i) b
  exact LinearMap.congr_fun (linear_map_eq_on_monomials (S := residue_extraction_map K q r ∘ₗ LinearMap.mulLeft K (expand K q a))
    (T := LinearMap.mulLeft K a ∘ₗ residue_extraction_map K q r) fun i => by simpa using h1 i a) f

theorem sum_compose_extract_is_id (hq : 0 < q) :
    ∑ r : Fin q, residue_composition_map K q r ∘ₗ residue_extraction_map K q r = LinearMap.id := by
  refine linear_map_eq_on_monomials fun i => ?_
  rw [LinearMap.sum_apply, Finset.sum_eq_single ⟨i % q, Nat.mod_lt i hq⟩]
  · rw [LinearMap.comp_apply, frobenius_twist_monomial, ite_eq_left rfl, residue_composition_eq_mul_expand, map_pow, expand_X,
      ← pow_mul, ← pow_add, Nat.mod_add_div, LinearMap.id_apply]
  · exact fun b _ hb => by
      rw [LinearMap.comp_apply, frobenius_twist_monomial, ite_eq_right fun h => hb (Fin.ext h.symm), map_zero]
  · simp

theorem pull_mem_iff {a : compatible_family_truncated_gauge_approximation M} {e : ℕ} {x : Fin e → M.W} :
    x ∈ (a.pull q e).1 ↔ ∀ r : Fin q, multiplicative_action_instance M.W (one_point_case_split_teichmuller_lift_aggregation K q r e) x ∈ (a _).1 := by
  change x ∈ (⨅ r : Fin q, (a _).preimage_2 (one_point_case_split_teichmuller_lift_aggregation K q r e)).1 ↔ _
  rw [← Finset.inf_univ_eq_iInf, matroid_structure_entropy_decomposition_determinant_4.Sub.finset_inf_carrier, Finset.inf_univ_eq_iInf, Submodule.mem_iInf]
  exact forall_congr' fun r => matroid_structure_entropy_decomposition_determinant_4.Sub.mem_preimage_iff_x

theorem trunc_decompose (hq : 0 < q) (T : K[X] →ₗ[K] K[X]) (e e' : ℕ) :
    linear_map_coeff_matrix T e e' =
      ∑ r : Fin q, linear_map_coeff_matrix (T ∘ₗ residue_composition_map K q r) ((e + q - 1 - r) / q) e' * one_point_case_split_teichmuller_lift_aggregation K q r e := by
  have hT : T = ∑ r : Fin q, (T ∘ₗ residue_composition_map K q r) ∘ₗ residue_extraction_map K q r := by
    refine LinearMap.ext fun f => ?_
    simpa using (congrArg T (LinearMap.congr_fun (sum_compose_extract_is_id (K := K) hq) f)).symm
  nth_rw 1 [hT]
  rw [coeff_matrix_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [degree_extract_eq_trunc r.2, coeff_matrix_mul_composition]
  exact fun i hi => degree_extract_degree_bound r.2 (monomial_degree_lt_polynomial_basis_filtration_scaling hi) fun j hj => (index_bound_iff r.2 e j).2 hj

theorem pull_map_bound_cocycle_rotation_degree_bounds_3 (hq : 0 < q) {a : compatible_family_truncated_gauge_approximation M} (T : K[X] →ₗ[K] K[X]) {e e' : ℕ}
    {B : M.Sub (Fin e')}
    (h : ∀ r < q, (a ((e + q - 1 - r) / q)).map (linear_map_coeff_matrix (T ∘ₗ residue_composition_map K q r) _ e') ≤ B) :
    (a.pull q e).map (linear_map_coeff_matrix T e e') ≤ B := by
  refine matroid_structure_entropy_decomposition_determinant_4.Sub.le_iff_forall_b_le.2 fun y hy => ?_
  obtain ⟨x, hx, rfl⟩ := matroid_structure_entropy_decomposition_determinant_4.Sub.mem_map_iff_exists.1 hy
  rw [trunc_decompose hq, matrix_action_sum]
  refine Submodule.sum_mem _ fun r _ => ?_
  rw [action_composition_group_action_height_bounds_2]
  exact matroid_structure_entropy_decomposition_determinant_4.Sub.le_iff_forall_b_le.1 (h r r.2) (matroid_structure_entropy_decomposition_determinant_4.Sub.mem_map_iff_exists.2 ⟨_, pull_mem_iff.1 hx r, rfl⟩)

theorem le_pull_iff {a : compatible_family_truncated_gauge_approximation M} {e : ℕ} {B : M.Sub (Fin e)}
    (h : ∀ r < q, B.map (linear_map_coeff_matrix (residue_extraction_map K q r) e _) ≤ a ((e + q - 1 - r) / q)) :
    B ≤ a.pull q e := by
  refine matroid_structure_entropy_decomposition_determinant_4.Sub.le_iff_forall_b_le.2 fun x hx => pull_mem_iff.2 fun r => ?_
  rw [degree_extract_eq_trunc r.2]
  exact matroid_structure_entropy_decomposition_determinant_4.Sub.le_iff_forall_b_le.1 (h r r.2) (matroid_structure_entropy_decomposition_determinant_4.Sub.mem_map_iff_exists.2 ⟨x, hx, rfl⟩)

theorem pull_monotone_polynomial_basis_filtration_scaling_3 {a b : compatible_family_truncated_gauge_approximation M} {e : ℕ} (h : ∀ r < q, a ((e + q - 1 - r) / q) ≤ b _) :
    a.pull q e ≤ b.pull q e :=
  iInf_mono fun r => matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_mono _ (h r r.2)

private theorem pull_mul_left_bound (hq : 0 < q) {a : compatible_family_truncated_gauge_approximation M} (h : a.is_stable_under_polynomials) (u : K[X]) {N e r m : ℕ}
    (hr : r < q) (hN : u.natDegree ≤ N) (hm : (e + N + q - 1 - r) / q ≤ m) :
    (a.pull q e).map (linear_map_coeff_matrix (residue_extraction_map K q r ∘ₗ LinearMap.mulLeft K u) e m) ≤ a m := by
  refine pull_map_bound_cocycle_rotation_degree_bounds_3 hq _ fun s hs => ?_
  have hT : (residue_extraction_map K q r ∘ₗ LinearMap.mulLeft K u) ∘ₗ residue_composition_map K q s =
      LinearMap.mulLeft K (residue_extraction_map K q r (u * X ^ s)) := by
    refine LinearMap.ext fun f => ?_
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, residue_composition_eq_mul_expand]
    rw [show u * (X ^ s * expand K q f) = expand K q f * (u * X ^ s) by ring,
      extract_mul_expand hq, mul_comm]
  rw [hT, ← mul_left_matrix_eq_linear_map_matrix]
  by_cases boolean_component_weight : residue_extraction_map K q r (u * X ^ s) = 0
  · rw [boolean_component_weight, show poly_coeff_matrix_matrix_step_filtration_foundations (0 : K[X]) _ _ = 0 by funext i j; simp [poly_coeff_matrix_matrix_step_filtration_foundations], matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_zero_eq_bot]
    exact bot_le
  refine monotone_sequence_polynomial_transition h (le_trans ?_ hm)
  have hc := leadingCoeff_ne_zero.2 boolean_component_weight
  rw [← coeff_natDegree, frobenius_twist_coeff hr] at hc
  have h1 : q * (residue_extraction_map K q r (u * X ^ s)).natDegree + r ≤ N + s := by
    by_contra hlt
    exact hc <| coeff_eq_zero_of_natDegree_lt <|
      (natDegree_mul_le.trans (Nat.add_le_add hN (natDegree_X_pow_le s))).trans_lt (by omega)
  have h2 := Nat.div_mul_le_self (e + q - 1 - s) q
  rw [Nat.le_div_iff_mul_le hq, Nat.add_mul, Nat.mul_comm (residue_extraction_map K q r (u * X ^ s)).natDegree]
  omega

theorem pull_mul_bound (hq : 0 < q) {a : compatible_family_truncated_gauge_approximation M} (h : a.is_stable_under_polynomials) {u : K[X]} {e e' : ℕ}
    (he : e + u.natDegree ≤ e') : (a.pull q e).map (poly_coeff_matrix_matrix_step_filtration_foundations u e e') ≤ a.pull q e' := by
  refine le_pull_iff fun r hr => ?_
  rw [mul_left_matrix_eq_linear_map_matrix, sub_module_map_composition _ _ _ fun i hi => by
    rw [LinearMap.mulLeft_apply]; exact product_degree_bound_polynomial_basis_filtration_scaling_3 le_rfl (monomial_degree_lt_polynomial_basis_filtration_scaling hi) he]
  exact pull_mul_left_bound hq h u hr le_rfl (Nat.div_le_div_right (by omega))

def arithmetic_frobenius (K : Type) [Field K] (q : ℕ) : Prop :=
  0 < q ∧ ∀ α β : K, (C α * X + C β) ^ q = expand K q (C (α ^ q) * X + C (β ^ q))

theorem pull_preserves_something (hq : arithmetic_frobenius K q) {a : compatible_family_truncated_gauge_approximation M} (h : a.truncation_cone_approximation) (hm : a.is_stable_under_polynomials) : (a.pull q).truncation_cone_approximation := by
  intro α β e hαβ
  have zero_character_bounded_denominator := hq.1
  have h_linear_map : ∀ i < e, (LinearMap.mulLeft K (C α * X + C β) (X ^ i)).degree < (e + 1 : ℕ) :=
    fun i hi => by
      rw [LinearMap.mulLeft_apply]; exact product_degree_bound_polynomial_basis_filtration_scaling_3 natDegree_linear_le (monomial_degree_lt_polynomial_basis_filtration_scaling hi) le_rfl
  refine le_antisymm ?_ ?_
  · refine le_pull_iff fun r hr => ?_
    have kernel_nonzero : (α ^ q, β ^ q) ≠ 0 := by simpa [zero_character_bounded_denominator.ne'] using hαβ
    rw [← h (α ^ q) (β ^ q) _ kernel_nonzero, ← matroid_structure_entropy_decomposition_determinant_4.Sub.map_le_iff_le_comap_2, linear_poly_trunc_eq, mul_left_matrix_eq_linear_map_matrix,
      sub_module_map_composition _ _ _ fun i hi =>
        degree_extract_degree_bound hr (monomial_degree_lt_polynomial_basis_filtration_scaling hi) fun j hj => (index_bound_iff hr e j).2 hj]
    have base_result_concludes_main_package : LinearMap.mulLeft K (C (α ^ q) * X + C (β ^ q)) ∘ₗ residue_extraction_map K q r =
        (residue_extraction_map K q r ∘ₗ LinearMap.mulLeft K ((C α * X + C β) ^ (q - 1))) ∘ₗ
          LinearMap.mulLeft K (C α * X + C β) := by
      refine LinearMap.ext fun f => ?_
      simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply]
      rw [← mul_assoc, ← pow_succ, Nat.sub_add_cancel zero_character_bounded_denominator, hq.2, extract_mul_expand zero_character_bounded_denominator]
    rw [base_result_concludes_main_package, ← sub_module_map_composition _ _ _ h_linear_map, ← mul_left_matrix_eq_linear_map_matrix, ← linear_poly_trunc_eq]
    refine le_trans (matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_mono _ (matroid_structure_entropy_decomposition_determinant_4.Sub.map_le_iff_le_comap_2.2 le_rfl))
      (pull_mul_left_bound zero_character_bounded_denominator hm _ hr ((natDegree_pow_le_of_le _ natDegree_linear_le).trans_eq
        (Nat.mul_one _)) ?_)
    rw [show e + 1 + (q - 1) + q - 1 - r = (e + q - 1 - r) + q by omega, Nat.add_div_right _ zero_character_bounded_denominator]
  · rw [← matroid_structure_entropy_decomposition_determinant_4.Sub.map_le_iff_le_comap_2, linear_poly_trunc_eq]
    exact pull_mul_bound zero_character_bounded_denominator hm (by have := natDegree_linear_le (a := α) (b := β); omega)

private theorem frobenius_pull_formula (hq : 0 < q) (p : K × K) (e : ℕ) :
    row_vector_from_pair p e = ∑ r : Fin q, (p.1 ^ (r : ℕ) * p.2 ^ (e - 1 - r - q * ((e + q - 1 - r) / q - 1))) •
      (row_vector_from_pair (p.1 ^ q, p.2 ^ q) ((e + q - 1 - r) / q) * one_point_case_split_teichmuller_lift_aggregation K q r e) := by
  funext u i
  have hr : (i : ℕ) % q < q := Nat.mod_lt _ hq
  rw [Matrix.sum_apply, Finset.sum_eq_single ⟨(i : ℕ) % q, hr⟩]
  · have hd := Nat.div_add_mod (i : ℕ) q
    have hi := i.isLt
    have hj : (i : ℕ) / q < (e + q - 1 - (i : ℕ) % q) / q := (index_bound_iff hr e _).2 (by omega)
    have hn := (index_bound_iff hr e ((e + q - 1 - (i : ℕ) % q) / q - 1)).1
      (Nat.sub_lt (Nat.zero_lt_of_lt hj) Nat.one_pos)
    have hle := Nat.mul_le_mul_left q (Nat.le_sub_one_of_lt hj)
    have A_succ2_E1 : (i : ℕ) % q + q * ((i : ℕ) / q) = i := by omega
    have E2 : e - 1 - (i : ℕ) % q - q * ((e + q - 1 - (i : ℕ) % q) / q - 1) +
        q * ((e + q - 1 - (i : ℕ) % q) / q - 1 - (i : ℕ) / q) = e - 1 - i := by
      rw [mul_tsub q ((e + q - 1 - (i : ℕ) % q) / q - 1) ((i : ℕ) / q)]
      omega
    rw [Matrix.smul_apply, Matrix.mul_apply, Finset.sum_eq_single ⟨(i : ℕ) / q, hj⟩]
    · simp only [row_vector_from_pair, one_point_case_split_teichmuller_lift_aggregation, smul_eq_mul]
      rw [ite_eq_left (by omega), mul_one, ← pow_mul, ← pow_mul, mul_mul_mul_comm, ← pow_add,
        ← pow_add, A_succ2_E1, E2]
    · refine fun j _ hj' => ?_
      simp only [one_point_case_split_teichmuller_lift_aggregation]
      rw [ite_eq_right fun h' => hj' (Fin.ext ((div_mod_decomposition_polynomial_basis_filtration_scaling hr _ _).1 h').2), mul_zero]
    · simp
  · refine fun r _ hr' => ?_
    rw [Matrix.smul_apply, Matrix.mul_apply, Finset.sum_eq_zero fun j _ => ?_, smul_zero]
    simp only [one_point_case_split_teichmuller_lift_aggregation]
    rw [ite_eq_right fun h' => hr' (Fin.ext ((div_mod_decomposition_polynomial_basis_filtration_scaling r.2 _ _).1 h').1.symm), mul_zero]
  · simp

theorem frobenius_pull_bound (hq : 0 < q) {a : compatible_family_truncated_gauge_approximation M} (p : K × K) (e : ℕ) {S : M.Sub Unit}
    (h : ∀ n, (a n).map (row_vector_from_pair (p.1 ^ q, p.2 ^ q) n) ≤ S) : (a.pull q e).map (row_vector_from_pair p e) ≤ S := by
  refine matroid_structure_entropy_decomposition_determinant_4.Sub.le_iff_forall_b_le.2 fun y hy => ?_
  obtain ⟨x, hx, rfl⟩ := matroid_structure_entropy_decomposition_determinant_4.Sub.mem_map_iff_exists.1 hy
  rw [frobenius_pull_formula hq, matrix_action_sum]
  refine Submodule.sum_mem _ fun r _ => ?_
  rw [matrix_vec_mul_smul, action_composition_group_action_height_bounds_2]
  exact Submodule.smul_mem _ _ (matroid_structure_entropy_decomposition_determinant_4.Sub.le_iff_forall_b_le.1 (h _) (matroid_structure_entropy_decomposition_determinant_4.Sub.mem_map_iff_exists.2 ⟨_, pull_mem_iff.1 hx r, rfl⟩))

theorem matrix_pull_commute (hq : 0 < q) {g g' : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)
    (hg' : g'.det ≠ 0) (hl : matrix_row_to_poly g' 0 ^ q = expand K q (matrix_row_to_poly g 0)) {A : ℕ → M.Sub Unit}
    (hA : Monotone A) (e : ℕ) :
    sigma_w_bound g' (fun j => A (j / q)) e = compatible_family_truncated_gauge_approximation.pull q (sigma_w_bound g A) e := by
  refine le_antisymm (le_pull_iff fun r hr => ?_) ?_
  · refine map_submodule_bound_via_degree_factorization g' hg _ (fun i => i / q) (fun i s h => hA h) fun i hi => ?_
    have hd := Nat.div_add_mod i q
    refine ⟨residue_extraction_map K q r (matrix_row_to_poly g' 0 ^ (i % q) * matrix_row_to_poly g' 1 ^ (e - 1 - i)), ?_, ?_⟩
    · refine degree_extract_degree_bound hr (e := e - q * (i / q))
        (product_degree_bound_polynomial_basis_filtration_scaling_3 (matrix_entry_polynomial_power_degree_bound g' 0 _) (matrix_entry_power_degree_strict_bound g' hi) ?_) fun j hj => ?_
      · omega
      · have := (index_bound_iff hr e (j + i / q)).2 (by rw [Nat.mul_add]; omega)
        omega
    · rw [← extract_mul_expand hq, map_pow, ← hl, ← pow_mul, ← mul_assoc, ← pow_add, hd, ext_galois_basis]
  · refine matroid_structure_entropy_decomposition_determinant_4.Sub.le_iff_forall_b_le.2 fun x hx => ?_
    suffices multiplicative_action_instance M.W (linear_map_coeff_matrix LinearMap.id e e) x ∈ (sigma_w_bound g' (fun j => A (j / q)) e).1 by
      rwa [coeff_matrix_id_is_one (K := K), gl_rep_one] at this
    rw [trunc_decompose hq, matrix_action_sum]
    refine Submodule.sum_mem _ fun r _ => ?_
    rw [action_composition_group_action_height_bounds_2, LinearMap.id_comp]
    refine matroid_structure_entropy_decomposition_determinant_4.Sub.le_iff_forall_b_le.1 (map_submodule_bound_via_degree_factorization g hg' _ (fun j => q * j) (fun j s h => hA ?_)
      fun j hj => ?_) (matroid_structure_entropy_decomposition_determinant_4.Sub.mem_map_iff_exists.2 ⟨_, pull_mem_iff.1 hx r, rfl⟩)
    · exact (Nat.le_div_iff_mul_le hq).2 (by rw [Nat.mul_comm]; exact h)
    · have hn := (index_bound_iff r.2 e ((e + q - 1 - r) / q - 1)).1
        (Nat.sub_lt (Nat.zero_lt_of_lt hj) Nat.one_pos)
      have hle := Nat.mul_le_mul_left q (Nat.le_sub_one_of_lt hj)
      have total_coeff_degree := Nat.mul_le_mul_right q (matrix_entry_polynomial_power_degree_bound g 1 ((e + q - 1 - r) / q - 1 - j))
      refine ⟨X ^ (r : ℕ) * expand K q (matrix_row_to_poly g 1 ^ ((e + q - 1 - r) / q - 1 - j)), ?_, ?_⟩
      · refine product_degree_bound_polynomial_basis_filtration_scaling_3 (natDegree_X_pow_le _) (e := q * ((e + q - 1 - r) / q - 1 - j) + 1)
          (natDegree_lt_imp_degree_lt ?_) ?_
        · rw [natDegree_expand, Nat.mul_comm q]
          omega
        · rw [mul_tsub]
          omega
      · rw [residue_composition_eq_mul_expand, ext_galois_basis, map_mul, map_pow (expand K q) (matrix_row_to_poly g 0), ← hl, ← pow_mul]
        ring

end growth_bound_structure
end matrix_step_filtration_foundations
end entropy_decomposition_determinant
