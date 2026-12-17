module

public import Proofs.poly_degree_bounds

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace entropy_decomposition_determinant
namespace matrix_step_filtration_foundations
namespace pair_valuation_existence
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} {q : ℕ}

def residue_extraction_map (K : Type) [Field K] (q r : ℕ) : K[X] →ₗ[K] K[X] :=
  (basisMonomials K).constr K fun i => if i % q = r then X ^ (i / q) else 0
def residue_composition_map (K : Type) [Field K] (q r : ℕ) : K[X] →ₗ[K] K[X] :=
  LinearMap.mulLeft K (X ^ r) ∘ₗ (expand K q).toLinearMap

theorem residue_composition_eq_mul_expand (r : ℕ) (f : K[X]) : residue_composition_map K q r f = X ^ r * expand K q f := rfl

theorem residue_map_on_monomial (r i : ℕ) : residue_extraction_map K q r (X ^ i) = if i % q = r then X ^ (i / q) else 0 := by
  have := (basisMonomials K).constr_basis K (fun i => if i % q = r then (X : K[X]) ^ (i / q) else 0) i
  simpa only [residue_extraction_map, coe_basisMonomials, monomial_one_right_eq_X_pow] using this

theorem linear_map_eq_of_monomials {S T : K[X] →ₗ[K] K[X]} (h : ∀ i, S (X ^ i) = T (X ^ i)) : S = T :=
  (basisMonomials K).ext fun i => by simpa only [coe_basisMonomials, monomial_one_right_eq_X_pow] using h i

theorem div_mod_char_r_lt_q {r : ℕ} (hr : r < q) (i j : ℕ) : i = q * j + r ↔ i % q = r ∧ j = i / q := by
  constructor
  · rintro rfl
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hr]
    exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩
    exact (Nat.div_add_mod i q).symm

theorem residue_map_coeff {r : ℕ} (hr : r < q) (f : K[X]) (j : ℕ) : (residue_extraction_map K q r f).coeff j = f.coeff (q * j + r) := by
  have : lcoeff K j ∘ₗ residue_extraction_map K q r = lcoeff K (q * j + r) := (basisMonomials K).ext fun i => by
    simp only [coe_basisMonomials, monomial_one_right_eq_X_pow, LinearMap.comp_apply, lcoeff_apply, residue_map_on_monomial,
      coeff_X_pow, eq_comm (a := q * j + r), div_mod_char_r_lt_q hr]
    split_ifs with h <;> simp_all [coeff_X_pow]
  exact LinearMap.congr_fun this f

theorem residue_map_witt_poly_coeff {r : ℕ} (hr : r < q) (e : ℕ) : matrix_selector K q r e = linear_map_matrix_rep (residue_extraction_map K q r) e _ := by
  ext j i
  simp [matrix_selector, linear_map_matrix_rep, residue_map_coeff hr, coeff_X_pow, eq_comm]

theorem index_bound_equiv {r : ℕ} (hr : r < q) (e j : ℕ) : j < (e + q - 1 - r) / q ↔ q * j + r < e := by
  rw [Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le (by omega), add_mul, mul_comm j q]
  omega

theorem residue_map_degree_bound_polynomial_basis_filtration_scaling {r : ℕ} (hr : r < q) {f : K[X]} {e e' : ℕ} (hf : f.degree < e) (h : ∀ j, q * j + r < e → j < e') :
    (residue_extraction_map K q r f).degree < e' :=
  (degree_lt_iff_coeff_zero _ _).2 fun j hj => by
    rw [residue_map_coeff hr]
    exact (degree_lt_iff_coeff_zero _ _).1 hf _ (not_lt.1 fun h' => (h j h').not_ge hj)

theorem residue_map_mul_expand (hq : 0 < q) (r : ℕ) (a f : K[X]) : residue_extraction_map K q r (expand K q a * f) = a * residue_extraction_map K q r f := by
  induction a using Polynomial.induction_on' with
  | add a b ha hb => simp only [map_add, add_mul, ha, hb]
  | monomial n c =>
    have : residue_extraction_map K q r ∘ₗ LinearMap.mulLeft K (X ^ (q * n)) = LinearMap.mulLeft K (X ^ n) ∘ₗ residue_extraction_map K q r :=
      linear_map_eq_of_monomials fun i => by
        simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, ← pow_add, residue_map_on_monomial, Nat.mul_add_mod,
          Nat.mul_add_div hq, mul_ite, mul_zero]
    have := LinearMap.congr_fun this f
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply] at this
    rw [← C_mul_X_pow_eq_monomial, map_mul (expand K q), map_pow (expand K q), expand_C, expand_X,
      ← pow_mul, mul_assoc, mul_assoc, ← smul_eq_C_mul, ← smul_eq_C_mul, map_smul, this]

theorem residue_decomposition_identity (hq : 0 < q) : ∑ r : Fin q, residue_composition_map K q r ∘ₗ residue_extraction_map K q r = LinearMap.id :=
  linear_map_eq_of_monomials fun i => by
    rw [LinearMap.sum_apply, Finset.sum_eq_single ⟨i % q, Nat.mod_lt i hq⟩ (fun r _ h => ?_) (by simp)]
    · simp [residue_map_on_monomial, residue_composition_eq_mul_expand, ← pow_mul, ← pow_add, Nat.mod_add_div]
    · rw [LinearMap.comp_apply, residue_map_on_monomial, ite_eq_right fun h' => h (Fin.ext h'.symm), map_zero]

theorem mem_pull_iff {a : good_tuple_structure_truncated_gauge_approximation M} {e : ℕ} {x : Fin e → M.W} :
    x ∈ (a.pull q e).1 ↔ ∀ r : Fin q, base_tag_true M.W (matrix_selector K q r e) x ∈ (a _).1 := by
  refine ⟨fun h r => (iInf_le (fun r : Fin q => (a _).reindex_T (matrix_selector K q r e)) r :) h, fun h => ?_⟩
  rw [good_tuple_structure_truncated_gauge_approximation.pull, ← Finset.inf_univ_eq_iInf]
  exact (matroid_structure_entropy_decomposition_determinant_2.Sub.finset_inf_sub_coe _ _).ge (Submodule.mem_finsetInf.2 fun r _ => h r)

theorem linear_map_decomposition_sum (hq : 0 < q) (T : K[X] →ₗ[K] K[X]) (e e' : ℕ) :
    linear_map_matrix_rep T e e' = ∑ r : Fin q, linear_map_matrix_rep (T ∘ₗ residue_composition_map K q r) ((e + q - 1 - r) / q) e' * matrix_selector K q r e := by
  have : T = ∑ r : Fin q, (T ∘ₗ residue_composition_map K q r) ∘ₗ residue_extraction_map K q r := LinearMap.ext fun f => by
    conv_lhs => rw [← LinearMap.id_apply (R := K) f, ← residue_decomposition_identity hq, LinearMap.sum_apply, map_sum]
    rw [LinearMap.sum_apply]; rfl
  conv_lhs => rw [this, matrix_rep_additive]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [residue_map_witt_poly_coeff r.2, matrix_rep_multiplicative_polynomial_basis_filtration_scaling _ _ _ fun i hi => residue_map_degree_bound_polynomial_basis_filtration_scaling r.2 (pow_degree_bound_polynomial_basis_filtration_scaling hi) fun j => (index_bound_equiv r.2 e j).2]

theorem pull_map_bound_by_residue_bounds (hq : 0 < q) {a : good_tuple_structure_truncated_gauge_approximation M} (T : K[X] →ₗ[K] K[X]) {e e' : ℕ} {B : M.Sub (Fin e')}
    (h : ∀ r < q, (a ((e + q - 1 - r) / q)).map (linear_map_matrix_rep (T ∘ₗ residue_composition_map K q r) _ e') ≤ B) :
    (a.pull q e).map (linear_map_matrix_rep T e e') ≤ B := by
  rintro _ ⟨x, hx, rfl⟩
  rw [linear_map_decomposition_sum hq, valuation_sum_distributive]
  refine Submodule.sum_mem _ fun r _ => ?_
  rw [mulVec_mul_assoc]
  exact h r r.2 ⟨_, mem_pull_iff.1 hx r, rfl⟩

theorem le_of_le_pull {a : good_tuple_structure_truncated_gauge_approximation M} {e : ℕ} {B : M.Sub (Fin e)}
    (h : ∀ r < q, B.map (linear_map_matrix_rep (residue_extraction_map K q r) e _) ≤ a ((e + q - 1 - r) / q)) : B ≤ a.pull q e :=
  le_iInf fun r => by rw [residue_map_witt_poly_coeff r.2]; exact matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_le_iff_le_comap.1 (h r r.2)

theorem pull_monotone_polynomial_basis_filtration_scaling_2 {a b : good_tuple_structure_truncated_gauge_approximation M} {e : ℕ} (h : ∀ r < q, a ((e + q - 1 - r) / q) ≤ b _) : a.pull q e ≤ b.pull q e :=
  iInf_mono fun r => matroid_structure_entropy_decomposition_determinant_2.Sub.sub_comap_mono _ (h r r.2)

theorem pull_map_polynomial_bound (hq : 0 < q) {a : good_tuple_structure_truncated_gauge_approximation M} (h : a.is_stable_under_polynomials) {u : K[X]} {e e' : ℕ} (he : e + u.natDegree ≤ e') :
    (a.pull q e).map (poly_shift_matrix u e e') ≤ a.pull q e' := by
  refine le_of_le_pull fun r hr => ?_
  rw [mul_left_matrix_eq_linear_map_matrix, submodule_map_composition _ _ _ fun i hi => product_degree_bound_polynomial_basis_filtration_scaling_2 le_rfl (pow_degree_bound_polynomial_basis_filtration_scaling hi) he]
  refine pull_map_bound_by_residue_bounds hq _ fun s hs => ?_
  have op : (residue_extraction_map K q r ∘ₗ LinearMap.mulLeft K u) ∘ₗ residue_composition_map K q s =
      LinearMap.mulLeft K (residue_extraction_map K q r (u * X ^ s)) := LinearMap.ext fun f => by
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, residue_composition_eq_mul_expand]
    rw [← mul_assoc, mul_comm, residue_map_mul_expand hq, mul_comm]
  rw [op, ← mul_left_matrix_eq_linear_map_matrix]
  rcases eq_or_ne (residue_extraction_map K q r (u * X ^ s)) 0 with h0 | h0
  · rintro _ ⟨x, -, rfl⟩
    rw [h0, show poly_shift_matrix (0 : K[X]) _ _ = 0 by ext; simp [poly_shift_matrix], mulVec_zero_2]
    exact zero_mem _
  obtain ⟨n, hn⟩ : ∃ n, n = (e + q - 1 - s) / q := ⟨_, rfl⟩
  rcases n with _ | n
  · rw [← hn]
    rintro _ ⟨x, -, rfl⟩
    rw [Subsingleton.elim x 0, map_zero]
    exact zero_mem _
  refine filtration_polynomial_inclusion h ?_
  have h₁ : q * n + s < e := (index_bound_equiv hs e n).1 (by omega)
  have h₂ : q * (residue_extraction_map K q r (u * X ^ s)).natDegree + r ≤ u.natDegree + s := by
    have := leadingCoeff_ne_zero.2 h0
    rw [leadingCoeff, residue_map_coeff hr] at this
    exact (le_natDegree_of_ne_zero this).trans (natDegree_mul_le.trans (by simp))
  have := (index_bound_equiv hr e' (n + (residue_extraction_map K q r (u * X ^ s)).natDegree)).2 (by rw [mul_add]; omega)
  omega

def arithmetic_frobenius (K : Type) [Field K] (q : ℕ) : Prop :=
  0 < q ∧ ∀ α β : K, (C α * X + C β) ^ q = expand K q (C (α ^ q) * X + C (β ^ q))

theorem pull_preserves_property_under_frobenius (hq : arithmetic_frobenius K q) {a : good_tuple_structure_truncated_gauge_approximation M} (h : a.truncation_cone_approximation) (hm : a.is_stable_under_polynomials) : (a.pull q).truncation_cone_approximation := by
  intro α β e kernel_nonzero_3
  rw [binary_fn_equals_poly_fn]
  refine le_antisymm (le_of_le_pull fun r hr => ?_)
    (matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_le_iff_le_comap.1 (pull_map_polynomial_bound hq.1 hm (Nat.add_le_add_left natDegree_linear_le e)))
  have hne' : (α ^ q, β ^ q) ≠ 0 := fun h0 => kernel_nonzero_3 (by
    rw [Prod.ext_iff] at h0 ⊢
    exact ⟨pow_eq_zero_iff hq.1.ne' |>.1 h0.1, pow_eq_zero_iff hq.1.ne' |>.1 h0.2⟩)
  have idx : (e + q - 1 - r) / q + 1 = (e + q + q - 1 - r) / q := by
    rw [show e + q + q - 1 - r = e + q - 1 - r + q by omega, Nat.add_div_right _ hq.1]
  have lin : (C α * X + C β).natDegree ≤ 1 := natDegree_linear_le
  rw [← h _ _ _ hne', ← matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_le_iff_le_comap, binary_fn_equals_poly_fn, mul_left_matrix_eq_linear_map_matrix (C (α ^ q) * X + C (β ^ q)), idx,
    submodule_map_composition _ _ _ fun i hi => residue_map_degree_bound_polynomial_basis_filtration_scaling hr (pow_degree_bound_polynomial_basis_filtration_scaling hi) fun j => (index_bound_equiv hr e j).2]
  have op : LinearMap.mulLeft K (C (α ^ q) * X + C (β ^ q)) ∘ₗ residue_extraction_map K q r =
      residue_extraction_map K q r ∘ₗ LinearMap.mulLeft K ((C α * X + C β) ^ (q - 1) * (C α * X + C β)) := LinearMap.ext fun f => by
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply]
    rw [← pow_succ, Nat.sub_add_cancel hq.1, hq.2, residue_map_mul_expand hq.1]
  have deg : ((C α * X + C β) ^ (q - 1)).natDegree ≤ q - 1 := by simpa using natDegree_pow_le_of_le (q - 1) lin
  have truncation_totalDegree_bound := natDegree_mul_le (p := (C α * X + C β) ^ (q - 1)) (q := C α * X + C β)
  rw [op, ← submodule_map_composition _ _ _ fun i hi => product_degree_bound_polynomial_basis_filtration_scaling_2 le_rfl (pow_degree_bound_polynomial_basis_filtration_scaling hi) (show _ ≤ e + q by omega), ← mul_left_matrix_eq_linear_map_matrix,
    ← mul_matrix_composition _ _ (e' := e + 1) _ (by omega), ← residue_map_witt_poly_coeff hr, matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_le_iff_le_comap]
  refine le_trans ?_ (iInf_le (fun r : Fin q => (a _).reindex_T (matrix_selector K q r (e + q))) ⟨r, hr⟩)
  exact (matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_mono _ (matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_le_iff_le_comap.2 le_rfl)).trans (pull_map_polynomial_bound hq.1 hm (by omega))

theorem pull_map_pair_bound (hq : 0 < q) {a : good_tuple_structure_truncated_gauge_approximation M} (p : K × K) (e : ℕ) {S : M.Sub Unit}
    (h : ∀ n, (a n).map (pair_to_monomial_matrix (p.1 ^ q, p.2 ^ q) n) ≤ S) : (a.pull q e).map (pair_to_monomial_matrix p e) ≤ S := by
  have : pair_to_monomial_matrix p e = ∑ r : Fin q, (p.1 ^ (r : ℕ) * p.2 ^ (e - 1 - r - q * ((e + q - 1 - r) / q - 1))) •
      (pair_to_monomial_matrix (p.1 ^ q, p.2 ^ q) ((e + q - 1 - r) / q) * matrix_selector K q r e) := by
    ext _ i
    have hr := Nat.mod_lt i hq
    have hi := (Nat.div_add_mod i q).symm
    have hj := (index_bound_equiv hr e (i / q)).2 (hi ▸ i.2)
    rw [Matrix.sum_apply, Finset.sum_eq_single ⟨i % q, hr⟩ (fun r _ h => ?_) (by simp), Matrix.smul_apply,
      Matrix.mul_apply, Finset.sum_eq_single ⟨i / q, hj⟩ (fun j _ h => ?_) (by simp)]
    · obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_lt hj
      have := (index_bound_equiv hr e (i / q + n)).1 (by omega)
      simp only [pair_to_monomial_matrix, matrix_selector, ← hi, ite_true, mul_one, smul_eq_mul, ← pow_mul, hn]
      rw [mul_mul_mul_comm, ← pow_add, ← pow_add]
      rw [mul_add] at this
      congr 2
      · omega
      · rw [show (i : ℕ) / q + n + 1 - 1 - i / q = n by omega, Nat.add_sub_cancel, mul_add]; omega
    · rw [matrix_selector, ite_eq_right fun h' => h (Fin.ext ((div_mod_char_r_lt_q hr _ _).1 h').2), mul_zero]
    · rw [Matrix.smul_apply, Matrix.mul_apply, Finset.sum_eq_zero fun j _ => ?_, smul_zero]
      rw [matrix_selector, ite_eq_right fun h' => h (Fin.ext ((div_mod_char_r_lt_q r.2 _ _).1 h').1.symm), mul_zero]
  rintro _ ⟨x, hx, rfl⟩
  rw [this, valuation_sum_distributive]
  refine Submodule.sum_mem _ fun r _ => ?_
  rw [matrix_toLin_smul_apply, mulVec_mul_assoc]
  exact Submodule.smul_mem _ _ (h _ ⟨_, mem_pull_iff.1 hx r, rfl⟩)

theorem pull_commutes_with_matrix_action (hq : 0 < q) {g g' : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (hg' : g'.det ≠ 0)
    (hl : matrix_row_to_poly g' 0 ^ q = expand K q (matrix_row_to_poly g 0)) {A : ℕ → M.Sub Unit} (hA : Monotone A) (e : ℕ) :
    bool_injection g' (fun j => A (j / q)) e = good_tuple_structure_truncated_gauge_approximation.pull q (bool_injection g A) e := by
  refine le_antisymm (le_of_le_pull fun r hr => ?_) ?_
  · refine block_submodule_map_between_matrices g' hg _ (· / q) (fun i s h => hA h) fun i hi => ?_
    have hi' := Nat.div_add_mod i q
    refine ⟨residue_extraction_map K q r (matrix_row_to_poly g' 0 ^ (i % q) * matrix_row_to_poly g' 1 ^ (e - 1 - i)),
      residue_map_degree_bound_polynomial_basis_filtration_scaling hr (product_degree_bound_polynomial_basis_filtration_scaling_2 (matrix_entry_power_degree_bound g' 0 _) (degree_bound_of_entry_power g' hi) le_rfl) fun j hj => ?_, ?_⟩
    · have := (index_bound_equiv hr e (j + i / q)).2 (by rw [mul_add]; omega)
      omega
    · rw [← residue_map_mul_expand hq, map_pow, ← hl, ← pow_mul, ← mul_assoc, ← pow_add, hi', basis_poly_from_matrix_entry]
  · rw [← matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_one (good_tuple_structure_truncated_gauge_approximation.pull q (bool_injection g A) e), ← identity_linear_map_matrix_is_one]
    refine pull_map_bound_by_residue_bounds hq _ fun r hr => ?_
    refine block_submodule_map_between_matrices g hg' _ (q * ·) (fun i s h => hA ((Nat.le_div_iff_mul_le hq).2 (by rwa [mul_comm])))
      fun i hi => ⟨X ^ r * expand K q (matrix_row_to_poly g 1 ^ ((e + q - 1 - r) / q - 1 - i)), natDegree_lt_imp_degree_lt ?_, ?_⟩
    · obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_lt hi
      have h₁ := (index_bound_equiv hr e (i + n)).1 (by omega)
      have h₂ := Nat.mul_le_mul_right q (matrix_entry_power_degree_bound g 1 n)
      rw [show (e + q - 1 - r) / q - 1 - i = n by omega]
      refine natDegree_mul_le.trans_lt ?_
      rw [natDegree_X_pow, natDegree_expand, mul_add] at *
      rw [mul_comm n q] at h₂
      omega
    · rw [LinearMap.id_comp, residue_composition_eq_mul_expand, basis_poly_from_matrix_entry, map_mul, map_pow, ← hl, pow_mul]
      ring

end pair_valuation_existence
end matrix_step_filtration_foundations
end entropy_decomposition_determinant
