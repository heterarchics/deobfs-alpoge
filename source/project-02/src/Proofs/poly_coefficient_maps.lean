module

public import Proofs.twist_valuation_split
public import Proofs.truncation_surjectivity
import Proofs.matrix_kernel_image

@[expose] public section

open Polynomial hiding map_map
open scoped BigOperators
noncomputable section
namespace entropy_decomposition_determinant
namespace matrix_step_filtration_foundations
namespace submodule_filtration_coefficient_maps
open matroid_structure_entropy_decomposition_determinant_2.Sub finite_strict_complete_distance cocycle_rotation_degree_bounds
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K}

theorem additive_submodule_filtration_coefficient_maps (p q : K[X]) (e e' : ℕ) : poly_shift_matrix (p + q) e e' = poly_shift_matrix p e e' + poly_shift_matrix q e e' := by
  ext i j
  simp [poly_shift_matrix, add_mul]

theorem coeff_mul_const_smul (c : K) (p : K[X]) (e e' : ℕ) : poly_shift_matrix (C c * p) e e' = c • poly_shift_matrix p e e' := by
  ext i j
  simp [poly_shift_matrix, mul_assoc]

theorem eval2_monomial (p : K × K) {d j : ℕ} (h : j ≤ d) : charpoly_coeff_vector_truncation.val p d (X ^ j) = p.1 ^ j * p.2 ^ (d - j) := by
  rw [charpoly_coeff_vector_truncation.val_q_sum_formula, Finset.sum_eq_single ⟨j, by omega⟩ (fun i _ hi => ?_) (by simp)]
  · simp
  · rw [coeff_X_pow, ite_eq_right fun h' => hi (Fin.ext h'), mul_zero]

theorem eval2_mul_coeff_identity (p : K × K) {q : K[X]} {m e e' : ℕ} (hq : q.natDegree ≤ m) (he : e' = e + m) :
    pair_to_monomial_matrix p e' * poly_shift_matrix q e e' = charpoly_coeff_vector_truncation.val p m q • pair_to_monomial_matrix p e := by
  ext u j
  obtain ⟨d, rfl⟩ : ∃ d, e = d + 1 := ⟨e - 1, by have := j.2; omega⟩
  obtain rfl : e' = m + d + 1 := by omega
  have hj : (j : ℕ) ≤ d := Nat.lt_succ_iff.1 j.2
  have h := charpoly_coeff_vector_truncation.valuation_val_mul p hq ((natDegree_X_pow_le (j : ℕ)).trans hj)
  rw [charpoly_coeff_vector_truncation.val_q_sum_formula, eval2_monomial p hj] at h
  exact h

theorem nonvanishing_combination {p : K × K} (hp : p ≠ 0) (m : ℕ) : ∃ j ≤ m, charpoly_coeff_vector_truncation.val p m (X ^ j) ≠ 0 := by
  by_cases h : p.1 = 0
  · refine ⟨0, m.zero_le, ?_⟩
    rw [eval2_monomial p m.zero_le, pow_zero, one_mul]
    exact pow_ne_zero _ fun h₂ => hp (Prod.ext h h₂)
  · exact ⟨m, le_rfl, by simp [eval2_monomial p le_rfl, h]⟩

theorem matrix_poly_decomposition {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {n : ℕ} {p : K[X]}
    (hp : p.natDegree ≤ n + 1) :
    ∃ (u : K[X]) (c : K), u.natDegree ≤ n ∧ p = matrix_row_to_poly g 0 * u + C c * matrix_row_to_poly g 1 ^ (n + 1) := by
  obtain ⟨y, hy⟩ := charpoly_coeff_vector_truncation.surjective_charpoly_coeff_vector_truncation hg (charpoly_coeff_vector_truncation.dual_coefficient_map (n + 2) p)
  rw [charpoly_coeff_vector_truncation.charpoly_vec_mul_formula] at hy
  have deg : p.degree < (n + 2 : ℕ) := degree_le_natDegree.trans_lt (Nat.cast_lt.2 (by omega))
  refine ⟨_, y 0, natDegree_le_iff_degree_le.2
    (Order.le_of_lt_succ (charpoly_coeff_vector_truncation.degree_bound_polynomial_sum g fun j : Fin (n + 1) => y j.succ)), ?_⟩
  rw [charpoly_coeff_vector_truncation.coeff_vector_injective deg (charpoly_coeff_vector_truncation.degree_bound_polynomial_sum g y) hy, Fin.sum_univ_succ, add_comm, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [Fin.val_succ, show n + 2 - 1 - (j + 1) = n + 1 - 1 - j by omega]
    ring
  · simp

theorem submodule_map_coefficient_identity {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (q m : ℕ) :
    reindex_T (truncated_inverse_product g q (m + q)) (⊥ : M.Sub _) = (⊤ : M.Sub _).map (poly_shift_matrix (matrix_row_to_poly g 0 ^ q) m (m + q)) := by
  refine kernel_eq_image_of_complement ?_ fun x hx => ?_
  · ext i j
    exact congrFun (charpoly_coeff_vector_truncation.truncation_annihilates_low_degree_multiple hg q (charpoly_coeff_vector_truncation.monomial_degree_lt_charpoly_coeff_vector_truncation j)) i
  · obtain ⟨f, hf, rfl⟩ := charpoly_coeff_vector_truncation.coeff_vector_surjective_charpoly_coeff_vector_truncation_2 x
    obtain ⟨u, hu, rfl⟩ := charpoly_coeff_vector_truncation.analytic_factorization_at_zero hg hf hx
    exact ⟨_, charpoly_coeff_vector_truncation.matrix_vector_coeff_product _ hu _⟩

section hypothesis_bundle_cocycle_weight_difference
variable {𝒰 : Set (M.Sub Unit)} {ι J : Type} [Fintype ι] [Fintype J] {A : J → M.Sub ι}

theorem generic_iInf (h : ∀ j, matroid_structure_entropy_decomposition_determinant_2.sub_module_closure_inductive 𝒰 ι (A j)) : matroid_structure_entropy_decomposition_determinant_2.sub_module_closure_inductive 𝒰 ι (⨅ j, A j : M.Sub ι) :=
  Finset.inf_univ_eq_iInf A ▸ matroid_structure_entropy_decomposition_determinant_2.sub_module_closure_inductive.covered_inf _ fun j _ => h j

theorem generic_iSup (h : ∀ j, matroid_structure_entropy_decomposition_determinant_2.sub_module_closure_inductive 𝒰 ι (A j)) : matroid_structure_entropy_decomposition_determinant_2.sub_module_closure_inductive 𝒰 ι (⨆ j, A j : M.Sub ι) :=
  Finset.sup_univ_eq_iSup A ▸ matroid_structure_entropy_decomposition_determinant_2.sub_module_closure_inductive.covered_sup _ fun j _ => h j
end hypothesis_bundle_cocycle_weight_difference

variable {e e' e'' : ℕ}

def span_closed (A : M.Sub (Fin e)) (e' : ℕ) : M.Sub (Fin e') :=
  ⨆ i : Fin (e' - e + 1), A.map (poly_shift_matrix (X ^ (i : ℕ)) e e')

variable {A : M.Sub (Fin e)}

theorem sup_column_spans_le (he : e ≤ e') {B : M.Sub (Fin e')}
    (h : ∀ i, i + e ≤ e' → A.map (poly_shift_matrix (X ^ i) e e') ≤ B) : span_closed A e' ≤ B :=
  iSup_le fun i => h i (by have := i.2; omega)

theorem submodule_join_bound_ge_pow {p : K[X]} (hp : p.natDegree + e ≤ e') : A.map (poly_shift_matrix p e e') ≤ span_closed A e' := by
  have sum : poly_shift_matrix p e e' = ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i • poly_shift_matrix (X ^ i) e e' := by
    ext i j
    conv_lhs => rw [poly_shift_matrix, p.as_sum_range_C_mul_X_pow, Finset.sum_mul, finsetSum_coeff]
    simp only [Matrix.sum_apply, Matrix.smul_apply, poly_shift_matrix, mul_assoc, coeff_C_mul, smul_eq_mul]
  rw [sum]
  refine map_finset_sum_le_cocycle_rotation_degree_bounds _ _ fun i hi => (submodule_map_smul_monotone _ _ _).trans ?_
  exact le_iSup_of_le (α := M.Sub _) ⟨i, by have := Finset.mem_range.1 hi; omega⟩ le_rfl

theorem extend_submodule_self (A : M.Sub (Fin e)) : span_closed A e = A := by
  refine le_antisymm (sup_column_spans_le le_rfl fun i hi => ?_) ?_
  · rw [show i = 0 by omega, pow_zero, trunc_matrix_one_diag, matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_one]
  · simpa [trunc_matrix_one_diag] using submodule_join_bound_ge_pow (A := A) (p := 1) (e' := e) (by simp)

theorem extend_submodule_bot (e e' : ℕ) : span_closed (⊥ : M.Sub (Fin e)) e' = ⊥ := by simp [span_closed]

theorem matrix_span_monotone {A B : M.Sub (Fin e)} (h : A ≤ B) (e' : ℕ) : span_closed A e' ≤ span_closed B e' :=
  iSup_mono fun _ => sub_map_mono _ h

theorem extend_submodule_le_filtration {a : good_tuple_structure_truncated_gauge_approximation M} (ha : a.valuation_step_increment) (he : e ≤ e') : span_closed (a e) e' ≤ a e' :=
  sup_column_spans_le he fun i hi => poly_trunc_bound ha fun j hj => by rw [natDegree_X_pow]; omega

theorem extend_submodule_map_le_extend (he : e ≤ e') {q : K[X]} (hq : q.natDegree + e' ≤ e'') :
    (span_closed A e').map (poly_shift_matrix q e' e'') ≤ span_closed A e'' := by
  refine sub_map_le_iff_le_comap.2 (sup_column_spans_le he fun i hi => sub_map_le_iff_le_comap.1 ?_)
  rw [map_map_composition_hahn_series_coefficients_and_embeddings, trunc_matrix_mul_trunc_matrix q (by simpa using hi)]
  exact submodule_join_bound_ge_pow (by have := nat_degree_mul_X_pow_bound q i; omega)

theorem iterate_le_iterate_of_le (he : e ≤ e') (coroot_commutes_with_other_e : e' ≤ e'') : span_closed A e'' ≤ span_closed (span_closed A e') e'' := by
  refine sup_column_spans_le (he.trans coroot_commutes_with_other_e) fun i hi => ?_
  obtain ⟨a, b, rfl, ha, hb⟩ : ∃ a b, i = b + a ∧ a + e ≤ e' ∧ b + e' ≤ e'' :=
    ⟨min i (e' - e), i - min i (e' - e), by omega, by omega, by omega⟩
  rw [pow_add, ← trunc_matrix_mul_trunc_matrix _ (e' := e') (by simpa using ha), ← map_map_composition_hahn_series_coefficients_and_embeddings]
  exact (sub_map_mono _ (submodule_join_bound_ge_pow (by simpa using ha))).trans (submodule_join_bound_ge_pow (by simpa using hb))

theorem iterate_map_eq_map {p : K × K} (hp : p ≠ 0) (he : e ≤ e') : (span_closed A e').map (pair_to_monomial_matrix p e') = A.map (pair_to_monomial_matrix p e) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le he
  apply le_antisymm
  · refine sub_map_le_iff_le_comap.2 (sup_column_spans_le he fun i hi => sub_map_le_iff_le_comap.1 ?_)
    rw [map_map_composition_hahn_series_coefficients_and_embeddings, eval2_mul_coeff_identity p (m := m) (by rw [natDegree_X_pow]; omega) rfl]
    exact submodule_map_smul_monotone _ _ _
  · obtain ⟨j, hj, val⟩ := nonvanishing_combination hp m
    rw [← submodule_map_smul_matrix_eq val.isUnit, ← eval2_mul_coeff_identity p (by simpa using hj) rfl, ← map_map_composition_hahn_series_coefficients_and_embeddings]
    exact sub_map_mono _ (submodule_join_bound_ge_pow (by rw [natDegree_X_pow]; omega))

section Pair
variable {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)
include hg

theorem iterate_succ_bound_submodule_filtration_coefficient_maps (j : ℕ) : span_closed A (e + j + 1) ≤
    (span_closed A (e + j)).map (bidiagonal_matrix (g 0 0) (g 0 1) (e + j)) ⊔ A.map (poly_shift_matrix (matrix_row_to_poly g 1 ^ (j + 1)) e (e + j + 1)) := by
  refine sup_column_spans_le (by omega) fun i hi => ?_
  obtain ⟨u, c, hu, eq⟩ := matrix_poly_decomposition hg (p := X ^ i) (n := j) (by rw [natDegree_X_pow]; omega)
  rw [eq, additive_submodule_filtration_coefficient_maps, coeff_mul_const_smul]
  refine (submodule_map_add_subadditive _ _ _).trans (sup_le_sup ?_ (submodule_map_smul_monotone _ _ _))
  rw [← trunc_matrix_mul_trunc_matrix _ (e' := e + j) (by omega), ← map_map_composition_hahn_series_coefficients_and_embeddings, binary_fn_equals_poly_fn]
  exact sub_map_mono _ (submodule_join_bound_ge_pow (by omega))

theorem top_map_composition_bound_submodule_filtration_coefficient_maps_2 (n : ℕ) :
    reindex_T (poly_shift_matrix (matrix_row_to_poly g 1 ^ n) (e + 1) (e + n + 1)) ((⊤ : M.Sub _).map (bidiagonal_matrix (g 0 0) (g 0 1) (e + n))) ≤
      (⊤ : M.Sub _).map (bidiagonal_matrix (g 0 0) (g 0 1) e) := by
  have hp : matrix_to_pair g ≠ 0 := fun h => hg (by
    obtain ⟨h₀, h₁⟩ := Prod.mk_eq_zero.1 h
    simp [Matrix.det_fin_two, h₁, neg_eq_zero.1 h₀])
  have ker : ∀ d, (⊤ : M.Sub _).map (bidiagonal_matrix (g 0 0) (g 0 1) d) = reindex_T (pair_to_monomial_matrix (matrix_to_pair g) (d + 1)) ⊥ := fun d => by
    rw [pair_kernel_is_line hp, matrix_to_pair, neg_neg]
  have val : charpoly_coeff_vector_truncation.val (matrix_to_pair g) n (matrix_row_to_poly g 1 ^ n) ≠ 0 := by
    rw [charpoly_coeff_vector_truncation.val_row_pow]
    refine pow_ne_zero _ fun h => hg ?_
    rw [Matrix.det_fin_two]
    simp only [matrix_to_pair] at h
    linear_combination h
  rw [ker, ker, sub_comap_comap, eval2_mul_coeff_identity _ (charpoly_coeff_vector_truncation.matrix_entry_power_degree_bound g 1 n) (by omega),
    submodule_comap_smul_matrix_eq val.isUnit]

theorem iterate_inf_map_bound {a : good_tuple_structure_truncated_gauge_approximation M} (ha : a.valuation_step_increment) (sat : IsCompatibleWith a (matrix_row_to_poly g 1) 1) (e j : ℕ) :
    span_closed (a e) (e + j + 1) ⊓ (a (e + j)).map (bidiagonal_matrix (g 0 0) (g 0 1) (e + j)) ≤
      (span_closed (a e) (e + j)).map (bidiagonal_matrix (g 0 0) (g 0 1) (e + j)) := by
  have hl : (g 0 0, g 0 1) ≠ 0 := fun h => hg (by
    obtain ⟨h₀, h₁⟩ := Prod.mk_eq_zero.1 h
    simp [Matrix.det_fin_two, h₀, h₁])
  have low := sub_map_mono (bidiagonal_matrix (g 0 0) (g 0 1) (e + j)) (extend_submodule_le_filtration ha (Nat.le_add_right e j))
  refine (inf_le_inf_right _ (iterate_succ_bound_submodule_filtration_coefficient_maps hg j)).trans ((sup_inf_assoc_of_le _ low).trans_le (sup_le le_rfl ?_))
  rcases e with _ | d
  · rw [submodule_eq_of_isEmpty (a 0) ⊥, matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_bot_submodule_lattice_operations_3, bot_inf_eq]
    exact bot_le
  rintro _ ⟨⟨f, hf, rfl⟩, f₁, hf₁, e₁⟩
  have deg := charpoly_coeff_vector_truncation.matrix_entry_power_degree_bound g 1
  have neg_step_approximation_integrability := charpoly_coeff_vector_truncation.linear_form_degree_bound_charpoly_coeff_vector_truncation g 0
  have neg_log_V1_weight := charpoly_coeff_vector_truncation.linear_form_degree_bound_charpoly_coeff_vector_truncation g 1
  obtain ⟨f₂, -, rfl⟩ : f ∈ ((⊤ : M.Sub _).map (bidiagonal_matrix (g 0 0) (g 0 1) d)).1 := by
    have := top_map_composition_bound_submodule_filtration_coefficient_maps_2 (M := M) hg (e := d) (j + 1)
    rw [show d + (j + 1) = d + 1 + j by omega] at this
    exact this (mem_sub_comap.2 ⟨f₁, top_sub_contains_all _, e₁⟩)
  have comm : poly_shift_matrix (matrix_row_to_poly g 1 ^ (j + 1)) (d + 1) (d + 1 + j + 1) * bidiagonal_matrix (g 0 0) (g 0 1) d =
      bidiagonal_matrix (g 0 0) (g 0 1) (d + 1 + j) * poly_shift_matrix (matrix_row_to_poly g 1 ^ (j + 1)) d (d + 1 + j) := by
    rw [binary_fn_equals_poly_fn, binary_fn_equals_poly_fn, trunc_matrix_mul_trunc_matrix _ (by have := linear_form_natDegree_le_one (g 0 0) (g 0 1); omega),
      trunc_matrix_mul_trunc_matrix _ (by have := deg (j + 1); omega), mul_comm]
  rw [matrix_apply_mul, comm, ← matrix_apply_mul] at e₁ ⊢
  have e₂ : f₁ = base_tag_true M.W (poly_shift_matrix (matrix_row_to_poly g 1 ^ (j + 1)) d (d + 1 + j)) f₂ :=
    sub_eq_zero.1 (mem_submodule_bot_iff.1 ((linear_product_factorization_valuations.vanishing_of_twist hl _).le (mem_sub_comap.2 (mem_submodule_bot_iff.2 (by rw [map_sub, e₁, sub_self])))))
  have hf₂ : f₂ ∈ (a d).1 := ((sat.pow (j + 1)).comap_eq d _ (by omega)).le (mem_sub_comap.2 (e₂ ▸ hf₁))
  refine ⟨_, ?_, rfl⟩
  rw [pow_succ, ← trunc_matrix_mul_trunc_matrix _ (e' := d + 1) (by omega), ← matrix_apply_mul]
  exact submodule_join_bound_ge_pow (by have := deg j; omega) ⟨_, (sat.comap_eq d _ rfl).ge hf₂, rfl⟩
end Pair

end submodule_filtration_coefficient_maps
end matrix_step_filtration_foundations
end entropy_decomposition_determinant
