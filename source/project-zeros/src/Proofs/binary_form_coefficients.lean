module
public import Proofs.bidiagonal_valuation_decomp
public import Proofs.trunc_matrix_factorization
import Proofs.matrix_kernel_image

@[expose] public section

open Polynomial hiding map_map
open scoped BigOperators
noncomputable section
namespace entropy_decomposition_determinant
namespace matrix_step_filtration_foundations
namespace submodule_filtration_coefficient_maps
open matroid_structure_entropy_decomposition_determinant_4.Sub finite_strict_complete_distance cocycle_rotation_degree_bounds
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K}

theorem coefficient_map_additive_submodule_filtration_coefficient_maps (p q : K[X]) (e e' : ℕ) : poly_coeff_matrix_matrix_step_filtration_foundations (p + q) e e' = poly_coeff_matrix_matrix_step_filtration_foundations p e e' + poly_coeff_matrix_matrix_step_filtration_foundations q e e' := by
  ext r i
  simp [poly_coeff_matrix_matrix_step_filtration_foundations, add_mul]

theorem coefficient_map_smul (c : K) (p : K[X]) (e e' : ℕ) : poly_coeff_matrix_matrix_step_filtration_foundations (C c * p) e e' = c • poly_coeff_matrix_matrix_step_filtration_foundations p e e' := by
  ext r i
  simp [poly_coeff_matrix_matrix_step_filtration_foundations, mul_assoc]

theorem binary_form_eval_monomial (p : K × K) {d j : ℕ} (h : j ≤ d) : charpoly_coeff_vector_truncation.val p d (X ^ j) = p.1 ^ j * p.2 ^ (d - j) := by
  rw [charpoly_coeff_vector_truncation.val_expansion_charpoly_coeff_vector_truncation,
    Fin.sum_univ_eq_sum_range (fun i => p.1 ^ i * p.2 ^ (d - i) * (X ^ j : K[X]).coeff i)]
  simp [coeff_X_pow, Nat.lt_succ_of_le h]

theorem polynomial_eval_jackson_lemma (p : K × K) {q : K[X]} {m e e' : ℕ} (hq : q.natDegree ≤ m) (he : e' = e + m) :
    row_vector_from_pair p e' * poly_coeff_matrix_matrix_step_filtration_foundations q e e' = charpoly_coeff_vector_truncation.val p m q • row_vector_from_pair p e := by
  subst he
  ext u ⟨i, hi⟩
  have key := charpoly_coeff_vector_truncation.val_mul_product p hq (f' := X ^ i) (d' := e - 1) (by rw [natDegree_X_pow]; omega)
  rw [binary_form_eval_monomial p (by omega : i ≤ e - 1), charpoly_coeff_vector_truncation.val_expansion_charpoly_coeff_vector_truncation p (m + (e - 1)) (q * X ^ i),
    Fin.sum_univ_eq_sum_range (fun r : ℕ => p.1 ^ r * p.2 ^ (m + (e - 1) - r) * (q * X ^ i : K[X]).coeff r),
    show m + (e - 1) + 1 = e + m by omega] at key
  simp only [Matrix.mul_apply, row_vector_from_pair, poly_coeff_matrix_matrix_step_filtration_foundations, Matrix.smul_apply, smul_eq_mul]
  rw [show e + m - 1 = m + (e - 1) by omega,
    Fin.sum_univ_eq_sum_range (fun r : ℕ => p.1 ^ r * p.2 ^ (m + (e - 1) - r) * (q * X ^ i : K[X]).coeff r), ← key]

theorem nonvanishing_monomial_exists {p : K × K} (hp : p ≠ 0) (m : ℕ) : ∃ j ≤ m, charpoly_coeff_vector_truncation.val p m (X ^ j) ≠ 0 := by
  by_cases h2 : p.2 = 0
  · have h1 : p.1 ≠ 0 := fun h1 => hp (Prod.ext h1 h2)
    exact ⟨m, le_rfl, by simp [binary_form_eval_monomial, h1]⟩
  · exact ⟨0, Nat.zero_le m, by rw [binary_form_eval_monomial p (Nat.zero_le m)]; simp [h2]⟩

theorem polynomial_decomposition_via_matrix {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {n : ℕ} {p : K[X]}
    (hp : p.natDegree ≤ n + 1) :
    ∃ (u : K[X]) (c : K), u.natDegree ≤ n ∧ p = matrix_row_to_poly g 0 * u + C c * matrix_row_to_poly g 1 ^ (n + 1) := by
  obtain ⟨y, hy⟩ := charpoly_coeff_vector_truncation.invertible_matrix_surjective hg (charpoly_coeff_vector_truncation.polynomial_logarithmic_cost_expression (n + 2) p)
  rw [charpoly_coeff_vector_truncation.charpoly_vec_mul_formula] at hy
  have hpd : p.degree < (n + 2 : ℕ) :=
    (degree_le_of_natDegree_le hp).trans_lt (by norm_cast; omega)
  have hp' := charpoly_coeff_vector_truncation.injective_charpoly_coeff_vector_truncation hpd (charpoly_coeff_vector_truncation.degree_bound_of_polynomial_sum g y) hy
  refine ⟨∑ j : Fin (n + 1), C (y j.succ) * (matrix_row_to_poly g 0 ^ (j : ℕ) * matrix_row_to_poly g 1 ^ (n - j)), y 0, ?_, ?_⟩
  · refine natDegree_sum_le_of_forall_le _ _ fun j _ => (natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans ?_)
    have := charpoly_coeff_vector_truncation.matrix_entry_polynomial_power_degree_bound g 0 j
    have := charpoly_coeff_vector_truncation.matrix_entry_polynomial_power_degree_bound g 1 (n - j)
    omega
  · rw [hp', Fin.sum_univ_succ, Finset.mul_sum, add_comm (C (y 0) * _)]
    congr 1
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [Fin.val_succ, show n + 2 - 1 - ((j : ℕ) + 1) = n - j by omega, pow_succ]
      ring
    · simp

theorem submodule_map_coefficient_identity {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (q m : ℕ) :
    preimage_2 (trunc_times_inverse g q (m + q)) (⊥ : M.Sub _) = (⊤ : M.Sub _).map (poly_coeff_matrix_matrix_step_filtration_foundations (matrix_row_to_poly g 0 ^ q) m (m + q)) := by
  refine sub_module_image_of_kernel_splitting ?_ fun x hx => ?_
  · ext i j
    exact congrFun (charpoly_coeff_vector_truncation.annihilator_factorization_sufficient hg q (charpoly_coeff_vector_truncation.pow_X_degree_lt j)) i
  · obtain ⟨f, hf, rfl⟩ := charpoly_coeff_vector_truncation.coeff_vector_surjective_charpoly_coeff_vector_truncation_3 x
    obtain ⟨u, hu, rfl⟩ := charpoly_coeff_vector_truncation.annihilator_factorization_existence hg hf hx
    exact ⟨_, charpoly_coeff_vector_truncation.matrix_vec_mul_poly_product _ hu _⟩

section evaluation_continuity_factorization
variable {𝒰 : Set (M.Sub Unit)} {ι J : Type} [Fintype ι] [Fintype J] {A : J → M.Sub ι}

theorem filter_map_iInf (h : ∀ j, matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive 𝒰 ι (A j)) : matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive 𝒰 ι (⨅ j, A j : M.Sub ι) := by
  rw [← Finset.inf_univ_eq_iInf]
  exact matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.finset_inf_mem _ fun j _ => h j

theorem filter_map_iSup (h : ∀ j, matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive 𝒰 ι (A j)) : matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive 𝒰 ι (⨆ j, A j : M.Sub ι) := by
  rw [← Finset.sup_univ_eq_iSup]
  exact matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.spanned_finset_sup _ fun j _ => h j
end evaluation_continuity_factorization

section Maps
variable {ι κ J : Type} [Fintype ι] [Fintype κ]

private theorem map_add_le_sup_cocycle_rotation_degree_bounds (s t : Matrix κ ι K) (B : M.Sub ι) : B.map (s + t) ≤ B.map s ⊔ B.map t := by
  rintro _ ⟨x, hx, rfl⟩
  rw [matrix_vec_mul_add]
  exact Submodule.add_mem_sup ⟨x, hx, rfl⟩ ⟨x, hx, rfl⟩

private theorem map_smul_le (c : K) (t : Matrix κ ι K) (B : M.Sub ι) : B.map (c • t) ≤ B.map t := by
  rintro _ ⟨x, hx, rfl⟩
  rw [matrix_vec_mul_smul]
  exact Submodule.smul_mem _ c ⟨x, hx, rfl⟩

private theorem phi_action_commute {c : K} (hc : c ≠ 0) (t : Matrix κ ι K) (B : M.Sub ι) : B.map (c • t) = B.map t :=
  le_antisymm (map_smul_le c t B) (by simpa [smul_smul, inv_mul_cancel₀ hc] using map_smul_le c⁻¹ (c • t) B)

private theorem annihilator_smul_eq {c : K} (hc : c ≠ 0) (t : Matrix κ ι K) :
    preimage_2 (c • t) (⊥ : M.Sub κ) = preimage_2 t ⊥ := by
  ext x
  simp only [mem_preimage_iff_x, matrix_vec_mul_smul, sub_bot_coe, Submodule.mem_bot, smul_eq_zero, hc, false_or]

private theorem map_sum_matrix_le (s : Finset J) (t : J → Matrix κ ι K) (B : M.Sub ι) {D : M.Sub κ}
    (h : ∀ j ∈ s, B.map (t j) ≤ D) : B.map (∑ j ∈ s, t j) ≤ D := by
  refine Finset.sum_induction _ (fun t => B.map t ≤ D) (fun _ _ h₁ h₂ => ?_) (by simp) h
  exact (map_add_le_sup_cocycle_rotation_degree_bounds _ _ _).trans (sup_le h₁ h₂)
end Maps

variable {e e' e'' : ℕ}

def matrix_image (A : M.Sub (Fin e)) (e' : ℕ) : M.Sub (Fin e') :=
  ⨆ i : Fin (e' - e + 1), A.map (poly_coeff_matrix_matrix_step_filtration_foundations (X ^ (i : ℕ)) e e')

variable {A : M.Sub (Fin e)}

theorem sup_norm_le_uniform_bound (he : e ≤ e') {B : M.Sub (Fin e')}
    (h : ∀ i, i + e ≤ e' → A.map (poly_coeff_matrix_matrix_step_filtration_foundations (X ^ i) e e') ≤ B) : matrix_image A e' ≤ B :=
  iSup_le fun i => h i (by omega)

theorem map_polynomial_le_span {p : K[X]} (hp : p.natDegree + e ≤ e') : A.map (poly_coeff_matrix_matrix_step_filtration_foundations p e e') ≤ matrix_image A e' := by
  have hmul : poly_coeff_matrix_matrix_step_filtration_foundations p e e' = ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i • poly_coeff_matrix_matrix_step_filtration_foundations (X ^ i) e e' := by
    ext r j
    simp only [poly_coeff_matrix_matrix_step_filtration_foundations, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    conv_lhs => rw [p.as_sum_range_C_mul_X_pow]
    rw [Finset.sum_mul, finsetSum_coeff]
    exact Finset.sum_congr rfl fun i _ => by rw [mul_assoc, coeff_C_mul]
  rw [hmul]
  refine map_sum_matrix_le _ _ _ fun i hi => (map_smul_le _ _ _).trans ?_
  exact le_iSup_of_le (⟨i, by simp at hi; omega⟩ : Fin (e' - e + 1)) le_rfl

theorem restriction_of_self_is_self (A : M.Sub (Fin e)) : matrix_image A e = A := by
  refine le_antisymm (sup_norm_le_uniform_bound le_rfl fun i hi => ?_) ?_
  · obtain rfl : i = 0 := by omega
    rw [pow_zero, trunc_one_diag_eq_one, matroid_structure_entropy_decomposition_determinant_4.Sub.map_one_eq_self]
  · simpa [trunc_one_diag_eq_one] using map_polynomial_le_span (A := A) (p := 1) (e' := e) (by simp)

theorem restriction_of_bot_is_bot (e e' : ℕ) : matrix_image (⊥ : M.Sub (Fin e)) e' = ⊥ :=
  bot_unique (iSup_le fun _ => (matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_bot_submodule_lattice_operations_3 _).le)

theorem monotone_matrix_sub {A B : M.Sub (Fin e)} (h : A ≤ B) (e' : ℕ) : matrix_image A e' ≤ matrix_image B e' :=
  iSup_mono fun _ => matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_mono _ h

theorem restriction_of_element_le_element {a : approximation_data_field_sieve_construction M} (ha : a.is_stable_under_polynomials) (he : e ≤ e') : matrix_image (a e) e' ≤ a e' := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le he
  exact sup_norm_le_uniform_bound he fun i hi => monomial_map_bound ha e d i (by omega)

theorem restriction_map_polynomial_bound (he : e ≤ e') {q : K[X]} (hq : q.natDegree + e' ≤ e'') :
    (matrix_image A e').map (poly_coeff_matrix_matrix_step_filtration_foundations q e' e'') ≤ matrix_image A e'' := by
  rw [matrix_image, finite_strict_complete_distance.map_sup_commutes]
  refine iSup_le fun i => ?_
  have hi : (X ^ (i : ℕ) : K[X]).natDegree + e ≤ e' := by rw [natDegree_X_pow]; omega
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp, trunc_mul_trunc_eq_trunc_product q hi]
  have := natDegree_mul_le (p := q) (q := X ^ (i : ℕ))
  exact map_polynomial_le_span (by omega)

theorem restriction_transitive_inequality (he : e ≤ e') (coroot_commutes_with_other_e : e' ≤ e'') : matrix_image A e'' ≤ matrix_image (matrix_image A e') e'' := by
  refine sup_norm_le_uniform_bound (he.trans coroot_commutes_with_other_e) fun i hi => ?_
  obtain ⟨i₁, i₂, rfl, h₁, h₂⟩ : ∃ i₁ i₂, i = i₂ + i₁ ∧ i₁ + e ≤ e' ∧ i₂ + e' ≤ e'' :=
    ⟨min i (e' - e), i - min i (e' - e), by omega, by omega, by omega⟩
  have h₁' : (X ^ i₁ : K[X]).natDegree + e ≤ e' := by rwa [natDegree_X_pow]
  have h₂' : (X ^ i₂ : K[X]).natDegree + e' ≤ e'' := by rwa [natDegree_X_pow]
  rw [pow_add, ← trunc_mul_trunc_eq_trunc_product _ h₁', ← matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp]
  exact (matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_mono _ (map_polynomial_le_span h₁')).trans (map_polynomial_le_span h₂')

theorem restriction_map_pair_eq_map {p : K × K} (hp : p ≠ 0) (he : e ≤ e') : (matrix_image A e').map (row_vector_from_pair p e') = A.map (row_vector_from_pair p e) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le he
  have total_coeff_degree : ∀ i ≤ d, (X ^ i : K[X]).natDegree ≤ d := fun i hi => by rwa [natDegree_X_pow]
  refine le_antisymm ?_ ?_
  · rw [matrix_image, finite_strict_complete_distance.map_sup_commutes]
    refine iSup_le fun i => ?_
    rw [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp, polynomial_eval_jackson_lemma p (total_coeff_degree i (by omega)) rfl]
    exact map_smul_le _ _ _
  · obtain ⟨j, hj, kernel_nonzero_2⟩ := nonvanishing_monomial_exists hp d
    rw [← phi_action_commute kernel_nonzero_2, ← polynomial_eval_jackson_lemma p (total_coeff_degree j hj) rfl, ← matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp]
    exact matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_mono _ (map_polynomial_le_span (by rw [natDegree_X_pow]; omega))

section Pair
variable {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)
include hg

theorem restriction_succ_bound (j : ℕ) : matrix_image A (e + j + 1) ≤
    (matrix_image A (e + j)).map (bidiagonal_matrix (g 0 0) (g 0 1) (e + j)) ⊔ A.map (poly_coeff_matrix_matrix_step_filtration_foundations (matrix_row_to_poly g 1 ^ (j + 1)) e (e + j + 1)) := by
  refine sup_norm_le_uniform_bound (by omega) fun i hi => ?_
  obtain ⟨u, c, hu, h_not_in_ideal_3⟩ := polynomial_decomposition_via_matrix hg (n := j) (p := X ^ i) (by rw [natDegree_X_pow]; omega)
  rw [h_not_in_ideal_3, coefficient_map_additive_submodule_filtration_coefficient_maps, coefficient_map_smul]
  refine (map_add_le_sup_cocycle_rotation_degree_bounds _ _ _).trans (sup_le_sup ?_ (map_smul_le _ _ _))
  have hu' : u.natDegree + e ≤ e + j := by omega
  rw [← trunc_mul_trunc_eq_trunc_product _ hu' (e + j + 1), ← matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp, linear_poly_trunc_eq]
  exact matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_mono _ (map_polynomial_le_span hu')

theorem top_map_composition_bound_submodule_filtration_coefficient_maps_3 (n : ℕ) :
    preimage_2 (poly_coeff_matrix_matrix_step_filtration_foundations (matrix_row_to_poly g 1 ^ n) (e + 1) (e + n + 1)) ((⊤ : M.Sub _).map (bidiagonal_matrix (g 0 0) (g 0 1) (e + n))) ≤
      (⊤ : M.Sub _).map (bidiagonal_matrix (g 0 0) (g 0 1) e) := by
  have hz : ((-g 0 1, g 0 0) : K × K) ≠ 0 := by
    intro h
    simp_all [Prod.ext_iff, Matrix.det_fin_two]
  have hr : ∀ k, (⊤ : M.Sub (Fin k)).map (bidiagonal_matrix (g 0 0) (g 0 1) k) = preimage_2 (row_vector_from_pair (-g 0 1, g 0 0) (k + 1)) ⊥ := by
    intro k
    rw [submodule_orthogonal_complement_eq_map hz]
    simp
  have boolean_component_weight : charpoly_coeff_vector_truncation.val (-g 0 1, g 0 0) n (matrix_row_to_poly g 1 ^ n) = g.det ^ n := by
    rw [charpoly_coeff_vector_truncation.val_row_power, Matrix.det_fin_two]; dsimp only; ring
  rw [hr, hr, sub_comap_compose, polynomial_eval_jackson_lemma _ (charpoly_coeff_vector_truncation.matrix_entry_polynomial_power_degree_bound g 1 n) (by omega), boolean_component_weight,
    annihilator_smul_eq (pow_ne_zero n hg)]

private theorem factorization_through_restriction {k n : ℕ} (hk : k = e + n) {f : Fin (e + 1) → M.W} {f₁ : Fin k → M.W}
    (h : base_tag_true M.W (poly_coeff_matrix_matrix_step_filtration_foundations (matrix_row_to_poly g 1 ^ n) (e + 1) (k + 1)) f = base_tag_true M.W (bidiagonal_matrix (g 0 0) (g 0 1) k) f₁) :
    ∃ f₂, base_tag_true M.W (bidiagonal_matrix (g 0 0) (g 0 1) e) f₂ = f := by
  subst hk
  obtain ⟨f₂, -, hf₂⟩ := top_map_composition_bound_submodule_filtration_coefficient_maps_3 hg n ⟨f₁, trivial, h.symm⟩
  exact ⟨f₂, hf₂⟩

theorem restriction_meet_map_bound {a : approximation_data_field_sieve_construction M} (ha : a.is_stable_under_polynomials) (sat : IsCompatibleWith a (matrix_row_to_poly g 1) 1) (e j : ℕ) :
    matrix_image (a e) (e + j + 1) ⊓ (a (e + j)).map (bidiagonal_matrix (g 0 0) (g 0 1) (e + j)) ≤
      (matrix_image (a e) (e + j)).map (bidiagonal_matrix (g 0 0) (g 0 1) (e + j)) := by
  refine (inf_le_inf_right _ (restriction_succ_bound hg (A := a e) j)).trans ?_
  rw [sup_inf_assoc_of_le _ (matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_mono _ (restriction_of_element_le_element ha (Nat.le_add_right e j)))]
  refine sup_le le_rfl ?_
  rintro _ ⟨⟨f, -, rfl⟩, f₁, hmem, hy⟩
  refine ⟨f₁, ?_, hy⟩
  have hl : ((g 0 0, g 0 1) : K × K) ≠ 0 := by
    intro h
    simp_all [Prod.ext_iff, Matrix.det_fin_two]
  have inj : ∀ {k : ℕ}, Function.Injective (base_tag_true M.W (bidiagonal_matrix (g 0 0) (g 0 1) k)) := by
    intro k x y h
    have hm : x - y ∈ (preimage_2 (bidiagonal_matrix (g 0 0) (g 0 1) k) (⊥ : M.Sub _)).1 := by
      rw [mem_preimage_iff_x, map_sub, h, sub_self]; exact zero_mem _
    rwa [linear_product_factorization_valuations.kernel_trivial hl, sub_bot_coe, Submodule.mem_bot, sub_eq_zero] at hm
  cases e with
  | zero =>
    obtain rfl : f₁ = 0 := inj (by rw [hy, Subsingleton.elim f 0, map_zero, map_zero])
    exact zero_mem _
  | succ e₀ =>
    obtain ⟨f₂, rfl⟩ := factorization_through_restriction hg (e := e₀) (k := e₀ + 1 + j) (n := j + 1) (by omega) hy.symm
    have h1 : (C (g 0 0) * X + C (g 0 1)).natDegree + e₀ ≤ e₀ + 1 := by
      have := one_point_poly_degree_le_one (g 0 0) (g 0 1); omega
    have h2 : (matrix_row_to_poly g 1 ^ (j + 1)).natDegree + e₀ ≤ e₀ + 1 + j := by
      have := charpoly_coeff_vector_truncation.matrix_entry_polynomial_power_degree_bound g 1 (j + 1); omega
    have h3 : (matrix_row_to_poly g 1).natDegree + e₀ ≤ e₀ + 1 := by
      have := charpoly_coeff_vector_truncation.matrix_column_poly_degree_le_one g 1; omega
    have h4 : (matrix_row_to_poly g 1 ^ j).natDegree + (e₀ + 1) ≤ e₀ + 1 + j := by
      have := charpoly_coeff_vector_truncation.matrix_entry_polynomial_power_degree_bound g 1 j; omega
    have h_matrix_def_2 : poly_coeff_matrix_matrix_step_filtration_foundations (matrix_row_to_poly g 1 ^ (j + 1)) (e₀ + 1) (e₀ + 1 + j + 1) * bidiagonal_matrix (g 0 0) (g 0 1) e₀ =
        bidiagonal_matrix (g 0 0) (g 0 1) (e₀ + 1 + j) * poly_coeff_matrix_matrix_step_filtration_foundations (matrix_row_to_poly g 1 ^ (j + 1)) e₀ (e₀ + 1 + j) := by
      rw [linear_poly_trunc_eq, linear_poly_trunc_eq, trunc_mul_trunc_eq_trunc_product _ h1, trunc_mul_trunc_eq_trunc_product _ h2, mul_comm (matrix_row_to_poly g 1 ^ (j + 1))]
    have hf₁ : f₁ = base_tag_true M.W (poly_coeff_matrix_matrix_step_filtration_foundations (matrix_row_to_poly g 1 ^ j) (e₀ + 1) (e₀ + 1 + j))
        (base_tag_true M.W (poly_coeff_matrix_matrix_step_filtration_foundations (matrix_row_to_poly g 1) e₀ (e₀ + 1)) f₂) := by
      rw [matrix_to_linear_map_mul_apply, trunc_mul_trunc_eq_trunc_product _ h3, ← pow_succ]
      exact inj (by rw [hy, matrix_to_linear_map_mul_apply, matrix_to_linear_map_mul_apply, h_matrix_def_2])
    rw [hf₁] at hmem ⊢
    have tau_maps_into_o : base_tag_true M.W (poly_coeff_matrix_matrix_step_filtration_foundations (matrix_row_to_poly g 1) e₀ (e₀ + 1)) f₂ ∈ (a (e₀ + 1)).1 := by
      rwa [← (sat.pow j).comap_eq (e₀ + 1) (e₀ + 1 + j) rfl]
    exact map_polynomial_le_span (A := a (e₀ + 1)) h4 ⟨_, tau_maps_into_o, rfl⟩
end Pair

end submodule_filtration_coefficient_maps
end matrix_step_filtration_foundations
end entropy_decomposition_determinant
