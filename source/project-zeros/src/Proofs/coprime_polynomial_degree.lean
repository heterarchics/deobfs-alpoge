module
public import Proofs.sylvester_module_height
public import Proofs.coprime_linear_independence
public import Proofs.rank_filtration_monotone
public import Proofs.bidiagonal_valuation_decomp
public import Proofs.trunc_coeff_matrix

@[expose] public section

open Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace spectral_character_approximation.coprime_polynomial_existence
open entropy_decomposition_determinant entropy_decomposition_determinant.matrix_step_filtration_foundations entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space
open entropy_decomposition_determinant.matrix_step_filtration_foundations.cocycle_rotation_degree_bounds entropy_decomposition_determinant.matrix_step_filtration_foundations.linear_product_factorization_valuations

section Helpers

variable {K : Type} [Field K]

theorem swap_pair_scalar_multiple {x y : K} (h : (x, y) ≠ 0) :
    ∃ c : K, c ≠ 0 ∧ ((y, x) : K × K) = c • def_height_bounds_and_constructions_3 (slope_to_one_point x y) := by
  by_cases hx : x = 0
  · subst hx
    have hy : y ≠ 0 := fun hy => h (by simp [hy])
    refine ⟨y, hy, ?_⟩
    simp [slope_to_one_point, def_height_bounds_and_constructions_3]
  · refine ⟨x, hx, ?_⟩
    simp only [slope_to_one_point, hx, ite_false, def_height_bounds_and_constructions_3, OnePoint.elim_some, Prod.smul_mk, smul_eq_mul, mul_one]
    rw [mul_div_cancel₀ _ hx]

theorem dual_eval_coeff_identity {ι : Type} [Fintype ι] (f : ι → K[X]) {e : ℕ} (hf : ∀ j, (f j).natDegree < e)
    (s : OnePoint K) (j : ι) :
    (row_vector_from_pair (def_height_bounds_and_constructions_3 s) e * pi_indexed_submodule f e) () j = s.elim ((f j).coeff (e - 1)) fun a => (f j).eval a := by
  simp only [Matrix.mul_apply, row_vector_from_pair, pi_indexed_submodule]
  induction s using OnePoint.rec with
  | infty =>
    simp only [def_height_bounds_and_constructions_3, OnePoint.elim_infty, one_pow, one_mul]
    have he : 0 < e := (Nat.zero_le _).trans_lt (hf j)
    rw [Finset.sum_eq_single (⟨e - 1, by omega⟩ : Fin e)]
    · simp
    · intro i _ hi
      have h0 : e - 1 - (i : ℕ) ≠ 0 := by
        intro h0
        apply hi
        ext
        simp only
        omega
      simp [zero_pow h0]
    · simp
  | coe a =>
    simp only [def_height_bounds_and_constructions_3, OnePoint.elim_some, one_pow, mul_one]
    rw [eval_eq_sum_range' (hf j), ← Fin.sum_univ_eq_sum_range (fun i => (f j).coeff i * a ^ i)]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem submodule_map_smul_eq_map {M : finite_strict_complete_distance.{0} K} {ι κ : Type} [Fintype ι] [Fintype κ] {c : K} (hc : c ≠ 0)
    (t : Matrix κ ι K) (A : M.Sub ι) : A.map (c • t) = A.map t := by
  have key : ∀ (d : K) (t' : Matrix κ ι K), A.map (d • t') ≤ A.map t' := by
    intro d t'
    rw [matroid_structure_entropy_decomposition_determinant_4.Sub.le_iff_forall_b_le]
    intro y hy
    obtain ⟨x, hx, rfl⟩ := matroid_structure_entropy_decomposition_determinant_4.Sub.mem_map_iff_exists.1 hy
    refine matroid_structure_entropy_decomposition_determinant_4.Sub.mem_map_iff_exists.2 ⟨d • x, A.1.smul_mem d hx, ?_⟩
    rw [matrix_vec_mul_smul, map_smul]
  refine le_antisymm (key c t) ?_
  calc A.map t = A.map (c⁻¹ • c • t) := by rw [inv_smul_smul₀ hc]
    _ ≤ A.map (c • t) := key _ _

theorem injective_matrix_comodule_bot {M : finite_strict_complete_distance.{0} K} {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] {T : Matrix κ ι K} (hT : ∀ c, Matrix.mulVec T c = 0 → c = 0) : matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 T (⊥ : M.Sub κ) = ⊥ := by
  have existence_of_differentiable_determinant_function : LinearMap.ker (Matrix.toLin' T) = ⊥ :=
    LinearMap.ker_eq_bot'.2 fun c hc => hT c (by simpa [Matrix.toLin'_apply] using hc)
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective (Matrix.toLin' T) existence_of_differentiable_determinant_function
  have hL : LinearMap.toMatrix' g * T = 1 := by
    have h := congrArg LinearMap.toMatrix' hg
    rwa [LinearMap.toMatrix'_comp, LinearMap.toMatrix'_toLin', LinearMap.toMatrix'_id] at h
  apply matroid_structure_entropy_decomposition_determinant_4.Sub.ext
  intro x
  simp only [matroid_structure_entropy_decomposition_determinant_4.Sub.mem_preimage_iff_x, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_bot_coe, Submodule.mem_bot]
  constructor
  · intro hx
    have h := congrArg (base_tag_true M.W (LinearMap.toMatrix' g)) hx
    rwa [← tensor_action_mul, hL, matrix_vec_mul_one, map_zero] at h
  · rintro rfl
    exact map_zero _

end Helpers

section Subst

variable {K : Type} [Field K] {F G : K[X]}

theorem natDegree_pow_product_bound (n i : ℕ) :
    (G ^ i * F ^ (n - 1 - i)).natDegree ≤ i * max_nat_degree F G + (n - 1 - i) * max_nat_degree F G :=
  natDegree_mul_le.trans (add_le_add (natDegree_pow_le_of_le _ (le_max_right _ _))
    (natDegree_pow_le_of_le _ (le_max_left _ _)))

theorem natDegree_pow_product_simplified {n i : ℕ} (hi : i < n) :
    (G ^ i * F ^ (n - 1 - i)).natDegree ≤ max_nat_degree F G * (n - 1) := by
  refine (natDegree_pow_product_bound n i).trans (le_of_eq ?_)
  rw [← add_mul, Nat.add_sub_cancel' (by omega), mul_comm]

theorem coprime_evals_nonzero (hFG : IsCoprime F G) (a : K) : (F.eval a, G.eval a) ≠ 0 := by
  obtain ⟨p, q, hpq⟩ := hFG
  intro h
  have h1 : F.eval a = 0 := congrArg Prod.fst h
  have h2 : G.eval a = 0 := congrArg Prod.snd h
  have := congrArg (eval a) hpq
  simp [eval_add, eval_mul, h1, h2] at this

theorem leading_coeff_pair_nonzero_coprime_polynomial_existence (hδ : 1 ≤ max_nat_degree F G) : (F.coeff (max_nat_degree F G), G.coeff (max_nat_degree F G)) ≠ 0 := by
  intro h
  have h1 : F.coeff (max_nat_degree F G) = 0 := congrArg Prod.fst h
  have h2 : G.coeff (max_nat_degree F G) = 0 := congrArg Prod.snd h
  rcases le_total G.natDegree F.natDegree with hle | hle
  · have hd : max_nat_degree F G = F.natDegree := max_eq_left hle
    have hF : F ≠ 0 := by rintro rfl; simp [hd] at hδ
    rw [hd] at h1
    exact leadingCoeff_ne_zero.2 hF h1
  · have hd : max_nat_degree F G = G.natDegree := max_eq_right hle
    have hG : G ≠ 0 := by rintro rfl; simp [hd] at hδ
    rw [hd] at h2
    exact leadingCoeff_ne_zero.2 hG h2

theorem coprime_resultant_factorization (hFG : IsCoprime F G) (hδ : 1 ≤ max_nat_degree F G) (s : OnePoint K) {n e : ℕ} {u : K[X]}
    (hu : u.natDegree + (max_nat_degree F G * (n - 1) + 1) ≤ e) :
    ∃ c : K, (s.elim (u.coeff (e - (max_nat_degree F G * (n - 1) + 1))) (fun a => u.eval a) ≠ 0 → c ≠ 0) ∧
      row_vector_from_pair (def_height_bounds_and_constructions_3 s) e * poly_coeff_matrix_matrix_step_filtration_foundations u (max_nat_degree F G * (n - 1) + 1) e * sylvester_matrix_def F G (max_nat_degree F G) n =
        c • row_vector_from_pair (def_height_bounds_and_constructions_3 (reduce_modulo_place F G s)) n := by
  have hS : sylvester_matrix_def F G (max_nat_degree F G) n =
      pi_indexed_submodule (fun i : Fin n => G ^ (i : ℕ) * F ^ (n - 1 - (i : ℕ))) (max_nat_degree F G * (n - 1) + 1) := rfl
  rw [Matrix.mul_assoc, hS, trunc_mul_coeff_compat u (fun i => Nat.lt_succ_of_le (natDegree_pow_product_simplified i.2)) e]
  have total_coeff_degree : ∀ i : Fin n, (u * (G ^ (i : ℕ) * F ^ (n - 1 - (i : ℕ)))).natDegree < e := fun i =>
    natDegree_mul_le.trans_lt (by have := natDegree_pow_product_simplified (F := F) (G := G) i.2; omega)
  induction s using OnePoint.rec with
  | infty =>
    obtain ⟨w, hw, existence_special_eigenvector⟩ := swap_pair_scalar_multiple (leading_coeff_pair_nonzero_coprime_polynomial_existence hδ)
    refine ⟨u.coeff (e - (max_nat_degree F G * (n - 1) + 1)) * w ^ (n - 1),
      fun h => mul_ne_zero (by simpa using h) (pow_ne_zero _ hw), ?_⟩
    have hlv : reduce_modulo_place F G OnePoint.infty = slope_to_one_point (F.coeff (max_nat_degree F G)) (G.coeff (max_nat_degree F G)) := rfl
    rw [hlv]
    ext ⟨⟩ i
    have height_bound_bilinear := congrArg (fun p => row_vector_from_pair p n () i) existence_special_eigenvector
    simp only [smul_linear_product_factorization_valuations, Matrix.smul_apply, smul_eq_mul] at height_bound_bilinear
    rw [dual_eval_coeff_identity _ total_coeff_degree, OnePoint.elim_infty, Matrix.smul_apply, smul_eq_mul]
    have hi : (i : ℕ) < n := i.2
    have hsum : (i : ℕ) * max_nat_degree F G + (n - 1 - i) * max_nat_degree F G = max_nat_degree F G * (n - 1) := by
      rw [← add_mul, Nat.add_sub_cancel' (by omega), mul_comm]
    have he1 : e - 1 = (e - (max_nat_degree F G * (n - 1) + 1)) + ((i : ℕ) * max_nat_degree F G + (n - 1 - i) * max_nat_degree F G) := by
      rw [hsum]
      omega
    have h_log_height_bound_8 : G.natDegree ≤ max_nat_degree F G := le_max_right _ _
    have h_exists_f_2 : F.natDegree ≤ max_nat_degree F G := le_max_left _ _
    rw [he1, coeff_mul_add_eq_of_natDegree_le (by omega) (natDegree_pow_product_bound n i),
      coeff_mul_add_eq_of_natDegree_le (natDegree_pow_le_of_le _ h_log_height_bound_8) (natDegree_pow_le_of_le _ h_exists_f_2),
      coeff_pow_of_natDegree_le h_log_height_bound_8, coeff_pow_of_natDegree_le h_exists_f_2]
    have h_off_diag_zero : G.coeff (max_nat_degree F G) ^ (i : ℕ) * F.coeff (max_nat_degree F G) ^ (n - 1 - (i : ℕ)) =
        w ^ (n - 1) * row_vector_from_pair (def_height_bounds_and_constructions_3 (slope_to_one_point (F.coeff (max_nat_degree F G)) (G.coeff (max_nat_degree F G)))) n () i := height_bound_bilinear
    rw [h_off_diag_zero]
    ring
  | coe a =>
    obtain ⟨w, hw, existence_special_eigenvector⟩ := swap_pair_scalar_multiple (coprime_evals_nonzero hFG a)
    refine ⟨u.eval a * w ^ (n - 1), fun h => mul_ne_zero (by simpa using h) (pow_ne_zero _ hw), ?_⟩
    have hlv : reduce_modulo_place F G (a : OnePoint K) = slope_to_one_point (F.eval a) (G.eval a) := rfl
    rw [hlv]
    ext ⟨⟩ i
    have height_bound_bilinear := congrArg (fun p => row_vector_from_pair p n () i) existence_special_eigenvector
    simp only [smul_linear_product_factorization_valuations, Matrix.smul_apply, smul_eq_mul] at height_bound_bilinear
    rw [dual_eval_coeff_identity _ total_coeff_degree, OnePoint.elim_some, Matrix.smul_apply, smul_eq_mul]
    have h_off_diag_zero : G.eval a ^ (i : ℕ) * F.eval a ^ (n - 1 - (i : ℕ)) =
        w ^ (n - 1) * row_vector_from_pair (def_height_bounds_and_constructions_3 (slope_to_one_point (F.eval a) (G.eval a))) n () i := height_bound_bilinear
    rw [eval_mul, eval_mul, eval_pow, eval_pow, h_off_diag_zero]
    ring

end Subst

section Family

variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} {F G : K[X]}

theorem basis_map_inequality (hFG : IsCoprime F G) (hδ : 1 ≤ max_nat_degree F G) (𝔟 : integral_element_structure M) (s : OnePoint K)
    (e : ℕ) : (sup_module_map_def F G (max_nat_degree F G) 𝔟.b e).map (row_vector_from_pair (def_height_bounds_and_constructions_3 s) e) ≤ 𝔟.support_pair (def_height_bounds_and_constructions_3 (reduce_modulo_place F G s)) := by
  unfold sup_module_map_def
  rw [finite_strict_complete_distance.map_sup_commutes]
  refine iSup_le fun n => ?_
  rw [finite_strict_complete_distance.map_sup_commutes]
  refine iSup_le fun u => ?_
  rw [finite_strict_complete_distance.map_sup_commutes]
  refine iSup_le fun hu => ?_
  obtain ⟨c, -, hc⟩ := coprime_resultant_factorization hFG hδ s hu
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp, hc]
  by_cases hc0 : c = 0
  · rw [hc0, zero_smul, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_zero_eq_bot]
    exact bot_le
  · rw [submodule_map_smul_eq_map hc0]
    exact le_iSup (fun m => (𝔟.b m).map (row_vector_from_pair (def_height_bounds_and_constructions_3 (reduce_modulo_place F G s)) m)) n

theorem basis_map_reverse_inequality (hFG : IsCoprime F G) (hδ : 1 ≤ max_nat_degree F G) (𝔟 : integral_element_structure M) (s : OnePoint K)
    (n : ℕ) : (𝔟.b n).map (row_vector_from_pair (def_height_bounds_and_constructions_3 (reduce_modulo_place F G s)) n) ≤
      (sup_module_map_def F G (max_nat_degree F G) 𝔟.b (max_nat_degree F G * (n - 1) + 1)).map
        (row_vector_from_pair (def_height_bounds_and_constructions_3 s) (max_nat_degree F G * (n - 1) + 1)) := by
  have hu : (1 : K[X]).natDegree + (max_nat_degree F G * (n - 1) + 1) ≤ max_nat_degree F G * (n - 1) + 1 := by simp
  obtain ⟨c, hc0, hc⟩ := coprime_resultant_factorization hFG hδ s hu
  have h_c0_ne_zero : c ≠ 0 := hc0 (by induction s using OnePoint.rec <;> simp)
  have hmem : ((𝔟.b n).map (sylvester_matrix_def F G (max_nat_degree F G) n)).map (poly_coeff_matrix_matrix_step_filtration_foundations 1 (max_nat_degree F G * (n - 1) + 1)
      (max_nat_degree F G * (n - 1) + 1)) ≤ sup_module_map_def F G (max_nat_degree F G) 𝔟.b (max_nat_degree F G * (n - 1) + 1) :=
    le_iSup_of_le n (le_iSup_of_le (1 : K[X]) (le_iSup_of_le hu le_rfl))
  refine le_trans ?_ (matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_mono _ hmem)
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp, hc, submodule_map_smul_eq_map h_c0_ne_zero]

theorem matrix_vector_injectivity_coprime_polynomial_existence (hFG : IsCoprime F G) (hδ : 1 ≤ max_nat_degree F G) {n e : ℕ} (he : max_nat_degree F G * n ≤ e)
    (c : Fin n × Fin (max_nat_degree F G) → K)
    (hc : Matrix.mulVec (pi_indexed_submodule (fun p : Fin n × Fin (max_nat_degree F G) =>
      X ^ (p.2 : ℕ) * (G ^ (p.1 : ℕ) * F ^ (n - 1 - (p.1 : ℕ)))) e) c = 0) : c = 0 := by
  have total_coeff_degree : ∀ p : Fin n × Fin (max_nat_degree F G),
      (X ^ (p.2 : ℕ) * (G ^ (p.1 : ℕ) * F ^ (n - 1 - (p.1 : ℕ)))).natDegree < e := by
    intro p
    refine natDegree_mul_le.trans_lt ?_
    rw [natDegree_X_pow]
    have h1 := natDegree_pow_product_simplified (F := F) (G := G) p.1.2
    have h2 : max_nat_degree F G * (n - 1) + max_nat_degree F G = max_nat_degree F G * n := by
      rw [← Nat.mul_succ]
      congr 1
      have := p.1.2
      omega
    have := p.2.2
    omega
  have coefficients_realizable_as_mvpolynomials : ∑ r : Fin (max_nat_degree F G), X ^ (r : ℕ) *
      ∑ i : Fin n, C (c (i, r)) * G ^ (i : ℕ) * F ^ (n - 1 - (i : ℕ)) = 0 := by
    ext k
    rw [coeff_zero]
    have hcoeff : (∑ r : Fin (max_nat_degree F G), X ^ (r : ℕ) *
        ∑ i : Fin n, C (c (i, r)) * G ^ (i : ℕ) * F ^ (n - 1 - (i : ℕ))).coeff k =
        ∑ p : Fin n × Fin (max_nat_degree F G),
          (X ^ (p.2 : ℕ) * (G ^ (p.1 : ℕ) * F ^ (n - 1 - (p.1 : ℕ)))).coeff k * c p := by
      rw [Fintype.sum_prod_type, Finset.sum_comm, finsetSum_coeff]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.mul_sum, finsetSum_coeff]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [show X ^ (r : ℕ) * (C (c (i, r)) * G ^ (i : ℕ) * F ^ (n - 1 - (i : ℕ))) =
        C (c (i, r)) * (X ^ (r : ℕ) * (G ^ (i : ℕ) * F ^ (n - 1 - (i : ℕ)))) by ring, coeff_C_mul, mul_comm]
    rw [hcoeff]
    by_cases hk : k < e
    · have := congrFun hc ⟨k, hk⟩
      simpa [Matrix.mulVec, dotProduct, pi_indexed_submodule] using this
    · refine Finset.sum_eq_zero fun p _ => ?_
      rw [coeff_eq_zero_of_natDegree_lt (by have := total_coeff_degree p; omega), zero_mul]
  have h := coprime_finite_linear_independence hFG hδ (fun r i => c (i, r)) coefficients_realizable_as_mvpolynomials
  funext p
  exact congrFun (congrFun h p.2) p.1

theorem basis_growth_bound (hFG : IsCoprime F G) (hδ : 1 ≤ max_nat_degree F G) (b : approximation_data_field_sieve_construction M) {n e : ℕ}
    (he : max_nat_degree F G * n ≤ e) : (max_nat_degree F G : ℝ) * finite_strict_complete_distance.is_pow_of_succ (b n) ≤ finite_strict_complete_distance.is_pow_of_succ (sup_module_map_def F G (max_nat_degree F G) b e) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [size_zero_submodule_is_zero, mul_zero]
    exact ENNReal.toReal_nonneg
  set T := pi_indexed_submodule (fun p : Fin n × Fin (max_nat_degree F G) =>
    X ^ (p.2 : ℕ) * (G ^ (p.1 : ℕ) * F ^ (n - 1 - (p.1 : ℕ)))) e with hT
  have hcol : ∀ r : Fin (max_nat_degree F G), poly_coeff_matrix_matrix_step_filtration_foundations (X ^ (r : ℕ)) (max_nat_degree F G * (n - 1) + 1) e * sylvester_matrix_def F G (max_nat_degree F G) n =
      pi_indexed_submodule (fun i : Fin n => X ^ (r : ℕ) * (G ^ (i : ℕ) * F ^ (n - 1 - (i : ℕ)))) e := fun r =>
    trunc_mul_coeff_compat _ (fun i => Nat.lt_succ_of_le (natDegree_pow_product_simplified i.2)) e
  have hle : (matroid_structure_entropy_decomposition_determinant_4.Sub.iInf_mem_x fun _ : Fin (max_nat_degree F G) => b n).map T ≤ sup_module_map_def F G (max_nat_degree F G) b e := by
    rw [matroid_structure_entropy_decomposition_determinant_4.Sub.le_iff_forall_b_le]
    intro y hy
    obtain ⟨x, hx, rfl⟩ := matroid_structure_entropy_decomposition_determinant_4.Sub.mem_map_iff_exists.1 hy
    have hx' := matroid_structure_entropy_decomposition_determinant_4.Sub.mem_sub_iSup.1 hx
    have hsplit : base_tag_true M.W T x = ∑ r : Fin (max_nat_degree F G),
        base_tag_true M.W (poly_coeff_matrix_matrix_step_filtration_foundations (X ^ (r : ℕ)) (max_nat_degree F G * (n - 1) + 1) e * sylvester_matrix_def F G (max_nat_degree F G) n)
          (fun i => x (i, r)) := by
      simp_rw [hcol]
      funext k
      simp only [hT, mulVec_apply_x, Finset.sum_apply, pi_indexed_submodule, Fintype.sum_prod_type]
      exact Finset.sum_comm
    rw [hsplit]
    refine Submodule.sum_mem _ fun r _ => ?_
    have total_coeff_degree : (X ^ (r : ℕ) : K[X]).natDegree + (max_nat_degree F G * (n - 1) + 1) ≤ e := by
      rw [natDegree_X_pow]
      have h2 : max_nat_degree F G * (n - 1) + max_nat_degree F G = max_nat_degree F G * n := by
        rw [← Nat.mul_succ]
        congr 1
        omega
      have := r.2
      omega
    have hsub : ((b n).map (sylvester_matrix_def F G (max_nat_degree F G) n)).map (poly_coeff_matrix_matrix_step_filtration_foundations (X ^ (r : ℕ)) (max_nat_degree F G * (n - 1) + 1) e) ≤
        sup_module_map_def F G (max_nat_degree F G) b e :=
      le_iSup_of_le n (le_iSup_of_le (X ^ (r : ℕ)) (le_iSup_of_le total_coeff_degree le_rfl))
    refine matroid_structure_entropy_decomposition_determinant_4.Sub.le_iff_forall_b_le.1 hsub ?_
    rw [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp]
    exact matroid_structure_entropy_decomposition_determinant_4.Sub.mem_map_iff_exists.2 ⟨_, hx' r, rfl⟩
  have existence_of_differentiable_determinant_function : matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 T (⊥ : M.Sub (Fin e)) = ⊥ :=
    injective_matrix_comodule_bot fun c hc => matrix_vector_injectivity_coprime_polynomial_existence hFG hδ he c hc
  have hlg := finite_strict_complete_distance.rank_map_decomposition T (matroid_structure_entropy_decomposition_determinant_4.Sub.iInf_mem_x fun _ : Fin (max_nat_degree F G) => b n)
  rw [existence_of_differentiable_determinant_function, inf_bot_eq, finite_strict_complete_distance.rank_bot_zero, add_zero, finite_strict_complete_distance.rank_of_pi_sub_eq_sum_rank] at hlg
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hlg
  rw [hlg]
  exact finite_strict_complete_distance.val_strictMono_x.monotone hle

end Family

section Main

variable {K : Type} [Field K] [Infinite K] {M : finite_strict_complete_distance.{0} K} {F G : K[X]} {𝔟 : integral_element_structure M}

theorem transformed_basis_properties (hFG : IsCoprime F G) (hδ : 1 ≤ max_nat_degree F G) (h_basis_le : 𝔟.bdd_above_condition) :
    (generated_module_def F G (max_nat_degree F G) 𝔟).bdd_above_condition ∧ (generated_module_def F G (max_nat_degree F G) 𝔟).rank_in_subset = 𝔟.rank_in_subset ∧
      ∀ e, sup_module_map_def F G (max_nat_degree F G) 𝔟.b e ≤ (generated_module_def F G (max_nat_degree F G) 𝔟).b e := by
  have rank_in_subset_nonneg : 0 ≤ 𝔟.rank_in_subset := by
    rw [← 𝔟.norm_of_eq_step_size (one_point_coord_nonzero (OnePoint.infty : OnePoint K))]
    exact ENNReal.toReal_nonneg
  have main_theorem_assembly_3 : ∀ n : ℕ, (n : ℝ) * 𝔟.rank_in_subset - finite_strict_complete_distance.is_pow_of_succ (𝔟.b n) ≤ 𝔟.sup_value := fun n => le_ciSup h_basis_le n
  have h_delta_nonneg_3 : (0 : ℝ) ≤ max_nat_degree F G := Nat.cast_nonneg _
  obtain ⟨h1, h2, -, h4, -⟩ := integral_element_structure.gen_properties_filtration_winding_number_lattice (sup_module_map_well_defined F G (max_nat_degree F G) 𝔟.b) 𝔟.rank_in_subset
    (max_nat_degree F G * (𝔟.sup_value + 𝔟.rank_in_subset))
    (fun s e => (finite_strict_complete_distance.val_strictMono_x.monotone (basis_map_inequality hFG hδ 𝔟 s e)).trans
      (𝔟.norm_of_eq_step_size (one_point_coord_nonzero _)).le)
    (fun e => by
      have hq := basis_growth_bound hFG hδ 𝔟.b (Nat.mul_div_le e (max_nat_degree F G))
      have hd := main_theorem_assembly_3 (e / max_nat_degree F G)
      have hlt : (e : ℝ) < max_nat_degree F G * ((e / max_nat_degree F G : ℕ) + 1 : ℝ) := by
        exact_mod_cast Nat.lt_mul_div_succ e (by omega)
      nlinarith [mul_le_mul_of_nonneg_left hd h_delta_nonneg_3, mul_le_mul_of_nonneg_right hlt.le rank_in_subset_nonneg])
  exact ⟨h1, h2, h4⟩

theorem transformed_basis_property (hFG : IsCoprime F G) (hδ : 1 ≤ max_nat_degree F G) (h_basis_le : 𝔟.bdd_above_condition) :
    (generated_module_def F G (max_nat_degree F G) 𝔟).bdd_above_condition :=
  (transformed_basis_properties hFG hδ h_basis_le).1

theorem transformed_basis_param_preserved (hFG : IsCoprime F G) (hδ : 1 ≤ max_nat_degree F G) (h_basis_le : 𝔟.bdd_above_condition) :
    (generated_module_def F G (max_nat_degree F G) 𝔟).rank_in_subset = 𝔟.rank_in_subset :=
  (transformed_basis_properties hFG hδ h_basis_le).2.1

theorem transformed_basis_valuation_equality (hFG : IsCoprime F G) (hδ : 1 ≤ max_nat_degree F G) (h_basis_le : 𝔟.bdd_above_condition) (s : OnePoint K) :
    (generated_module_def F G (max_nat_degree F G) 𝔟).support_pair (def_height_bounds_and_constructions_3 s) = 𝔟.support_pair (def_height_bounds_and_constructions_3 (reduce_modulo_place F G s)) := by
  obtain ⟨-, hrk, hle⟩ := transformed_basis_properties hFG hδ h_basis_le
  have independent_on_Z : 𝔟.support_pair (def_height_bounds_and_constructions_3 (reduce_modulo_place F G s)) ≤ (generated_module_def F G (max_nat_degree F G) 𝔟).support_pair (def_height_bounds_and_constructions_3 s) := by
    refine iSup_le fun n => (basis_map_reverse_inequality hFG hδ 𝔟 s n).trans
      ((matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_mono _ (hle _)).trans ?_)
    exact le_iSup (fun e => ((generated_module_def F G (max_nat_degree F G) 𝔟).b e).map (row_vector_from_pair (def_height_bounds_and_constructions_3 s) e)) _
  have heq : finite_strict_complete_distance.is_pow_of_succ ((generated_module_def F G (max_nat_degree F G) 𝔟).support_pair (def_height_bounds_and_constructions_3 s)) = finite_strict_complete_distance.is_pow_of_succ (𝔟.support_pair (def_height_bounds_and_constructions_3 (reduce_modulo_place F G s))) := by
    rw [integral_element_structure.norm_of_eq_step_size _ (one_point_coord_nonzero _), integral_element_structure.norm_of_eq_step_size _ (one_point_coord_nonzero _), hrk]
  by_contra kernel_nonzero_2
  exact (finite_strict_complete_distance.val_strictMono_x (lt_of_le_of_ne independent_on_Z (Ne.symm kernel_nonzero_2))).ne heq.symm

theorem transformed_basis_size_bound (hFG : IsCoprime F G) (hδ : 1 ≤ max_nat_degree F G) (h_basis_le : 𝔟.bdd_above_condition) :
    (generated_module_def F G (max_nat_degree F G) 𝔟).sup_value ≤ max_nat_degree F G * 𝔟.sup_value := by
  obtain ⟨-, hrk, hle⟩ := transformed_basis_properties hFG hδ h_basis_le
  have h_delta_nonneg_3 : (0 : ℝ) ≤ max_nat_degree F G := Nat.cast_nonneg _
  refine ciSup_le fun e => ?_
  refine ((generated_module_def F G (max_nat_degree F G) 𝔟).monotone_e_step_size_minus_norm_b (Nat.le_mul_of_pos_left e hδ)).trans ?_
  have h1 : finite_strict_complete_distance.is_pow_of_succ (sup_module_map_def F G (max_nat_degree F G) 𝔟.b (max_nat_degree F G * e)) ≤
      finite_strict_complete_distance.is_pow_of_succ ((generated_module_def F G (max_nat_degree F G) 𝔟).b (max_nat_degree F G * e)) := finite_strict_complete_distance.val_strictMono_x.monotone (hle _)
  have h2 := basis_growth_bound hFG hδ 𝔟.b (le_refl (max_nat_degree F G * e))
  have h3 : (e : ℝ) * 𝔟.rank_in_subset - finite_strict_complete_distance.is_pow_of_succ (𝔟.b e) ≤ 𝔟.sup_value := le_ciSup h_basis_le e
  have h4 := mul_le_mul_of_nonneg_left h3 h_delta_nonneg_3
  simp only [hrk, Nat.cast_mul]
  nlinarith

end Main

end spectral_character_approximation.coprime_polynomial_existence
