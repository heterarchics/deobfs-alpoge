module
public import Proofs.linear_factor_splits

@[expose] public section

open Filter hiding map comap map_mono comap_mono comap_comap map_map
open Topology Polynomial
open scoped BigOperators
noncomputable section
namespace entropy_decomposition_determinant
namespace matrix_step_filtration_foundations
namespace linear_product_factorization_valuations
open matroid_structure_entropy_decomposition_determinant_4.Sub finite_strict_complete_distance cocycle_rotation_degree_bounds
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K}

private theorem map_composition_bound {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] {s : Matrix μ κ K} {t : Matrix κ ι K}
    {u : Matrix μ ι K} {c : K} (hc : c ≠ 0) (h : s * t = c • u) (B : M.Sub ι) : B.map u ≤ (B.map t).map s := by
  rintro _ ⟨x, hx, rfl⟩
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp, h]
  have : base_tag_true M.W u x = c⁻¹ • base_tag_true M.W (c • u) x := by rw [matrix_vec_mul_smul, smul_smul, inv_mul_cancel₀ hc, one_smul]
  exact this ▸ Submodule.smul_mem _ _ ⟨x, hx, rfl⟩

theorem companion_annihilates (p : K × K) (α β : K) (e : ℕ) :
    row_vector_from_pair p (e + 1) * bidiagonal_matrix α β e = (α * p.1 + β * p.2) • row_vector_from_pair p e := by
  ext _ ⟨j, hj⟩
  obtain ⟨k, rfl⟩ : ∃ k, e = j + 1 + k := ⟨e - j - 1, by omega⟩
  simp only [companion_matrix_multiply_entry, row_vector_from_pair, Fin.val_succ, Fin.val_castSucc, Matrix.smul_apply, smul_eq_mul]
  rw [show j + 1 + k + 1 - 1 - (j + 1) = k by omega, show j + 1 + k + 1 - 1 - j = k + 1 by omega,
    show j + 1 + k - 1 - j = k by omega]
  ring

theorem smul_linear_product_factorization_valuations (c : K) (p : K × K) (e : ℕ) : row_vector_from_pair (c • p) e = c ^ (e - 1) • row_vector_from_pair p e := by
  ext _ ⟨i, hi⟩
  simp only [row_vector_from_pair, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_pow, Matrix.smul_apply]
  rw [← pow_sub_mul_pow c (show i ≤ e - 1 by omega)]
  ring

theorem kernel_trivial {α β : K} (h : (α, β) ≠ 0) (e : ℕ) : preimage_2 (bidiagonal_matrix α β e) (⊥ : M.Sub _) = ⊥ := by
  refine linear_poly_trunc_eq α β e ▸ companion_matrix_kernel_trivial (fun hq => h ?_) e 1 (one_point_poly_degree_le_one α β)
  exact Prod.ext (by simpa using congrArg (coeff · 1) hq) (by simpa using congrArg (coeff · 0) hq)

theorem swap_neg_nonzero {p : K × K} (hp : p ≠ 0) : (p.2, -p.1) ≠ 0 := by
  simpa [Prod.ext_iff, and_comm] using hp

theorem decomposition_linear_product_factorization_valuations {p : K × K} (hp : p ≠ 0) {e : ℕ} (A : M.Sub (Fin (e + 1))) :
    is_pow_of_succ A = is_pow_of_succ (M := M) (A.map (row_vector_from_pair p (e + 1))) + is_pow_of_succ (M := M) (A.preimage_2 (bidiagonal_matrix p.2 (-p.1) e)) := by
  have hL := rank_map_decomposition (bidiagonal_matrix p.2 (-p.1) e) (A.preimage_2 (bidiagonal_matrix p.2 (-p.1) e))
  rw [kernel_trivial (swap_neg_nonzero hp), inf_bot_eq, rank_bot_zero, add_zero, matroid_structure_entropy_decomposition_determinant_4.Sub.comap_map_of_le_pow, inf_comm,
    ← submodule_orthogonal_complement_eq_map hp] at hL
  rw [hL]
  exact rank_map_decomposition _ A

theorem submodule_map_truncation_le_shifted {p : K × K} {α β : K} (h : α * p.1 + β * p.2 ≠ 0) {e : ℕ} (A : M.Sub (Fin (e + 1))) :
    (A.preimage_2 (bidiagonal_matrix α β e)).map (row_vector_from_pair p e) ≤ A.map (row_vector_from_pair p (e + 1)) :=
  (map_composition_bound h (companion_annihilates p α β e) _).trans (sub_map_mono _ ((matroid_structure_entropy_decomposition_determinant_4.Sub.map_comap_galois_connection _).l_u_le A))

theorem evaluation_mono {a : approximation_data_field_sieve_construction M} (h : a.is_stable_under_polynomials) {p : K × K} (hp : p ≠ 0) : Monotone fun e => (a e).map (row_vector_from_pair p e) := by
  refine monotone_nat_of_le_succ fun e => ?_
  obtain ⟨α, β, hαβ⟩ : ∃ α β : K, α * p.1 + β * p.2 ≠ 0 := by
    by_contra! H
    exact hp (Prod.ext (by simpa using H 1 0) (by simpa using H 0 1))
  exact (map_composition_bound hαβ (companion_annihilates p α β e) _).trans (sub_map_mono _ (h α β e))

theorem distinct_points_cross_product_nonzero {s s' : OnePoint K} (h : s' ≠ s) : (def_height_bounds_and_constructions_3 s).2 * (def_height_bounds_and_constructions_3 s').1 + -(def_height_bounds_and_constructions_3 s).1 * (def_height_bounds_and_constructions_3 s').2 ≠ 0 := by
  induction s using OnePoint.rec <;> induction s' using OnePoint.rec <;> simp_all [def_height_bounds_and_constructions_3, ← sub_eq_add_neg, sub_eq_zero]

theorem eventually_nonzero_linear_form {α β : K} (h : (α, β) ≠ 0) :
    ∀ᶠ s : OnePoint K in cofinite, α * (def_height_bounds_and_constructions_3 s).1 + β * (def_height_bounds_and_constructions_3 s).2 ≠ 0 := by
  refine eventually_cofinite.2 (Set.Subsingleton.finite fun s hs s' hs' => by_contra fun kernel_nonzero_2 => h ?_)
  simp only [Set.mem_ofPred_eq, not_not] at hs hs'
  have hD := distinct_points_cross_product_nonzero kernel_nonzero_2
  refine Prod.ext ((mul_eq_zero.1 ?_).resolve_right hD) ((mul_eq_zero.1 ?_).resolve_right hD)
  · linear_combination (def_height_bounds_and_constructions_3 s').2 * hs - (def_height_bounds_and_constructions_3 s).2 * hs'
  · linear_combination (def_height_bounds_and_constructions_3 s).1 * hs' - (def_height_bounds_and_constructions_3 s').1 * hs

private theorem coeff_mul_linear_poly_identity {α β : K} {q : K[X]} {m : ℕ} (hq : poly_factorization_step_inductive q m) {e : ℕ} :
    poly_coeff_matrix_matrix_step_filtration_foundations ((C α * X + C β) * q) e (e + (m + 1)) = bidiagonal_matrix α β (e + m) * poly_coeff_matrix_matrix_step_filtration_foundations q e (e + m) := by
  rw [linear_poly_trunc_eq, trunc_mul_trunc_eq_trunc_product (e' := e + m) _ (by have := hq.splits_as_degree_bound; omega)]
  rfl

theorem poly_factorization_step_inductive.eventually_submodule_map_le_for_poly {q : K[X]} {m : ℕ} (h : poly_factorization_step_inductive q m) (e : ℕ) :
    ∀ᶠ s : OnePoint K in cofinite, ∀ A : M.Sub (Fin (e + m)),
      (A.preimage_2 (poly_coeff_matrix_matrix_step_filtration_foundations q e (e + m))).map (row_vector_from_pair (def_height_bounds_and_constructions_3 s) e) ≤ A.map (row_vector_from_pair (def_height_bounds_and_constructions_3 s) (e + m)) := by
  induction h generalizing e with
  | one => simp [trunc_one_diag_eq_one]
  | @cons α β h₀ q m hq ih =>
    refine ((ih e).and (eventually_nonzero_linear_form h₀)).mono fun s ⟨hs, hl⟩ A => ?_
    rw [coeff_mul_linear_poly_identity hq, ← sub_comap_compose]
    exact (hs _).trans (submodule_map_truncation_le_shifted hl A)

theorem exists_poly_decomposition_bound (T : Finset (OnePoint K)) : ∃ q, poly_factorization_step_inductive q T.card ∧ ∀ e e', e' = e + T.card →
    ∀ A : M.Sub (Fin e'), is_pow_of_succ A ≤ ∑ s ∈ T, is_pow_of_succ (M := M) (A.map (row_vector_from_pair (def_height_bounds_and_constructions_3 s) e')) +
      is_pow_of_succ (M := M) (A.preimage_2 (poly_coeff_matrix_matrix_step_filtration_foundations q e e')) := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨1, .one, fun e e' he A => by subst he; simp [trunc_one_diag_eq_one]⟩
  | @insert s T hs ih =>
    obtain ⟨q, hq, H⟩ := ih
    rw [Finset.card_insert_of_notMem hs]
    refine ⟨_, hq.cons (swap_neg_nonzero (one_point_coord_nonzero s)), fun e e' he A => ?_⟩
    subst he
    rw [Finset.sum_insert hs, decomposition_linear_product_factorization_valuations (one_point_coord_nonzero s) (e := e + T.card) A, add_assoc (G := ℝ)]
    refine add_le_add le_rfl ((H e _ rfl _).trans (add_le_add (Finset.sum_le_sum fun t ht => ?_) ?_))
    · exact val_strictMono_x.monotone (submodule_map_truncation_le_shifted (distinct_points_cross_product_nonzero (ne_of_mem_of_not_mem ht hs)) A)
    · rw [sub_comap_compose, ← coeff_mul_linear_poly_identity hq]

theorem size_zero_submodule_is_zero (A : M.Sub (Fin 0)) : is_pow_of_succ A = 0 :=
  le_antisymm ((val_strictMono_x.monotone le_top).trans (by simp [rank_top_formula])) ENNReal.toReal_nonneg

theorem size_le_sum_over_finset (T : Finset (OnePoint K)) (A : M.Sub (Fin T.card)) :
    is_pow_of_succ A ≤ ∑ s ∈ T, is_pow_of_succ (M := M) (A.map (row_vector_from_pair (def_height_bounds_and_constructions_3 s) T.card)) := by
  obtain ⟨q, -, H⟩ := exists_poly_decomposition_bound (M := M) T
  simpa [size_zero_submodule_is_zero] using H 0 _ (zero_add _).symm A

theorem size_le_card_times_rho [Infinite K] {e : ℕ} {A : M.Sub (Fin e)} {ρ : ℝ}
    (h : ∀ᶠ s : OnePoint K in cofinite, is_pow_of_succ (M := M) (A.map (row_vector_from_pair (def_height_bounds_and_constructions_3 s) e)) ≤ ρ) : is_pow_of_succ A ≤ e * ρ := by
  have hi : {s | is_pow_of_succ (M := M) (A.map (row_vector_from_pair (def_height_bounds_and_constructions_3 s) e)) ≤ ρ}.Infinite := by
    simpa [Set.compl_ofPred] using (eventually_cofinite.1 h).infinite_compl
  obtain ⟨T, hT, rfl⟩ := hi.exists_subset_card_eq e
  exact (size_le_sum_over_finset T A).trans ((Finset.sum_le_sum fun s hs => hT hs).trans (by simp))

theorem size_of_constructed_module_le_dim_rho [Infinite K] {a : approximation_data_field_sieve_construction M} (h : a.is_stable_under_polynomials) {ρ : ℝ}
    (homogeneous_form_eval_diophantine_approximation_main_2 : ∀ s e, is_pow_of_succ (M := M) ((a e).map (row_vector_from_pair (def_height_bounds_and_constructions_3 s) e)) ≤ ρ) (e : ℕ) : is_pow_of_succ (a.polynomial_closure_of_family e) ≤ e * ρ := by
  rw [ideal_col_rank_sup_formula]
  exact column_rank_sup_bound (directed_filtration_x h e) fun x => size_le_card_times_rho ((x.2.eventually_submodule_map_le_for_poly e).mono
    fun s hs => (val_strictMono_x.monotone (hs _)).trans (homogeneous_form_eval_diophantine_approximation_main_2 s _))

theorem summable_tendsto_zero {ι : Type} {f : ι → ℝ} {c : ℝ} (h₀ : ∀ i, 0 ≤ f i)
    (h : ∀ T : Finset ι, ∑ i ∈ T, f i ≤ c) : Tendsto f cofinite (𝓝 0) :=
  (summable_of_sum_le h₀ h).tendsto_cofinite_zero

theorem tendsto_sup_mapped_size_to_rho {a : approximation_data_field_sieve_construction M} (h : a.is_stable_under_polynomials) {ρ C : ℝ}
    (homogeneous_form_eval_diophantine_approximation_main_2 : ∀ s e, is_pow_of_succ (M := M) ((a e).map (row_vector_from_pair (def_height_bounds_and_constructions_3 s) e)) ≤ ρ) (hlg : ∀ e : ℕ, e * ρ - C ≤ is_pow_of_succ (a e)) :
    Tendsto (fun s => is_pow_of_succ (M := M) (⨆ e, (a e).map (row_vector_from_pair (def_height_bounds_and_constructions_3 s) e))) cofinite (𝓝 ρ) := by
  have hV s := column_rank_sup_bound (M := M) (evaluation_mono h (one_point_coord_nonzero s)).directed_le (homogeneous_form_eval_diophantine_approximation_main_2 s)
  have hT (T : Finset (OnePoint K)) : ∑ s ∈ T, (ρ - is_pow_of_succ (M := M) (⨆ e, (a e).map (row_vector_from_pair (def_height_bounds_and_constructions_3 s) e))) ≤ C := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    linarith [hlg T.card, (size_le_sum_over_finset T (a T.card)).trans (Finset.sum_le_sum fun s _ =>
      val_strictMono_x.monotone (le_iSup (fun e => (a e).map (row_vector_from_pair (def_height_bounds_and_constructions_3 s) e)) T.card))]
  simpa using (tendsto_const_nhds (x := ρ)).sub (summable_tendsto_zero (fun s => sub_nonneg.2 (hV s)) hT)

end linear_product_factorization_valuations
end matrix_step_filtration_foundations
end entropy_decomposition_determinant
