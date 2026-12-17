module

public import Proofs.linear_factor_decomposition

@[expose] public section

open Filter hiding map comap map_mono comap_mono comap_comap map_map
open Topology Polynomial
open scoped BigOperators
noncomputable section
namespace entropy_decomposition_determinant
namespace matrix_step_filtration_foundations
namespace linear_product_factorization_valuations
open matroid_structure_entropy_decomposition_determinant_2.Sub finite_strict_complete_distance cocycle_rotation_degree_bounds
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K}

theorem linear_recurrence_succ (p : K × K) (α β : K) (e : ℕ) :
    pair_to_monomial_matrix p (e + 1) * bidiagonal_matrix α β e = (α * p.1 + β * p.2) • pair_to_monomial_matrix p e := by
  ext u j
  have h₁ : e + 1 - 1 - (j + 1) = e - 1 - j := by omega
  have h₂ : e + 1 - 1 - j = e - 1 - j + 1 := by omega
  simp only [sylvester_matrix_column_product, pair_to_monomial_matrix, Fin.val_succ, Fin.val_castSucc, h₁, h₂, Matrix.smul_apply, smul_eq_mul]
  ring

theorem linear_recurrence_smul (c : K) (p : K × K) (e : ℕ) : pair_to_monomial_matrix (c • p) e = c ^ (e - 1) • pair_to_monomial_matrix p e := by
  ext u j
  have : c ^ (e - 1) = c ^ (j : ℕ) * c ^ (e - 1 - j) := by
    rw [← pow_add]
    congr 1
    omega
  simp only [pair_to_monomial_matrix, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Matrix.smul_apply, mul_pow, this]
  ring

theorem vanishing_of_twist {α β : K} (h : (α, β) ≠ 0) (e : ℕ) : reindex_T (bidiagonal_matrix α β e) (⊥ : M.Sub _) = ⊥ := by
  obtain ⟨s, hs⟩ := coprime_sylvester_invertible
    ((Semifield.isCoprime_iff (m := α) (n := β)).2 (by simpa [imp_iff_not_or] using h)) e
  exact sub_comap_bot_eq_bot hs

theorem linear_form_ne_zero {p : K × K} (hp : p ≠ 0) : (p.2, -p.1) ≠ 0 := fun h =>
  hp (Prod.ext (neg_eq_zero.1 (congrArg Prod.snd h)) (congrArg Prod.fst h))

theorem valuation_split_perpendicular {p : K × K} (hp : p ≠ 0) {e : ℕ} (A : M.Sub (Fin (e + 1))) :
    log_cubed_bound A = log_cubed_bound (M := M) (A.map (pair_to_monomial_matrix p (e + 1))) + log_cubed_bound (M := M) (A.reindex_T (bidiagonal_matrix p.2 (-p.1) e)) :=
  rank_decomposition_via_kernel_image (vanishing_of_twist (linear_form_ne_zero hp) e) (pair_kernel_is_line hp e) A

theorem twist_map_inequality {p : K × K} {α β : K} (h : α * p.1 + β * p.2 ≠ 0) {e : ℕ} (A : M.Sub (Fin (e + 1))) :
    (A.reindex_T (bidiagonal_matrix α β e)).map (pair_to_monomial_matrix p e) ≤ A.map (pair_to_monomial_matrix p (e + 1)) := by
  rw [← submodule_map_smul_matrix_eq h.isUnit, ← linear_recurrence_succ, ← matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_map]
  exact sub_map_mono _ (sub_comap_map_le_submodule_lattice_operations _ A)

theorem ev_mono {a : good_tuple_structure_truncated_gauge_approximation M} (h : a.is_stable_under_polynomials) {p : K × K} (hp : p ≠ 0) : Monotone fun e => (a e).map (pair_to_monomial_matrix p e) := by
  obtain ⟨α, β, hl⟩ : ∃ α β, α * p.1 + β * p.2 ≠ 0 := by
    by_cases h₁ : p.1 = 0
    · exact ⟨0, 1, by simpa using fun h₂ => hp (Prod.ext h₁ h₂)⟩
    · exact ⟨1, 0, by simpa⟩
  exact monotone_nat_of_le_succ fun e => (sub_map_mono _ (sub_map_le_iff_le_comap.1 (h α β e))).trans (twist_map_inequality hl _)

theorem distinct_points_determinant_nonzero_linear_product_factorization_valuations {s s' : OnePoint K} (h : s' ≠ s) : (embed_pair_at_index s).2 * (embed_pair_at_index s').1 + -(embed_pair_at_index s).1 * (embed_pair_at_index s').2 ≠ 0 := by
  induction s using OnePoint.rec <;> induction s' using OnePoint.rec
  · exact absurd rfl h
  · simp [embed_pair_at_index]
  · simp [embed_pair_at_index]
  · simpa [embed_pair_at_index, add_neg_eq_zero] using h

theorem eventually_nonvanishing {α β : K} (h : (α, β) ≠ 0) :
    ∀ᶠ s : OnePoint K in cofinite, α * (embed_pair_at_index s).1 + β * (embed_pair_at_index s).2 ≠ 0 := by
  obtain ⟨s₀, c, hc, e⟩ := nonzero_pair_is_scalar_of_one_point (p := (-β, α)) fun h' =>
    h (Prod.ext (congrArg Prod.snd h') (neg_eq_zero.1 (congrArg Prod.fst h')))
  have hα : α = c * (embed_pair_at_index s₀).2 := congrArg Prod.snd e
  have hβ : β = c * -(embed_pair_at_index s₀).1 := by rw [mul_neg, ← neg_eq_iff_eq_neg]; exact congrArg Prod.fst e
  filter_upwards [eventually_cofinite_ne s₀] with s hs
  rw [hα, hβ, mul_assoc, mul_assoc, ← mul_add]
  exact mul_ne_zero hc (distinct_points_determinant_nonzero_linear_product_factorization_valuations hs)

theorem poly_factorization_step_inductive.eventually_twist_map_bound {q : K[X]} {m : ℕ} (h : poly_factorization_step_inductive q m) (e : ℕ) :
    ∀ᶠ s : OnePoint K in cofinite, ∀ A : M.Sub (Fin (e + m)),
      (A.reindex_T (poly_shift_matrix q e (e + m))).map (pair_to_monomial_matrix (embed_pair_at_index s) e) ≤ A.map (pair_to_monomial_matrix (embed_pair_at_index s) (e + m)) := by
  induction h with
  | one => exact .of_forall fun s A => by rw [show poly_shift_matrix (1 : K[X]) e (e + 0) = 1 from trunc_matrix_one_diag e]; simp
  | @cons α β h₀ q m hq ih =>
    filter_upwards [ih, eventually_nonvanishing h₀] with s hs hl A
    rw [← trunc_matrix_mul_trunc_matrix _ (e' := e + m) (by have := hq.natDegree_le_of_isLinearProduct; omega), ← sub_comap_comap]
    refine (hs _).trans ?_
    have := twist_map_inequality hl (e := e + m) A
    rwa [binary_fn_equals_poly_fn] at this

theorem valuation_decomposition_finite_set (T : Finset (OnePoint K)) : ∃ q, poly_factorization_step_inductive q T.card ∧ ∀ e e', e' = e + T.card →
    ∀ A : M.Sub (Fin e'), log_cubed_bound A ≤ ∑ s ∈ T, log_cubed_bound (M := M) (A.map (pair_to_monomial_matrix (embed_pair_at_index s) e')) +
      log_cubed_bound (M := M) (A.reindex_T (poly_shift_matrix q e e')) := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨1, .one, by rintro e _ rfl A; simp [trunc_matrix_one_diag]⟩
  | insert s T hs ih =>
    obtain ⟨q, hq, ih⟩ := ih
    rw [Finset.card_insert_of_notMem hs]
    refine ⟨_, hq.cons (linear_form_ne_zero (pair_s_one_ne_zero s)), ?_⟩
    intro e e' he A
    obtain rfl : e' = e + T.card + 1 := he
    have h₁ := valuation_split_perpendicular (pair_s_one_ne_zero s) (e := e + T.card) A
    have h₂ := ih e _ rfl (reindex_T (bidiagonal_matrix (embed_pair_at_index s).2 (-(embed_pair_at_index s).1) (e + T.card)) A)
    have h₃ := Finset.sum_le_sum fun s' (hs' : s' ∈ T) =>
      rank_mono_x (twist_map_inequality (distinct_points_determinant_nonzero_linear_product_factorization_valuations (ne_of_mem_of_not_mem hs' hs)) (e := e + T.card) A)
    rw [sub_comap_comap, binary_fn_equals_poly_fn, trunc_matrix_mul_trunc_matrix _ (by have := hq.natDegree_le_of_isLinearProduct; omega), ← binary_fn_equals_poly_fn] at h₂
    rw [Finset.sum_insert hs]
    linarith

theorem valuation_empty_zero (A : M.Sub (Fin 0)) : log_cubed_bound A = 0 := by rw [submodule_eq_of_isEmpty A ⊥, val_bot_eq_zero_matroid_filtration_valuation]

theorem rank_sum_bound (T : Finset (OnePoint K)) (A : M.Sub (Fin T.card)) :
    log_cubed_bound A ≤ ∑ s ∈ T, log_cubed_bound (M := M) (A.map (pair_to_monomial_matrix (embed_pair_at_index s) T.card)) := by
  obtain ⟨q, -, h⟩ := valuation_decomposition_finite_set (M := M) T
  simpa only [valuation_empty_zero, add_zero] using h 0 _ (zero_add _).symm A

theorem valuation_linear_bound [Infinite K] {e : ℕ} {A : M.Sub (Fin e)} {ρ : ℝ}
    (h : ∀ᶠ s : OnePoint K in cofinite, log_cubed_bound (M := M) (A.map (pair_to_monomial_matrix (embed_pair_at_index s) e)) ≤ ρ) : log_cubed_bound A ≤ e * ρ := by
  have : Infinite (OnePoint K) := .of_injective _ OnePoint.coe_injective
  obtain ⟨T, hT, rfl⟩ := (Set.infinite_of_finite_compl h).exists_subset_card_eq e
  refine (rank_sum_bound T A).trans ?_
  simpa using Finset.sum_le_card_nsmul T _ ρ fun s hs => hT hs

theorem sequence_valuation_linear_bound [Infinite K] {a : good_tuple_structure_truncated_gauge_approximation M} (h : a.is_stable_under_polynomials) {ρ : ℝ}
    (homogeneous_form_eval_diophantine_approximation_main_2 : ∀ s e, log_cubed_bound (M := M) ((a e).map (pair_to_monomial_matrix (embed_pair_at_index s) e)) ≤ ρ) (e : ℕ) : log_cubed_bound (a.polynomial_closure_of_family e) ≤ e * ρ := by
  rw [sup_eq_iSup_linearProduct]
  refine rank_bound_of_directed_family (directed_linearProduct_submodules h e) fun x => valuation_linear_bound ?_
  filter_upwards [x.2.eventually_twist_map_bound (M := M) e] with s hs
  exact (rank_mono_x (hs _)).trans (homogeneous_form_eval_diophantine_approximation_main_2 s _)

theorem summable_tendsto_zero {ι : Type} {f : ι → ℝ} {c : ℝ} (h₀ : ∀ i, 0 ≤ f i)
    (h : ∀ T : Finset ι, ∑ i ∈ T, f i ≤ c) : Tendsto f cofinite (𝓝 0) :=
  (summable_of_sum_le h₀ h).tendsto_cofinite_zero

theorem sup_valuation_tendsto_rho {a : good_tuple_structure_truncated_gauge_approximation M} (h : a.is_stable_under_polynomials) {ρ C : ℝ}
    (homogeneous_form_eval_diophantine_approximation_main_2 : ∀ s e, log_cubed_bound (M := M) ((a e).map (pair_to_monomial_matrix (embed_pair_at_index s) e)) ≤ ρ) (hlg : ∀ e : ℕ, e * ρ - C ≤ log_cubed_bound (a e)) :
    Tendsto (fun s => log_cubed_bound (M := M) (⨆ e, (a e).map (pair_to_monomial_matrix (embed_pair_at_index s) e))) cofinite (𝓝 ρ) := by
  have := summable_tendsto_zero (f := fun s => ρ - log_cubed_bound (M := M) (⨆ e, (a e).map (pair_to_monomial_matrix (embed_pair_at_index s) e))) (c := C)
    (fun s => sub_nonneg.2 (rank_bound_of_directed_family (ev_mono h (pair_s_one_ne_zero s)).directed_le (homogeneous_form_eval_diophantine_approximation_main_2 s))) fun T => by
      have h₁ := (hlg _).trans (rank_sum_bound T (a _))
      have h₂ := Finset.sum_le_sum fun s (_ : s ∈ T) =>
        rank_mono_x (le_iSup (α := M.Sub Unit) (fun e => (a e).map (pair_to_monomial_matrix (embed_pair_at_index s) e)) T.card)
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      linarith
  simpa using this.const_sub ρ

end linear_product_factorization_valuations
end matrix_step_filtration_foundations
end entropy_decomposition_determinant
