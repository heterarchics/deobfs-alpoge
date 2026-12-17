import Proofs.number_field_height_norm
import Proofs.block_matrix_construction
import Proofs.house_measure_properties

noncomputable section

namespace multivariate_polynomial_homogeneous.heights_valuations_kahler

open NumberField Polynomial Module entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_2)

section
variable {F : Type} [Field F] [NumberField F]

def bounded_house_root_height_bound_homogenization_2 (P : (𝓞 F)[X][X]) (B : ℝ) : Prop := ∀ e : ℕ × ℕ, house ((coeff_pair_root_height_bounds_3 P e : 𝓞 F) : F)
    ≤ B

private theorem bounded_house_root_height_bound_homogenization_2.nonneg_s {P : (𝓞 F)[X][X]} {B : ℝ} (h : bounded_house_root_height_bound_homogenization_2 P B) :
    0 ≤ B :=
  (house_nonneg_root_height_bounds_3_3 _).trans (h (0, 0))

private theorem house_mul_nat_le {c : 𝓞 F} {B : ℝ} (n : ℕ) (h : house (c : F) ≤ B) :
    house ((c * n : 𝓞 F) : F) ≤ n * B := by
  refine (house_mul_le_house_height_properties _ _).trans ?_
  rw [show ((n : 𝓞 F) : F) = n by simp, house_nat_cast_eq, mul_comm]
  gcongr

private theorem house_sum_antidiagonal_le {i A : ℕ} {B : ℝ} (hB : 0 ≤ B) (f : ℕ × ℕ → 𝓞 F)
    (h0 : ∀ x ∈ Finset.HasAntidiagonal.antidiagonal i, A < x.1 → f x = 0)
    (hf : ∀ x ∈ Finset.HasAntidiagonal.antidiagonal i, house ((f x : 𝓞 F) : F) ≤ B) :
    house ((∑ x ∈ Finset.HasAntidiagonal.antidiagonal i, f x : 𝓞 F) : F) ≤ (A + 1) * B := by
  rw [← Finset.sum_filter_of_ne (p := fun x => x.1 ≤ A) fun x hx h => not_lt.1 (mt (h0 x hx) h)]
  refine (house_finset_sum_le_card_mul _ _ fun x hx => hf x (Finset.mem_filter.1 hx).1).trans ?_
  gcongr
  have : ((Finset.HasAntidiagonal.antidiagonal i).filter fun x => x.1 ≤ A).card ≤
      (Finset.range (A + 1)).card :=
    Finset.card_le_card_of_injOn Prod.fst (fun x hx => by simp_all) fun x hx y hy h => by
      simp at hx hy
      exact Prod.ext h (by omega)
  exact_mod_cast this.trans (Finset.card_range _).le

theorem bounded_house_root_height_bound_homogenization_2.mono {P : (𝓞 F)[X][X]} {B B' : ℝ} (h : bounded_house_root_height_bound_homogenization_2 P B) (hB : B ≤ B') :
    bounded_house_root_height_bound_homogenization_2 P B' :=
  fun e => (h e).trans hB

theorem bounded_house_root_height_bound_homogenization_2.add {P Q : (𝓞 F)[X][X]} {B C : ℝ} (hP : bounded_house_root_height_bound_homogenization_2 P B) (hQ :
    bounded_house_root_height_bound_homogenization_2 Q C) :
    bounded_house_root_height_bound_homogenization_2 (P + Q) (B + C) := fun e => by
  rw [coeff_add_multivariate_polynomial_homogeneous]
  exact (house_add_le_house_height_properties _ _).trans (add_le_add (hP e) (hQ e))

theorem bounded_house_root_height_bound_homogenization_2.tag_negate {P : (𝓞 F)[X][X]} {B : ℝ} (hP : bounded_house_root_height_bound_homogenization_2 P B) : bounded_house_root_height_bound_homogenization_2
    (-P) B := fun e => by
  rw [coeff_neg_multivariate_polynomial_homogeneous, house_neg_eq_root_height_bounds_3_3]
  exact hP e

theorem bounded_house_root_height_bound_homogenization_2.sub_2 {P Q : (𝓞 F)[X][X]} {B C : ℝ} (hP : bounded_house_root_height_bound_homogenization_2 P B) (hQ :
    bounded_house_root_height_bound_homogenization_2 Q C) :
    bounded_house_root_height_bound_homogenization_2 (P - Q) (B + C) := by
  rw [sub_eq_add_neg]
  exact hP.add hQ.tag_negate

theorem bounded_house_root_height_bound_homogenization_2.mul {P Q : (𝓞 F)[X][X]} {A T : ℕ} {B C : ℝ} (height_product_bound_height_invariance_and_dependence : bivariate_degree_bound_multivariate_polynomial_homogeneous A T P) (hP :
    bounded_house_root_height_bound_homogenization_2 P B)
    (hQ : bounded_house_root_height_bound_homogenization_2 Q C) : bounded_house_root_height_bound_homogenization_2 (P * Q) ((A + 1) * (T + 1) * (B * C)) := by
  rintro ⟨i, j⟩
  have hBC := mul_nonneg hP.nonneg_s hQ.nonneg_s
  simp only [coeff_pair_root_height_bounds_3, coeff_mul, finsetSum_coeff]
  rw [mul_assoc]
  refine house_sum_antidiagonal_le (mul_nonneg (by positivity) hBC) _
    (fun x _ hx => by simp [coeff_eq_zero_of_natDegree_lt (height_product_bound_height_invariance_and_dependence.1.trans_lt hx)]) fun x _ => ?_
  refine house_sum_antidiagonal_le hBC _
    (fun y _ hy => by simp [coeff_eq_zero_of_natDegree_lt ((height_product_bound_height_invariance_and_dependence.2 x.1).trans_lt hy)]) fun y _ => ?_
  exact (house_mul_le_house_height_properties _ _).trans
    (mul_le_mul (hP (x.1, y.1)) (hQ (x.2, y.2)) (house_nonneg_root_height_bounds_3_3 _) hP.nonneg_s)

theorem bounded_house_root_height_bound_homogenization_2.derivative_preserves {P : (𝓞 F)[X][X]} {A T : ℕ} {B : ℝ} (height_product_bound_height_invariance_and_dependence : bivariate_degree_bound_multivariate_polynomial_homogeneous A T P) (hP
    : bounded_house_root_height_bound_homogenization_2 P B) :
    bounded_house_root_height_bound_homogenization_2 (Polynomial.derivative P) (A * B) := by
  rintro ⟨i, j⟩
  simp only [coeff_pair_root_height_bounds_3, coeff_derivative]
  rcases le_or_gt (i + 1) A with hi | hi
  · rw [← Nat.cast_succ, coeff_mul_natCast]
    exact (house_mul_nat_le _ (hP (i + 1, j))).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hi) hP.nonneg_s)
  · simp [coeff_eq_zero_of_natDegree_lt (height_product_bound_height_invariance_and_dependence.1.trans_lt hi), house_zero_eq_zero_multivariate_polynomial_homogeneous,
      mul_nonneg (Nat.cast_nonneg A) hP.nonneg_s]

theorem bounded_house_root_height_bound_homogenization_2.bidegree_preserved_under_coefficient_derivative {P : (𝓞 F)[X][X]} {A T : ℕ} {B : ℝ} (height_product_bound_height_invariance_and_dependence : bivariate_degree_bound_multivariate_polynomial_homogeneous A T P)
    (hP : bounded_house_root_height_bound_homogenization_2 P B) :
    bounded_house_root_height_bound_homogenization_2 (bidegree_preserved_under_coefficient_derivative P) (T * B) := by
  rintro ⟨i, j⟩
  simp only [coeff_pair_root_height_bounds_3, coeff_derivative_coeff_multivariate_polynomial_homogeneous, coeff_derivative]
  rcases le_or_gt (j + 1) T with hj | hj
  · rw [← Nat.cast_succ]
    exact (house_mul_nat_le _ (hP (i, j + 1))).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hP.nonneg_s)
  · simp [coeff_eq_zero_of_natDegree_lt ((height_product_bound_height_invariance_and_dependence.2 i).trans_lt hj), house_zero_eq_zero_multivariate_polynomial_homogeneous,
      mul_nonneg (Nat.cast_nonneg T) hP.nonneg_s]

private theorem monomial_pair_house_bound_at_one (e : ℕ × ℕ) :
    bounded_house_root_height_bound_homogenization_2 (monomial_pair_multivariate_polynomial_homogeneous e : (𝓞 F)[X][X]) 1 := fun f => by
  rw [coeff_monomial_pair]
  split_ifs <;> simp [house_one_eq_one_multivariate_polynomial_homogeneous, house_zero_eq_zero_multivariate_polynomial_homogeneous]

private theorem house_bound_from_coefficient_log_bound {a N : ℕ} {G : (MvPolynomial (Fin 2) (𝓞 F))[X]}
    {Λ : ℝ} (hG : monic_homogeneous_coeff_structure a N G)
    (hΛ : ∀ i m, Real.log (max 1 (house (((G.coeff i).coeff m : 𝓞 F) : F))) ≤ Λ) :
    bounded_house_root_height_bound_homogenization_2 (reindex_to_univariate G) (Real.exp Λ) := by
  classical
  rintro ⟨i, j⟩
  rw [reindex_coeff_formula, ← Finset.sum_filter]
  have hcard : ((G.coeff i).support.filter fun m => j = m 1).card ≤ 1 := by
    refine Finset.card_le_one.2 fun m hm m' hm' => ?_
    rw [Finset.mem_filter] at hm hm'
    have h := (support_degree_constraint_root_height_bound_homogenization hG hm.1).2
    have h' := (support_degree_constraint_root_height_bound_homogenization hG hm'.1).2
    ext k
    fin_cases k <;> simp <;> omega
  refine (house_finset_sum_le_card_mul _ _ fun m _ => log_max_one_le_exp_bound_multivariate_polynomial_homogeneous (hΛ i m)).trans ?_
  exact mul_le_of_le_one_left (Real.exp_pos _).le (by exact_mod_cast hcard)

end

private theorem algebraic_inequality_n_m_E {n m : ℝ} (hn : 0 ≤ n) (hm : 0 ≤ m) (E : ℝ) :
    4 * ((n + 1) * (m + 1)) ^ 2 * n ^ 2 * m * E ^ 2 ≤ 64 * (n + 1) ^ 6 * (m + 1) ^ 4 * E ^ 2 := by
  have hx : 1 ≤ n + 1 := by linarith
  have hy : 1 ≤ m + 1 := by linarith
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg E)
  calc 4 * ((n + 1) * (m + 1)) ^ 2 * n ^ 2 * m
      ≤ 4 * ((n + 1) * (m + 1)) ^ 2 * (n + 1) ^ 2 * (m + 1) := by gcongr <;> linarith
    _ = 4 * ((n + 1) ^ 4 * (m + 1) ^ 3) := by ring
    _ ≤ 64 * ((n + 1) ^ 6 * (m + 1) ^ 4) := by gcongr <;> norm_num
    _ = 64 * (n + 1) ^ 6 * (m + 1) ^ 4 := by ring

private theorem linear_bound_by_polynomial {n m c E : ℝ} (hn : 0 ≤ n) (hm : 0 ≤ m)
    (hc : c ≤ n + 1) (hE : 1 ≤ E) :
    (n + 1) * (m + 1) * (c * E) ≤ 64 * (n + 1) ^ 6 * (m + 1) ^ 4 * E ^ 2 := by
  have hx : 1 ≤ n + 1 := by linarith
  have hy : 1 ≤ m + 1 := by linarith
  calc (n + 1) * (m + 1) * (c * E) ≤ (n + 1) * (m + 1) * ((n + 1) * E) := by gcongr
    _ = 1 * ((n + 1) ^ 2 * (m + 1) ^ 1 * E ^ 1) := by ring
    _ ≤ 64 * ((n + 1) ^ 6 * (m + 1) ^ 4 * E ^ 2) := by gcongr <;> norm_num
    _ = 64 * (n + 1) ^ 6 * (m + 1) ^ 4 * E ^ 2 := by ring

section

def house_bound_coefficient_root_height_bounds_3 (a N : ℕ) : ℕ := 64 * (N + 1) ^ 6 * (a * N + 1) ^ 4

end

theorem main_height_bound_theorem_root_height_bound_homogenization_2 :
    ∀ (a N : ℕ) (F : Type) [Field F] [NumberField F] (index_type_b_index_type_construction : (MvPolynomial (Fin 2) (𝓞 F))[X]) (Λ : ℝ),
      0 ≤ Λ →
      monic_homogeneous_coeff_structure a N index_type_b_index_type_construction → (∀ i m, Real.log (max 1 (house (((index_type_b_index_type_construction.coeff i).coeff m : 𝓞 F) :
          F))) ≤ Λ) →
      (∀ i j, Real.log (max 1 (house ((block_matrix_construction_a a N (reindex_to_univariate index_type_b_index_type_construction) i j : 𝓞 F) : F)))
          ≤
        2 * Λ + Real.log (house_bound_coefficient_root_height_bounds_3 a N)) ∧
      (∀ i j, Real.log (max 1 (house ((block_matrix_construction_b a N (reindex_to_univariate index_type_b_index_type_construction) i j :
          𝓞
        F) : F))) ≤ 2 * Λ + Real.log (house_bound_coefficient_root_height_bounds_3 a N)) := by
  intro a N F _ _ index_type_b_index_type_construction Λ hΛ hG h_deg
  set E := Real.exp Λ
  set n : ℝ := (N : ℝ)
  set m : ℝ := ((a * N : ℕ) : ℝ)
  have hE : 1 ≤ E := Real.one_le_exp hΛ
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hm : 0 ≤ m := Nat.cast_nonneg _
  have hK : (house_bound_coefficient_root_height_bounds_3 a N : ℝ) = 64 * (n + 1) ^ 6 * (m + 1) ^ 4 := by
    simp [house_bound_coefficient_root_height_bounds_3, n, m]
  have nonvanishing_log_representation : ∀ x : 𝓞 F, house (x : F) ≤ house_bound_coefficient_root_height_bounds_3 a N * E ^ 2 →
      Real.log (max 1 (house (x : F))) ≤ 2 * Λ + Real.log (house_bound_coefficient_root_height_bounds_3 a N) := fun x hx => by
    have hK1 : (1 : ℝ) ≤ house_bound_coefficient_root_height_bounds_3 a N := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (by
      simp [house_bound_coefficient_root_height_bounds_3])
    refine log_max_one_house_le_exp (by positivity [Real.log_nonneg hK1]) ?_
    rwa [Real.exp_add, Real.exp_log (by positivity), mul_comm, show (2 : ℝ) * Λ = (2 : ℕ) * Λ by
      norm_num, Real.exp_nat_mul]
  have height_product_bound_height_invariance_and_dependence := reindex_is_bihomogeneous hG
  have h_min_spec := house_bound_from_coefficient_log_bound hG h_deg
  have hg := h_min_spec.derivative_preserves height_product_bound_height_invariance_and_dependence
  have ht := h_min_spec.bidegree_preserved_under_coefficient_derivative height_product_bound_height_invariance_and_dependence
  have predicate_closed := height_product_bound_height_invariance_and_dependence.derivative_preserves
  have h_partial_deriv_bound := height_product_bound_height_invariance_and_dependence.bidegree_preserved_under_coefficient_derivative
  have hk : ∀ k, bivariate_degree_bound_multivariate_polynomial_homogeneous N (a * N) (monomial_pair_multivariate_polynomial_homogeneous (fin_to_nat_pair (N - 1) (a * N) k) : (𝓞 F)[X][X]) :=
    fun k => (bidegree_le_single_monomial _).mono ((fin_to_nat_pair_bounded k).1.trans (Nat.sub_le _ _))
      (fin_to_nat_pair_bounded k).2
  have hu := fun k => monomial_pair_house_bound_at_one (F := F) (fin_to_nat_pair (N - 1) (a * N) k)
  have h_linear_map_2 : ∀ {P : (𝓞 F)[X][X]} {c : ℝ}, c ≤ n + 1 →
      bounded_house_root_height_bound_homogenization_2 P ((n + 1) * (m + 1) * (c * E)) →
      bounded_house_root_height_bound_homogenization_2 P (house_bound_coefficient_root_height_bounds_3 a N * E ^ 2) := fun hc hP =>
    hP.mono (hK ▸ linear_bound_by_polynomial hn hm hc hE)
  refine ⟨fun o c => nonvanishing_log_representation _ ?_, fun o c => nonvanishing_log_representation _ ?_⟩
  · induction c using Fin.addCases with
    | left c =>
      simp only [block_matrix_construction_a, Fin.addCases_left, iterated_wronskian_multivariate_polynomial_homogeneous, wronskian_like_multivariate_polynomial_homogeneous]
      have h_degree_bound_17 := (hg.mul predicate_closed ((hu c).bidegree_preserved_under_coefficient_derivative (hk c))).sub_2
        (ht.mul h_partial_deriv_bound ((hu c).derivative_preserves (hk c)))
      have h_delta_g_le := (hg.mul predicate_closed (hg.bidegree_preserved_under_coefficient_derivative predicate_closed)).sub_2 (ht.mul h_partial_deriv_bound (hg.derivative_preserves predicate_closed))
      refine ((hg.mul predicate_closed h_degree_bound_17).sub_2 ((hu c).mul (hk c) h_delta_g_le)).mono ?_ _
      rw [hK]
      exact (le_of_eq (by ring)).trans (algebraic_inequality_n_m_E hn hm E)
    | right c =>
      simp only [block_matrix_construction_a, Fin.addCases_right]
      exact h_linear_map_2 (c := 1) (by linarith)
        ((h_min_spec.mul height_product_bound_height_invariance_and_dependence (monomial_pair_house_bound_at_one _)).tag_negate.mono (le_of_eq (by ring))) _
  · induction c using Fin.addCases with
    | left c =>
      simp only [block_matrix_construction_b, Fin.addCases_left]
      exact h_linear_map_2 (c := 1) (by linarith) (((hu c).mul (hk c) h_min_spec).mono (le_of_eq (by ring))) _
    | right c =>
      simp only [block_matrix_construction_b, Fin.addCases_right]
      exact h_linear_map_2 (c := n) (by linarith) (((hu c).mul (hk c) hg).mono (le_of_eq (by ring))) _

end multivariate_polynomial_homogeneous.heights_valuations_kahler
