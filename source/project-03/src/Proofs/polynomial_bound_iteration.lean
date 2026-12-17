module
public import Proofs.polynomial_height_bounds_4
public import Proofs.fast_growing_iterate_bounds

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.heights_valuations_kahler.polynomial_height_bounds_5
open NumberField Module Polynomial IntermediateField bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding diophantine_approximation_height_bounds valuation_height_bounds_3.matrix_filtration_data

section step_finite_decomposition
variable {F : Type} [Field F] [NumberField F]

def poly_bounded_by_iterate (G : ℕ → ℕ) (g k : ℕ) (H : ℝ) (p : F[X]) : Prop :=
  poly_bounded_polynomial_height_bounds_2 p (G^[k] g) (G^[k] g * (1 + H))

def poly_poly_bounded_by_iterate (G : ℕ → ℕ) (g k : ℕ) (H : ℝ) (A : F[X][X]) : Prop :=
  poly_poly_bounded A (G^[k] g) (G^[k] g) (G^[k] g * (1 + H))

variable {G : ℕ → ℕ} {g : ℕ} {H : ℝ}

theorem poly_bound_monotone_in_params (hH : 0 ≤ H) {p : F[X]} {D k X : ℕ} {c : ℝ} (h : poly_bounded_polynomial_height_bounds_2 p D c)
    (hD : D ≤ G^[k] g) (hX : X ≤ G^[k] g) (hc : c ≤ X * (1 + H)) : poly_bounded_by_iterate G g k H p :=
  poly_bounded_mono_polynomial_height_bounds_2 h hD (hc.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hX) (by linarith)))

theorem poly_poly_bound_monotone_in_params (hH : 0 ≤ H) {A : F[X][X]} {dyadic_divisibility approximation_admissibility k X : ℕ} {c : ℝ}
    (h : poly_poly_bounded A dyadic_divisibility approximation_admissibility c) (h_d_eq_eval : dyadic_divisibility ≤ G^[k] g) (h_diff_det_2 : approximation_admissibility ≤ G^[k] g) (hX : X ≤ G^[k] g)
    (hc : c ≤ X * (1 + H)) : poly_poly_bounded_by_iterate G g k H A :=
  ⟨h.1.trans h_d_eq_eval, fun i => poly_bound_monotone_in_params hH (h.2 i) h_diff_det_2 hX hc⟩

theorem poly_bound_monotone_in_k (hG : good_function_structure_probabilistic_independence_bounds G) (hH : 0 ≤ H) {p : F[X]} {k k' : ℕ}
    (h : poly_bounded_by_iterate G g k H p) (hk : k ≤ k') : poly_bounded_by_iterate G g k' H p :=
  poly_bound_monotone_in_params hH h (hG.up le_rfl hk) (hG.up le_rfl hk) le_rfl

theorem poly_poly_bound_monotone_in_k (hG : good_function_structure_probabilistic_independence_bounds G) (hH : 0 ≤ H) {A : F[X][X]} {k k' : ℕ}
    (h : poly_poly_bounded_by_iterate G g k H A) (hk : k ≤ k') : poly_poly_bounded_by_iterate G g k' H A :=
  poly_poly_bound_monotone_in_params hH h (hG.up le_rfl hk) (hG.up le_rfl hk) (hG.up le_rfl hk) le_rfl

theorem iterate_succ_exceeds (hG : good_function_structure_probabilistic_independence_bounds G) {k x : ℕ} (hx : x ≤ G^[k] g) : x + 1 ≤ G^[k + 1] g :=
  le_trans (by simp) (hG.iterate_grow_power_bound (i := k) (b := g) (x := x + 1) (y := 1) (by omega)
    (by omega))

theorem iterate_succ_exceeds_linear (hG : good_function_structure_probabilistic_independence_bounds G) {k x : ℕ} (hx : x ≤ G^[k] g) :
    2 * x + 4 ≤ G^[k + 1] g :=
  le_trans (by nlinarith) (hG.iterate_grow_power_bound (i := k) (b := g) (x := x + 2) (y := 2) (by omega)
    (by omega))

theorem poly_bound_sub_polynomial_height_bounds_2 (hG : good_function_structure_probabilistic_independence_bounds G) (hH : 0 ≤ H) {p q : F[X]} {k : ℕ}
    (hp : poly_bounded_by_iterate G g k H p) (hq : poly_bounded_by_iterate G g k H q) : poly_bounded_by_iterate G g (k + 1) H (p - q) := by
  refine poly_bound_monotone_in_params hH (poly_bounded_sub hp hq) (hG.up le_rfl (by omega))
    (iterate_succ_exceeds_linear hG le_rfl) ?_
  push_cast
  nlinarith

theorem poly_bound_mul_polynomial_height_bounds_2 (hG : good_function_structure_probabilistic_independence_bounds G) (hH : 0 ≤ H) {p q : F[X]} {k : ℕ}
    (hp : poly_bounded_by_iterate G g k H p) (hq : poly_bounded_by_iterate G g k H q) : poly_bounded_by_iterate G g (k + 2) H (p * q) := by
  have h1 := iterate_succ_exceeds_linear hG (g := g) (k := k) le_rfl
  have h2 := iterate_succ_exceeds hG (g := g) (k := k) le_rfl
  refine poly_bound_monotone_in_params hH (poly_bounded_mul_polynomial_height_bounds_2 hp hq) ?_ (hG.dual_scalar_mul_le h1 h2) ?_
  · exact hG.up (hG.norm_add_le_of_le_padic_norm_bounds_and_embeddings le_rfl le_rfl) (by omega)
  · have h0 : (0 : ℝ) ≤ (G^[k] g : ℕ) := Nat.cast_nonneg _
    push_cast
    nlinarith [mul_nonneg h0 hH, mul_nonneg (mul_nonneg h0 h0) hH]

theorem poly_bound_nat_scalar_mul (hG : good_function_structure_probabilistic_independence_bounds G) (hH : 0 ≤ H) {p : F[X]} {k n : ℕ}
    (hn : n ≤ G^[k] g) (hp : poly_bounded_by_iterate G g k H p) : poly_bounded_by_iterate G g (k + 1) H ((n : F[X]) * p) := by
  refine poly_bound_monotone_in_params hH (poly_bounded_nat_smul n hp) (hG.up le_rfl (by omega)) (hG.norm_add_le_of_le_padic_norm_bounds_and_embeddings le_rfl hn) ?_
  push_cast
  nlinarith

theorem poly_poly_bound_finset_sum (hG : good_function_structure_probabilistic_independence_bounds G) (hH : 0 ≤ H) {ι : Type} (s : Finset ι)
    (f : ι → F[X][X]) {k : ℕ} (hs : s.card ≤ G^[k] g)
    (h : ∀ i ∈ s, poly_poly_bounded_by_iterate G g k H (f i)) :
    poly_poly_bounded_by_iterate G g (k + 2) H (∑ i ∈ s, f i) := by
  refine poly_poly_bound_monotone_in_params hH (height_bound_finset_sum s f h) (hG.up le_rfl (by omega)) (hG.up le_rfl (by omega))
    (hG.dual_scalar_mul_le (hG.up hs (Nat.le_succ k)) (iterate_succ_exceeds hG le_rfl)) ?_
  push_cast
  have : ((G^[k] g : ℕ) : ℝ) * (1 + H) + 1 ≤ ((G^[k] g : ℕ) + 1) * (1 + H) := by nlinarith
  calc (s.card : ℝ) * ((G^[k] g : ℕ) * (1 + H) + 1)
      ≤ s.card * (((G^[k] g : ℕ) + 1) * (1 + H)) :=
        mul_le_mul_of_nonneg_left this (Nat.cast_nonneg _)
    _ = s.card * ((G^[k] g : ℕ) + 1) * (1 + H) := by ring

theorem iterate_exceeds_1000 (hG : good_function_structure_probabilistic_independence_bounds G) {k c : ℕ} (hc : c ≤ 1000) : c ≤ G^[k + 2] g := by
  have h := hG.thousand_le_double_iterate (G^[k] g)
  rw [← Function.iterate_add_apply, Nat.add_comm 2 k] at h
  omega

theorem poly_bound_finset_prod_polynomial_height_bounds_2 (hG : good_function_structure_probabilistic_independence_bounds G) (hH : 0 ≤ H) {ι : Type} (s : Finset ι) (f : ι → F[X])
    {k : ℕ} (hs : s.card ≤ G^[k] g) (h : ∀ i ∈ s, poly_bounded_by_iterate G g k H (f i)) :
    poly_bounded_by_iterate G g (k + 3) H (∏ i ∈ s, f i) := by
  have h1 := iterate_succ_exceeds_linear hG (g := g) (k := k) le_rfl
  have h2 := iterate_succ_exceeds hG (g := g) (k := k) le_rfl
  have hp : (2 * G^[k] g + 4) ^ s.card ≤ G^[k + 2] g := hG.two_pow_q_le_C h1 (hG.up hs (by omega))
  refine poly_bound_monotone_in_params hH (poly_bounded_finset_prod s f (by positivity) h) ?_
    (hG.dual_scalar_mul_le hp (hG.up h2 (by omega))) ?_
  · exact hG.up (hG.dual_scalar_mul_le hs le_rfl) (by omega)
  · have h0 : (0 : ℝ) ≤ (G^[k] g : ℕ) := Nat.cast_nonneg _
    have hq : (0 : ℝ) ≤ (2 * (G^[k] g : ℕ) + 4) ^ s.card := by positivity
    push_cast
    have : ((G^[k] g : ℕ) : ℝ) * (1 + H) + 1 ≤ ((G^[k] g : ℕ) + 1) * (1 + H) := by nlinarith
    calc (2 * ((G^[k] g : ℕ) : ℝ) + 4) ^ s.card * ((G^[k] g : ℕ) * (1 + H) + 1)
        ≤ (2 * ((G^[k] g : ℕ) : ℝ) + 4) ^ s.card * (((G^[k] g : ℕ) + 1) * (1 + H)) :=
          mul_le_mul_of_nonneg_left this hq
      _ = _ := by ring

theorem det_degree_and_house_bound (hG : good_function_structure_probabilistic_independence_bounds G) (hH : 0 ≤ H) {k r : ℕ} (hr : r ≤ G^[k] g) :
    r.factorial * ((2 * G^[k] g + 4) ^ r * (G^[k] g + 1) + 1) ≤ G^[k + 5] g ∧
      (r.factorial : ℝ) *
          ((2 * (G^[k] g : ℕ) + 4) ^ r * ((G^[k] g : ℕ) * (1 + H) + 1) + 1) ≤
        ((r.factorial * ((2 * G^[k] g + 4) ^ r * (G^[k] g + 1) + 1) : ℕ) : ℝ) * (1 + H) := by
  have h1 := iterate_succ_exceeds_linear hG (g := g) (k := k) le_rfl
  have h2 := iterate_succ_exceeds hG (g := g) (k := k) le_rfl
  have hp : (2 * G^[k] g + 4) ^ r ≤ G^[k + 2] g := hG.two_pow_q_le_C h1 (hG.up hr (by omega))
  have h3 : (2 * G^[k] g + 4) ^ r * (G^[k] g + 1) ≤ G^[k + 3] g :=
    hG.dual_scalar_mul_le hp (hG.up h2 (by omega))
  have h4 : (2 * G^[k] g + 4) ^ r * (G^[k] g + 1) + 1 ≤ G^[k + 4] g :=
    hG.norm_add_le_of_le_padic_norm_bounds_and_embeddings h3 (hG.up (iterate_exceeds_1000 hG (k := k) (by norm_num)) (by omega))
  refine ⟨hG.dual_scalar_mul_le (hG.up (hG.factorial_le_iterate_succ_iterate_growth_coefficient hr) (by omega)) h4, ?_⟩
  have h0 : (0 : ℝ) ≤ (G^[k] g : ℕ) := Nat.cast_nonneg _
  have hq : (0 : ℝ) ≤ (2 * (G^[k] g : ℕ) + 4) ^ r := by positivity
  have hf : (0 : ℝ) ≤ r.factorial := Nat.cast_nonneg _
  push_cast
  have : (2 * ((G^[k] g : ℕ) : ℝ) + 4) ^ r * ((G^[k] g : ℕ) * (1 + H) + 1) + 1 ≤
      ((2 * ((G^[k] g : ℕ) : ℝ) + 4) ^ r * ((G^[k] g : ℕ) + 1) + 1) * (1 + H) := by
    nlinarith [mul_nonneg hq hH, mul_nonneg (mul_nonneg hq h0) hH]
  calc (r.factorial : ℝ) *
        ((2 * ((G^[k] g : ℕ) : ℝ) + 4) ^ r * ((G^[k] g : ℕ) * (1 + H) + 1) + 1)
      ≤ r.factorial *
          (((2 * ((G^[k] g : ℕ) : ℝ) + 4) ^ r * ((G^[k] g : ℕ) + 1) + 1) * (1 + H)) :=
        mul_le_mul_of_nonneg_left this hf
    _ = _ := by ring

theorem matrix_det_bound (hG : good_function_structure_probabilistic_independence_bounds G) (hH : 0 ≤ H) {r k : ℕ}
    (M : Matrix (Fin r) (Fin r) F[X]) (hr : r ≤ G^[k] g) (h : ∀ i j, poly_bounded_by_iterate G g k H (M i j)) :
    poly_bounded_by_iterate G g (k + 5) H M.det := by
  obtain ⟨hb, hc⟩ := det_degree_and_house_bound hG hH (g := g) hr
  exact poly_bound_monotone_in_params hH (poly_bounded_matrix_det M (by positivity) h)
    (hG.up (hG.dual_scalar_mul_le hr le_rfl) (by omega)) hb hc

theorem adjugate_entry_bound_polynomial_height_bounds_2 (hG : good_function_structure_probabilistic_independence_bounds G) (hH : 0 ≤ H) {r k : ℕ}
    (M : Matrix (Fin r) (Fin r) F[X]) (hr : r ≤ G^[k] g) (h : ∀ i j, poly_bounded_by_iterate G g k H (M i j))
    (i j : Fin r) : poly_bounded_by_iterate G g (k + 5) H (M.adjugate i j) := by
  obtain ⟨hb, hc⟩ := det_degree_and_house_bound hG hH (g := g) hr
  exact poly_bound_monotone_in_params hH (poly_bounded_adjugate_entry M (by positivity) h i j)
    (hG.up (hG.dual_scalar_mul_le hr le_rfl) (by omega)) hb hc

theorem product_bivariate_bound (hG : good_function_structure_probabilistic_independence_bounds G) (hH : 0 ≤ H) {A B : F[X][X]} {k : ℕ}
    (hA : poly_poly_bounded_by_iterate G g k H A) (hB : poly_poly_bounded_by_iterate G g k H B) : poly_poly_bounded_by_iterate G g (k + 4) H (A * B) := by
  have h1 := iterate_succ_exceeds_linear hG (g := g) (k := k) le_rfl
  have h2 := iterate_succ_exceeds hG (g := g) (k := k) le_rfl
  have h3 : (2 * G^[k] g + 4) * (G^[k] g + 1) + 1 ≤ G^[k + 3] g :=
    hG.norm_add_le_of_le_padic_norm_bounds_and_embeddings (hG.up (hG.dual_scalar_mul_le h1 h2) (by omega)) (iterate_exceeds_1000 hG (by norm_num))
  have hd : G^[k] g + G^[k] g ≤ G^[k + 4] g := hG.up (hG.norm_add_le_of_le_padic_norm_bounds_and_embeddings le_rfl le_rfl) (by omega)
  refine poly_poly_bound_monotone_in_params hH (height_bound_mul_polynomial_height_bounds_2 hA hB) hd hd
    (hG.dual_scalar_mul_le (hG.up h1 (by omega)) h3) ?_
  have h0 : (0 : ℝ) ≤ (G^[k] g : ℕ) := Nat.cast_nonneg _
  push_cast
  have e1 : ((G^[k] g : ℕ) : ℝ) + (G^[k] g : ℕ) + 1 ≤ 2 * (G^[k] g : ℕ) + 4 := by linarith
  have e2 : (((G^[k] g : ℕ) : ℝ) + 1) *
      ((G^[k] g : ℕ) * (1 + H) + (G^[k] g : ℕ) * (1 + H) + 1) + 1
      ≤ ((2 * ((G^[k] g : ℕ) : ℝ) + 4) * ((G^[k] g : ℕ) + 1) + 1) * (1 + H) := by
    nlinarith [mul_nonneg h0 hH, mul_nonneg (mul_nonneg h0 h0) hH]
  calc (((G^[k] g : ℕ) : ℝ) + (G^[k] g : ℕ) + 1) *
        ((((G^[k] g : ℕ) : ℝ) + 1) *
          ((G^[k] g : ℕ) * (1 + H) + (G^[k] g : ℕ) * (1 + H) + 1) + 1)
      ≤ (2 * ((G^[k] g : ℕ) : ℝ) + 4) *
          (((2 * ((G^[k] g : ℕ) : ℝ) + 4) * ((G^[k] g : ℕ) + 1) + 1) * (1 + H)) :=
        mul_le_mul e1 e2 (by positivity) (by positivity)
    _ = _ := by ring

theorem scalar_times_bivariate_bound (hG : good_function_structure_probabilistic_independence_bounds G) (hH : 0 ≤ H) {p : F[X]} {A : F[X][X]} {k : ℕ}
    (hp : poly_bounded_by_iterate G g k H p) (hA : poly_poly_bounded_by_iterate G g k H A) : poly_poly_bounded_by_iterate G g (k + 2) H (C p * A) := by
  have h1 := iterate_succ_exceeds_linear hG (g := g) (k := k) le_rfl
  have h2 := iterate_succ_exceeds hG (g := g) (k := k) le_rfl
  refine poly_poly_bound_monotone_in_params hH (height_bound_smul_polynomial_height_bounds_2 hp hA) (hG.up le_rfl (by omega))
    (hG.up (hG.norm_add_le_of_le_padic_norm_bounds_and_embeddings le_rfl le_rfl) (by omega)) (hG.dual_scalar_mul_le h1 h2) ?_
  have h0 : (0 : ℝ) ≤ (G^[k] g : ℕ) := Nat.cast_nonneg _
  push_cast
  nlinarith [mul_nonneg h0 hH, mul_nonneg (mul_nonneg h0 h0) hH]

theorem pseudo_division_bound (hG : good_function_structure_probabilistic_independence_bounds G) (hH : 0 ≤ H) {P A : F[X][X]} {k : ℕ} (hm : P.Monic)
    (hn : 0 < P.natDegree) (total_coeff_degree : bounded_bivariate_polynomial P g) (hP : ∀ i j, ht ((P.coeff i).coeff j) ≤ H)
    (hA : poly_poly_bounded_by_iterate G g k H A) : poly_bounded_by_iterate G g (k + 7) H (trace_coeff_sum P A) := by
  have hg : g ≤ G^[k] g := hG.le_iterate_self k g
  have hnk : P.natDegree ≤ G^[k] g := total_coeff_degree.1.trans hg
  have h := trace_coeff_sum_height_bound hm hn total_coeff_degree hP hH hA
  set N := G^[k] g with hN
  set n := P.natDegree with hn'
  have a1 : n + 1 ≤ G^[k + 3] g := hG.up (iterate_succ_exceeds hG hnk) (by omega)
  have a2 : N + 2 ≤ G^[k + 3] g := hG.up ((by omega : N + 2 ≤ 2 * N + 4).trans
    (iterate_succ_exceeds_linear hG (g := g) (k := k) le_rfl)) (by omega)
  have a3 : (n + N) * g + 2 ≤ G^[k + 3] g :=
    hG.norm_add_le_of_le_padic_norm_bounds_and_embeddings (hG.dual_scalar_mul_le (hG.norm_add_le_of_le_padic_norm_bounds_and_embeddings hnk le_rfl) (hG.up hg (by omega)))
      (iterate_exceeds_1000 hG (k := k) (c := 2) (by norm_num))
  have a_le_t_minus_invR_times_J_with_Q : (2 * g + 6) ^ (n + N) ≤ G^[k + 3] g := by
    have exponential_size_bound : 2 * g + 6 ≤ G^[k + 2] g := (by omega : 2 * g + 6 ≤ 2 * (N + 1) + 4).trans
      (iterate_succ_exceeds_linear hG (iterate_succ_exceeds hG le_rfl))
    exact hG.two_pow_q_le_C exponential_size_bound (hG.up (hG.norm_add_le_of_le_padic_norm_bounds_and_embeddings hnk le_rfl) (by omega))
  have hX : (n + 1) * (N + 2) * ((n + N) * g + 2) * (2 * g + 6) ^ (n + N) * (N + 2) ≤
      G^[k + 7] g :=
    hG.dual_scalar_mul_le (hG.dual_scalar_mul_le (hG.dual_scalar_mul_le (hG.dual_scalar_mul_le a1 a2) (hG.up a3 (by omega)))
      (hG.up a_le_t_minus_invR_times_J_with_Q (by omega))) (hG.up a2 (by omega))
  refine poly_bound_monotone_in_params hH h ?_ hX ?_
  · exact hG.up (hG.norm_add_le_of_le_padic_norm_bounds_and_embeddings (hG.up le_rfl (by omega)) (hG.dual_scalar_mul_le (hG.norm_add_le_of_le_padic_norm_bounds_and_embeddings hnk le_rfl)
      (hG.up hg (by omega)))) (by omega)
  · have h0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg _
    have hc : (N : ℝ) * (1 + H) + H + 2 ≤ ((N : ℝ) + 2) * (1 + H) := by nlinarith
    have hq : (0 : ℝ) ≤ ((n : ℝ) + 1) * ((N : ℝ) + 2) * (((n : ℝ) + N) * g + 2) *
        (2 * (g : ℝ) + 6) ^ (n + N) := by positivity
    calc ((n : ℝ) + 1) * ((N : ℝ) + 2) * (((n : ℝ) + N) * g + 2) *
          (2 * (g : ℝ) + 6) ^ (n + N) *
          ((N : ℝ) * (1 + H) + H + 2)
        ≤ ((n : ℝ) + 1) * ((N : ℝ) + 2) * (((n : ℝ) + N) * g + 2) *
          (2 * (g : ℝ) + 6) ^ (n + N) *
          (((N : ℝ) + 2) * (1 + H)) := mul_le_mul_of_nonneg_left hc hq
      _ = _ := by push_cast; ring

theorem quotient_degree_height_bound (hG : good_function_structure_probabilistic_independence_bounds G) (hH : 0 ≤ H) {D N Q : F[X]} {k : ℕ} (hD0 : D ≠ 0)
    (hD : poly_bounded_by_iterate G g k H D) (hN : ∀ j, ht (N.coeff j) ≤ G^[k] g * (1 + H))
    (hQ : Q.natDegree ≤ G^[k] g) (h_diff_on_aeval : D * Q = N) : poly_bounded_by_iterate G g (k + 5) H Q := by
  have h := quotient_height_bound_from_product hD0 hD.2 hN hQ h_diff_on_aeval
  set M := G^[k] g with hM
  have a1 : (M + 1) * (M + 1) ≤ G^[k + 2] g :=
    hG.dual_scalar_mul_le (iterate_succ_exceeds hG le_rfl) (iterate_succ_exceeds hG le_rfl)
  have a2 : M + (M + 1) * (M + 1) + 1 ≤ G^[k + 4] g :=
    hG.norm_add_le_of_le_padic_norm_bounds_and_embeddings (hG.norm_add_le_of_le_padic_norm_bounds_and_embeddings (hG.up le_rfl (by omega)) a1) (iterate_exceeds_1000 hG (k := k + 1) (by norm_num))
  have hX : 2 ^ M * (M + (M + 1) * (M + 1) + 1) ≤ G^[k + 5] g :=
    hG.dual_scalar_mul_le (hG.up (hG.two_pow_le_next_iterate (le_rfl : M ≤ G^[k] g)) (by omega)) a2
  refine poly_bound_monotone_in_params hH h (hG.up le_rfl (by omega)) hX ?_
  have h0 : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg _
  have hc : (M : ℝ) * (1 + H) + ((M : ℝ) + 1) * ((M : ℝ) * (1 + H) + 1) + 1 ≤
      ((M : ℝ) + ((M : ℝ) + 1) * ((M : ℝ) + 1) + 1) * (1 + H) := by
    nlinarith [mul_nonneg h0 hH, mul_nonneg (mul_nonneg h0 h0) hH]
  calc (2 : ℝ) ^ M * ((M : ℝ) * (1 + H) + ((M : ℝ) + 1) * ((M : ℝ) * (1 + H) + 1) + 1)
      ≤ 2 ^ M * (((M : ℝ) + ((M : ℝ) + 1) * ((M : ℝ) + 1) + 1) * (1 + H)) :=
        mul_le_mul_of_nonneg_left hc (by positivity)
    _ = _ := by push_cast; ring

end step_finite_decomposition

end valuation_height_bounds_3.heights_valuations_kahler.polynomial_height_bounds_5
