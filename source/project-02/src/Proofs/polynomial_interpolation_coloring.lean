module

public import Proofs.entropy_valuation_growth
import Proofs.lagrange_interp_degree_bound
import Proofs.transfer_matrix_partition

@[expose] public section

open Finset Filter Topology

namespace entropy_decomposition_determinant

variable {V V' : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (Z v)]

theorem polynomial_interpolation_condition_entropy_decomposition_determinant_2.exists_low_degree_interpolation_family (A : ∀ v, X v → Y v → Polynomial ℚ) (e : ℕ) (o : V) : ∃ D : ℕ, ∀ n : ℕ,
    ∃ B : Fin (D * n + 1) → ∀ v, (Fin n → X v) → (Fin n → Y v) → ℚ,
      (∀ j v, v ≠ o → ∀ a : X v → Y v → ℚ, (∀ x y, A v x y = Polynomial.C (a x y)) →
        ∀ x y, B j v x y = ∏ i, a (x i) (y i)) ∧
      ∀ S T, polynomial_interpolation_condition_entropy_decomposition_determinant_2 A e S T → power_2 n S = ∑ j, tensor_contraction (B j) (power_2 n T) := by
  refine ⟨lagrange_interp_polynomials.degree_2 A, fun n => ⟨fun j v a b => (if v = o then (lagrange_interp_polynomials.lagrange_basis_polynomial_lagrange_interp_polynomials j).coeff (e * n) else 1) *
    ∏ i, (A v (a i) (b i)).eval (lagrange_interp_polynomials.pair_index_to_nat j), fun j v frame_derivative_formula a ha x y => ?_, fun S T h => funext fun x => ?_⟩⟩
  · simp only [ite_eq_right frame_derivative_formula, ha, Polynomial.eval_C, one_mul]
  · simp only [lagrange_interp_polynomials.coefficient_extraction_formula_lagrange_interp_polynomials h n x, Finset.sum_apply, lagrange_interp_polynomials.scalar_factor_extraction]

theorem valuation_class_entropy_decomposition_determinant_2.map_gen_x {P : Type} (F : valuation_class_entropy_decomposition_determinant_2 P) {A : ∀ v, X v → Y v → Polynomial ℚ} {e : ℕ} {S : (∀ v, X v) → ℚ}
    {T : (∀ v, Y v) → ℚ} (h : polynomial_interpolation_condition_entropy_decomposition_determinant_2 A e S T) (y : V → P) : F.val (mk_valuation_data_entropy_decomposition_determinant S y) ≤ F.val (mk_valuation_data_entropy_decomposition_determinant T y) := by
  rcases isEmpty_or_nonempty V with hV | ⟨⟨o⟩⟩
  · rw [F.main_conclusion_from_eleven_hypotheses_integral_section_main S y fun u => hV.elim u, F.main_conclusion_from_eleven_hypotheses_integral_section_main T y fun u => hV.elim u]
  by_cases hS : S = 0
  · rw [hS, F.zero]
    exact F.nonneg_order_subring _
  obtain ⟨D, hD⟩ := polynomial_interpolation_condition_entropy_decomposition_determinant_2.exists_low_degree_interpolation_family A e o
  refine lagrange_interp_polynomials.limit_inequality_a_le_b D (F.g_nonneg_cone_color_count y) fun n => ?_
  obtain ⟨B, -, hB⟩ := hD n
  have hsum := F.norm_sum_le_sup (fun j => tensor_contraction (B j) (power_2 n T)) y (s := F.val (mk_valuation_data_entropy_decomposition_determinant (power_2 n T) y))
    (fun j _ => F.residue_map_abbrev ⟨B j, fun _ => rfl⟩ y) (hB S T h ▸ tensor_power_nonzero_in_good_family hS n)
  rw [← hB S T h, F.pow, F.pow, Fintype.card_fin] at hsum
  exact_mod_cast hsum

def flat_glue_vertex {M : ℕ} (S : Finset V) (q : V) (c : ∀ v, X v → Fin M) (T : (∀ v, X v) → ℚ) (z : ∀ v, X v × Fin M) : ℚ :=
  if (∀ u ∈ S, c u (z u).1 = (z q).2) ∧ ∀ u ∈ S, ∀ v ∈ S, (z u).2 = (z v).2 then T fun v => (z v).1 else 0

theorem polynomial_interpolation_bound_existence [∀ v, DecidableEq (X v)] (M : ℕ) [NeZero M] (S : Finset V) (hS : S.Nonempty) (q : V)
    (hq : q ∉ S) (c : ∀ v, X v → Fin M) :
    ∃ (A : ∀ v, X v × Fin M → X v × Fin (2 * S.card * M + 1) → Polynomial ℚ) (e : ℕ),
      (∀ v ∉ insert q S, ∀ a b, A v a b = if b = (a.1, 0) then 1 else 0) ∧
      ∀ T : (∀ v, X v) → ℚ, (∀ x, T x ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, c u (x u) = c v (x v)) →
        polynomial_interpolation_condition_entropy_decomposition_determinant_2 A e (flat_glue_vertex S q c T) (add_params T (constant_on_finset_indicator (A := Fin (2 * S.card * M + 1)) (insert q S))) := by
  obtain ⟨s₀, hs⟩ := hS
  refine ⟨lagrange_interp_polynomials.transfer_matrix_entry (insert q S) (lagrange_interp_polynomials.local_factor_poly _ ((S.erase s₀).card * M) q s₀ c),
    2 * M * ((S.erase s₀).card * M) + M ^ 2, fun v frame_derivative_formula a b => ite_eq_right frame_derivative_formula, fun T hT x i hi => ?_⟩
  rw [lagrange_interp_polynomials.transfer_matrix_partition_identity (mem_insert_self q S), Polynomial.coeff_mul_C]
  by_cases h0 : T (fun v => (x v).1) = 0
  · simp [flat_glue_vertex, h0]
  · rw [lagrange_interp_polynomials.coefficient_extraction_identity_lagrange_interp_polynomials_2 hq hs c x (hT _ h0) rfl hi]
    simp only [flat_glue_vertex, ite_mul, one_mul, zero_mul]

private def indicator_function_with_coloring_constraint {M : Type} [DecidableEq M] (S : Finset V) (q : V) (c : ∀ v, X v → M) (T : (∀ v, X v) → ℚ)
    (z : ∀ v, X v × M) : ℚ :=
  if ∀ u ∈ S, c u (z u).1 = (z q).2 then T fun v => (z v).1 else 0

private theorem valuation_inequality_with_log_card {P : Type} (F : valuation_class_entropy_decomposition_determinant_2 P) {M : Type} [Fintype M] [DecidableEq M] [Nonempty M]
    (T : (∀ v, X v) → ℚ) (y : V → P) {S : Finset V} (hS : S.Nonempty) {c : ∀ v, X v → M}
    (hc : ∀ x, T x ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, c u (x u) = c v (x v)) {q : V} (hq : q ∉ S) (h0 : indicator_function_with_coloring_constraint S q c T ≠ 0) :
    F.val (mk_valuation_data_entropy_decomposition_determinant (indicator_function_with_coloring_constraint S q c T) y) + (F.g fun v : S => y v) * Real.log (Fintype.card M) ≤ F.val (mk_valuation_data_entropy_decomposition_determinant T y) +
      (F.g fun v : (insert q S : Finset V) => y v) * Real.log (2 * S.card * Fintype.card M + 1 : ℕ) := by
  classical
  let e := Fintype.equivFin M
  obtain ⟨A, k, -, hA⟩ := polynomial_interpolation_bound_existence (Fintype.card M) S hS q hq fun v a => e (c v a)
  have total_coeff_degree := F.map_gen_x (hA T fun x hx u hu v frame_derivative_formula => congrArg e (hc x hx u hu v frame_derivative_formula)) y
  have hres : approximation_data_structure_inner_product_convergence (add_params (indicator_function_with_coloring_constraint S q c T) (constant_on_finset_indicator (A := M) S)) (flat_glue_vertex S q (fun v a => e (c v a)) T) := by
    refine approximation_data_structure_inner_product_convergence.sub' (fun v z => (z.1.1, e (if v = q then z.1.2 else z.2))) fun z => ?_
    have hu : (∀ u ∈ S, ∀ v ∈ S, (if u = q then (z u).1.2 else (z u).2) = if v = q then (z v).1.2 else (z v).2) ↔
        ∀ u ∈ S, ∀ v ∈ S, (z u).2 = (z v).2 :=
      forall₂_congr fun u hu => forall₂_congr fun v frame_derivative_formula => by
        rw [ite_eq_right (ne_of_mem_of_not_mem hu hq), ite_eq_right (ne_of_mem_of_not_mem frame_derivative_formula hq)]
    simp only [add_params, indicator_function_with_coloring_constraint, constant_on_finset_indicator, flat_glue_vertex, e.apply_eq_iff_eq, ite_true, hu, ite_and, mul_ite, mul_one, mul_zero]
    split_ifs <;> rfl
  have h1 := F.residue_map_abbrev hres y
  have h2 := F.entropy_subadditive T (constant_on_finset_indicator (A := Fin (2 * S.card * Fintype.card M + 1)) (insert q S)) y
  rw [F.mul _ _ y h0 (basis_element_nonzero_entropy_decomposition_determinant S), F.val_subset_eq_g_times_log_card] at h1
  rw [F.val_subset_eq_g_times_log_card, Fintype.card_fin] at h2
  exact h1.trans (total_coeff_degree.trans h2)

omit [∀ v, Fintype (X v)] in
private theorem commutation_of_indicator_and_multiset_product {M : Type} [DecidableEq M] (S : Finset V) (q : V) (c : ∀ v, X v → M)
    (T : (∀ v, X v) → ℚ) (n : ℕ) (z : ∀ v, Fin n → X v × M) : power_2 n (indicator_function_with_coloring_constraint S q c T) z =
      indicator_function_with_coloring_constraint S q (fun v a i => c v (a i)) (power_2 n T) fun v => (fun i => (z v i).1, fun i => (z v i).2) := by
  have h : (∀ i, ∀ u ∈ S, c u (z u i).1 = (z q i).2) ↔ ∀ u ∈ S, ∀ i, c u (z u i).1 = (z q i).2 :=
    ⟨fun h u hu i => h i u hu, fun h i u hu => h u hu i⟩
  simp only [indicator_function_with_coloring_constraint, power_2, Fintype.prod_ite_zero, funext_iff, h]

private theorem log_bound_2sm_n_plus_1 {s m : ℕ} (hm : 0 < m) (n : ℕ) :
    Real.log (2 * s * m ^ n + 1 : ℕ) ≤ Real.log (2 * s + 1) + n * Real.log m := by
  have h1 : (1 : ℝ) ≤ (m : ℝ) ^ n := one_le_pow₀ (by exact_mod_cast hm)
  rw [← Real.log_pow, ← Real.log_mul (by positivity) (by positivity)]
  refine Real.log_le_log (by positivity) ?_
  push_cast
  linarith

private theorem valuation_inequality_same_log_card {P : Type} (F : valuation_class_entropy_decomposition_determinant_2 P) {M : Type} [Fintype M] [DecidableEq M] [Nonempty M]
    (T : (∀ v, X v) → ℚ) (y : V → P) {S : Finset V} (hS : S.Nonempty) {c : ∀ v, X v → M}
    (hc : ∀ x, T x ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, c u (x u) = c v (x v)) {q : V} (hq : q ∉ S) (h0 : indicator_function_with_coloring_constraint S q c T ≠ 0) :
    F.val (mk_valuation_data_entropy_decomposition_determinant (indicator_function_with_coloring_constraint S q c T) y) + (F.g fun v : S => y v) * Real.log (Fintype.card M) ≤ F.val (mk_valuation_data_entropy_decomposition_determinant T y) +
      (F.g fun v : (insert q S : Finset V) => y v) * Real.log (Fintype.card M) := by
  refine lagrange_interp_polynomials.le_of_mul_le_mul_add_const (c := (F.g fun v : (insert q S : Finset V) => y v) * Real.log (2 * S.card + 1))
    fun n => ?_
  have hres : approximation_data_structure_inner_product_convergence (power_2 n (indicator_function_with_coloring_constraint S q c T)) (indicator_function_with_coloring_constraint S q (fun v a i => c v (a i)) (power_2 n T)) :=
    approximation_data_structure_inner_product_convergence.sub' (fun v a => (fun i => (a i).1, fun i => (a i).2)) (commutation_of_indicator_and_multiset_product S q c T n)
  have derivation_valuation_transfer_from_hypotheses : ∀ x, power_2 n T x ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, (fun i => c u (x u i)) = fun i => c v (x v i) :=
    fun x hx u hu v frame_derivative_formula => funext fun i => hc _ (prod_ne_zero_iff.1 hx i (mem_univ i)) u hu v frame_derivative_formula
  have h1 := valuation_inequality_with_log_card F (power_2 n T) y hS derivation_valuation_transfer_from_hypotheses hq (hres.map_ne_zero_2 (tensor_power_nonzero_in_good_family h0 n))
  have h2 := F.residue_map_abbrev hres y
  have h3 := mul_le_mul_of_nonneg_left (log_bound_2sm_n_plus_1 (s := S.card) (Fintype.card_pos (α := M)) n)
    (F.g_nonneg_cone_color_count fun v : (insert q S : Finset V) => y v)
  rw [F.pow] at h2
  rw [F.pow, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow] at h1
  linarith

theorem valuation_class_entropy_decomposition_determinant_2.valuation_bound_indicator_vs_T {P : Type} (F : valuation_class_entropy_decomposition_determinant_2 P) {M : Type} [Fintype M] [DecidableEq M] (T : (∀ v, X v) → ℚ)
    (y : V → P) (S : Finset V) (hS : S.Nonempty) (c : ∀ v, X v → M)
    (hc : ∀ x, T x ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, c u (x u) = c v (x v)) (q : V) :
    F.val (mk_valuation_data_entropy_decomposition_determinant (fun z : ∀ v, X v × M => if ∀ u ∈ S, c u (z u).1 = (z q).2 then T fun v => (z v).1 else 0) y)
      ≤ F.val (mk_valuation_data_entropy_decomposition_determinant T y) +
        ((F.g fun v : (insert q S : Finset V) => y v) - F.g fun v : S => y v) * Real.log (Fintype.card M) := by
  change F.val (mk_valuation_data_entropy_decomposition_determinant (indicator_function_with_coloring_constraint S q c T) y) ≤ _
  have hg : (F.g fun v : S => y v) ≤ F.g fun v : (insert q S : Finset V) => y v :=
    F.g_monotone_range fun _ ⟨v, frame_derivative_formula⟩ => ⟨⟨v, mem_insert_of_mem v.2⟩, frame_derivative_formula⟩
  have height_bound_3 := mul_nonneg (sub_nonneg.2 hg) (Real.log_natCast_nonneg (Fintype.card M))
  by_cases h0 : indicator_function_with_coloring_constraint S q c T = 0
  · rw [h0, F.zero]
    exact add_nonneg (F.nonneg_order_subring _) height_bound_3
  by_cases hq : q ∈ S
  · refine (F.residue_map_abbrev (approximation_data_structure_inner_product_convergence.sub_2 (fun v a => if v = q then if c v a.1 = a.2 then 1 else 0 else 1) (fun _ a => a.1)
      fun z => ?_) y).trans (le_add_of_nonneg_right height_bound_3)
    by_cases hz : T (fun v => (z v).1) = 0
    · simp [indicator_function_with_coloring_constraint, hz]
    · rw [prod_ite_eq', ite_eq_left (mem_univ q), ite_mul, one_mul, zero_mul]
      exact if_congr ⟨fun h => h q hq, fun h u hu => (hc _ hz u hu q hq).trans h⟩ rfl rfl
  · obtain ⟨z, -⟩ := Function.ne_iff.1 h0
    have : Nonempty M := ⟨(z q).2⟩
    have := valuation_inequality_same_log_card F T y hS hc hq h0
    linarith

end entropy_decomposition_determinant
