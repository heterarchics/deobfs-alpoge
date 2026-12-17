module

public import Proofs.flow_val_entropy_growth
import Proofs.lagrange_interpolation_degree_2
import Proofs.lagrange_interp_factorization

@[expose] public section

open Finset Filter Topology

namespace entropy_decomposition_determinant

variable {V V' : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)] [∀ v, Fintype (Z v)]

theorem polynomial_interpolation_condition_entropy_decomposition_determinant_3.exists_bounded_degree_polynomial_factorization (A : ∀ v, X v → Y v → Polynomial ℚ) (e : ℕ) (o : V) : ∃ D : ℕ, ∀ n : ℕ,
    ∃ B : Fin (D * n + 1) → ∀ v, (Fin n → X v) → (Fin n → Y v) → ℚ,
      (∀ j v, v ≠ o → ∀ a : X v → Y v → ℚ, (∀ x y, A v x y = Polynomial.C (a x y)) →
        ∀ x y, B j v x y = ∏ i, a (x i) (y i)) ∧
      ∀ S T, polynomial_interpolation_condition_entropy_decomposition_determinant_3 A e S T → nat_poly_bound_growth_bound_predicates n S = ∑ j, factor_sum_product (B j) (nat_poly_bound_growth_bound_predicates n T) := by
  refine ⟨lagrange_interp_polynomials.degree_2 A, fun n => ⟨fun j v a b => (if v = o then (lagrange_interp_polynomials.nodal_derivative_expansion j).coeff (e * n) else 1) *
    ∏ i, (A v (a i) (b i)).eval (lagrange_interp_polynomials.negated_fin_embedding j), fun j v boolean_component_weight a ha x y => by simp [boolean_component_weight, ha], fun S T h =>
        ?_⟩⟩
  funext x
  rw [Finset.sum_apply, lagrange_interp_polynomials.interpolation_coefficient_expansion h n x]
  exact Finset.sum_congr rfl fun j _ => (lagrange_interp_polynomials.single_factor_scalar_extraction o _ _ _ x).symm

theorem valuation_class_entropy_decomposition_determinant_3.map_gen_x {P : Type} (F : valuation_class_entropy_decomposition_determinant_3 P) {A : ∀ v, X v → Y v → Polynomial ℚ} {e : ℕ} {S : (∀ v, X
    v) → ℚ}
    {T : (∀ v, Y v) → ℚ} (h : polynomial_interpolation_condition_entropy_decomposition_determinant_3 A e S T) (y : V → P) : F.val (approx_of_leq_R S y) ≤ F.val (approx_of_leq_R T y) := by
  rcases isEmpty_or_nonempty V with hV | ⟨⟨o⟩⟩
  · exact (F.main_conclusion_from_eleven_hypotheses_integral_section_main S y fun u => isEmptyElim u).le.trans (F.s_nonneg _)
  obtain ⟨D, hD⟩ := polynomial_interpolation_condition_entropy_decomposition_determinant_3.exists_bounded_degree_polynomial_factorization A e o
  refine lagrange_interp_polynomials.asymptotic_inequality_deduction D (F.g_is_nonneg y) fun n => ?_
  obtain ⟨B, -, hB⟩ := hD n
  rw [← F.pow, ← F.pow, hB S T h]
  by_cases h0 : ∑ j, factor_sum_product (B j) (nat_poly_bound_growth_bound_predicates n T) = 0
  · rw [h0, F.zero]
    exact add_nonneg (F.s_nonneg _) (mul_nonneg (F.g_is_nonneg y)
      (Real.log_nonneg (le_add_of_nonneg_left (by positivity))))
  · simpa using
      F.sum_beta_bound (fun j => factor_sum_product (B j) (nat_poly_bound_growth_bound_predicates n T)) y (fun j _ => F.lift_zmod_equidistribution_approximation ⟨B j, fun _ => rfl⟩ y) h0

def tensor_X_extension {M : ℕ} (S : Finset V) (q : V) (c : ∀ v, X v → Fin M) (T : (∀ v, X v) → ℚ)
    (z : ∀ v, X v × Fin M) : ℚ :=
  if (∀ u ∈ S, c u (z u).1 = (z q).2) ∧ ∀ u ∈ S, ∀ v ∈ S, (z u).2 = (z v).2 then
    T fun v => (z v).1 else 0

theorem coloring_polynomial_construction [∀ v, DecidableEq (X v)] (M : ℕ) [NeZero M] (S : Finset V) (hS : S.Nonempty)
    (q : V) (hq : q ∉ S) (c : ∀ v, X v → Fin M) :
    ∃ (A : ∀ v, X v × Fin M → X v × Fin (2 * S.card * M + 1) → Polynomial ℚ) (e : ℕ),
      (∀ v ∉ insert q S, ∀ a b, A v a b = if b = (a.1, 0) then 1 else 0) ∧
      ∀ T : (∀ v, X v) → ℚ, (∀ x, T x ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, c u (x u) = c v (x v)) →
        polynomial_interpolation_condition_entropy_decomposition_determinant_3 A e (tensor_X_extension S q c T)
          (proj_second_component T (of_finset_x (A := Fin (2 * S.card * M + 1)) (insert q S))) := by
  obtain ⟨s₀, hs⟩ := hS
  refine ⟨lagrange_interp_polynomials.local_factor_def_lagrange_interp_polynomials (insert q S) (lagrange_interp_polynomials.gaussian_sum_modulus _ ((S.erase s₀).card * M) q s₀ c),
    2 * M * ((S.erase s₀).card * M) + M ^ 2, fun v boolean_component_weight a b => by simp [lagrange_interp_polynomials.local_factor_def_lagrange_interp_polynomials, boolean_component_weight],
    fun T hT x i hi => ?_⟩
  rw [lagrange_interp_polynomials.product_sum_factorization_lagrange_interp_polynomials (mem_insert_self q S), Polynomial.coeff_mul_C]
  by_cases h0 : T (fun v => (x v).1) = 0
  · simp [tensor_X_extension, h0]
  rw [lagrange_interp_polynomials.coefficient_extraction_identity_lagrange_interp_polynomials_4 hq hs c x (hT _ h0) rfl hi]
  simp only [tensor_X_extension]
  split_ifs <;> simp_all

private def simple_coloring_indicator {M : Type} [DecidableEq M] (S : Finset V) (q : V) (c : ∀ v, X v → M)
    (T : (∀ v, X v) → ℚ) (z : ∀ v, X v × M) : ℚ :=
  if ∀ u ∈ S, c u (z u).1 = (z q).2 then T fun v => (z v).1 else 0

private theorem coloring_entropy_bound_with_log_card {P : Type} (F : valuation_class_entropy_decomposition_determinant_3 P) {M : Type} [Fintype M] [DecidableEq M]
    [Nonempty M] (T : (∀ v, X v) → ℚ) (y : V → P) {S : Finset V} (hS : S.Nonempty)
    {c : ∀ v, X v → M} (hc : ∀ x, T x ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, c u (x u) = c v (x v)) {q : V}
    (hq : q ∉ S) (h0 : simple_coloring_indicator S q c T ≠ 0) :
    F.val (approx_of_leq_R (simple_coloring_indicator S q c T) y) + (F.g fun v : S => y v) * Real.log (Fintype.card M) ≤
      F.val (approx_of_leq_R T y) + (F.g fun v : (insert q S : Finset V) => y v) *
        Real.log (2 * S.card * Fintype.card M + 1 : ℕ) := by
  classical
  have : NeZero (Fintype.card M) := ⟨Fintype.card_ne_zero⟩
  let e := Fintype.equivFin M
  obtain ⟨A, k, -, hA⟩ := coloring_polynomial_construction (Fintype.card M) S hS q hq fun v x => e (c v x)
  have hd := F.map_gen_x (hA T fun x hx u hu v boolean_component_weight => congrArg e (hc x hx u hu v boolean_component_weight)) y
  have hu : of_finset_x (A := Fin (Fintype.card M)) S ≠ 0 := fun h => by
    simpa [of_finset_x] using congrFun h fun _ => 0
  have hq' : ∀ u ∈ S, u ≠ q := fun u hu h => hq (h ▸ hu)
  have hr : approximation_data_structure_inner_product_convergence (proj_second_component (simple_coloring_indicator S q c T) (of_finset_x (A := Fin (Fintype.card M)) S))
      (tensor_X_extension S q (fun v x => e (c v x)) T) :=
    approximation_data_structure_inner_product_convergence.sub' (fun v w => (w.1.1, if v = q then e w.1.2 else w.2)) fun w => by
      have e2 : ∀ u ∈ S, (if u = q then e (w u).1.2 else (w u).2) = (w u).2 := fun u hu =>
        by simp [hq' u hu]
      simp +contextual only [proj_second_component, simple_coloring_indicator, tensor_X_extension, of_finset_x, e2, ite_true, EmbeddingLike.apply_eq_iff_eq]
      rw [ite_and]
      split_ifs <;> first | contradiction | simp
  have h1 := F.mul _ _ y h0 hu
  have h2 := F.matrix_mul_span_mem T (of_finset_x (A := Fin (2 * S.card * Fintype.card M + 1)) (insert q S)) y
  rw [F.subset_uniform_entropy, Fintype.card_fin] at h1 h2
  linarith [F.lift_zmod_equidistribution_approximation hr y]

private theorem log_polynomial_growth_bound_2 {s m : ℕ} (hm : 0 < m) (n : ℕ) :
    Real.log (2 * s * m ^ n + 1 : ℕ) ≤ Real.log (2 * s + 1) + n * Real.log m := by
  have hm' : (1 : ℝ) ≤ (m : ℝ) ^ n := one_le_pow₀ (by exact_mod_cast hm)
  rw [← Real.log_pow, ← Real.log_mul (by positivity) (pow_ne_zero _ (by exact_mod_cast hm.ne'))]
  refine Real.log_le_log (by positivity) ?_
  push_cast
  nlinarith [(Nat.cast_nonneg s : (0 : ℝ) ≤ s)]

private theorem coloring_entropy_bound_same_log {P : Type} (F : valuation_class_entropy_decomposition_determinant_3 P) {M : Type} [Fintype M] [DecidableEq M] [Nonempty M]
    (T : (∀ v, X v) → ℚ) (y : V → P) {S : Finset V} (hS : S.Nonempty) {c : ∀ v, X v → M}
    (hc : ∀ x, T x ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, c u (x u) = c v (x v)) {q : V} (hq : q ∉ S)
    (h0 : simple_coloring_indicator S q c T ≠ 0) :
    F.val (approx_of_leq_R (simple_coloring_indicator S q c T) y) + (F.g fun v : S => y v) * Real.log (Fintype.card M) ≤
      F.val (approx_of_leq_R T y) + (F.g fun v : (insert q S : Finset V) => y v) *
        Real.log (Fintype.card M) := by
  classical
  refine lagrange_interp_polynomials.linear_inequality_cancel_lagrange_interp_polynomials
    (c := (F.g fun v : (insert q S : Finset V) => y v) * Real.log (2 * S.card + 1)) fun n => ?_
  have hp : nat_poly_bound_growth_bound_predicates n (simple_coloring_indicator S q c T) ≠ 0 := by
    obtain ⟨x, hx⟩ := Function.ne_iff.1 h0
    exact Function.ne_iff.2 ⟨fun v _ => x v, Finset.prod_ne_zero_iff.2 fun _ _ => by simpa using hx⟩
  have hr : approximation_data_structure_inner_product_convergence (nat_poly_bound_growth_bound_predicates n (simple_coloring_indicator S q c T))
      (simple_coloring_indicator S q (fun v (x : Fin n → X v) i => c v (x i)) (nat_poly_bound_growth_bound_predicates n T)) :=
    approximation_data_structure_inner_product_convergence.sub' (fun v z => (fun i => (z i).1, fun i => (z i).2)) fun z => by
      simp only [nat_poly_bound_growth_bound_predicates, simple_coloring_indicator, Fintype.prod_ite_zero, funext_iff]
      congr 1
      exact propext ⟨fun h u hu i => h i u hu, fun h i u hu => h u hu i⟩
  have h := coloring_entropy_bound_with_log_card F (nat_poly_bound_growth_bound_predicates n T) y hS (c := fun v (x : Fin n → X v) i => c v (x i))
    (fun x hx u hu v boolean_component_weight => funext fun i => hc _ (prod_ne_zero_iff.1 hx i (mem_univ i)) u hu v boolean_component_weight)
    hq (hr.equiv_nonzero_T hp)
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow, F.pow] at h
  have h3 := F.lift_zmod_equidistribution_approximation hr y
  rw [F.pow] at h3
  have hl := mul_le_mul_of_nonneg_left (log_polynomial_growth_bound_2 (s := S.card) (Fintype.card_pos (α := M)) n)
    (F.g_is_nonneg fun v : (insert q S : Finset V) => y v)
  linarith

theorem valuation_class_entropy_decomposition_determinant_3.coloring_entropy_bound_general {P : Type} (F : valuation_class_entropy_decomposition_determinant_3 P) {M : Type} [Fintype M] [DecidableEq M]
    (T : (∀ v, X v) → ℚ) (y : V → P) (S : Finset V) (hS : S.Nonempty) (c : ∀ v, X v → M)
    (hc : ∀ x, T x ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, c u (x u) = c v (x v)) (q : V) :
    F.val (approx_of_leq_R (fun z : ∀ v, X v × M =>
        if ∀ u ∈ S, c u (z u).1 = (z q).2 then T fun v => (z v).1 else 0) y)
      ≤ F.val (approx_of_leq_R T y) + ((F.g fun v : (insert q S : Finset V) => y v) - F.g fun v : S => y v) *
        Real.log (Fintype.card M) := by
  change F.val (approx_of_leq_R (simple_coloring_indicator S q c T) y) ≤ _
  have hg : (F.g fun v : S => y v) ≤ F.g fun v : (insert q S : Finset V) => y v :=
    F.monotone_of_G fun _ ⟨v, boolean_component_weight⟩ => ⟨⟨v, mem_insert_of_mem v.2⟩, boolean_component_weight⟩
  by_cases h0 : simple_coloring_indicator S q c T = 0
  · have := mul_nonneg (sub_nonneg.2 hg) (Real.log_natCast_nonneg (Fintype.card M))
    rw [h0, F.zero]
    linarith [F.s_nonneg (approx_of_leq_R T y)]
  obtain ⟨z, -⟩ := Function.ne_iff.1 h0
  have : Nonempty M := ⟨(z q).2⟩
  by_cases hq : q ∈ S
  · rw [insert_eq_of_mem hq, sub_self, zero_mul, add_zero]
    refine F.lift_zmod_equidistribution_approximation (approximation_data_structure_inner_product_convergence.sub_2 (fun v x => if v = q then if c v x.1 = x.2 then 1 else 0 else 1)
      (fun _ x => x.1) fun x => ?_) y
    by_cases hT : T (fun v => (x v).1) = 0
    · simp [simple_coloring_indicator, hT]
    have e : (∀ u ∈ S, c u (x u).1 = (x q).2) ↔ c q (x q).1 = (x q).2 :=
      ⟨fun h => h q hq, fun h u hu => (hc _ hT u hu q hq).trans h⟩
    simp [simple_coloring_indicator, e]
  · linarith [coloring_entropy_bound_same_log F T y hS hc hq h0]

end entropy_decomposition_determinant
