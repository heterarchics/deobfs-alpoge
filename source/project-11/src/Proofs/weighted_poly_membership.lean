import Proofs.eval_submodule_relations
import Proofs.weight_filtration_properties
import Proofs.witt_vector_variables
import Proofs.stage_threshold_bounds

section

noncomputable section

namespace multivariate_polynomial_homogeneous.witt_vector_polynomial_bounds

open entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial multivariate_polynomial_homogeneous.graded_ideal_witt_constructions
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_2)

section Weights

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {d r m : ℕ} (ω : bounded_height_framework.height_bound_monomial_system.index_type_convenience r × Fin d → ℝ)

private theorem variable_in_valuation_filter_level_one (x : bounded_height_framework.height_bound_monomial_system.index_type_convenience r × Fin d) :
    map_stab p (constant_dim_product_value d r m) K (X x) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (constant_dim_product_value d r m) K ω (ω x) := by
  rw [map_stab, aeval_X, variable_filtration_witt_coefficient.artin_schreier_polynomial_coeff (dep := constant_dim_product_value d r m) (l := x)
    (Nat.succ_pos m), X_pow_eq_monomial, weight_le_submodule_graded_ideal_witt_constructions_2, monomial_mem_restrictSupport]
  left
  have hp : (p : ℝ) ≠ 0 := mod_cast (Fact.out : p.Prime).ne_zero
  change field_extension_degree p ω (Finsupp.single _ _) ≤ ω x
  rw [field_extension_degree, Finsupp.weight_single, nsmul_eq_mul]
  simp only [monomial_weight, variable_filtration_witt_coefficient.mk_variable, constant_dim_product_value, Nat.add_sub_cancel, zero_add, pow_one,
    Nat.cast_pow]
  field_simp
  exact le_of_eq (by ring)

private theorem homogeneous_poly_weight_bound {M : ℝ} {h : MvPolynomial (Fin 2) K} {δ : ℕ}
    (hh : h.IsHomogeneous δ) (i : Fin d) (ha : ω (bounded_height_framework.height_bound_monomial_system.index_type_convenience.a, i) ≤ M) (hc : ω
        (bounded_height_framework.height_bound_monomial_system.index_type_convenience.c, i) ≤ M) :
    map_stab p (constant_dim_product_value d r m) K (substitute_two_var_witt_vector_polynomial_bounds_2 K d r h i) ∈
      weight_le_submodule_graded_ideal_witt_constructions_2 p (constant_dim_product_value d r m) K ω (δ * M) := by
  have hX (x) (hx : ω x ≤ M) := ball_monotonicity (variable_in_valuation_filter_level_one (p := p) (K := K) (m := m) ω x) hx
  rw [substitute_two_var_witt_vector_polynomial_bounds_2, ← AlgHom.comp_apply]
  refine alg_hom_homogeneous_bound _ (fun k => ?_) hh
  fin_cases k
  · simpa using hX _ ha
  · simpa using Submodule.sub_mem _ (hX _ hc) (hX _ ha)

private theorem constructed_poly_weight_bound_single_index (κ δ : ℕ) (i : Fin d) :
    map_stab p (constant_dim_product_value d r m) K (monomial_product_term K d r κ δ i) ∈
      weight_le_submodule_graded_ideal_witt_constructions_2 p (constant_dim_product_value d r m) K ω (δ * ω (bounded_height_framework.height_bound_monomial_system.index_type_convenience.c, i) + shifted_index_function d κ i *
        (ω (bounded_height_framework.height_bound_monomial_system.index_type_convenience.m, i) + ∑ i' ∈ Finset.univ.erase i, ω (bounded_height_framework.height_bound_monomial_system.index_type_convenience.c, i'))) :=
            by
  have hX (x) := variable_in_valuation_filter_level_one (p := p) (K := K) (m := m) ω x
  simp only [monomial_product_term, map_mul, map_pow, map_prod]
  convert mul_mem_valuation_set_graded_ideal_witt_constructions_2 (mul_mem_valuation_set_graded_ideal_witt_constructions_2 (pow_mem_valuation_set_graded_ideal_witt_constructions_2 (hX _) δ) (pow_mem_valuation_set_graded_ideal_witt_constructions_2 (hX _) _))
    (pow_mem_valuation_set_graded_ideal_witt_constructions_2 (product_in_valued_set _ _ _
        fun i' _ => hX (bounded_height_framework.height_bound_monomial_system.index_type_convenience.c, i')) (shifted_index_function d κ i)) using 2
  ring

private theorem iterated_poly_weight_bound {M E : ℝ} {h : MvPolynomial (Fin 2) K} {δ : ℕ}
    (hh : h.IsHomogeneous δ) (κ j : ℕ) (h_j_def : j ≤ d) (ha : ∀ i, ω (bounded_height_framework.height_bound_monomial_system.index_type_convenience.a, i) ≤ M)
    (hc : ∀ i, ω (bounded_height_framework.height_bound_monomial_system.index_type_convenience.c, i) ≤ M)
    (hE : ∀ i, ω (bounded_height_framework.height_bound_monomial_system.index_type_convenience.m, i) + ∑ i' ∈ Finset.univ.erase i, ω (bounded_height_framework.height_bound_monomial_system.index_type_convenience.c,
        i') ≤ E) :
    map_stab p (constant_dim_product_value d r m) K (split_product_polynomial K d r h κ δ j) ∈
      weight_le_submodule_graded_ideal_witt_constructions_2 p (constant_dim_product_value d r m) K ω
        (d * δ * M + E * ∑ k ∈ Finset.range j, (bounded_height_framework.height_bound_monomial_system.exists_renaming_subgroup d κ (k + 1) : ℝ)) := by
  rw [split_product_polynomial, map_mul, map_prod, map_prod]
  refine ball_monotonicity (mul_mem_valuation_set_graded_ideal_witt_constructions_2
    (product_in_valued_set _ _ (fun _ => δ * M) fun i _ => homogeneous_poly_weight_bound ω hh i (ha i) (hc i))
    (product_in_valued_set _ _ (fun i => δ * M + shifted_index_function d κ i * E) fun i _ =>
      ball_monotonicity (constructed_poly_weight_bound_single_index ω κ δ i) (by gcongr; exacts [hc i, hE i]))) ?_
  have hsum : ∑ i ∈ Finset.univ.filter (fun i : Fin d => (i : ℕ) < j),
      (shifted_index_function d κ i : ℝ) * E = E * ∑ k ∈ Finset.range j, (bounded_height_framework.height_bound_monomial_system.exists_renaming_subgroup d κ (k + 1) : ℝ) := by
    rw [← Finset.sum_mul, mul_comm, Finset.sum_filter]
    congr 1
    refine (Fin.sum_univ_eq_sum_range
      (fun k => if k < j then (bounded_height_framework.height_bound_monomial_system.exists_renaming_subgroup d κ (k + 1) : ℝ) else 0) d).trans ?_
    rw [← Finset.sum_filter]
    congr 1
    ext k
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  have hcard := Finset.card_filter_add_card_filter_not (s := Finset.univ)
    (fun i : Fin d => j ≤ (i : ℕ))
  simp only [not_le, Finset.card_univ, Fintype.card_fin] at hcard
  rw [Finset.sum_add_distrib, hsum, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
  have h_antidiag_card_bound : ((Finset.univ.filter fun i : Fin d => j ≤ (i : ℕ)).card : ℝ) +
      (Finset.univ.filter fun i : Fin d => (i : ℕ) < j).card = d := by exact_mod_cast hcard
  apply le_of_eq
  linear_combination (δ * M) * h_antidiag_card_bound

end Weights

private theorem product_erase_reindex {ι M : Type*} [Fintype ι] [DecidableEq ι] [CommMonoid M]
    (f : ι → M) (g : ι → ℕ) :
    ∏ i, (∏ j ∈ Finset.univ.erase i, f j) ^ g i = ∏ j, f j ^ ∑ i ∈ Finset.univ.erase j, g i := by
  simp_rw [← Finset.prod_pow, ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_comm' fun i j => by simp [ne_comm]

theorem main_weighted_membership_conjunction (s l m κ d r : ℕ) (hd : 1 ≤ d) (hr : 2 ≤ r) (p : ℕ) [Fact p.Prime]
    (h : MvPolynomial (Fin 2) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (δ : ℕ) (hh : h.IsHomogeneous δ) (hδ : δ ≤ κ)
    (τ : bounded_height_framework.height_bound_monomial_system.index_type_convenience r → ℝ) (hτ : ∀ x, 0 ≤ τ x) (j : ℕ) (hj1 : 1 ≤ j) (h_j_def : j ≤ d) :
    map_stab p (constant_dim_product_value d r m) _ (split_product_polynomial (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) d r h κ δ j) ∈
             weight_le_submodule_graded_ideal_witt_constructions_2 p (constant_dim_product_value d r m) _ 1 (bounded_height_framework.height_bound_monomial_system.threshold_k d r s l m κ : ℝ) ∧
      map_stab p (constant_dim_product_value d r m) _ (split_product_polynomial (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) d r h κ δ j) ∈
        weight_le_submodule_graded_ideal_witt_constructions_2 p (constant_dim_product_value d r m) _ (fun x => τ x.1) (bounded_height_framework.height_bound_monomial_system.indicator_nnreal_module_map_teichmuller d r s l m κ τ j) := by
  obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  have h_erase_decomp (c : ℝ) (i : Fin d) : ∑ _i' ∈ Finset.univ.erase i, c = ((d : ℝ) - 1) * c := by
    simp [Finset.card_erase_of_mem, Nat.cast_sub hd]
  constructor
  · refine ball_monotonicity (iterated_poly_weight_bound (M := 1) (E := d) 1 hh κ (j + 1) h_j_def
      (fun _ => le_rfl) (fun _ => le_rfl) fun i => by simp [h_erase_decomp]) ?_
    have h1 := sum_bound_by_next_stage hd κ (j + 1)
    have h2 := stage_monotone hd κ (show j + 1 + 1 ≤ d + 1 by omega)
    have h3 := stage_lower_bound hd κ d
    have h4 : 2 * bounded_height_framework.height_bound_monomial_system.exists_renaming_subgroup d κ (d + 1) ≤ bounded_height_framework.height_bound_monomial_system.threshold_k d r s l m κ := by
      have : 2 ≤ 100 * d * r ^ 4 := by nlinarith [Nat.one_le_pow 4 r (by omega)]
      calc 2 * bounded_height_framework.height_bound_monomial_system.exists_renaming_subgroup d κ (d + 1) ≤ 100 * d * r ^ 4 * bounded_height_framework.height_bound_monomial_system.exists_renaming_subgroup d κ (d + 1) :=
          Nat.mul_le_mul_right _ this
        _ ≤ bounded_height_framework.height_bound_monomial_system.threshold_k d r s l m κ := Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
    have : d * δ + d * ∑ k ∈ Finset.range (j + 1), bounded_height_framework.height_bound_monomial_system.exists_renaming_subgroup d κ (k + 1) ≤ bounded_height_framework.height_bound_monomial_system.threshold_k d r s l
        m κ := by
      nlinarith [Nat.mul_le_mul_left d hδ]
    rw [mul_one]
    exact_mod_cast this
  · have hM : 0 ≤ max (τ bounded_height_framework.height_bound_monomial_system.index_type_convenience.a) (max (τ bounded_height_framework.height_bound_monomial_system.index_type_convenience.b) (τ bounded_height_framework.height_bound_monomial_system.index_type_convenience.c)) := (hτ
      _).trans (le_max_left _ _)
    refine ball_monotonicity (iterated_poly_weight_bound (M := max (τ bounded_height_framework.height_bound_monomial_system.index_type_convenience.a) (max (τ
        bounded_height_framework.height_bound_monomial_system.index_type_convenience.b) (τ bounded_height_framework.height_bound_monomial_system.index_type_convenience.c)))
      (E := (d - 1) * τ bounded_height_framework.height_bound_monomial_system.index_type_convenience.c + τ bounded_height_framework.height_bound_monomial_system.index_type_convenience.m) (fun x => τ x.1) hh
      κ (j + 1) h_j_def (fun _ => le_max_left _ _)
      (fun _ => (le_max_right _ _).trans (le_max_right _ _))
      fun i => by simp [h_erase_decomp]; linarith) ?_
    rw [bounded_height_framework.height_bound_monomial_system.indicator_nnreal_module_map_teichmuller]
    gcongr

theorem iterated_poly_at_full_depth (K : Type) [Field K] (d r κ δ : ℕ) (h : MvPolynomial (Fin 2) K) :
    split_product_polynomial K d r h κ δ d =
      ∏ i, X (bounded_height_framework.height_bound_monomial_system.index_type_convenience.c, i) ^ delta_plus_sum_excluding d κ δ i * X (bounded_height_framework.height_bound_monomial_system.index_type_convenience.m, i) ^
          alias_exponent_function d κ i := by
  have h0 : Finset.univ.filter (fun i : Fin d => d ≤ (i : ℕ)) = ∅ :=
    Finset.filter_false_of_mem fun i _ => not_le.2 i.isLt
  have h1 : Finset.univ.filter (fun i : Fin d => (i : ℕ) < d) = Finset.univ :=
    Finset.filter_true_of_mem fun i _ => i.isLt
  simp only [split_product_polynomial, h0, h1, Finset.prod_empty, one_mul, monomial_product_term, delta_plus_sum_excluding,
    alias_exponent_function, Finset.prod_mul_distrib, pow_add, product_erase_reindex]
  ring

end multivariate_polynomial_homogeneous.witt_vector_polynomial_bounds
