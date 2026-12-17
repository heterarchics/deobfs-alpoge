import Proofs.witt_frobenius_weighted
import Proofs.witt_vector_tsum_identities

open MvPolynomial

noncomputable section
namespace bounded_height_framework.witt_vector_weighted_frobenius
open entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions

namespace witt_vector_pair_decomposition

variable {m : ℕ}

def single_entry_row (l : Fin 2) (j : Fin (m + 1)) : tree_node_tree_pullback_submodule (const_fin_fun 2 (m + 1)) := ⟨(l, j), j.2⟩

def component_extraction_at (b : grid_index_type (const_fin_fun 2 (m + 1))) (l : Fin 2) (j : Fin (m + 1)) : ℕ := b (single_entry_row l j)

def pair_of_cons_construction (c : ℕ) (α : Fin m → ℕ) (c' : ℕ) (α' : Fin m → ℕ) : grid_index_type (const_fin_fun 2 (m + 1)) :=
  Finsupp.equivFunOnFinite.symm fun v =>
    (![(Fin.cons c α : Fin (m + 1) → ℕ), (Fin.cons c' α' : Fin (m + 1) → ℕ)] v.1.1) ⟨v.1.2, v.2⟩

theorem first_component_recovery (c : ℕ) (α : Fin m → ℕ) (c' : ℕ) (α' : Fin m → ℕ) :
    component_extraction_at (pair_of_cons_construction c α c' α') 0 = Fin.cons c α := rfl

theorem second_component_recovery (c : ℕ) (α : Fin m → ℕ) (c' : ℕ) (α' : Fin m → ℕ) :
    component_extraction_at (pair_of_cons_construction c α c' α') 1 = Fin.cons c' α' := rfl

theorem binary_tree_zero_index (b : grid_index_type (const_fin_fun 2 (m + 1))) :
    component_extraction_at b 0 0 = b ⟨(0, 0), Nat.succ_pos m⟩ := rfl

theorem binary_tree_extensionality {b b' : grid_index_type (const_fin_fun 2 (m + 1))} (h : ∀ l, component_extraction_at b l = component_extraction_at b' l) :
    b = b' := by
  ext ⟨⟨l, j⟩, hj⟩
  exact congrFun (h l) ⟨j, hj⟩

theorem binary_tree_decomposition (b : grid_index_type (const_fin_fun 2 (m + 1))) :
    b = pair_of_cons_construction (component_extraction_at b 0 0) (Fin.tail (component_extraction_at b 0))
      (component_extraction_at b 1 0) (Fin.tail (component_extraction_at b 1)) := by
  refine binary_tree_extensionality fun l => ?_
  fin_cases l
  · exact (Fin.cons_self_tail (component_extraction_at b 0)).symm
  · exact (Fin.cons_self_tail (component_extraction_at b 1)).symm

theorem pair_encode_decode (b : grid_index_type (const_fin_fun 2 (m + 1))) {c c' : ℕ} (hc : c = component_extraction_at b 0 0)
    (hc' : c' = component_extraction_at b 1 0) :
    pair_of_cons_construction c (Fin.tail (component_extraction_at b 0)) c' (Fin.tail (component_extraction_at b 1)) = b := by
  subst hc hc'
  exact (binary_tree_decomposition b).symm

theorem finsupp_weight_as_sum_witt_vector_filtration_construction {M : Type*} [AddCommMonoid M] (w : tree_node_tree_pullback_submodule (const_fin_fun 2 (m + 1)) → M)
    (b : grid_index_type (const_fin_fun 2 (m + 1))) :
    Finsupp.weight w b = ∑ l : Fin 2, ∑ j : Fin (m + 1), component_extraction_at b l j • w (single_entry_row l j) := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv
    { toFun := fun v => (v.1.1, ⟨v.1.2, v.2⟩)
      invFun := fun x => ⟨(x.1, x.2), x.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl } _ _ fun _ => rfl

theorem eval_as_polynomial_sum (p : ℕ) (b : grid_index_type (const_fin_fun 2 (m + 1))) (l : Fin 2) :
    level_weight p b l = ∑ j : Fin (m + 1), component_extraction_at b l j * p ^ (j : ℕ) := by
  rw [level_weight, finsupp_weight_as_sum_witt_vector_filtration_construction]
  fin_cases l <;> simp [single_entry_row]

theorem eval_split_head_tail (p : ℕ) (b : grid_index_type (const_fin_fun 2 (m + 1))) (l : Fin 2) :
    level_weight p b l = component_extraction_at b l 0 + digit_value p (Fin.tail (component_extraction_at b l)) := by
  rw [eval_as_polynomial_sum, Fin.sum_univ_succ, digit_value]
  simp [Fin.tail, mul_comm]

theorem digit_sum_of_pair (p : ℕ) (c : ℕ) (α : Fin m → ℕ) (c' : ℕ) (α' : Fin m → ℕ) :
    level_weight p (pair_of_cons_construction c α c' α') 0 = c + digit_value p α ∧
      level_weight p (pair_of_cons_construction c α c' α') 1 = c' + digit_value p α' := by
  refine ⟨?_, ?_⟩ <;>
    simp only [eval_split_head_tail, first_component_recovery, second_component_recovery, Fin.cons_zero,
      Fin.tail_cons]

theorem weight_split_tail (p : ℕ) (b : grid_index_type (const_fin_fun 2 (m + 1))) :
    weighted_finsupp_weight_witt_vector_weighted_frobenius p m b = ratio_mod_p p (Fin.tail (component_extraction_at b 0)) + ratio_mod_p p (Fin.tail (component_extraction_at b 1)) := by
  rw [weighted_finsupp_weight_witt_vector_weighted_frobenius, finsupp_weight_as_sum_witt_vector_filtration_construction, Fin.sum_univ_two, Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp [ratio_mod_p, Fin.tail, single_entry_row, mul_comm]

theorem total_weight_of_pair (p : ℕ) (c : ℕ) (α : Fin m → ℕ) (c' : ℕ) (α' : Fin m → ℕ) :
    weighted_finsupp_weight_witt_vector_weighted_frobenius p m (pair_of_cons_construction c α c' α') = ratio_mod_p p α + ratio_mod_p p α' := by
  rw [weight_split_tail, first_component_recovery, second_component_recovery, Fin.tail_cons,
    Fin.tail_cons]

theorem frame_sum_formula (p : ℕ) (hp : p ≠ 0) (ω : Fin 2 → ℝ) (b : grid_index_type (const_fin_fun 2 (m + 1))) :
    field_extension_degree p ω b = (ω 0 * level_weight p b 0 + ω 1 * level_weight p b 1) / (p : ℝ) ^ m := by
  have hp' : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hp
  rw [field_extension_degree, finsupp_weight_as_sum_witt_vector_filtration_construction, eval_as_polynomial_sum, eval_as_polynomial_sum, Fin.sum_univ_two]
  simp only [monomial_weight, const_fin_fun, single_entry_row, nsmul_eq_mul]
  push_cast
  rw [add_div, Finset.mul_sum, Finset.mul_sum, Finset.sum_div, Finset.sum_div]
  congr 1 <;> refine Finset.sum_congr rfl fun j _ => ?_ <;> field_simp <;> ring

theorem arithmetic_inequality_bound_witt_vector_pair_decomposition_3 {integral_closure_level_bounds inner_product_form c s u e0 : ℕ} (hcs : c = integral_closure_level_bounds + inner_product_form + s)
    (h : (e0 + 2 + 1) * c < (e0 + 2 - 1) * integral_closure_level_bounds + (c + u)) : integral_closure_level_bounds + (e0 + 2) * (inner_product_form + s) < u := by
  subst hcs
  simp only [Nat.add_succ_sub_one] at h
  nlinarith

section Linear
variable {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}

private theorem monomial_scalar_mul (a : grid_index_type dep) (t : K) : monomial a t = t • monomial a 1 := by
  rw [smul_monomial, smul_eq_mul, mul_one]

theorem linear_map_monomial_sum_coeff {A : Type*} (f : computable_with_exp_bound K dep →ₗ[K] computable_with_exp_bound K dep) (u : A →₀ K) (g : A → grid_index_type dep)
    (b : grid_index_type dep) :
    (f (u.sum fun a t => monomial (g a) t)).coeff b =
      u.sum fun a t => t * (f (monomial (g a) 1)).coeff b := by
  simp only [Finsupp.sum, map_sum, coeff_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [monomial_scalar_mul, map_smul, coeff_smul, smul_eq_mul]

theorem support_of_image_bounded (f : computable_with_exp_bound K dep →ₗ[K] computable_with_exp_bound K dep) (Q : computable_with_exp_bound K dep) {b : grid_index_type dep}
    (hb : b ∈ (f Q).support) : ∃ a ∈ Q.support, b ∈ (f (monomial a 1)).support := by
  rw [mem_support_iff, Q.as_sum, map_sum, coeff_sum] at hb
  obtain ⟨a, ha, kernel_nonzero⟩ := Finset.exists_ne_zero_of_sum_ne_zero hb
  rw [monomial_scalar_mul, map_smul, coeff_smul, smul_eq_mul] at kernel_nonzero
  exact ⟨a, ha, mem_support_iff.2 (right_ne_zero_of_mul kernel_nonzero)⟩

end Linear

private def pair_element_from_triple (p N : ℕ) (x : ℕ × (Fin m → ℕ) × (Fin m → ℕ)) : grid_index_type (const_fin_fun 2 (m + 1)) :=
  pair_of_cons_construction x.1 x.2.1 (N * p ^ m - x.1 - digit_value p x.2.1 - digit_value p x.2.2) x.2.2

private def shifted_pair_element (p D i N : ℕ) (x : (ℕ × ℕ) × (Fin m → ℕ) × (Fin m → ℕ)) :
    grid_index_type (const_fin_fun 2 (m + 1)) :=
  pair_of_cons_construction (D * p ^ m + i * p ^ m + x.1.2) x.2.1
    (N * p ^ m - (D * p ^ m + i * p ^ m + x.1.2) - digit_value p x.2.2) x.2.2

private def step_three (p m D i : ℕ) {q : ℕ} (c : Fin q × (main_arithmetic_geometry_results p m D i ⊕ cross_term_type p m D i)) : ℕ :=
  Sum.elim (fun x => ratio_mod_p p x.1.2.1 + ratio_mod_p p x.1.2.2) (fun x => ratio_mod_p p x.1.2.1 + ratio_mod_p p x.1.2.2)
    c.2

private def matrix_coefficient_evaluation (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (m D i N : ℕ) {q : ℕ}
    (B' : Fin q → Matrix (Fin 2) (Fin 2) (WittVector p K))
    (c : Fin q × (main_arithmetic_geometry_results p m D i ⊕ cross_term_type p m D i)) (a : variable_type_a p m N) : K :=
  Sum.elim
    (fun x => (pc_pr_decomposition p K m (B' c.1) (monomial (pair_element_from_triple p N a.1) 1)).coeff (pair_element_from_triple p N x.1))
    (fun x => (adjoin_subalgebra p K m (x.1.1.1 + 2) (pc_pr_decomposition p K m (B' c.1)
      (monomial (pair_element_from_triple p N a.1) 1))).coeff (shifted_pair_element p D i N x.1)) c.2

private theorem sum_bound_pair_vs_full (h_factorization_4 : main_combinatorial_inequality) {p m q D i N : ℕ} {T : ℝ} (hp : 2 ≤ p)
    (hq : 2 ≤ q) (hT : 0 < T) (hm : 1 ≤ m) (hi : 1 ≤ i) (sieve_card_bound : parameter_constraints_main_result_estimates q m D i N T) :
    ∑' c : Fin q × (main_arithmetic_geometry_results p m D i ⊕ cross_term_type p m D i), boltzmann_factor p m T ^ step_three p m D i c <
      ∑' a : variable_type_a p m N, boltzmann_factor p m T ^ (ratio_mod_p p a.1.2.1 + ratio_mod_p p a.1.2.2) := by
  refine lt_of_eq_of_lt ?_ (h_factorization_4 q p m D i N T hq hp hT hm hi sieve_card_bound)
  rw [ENNReal.tsum_prod', tsum_congr fun _ => Summable.tsum_sum ENNReal.summable ENNReal.summable]
  simp only [step_three, Sum.elim_inl, Sum.elim_inr, tsum_fintype, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]

private theorem nonzero_coefficient_weight_bound (hframe : frame_support_weight_bound_witt_vector_weighted_frobenius_2) (eventually_near_zero : frame_step_component_bound_witt_vector_weighted_frobenius_2) {p : ℕ}
    [Fact p.Prime] {K : Type} [Field K] [CharP K p] {D i N q : ℕ}
    (B' : Fin q → Matrix (Fin 2) (Fin 2) (WittVector p K))
    (c : Fin q × (main_arithmetic_geometry_results p m D i ⊕ cross_term_type p m D i)) (a : variable_type_a p m N)
    (h : matrix_coefficient_evaluation p K m D i N B' c a ≠ 0) :
    step_three p m D i c ≤ ratio_mod_p p a.1.2.1 + ratio_mod_p p a.1.2.2 := by
  obtain ⟨v, x | x⟩ := c
  · have hx := (hframe p K m (B' v) _ _ (mem_support_iff.2 h)).2
    simpa only [step_three, Sum.elim_inl, pair_element_from_triple, total_weight_of_pair] using hx
  · obtain ⟨b, hb, hx⟩ :=
      support_of_image_bounded (adjoin_subalgebra p K m (x.1.1.1 + 2)).toLinearMap _ (mem_support_iff.2 h)
    have hx' := ((eventually_near_zero p K m (x.1.1.1 + 2) b).1 _ hx).2.2.trans (hframe p K m (B' v) _ b hb).2
    simpa only [step_three, Sum.elim_inr, pair_element_from_triple, shifted_pair_element, total_weight_of_pair] using hx'

section Poly
variable {K : Type} [Field K] {p N : ℕ}

private def lift_finsupp_to_monomial_sum (p N : ℕ) (u : variable_type_a p m N →₀ K) : computable_with_exp_bound K (const_fin_fun 2 (m + 1)) :=
  u.sum fun a t => monomial (pair_element_from_triple p N a.1) t

private theorem embedding_injective_witt_vector_pair_decomposition :
    Function.Injective fun a : variable_type_a p m N => pair_element_from_triple p N a.1 := by
  intro a a' h
  have h0 := congrArg (fun b => component_extraction_at b 0) h
  have h1 := congrArg (fun b => component_extraction_at b 1) h
  simp only [pair_element_from_triple, first_component_recovery, second_component_recovery, Fin.cons_inj]
    at h0 h1
  exact Subtype.ext (Prod.ext h0.1 (Prod.ext h0.2 h1.2))

private theorem coeff_of_mapped_finsupp (u : variable_type_a p m N →₀ K) (a : variable_type_a p m N) :
    (lift_finsupp_to_monomial_sum p N u).coeff (pair_element_from_triple p N a.1) = u a := by
  rw [lift_finsupp_to_monomial_sum, Finsupp.sum, coeff_sum, Finset.sum_eq_single a]
  · simp [coeff_monomial]
  · exact fun a' _ kernel_nonzero => by simp [coeff_monomial, embedding_injective_witt_vector_pair_decomposition.ne kernel_nonzero]
  · exact fun ha => by simp [Finsupp.notMem_support_iff.1 ha]

private theorem mapped_finsupp_nonzero {u : variable_type_a p m N →₀ K} (hu : u ≠ 0) : lift_finsupp_to_monomial_sum p N u ≠ 0 := by
  obtain ⟨a, ha⟩ : ∃ a, u a ≠ 0 := by simpa using DFunLike.ne_iff.1 hu
  intro h
  exact ha (by simpa [h] using (coeff_of_mapped_finsupp u a).symm)

private theorem support_sum_equals_np_m {u : variable_type_a p m N →₀ K} {b : grid_index_type (const_fin_fun 2 (m + 1))}
    (hb : b ∈ (lift_finsupp_to_monomial_sum p N u).support) : level_weight p b 0 + level_weight p b 1 = N * p ^ m := by
  rw [mem_support_iff, lift_finsupp_to_monomial_sum, Finsupp.sum, coeff_sum] at hb
  obtain ⟨a, -, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero hb
  obtain rfl : pair_element_from_triple p N a.1 = b := by
    by_contra kernel_nonzero
    exact ha (by simp [coeff_monomial, kernel_nonzero])
  obtain ⟨h0, h1⟩ := digit_sum_of_pair p a.1.1 a.1.2.1
    (N * p ^ m - a.1.1 - digit_value p a.1.2.1 - digit_value p a.1.2.2) a.1.2.2
  rw [pair_element_from_triple, h0, h1]
  have := a.2
  omega

end Poly

section Bounds
variable {K : Type} [Field K] {p D i N : ℕ} {Q : computable_with_exp_bound K (const_fin_fun 2 (m + 1))}

private theorem mem_module_from_support_condition [Fact p.Prime]
    (hiso : ∀ b ∈ Q.support, level_weight p b 0 + level_weight p b 1 = N * p ^ m) : Q ∈ weight_eq_submodule p _ K 1 N := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  refine mem_valuation_set_iff_val_eq.2 fun b hb => ?_
  have h : (level_weight p b 0 : ℝ) + level_weight p b 1 = N * (p : ℝ) ^ m := by exact_mod_cast hiso b hb
  have hp' : (p : ℝ) ^ m ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hp)
  rw [frame_sum_formula p hp, Pi.one_apply, Pi.one_apply, one_mul, one_mul, h, mul_div_cancel_right₀ _ hp']

private theorem lower_bound_on_support_valuation (hiso : ∀ b ∈ Q.support, level_weight p b 0 + level_weight p b 1 = N * p ^ m)
    (ideal_restriction_norm_bound : ∀ x : main_arithmetic_geometry_results p m D i, Q.coeff (pair_element_from_triple p N x.1) = 0) :
    ∀ b ∈ Q.support, (D + i) * p ^ m ≤ level_weight p b 0 := by
  intro b hb
  by_contra hlt
  push Not at hlt
  have hbt := hiso b hb
  rw [eval_split_head_tail] at hlt
  have h0 := ideal_restriction_norm_bound ⟨(component_extraction_at b 0 0, Fin.tail (component_extraction_at b 0), Fin.tail (component_extraction_at b 1)), hlt⟩
  have hc' : N * p ^ m - component_extraction_at b 0 0 - digit_value p (Fin.tail (component_extraction_at b 0)) -
      digit_value p (Fin.tail (component_extraction_at b 1)) = component_extraction_at b 1 0 := by
    rw [eval_split_head_tail, eval_split_head_tail] at hbt
    omega
  rw [pair_element_from_triple, pair_encode_decode b rfl hc'] at h0
  exact (mem_support_iff.1 hb) h0

private theorem mem_module_from_valuation_bound [Fact p.Prime]
    (ideal_restriction_norm_bound : ∀ b ∈ Q.support, (D + i) * p ^ m ≤ level_weight p b 0) : Q ∈ weight_ge_submodule_graded_ideal_witt_constructions_2 p _ K (indicator_function_graded_ideal_witt_constructions {0}) (D + i) := by
  have hp : p.Prime := Fact.out
  refine mem_closed_superlevel_iff.2 fun b hb => ?_
  rw [frame_sum_formula p hp.ne_zero, le_div_iff₀ (pow_pos (Nat.cast_pos.2 hp.pos) m)]
  simp only [indicator_function_graded_ideal_witt_constructions, Fin.isValue, Finset.mem_singleton, ↓reduceIte, one_mul, one_ne_zero, zero_mul,
    add_zero]
  exact_mod_cast ideal_restriction_norm_bound b hb

private theorem coeff_vanishing_iterated (eventually_near_zero : frame_step_component_bound_witt_vector_weighted_frobenius_2) [Fact p.Prime] [CharP K p]
    (hiso : ∀ b ∈ Q.support, level_weight p b 0 + level_weight p b 1 = N * p ^ m)
    (ideal_restriction_norm_bound : ∀ b ∈ Q.support, (D + i) * p ^ m ≤ level_weight p b 0)
    (degree_bound_eq_2 : ∀ x : cross_term_type p m D i, (adjoin_subalgebra p K m (x.1.1.1 + 2) Q).coeff (shifted_pair_element p D i N x.1) = 0)
    {e : ℕ} (he : 1 ≤ e) : support_weight_condition p K m e ((e - 1) * (D * p ^ m)) Q := by
  intro b hb
  obtain ⟨a, ha, hb'⟩ := support_of_image_bounded (adjoin_subalgebra p K m e).toLinearMap _ hb
  obtain ⟨hc, h1, -⟩ := (eventually_near_zero p K m e a).1 b hb'
  rcases Nat.lt_or_ge e 2 with e2_intertwining | e2_intertwining
  · obtain rfl : e = 1 := by omega
    simpa using (eventually_near_zero p K m 1 a).2 b hb'
  · obtain ⟨e0, rfl⟩ : ∃ e0, e = e0 + 2 := ⟨e - 2, by omega⟩
    have hlo : D * p ^ m + i * p ^ m ≤ level_weight p a 0 := by
      rw [← add_mul]
      exact ideal_restriction_norm_bound a ha
    have hia := hiso a ha
    rw [← binary_tree_zero_index] at hc ⊢
    obtain ⟨s, hs⟩ : ∃ s, component_extraction_at b 0 0 = D * p ^ m + i * p ^ m + s :=
      ⟨level_weight p a 0 - (D * p ^ m + i * p ^ m), by rw [hc]; omega⟩
    by_contra hlt
    push Not at hlt
    rw [eval_split_head_tail p b 0] at hlt
    have h0 := degree_bound_eq_2 ⟨((e0, s), Fin.tail (component_extraction_at b 0), Fin.tail (component_extraction_at b 1)), arithmetic_inequality_bound_witt_vector_pair_decomposition_3 hs hlt⟩
    have hb1 := eval_split_head_tail p b 1
    have hc' : N * p ^ m - (D * p ^ m + i * p ^ m + s) - digit_value p (Fin.tail (component_extraction_at b 1)) =
        component_extraction_at b 1 0 := by
      omega
    rw [shifted_pair_element, pair_encode_decode b hs.symm hc'] at h0
    exact (mem_support_iff.1 hb) h0

end Bounds

end witt_vector_pair_decomposition

open witt_vector_pair_decomposition

theorem chain_implication_first_main : chain_implication_first := by
  intro h_factorization_4 hframe eventually_near_zero p _ K _ _ m q D i N T B' hq hT hm hi sieve_card_bound
  have hp : p.Prime := Fact.out
  obtain ⟨u, hu0, hu⟩ := valuation_weight_filtration.linear_dependence_bounded_degree (k := K)
    (fun a : variable_type_a p m N => ratio_mod_p p a.1.2.1 + ratio_mod_p p a.1.2.2) (step_three p m D i)
    (ENNReal.ofReal_pos.2 (Real.exp_pos _)) (lt_one_witt_vector_weighted_frobenius_3 hp.two_le hT)
    (sum_bound_pair_vs_full h_factorization_4 hp.two_le hq hT hm hi sieve_card_bound) (matrix_coefficient_evaluation p K m D i N B')
    (nonzero_coefficient_weight_bound hframe eventually_near_zero B')
  have hiso : ∀ v, ∀ b ∈ (pc_pr_decomposition p K m (B' v) (lift_finsupp_to_monomial_sum p N u)).support,
      level_weight p b 0 + level_weight p b 1 = N * p ^ m := by
    intro v b hb
    obtain ⟨a, ha, hb⟩ := support_of_image_bounded (pc_pr_decomposition p K m (B' v)).toLinearMap _ hb
    rw [(hframe p K m (B' v) a b hb).1]
    exact support_sum_equals_np_m ha
  have ideal_restriction_norm_bound v := lower_bound_on_support_valuation (hiso v) fun x =>
    (linear_map_monomial_sum_coeff (pc_pr_decomposition p K m (B' v)).toLinearMap u _ _).trans (hu (v, .inl x))
  refine ⟨lift_finsupp_to_monomial_sum p N u, mapped_finsupp_nonzero hu0,
    mem_module_from_support_condition fun b => support_sum_equals_np_m,
    fun v => ⟨mem_module_from_valuation_bound (ideal_restriction_norm_bound v), fun e he => ?_⟩⟩
  refine coeff_vanishing_iterated eventually_near_zero (hiso v) (ideal_restriction_norm_bound v) (fun x => ?_) he
  exact (linear_map_monomial_sum_coeff ((adjoin_subalgebra p K m (x.1.1.1 + 2)).comp (pc_pr_decomposition p K m (B' v))).toLinearMap u _
    _).trans (hu (v, .inr x))

end bounded_height_framework.witt_vector_weighted_frobenius
