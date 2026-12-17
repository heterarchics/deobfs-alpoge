module
public import Proofs.hilbert_iancu_lattice_data
import Proofs.adjoin_integral_degree

@[expose] public section

noncomputable section

open Polynomial IntermediateField Module
open scoped Polynomial.Bivariate

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

variable {κ : Type} [Fintype κ] {N n m : ℕ} {k K : Type} [Field k] [Field K] [Algebra k K] {L : hilbert_iancu_data κ k}
  {t : hilbert_iancu_auxiliary_data κ N k} {x y : K}

omit [Fintype κ] in
private theorem hilbert_iancu_data.of_s_eq_c (L : hilbert_iancu_data κ k) (x : K) :
    L.mv_polynomial_var_image x = algebraMap k K L.ring_component * (aeval x L.π - algebraMap k K L.b) := by
  rw [hilbert_iancu_data.mv_polynomial_var_image, hilbert_iancu_data.shifted_branch_polynomial, map_mul, map_sub, aeval_C, aeval_C]

omit [Fintype κ] in
private theorem hilbert_iancu_data.good_pair_condition_lattice_auxiliary_polynomial.aeval_linear_polynomial_identity (hL : L.good_pair_condition_lattice_auxiliary_polynomial n m) (x : K) :
    aeval x L.π = aeval (L.mv_polynomial_var_image x) (C L.ρ * X + C L.b) := by
  rw [map_add, map_mul, aeval_C, aeval_C, aeval_X, hilbert_iancu_data.of_s_eq_c, ← mul_assoc, ← map_mul, hL.unit,
    map_one, one_mul, sub_add_cancel]

omit [Fintype κ] in
theorem hilbert_iancu_data.good_pair_condition_lattice_auxiliary_polynomial.adjoin_generates_field (hL : L.good_pair_condition_lattice_auxiliary_polynomial n m) (x : K) : k⟮L.mv_polynomial_var_image x⟯ = k⟮aeval x L.π⟯ := by
  refine le_antisymm ((adjoin_simple_le_iff).2 ?_) ((adjoin_simple_le_iff).2 ?_)
  · rw [hilbert_iancu_data.of_s_eq_c]
    exact mul_mem (IntermediateField.algebraMap_mem _ _) (sub_mem (mem_adjoin_simple_self k _) (IntermediateField.algebraMap_mem _ _))
  · rw [hL.aeval_linear_polynomial_identity, map_add, map_mul, aeval_C, aeval_C, aeval_X]
    exact add_mem (mul_mem (IntermediateField.algebraMap_mem _ _) (mem_adjoin_simple_self k _)) (IntermediateField.algebraMap_mem _ _)

omit [Fintype κ] in
theorem hilbert_iancu_data.good_pair_condition_lattice_auxiliary_polynomial.transcendental_aeval (hL : L.good_pair_condition_lattice_auxiliary_polynomial n m) (hm : 0 < m) (h : transcendental_pair_structure x y L.G) :
    Transcendental k (L.mv_polynomial_var_image x) := by
  have H := h.transcendental_aeval_pi hm hL.coeff_one_degree_le_2
  rw [hL.aeval_linear_polynomial_identity x] at H
  exact (transcendental_aeval_iff.1 H).1

omit [Fintype κ] in
theorem hilbert_iancu_data.good_pair_condition_lattice_auxiliary_polynomial.finrank_adjoin_simple_gen_eq_nm (hL : L.good_pair_condition_lattice_auxiliary_polynomial n m) (hn : 0 < n) (hm : 0 < m)
    (h : transcendental_pair_structure x y L.G) : finrank k⟮L.mv_polynomial_var_image x⟯ K = n * m := by
  rw [hL.adjoin_generates_field x]
  exact h.finrank_adjoin_mul_degree hL.coeff_one_degree_le hn hm hL.coeff_one_degree_le_2

private theorem trace_eq_of_intermediate_field_eq_linear_recurrence_and_polynomial_bounds {M M' : IntermediateField k K} (e : M = M') (v : K) :
    algebraMap M K (Algebra.trace M K v) = algebraMap M' K (Algebra.trace M' K v) := by
  subst e
  rfl

omit [Fintype κ] in
private theorem hilbert_iancu_data.equiv_iff_truncate_eq (h : transcendental_pair_structure x y L.G) (hD : aeval (L.mv_polynomial_var_image x) L.D ≠ 0) {e : ℕ}
    {χ : k[X][Y]} (hχ : coeff_one_and_degree_le e χ) (c : κ) :
    L.G ∣ ∑ j ∈ Finset.range (e + 1), C ((χ.coeff j).comp L.shifted_branch_polynomial) * L.num c ^ j *
      C (L.D.comp L.shifted_branch_polynomial) ^ (L.wt c * (e - j)) ↔ aevalAeval (L.mv_polynomial_var_image x) (L.gen_element_of_index_schanuel_main_existence x y c) χ = 0 := by
  have hypothesis_name : aeval x L.shifted_branch_polynomial = L.mv_polynomial_var_image x := rfl
  rw [← h.aeval_eq_zero_iff_fixed_point]
  conv_rhs => rw [as_sum_range_C_mul_X_pow' χ (Nat.lt_succ_of_le hχ.2)]
  simp only [map_sum, map_mul, map_pow, aevalAeval_C, aevalAeval_Y, aeval_comp, hypothesis_name]
  suffices hs : (∑ j ∈ Finset.range (e + 1), aeval (L.mv_polynomial_var_image x) (χ.coeff j) * aevalAeval x y (L.num c) ^ j *
      aeval (L.mv_polynomial_var_image x) L.D ^ (L.wt c * (e - j))) = aeval (L.mv_polynomial_var_image x) L.D ^ (L.wt c * e) *
      ∑ j ∈ Finset.range (e + 1), aeval (L.mv_polynomial_var_image x) (χ.coeff j) * L.gen_element_of_index_schanuel_main_existence x y c ^ j by
    rw [hs, mul_eq_zero, or_iff_right (pow_ne_zero _ hD)]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have poly_subst_rename : j ≤ e := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  have hw : L.wt c * e = L.wt c * (e - j) + L.wt c * j := by rw [← mul_add, Nat.sub_add_cancel poly_subst_rename]
  have h_deriv_bound_5 : aeval (L.mv_polynomial_var_image x) L.D ^ (L.wt c * j) ≠ 0 := pow_ne_zero _ hD
  rw [hilbert_iancu_data.gen_element_of_index_schanuel_main_existence, div_pow, ← pow_mul, hw, pow_add]
  field_simp

private theorem hilbert_iancu_data.product_formula_linear_recurrence_and_polynomial_bounds (x y : K) (γ : κ → Fin N) :
    ∏ c, L.gen_element_of_index_schanuel_main_existence x y c ^ (γ c : ℕ) = aevalAeval x y (∏ c, L.num c ^ (γ c : ℕ)) /
      aeval (L.mv_polynomial_var_image x) L.D ^ (∑ c, L.wt c * (γ c : ℕ)) := by
  simp only [hilbert_iancu_data.gen_element_of_index_schanuel_main_existence, div_pow, ← pow_mul, Finset.prod_div_distrib, map_prod, map_pow,
    Finset.prod_pow_eq_pow_sum]

private theorem hilbert_iancu_data.trace_product_formula_linear_recurrence_and_polynomial_bounds_2 (hL : L.good_pair_condition_lattice_auxiliary_polynomial n m) (hn : 0 < n) (hm : 0 < m)
    (h : transcendental_pair_structure x y L.G) (γ : κ → Fin N) :
    algebraMap k⟮L.mv_polynomial_var_image x⟯ K (Algebra.trace k⟮L.mv_polynomial_var_image x⟯ K (∏ c, L.gen_element_of_index_schanuel_main_existence x y c ^ (γ c : ℕ))) =
      (aeval (L.mv_polynomial_var_image x) L.D ^ (∑ c, L.wt c * (γ c : ℕ)))⁻¹ *
        aeval (L.mv_polynomial_var_image x) ((iterated_coeff_sum n m L.G L.π (∏ c, L.num c ^ (γ c : ℕ))).comp (C L.ρ * X + C L.b)) := by
  have hd : algebraMap k⟮L.mv_polynomial_var_image x⟯ K (aeval (AdjoinSimple.gen k (L.mv_polynomial_var_image x)) L.D ^ (∑ c, L.wt c * (γ c : ℕ))) =
      aeval (L.mv_polynomial_var_image x) L.D ^ (∑ c, L.wt c * (γ c : ℕ)) := by
    rw [map_pow, ← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen]
  conv_lhs => rw [L.product_formula_linear_recurrence_and_polynomial_bounds, div_eq_inv_mul, ← hd, ← map_inv₀, ← Algebra.smul_def, map_smul, smul_eq_mul,
    map_mul, map_inv₀, hd]
  rw [trace_eq_of_intermediate_field_eq_linear_recurrence_and_polynomial_bounds (hL.adjoin_generates_field x), h.trace_composed_adjoin_formula hL.coeff_one_degree_le hn hm hL.coeff_one_degree_le_2, aeval_comp,
    ← hL.aeval_linear_polynomial_identity]

private theorem hilbert_iancu_data.trace_product_iff_polynomial_identity (hL : L.good_pair_condition_lattice_auxiliary_polynomial n m) (hn : 0 < n) (hm : 0 < m) (h : transcendental_pair_structure x y L.G)
    (hD : aeval (L.mv_polynomial_var_image x) L.D ≠ 0) (hT : Transcendental k (L.mv_polynomial_var_image x)) (τ : k[X]) (γ : κ → Fin N) :
    τ * L.D ^ (∑ c, L.wt c * (γ c : ℕ)) =
        (iterated_coeff_sum n m L.G L.π (∏ c, L.num c ^ (γ c : ℕ))).comp (C L.ρ * X + C L.b) ↔
      Algebra.trace k⟮L.mv_polynomial_var_image x⟯ K (∏ c, L.gen_element_of_index_schanuel_main_existence x y c ^ (γ c : ℕ)) =
        aeval (AdjoinSimple.gen k (L.mv_polynomial_var_image x)) τ := by
  rw [← (algebraMap k⟮L.mv_polynomial_var_image x⟯ K).injective.eq_iff, L.trace_product_formula_linear_recurrence_and_polynomial_bounds_2 hL hn hm h γ,
    ← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen, inv_mul_eq_iff_eq_mul₀ (pow_ne_zero _ hD),
    ← map_pow, ← map_mul, (transcendental_iff_injective.1 hT).eq_iff]
  exact ⟨fun e => by rw [← e, mul_comm], fun e => by rw [e, mul_comm]⟩

theorem hilbert_iancu_auxiliary_data.t_property_iff_degree_and_vanishing (hL : L.good_pair_condition_lattice_auxiliary_polynomial n m) (hn : 0 < n) (hm : 0 < m) (h : transcendental_pair_structure x y L.G)
    (hD : L.D ≠ 0) :
    t.triple_lattice_condition L n m ↔ (∀ c, coeff_one_and_degree_le (n * m) (t.χ c)) ∧ t.adjoin_simple_condition (L.mv_polynomial_var_image x) (L.gen_element_of_index_schanuel_main_existence x y) := by
  have hT := hL.transcendental_aeval hm h
  have rep_zero_witness : aeval (L.mv_polynomial_var_image x) L.D ≠ 0 := fun h0 => hD (transcendental_iff.1 hT _ h0)
  constructor
  · intro hc
    exact ⟨hc.monic, fun c => (L.equiv_iff_truncate_eq h rep_zero_witness (hc.monic c) c).1 (hc.eqn c),
      fun γ => (L.trace_product_iff_polynomial_identity hL hn hm h rep_zero_witness hT (t.τ γ) γ).1 (hc.trace γ)⟩
  · rintro ⟨h_nat_degree_bound_3, hh⟩
    exact ⟨h_nat_degree_bound_3, fun c => (L.equiv_iff_truncate_eq h rep_zero_witness (h_nat_degree_bound_3 c) c).2 (hh.eqn c),
      fun γ => (L.trace_product_iff_polynomial_identity hL hn hm h rep_zero_witness hT (t.τ γ) γ).2 (hh.trace γ)⟩

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
