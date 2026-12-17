import Mathlib
import Proofs.cayley_transform_lie_algebra_2
import Proofs.m_classification_level_zero
set_option autoImplicit false
namespace almost_complex_lattice_automorphic.Lie
open Matrix

section
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem root_step_preserves_condition {A : Matrix ι ι ℤ} {ϖ m : ι → ℤ} (h : weight_lattice_closure A ϖ m) (i : ι) (m' : ι → ℤ)
    (e : m + Pi.single i ((ϖ - m ᵥ* A) i) = m') : weight_lattice_closure A ϖ m' := e ▸ weight_lattice_closure.s m i h

theorem single_root_vector_satisfies_condition (A : Matrix ι ι ℤ) (i : ι) : local_solution_data_group_action_analytic_solution A (Pi.single i 1) :=
  ⟨i, 0, weight_lattice_closure.z, by simp⟩

theorem condition_preserved_under_index_relabeling {M : Matrix ι ι ℤ} {X : Matrix κ κ ℤ} (e : ι ≃ κ) (hX : ∀ a b, X (e a) (e b) = M a b)
    {ϖ m : ι → ℤ} (h : weight_lattice_closure M ϖ m) : weight_lattice_closure X (ϖ ∘ e.symm) (m ∘ e.symm) := by
  induction h with
  | z => exact weight_lattice_closure.z
  | s m i h ih =>
    have boolean_component_weight : ∀ j, ((m ∘ e.symm) ᵥ* X) (e j) = (m ᵥ* M) j := by
      intro j
      simp only [vecMul, dotProduct, Function.comp_apply]
      rw [← e.sum_comp]
      simp [hX]
    have key : (m + Pi.single i ((ϖ - m ᵥ* M) i)) ∘ e.symm
        = m ∘ e.symm + Pi.single (e i) ((ϖ ∘ e.symm - (m ∘ e.symm) ᵥ* X) (e i)) := by
      funext a
      obtain ⟨j, rfl⟩ := e.surjective a
      by_cases hj : j = i
      · subst hj; simp [boolean_component_weight]
      · simp [Pi.single_apply, hj, e.injective.ne hj]
    rw [key]; exact weight_lattice_closure.s _ _ ih

theorem weight_preserved_under_index_equiv {M : Matrix ι ι ℤ} {X : Matrix κ κ ℤ} (e : ι ≃ κ) (hX : ∀ a b, X (e a) (e b) = M a b)
    {v : ι → ℤ} (h : local_solution_data_group_action_analytic_solution M v) : local_solution_data_group_action_analytic_solution X (v ∘ e.symm) := by
  obtain ⟨i, m, hm, rfl⟩ := h
  refine ⟨e i, m ∘ e.symm, ?_, ?_⟩
  · have h1 := condition_preserved_under_index_relabeling e hX hm
    have h2 : M i ∘ e.symm = X (e i) := by
      funext a; obtain ⟨j, rfl⟩ := e.surjective a; simp [hX]
    rwa [h2] at h1
  · funext a; obtain ⟨j, rfl⟩ := e.surjective a
    by_cases hj : j = i
    · subst hj; simp
    · simp [Pi.single_apply, hj, e.injective.ne hj]

theorem dot_product_invariant_under_equiv (e : ι ≃ κ) (v μ : κ → ℤ) : (v ∘ e) ⬝ᵥ (μ ∘ e) = v ⬝ᵥ μ := by
  simp only [dotProduct, Function.comp_apply]
  exact e.sum_comp (fun a => v a * μ a)

theorem root_preserved_under_index_equiv {M : Matrix ι ι ℤ} {X : Matrix κ κ ℤ} (e : ι ≃ κ) (hX : ∀ a b, X (e a) (e b) = M a b)
    {μ : κ → ℤ} (h : dominant_weight_condition X μ) : dominant_weight_condition M (μ ∘ e) := by
  intro v boolean_component_weight
  have h1 := h _ (weight_preserved_under_index_equiv e hX boolean_component_weight)
  have h2 : (v ∘ e.symm) ⬝ᵥ μ = v ⬝ᵥ (μ ∘ e) := by
    rw [← dot_product_invariant_under_equiv e (v ∘ e.symm) μ]; simp [Function.comp_def]
  rwa [h2] at h1

theorem ab_property_under_index_equiv {M : Matrix ι ι ℤ} {X : Matrix κ κ ℤ} (e : ι ≃ κ) (hX : ∀ a b, X (e a) (e b) = M a b)
    {𝓜 : Set (ι → ℤ)} {𝓝 : Set (κ → ℤ)} (h_jacobian_homogeneous : ∀ μ ∈ 𝓜, μ ∘ e.symm ∈ 𝓝) (h : Ab X 𝓝) : Ab M 𝓜 := by
  obtain ⟨ϖ, ⟨h0, hW⟩, hT⟩ := h
  refine ⟨ϖ ∘ e, ⟨?_, ?_⟩, ?_⟩
  · intro hz; apply h0; funext a
    simpa using congrFun hz (e.symm a)
  · exact root_preserved_under_index_equiv e (fun a b => by simp [hX]) hW
  · intro μ hμ m m' hm hm'
    have e1 : (ϖ ∘ e) ∘ e.symm = ϖ := by funext a; simp
    have h1 := condition_preserved_under_index_relabeling e hX hm
    have h2 := condition_preserved_under_index_relabeling e hX hm'
    rw [e1] at h1 h2
    have t := hT _ (h_jacobian_homogeneous μ hμ) _ _ h1 h2
    have e2 : (m ∘ e.symm - m' ∘ e.symm) ⬝ᵥ (μ ∘ e.symm) = (m - m') ⬝ᵥ μ := by
      rw [← dot_product_invariant_under_equiv e.symm (m - m') μ]; rfl
    rwa [e2] at t
end

open CartanMatrix

theorem g2_no_nonzero_roots (μ : Fin 2 → ℤ) (h : dominant_weight_condition G₂ μ) : μ = 0 := by
  have s0 := h _ (single_root_vector_satisfies_condition G₂ 0)
  have s1 := h _ (single_root_vector_satisfies_condition G₂ 1)
  have height_zero_real := h ![2, 3] ⟨0, ![-1, -3], root_step_preserves_condition (root_step_preserves_condition (weight_lattice_closure.z) 1 ![0, -3] (by decide)) 0 ![-1, -3] (by decide), by decide⟩
  have r1 := h ![1, 3] ⟨0, ![0, -3], root_step_preserves_condition (weight_lattice_closure.z) 1 ![0, -3] (by decide), by decide⟩
  simp only [dotProduct, Fin.sum_univ_succ, Fin.sum_univ_zero, abs_le] at s0 s1 height_zero_real r1
  simp at s0 s1 height_zero_real r1
  obtain ⟨z0, integer_matrix_one⟩ : μ 0 = 0 ∧ μ 1 = 0 := by
    rcases (show μ 0 = -1 ∨ μ 0 = 0 ∨ μ 0 = 1 by omega) with index_three | index_three | index_three <;>
    rcases (show μ 1 = -1 ∨ μ 1 = 0 ∨ μ 1 = 1 by omega) with bound_iterated | bound_iterated | bound_iterated <;>
    omega
  funext j
  fin_cases j <;> simp [z0, integer_matrix_one]

theorem f4_no_nonzero_roots (μ : Fin 4 → ℤ) (h : dominant_weight_condition F₄ μ) : μ = 0 := by
  have s0 := h _ (single_root_vector_satisfies_condition F₄ 0)
  have s1 := h _ (single_root_vector_satisfies_condition F₄ 1)
  have s2 := h _ (single_root_vector_satisfies_condition F₄ 2)
  have cancellation_mod_three := h _ (single_root_vector_satisfies_condition F₄ 3)
  have height_zero_real := h ![1, 3, 4, 2] ⟨0, ![0, -3, -4, -2], root_step_preserves_condition (root_step_preserves_condition (root_step_preserves_condition (root_step_preserves_condition (root_step_preserves_condition (root_step_preserves_condition (weight_lattice_closure.z) 1 ![0, -1, 0, 0] (by decide)) 2 ![0, -1, -2, 0] (by decide)) 1 ![0, -2, -2, 0] (by decide)) 3 ![0, -2, -2, -2] (by decide)) 2 ![0, -2, -4, -2] (by decide)) 1 ![0, -3, -4, -2] (by decide), by decide⟩
  have r1 := h ![2, 3, 4, 2] ⟨0, ![-1, -3, -4, -2], root_step_preserves_condition (root_step_preserves_condition (root_step_preserves_condition (root_step_preserves_condition (root_step_preserves_condition (root_step_preserves_condition (root_step_preserves_condition (weight_lattice_closure.z) 1 ![0, -1, 0, 0] (by decide)) 2 ![0, -1, -2, 0] (by decide)) 1 ![0, -2, -2, 0] (by decide)) 3 ![0, -2, -2, -2] (by decide)) 2 ![0, -2, -4, -2] (by decide)) 1 ![0, -3, -4, -2] (by decide)) 0 ![-1, -3, -4, -2] (by decide), by decide⟩
  have r2 := h ![1, 2, 4, 2] ⟨0, ![0, -2, -4, -2], root_step_preserves_condition (root_step_preserves_condition (root_step_preserves_condition (root_step_preserves_condition (root_step_preserves_condition (weight_lattice_closure.z) 1 ![0, -1, 0, 0] (by decide)) 2 ![0, -1, -2, 0] (by decide)) 1 ![0, -2, -2, 0] (by decide)) 3 ![0, -2, -2, -2] (by decide)) 2 ![0, -2, -4, -2] (by decide), by decide⟩
  have minimum_exponential_sum_implies_zero_derivative := h ![1, 2, 2, 2] ⟨0, ![0, -2, -2, -2], root_step_preserves_condition (root_step_preserves_condition (root_step_preserves_condition (root_step_preserves_condition (weight_lattice_closure.z) 1 ![0, -1, 0, 0] (by decide)) 2 ![0, -1, -2, 0] (by decide)) 1 ![0, -2, -2, 0] (by decide)) 3 ![0, -2, -2, -2] (by decide), by decide⟩
  have fin24_to_fin4_integer_table := h ![1, 1, 2, 2] ⟨0, ![0, -1, -2, -2], root_step_preserves_condition (root_step_preserves_condition (root_step_preserves_condition (weight_lattice_closure.z) 1 ![0, -1, 0, 0] (by decide)) 2 ![0, -1, -2, 0] (by decide)) 3 ![0, -1, -2, -2] (by decide), by decide⟩
  have etale_lifting_2 := h ![0, 1, 2, 2] ⟨1, ![0, 0, -2, -2], root_step_preserves_condition (root_step_preserves_condition (weight_lattice_closure.z) 2 ![0, 0, -2, 0] (by decide)) 3 ![0, 0, -2, -2] (by decide), by decide⟩
  have invariant_poly_extension := h ![1, 2, 2, 0] ⟨0, ![0, -2, -2, 0], root_step_preserves_condition (root_step_preserves_condition (root_step_preserves_condition (weight_lattice_closure.z) 1 ![0, -1, 0, 0] (by decide)) 2 ![0, -1, -2, 0] (by decide)) 1 ![0, -2, -2, 0] (by decide), by decide⟩
  have valuation_growth_bound := h ![1, 1, 2, 0] ⟨0, ![0, -1, -2, 0], root_step_preserves_condition (root_step_preserves_condition (weight_lattice_closure.z) 1 ![0, -1, 0, 0] (by decide)) 2 ![0, -1, -2, 0] (by decide), by decide⟩
  have jacobian_wronskian_descent := h ![0, 1, 2, 0] ⟨1, ![0, 0, -2, 0], root_step_preserves_condition (weight_lattice_closure.z) 2 ![0, 0, -2, 0] (by decide), by decide⟩
  have h_aux_result_5 := h ![1, 1, 0, 0] ⟨0, ![0, -1, 0, 0], root_step_preserves_condition (weight_lattice_closure.z) 1 ![0, -1, 0, 0] (by decide), by decide⟩
  simp only [dotProduct, Fin.sum_univ_succ, Fin.sum_univ_zero, abs_le] at s0 s1 s2 cancellation_mod_three height_zero_real r1 r2 minimum_exponential_sum_implies_zero_derivative fin24_to_fin4_integer_table etale_lifting_2 invariant_poly_extension valuation_growth_bound jacobian_wronskian_descent h_aux_result_5
  simp at s0 s1 s2 cancellation_mod_three height_zero_real r1 r2 minimum_exponential_sum_implies_zero_derivative fin24_to_fin4_integer_table etale_lifting_2 invariant_poly_extension valuation_growth_bound jacobian_wronskian_descent h_aux_result_5
  obtain ⟨z0, integer_matrix_one, total_scale, power_p_minus_one_in_closure⟩ : μ 0 = 0 ∧ μ 1 = 0 ∧ μ 2 = 0 ∧ μ 3 = 0 := by
    rcases (show μ 0 = -1 ∨ μ 0 = 0 ∨ μ 0 = 1 by omega) with index_three | index_three | index_three <;>
    rcases (show μ 1 = -1 ∨ μ 1 = 0 ∨ μ 1 = 1 by omega) with bound_iterated | bound_iterated | bound_iterated <;>
    rcases (show μ 2 = -1 ∨ μ 2 = 0 ∨ μ 2 = 1 by omega) with k_leq_R_bound | k_leq_R_bound | k_leq_R_bound <;>
    rcases (show μ 3 = -1 ∨ μ 3 = 0 ∨ μ 3 = 1 by omega) with card_le_two_pow_T | card_le_two_pow_T | card_le_two_pow_T <;>
    omega
  funext j
  fin_cases j <;> simp [z0, integer_matrix_one, total_scale, power_p_minus_one_in_closure]

section bounded_growth_subalgebra
open CartanMatrix

theorem single_vec_mul_matrix_eq_row {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℤ) (i : ι) :
    Pi.single i 1 ᵥ* M = M i := by
  funext j; simp [vecMul, dotProduct, Pi.single_apply]

theorem weight_vector_subtraction_step {ι : Type} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℤ} {v : ι → ℤ}
    (h : local_solution_data_group_action_analytic_solution M v) (k : ι) : local_solution_data_group_action_analytic_solution M (v - Pi.single k ((v ᵥ* M) k)) := by
  obtain ⟨i, m, hm, rfl⟩ := h
  refine ⟨i, _, weight_lattice_closure.s m k hm, ?_⟩
  rw [sub_vecMul, single_vec_mul_matrix_eq_row, sub_sub]

def nat_index_extend {N : ℕ} (v : Fin N → ℤ) (p : ℕ) : ℤ := if h : p < N then v ⟨p, h⟩ else 0

theorem nat_index_extend_agrees {N : ℕ} (v : Fin N → ℤ) (j : Fin N) : v j = nat_index_extend v j.val := by
  simp [nat_index_extend, j.isLt]

theorem nat_index_extend_sum {N : ℕ} (v : Fin N → ℤ) (p : ℕ) :
    ∑ j : Fin N, (if j.val = p then v j else 0) = nat_index_extend v p := by
  unfold nat_index_extend
  split_ifs with h
  · rw [Finset.sum_eq_single_of_mem ⟨p, h⟩ (Finset.mem_univ _)]
    · simp
    · intro b _ hb; simp only [ite_eq_right_iff]; intro hb'; exact absurd (Fin.ext hb') hb
  · apply Finset.sum_eq_zero; intro j _; have := j.isLt
    simp only [ite_eq_right_iff]; intro hj; omega

theorem nat_index_extend_sub_single {N : ℕ} (v : Fin N → ℤ) (k : Fin N) (c : ℤ) (p : ℕ) :
    nat_index_extend (v - Pi.single k c) p = nat_index_extend v p - if p = k.val then c else 0 := by
  have hk := k.isLt
  unfold nat_index_extend
  by_cases h1 : p < N
  · simp [h1, Pi.single_apply, Fin.ext_iff]
  · simp only [h1, dite_false]; rw [if_neg (by omega)]; simp

theorem nat_index_extend_add_single {N : ℕ} (v : Fin N → ℤ) (k : Fin N) (c : ℤ) (p : ℕ) :
    nat_index_extend (v + Pi.single k c) p = nat_index_extend v p + if p = k.val then c else 0 := by
  have hk := k.isLt
  unfold nat_index_extend
  by_cases h1 : p < N
  · simp [h1, Pi.single_apply, Fin.ext_iff]
  · simp only [h1, dite_false]; rw [if_neg (by omega)]; simp

theorem nat_index_extend_interval_indicator {N : ℕ} (s : ℤ) (a b p : ℕ) :
    nat_index_extend (fun j : Fin N => if a ≤ j.val ∧ j.val < b then s else 0) p
      = if a ≤ p ∧ p < b ∧ p < N then s else 0 := by
  unfold nat_index_extend; by_cases h : p < N <;> simp [h]

theorem cartan_matrix_action_formula {N : ℕ} (v : Fin N → ℤ) (k : Fin N) :
    (v ᵥ* A N) k = 2 * nat_index_extend v k.val - (if 0 < k.val then nat_index_extend v (k.val - 1) else 0)
      - nat_index_extend v (k.val + 1) := by
  have e : (v ᵥ* A N) k = ∑ j : Fin N, (2 * (if j.val = k.val then v j else 0)
      - (if 0 < k.val then (if j.val = k.val - 1 then v j else 0) else 0)
      - (if j.val = k.val + 1 then v j else 0)) := by
    simp only [vecMul, dotProduct]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [A, of_apply, Fin.ext_iff]
    split_ifs <;> omega
  have e2 : (∑ j : Fin N, (if 0 < k.val then (if j.val = k.val - 1 then v j else 0) else 0))
      = (if 0 < k.val then nat_index_extend v (k.val - 1) else 0) := by
    by_cases h : 0 < k.val <;> simp [h, nat_index_extend_sum]
  rw [e, Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, nat_index_extend_sum, nat_index_extend_sum, e2]

def is_interval_signal (N : ℕ) (x : ℕ → ℤ) : Prop := ∃ a b : ℕ, ∃ s : ℤ, a < b ∧ b ≤ N ∧ (s = 1 ∨ s = -1) ∧
  ∀ p, x p = if a ≤ p ∧ p < b then s else 0

theorem type_A_single_site_update_preserves {N : ℕ} {x : ℕ → ℤ} (h : is_interval_signal N x) (k : ℕ) (hk : k < N) :
    is_interval_signal N (fun p => x p - if p = k then 2 * x k - (if 0 < k then x (k - 1) else 0) - x (k + 1) else 0) := by
  obtain ⟨a, b, s, hab, h_b_le_n, hs, hx⟩ := h
  simp only [hx]
  by_cases c1 : k + 1 = a
  · exact ⟨a - 1, b, s, by omega, h_b_le_n, hs, fun p => by dsimp only; split_ifs <;> omega⟩
  by_cases c2 : k = b
  · exact ⟨a, b + 1, s, by omega, by omega, hs, fun p => by dsimp only; split_ifs <;> omega⟩
  by_cases abs_le_one_cases : k = a ∧ k + 1 = b
  · exact ⟨a, b, -s, hab, h_b_le_n, by omega, fun p => by dsimp only; split_ifs <;> omega⟩
  by_cases main_result_step_three : k = a
  · exact ⟨a + 1, b, s, by omega, h_b_le_n, hs, fun p => by dsimp only; split_ifs <;> omega⟩
  by_cases linear_bound_coefficient : k + 1 = b
  · exact ⟨a, b - 1, s, by omega, by omega, hs, fun p => by dsimp only; split_ifs <;> omega⟩
  · exact ⟨a, b, s, hab, h_b_le_n, hs, fun p => by dsimp only; split_ifs <;> omega⟩

theorem type_A_vector_to {N : ℕ} {v : Fin N → ℤ} (h : local_solution_data_group_action_analytic_solution (A N) v) : is_interval_signal N (nat_index_extend v) := by
  obtain ⟨i, m, hm, rfl⟩ := h
  induction hm with
  | z =>
    have := i.isLt
    refine ⟨i.val, i.val + 1, 1, by omega, by omega, by omega, fun p => ?_⟩
    unfold nat_index_extend
    by_cases h1 : p < N <;> simp [h1, Pi.single_apply, Fin.ext_iff] <;> (try split_ifs) <;> omega
  | s m k hm ih =>
    have e1 : A N i - m ᵥ* A N = (Pi.single i 1 - m) ᵥ* A N := by rw [sub_vecMul, single_vec_mul_matrix_eq_row]
    rw [e1, ← sub_sub]
    have := type_A_single_site_update_preserves ih k.val k.isLt
    convert this using 1; funext p; rw [nat_index_extend_sub_single, cartan_matrix_action_formula]

def is_step_function_lie_algebra_foundations (N : ℕ) (y : ℕ → ℤ) : Prop := ∃ b ≤ N, ∀ p, y p = if p < b then 1 else 0

theorem step_function_single_site_update {N : ℕ} {y : ℕ → ℤ} (h : is_step_function_lie_algebra_foundations N y) (k : ℕ) (hk : k < N) :
    is_step_function_lie_algebra_foundations N (fun p => y p + if p = k then ((if k = 0 then 1 else 0)
      - (2 * y k - (if 0 < k then y (k - 1) else 0) - y (k + 1))) else 0) := by
  obtain ⟨b, hb, hy⟩ := h
  simp only [hy]
  by_cases c1 : k = b
  · exact ⟨b + 1, by omega, fun p => by dsimp only; split_ifs <;> omega⟩
  by_cases c2 : k + 1 = b
  · exact ⟨b - 1, by omega, fun p => by dsimp only; split_ifs <;> omega⟩
  · exact ⟨b, hb, fun p => by dsimp only; split_ifs <;> omega⟩

theorem type_A_first_basis_vector_to_step {N : ℕ} {m : Fin N → ℤ}
    (h : weight_lattice_closure (A N) (fun j : Fin N => if j.val = 0 then 1 else 0) m) : is_step_function_lie_algebra_foundations N (nat_index_extend m) := by
  induction h with
  | z => exact ⟨0, by omega, fun p => by simp [nat_index_extend]⟩
  | s m k hm ih =>
    have := step_function_single_site_update ih k.val k.isLt
    convert this using 1; funext p
    simp only [nat_index_extend_add_single, Pi.sub_apply, cartan_matrix_action_formula]

theorem type_A_interval_vector_base {N : ℕ} (a : ℕ) : ∀ d : ℕ, a + 1 + d ≤ N →
    local_solution_data_group_action_analytic_solution (A N) (fun j : Fin N => if a ≤ j.val ∧ j.val < a + 1 + d then 1 else 0)
  | 0, hN => by
    have := single_root_vector_satisfies_condition (A N) ⟨a, by omega⟩
    convert this using 1; funext j
    simp only [Pi.single_apply, Fin.ext_iff, Fin.val_mk]; split_ifs <;> omega
  | d + 1, hN => by
    have := weight_vector_subtraction_step (type_A_interval_vector_base (N := N) a d (by omega)) ⟨a + 1 + d, by omega⟩
    convert this using 1; funext j
    rw [Pi.sub_apply, cartan_matrix_action_formula]
    simp only [nat_index_extend_interval_indicator, Pi.single_apply, Fin.ext_iff, Fin.val_mk]
    split_ifs <;> omega

theorem type_A_interval_vector {N : ℕ} (a b : ℕ) (hab : a < b) (hb : b ≤ N) :
    local_solution_data_group_action_analytic_solution (A N) (fun j : Fin N => if a ≤ j.val ∧ j.val < b then 1 else 0) := by
  obtain ⟨d, rfl⟩ : ∃ d, b = a + 1 + d := ⟨b - a - 1, by omega⟩
  exact type_A_interval_vector_base a d hb

theorem type_A_set_is_abelian (N : ℕ) (hN : 0 < N) (𝓜 : Set (Fin N → ℤ)) (h_size_bound_12 : ∀ μ ∈ 𝓜, dominant_weight_condition (A N) μ) :
    Ab (A N) 𝓜 := by
  refine ⟨fun j => if j.val = 0 then 1 else 0, ⟨?_, ?_⟩, ?_⟩
  · intro h; have := congrFun h ⟨0, hN⟩; simp at this
  · rw [A_transpose]
    intro v boolean_component_weight
    obtain ⟨a, b, s, hab, h_b_le_n, hs, hx⟩ := type_A_vector_to boolean_component_weight
    simp only [dotProduct, mul_ite, mul_one, mul_zero]
    rw [nat_index_extend_sum, hx, abs_le]; split_ifs <;> omega
  · intro μ hμ m m' hm hm'
    obtain ⟨b, hb, hx⟩ := type_A_first_basis_vector_to_step hm
    obtain ⟨b', hb', hx'⟩ := type_A_first_basis_vector_to_step hm'
    have hM := h_size_bound_12 μ hμ
    rcases lt_trichotomy b' b with hlt | heq | hgt
    · have e : m - m' = fun j : Fin N => if b' ≤ j.val ∧ j.val < b then 1 else 0 := by
        funext j; rw [Pi.sub_apply, nat_index_extend_agrees m, nat_index_extend_agrees m', hx, hx']; split_ifs <;> omega
      rw [e]; exact (le_abs_self _).trans (hM _ (type_A_interval_vector b' b hlt hb))
    · subst heq
      have e : m - m' = 0 := by
        funext j; rw [Pi.sub_apply, nat_index_extend_agrees m, nat_index_extend_agrees m', hx, hx']; simp
      rw [e, zero_dotProduct]; norm_num
    · have e : m - m' = -(fun j : Fin N => if b ≤ j.val ∧ j.val < b' then 1 else 0) := by
        funext j; rw [Pi.sub_apply, Pi.neg_apply, nat_index_extend_agrees m, nat_index_extend_agrees m', hx, hx']
        split_ifs <;> omega
      rw [e, neg_dotProduct]; exact (neg_le_abs _).trans (hM _ (type_A_interval_vector b b' hgt hb'))

end bounded_growth_subalgebra

section carlson_prop
open CartanMatrix

theorem of_nat_function {N : ℕ} (f : ℕ → ℤ) (p : ℕ) :
    nat_index_extend (fun j : Fin N => f j.val) p = if p < N then f p else 0 := by
  unfold nat_index_extend; split_ifs <;> rfl

theorem type_C_matrix_mul_formula {N : ℕ} (v : Fin N → ℤ) (k : Fin N) :
    (v ᵥ* C N) k = 2 * nat_index_extend v k.val - (if 0 < k.val then nat_index_extend v (k.val - 1) else 0)
      - (if k.val + 2 = N then 2 * nat_index_extend v (k.val + 1) else nat_index_extend v (k.val + 1)) := by
  have hk := k.isLt
  have e : (v ᵥ* C N) k = ∑ j : Fin N, (2 * (if j.val = k.val then v j else 0)
      - (if 0 < k.val then (if j.val = k.val - 1 then v j else 0) else 0)
      - (if k.val + 2 = N then 2 else 1) * (if j.val = k.val + 1 then v j else 0)) := by
    simp only [vecMul, dotProduct]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj := j.isLt
    simp only [C, of_apply, Fin.ext_iff]
    split_ifs <;> omega
  have e2 : (∑ j : Fin N, (if 0 < k.val then (if j.val = k.val - 1 then v j else 0) else 0))
      = (if 0 < k.val then nat_index_extend v (k.val - 1) else 0) := by
    by_cases h : 0 < k.val <;> simp [h, nat_index_extend_sum]
  rw [e, Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    nat_index_extend_sum, nat_index_extend_sum, e2]
  split_ifs <;> ring

theorem type_B_matrix_mul_formula {N : ℕ} (v : Fin N → ℤ) (k : Fin N) :
    (v ᵥ* B N) k = 2 * nat_index_extend v k.val
      - (if 0 < k.val then (if k.val + 1 = N then 2 * nat_index_extend v (k.val - 1) else nat_index_extend v (k.val - 1)) else 0)
      - nat_index_extend v (k.val + 1) := by
  have hk := k.isLt
  have e : (v ᵥ* B N) k = ∑ j : Fin N, (2 * (if j.val = k.val then v j else 0)
      - (if 0 < k.val then (if k.val + 1 = N then 2 else 1) * (if j.val = k.val - 1 then v j else 0) else 0)
      - (if j.val = k.val + 1 then v j else 0)) := by
    simp only [vecMul, dotProduct]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj := j.isLt
    simp only [B, of_apply, Fin.ext_iff]
    split_ifs <;> omega
  have e2 : (∑ j : Fin N, (if 0 < k.val then (if k.val + 1 = N then 2 else 1) * (if j.val = k.val - 1 then v j else 0) else 0))
      = (if 0 < k.val then (if k.val + 1 = N then 2 * nat_index_extend v (k.val - 1) else nat_index_extend v (k.val - 1)) else 0) := by
    by_cases h : 0 < k.val
    · simp only [h, if_true]; rw [← Finset.mul_sum, nat_index_extend_sum]; split_ifs <;> ring
    · simp [h]
  rw [e, Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, nat_index_extend_sum, nat_index_extend_sum, e2]

theorem matrix_single_site_update_preserves {N : ℕ} {X : Matrix (Fin N) (Fin N) ℤ} {f g : ℕ → ℤ}
    (h : local_solution_data_group_action_analytic_solution X (fun j : Fin N => f j.val)) (k : Fin N)
    (e : (fun j : Fin N => g j.val) = (fun j : Fin N => f j.val) - Pi.single k (((fun j : Fin N => f j.val) ᵥ* X) k)) :
    local_solution_data_group_action_analytic_solution X (fun j : Fin N => g j.val) := e ▸ weight_vector_subtraction_step h k

def is_bounded_difference (N : ℕ) (y : ℕ → ℤ) : Prop := (∀ p, N ≤ p → y p = 0) ∧
  ∀ p < N, -1 ≤ y p - (if 0 < p then y (p - 1) else 0) ∧ y p - (if 0 < p then y (p - 1) else 0) ≤ 1

theorem bounded_difference_single_site_update {N : ℕ} {y : ℕ → ℤ} (h : is_bounded_difference N y) (k : ℕ) (hk : k < N) :
    is_bounded_difference N (fun p => y p - if p = k then 2 * y k
      - (if 0 < k then (if k + 1 = N then 2 * y (k - 1) else y (k - 1)) else 0) - y (k + 1) else 0) := by
  obtain ⟨hz, hd⟩ := h
  refine ⟨fun p hp => ?_, fun p hp => ?_⟩
  · dsimp only; rw [hz p hp, if_neg (by omega)]; ring
  · dsimp only
    have h2 := hd k hk
    by_cases c1 : p = k
    · subst c1
      by_cases from_membership : p + 1 < N
      · have h3 := hd (p + 1) from_membership
        simp only [Nat.add_sub_cancel, show 0 < p + 1 from by omega, if_true] at h3
        split_ifs at h2 ⊢ <;> omega
      · have h4 := hz (p + 1) (by omega)
        rw [h4]; split_ifs at h2 ⊢ <;> omega
    by_cases c2 : p = k + 1
    · subst c2
      simp only [Nat.add_sub_cancel, show 0 < k + 1 from by omega, if_true]
      split_ifs at h2 ⊢ <;> omega
    · have h1 := hd p hp
      rw [if_neg c1]
      by_cases c0 : 0 < p
      · rw [if_pos c0, if_neg (show p - 1 ≠ k by omega)]; rw [if_pos c0] at h1; omega
      · rw [if_neg c0]; rw [if_neg c0] at h1; omega

theorem type_B_vector_to_bounded_difference {N : ℕ} {v : Fin N → ℤ} (h : local_solution_data_group_action_analytic_solution (B N) v) : is_bounded_difference N (nat_index_extend v) := by
  obtain ⟨i, m, hm, rfl⟩ := h
  induction hm with
  | z =>
    have := i.isLt
    refine ⟨fun p hp => ?_, fun p hp => ?_⟩
    · unfold nat_index_extend; rw [dif_neg (by omega)]
    · have e : ∀ q, nat_index_extend (Pi.single i 1 - 0 : Fin N → ℤ) q = if q = i.val then 1 else 0 := by
        intro q; unfold nat_index_extend
        by_cases h1 : q < N
        · simp [h1, Pi.single_apply, Fin.ext_iff]
        · simp only [h1, dite_false]; rw [if_neg (by omega)]
      rw [e, e]; split_ifs <;> omega
  | s m k hm ih =>
    have e1 : B N i - m ᵥ* B N = (Pi.single i 1 - m) ᵥ* B N := by rw [sub_vecMul, single_vec_mul_matrix_eq_row]
    rw [e1, ← sub_sub]
    have := bounded_difference_single_site_update ih k.val k.isLt
    convert this using 1; funext p; rw [nat_index_extend_sub_single, type_B_matrix_mul_formula]

def is_type_D_or_variant (N : ℕ) (y : ℕ → ℤ) : Prop :=
  (∃ a, a + 1 ≤ N ∧ ∀ p, y p = if p < a then 1 else 0) ∨
  (∃ a, a + 1 ≤ N ∧ ∀ p, y p = (if p < a then 1 else 2) - (if N ≤ p + 1 then 1 else 0) - (if N ≤ p then 1 else 0))

theorem lie_element_modification_preserves_property {N : ℕ} {y : ℕ → ℤ} (h : is_type_D_or_variant N y) (k : ℕ) (hk : k < N) :
    is_type_D_or_variant N (fun p => y p + if p = k then ((if k = 0 then 1 else 0)
      - (2 * y k - (if 0 < k then y (k - 1) else 0)
        - (if k + 2 = N then 2 * y (k + 1) else y (k + 1)))) else 0) := by
  rcases h with ⟨a, ha, hy⟩ | ⟨a, ha, hy⟩
  · have y0_in_domain_X := hy k; have one_le_y_x := hy (k - 1); have y2 := hy (k + 1)
    by_cases c1 : k = a ∧ a + 1 < N
    · exact Or.inl ⟨a + 1, by omega, fun p => by have := hy p; dsimp only; omega⟩
    by_cases c2 : k = a
    · exact Or.inr ⟨a, ha, fun p => by have := hy p; dsimp only; omega⟩
    by_cases abs_le_one_cases : k + 1 = a
    · exact Or.inl ⟨a - 1, by omega, fun p => by have := hy p; dsimp only; omega⟩
    · exact Or.inl ⟨a, ha, fun p => by have := hy p; dsimp only; omega⟩
  · have y0_in_domain_X := hy k; have one_le_y_x := hy (k - 1); have y2 := hy (k + 1)
    by_cases c1 : k + 1 = N ∧ a + 1 = N
    · exact Or.inl ⟨a, ha, fun p => by have := hy p; dsimp only; omega⟩
    by_cases c2 : k + 1 = a
    · exact Or.inr ⟨a - 1, by omega, fun p => by have := hy p; dsimp only; omega⟩
    by_cases abs_le_one_cases : k = a ∧ a + 1 < N
    · exact Or.inr ⟨a + 1, by omega, fun p => by have := hy p; dsimp only; omega⟩
    · exact Or.inr ⟨a, ha, fun p => by have := hy p; dsimp only; omega⟩

theorem maps_to_lie_algebra_foundations {N : ℕ} (hN : 0 < N) {m : Fin N → ℤ}
    (h : weight_lattice_closure (C N) (fun j : Fin N => if j.val = 0 then 1 else 0) m) : is_type_D_or_variant N (nat_index_extend m) := by
  induction h with
  | z => exact Or.inl ⟨0, by omega, fun p => by simp [nat_index_extend]⟩
  | s m k hm ih =>
    have := lie_element_modification_preserves_property ih k.val k.isLt
    convert this using 1; funext p
    simp only [nat_index_extend_add_single, Pi.sub_apply, type_C_matrix_mul_formula]

theorem matrix_row_subtraction_preserves {N : ℕ} {X : Matrix (Fin N) (Fin N) ℤ} {f : ℕ → ℤ} (g : ℕ → ℤ)
    (h : local_solution_data_group_action_analytic_solution X (fun j : Fin N => f j.val)) (k : Fin N)
    (e : ∀ p, p < N → g p = f p - if p = k.val then ((fun j : Fin N => f j.val) ᵥ* X) k else 0) :
    local_solution_data_group_action_analytic_solution X (fun j : Fin N => g j.val) := by
  have := weight_vector_subtraction_step h k
  convert this using 1
  funext j; rw [e j.val j.isLt]; simp [Pi.single_apply, Fin.ext_iff]

theorem pointwise_equality_preserves {N : ℕ} {X : Matrix (Fin N) (Fin N) ℤ} {f : ℕ → ℤ} (g : ℕ → ℤ)
    (h : local_solution_data_group_action_analytic_solution X (fun j : Fin N => f j.val)) (e : ∀ p, p < N → f p = g p) :
    local_solution_data_group_action_analytic_solution X (fun j : Fin N => g j.val) := by
  convert h using 1; funext j; exact (e j.val j.isLt).symm

def indicator_single_index (i p : ℕ) : ℤ := if p = i then 1 else 0

def indicator_interval (a b p : ℕ) : ℤ := if a ≤ p ∧ p < b then 1 else 0

theorem indicator_satisfies_for_cartan {N : ℕ} (X : Matrix (Fin N) (Fin N) ℤ) (i : ℕ) (hi : i < N) :
    local_solution_data_group_action_analytic_solution X (fun j : Fin N => indicator_single_index i j.val) := by
  convert single_root_vector_satisfies_condition X ⟨i, hi⟩ using 1; funext j; simp [indicator_single_index, Pi.single_apply, Fin.ext_iff]

theorem interval_indicator_satisfies_by_induction {N : ℕ} (a : ℕ) : ∀ d : ℕ, a + 2 + d ≤ N →
    local_solution_data_group_action_analytic_solution (C N) (fun j : Fin N => indicator_interval a (a + 1 + d) j.val)
  | 0, hN => pointwise_equality_preserves _ (indicator_satisfies_for_cartan (C N) a (by omega)) (fun p _ => by simp only [indicator_single_index, indicator_interval]; omega)
  | d + 1, hN => matrix_row_subtraction_preserves (N := N) (f := indicator_interval a (a + 1 + d)) _ (interval_indicator_satisfies_by_induction (N := N) a d (by omega)) ⟨a + 1 + d, by omega⟩
      (fun p hp => by rw [type_C_matrix_mul_formula]; simp only [of_nat_function]; simp only [Fin.val_mk, indicator_interval]; omega)

theorem interval_indicator_satisfies {N : ℕ} (a b : ℕ) (hab : a < b) (hb : b + 1 ≤ N) :
    local_solution_data_group_action_analytic_solution (C N) (fun j : Fin N => indicator_interval a b j.val) := by
  obtain ⟨d, rfl⟩ : ∃ d, b = a + 1 + d := ⟨b - a - 1, by omega⟩
  exact interval_indicator_satisfies_by_induction a d (by omega)

def double_indicator_difference (N a b : ℕ) (p : ℕ) : ℤ :=
  (if a ≤ p then 1 else 0) + (if b ≤ p then 1 else 0) - (if N ≤ p + 1 then 1 else 0) - (if N ≤ p then 1 else 0)

theorem double_indicator_base_case {N : ℕ} (hN : 2 ≤ N) : local_solution_data_group_action_analytic_solution (C N) (fun j : Fin N => double_indicator_difference N (N - 2) (N - 1) j.val) :=
  matrix_row_subtraction_preserves (N := N) (f := indicator_single_index (N - 2)) _ (indicator_satisfies_for_cartan (C N) (N - 2) (by omega)) ⟨N - 1, by omega⟩
    (fun p hp => by rw [type_C_matrix_mul_formula]; simp only [of_nat_function]; simp only [Fin.val_mk, double_indicator_difference, indicator_single_index]; omega)

theorem double_indicator_induction_on_d {N : ℕ} : ∀ d : ℕ, d + 2 ≤ N →
    local_solution_data_group_action_analytic_solution (C N) (fun j : Fin N => double_indicator_difference N (N - 2 - d) (N - 1) j.val)
  | 0, hN => pointwise_equality_preserves _ (double_indicator_base_case (N := N) hN) (fun p _ => by simp only [double_indicator_difference, indicator_single_index]; omega)
  | d + 1, hN => matrix_row_subtraction_preserves (N := N) (f := double_indicator_difference N (N - 2 - d) (N - 1)) _ (double_indicator_induction_on_d (N := N) d (by omega)) ⟨N - 2 - (d + 1), by omega⟩
      (fun p hp => by rw [type_C_matrix_mul_formula]; simp only [of_nat_function]; simp only [Fin.val_mk, double_indicator_difference]; omega)

theorem double_indicator_induction_on_d_right {N : ℕ} (a : ℕ) : ∀ d : ℕ, a + 2 + d ≤ N →
    local_solution_data_group_action_analytic_solution (C N) (fun j : Fin N => double_indicator_difference N a (N - 1 - d) j.val)
  | 0, hN => pointwise_equality_preserves _ (double_indicator_induction_on_d (N := N) (N - 2 - a) (by omega)) (fun p _ => by simp only [double_indicator_difference, indicator_single_index]; omega)
  | d + 1, hN => matrix_row_subtraction_preserves (N := N) (f := double_indicator_difference N a (N - 1 - d)) _ (double_indicator_induction_on_d_right (N := N) a d (by omega)) ⟨N - 1 - (d + 1), by omega⟩
      (fun p hp => by rw [type_C_matrix_mul_formula]; simp only [of_nat_function]; simp only [Fin.val_mk, double_indicator_difference]; omega)

theorem double_indicator_equal_args {N : ℕ} : ∀ d : ℕ, d + 1 ≤ N →
    local_solution_data_group_action_analytic_solution (C N) (fun j : Fin N => double_indicator_difference N (N - 1 - d) (N - 1 - d) j.val)
  | 0, hN => pointwise_equality_preserves _ (indicator_satisfies_for_cartan (C N) (N - 1) (by omega)) (fun p _ => by simp only [double_indicator_difference, indicator_single_index]; omega)
  | d + 1, hN => matrix_row_subtraction_preserves (N := N) (f := double_indicator_difference N (N - 1 - d) (N - 1 - d)) _ (double_indicator_equal_args (N := N) d (by omega)) ⟨N - 1 - (d + 1), by omega⟩
      (fun p hp => by rw [type_C_matrix_mul_formula]; simp only [of_nat_function]; simp only [Fin.val_mk, double_indicator_difference]; omega)

theorem double_indicator_general {N : ℕ} (a b : ℕ) (ha : a + 1 ≤ N) (hb : b + 1 ≤ N) :
    local_solution_data_group_action_analytic_solution (C N) (fun j : Fin N => double_indicator_difference N a b j.val) := by
  rcases lt_trichotomy a b with h | h | h
  · exact pointwise_equality_preserves _ (double_indicator_induction_on_d_right (N := N) a (N - 1 - b) (by omega)) (fun p _ => by simp only [double_indicator_difference, indicator_single_index]; omega)
  · subst h
    exact pointwise_equality_preserves _ (double_indicator_equal_args (N := N) (N - 1 - a) (by omega)) (fun p _ => by simp only [double_indicator_difference, indicator_single_index]; omega)
  · exact pointwise_equality_preserves _ (double_indicator_induction_on_d_right (N := N) b (N - 1 - a) (by omega)) (fun p _ => by simp only [double_indicator_difference, indicator_single_index]; omega)

theorem set_of_is_abelian (N : ℕ) (hN : 0 < N) (𝓜 : Set (Fin N → ℤ)) (h_size_bound_12 : ∀ μ ∈ 𝓜, dominant_weight_condition (C N) μ) :
    Ab (C N) 𝓜 := by
  refine ⟨fun j => if j.val = 0 then 1 else 0, ⟨?_, ?_⟩, ?_⟩
  · intro h; have := congrFun h ⟨0, hN⟩; simp at this
  · rw [C_transpose]
    intro v boolean_component_weight
    obtain ⟨_, hd⟩ := type_B_vector_to_bounded_difference boolean_component_weight
    have := hd 0 hN
    simp only [dotProduct, mul_ite, mul_one, mul_zero]
    rw [nat_index_extend_sum, abs_le]; simpa using this
  · intro μ hμ m m' hm hm'
    have hM := h_size_bound_12 μ hμ
    have use : ∀ f : ℕ → ℤ, local_solution_data_group_action_analytic_solution (C N) (fun j : Fin N => f j.val) →
        (m - m' = (fun j : Fin N => f j.val) ∨ m - m' = -(fun j : Fin N => f j.val)) → (m - m') ⬝ᵥ μ ≤ 1 := by
      intro f hf h
      rcases h with h | h
      · rw [h]; exact (le_abs_self _).trans (hM _ hf)
      · rw [h, neg_dotProduct]; exact (neg_le_abs _).trans (hM _ hf)
    have zero : m - m' = 0 → (m - m') ⬝ᵥ μ ≤ 1 := fun h => by rw [h, zero_dotProduct]; norm_num
    have ex : ∀ f : ℕ → ℤ, (∀ p, p < N → nat_index_extend m p - nat_index_extend m' p = f p) → m - m' = fun j : Fin N => f j.val := by
      intro f hf; funext j; rw [Pi.sub_apply, nat_index_extend_agrees m, nat_index_extend_agrees m', hf _ j.isLt]
    have frobenius_lift_existence_and_uniqueness : ∀ f : ℕ → ℤ, (∀ p, p < N → nat_index_extend m p - nat_index_extend m' p = -f p) →
        m - m' = -(fun j : Fin N => f j.val) := by
      intro f hf; funext j; rw [Pi.sub_apply, Pi.neg_apply, nat_index_extend_agrees m, nat_index_extend_agrees m', hf _ j.isLt]
    rcases maps_to_lie_algebra_foundations hN hm with ⟨a, ha, hx⟩ | ⟨a, ha, hx⟩ <;>
      rcases maps_to_lie_algebra_foundations hN hm' with ⟨b, hb, hx'⟩ | ⟨b, hb, hx'⟩
    · rcases lt_trichotomy b a with h | h | h
      · exact use _ (interval_indicator_satisfies b a h (by omega)) (Or.inl (ex _ fun p _ => by rw [hx, hx']; unfold indicator_interval; omega))
      · subst h; exact zero (by funext j; rw [Pi.sub_apply, nat_index_extend_agrees m, nat_index_extend_agrees m', hx, hx']; simp)
      · exact use _ (interval_indicator_satisfies a b h (by omega)) (Or.inr (frobenius_lift_existence_and_uniqueness _ fun p _ => by rw [hx, hx']; unfold indicator_interval; omega))
    · exact use _ (double_indicator_general b a hb ha) (Or.inr (frobenius_lift_existence_and_uniqueness _ fun p _ => by rw [hx, hx']; unfold double_indicator_difference; omega))
    · exact use _ (double_indicator_general a b ha hb) (Or.inl (ex _ fun p _ => by rw [hx, hx']; unfold double_indicator_difference; omega))
    · rcases lt_trichotomy a b with h | h | h
      · exact use _ (interval_indicator_satisfies a b h (by omega)) (Or.inl (ex _ fun p _ => by rw [hx, hx']; unfold indicator_interval; omega))
      · subst h; exact zero (by funext j; rw [Pi.sub_apply, nat_index_extend_agrees m, nat_index_extend_agrees m', hx, hx']; simp)
      · exact use _ (interval_indicator_satisfies b a h (by omega)) (Or.inr (frobenius_lift_existence_and_uniqueness _ fun p _ => by rw [hx, hx']; unfold indicator_interval; omega))

end carlson_prop

section section_start
open CartanMatrix

theorem prefix_sum_subtraction {N : ℕ} (v w : Fin N → ℤ) (p : ℕ) : nat_index_extend (v - w) p = nat_index_extend v p - nat_index_extend w p := by
  unfold nat_index_extend; split_ifs <;> simp

def is_two_step_indicator (N : ℕ) (y : ℕ → ℤ) : Prop := ∃ a b : ℕ, ∃ property_B_monotone_in_R block_extract_lower_right : ℤ, a < N ∧ b < N ∧ (property_B_monotone_in_R = 1 ∨ property_B_monotone_in_R = -1) ∧
  (block_extract_lower_right = 1 ∨ block_extract_lower_right = -1) ∧ (a ≠ b ∨ property_B_monotone_in_R = block_extract_lower_right) ∧ ∀ p, y p = if p + 1 < N then
    (if a ≤ p then property_B_monotone_in_R else 0) + (if b ≤ p then block_extract_lower_right else 0) else if p + 1 = N then (property_B_monotone_in_R + block_extract_lower_right) / 2 else 0

theorem two_step_indicator_reduction {N : ℕ} {y : ℕ → ℤ} (h : is_two_step_indicator N y) (k : ℕ) (hk : k < N) :
    is_two_step_indicator N (fun p => y p - if p = k then 2 * y k - (if 0 < k then y (k - 1) else 0)
      - (if k + 2 = N then 2 * y (k + 1) else y (k + 1)) else 0) := by
  obtain ⟨a, b, property_B_monotone_in_R, block_extract_lower_right, ha, hb, hsa, quadratic_form_bound_by_rank, hab, hy⟩ := h
  have y0_in_domain_X := hy k; have one_le_y_x := hy (k - 1); have y2 := hy (k + 1)
  have swap_flag : ∀ c : ℕ, ∃ c', (c = k ∧ c' = k + 1) ∨ (c = k + 1 ∧ c' = k) ∨ (c ≠ k ∧ c ≠ k + 1 ∧ c' = c) := by
    intro c
    by_cases h1 : c = k
    · exact ⟨k + 1, Or.inl ⟨h1, rfl⟩⟩
    by_cases h2 : c = k + 1
    · exact ⟨k, Or.inr (Or.inl ⟨h2, rfl⟩)⟩
    exact ⟨c, Or.inr (Or.inr ⟨h1, h2, rfl⟩)⟩
  have star_pair_index : ∀ (c : ℕ) (s : ℤ), ∃ s' : ℤ, (c = k ∧ s' = -s) ∨ (c ≠ k ∧ s' = s) := by
    intro c s
    by_cases h1 : c = k
    · exact ⟨-s, Or.inl ⟨h1, rfl⟩⟩
    · exact ⟨s, Or.inr ⟨h1, rfl⟩⟩
  by_cases from_membership : k + 1 < N
  · obtain ⟨a', ha'⟩ := swap_flag a
    obtain ⟨b', hb'⟩ := swap_flag b
    refine ⟨a', b', property_B_monotone_in_R, block_extract_lower_right, by omega, by omega, hsa, quadratic_form_bound_by_rank, by omega, fun p => ?_⟩
    have := hy p; dsimp only; omega
  · obtain ⟨sa', h_g_le_a⟩ := star_pair_index a property_B_monotone_in_R
    obtain ⟨valuation_sub_lt_valuation_derivation_core, height_ineq_bound⟩ := star_pair_index b block_extract_lower_right
    refine ⟨a, b, sa', valuation_sub_lt_valuation_derivation_core, ha, hb, by omega, by omega, by omega, fun p => ?_⟩
    have := hy p; dsimp only; omega

theorem prefix_sum_of_C_type_is_two_step {N : ℕ} {v : Fin N → ℤ} (h : local_solution_data_group_action_analytic_solution (C N) v) : is_two_step_indicator N (nat_index_extend v) := by
  obtain ⟨i, m, hm, rfl⟩ := h
  induction hm with
  | z =>
    have := i.isLt
    have e : ∀ q, nat_index_extend (Pi.single i 1 - 0 : Fin N → ℤ) q = if q = i.val then 1 else 0 := by
      intro q; unfold nat_index_extend
      by_cases h1 : q < N
      · simp [h1, Pi.single_apply, Fin.ext_iff]
      · simp only [h1, dite_false]; rw [if_neg (by omega)]
    by_cases h1 : i.val + 1 < N
    · exact ⟨i.val, i.val + 1, 1, -1, by omega, h1, by omega, by omega, by omega, fun p => by rw [e]; omega⟩
    · exact ⟨i.val, i.val, 1, 1, by omega, by omega, by omega, by omega, by omega, fun p => by rw [e]; omega⟩
  | s m k hm ih =>
    have e1 : C N i - m ᵥ* C N = (Pi.single i 1 - m) ᵥ* C N := by rw [sub_vecMul, single_vec_mul_matrix_eq_row]
    rw [e1, ← sub_sub]
    have := two_step_indicator_reduction ih k.val k.isLt
    convert this using 1; funext p; rw [nat_index_extend_sub_single, type_C_matrix_mul_formula]

def is_unit_increasing (N : ℕ) (y : ℕ → ℤ) : Prop := (∀ p, N ≤ p → y p = 0) ∧
  ∀ p < N, 0 ≤ y p - (if 0 < p then y (p - 1) else 0) ∧ y p - (if 0 < p then y (p - 1) else 0) ≤ 1

theorem unit_increasing_reduction {N : ℕ} {y : ℕ → ℤ} (h : is_unit_increasing N y) (k : ℕ) (hk : k < N) :
    is_unit_increasing N (fun p => y p + if p = k then ((if k + 1 = N then 1 else 0) - (2 * y k
      - (if 0 < k then (if k + 1 = N then 2 * y (k - 1) else y (k - 1)) else 0) - y (k + 1))) else 0) := by
  obtain ⟨hz, hd⟩ := h
  refine ⟨fun p hp => ?_, fun p hp => ?_⟩
  · dsimp only; rw [hz p hp, if_neg (by omega)]; ring
  · dsimp only
    have h2 := hd k hk
    by_cases c1 : p = k
    · subst c1
      by_cases from_membership : p + 1 < N
      · have h3 := hd (p + 1) from_membership
        simp only [Nat.add_sub_cancel, show 0 < p + 1 from by omega, if_true] at h3
        split_ifs at h2 ⊢ <;> omega
      · have h4 := hz (p + 1) (by omega)
        rw [h4]; split_ifs at h2 ⊢ <;> omega
    by_cases c2 : p = k + 1
    · subst c2
      simp only [Nat.add_sub_cancel, show 0 < k + 1 from by omega, if_true]
      split_ifs at h2 ⊢ <;> omega
    · have h1 := hd p hp
      rw [if_neg c1]
      by_cases c0 : 0 < p
      · rw [if_pos c0, if_neg (show p - 1 ≠ k by omega)]; rw [if_pos c0] at h1; omega
      · rw [if_neg c0]; rw [if_neg c0] at h1; omega

theorem prefix_sum_of_B_last_col_is_unit_increasing {N : ℕ} {m : Fin N → ℤ}
    (h : weight_lattice_closure (B N) (fun j : Fin N => if j.val + 1 = N then 1 else 0) m) : is_unit_increasing N (nat_index_extend m) := by
  induction h with
  | z => exact ⟨fun p _ => by simp [nat_index_extend], fun p _ => by simp [nat_index_extend]⟩
  | s m k hm ih =>
    have := unit_increasing_reduction ih k.val k.isLt
    convert this using 1; funext p
    simp only [nat_index_extend_add_single, Pi.sub_apply, type_B_matrix_mul_formula]

def sum_two_step_functions (N a b p : ℕ) : ℤ := indicator_interval a N p + indicator_interval b N p

theorem step_function_B_membership_by_induction {N : ℕ} : ∀ d : ℕ, d + 1 ≤ N → local_solution_data_group_action_analytic_solution (B N) (fun j : Fin N => indicator_interval (N - 1 - d) N j.val)
  | 0, hN => pointwise_equality_preserves _ (indicator_satisfies_for_cartan (B N) (N - 1) (by omega)) (fun p _ => by simp only [indicator_single_index, indicator_interval]; omega)
  | d + 1, hN => matrix_row_subtraction_preserves (N := N) (f := indicator_interval (N - 1 - d) N) _ (step_function_B_membership_by_induction (N := N) d (by omega)) ⟨N - 1 - (d + 1), by omega⟩
      (fun p hp => by rw [type_B_matrix_mul_formula]; simp only [of_nat_function]; simp only [Fin.val_mk, indicator_interval]; omega)

theorem step_function_B_membership {N : ℕ} (i : ℕ) (hi : i < N) : local_solution_data_group_action_analytic_solution (B N) (fun j : Fin N => indicator_interval i N j.val) :=
  pointwise_equality_preserves _ (step_function_B_membership_by_induction (N := N) (N - 1 - i) (by omega)) (fun p _ => by simp only [indicator_interval]; omega)

theorem step_function_interval_B_membership {N : ℕ} (a : ℕ) : ∀ d : ℕ, a + 2 + d ≤ N → local_solution_data_group_action_analytic_solution (B N) (fun j : Fin N => indicator_interval a (a + 1 + d) j.val)
  | 0, hN => pointwise_equality_preserves _ (indicator_satisfies_for_cartan (B N) a (by omega)) (fun p _ => by simp only [indicator_single_index, indicator_interval]; omega)
  | d + 1, hN => matrix_row_subtraction_preserves (N := N) (f := indicator_interval a (a + 1 + d)) _ (step_function_interval_B_membership (N := N) a d (by omega)) ⟨a + 1 + d, by omega⟩
      (fun p hp => by rw [type_B_matrix_mul_formula]; simp only [of_nat_function]; simp only [Fin.val_mk, indicator_interval]; omega)

theorem step_function_pair_B_membership {N : ℕ} (a b : ℕ) (hab : a < b) (hb : b + 1 ≤ N) : local_solution_data_group_action_analytic_solution (B N) (fun j : Fin N => indicator_interval a b j.val) := by
  obtain ⟨d, rfl⟩ : ∃ d, b = a + 1 + d := ⟨b - a - 1, by omega⟩
  exact step_function_interval_B_membership a d (by omega)

theorem sum_two_steps_B_membership_by_induction {N : ℕ} (a : ℕ) : ∀ d : ℕ, a + 2 + d ≤ N → local_solution_data_group_action_analytic_solution (B N) (fun j : Fin N => sum_two_step_functions N a (N - 1 - d) j.val)
  | 0, hN => matrix_row_subtraction_preserves (N := N) (f := indicator_interval a (N - 1)) _ (step_function_pair_B_membership (N := N) a (N - 1) (by omega) (by omega)) ⟨N - 1, by omega⟩
      (fun p hp => by rw [type_B_matrix_mul_formula]; simp only [of_nat_function]; simp only [Fin.val_mk, indicator_interval, sum_two_step_functions]; omega)
  | d + 1, hN => matrix_row_subtraction_preserves (N := N) (f := sum_two_step_functions N a (N - 1 - d)) _ (sum_two_steps_B_membership_by_induction (N := N) a d (by omega)) ⟨N - 1 - (d + 1), by omega⟩
      (fun p hp => by rw [type_B_matrix_mul_formula]; simp only [of_nat_function]; simp only [Fin.val_mk, indicator_interval, sum_two_step_functions]; omega)

theorem sum_two_steps_B_membership {N : ℕ} (a b : ℕ) (hab : a < b) (hb : b < N) : local_solution_data_group_action_analytic_solution (B N) (fun j : Fin N => sum_two_step_functions N a b j.val) :=
  pointwise_equality_preserves _ (sum_two_steps_B_membership_by_induction (N := N) a (N - 1 - b) (by omega)) (fun p _ => by simp only [sum_two_step_functions, indicator_interval]; omega)

theorem B_type_set_is_abelian (N : ℕ) (hN : 0 < N) (𝓜 : Set (Fin N → ℤ)) (h_size_bound_12 : ∀ μ ∈ 𝓜, dominant_weight_condition (B N) μ) :
    Ab (B N) 𝓜 := by
  refine ⟨fun j => if j.val + 1 = N then 1 else 0, ⟨?_, ?_⟩, ?_⟩
  · intro h; have := congrFun h ⟨N - 1, by omega⟩; simp [show N - 1 + 1 = N by omega] at this
  · rw [B_transpose]
    intro v boolean_component_weight
    obtain ⟨a, b, property_B_monotone_in_R, block_extract_lower_right, ha, hb, hsa, quadratic_form_bound_by_rank, hab, hy⟩ := prefix_sum_of_C_type_is_two_step boolean_component_weight
    have e : v ⬝ᵥ (fun j : Fin N => if j.val + 1 = N then (1 : ℤ) else 0) = nat_index_extend v (N - 1) := by
      rw [← nat_index_extend_sum]
      simp only [dotProduct, mul_ite, mul_one, mul_zero]
      refine Finset.sum_congr rfl fun j _ => ?_
      have := j.isLt
      by_cases h : j.val + 1 = N
      · rw [if_pos h, if_pos (by omega)]
      · rw [if_neg h, if_neg (by omega)]
    rw [e, hy, abs_le]; omega
  · intro μ hμ m m' hm hm'
    have hM := h_size_bound_12 μ hμ
    set F : ℕ → ℤ := fun i => (fun j : Fin N => indicator_interval i N j.val) ⬝ᵥ μ with h_theta_zero_linear
    have hE : ∀ i, i < N → |F i| ≤ 1 := fun i hi => hM _ (step_function_B_membership i hi)
    have hD : ∀ i j, i < j → j < N → |F i - F j| ≤ 1 := by
      intro i j hij hj
      have e : F i - F j = (fun q : Fin N => indicator_interval i j q.val) ⬝ᵥ μ := by
        simp only [h_theta_zero_linear]; rw [← sub_dotProduct]; congr 1; funext q
        have := q.isLt; simp only [Pi.sub_apply, indicator_interval]; omega
      rw [e]; exact hM _ (step_function_pair_B_membership i j hij (by omega))
    have hP : ∀ i j, i < j → j < N → |F i + F j| ≤ 1 := by
      intro i j hij hj
      have e : F i + F j = (fun q : Fin N => sum_two_step_functions N i j q.val) ⬝ᵥ μ := by
        simp only [h_theta_zero_linear]; rw [← add_dotProduct]; rfl
      rw [e]; exact hM _ (sum_two_steps_B_membership i j hij hj)
    have one_point_weighted_sum_probabilistic_independence_bounds : ∀ p, N ≤ p → F p = 0 := by
      intro p hp
      have e : (fun q : Fin N => indicator_interval p N q.val) = 0 := by
        funext q; have := q.isLt; simp only [Pi.zero_apply, indicator_interval]; omega
      simp only [h_theta_zero_linear]; rw [e, zero_dotProduct]
    have hμ' : ∀ j : Fin N, μ j = F j.val - F (j.val + 1) := by
      intro j
      have e : (fun q : Fin N => indicator_interval j.val N q.val) - (fun q : Fin N => indicator_interval (j.val + 1) N q.val) = Pi.single j 1 := by
        funext q; have := q.isLt; have := j.isLt
        simp only [Pi.sub_apply, indicator_interval, Pi.single_apply, Fin.ext_iff]; omega
      simp only [h_theta_zero_linear]; rw [← sub_dotProduct, e, single_dotProduct, one_mul]
    obtain ⟨_, hd⟩ := prefix_sum_of_B_last_col_is_unit_increasing hm
    obtain ⟨_, hd'⟩ := prefix_sum_of_B_last_col_is_unit_increasing hm'
    by_cases cubic_diophantine_bound_for_helper_fn : ∀ i, i < N → F i = 0
    · have e : μ = 0 := by
        funext j; rw [hμ' j, cubic_diophantine_bound_for_helper_fn j.val j.isLt]
        by_cases h : j.val + 1 < N
        · rw [cubic_diophantine_bound_for_helper_fn _ h]; simp
        · rw [one_point_weighted_sum_probabilistic_independence_bounds _ (by omega)]; simp
      rw [e, dotProduct_zero]; norm_num
    · push_neg at cubic_diophantine_bound_for_helper_fn
      obtain ⟨i0, kernel_preservation_bounded_height_polynomials_and_eigenform_existence, kernel_nonzero⟩ := cubic_diophantine_bound_for_helper_fn
      have hε : F i0 = 1 ∨ F i0 = -1 := by have := hE i0 kernel_preservation_bounded_height_polynomials_and_eigenform_existence; rw [abs_le] at this; omega
      have h_remainder_8 : ∀ j, j < N → j ≠ i0 → F j = 0 := by
        intro j hj hji
        rcases lt_or_gt_of_ne hji with h | h
        · have h1 := hD j i0 h kernel_preservation_bounded_height_polynomials_and_eigenform_existence; have h2 := hP j i0 h kernel_preservation_bounded_height_polynomials_and_eigenform_existence; rw [abs_le] at h1 h2; omega
        · have h1 := hD i0 j h hj; have h2 := hP i0 j h hj; rw [abs_le] at h1 h2; omega
      have h_f : ∀ p, F p = if p = i0 then F i0 else 0 := by
        intro p
        by_cases hp : p < N
        · by_cases h : p = i0
          · subst h; simp
          · rw [if_neg h]; exact h_remainder_8 p hp h
        · rw [one_point_weighted_sum_probabilistic_independence_bounds p (by omega), if_neg (by omega)]
      have mu_exp_bound : μ = fun j : Fin N => (if j.val = i0 then F i0 else 0) - (if j.val + 1 = i0 then F i0 else 0) := by
        funext j; rw [hμ' j, h_f j.val, h_f (j.val + 1)]
      have key : (m - m') ⬝ᵥ (fun j : Fin N => (if j.val = i0 then F i0 else 0) - (if j.val + 1 = i0 then F i0 else 0))
          = F i0 * (nat_index_extend (m - m') i0 - (if 0 < i0 then nat_index_extend (m - m') (i0 - 1) else 0)) := by
        have t1 : (m - m') ⬝ᵥ (fun j : Fin N => if j.val = i0 then F i0 else 0) = F i0 * nat_index_extend (m - m') i0 := by
          simp only [dotProduct, mul_ite, mul_zero]
          rw [← nat_index_extend_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
        have t2 : (m - m') ⬝ᵥ (fun j : Fin N => if j.val + 1 = i0 then F i0 else 0)
            = F i0 * (if 0 < i0 then nat_index_extend (m - m') (i0 - 1) else 0) := by
          simp only [dotProduct, mul_ite, mul_zero]
          by_cases h0 : 0 < i0
          · rw [if_pos h0, ← nat_index_extend_sum, Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ => by
              by_cases h : j.val + 1 = i0
              · rw [if_pos h, if_pos (by omega)]; ring
              · rw [if_neg h, if_neg (by omega), mul_zero]
          · simp only [h0, if_false, mul_zero]
            exact Finset.sum_eq_zero fun j _ => by rw [if_neg (by omega)]
        have e : (fun j : Fin N => (if j.val = i0 then F i0 else 0) - (if j.val + 1 = i0 then F i0 else 0))
            = (fun j : Fin N => if j.val = i0 then F i0 else 0) - (fun j : Fin N => if j.val + 1 = i0 then F i0 else 0) := rfl
        rw [e, dotProduct_sub, t1, t2]; ring
      have a1 := hd i0 kernel_preservation_bounded_height_polynomials_and_eigenform_existence
      have a2 := hd' i0 kernel_preservation_bounded_height_polynomials_and_eigenform_existence
      rw [mu_exp_bound, key, prefix_sum_subtraction, prefix_sum_subtraction]
      rcases hε with h | h <;> rw [h] <;> omega

end section_start

section diophantine_approximation_property_diophantine_bounds_and_eigenspaces
open CartanMatrix

theorem column_subtraction {ι : Type} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℤ} {μ : ι → ℤ}
    (h : dominant_weight_condition M μ) (k : ι) : dominant_weight_condition M (μ - μ k • fun j => M j k) := by
  intro v boolean_component_weight
  have h1 := h _ (weight_vector_subtraction_step boolean_component_weight k)
  have e : (v - Pi.single k ((v ᵥ* M) k)) ⬝ᵥ μ = v ⬝ᵥ (μ - μ k • fun j => M j k) := by
    simp only [sub_dotProduct, dotProduct_sub, dotProduct_smul, single_dotProduct, smul_eq_mul, vecMul]
    ring
  rwa [e] at h1

theorem e8_weight_zero_implies_trivial (μ : Fin 8 → ℤ) (h : dominant_weight_condition E₈ μ) : μ = 0 := by
  have block_extract_lower_right : ∀ μ : Fin 8 → ℤ, dominant_weight_condition E₈ μ → ∀ i, |μ i| ≤ 1 := fun μ h i => by
    simpa [single_dotProduct] using h _ (single_root_vector_satisfies_condition E₈ i)
  have hθ : local_solution_data_group_action_analytic_solution E₈ ![2, 3, 4, 6, 5, 4, 3, 2] := ⟨0, ![-1, -3, -4, -6, -5, -4, -3, -2], root_step_preserves_condition (root_step_preserves_condition (root_step_preserves_condition (root_step_preserves_condition (root_step_preserves_condition (root_step_preserves_condition (root_step_preserves_condition (root_step_preserves_condition (root_step_preserves_condition (root_step_preserves_condition (root_step_preserves_condition (root_step_preserves_condition (root_step_preserves_condition (root_step_preserves_condition (root_step_preserves_condition (root_step_preserves_condition (root_step_preserves_condition (root_step_preserves_condition (root_step_preserves_condition (root_step_preserves_condition (root_step_preserves_condition (root_step_preserves_condition (root_step_preserves_condition (root_step_preserves_condition (root_step_preserves_condition (root_step_preserves_condition (root_step_preserves_condition (root_step_preserves_condition (weight_lattice_closure.z) 2 ![0, 0, -1, 0, 0, 0, 0, 0] (by decide)) 3 ![0, 0, -1, -1, 0, 0, 0, 0] (by decide)) 1 ![0, -1, -1, -1, 0, 0, 0, 0] (by decide)) 4 ![0, -1, -1, -1, -1, 0, 0, 0] (by decide)) 3 ![0, -1, -1, -2, -1, 0, 0, 0] (by decide)) 2 ![0, -1, -2, -2, -1, 0, 0, 0] (by decide)) 5 ![0, -1, -2, -2, -1, -1, 0, 0] (by decide)) 4 ![0, -1, -2, -2, -2, -1, 0, 0] (by decide)) 3 ![0, -1, -2, -3, -2, -1, 0, 0] (by decide)) 1 ![0, -2, -2, -3, -2, -1, 0, 0] (by decide)) 6 ![0, -2, -2, -3, -2, -1, -1, 0] (by decide)) 5 ![0, -2, -2, -3, -2, -2, -1, 0] (by decide)) 4 ![0, -2, -2, -3, -3, -2, -1, 0] (by decide)) 3 ![0, -2, -2, -4, -3, -2, -1, 0] (by decide)) 2 ![0, -2, -3, -4, -3, -2, -1, 0] (by decide)) 0 ![-1, -2, -3, -4, -3, -2, -1, 0] (by decide)) 7 ![-1, -2, -3, -4, -3, -2, -1, -1] (by decide)) 6 ![-1, -2, -3, -4, -3, -2, -2, -1] (by decide)) 5 ![-1, -2, -3, -4, -3, -3, -2, -1] (by decide)) 4 ![-1, -2, -3, -4, -4, -3, -2, -1] (by decide)) 3 ![-1, -2, -3, -5, -4, -3, -2, -1] (by decide)) 1 ![-1, -3, -3, -5, -4, -3, -2, -1] (by decide)) 2 ![-1, -3, -4, -5, -4, -3, -2, -1] (by decide)) 3 ![-1, -3, -4, -6, -4, -3, -2, -1] (by decide)) 4 ![-1, -3, -4, -6, -5, -3, -2, -1] (by decide)) 5 ![-1, -3, -4, -6, -5, -4, -2, -1] (by decide)) 6 ![-1, -3, -4, -6, -5, -4, -3, -1] (by decide)) 7 ![-1, -3, -4, -6, -5, -4, -3, -2] (by decide), by decide⟩
  have hw : ∀ k : Fin 8, (![46, 68, 91, 135, 110, 84, 57, 29] ⬝ᵥ fun j => E₈ j k) = 1 := by decide
  have bound : ∀ μ : Fin 8 → ℤ, dominant_weight_condition E₈ μ → ![46, 68, 91, 135, 110, 84, 57, 29] ⬝ᵥ μ ≤ 620 := by
    intro μ hμ
    have := block_extract_lower_right μ hμ
    have t0 := this 0; have t1 := this 1; have t2 := this 2; have sum_bounded_by_next_growth := this 3
    have opaque_implication_3 := this 4; have implies_four_properties := this 5; have implies_conjunction_of_properties := this 6; have roundtrip := this 7
    rw [abs_le] at t0 t1 t2 sum_bounded_by_next_growth opaque_implication_3 implies_four_properties implies_conjunction_of_properties roundtrip
    simp only [dotProduct, Fin.sum_univ_succ, Fin.sum_univ_zero]
    simp
    omega
  have step : ∀ μ : Fin 8 → ℤ, dominant_weight_condition E₈ μ → μ ≠ 0 → ∃ μ' : Fin 8 → ℤ, dominant_weight_condition E₈ μ' ∧ μ' ≠ 0 ∧
      ![46, 68, 91, 135, 110, 84, 57, 29] ⬝ᵥ μ' = ![46, 68, 91, 135, 110, 84, 57, 29] ⬝ᵥ μ + 1 := by
    intro μ hμ kernel_nonzero
    by_cases hdom : ∀ k, 0 ≤ μ k
    · exfalso
      obtain ⟨k, hk⟩ := Function.ne_iff.mp kernel_nonzero
      have r := hμ _ hθ
      have := block_extract_lower_right μ hμ
      have t0 := this 0; have t1 := this 1; have t2 := this 2; have sum_bounded_by_next_growth := this 3
      have opaque_implication_3 := this 4; have implies_four_properties := this 5; have implies_conjunction_of_properties := this 6; have roundtrip := this 7
      have d0 := hdom 0; have d1 := hdom 1; have d2 := hdom 2; have d3 := hdom 3
      have D4_vec_mul_injective := hdom 4; have complex_sum_bounded_by := hdom 5; have derivation_six_is_zero := hdom 6; have h_derivation_bound_2 := hdom 7
      rw [abs_le] at t0 t1 t2 sum_bounded_by_next_growth opaque_implication_3 implies_four_properties implies_conjunction_of_properties roundtrip r
      simp only [dotProduct, Fin.sum_univ_succ, Fin.sum_univ_zero] at r
      simp at r
      fin_cases k <;> simp at hk <;> omega
    · push_neg at hdom
      obtain ⟨k, hk⟩ := hdom
      have from_membership := block_extract_lower_right μ hμ k
      rw [abs_le] at from_membership
      refine ⟨μ - μ k • fun j => E₈ j k, column_subtraction hμ k, ?_, ?_⟩
      · intro h0
        have h1 := congrFun h0 k
        have h2 : E₈ k k = 2 := E_diag 8 k
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, h2, Pi.zero_apply] at h1
        omega
      · rw [dotProduct_sub, dotProduct_smul, hw k, smul_eq_mul]; omega
  have key : ∀ d : ℕ, ∀ μ : Fin 8 → ℤ, dominant_weight_condition E₈ μ → μ ≠ 0 →
      620 - ![46, 68, 91, 135, 110, 84, 57, 29] ⬝ᵥ μ ≤ d → False := by
    intro d
    induction d with
    | zero =>
      intro μ hμ kernel_nonzero hd
      obtain ⟨μ', h1, _, h3⟩ := step μ hμ kernel_nonzero
      have := bound μ' h1
      omega
    | succ d ih =>
      intro μ hμ kernel_nonzero hd
      obtain ⟨μ', h1, h2, h3⟩ := step μ hμ kernel_nonzero
      exact ih μ' h1 h2 (by push_cast at hd ⊢; omega)
  by_contra kernel_nonzero
  exact key (620 - ![46, 68, 91, 135, 110, 84, 57, 29] ⬝ᵥ μ).toNat μ h kernel_nonzero (Int.self_le_toNat _)

end diophantine_approximation_property_diophantine_bounds_and_eigenspaces

section spectral_decomposition_core
open CartanMatrix

theorem abelian_property_from_B_C_under_D (hD : root_system_classification_disjunction)
    (hB : ∀ N, 0 < N → ∀ 𝓜 : Set (Fin N → ℤ), (∀ μ ∈ 𝓜, dominant_weight_condition (B N) μ) → Ab (B N) 𝓜)
    (hC : ∀ N, 0 < N → ∀ 𝓜 : Set (Fin N → ℤ), (∀ μ ∈ 𝓜, dominant_weight_condition (C N) μ) → Ab (C N) 𝓜) : abelian_or_exceptional_root_system := by
  intro r M 𝓜 hM h_size_bound_12 ⟨mu_is_nonzero, hμ0, kernel_nonzero⟩
  cases r with
  | zero => exact absurd (funext fun i => i.elim0) kernel_nonzero
  | succ k =>
    have pull : ∀ {s : ℕ} (X : Matrix (Fin s) (Fin s) ℤ) (e : Fin (k + 1) ≃ Fin s), reindex e e M = X →
        ∀ a b, X (e a) (e b) = M a b := by
      intro s X e he a b; subst he; simp [reindex_apply]
    have push : ∀ {s : ℕ} (X : Matrix (Fin s) (Fin s) ℤ) (e : Fin (k + 1) ≃ Fin s),
        (∀ a b, X (e a) (e b) = M a b) → ∀ μ, dominant_weight_condition M μ → dominant_weight_condition X (μ ∘ e.symm) := by
      intro s X e hX μ hμ
      exact root_preserved_under_index_equiv (M := X) (X := M) e.symm (fun a b => by rw [← hX (e.symm a) (e.symm b)]; simp) hμ
    have ad_orthogonality : ∀ {s : ℕ} (X : Matrix (Fin s) (Fin s) ℤ) (e : Fin (k + 1) ≃ Fin s), reindex e e M = X →
        (∀ 𝓝 : Set (Fin s → ℤ), (∀ μ ∈ 𝓝, dominant_weight_condition X μ) → Ab X 𝓝) → Ab M 𝓜 := by
      intro s X e he hX
      have hX' := pull X e he
      exact ab_property_under_index_equiv e hX' (𝓝 := (fun μ => μ ∘ e.symm) '' 𝓜) (fun μ hμ => ⟨μ, hμ, rfl⟩)
        (hX _ (by rintro _ ⟨μ, hμ, rfl⟩; exact push X e hX' μ (h_size_bound_12 μ hμ)))
    have quadratic_form_gamma_determinant : ∀ {s : ℕ} (X : Matrix (Fin s) (Fin s) ℤ) (e : Fin (k + 1) ≃ Fin s), reindex e e M = X →
        (∀ μ, dominant_weight_condition X μ → μ = 0) → False := by
      intro s X e he hX
      apply kernel_nonzero
      have h0 := hX _ (push X e (pull X e he) mu_is_nonzero (h_size_bound_12 mu_is_nonzero hμ0))
      funext a; simpa using congrFun h0 (e a)
    rcases hD k M hM with ⟨e, he⟩ | ⟨e, he⟩ | ⟨e, he⟩ | ⟨h3, e, he⟩ | reduction_coordinate_height_dichotomy | h7 | ⟨e, he⟩ | ⟨e, he⟩ | ⟨e, he⟩
    · exact Or.inl (ad_orthogonality _ e he (type_A_set_is_abelian _ (by omega)))
    · exact Or.inl (ad_orthogonality _ e he (hB _ (by omega)))
    · exact Or.inl (ad_orthogonality _ e he (hC _ (by omega)))
    · exact Or.inr (Or.inr (Or.inr ⟨by omega, e, he⟩))
    · exact Or.inr (Or.inl reduction_coordinate_height_dichotomy)
    · exact Or.inr (Or.inr (Or.inl h7))
    · exact (quadratic_form_gamma_determinant _ e he e8_weight_zero_implies_trivial).elim
    · exact (quadratic_form_gamma_determinant _ e he f4_no_nonzero_roots).elim
    · exact (quadratic_form_gamma_determinant _ e he g2_no_nonzero_roots).elim

theorem root_system_classification_implies_abelian_or_exceptional (hD : root_system_classification_disjunction) : abelian_or_exceptional_root_system := abelian_property_from_B_C_under_D hD B_type_set_is_abelian set_of_is_abelian

theorem abelian_property_unconditional : abelian_or_exceptional_root_system := root_system_classification_implies_abelian_or_exceptional almost_complex_lattice_automorphic.LT.root_system_classification_holds

end spectral_decomposition_core

end almost_complex_lattice_automorphic.Lie
