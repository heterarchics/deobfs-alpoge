module
public import Proofs.witt_congruence_pair

@[expose] public section

noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.witt_filtration_valuation_bound
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {m : ℕ} (v : Fin 3) (e : ℕ)

variable (m) in
def index_pair_four_zero_successor : tree_node_tree_pullback_submodule (special_index_seq (m + 1)) := ⟨(4, 0), Nat.succ_pos m⟩

variable (p K m) in
def valuation_subring_ring_hom_quadratic_adjoin_valuation : computable_with_exp_bound K (special_index_seq (m + 1)) := X (index_pair_four_zero_successor m) ^ p ^ m - X (subtype_base_element (m + 1))

theorem degree_scaling_identity_at_index_pair : ((p ^ m : ℕ) : ℝ) * monomial_weight p (index_pair_four_zero_successor m) = 1 := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have : monomial_weight p (index_pair_four_zero_successor m) = (p : ℝ) ^ (0 + 1) / (p : ℝ) ^ (m + 1) := rfl
  rw [this]
  push_cast
  field_simp
  ring

theorem unit_value_at_successor_subtype_element : monomial_weight p (subtype_base_element (m + 1)) = 1 := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have : monomial_weight p (subtype_base_element (m + 1)) = (p : ℝ) ^ (0 + 1) / (p : ℝ) ^ 1 := rfl
  rw [this, div_self (pow_ne_zero _ hp)]

theorem membership_under_weight_conditions {ω : Fin 7 → ℝ} (h4 : ω 4 = 1) (reduction_coordinate_height_dichotomy : ω 6 = 1) : valuation_subring_ring_hom_quadratic_adjoin_valuation p K m ∈ weight_eq_submodule p _ K ω 1 := by
  refine sub_mem ?_ ?_
  · have := witt_vector_power_in_valuation_set (p := p) (K := K) (ω := ω) (index_pair_four_zero_successor m) (p ^ m)
    rwa [show ω (index_pair_four_zero_successor m).1.1 = 1 from h4, one_mul, degree_scaling_identity_at_index_pair] at this
  · have := witt_vector_power_in_valuation_set (p := p) (K := K) (ω := ω) (subtype_base_element (m + 1)) 1
    rwa [show ω (subtype_base_element (m + 1)).1.1 = 1 from reduction_coordinate_height_dichotomy, unit_value_at_successor_subtype_element, pow_one, Nat.cast_one, mul_one, mul_one] at this

theorem power_of_base_element_in_weight_submodule {ω : Fin 7 → ℝ} (reduction_coordinate_height_dichotomy : ω 6 = 1) (k : ℕ) :
    (X (subtype_base_element (m + 1)) ^ k : computable_with_exp_bound K (special_index_seq (m + 1))) ∈ weight_eq_submodule p _ K ω k := by
  have := witt_vector_power_in_valuation_set (p := p) (K := K) (ω := ω) (subtype_base_element (m + 1)) k
  rwa [show ω (subtype_base_element (m + 1)).1.1 = 1 from reduction_coordinate_height_dichotomy, unit_value_at_successor_subtype_element, mul_one, mul_one] at this

theorem evaluation_at_indexed_variable {ι : Type} {dep : ι → ℕ} (y : ι → ℤ) (w : tree_node_tree_pullback_submodule dep) (h : w.1.2 = 0) :
    sqrt_eight_lambda_eta dep K (int_to_witt_vector p K y) (X w) = C (y w.1.1 : K) + X w := by
  have hX : (teichm_ller_lift p dep K w.1.1).coeff w.1.2 = X w := by rw [← ev_X_eq_phi (K := K), ev_teichmuller_id]
  rw [sqrt_eight_lambda_eta, ev_X_eq_phi, ← hX, h, Pi.add_apply, WittVector.add_coeff_zero, tree_truncation_data.map, WittVector.map_coeff, teichmuller_coeff_zero_graded_ideal_witt_constructions]

theorem evaluation_fixes_element [CharP K p] (z : Fin 3 → ℤ) : sqrt_eight_lambda_eta _ K (int_to_witt_vector p K (sig v e z)) (valuation_subring_ring_hom_quadratic_adjoin_valuation p K m) = valuation_subring_ring_hom_quadratic_adjoin_valuation p K m := by
  have hz : ((z 1 : ℤ) : K) ^ p ^ m = z 1 := map_intCast (iterateFrobenius K p m) (z 1)
  have h4 : sqrt_eight_lambda_eta _ K (int_to_witt_vector p K (sig v e z)) (X (index_pair_four_zero_successor m)) = C (z 1 : K) + X (index_pair_four_zero_successor m) := evaluation_at_indexed_variable (sig v e z) _ rfl
  have reduction_coordinate_height_dichotomy : sqrt_eight_lambda_eta _ K (int_to_witt_vector p K (sig v e z)) (X (subtype_base_element (m + 1))) = C (z 1 : K) + X (subtype_base_element (m + 1)) :=
    evaluation_at_indexed_variable (sig v e z) _ rfl
  rw [valuation_subring_ring_hom_quadratic_adjoin_valuation, map_sub, map_pow, h4, reduction_coordinate_height_dichotomy, add_pow_char_pow, ← map_pow, hz]
  ring

theorem power_of_artin_schreier_in_valuation_ball [CharP K p] (z : Fin 3 → ℤ) {θ : ℝ} {i : ℕ} (hi : θ < i) :
    valuation_subring_ring_hom_quadratic_adjoin_valuation p K m ^ i ∈ comap_submodule_graded_ideal_witt_constructions _ K (int_to_witt_vector p K (sig v e z)) (indicator_function_graded_ideal_witt_constructions multiset_nil) θ := by
  show sqrt_eight_lambda_eta _ K (int_to_witt_vector p K (sig v e z)) (valuation_subring_ring_hom_quadratic_adjoin_valuation p K m ^ i) ∈ weight_gt_submodule p _ K (indicator_function_graded_ideal_witt_constructions multiset_nil) θ
  rw [map_pow, evaluation_fixes_element]
  have h := membership_under_weight_conditions (p := p) (K := K) (m := m) (ω := indicator_function_graded_ideal_witt_constructions multiset_nil) (by simp [indicator_function_graded_ideal_witt_constructions, multiset_nil]) (by simp [indicator_function_graded_ideal_witt_constructions, multiset_nil])
  exact strict_gamma_subset (weight_eq_submodule_subset_weight_ge_submodule_witt_filtration_valuation_bound (pow_mem_valuation_set_graded_ideal_witt_constructions_4 h i)) (by simpa using hi)

theorem split [CharP K p] {g θ N : ℝ} {k : ℕ} (hk : g + θ < k) {B : computable_with_exp_bound K (special_index_seq (m + 1))}
    (hB : X (index_pair_four_zero_successor m) ^ (p ^ m * k) * B ∈ filtration_submodule_graded_ideal_witt_constructions p _ K N) :
    X (index_pair_four_zero_successor m) ^ (p ^ m * k) * B ∈ ((⨅ z : Fin 3 → ℤ, comap_submodule_graded_ideal_witt_constructions _ K (int_to_witt_vector p K (sig v e z)) (indicator_function_graded_ideal_witt_constructions multiset_nil) θ) ⊓ filtration_submodule_graded_ideal_witt_constructions p _ K N) ⊔
      (weight_gt_submodule p _ K (indicator_function_graded_ideal_witt_constructions {6}) g ⊓ filtration_submodule_graded_ideal_witt_constructions p _ K N) := by
  have hB' : B ∈ weight_lt_submodule_graded_ideal_witt_constructions_2 p _ K 1 (N - k) := by
    have := weight_lt_submodule_gamma_shift_by_degree hB
    rwa [Pi.one_apply, one_mul, Nat.cast_mul, mul_right_comm, degree_scaling_identity_at_index_pair, one_mul] at this
  have hx : (X (index_pair_four_zero_successor m) ^ p ^ m : computable_with_exp_bound K (special_index_seq (m + 1))) = valuation_subring_ring_hom_quadratic_adjoin_valuation p K m + X (subtype_base_element (m + 1)) := by rw [valuation_subring_ring_hom_quadratic_adjoin_valuation, sub_add_cancel]
  rw [pow_mul, hx, add_pow, Finset.sum_mul]
  refine sum_mem fun i hi => ?_
  have hik : i ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  rw [mul_right_comm, ← nsmul_eq_mul']
  refine nsmul_mem ?_ _
  have hN : valuation_subring_ring_hom_quadratic_adjoin_valuation p K m ^ i * X (subtype_base_element (m + 1)) ^ (k - i) * B ∈ filtration_submodule_graded_ideal_witt_constructions p _ K N := by
    have h := mul_mem_valuation_set_graded_ideal_witt_constructions_4 (pow_mem_valuation_set_graded_ideal_witt_constructions_4 (membership_under_weight_conditions (p := p) (K := K) (m := m) (ω := 1) rfl rfl) i) (power_of_base_element_in_weight_submodule rfl (k - i))
    convert mul_mem_valuation_set_mixed_graded_ideal_witt_constructions_2 (weight_eq_subset_weight_le h) hB' using 2
    rw [Nat.cast_sub hik]; ring
  by_cases hθ : θ < i
  · refine Submodule.mem_sup_left ⟨(Submodule.mem_iInf _).2 fun z => ?_, hN⟩
    rw [mul_assoc]
    exact ideal_closed_under_multiplication_graded_ideal_witt_constructions (weight_nonneg_witt_filtration_valuation_bound _) (power_of_artin_schreier_in_valuation_ball v e z hθ) _
  · refine Submodule.mem_sup_right ⟨?_, hN⟩
    rw [mul_comm (valuation_subring_ring_hom_quadratic_adjoin_valuation p K m ^ i), mul_assoc]
    refine mem_set_closed_under_multiplication (weight_nonneg_witt_filtration_valuation_bound _) (strict_gamma_subset (weight_eq_submodule_subset_weight_ge_submodule_witt_filtration_valuation_bound (power_of_base_element_in_weight_submodule (by simp [indicator_function_graded_ideal_witt_constructions]) (k - i))) ?_) _
    rw [Nat.cast_sub hik]
    linarith [not_lt.1 hθ]

omit [Fact p.Prime] in
theorem map_sends_generator : alg_hom_rename K m v (X (canonical_index_one_zero m)) = X (index_pair_four_zero_successor m) := rename_X _ _

theorem divisibility_from_level_set {A : computable_with_exp_bound K (const_fin_fun 3 (m + 1))} {s : ℝ} (hA : A ∈ support_growth_submodule p K m s) :
    X (index_pair_four_zero_successor m) ^ (p ^ m * ⌊s⌋₊) ∣ alg_hom_rename K m v A := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  rw [← map_sends_generator v, ← map_pow]
  refine map_dvd _ (monomial_divides_if_min_degree_at_least_k fun a ha => ?_)
  have h1 : s ≤ (a (canonical_index_one_zero m) : ℝ) / (p : ℝ) ^ m := hA ha
  have h2 : (⌊s⌋₊ : ℝ) ≤ (a (canonical_index_one_zero m) : ℝ) / (p : ℝ) ^ m :=
    (Nat.cast_le.2 (Nat.floor_mono h1)).trans (Nat.floor_le (by positivity))
  rw [le_div_iff₀ (by positivity), mul_comm] at h2
  exact_mod_cast h2

end entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.witt_filtration_valuation_bound
