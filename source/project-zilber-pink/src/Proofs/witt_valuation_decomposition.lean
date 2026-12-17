module
public import Proofs.witt_filtration_approximation

@[expose] public section

noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.witt_filtration_valuation_bound
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {m : ℕ} (v : Fin 3) (e : ℕ)

variable (m) in
def index_pair_four_zero_successor : tree_node_tree_pullback_submodule (special_index_seq (m + 1)) := ⟨(4, 0), Nat.succ_pos m⟩

variable (p K m) in
def t_pow_r_eq : main_hypotheses_bundle_automorphic_transfer_framework_2 K (special_index_seq (m + 1)) := X (index_pair_four_zero_successor m) ^ p ^ m - X (subtype_base_element (m + 1))

theorem prime_power_valuation_unit_product_eq_one : ((p ^ m : ℕ) : ℝ) * dvd_map p (index_pair_four_zero_successor m) = 1 := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have h4 : special_index_seq (m + 1) 4 = m + 1 := by simp [special_index_seq]
  rw [dvd_map, show (index_pair_four_zero_successor m).1 = (4, 0) from rfl, h4]
  push_cast
  field_simp
  ring

theorem prime_power_valuation_unit_eq_one_succ : dvd_map p (subtype_base_element (m + 1)) = 1 := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [dvd_map, show (subtype_base_element (m + 1)).1 = (6, 0) from rfl, show special_index_seq (m + 1) 6 = 1 by simp [special_index_seq]]
  simp [hp]

theorem mem_base {ω : Fin 7 → ℝ} (h4 : ω 4 = 1) (reduction_coordinate_height_dichotomy : ω 6 = 1) : t_pow_r_eq p K m ∈ weight_eq_submodule p _ K ω 1 := by
  have hu := power_of_variable_weighted_degree_witt_filtration_valuation_bound (p := p) (K := K) (ω := ω) (index_pair_four_zero_successor m) (p ^ m)
  have ho := power_of_variable_weighted_degree_witt_filtration_valuation_bound (p := p) (K := K) (ω := ω) (subtype_base_element (m + 1)) 1
  rw [show (index_pair_four_zero_successor m).1.1 = 4 from rfl, h4, one_mul, prime_power_valuation_unit_product_eq_one] at hu
  rw [show (subtype_base_element (m + 1)).1.1 = 6 from rfl, reduction_coordinate_height_dichotomy, prime_power_valuation_unit_eq_one_succ, pow_one] at ho
  norm_num at ho
  exact sub_mem hu ho

theorem mem_power {ω : Fin 7 → ℝ} (reduction_coordinate_height_dichotomy : ω 6 = 1) (k : ℕ) :
    (X (subtype_base_element (m + 1)) ^ k : main_hypotheses_bundle_automorphic_transfer_framework_2 K (special_index_seq (m + 1))) ∈ weight_eq_submodule p _ K ω k := by
  have h := power_of_variable_weighted_degree_witt_filtration_valuation_bound (p := p) (K := K) (ω := ω) (subtype_base_element (m + 1)) k
  rwa [show (subtype_base_element (m + 1)).1.1 = 6 from rfl, reduction_coordinate_height_dichotomy, prime_power_valuation_unit_eq_one_succ, mul_one, mul_one] at h

theorem evaluation_at_indexed_variable {ι : Type} {dep : ι → ℕ} (y : ι → ℤ) (w : tree_node_tree_pullback_submodule dep) (h : w.1.2 = 0) :
    transpose_2 dep K (int_to_witt_vector p K y) (X w) = C (y w.1.1 : K) + X w := by
  have hd : 0 < dep w.1.1 := h ▸ w.2
  have hw : w = ⟨(w.1.1, 0), hd⟩ := Subtype.ext (Prod.ext rfl h)
  rw [transpose_2, ev, aeval_X, Pi.add_apply, h, WittVector.add_coeff_zero, triplet_structure.map, WittVector.map_coeff, int_to_witt_vector,
    ← WittVector.constantCoeff_apply, map_intCast, teichm_ller_lift, WittVector.coeff_mk]
  simp only [hd, ↓reduceDIte, ← hw]

theorem frobenius_fixes_difference [CharP K p] (z : Fin 3 → ℤ) : transpose_2 _ K (int_to_witt_vector p K (sig v e z)) (t_pow_r_eq p K m) = t_pow_r_eq p K m := by
  have hc : ((z 1 : K)) ^ p ^ m = z 1 := by
    rw [← iterateFrobenius_def (p := p), map_intCast]
  have existence_bound_nat_param : sig v e z (index_pair_four_zero_successor m).1.1 = z 1 := rfl
  have e6_weight_finset : sig v e z (subtype_base_element (m + 1)).1.1 = z 1 := rfl
  rw [t_pow_r_eq, map_sub, map_pow, evaluation_at_indexed_variable _ _ rfl, evaluation_at_indexed_variable _ _ rfl, add_pow_char_pow, existence_bound_nat_param, e6_weight_finset,
    ← map_pow, hc]
  ring

theorem power_mem [CharP K p] (z : Fin 3 → ℤ) {θ : ℝ} {i : ℕ} (hi : θ < i) :
    t_pow_r_eq p K m ^ i ∈ comap_submodule_graded_ideal_witt_constructions _ K (int_to_witt_vector p K (sig v e z)) (coefficients_small_mod_p one_2) θ := by
  have h : t_pow_r_eq p K m ∈ weight_eq_submodule p _ K (coefficients_small_mod_p one_2) 1 := mem_base (by simp [coefficients_small_mod_p, one_2]) (by simp [coefficients_small_mod_p, one_2])
  rw [comap_submodule_graded_ideal_witt_constructions, Submodule.mem_comap, AlgHom.toLinearMap_apply, map_pow, frobenius_fixes_difference]
  exact mem_of_lt_implies_mem (mem_filter_of_mem_larger (mem_set5_mul_pow_grade h i)) (by simpa using hi)

theorem split [CharP K p] {g θ N : ℝ} {k : ℕ} (hk : g + θ < k) {B : main_hypotheses_bundle_automorphic_transfer_framework_2 K (special_index_seq (m + 1))}
    (hB : X (index_pair_four_zero_successor m) ^ (p ^ m * k) * B ∈ forall_D_t_T_o_m_x_R p _ K N) :
    X (index_pair_four_zero_successor m) ^ (p ^ m * k) * B ∈ ((⨅ z : Fin 3 → ℤ, comap_submodule_graded_ideal_witt_constructions _ K (int_to_witt_vector p K (sig v e z)) (coefficients_small_mod_p one_2) θ) ⊓ forall_D_t_T_o_m_x_R p _ K N) ⊔
      (weight_gt_submodule p _ K (coefficients_small_mod_p {6}) g ⊓ forall_D_t_T_o_m_x_R p _ K N) := by
  have h1 : (1 : Fin 7 → ℝ) 4 = 1 := rfl
  have hB' : B ∈ forall_D_t_T_o_m_x_R p _ K (N - k) := by
    have h := weight_lt_submodule_gamma_shift_by_degree hB
    have hu := prime_power_valuation_unit_product_eq_one (p := p) (m := m)
    convert h using 2
    rw [show (index_pair_four_zero_successor m).1.1 = 4 from rfl, h1]
    push_cast at hu ⊢
    linear_combination (k : ℝ) * hu
  have hX : X (index_pair_four_zero_successor m) ^ (p ^ m) = t_pow_r_eq p K m + X (subtype_base_element (m + 1)) := by rw [t_pow_r_eq, sub_add_cancel]
  rw [pow_mul, hX, add_pow, Finset.sum_mul]
  refine Submodule.sum_mem _ fun i hi => ?_
  have hik : i ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  rw [show t_pow_r_eq p K m ^ i * X (subtype_base_element (m + 1)) ^ (k - i) * (k.choose i : main_hypotheses_bundle_automorphic_transfer_framework_2 K (special_index_seq (m + 1))) * B =
    k.choose i • (t_pow_r_eq p K m ^ i * X (subtype_base_element (m + 1)) ^ (k - i) * B) by rw [nsmul_eq_mul]; ring]
  refine nsmul_mem ?_ _
  have hT : t_pow_r_eq p K m ^ i * X (subtype_base_element (m + 1)) ^ (k - i) * B ∈ forall_D_t_T_o_m_x_R p _ K N := by
    have h := mem_set2_mul_add_grade (subset_inclusion (mem_set5_mul_add_grade (mem_set5_mul_pow_grade (mem_base (ω := 1) h1 rfl) i)
      (mem_power (p := p) (K := K) (m := m) rfl (k - i)))) hB'
    convert h using 2
    rw [Nat.cast_sub hik]
    ring
  rcases lt_or_ge θ i with hθ | hθ
  · refine Submodule.mem_sup_left ⟨Submodule.mem_iInf _ |>.2 fun z => ?_, hT⟩
    rw [mul_assoc]
    exact weighted_ideal_mul_right (weight_nonneg_graded_ideal_witt_constructions one_2) (power_mem v e z hθ) _
  · refine Submodule.mem_sup_right ⟨?_, hT⟩
    have hg : g < ((k - i : ℕ) : ℝ) := by
      rw [Nat.cast_sub hik]
      linarith
    have h := le_degree_mul_closed (weight_nonneg_graded_ideal_witt_constructions {6})
      (mem_of_lt_implies_mem (mem_filter_of_mem_larger (mem_power (p := p) (K := K) (m := m) (by simp [coefficients_small_mod_p]) (k - i))) hg)
      (t_pow_r_eq p K m ^ i * B)
    rwa [show X (subtype_base_element (m + 1)) ^ (k - i) * (t_pow_r_eq p K m ^ i * B) =
      t_pow_r_eq p K m ^ i * X (subtype_base_element (m + 1)) ^ (k - i) * B by ring] at h

omit [Fact p.Prime] in
theorem X_identity : alg_hom_rename K m v (X (mu_applied_to_base m)) = X (index_pair_four_zero_successor m) := by
  rw [alg_hom_rename, rename_X]
  rfl

theorem divisibility_of {A : main_hypotheses_bundle_automorphic_transfer_framework_2 K (const_fin_fun 3 (m + 1))} {s : ℝ} (hA : A ∈ support_restricted_submodule_graded_ideal_witt_constructions p K m s) :
    X (index_pair_four_zero_successor m) ^ (p ^ m * ⌊s⌋₊) ∣ alg_hom_rename K m v A := by
  have hp : (0 : ℝ) < (p : ℝ) ^ m := by have := (Fact.out : p.Prime).pos; positivity
  have hA' : X (mu_applied_to_base m) ^ (p ^ m * ⌊s⌋₊) ∣ A := by
    refine variable_power_divides fun a ha => ?_
    have h1 : s * (p : ℝ) ^ m ≤ a (mu_applied_to_base m) := (le_div_iff₀ hp).1 (hA ha)
    have h2 : ((p ^ m * ⌊s⌋₊ : ℕ) : ℝ) ≤ a (mu_applied_to_base m) := by
      rcases le_or_gt 0 s with hs | hs
      · push_cast
        nlinarith [Nat.floor_le hs]
      · simp [Nat.floor_of_nonpos hs.le]
    exact_mod_cast h2
  simpa [X_identity] using map_dvd (alg_hom_rename K m v) hA'

end entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.witt_filtration_valuation_bound
