module
public import Proofs.witt_vector_ideal_chain
import Proofs.polynomial_weight_bounds_2
import Proofs.polynomial_degree_bounds_2

public section

noncomputable section
namespace bounded_height_framework.height_bound_framework.polynomial_data_structure
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework.height_bound_monomial_system bounded_height_framework.height_bound_framework

namespace valuation_set_submodule_bounds

section valuation_linear_combination_transcendence
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}

theorem norm_set_monotone_membership {ω : ι → ℝ} {γ γ' : ℝ} (h : γ ≤ γ') {Q : computable_with_exp_bound K dep} (hQ : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω γ) :
    Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω γ' :=
  mem_closed_sublevel_iff.2 fun a ha => (mem_closed_sublevel_iff.1 hQ a ha).trans h

theorem valuation_set_contains_scalars (ω : ι → ℝ) (c : K) : algebraMap K (computable_with_exp_bound K dep) c ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω 0 := by
  have h := pow_mem_valuation_set_graded_ideal_witt_constructions_2 (Submodule.zero_mem (weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω 0)) 0
  rw [pow_zero, Nat.cast_zero, zero_mul] at h
  rw [Algebra.algebraMap_eq_smul_one]
  exact Submodule.smul_mem _ _ h

theorem submodule_valuation_monotone (N : Submodule K (computable_with_exp_bound K dep)) {c c' : ℝ} (h : c ≤ c') {x : computable_with_exp_bound K dep}
    (hx : x ∈ N * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 c) : x ∈ N * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 c' :=
  Submodule.mul_le.2 (fun _ hu _ boolean_component_weight => Submodule.mul_mem_mul hu (norm_set_monotone_membership h boolean_component_weight)) hx

omit [Fact p.Prime] in
theorem submodule_valuation_superset (N N' : Submodule K (computable_with_exp_bound K dep)) {c : ℝ} {x : computable_with_exp_bound K dep} (hx : x ∈ N * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 c) :
    x ∈ (N' ⊔ N) * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 c :=
  Submodule.mul_le.2 (fun _ hu _ boolean_component_weight => Submodule.mul_mem_mul (Submodule.mem_sup_right hu) boolean_component_weight) hx

theorem submodule_valuation_mul (N : Submodule K (computable_with_exp_bound K dep)) {c c' : ℝ} {x y : computable_with_exp_bound K dep}
    (hx : x ∈ N * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 c) (hy : y ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 c') : x * y ∈ N * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 (c + c') := by
  have h : N * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 c * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 c' ≤ N * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 (c + c') := by
    rw [mul_assoc]
    exact Submodule.mul_le.2 fun u hu v boolean_component_weight =>
      Submodule.mul_mem_mul hu (Submodule.mul_le.2 (fun f hf g hg => mul_mem_valuation_set_graded_ideal_witt_constructions_2 hf hg) boolean_component_weight)
  exact h (Submodule.mul_mem_mul hx hy)

theorem valuation_sum_pow_mul {x y : computable_with_exp_bound K dep} {c : ℝ} (hc : 0 ≤ c) (hx : x ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 c)
    (hy : y ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 c) (n : ℕ) :
    ∑ i ∈ Finset.range n, x ^ i * y ^ (n - 1 - i) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 (n * c) := by
  refine Submodule.sum_mem _ fun i hi => ?_
  have hi' := Finset.mem_range.1 hi
  refine norm_set_monotone_membership ?_ (mul_mem_valuation_set_graded_ideal_witt_constructions_2 (pow_mem_valuation_set_graded_ideal_witt_constructions_2 hx i) (pow_mem_valuation_set_graded_ideal_witt_constructions_2 hy (n - 1 - i)))
  have h : (i : ℝ) + ((n - 1 - i : ℕ) : ℝ) ≤ n := by
    rw [← Nat.cast_add]
    exact Nat.cast_le.2 (by omega)
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right h hc

end valuation_linear_combination_transcendence

section valuation_filter_properties
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}

theorem submodule_valuation_complex_bound {N : Submodule K (computable_with_exp_bound K dep)} {a z b φ ψ tree_truncation_data E : computable_with_exp_bound K dep} {s : K} (hs : s ≠ 0)
    {K' G g : ℕ} {c Ψ : ℝ} (hΨ : 0 ≤ Ψ)
    (ha : a ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 1) (hz : z ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 1) (hb : b ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 1)
    (hφ : φ ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 1) (hψ : ψ ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 Ψ) (h_bound_34 : tree_truncation_data ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 c)
    (hzb : z * b - algebraMap K (computable_with_exp_bound K dep) s ∈ N) (hφψ : φ - a ^ K' * ψ ∈ N)
    (hx : a ^ (K' * G) * E - b ^ g * tree_truncation_data ∈ N * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 c)
    (hE : E ∈ (Submodule.span K {ψ ^ G} ⊔ N) * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 c) :
    tree_truncation_data ∈ (Submodule.span K {φ ^ G} ⊔ N) * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 (c + 2 * g + K' * G + G * (K' + Ψ + 1)) := by
  rw [Submodule.sup_mul] at hE
  obtain ⟨y, hy, e, he, rfl⟩ := Submodule.mem_sup.1 hE
  obtain ⟨d, hd, rfl⟩ := Submodule.mem_span_singleton_mul.1 hy
  set x := algebraMap K (computable_with_exp_bound K dep) s with hxs
  set B : ℝ := c + 2 * g + K' * G + G * (K' + Ψ + 1) with hB
  have h_nonneg_product : (0 : ℝ) ≤ K' * G := by positivity
  have h_product_nonneg_2 : (0 : ℝ) ≤ G * (K' + Ψ + 1) := by positivity
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have wronskian_valuation_bounds_2 := geom_sum₂_mul x (z * b) g
  have term_chslfo := geom_sum₂_mul (a ^ K' * ψ) φ G
  set S₁ := ∑ i ∈ Finset.range g, x ^ i * (z * b) ^ (g - 1 - i)
  set S₂ := ∑ i ∈ Finset.range G, (a ^ K' * ψ) ^ i * φ ^ (G - 1 - i)
  have hsplit : x ^ g * tree_truncation_data = (z * b - x) * -(S₁ * tree_truncation_data) + -((a ^ (K' * G) * (ψ ^ G * d + e) - b ^ g * tree_truncation_data) * z ^ g) +
      e * (z ^ g * a ^ (K' * G)) + (φ - a ^ K' * ψ) * -(S₂ * (z ^ g * d)) + φ ^ G * (z ^ g * d) := by
    rw [pow_mul]
    linear_combination (-tree_truncation_data) * wronskian_valuation_bounds_2 - (z ^ g * d) * term_chslfo
  have valuation_eq : tree_truncation_data = (s ^ g)⁻¹ • (x ^ g * tree_truncation_data) := by
    rw [Algebra.smul_def, ← mul_assoc, hxs, ← map_pow, ← map_mul, inv_mul_cancel₀ (pow_ne_zero g hs), map_one,
      one_mul]
  have hx0 : x ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 2 := norm_set_monotone_membership (by norm_num) (valuation_set_contains_scalars 1 s)
  have h_weight_mem : z * b ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 2 := by
    have := mul_mem_valuation_set_graded_ideal_witt_constructions_2 hz hb
    norm_num at this
    exact this
  have h_z_pow_mem : z ^ g ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 g := by simpa using pow_mem_valuation_set_graded_ideal_witt_constructions_2 hz g
  have haK : a ^ (K' * G) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 (K' * G) := by simpa using pow_mem_valuation_set_graded_ideal_witt_constructions_2 ha (K' * G)
  have hC : (0 : ℝ) ≤ K' + Ψ + 1 := by positivity
  have weight_submodule_mem : a ^ K' * ψ ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 (K' + Ψ + 1) :=
    by
    have h1 : a ^ K' ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 K' := by simpa using pow_mem_valuation_set_graded_ideal_witt_constructions_2 ha K'
    exact norm_set_monotone_membership (by linarith) (mul_mem_valuation_set_graded_ideal_witt_constructions_2 h1 hψ)
  have hφ' : φ ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 (K' + Ψ + 1) := norm_set_monotone_membership (by linarith [Nat.cast_nonneg (α := ℝ) K']) hφ
  rw [valuation_eq, hsplit]
  refine Submodule.smul_mem _ _ (add_mem (add_mem (add_mem (add_mem ?_ ?_) ?_) ?_) ?_)
  · refine submodule_valuation_superset _ _ (Submodule.mul_mem_mul hzb (norm_set_monotone_membership ?_ (neg_mem (mul_mem_valuation_set_graded_ideal_witt_constructions_2
      (valuation_sum_pow_mul (by norm_num) hx0 h_weight_mem g) h_bound_34))))
    linarith
  · exact submodule_valuation_superset _ _ (neg_mem (submodule_valuation_monotone _ (by linarith) (submodule_valuation_mul _ hx h_z_pow_mem)))
  · exact submodule_valuation_superset _ _ (submodule_valuation_monotone _ (by linarith) (submodule_valuation_mul _ he (mul_mem_valuation_set_graded_ideal_witt_constructions_2 h_z_pow_mem haK)))
  · refine submodule_valuation_superset _ _ (Submodule.mul_mem_mul hφψ (norm_set_monotone_membership ?_ (neg_mem (mul_mem_valuation_set_graded_ideal_witt_constructions_2
      (valuation_sum_pow_mul hC weight_submodule_mem hφ' G) (mul_mem_valuation_set_graded_ideal_witt_constructions_2 h_z_pow_mem hd)))))
    linarith
  · exact Submodule.mul_mem_mul (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _))
      (norm_set_monotone_membership (by linarith) (mul_mem_valuation_set_graded_ideal_witt_constructions_2 h_z_pow_mem hd))

end valuation_filter_properties

section valuation_exponent_bounds
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m : ℕ}

omit [Fact p.Prime] in
theorem mv_polynomial_eval_identity (h : MvPolynomial (Fin 2) K) :
    ev K _ (base_pair p K r m) (map_stab p (const_fin_fun 2 (m + 1)) K h) =
      map_stab p (ring_dim r m) K (aeval ![X move_type.index_zero_index_type_constructors_3, X move_type.index_one_index_type_constructors_3] h) := by
  have e : (ev K _ (base_pair p K r m)).comp (map_stab p (const_fin_fun 2 (m + 1)) K) =
      (map_stab p (ring_dim r m) K).comp (aeval ![(X move_type.index_zero_index_type_constructors_3 : MvPolynomial (move_type r) K), X move_type.index_one_index_type_constructors_3]) := by
    have hu : ∀ l : Fin 2, (teichm_ller_lift p (const_fin_fun 2 (m + 1)) K l).coeff 0 = X ⟨(l, 0), Nat.succ_pos m⟩ := fun l => by
      simp only [teichm_ller_lift, WittVector.coeff_mk, Nat.succ_pos, dite_true]
    refine algHom_ext fun i => ?_
    fin_cases i <;>
    · simp only [AlgHom.comp_apply, map_stab, aeval_X, map_pow, hu]
      rw [ev]
      erw [aeval_X, aeval_X]
      rfl
  exact DFunLike.congr_fun e h

theorem mv_polynomial_coeff_bound (i : Fin 2) {j : ℕ} (hj : j ≤ m) :
    (base_pair p K r m i).coeff j ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim r m) K 1 (1 * (p : ℝ) ^ j / (p : ℝ) ^ m) := by
  have boolean_component_weight : j < m + 1 := Nat.lt_succ_of_le hj
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have e : (base_pair p K r m i).coeff j =
      X (⟨(![move_type.index_zero_index_type_constructors_3, move_type.index_one_index_type_constructors_3] i, j), boolean_component_weight⟩ : tree_node_tree_pullback_submodule (ring_dim r m)) := by
    fin_cases i <;> simp [base_pair, teichm_ller_lift, hj] <;> rfl
  rw [e]
  refine mem_closed_sublevel_iff.2 fun a ha => ?_
  obtain rfl := Finset.mem_singleton.1 (support_monomial_subset ha)
  show degree_2 p 1 (Finsupp.single _ 1) ≤ _
  simp only [degree_2, Finsupp.weight_apply, Pi.one_apply, one_mul]
  erw [Finsupp.sum_single_index (by simp)]
  simp only [eqn_to_divisor, one_smul, ring_dim, pow_succ]
  field_simp
  rfl

theorem mv_polynomial_eval_valuation {γ : ℝ} {Q : computable_with_exp_bound K (const_fin_fun 2 (m + 1))} (hQ : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 γ) :
    ev K _ (base_pair p K r m) Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim r m) K 1 γ := by
  simpa using evaluation_bound_product_theorem p K (ring_dim r m) m 1 2 (base_pair p K r m) 1 γ Q zero_le_one (fun _ => zero_le_one)
    (fun i j hj => mv_polynomial_coeff_bound i hj) hQ

theorem zeta_in_unit_ball (y : move_type r) : variable_to_witt p K r m y ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim r m) K 1 1 := by
  have h := conditional_polynomial_degree_bounds.eval_bounded_by_degree (p := p) (dep := ring_dim r m) (fun _ => Nat.succ_pos m)
    (X y : MvPolynomial (move_type r) K) (n := 1) (totalDegree_X _).le
  rw [Nat.cast_one] at h
  exact h

theorem in_polynomial_ball :
    map_stab p (ring_dim r m) K (witt_product_polynomial K r) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim r m) K 1 (((r ^ 2 + 1) * r ^ 2 : ℕ) : ℝ) := by
  refine conditional_polynomial_degree_bounds.eval_bounded_by_degree (fun _ => Nat.succ_pos m) _ ?_
  refine (totalDegree_finsetProd _ _).trans ?_
  have h : ∀ j : Fin (r ^ 2 + 1), (X (move_type.index_var j) ^ (entropy_decomposition_determinant.module_map_teichmuller.prime_factorization_radical_bounds.ex r j - 1) :
      MvPolynomial (move_type r) K).totalDegree ≤ r ^ 2 := by
    intro j
    rw [totalDegree_X_pow]
    have hj := j.2
    have hr : r ≤ r ^ 2 := Nat.le_self_pow (by norm_num) r
    unfold entropy_decomposition_determinant.module_map_teichmuller.prime_factorization_radical_bounds.ex
    split_ifs <;> omega
  refine (Finset.sum_le_sum fun j _ => h j).trans ?_
  simp

end valuation_exponent_bounds

section Relations
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {r m q : ℕ}

theorem map_level2_decomposition (K' : ℕ) (g₀ : WittVector p K) (θ : Fin q → WittVector p K) (s₀ n₀ M : WittVector p K) :
    map_stab p (ring_dim r m) K (map (twisted_gl_map p K m) (polynomial_from_product p K r K' g₀ θ s₀ n₀ M 2)) =
      variable_to_witt p K r m move_type.zeta * variable_to_witt p K r m move_type.beta - algebraMap K _ (twisted_gl_map p K m s₀) := by
  simp [polynomial_from_product, constraint_vector, variable_to_witt]

theorem map_level3_decomposition (K' : ℕ) (g₀ : WittVector p K) (θ : Fin q → WittVector p K) (s₀ n₀ M : WittVector p K) :
    map_stab p (ring_dim r m) K (map (twisted_gl_map p K m) (polynomial_from_product p K r K' g₀ θ s₀ n₀ M 3)) =
      variable_to_witt p K r m move_type.lead - variable_to_witt p K r m move_type.index_zero_index_type_constructors_3 ^ K' * map_stab p (ring_dim r m) K (witt_product_polynomial K r) := by
  simp [polynomial_from_product, constraint_vector, variable_to_witt, witt_product_polynomial]

end Relations

theorem polynomial_degree_inequality_bound {q s l m κ r : ℕ} (hq : 1 ≤ q) (hr : 2 ≤ r) :
    2 * bound_r_s_l_m r s l m + bound_q_m q m * bound_s_l_m_alt s l m +
        bound_s_l_m_alt s l m * (bound_q_m q m + (r ^ 2 + 1) * r ^ 2 + 1) + κ ≤ bound_div_16 q r s l m κ := by
  unfold bound_div_16
  rw [Nat.le_div_iff_mul_le (by norm_num)]
  have hg : bound_r_s_l_m r s l m ≤ spectral_decomposition_core m * (r * l) :=
    Nat.mul_le_mul_left _ ((Nat.sub_le _ _).trans (Nat.mul_le_mul_right _ (Nat.sub_le _ _)))
  have hG : bound_s_l_m_alt s l m ≤ spectral_decomposition_core m * l := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  have hC : 2 * (spectral_decomposition_core m * l) ≤ bound_m_times_base s l m := by
    unfold bound_m_times_base bound_s_l_m
    nlinarith [Nat.zero_le (spectral_decomposition_core m * s)]
  have h_r_le_r_pow4 : r ≤ r ^ 4 := Nat.le_self_pow (by norm_num) r
  have h_one_le_pow_4 : 1 ≤ r ^ 4 := Nat.one_le_pow _ _ (by omega)
  have hΨ : (r ^ 2 + 1) * r ^ 2 ≤ 2 * r ^ 4 := by nlinarith [Nat.one_le_pow 2 r (by omega)]
  have h1 : 2 * bound_r_s_l_m r s l m ≤ r ^ 4 * bound_m_times_base s l m := by
    calc 2 * bound_r_s_l_m r s l m ≤ r * (2 * (spectral_decomposition_core m * l)) := by nlinarith
      _ ≤ r ^ 4 * bound_m_times_base s l m := Nat.mul_le_mul h_r_le_r_pow4 hC
  have h2 : bound_s_l_m_alt s l m * ((r ^ 2 + 1) * r ^ 2) ≤ r ^ 4 * bound_m_times_base s l m := by
    calc bound_s_l_m_alt s l m * ((r ^ 2 + 1) * r ^ 2) ≤ spectral_decomposition_core m * l * (2 * r ^ 4) := Nat.mul_le_mul hG hΨ
      _ = r ^ 4 * (2 * (spectral_decomposition_core m * l)) := by ring
      _ ≤ r ^ 4 * bound_m_times_base s l m := Nat.mul_le_mul_left _ hC
  have h3 : bound_s_l_m_alt s l m ≤ r ^ 4 * bound_m_times_base s l m :=
    (hG.trans (by omega)).trans (Nat.le_mul_of_pos_left _ h_one_le_pow_4)
  set Y := bound_q_m q m + bound_m_times_base s l m + bound_q_s_l_m q s l m + power_sum_coefficient_sequence 1 q s l m κ (1 + 1) with hY
  have hY' : power_sum_coefficient_sequence 1 q s l m κ (1 + 1) = 64 * (bound_q_s_l_m q s l m + κ + 1) := by
    simp [power_sum_coefficient_sequence, bound_with_kappa]
  have hqr : 1 ≤ q * r ^ 4 := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
  have h_r_bound_le_qy : r ^ 4 * bound_m_times_base s l m ≤ q * r ^ 4 * Y :=
    calc r ^ 4 * bound_m_times_base s l m ≤ q * r ^ 4 * bound_m_times_base s l m := by nlinarith
      _ ≤ q * r ^ 4 * Y := Nat.mul_le_mul_left _ (by omega)
  have h_bound_plus_kappa : bound_q_s_l_m q s l m + κ ≤ q * r ^ 4 * Y := (show bound_q_s_l_m q s l m + κ ≤ Y by omega).trans (Nat.le_mul_of_pos_left _ hqr)
  have hA : bound_q_m q m * bound_s_l_m_alt s l m = bound_q_s_l_m q s l m := rfl
  have e : bound_s_l_m_alt s l m * (bound_q_m q m + (r ^ 2 + 1) * r ^ 2 + 1) =
      bound_q_s_l_m q s l m + bound_s_l_m_alt s l m * ((r ^ 2 + 1) * r ^ 2) + bound_s_l_m_alt s l m := by
    rw [← hA]; ring
  rw [hA, e, show global_bound_constant 1 q r s l m κ = 100 * (q * r ^ 4 * Y) by unfold global_bound_constant; ring]
  omega

end valuation_set_submodule_bounds

open valuation_set_submodule_bounds in
theorem witt_vector_main_result_instance_weighted_homogeneous_ideal_bound : valuation_set_submodule_bounds := by
  intro h_intro_47 h_bound_52 hRoot h_extra_8 h_intro_72 h_bound_19 h_param_7 h_intro_var_32 poly_eval_hypothesis h_extra_29 h_poly_eval_2 polynomial_evaluation_main_result q s l m κ r k hq hr hl hk
    p _ K _ _ g₀ θ s₀ n₀ M hg₀ hθ hs₀ hn₀ hM h δ _ hδ hO
  classical
  set I := submodule_from_polys p K r m k (polynomial_from_product p K r (bound_q_m q m) g₀ θ s₀ n₀ M)
  set idx_2 := bound_div_16 q r s l m κ
  set w := weight_power_map p (const_fin_fun 2 (m + 1))
  have hcap := polynomial_degree_inequality_bound (s := s) (l := l) (m := m) (κ := κ) hq hr
  have h_idx_bound : (idx_2 : ℝ) + 2 * (bound_r_s_l_m r s l m : ℕ) + (bound_q_m q m : ℕ) * (bound_s_l_m_alt s l m : ℕ) +
      (bound_s_l_m_alt s l m : ℕ) * ((bound_q_m q m : ℕ) + (((r ^ 2 + 1) * r ^ 2 : ℕ) : ℝ) + 1) + κ ≤ 2 * idx_2 := by
    have h := (Nat.cast_le (α := ℝ)).2 hcap
    push_cast at h ⊢
    linarith
  have from_membership : 1 ≤ k := by
    refine le_trans ?_ hk
    unfold global_bound_constant bound_q_m
    exact Nat.one_le_iff_ne_zero.2 (by simp; omega)
  have hzb : variable_to_witt p K r m move_type.zeta * variable_to_witt p K r m move_type.beta - algebraMap K _ (twisted_gl_map p K m s₀) ∈ I := by
    rw [← map_level2_decomposition (bound_q_m q m) g₀ θ s₀ n₀ M]
    exact polynomial_evaluation_main_result p K r m k _ 2 from_membership
  have hφψ : variable_to_witt p K r m move_type.lead -
      variable_to_witt p K r m move_type.index_zero_index_type_constructors_3 ^ bound_q_m q m * map_stab p (ring_dim r m) K (witt_product_polynomial K r) ∈ I := by
    rw [← map_level3_decomposition (bound_q_m q m) g₀ θ s₀ n₀ M]
    exact polynomial_evaluation_main_result p K r m k _ 3 from_membership
  have hs : twisted_gl_map p K m s₀ ≠ 0 := (hs₀.map (twisted_gl_map p K m)).ne_zero
  have valuation_bound_estimate_discriminant_solution_decomposition : ∀ P' : computable_with_exp_bound K (const_fin_fun 2 (m + 1)), P' ∈ intersection_submodule_height_bound_framework_4 p K m θ (r ^ 2) l (8 * (m + 1) ^ 2 : ℕ) s →
      ∀ N₀, P'.IsWeightedHomogeneous w N₀ → ∃ tree_truncation_data : computable_with_exp_bound K (ring_dim r m),
        variable_to_witt p K r m move_type.index_zero_index_type_constructors_3 ^ bound_q_s_l_m q s l m * ev K _ (base_pair p K r m) P' -
            variable_to_witt p K r m move_type.beta ^ bound_r_s_l_m r s l m * tree_truncation_data ∈ I * weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim r m) K 1 (idx_2 : ℝ) ∧
          tree_truncation_data ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim r m) K 1 (2 * idx_2 : ℝ) ∧
          (∀ τ : move_type r → ℝ, (∀ x, 0 ≤ τ x) →
            tree_truncation_data ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim r m) K τ
              ((bound_q_s_l_m q s l m + bound_s_l_m s l m) * height_bound_max_expression q r τ - bound_r_s_l_m r s l m * τ move_type.beta)) ∧
          tree_truncation_data ∈ (Submodule.span K {variable_to_witt p K r m move_type.lead ^ bound_s_l_m_alt s l m} ⊔ I) *
            weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim r m) K 1 (2 * idx_2 : ℝ) := by
    intro P' hP' N₀ hN₀
    obtain ⟨tree_truncation_data, hx, h_bound_34, hτ⟩ := h_extra_29 h_intro_47 h_bound_52 hRoot h_extra_8 h_intro_72 h_bound_19 h_intro_var_32 q s l m κ r k hq hr hl hk p K
      g₀ θ s₀ n₀ M hg₀ hθ hs₀ hn₀ hM P' N₀ hP' hN₀
    have hE := h_poly_eval_2 h_intro_47 h_bound_52 hRoot h_extra_8 h_param_7 h_intro_var_32 q s l m κ r k hq hr hl hk p K g₀ θ s₀ n₀ M hg₀ hθ hs₀ hn₀
      hM P' N₀ hP' hN₀
    have hc0 : (0 : ℝ) ≤ idx_2 := Nat.cast_nonneg _
    refine ⟨tree_truncation_data, hx, norm_set_monotone_membership (by linarith) h_bound_34, hτ, ?_⟩
    exact submodule_valuation_monotone _ (by linarith) (submodule_valuation_complex_bound (K' := bound_q_m q m) (G := bound_s_l_m_alt s l m)
      (g := bound_r_s_l_m r s l m) hs (Nat.cast_nonneg _) (zeta_in_unit_ball _) (zeta_in_unit_ball _) (zeta_in_unit_ball _) (zeta_in_unit_ball _)
      in_polynomial_ball h_bound_34 hzb hφψ hx hE)
  obtain ⟨n, f, shift_preserves_span_pair, hsum⟩ := Submodule.mem_span_set'.1 hO
  choose P hP A hA shift_span_pair_third using fun i => (shift_preserves_span_pair i).2
  set S : Finset ℕ := Finset.univ.biUnion fun i => (P i).support.image (Finsupp.weight w)
  have h_weighted_homog_sum : ∀ i, ∑ N ∈ S, weightedHomogeneousComponent w N (P i) = P i := by
    intro i
    conv_rhs => rw [← finsum_weightedHomogeneousComponent w (P i)]
    refine (finsum_eq_sum_of_support_subset _ fun N hN => ?_).symm
    by_contra h_contradiction
    refine hN (weightedHomogeneousComponent_eq_zero_of_notMem w (P i) N fun h' => h_contradiction ?_)
    exact Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, h'⟩
  choose tree_truncation_data h_bound_34 using fun x : Fin n × S => valuation_bound_estimate_discriminant_solution_decomposition _ (poly_eval_hypothesis _ _ _ _ _ _ _ _ _ _ (x.2 : ℕ) (hP x.1)) _
    (weightedHomogeneousComponent_isWeightedHomogeneous (x.2 : ℕ) (P x.1))
  set A' : Fin n × S → computable_with_exp_bound K (ring_dim r m) := fun x => f x.1 • ev K _ (base_pair p K r m) (A x.1) with def_a_prime
  have hA' : ∀ x, A' x ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim r m) K 1 κ := fun x =>
    Submodule.smul_mem _ _ (mv_polynomial_eval_valuation (norm_set_monotone_membership (Nat.cast_le.2 hδ) (hA x.1)))
  have scaled_eval_bound_2 : variable_to_witt p K r m move_type.index_zero_index_type_constructors_3 ^ bound_q_s_l_m q s l m *
      map_stab p (ring_dim r m) K (aeval ![X move_type.index_zero_index_type_constructors_3, X move_type.index_one_index_type_constructors_3] h) =
      ∑ x : Fin n × S, variable_to_witt p K r m move_type.index_zero_index_type_constructors_3 ^ bound_q_s_l_m q s l m *
        ev K _ (base_pair p K r m) (weightedHomogeneousComponent w (x.2 : ℕ) (P x.1)) * A' x := by
    rw [← mv_polynomial_eval_identity, ← hsum, map_sum, Finset.mul_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, shift_span_pair_third i, map_mul]
    conv_lhs => rw [← h_weighted_homog_sum i]
    rw [map_sum, Finset.sum_mul, Finset.smul_sum, Finset.mul_sum, ← Finset.sum_coe_sort S]
    refine Finset.sum_congr rfl fun N _ => ?_
    simp only [def_a_prime, Algebra.smul_def]
    ring
  have hdiff : variable_to_witt p K r m move_type.index_zero_index_type_constructors_3 ^ bound_q_s_l_m q s l m *
      map_stab p (ring_dim r m) K (aeval ![X move_type.index_zero_index_type_constructors_3, X move_type.index_one_index_type_constructors_3] h) -
      ∑ x : Fin n × S, variable_to_witt p K r m move_type.beta ^ bound_r_s_l_m r s l m * tree_truncation_data x * A' x ∈
        I * weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim r m) K 1 (2 * idx_2 : ℝ) := by
    rw [scaled_eval_bound_2, ← Finset.sum_sub_distrib]
    refine Submodule.sum_mem _ fun x _ => ?_
    rw [← sub_mul]
    have hκ := (Nat.cast_le (α := ℝ)).2 (le_trans (Nat.le_add_left κ _) hcap)
    exact submodule_valuation_monotone _ (by linarith) (submodule_valuation_mul _ (h_bound_34 x).1 (hA' x))
  set e := (Fintype.equivFin (Fin n × S)).symm
  refine ⟨Fintype.card (Fin n × S), fun j => tree_truncation_data (e j), fun j => A' (e j), ?_, fun j =>
    ⟨hA' (e j), (h_bound_34 (e j)).2.1, (h_bound_34 (e j)).2.2.1, (h_bound_34 (e j)).2.2.2⟩⟩
  convert hdiff using 2
  exact Equiv.sum_comp e (fun x => variable_to_witt p K r m move_type.beta ^ bound_r_s_l_m r s l m * tree_truncation_data x * A' x)

end bounded_height_framework.height_bound_framework.polynomial_data_structure
