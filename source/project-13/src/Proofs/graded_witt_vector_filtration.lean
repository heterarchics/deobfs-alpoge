import Proofs.witt_vector_frobenius_2
import Proofs.witt_vector_valuation
import Proofs.teichmuller_witt_frobenius
import Proofs.witt_vector_valuation_rename

section

noncomputable section
namespace bounded_height_framework.height_bound_framework.polynomial_data_structure
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

namespace filtered_module_membership

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

theorem weighted_homogeneous_in_filtered_module {m N₀ D : ℕ} {P : computable_with_exp_bound K (const_fin_fun 2 (m + 1))}
    (hP : P.IsWeightedHomogeneous (witt_p_weight p (const_fin_fun 2 (m + 1))) N₀) (hN : N₀ ≤ p ^ m * D) :
    P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 D := by
  refine mem_closed_sublevel_iff.2 fun a ha => ?_
  have hw : Finsupp.weight (witt_p_weight p (const_fin_fun 2 (m + 1))) a = N₀ := hP (mem_support_iff.1 ha)
  have hw' : (N₀ : ℝ) = ∑ v ∈ a.support, (a v : ℝ) * (p : ℝ) ^ v.1.2 := by
    rw [← hw, Finsupp.weight_apply, Finsupp.sum]
    push_cast
    simp [witt_p_weight, smul_eq_mul]
  have pm_intertwining : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  rw [polynomial_weight_bounds.poly_weight_finsupp_sum]
  simp_rw [← mul_div_assoc]
  rw [← Finset.sum_div, ← hw', div_le_iff₀ pm_intertwining]
  have : ((N₀ : ℕ) : ℝ) ≤ ((p ^ m * D : ℕ) : ℝ) := Nat.cast_le.2 hN
  push_cast at this
  linarith

theorem mul_mem_span_mul_ball_add {ι : Type} {dep : ι → ℕ} {ω : ι → ℝ} {I : Submodule K (computable_with_exp_bound K dep)} {A B : ℝ}
    {s t : computable_with_exp_bound K dep} (hs : s ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω B) (ht : t ∈ I * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω A) :
    s * t ∈ I * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (A + B) := by
  induction ht using Submodule.mul_induction_on' with
  | mem_mul_mem i hi u hu =>
    rw [mul_left_comm]
    exact Submodule.mul_mem_mul hi (by rw [mul_comm]; exact mul_mem_valuation_set_graded_ideal_witt_constructions_2 hu hs)
  | add x _ z _ hx hz =>
    rw [mul_add]
    exact add_mem hx hz

end filtered_module_membership

end bounded_height_framework.height_bound_framework.polynomial_data_structure

end

end

section

noncomputable section
namespace bounded_height_framework.height_bound_framework.polynomial_data_structure
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

namespace graded_subgroup_construction

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι : Type} (dep : ι → ℕ)

def graded_subgroup_instance (m : ℕ) (ω : ι → ℝ) (lam : ℝ) : valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant (computable_with_exp_bound K dep) where
  F γ := (weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (γ * lam / p ^ m)).toAddSubgroup
  one := by
    have h := pow_mem_valuation_set_graded_ideal_witt_constructions_2 (p := p) (dep := dep) (K := K) (ω := ω) (Q := 0)
        (zero_mem (weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω 0)) 0
    simpa using h
  mul := fun {x y a b} ha hb => by
    have h := mul_mem_valuation_set_graded_ideal_witt_constructions_2 (p := p) ha hb
    show a * b ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (((x + y : ℤ) : ℝ) * lam / p ^ m)
    convert h using 2
    push_cast
    ring

def vars_avoiding_subgroup (u : tree_node_tree_pullback_submodule dep) : valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant (computable_with_exp_bound K dep) where
  F _ :=
    { carrier := {P | u ∉ P.vars}
      add_mem' := fun {a b} ha hb h => by
        classical
        exact (Finset.mem_union.1 (vars_add_subset a b h)).elim ha hb
      zero_mem' := by simp
      neg_mem' := fun {a} ha => by simpa [vars_neg] using ha }
  one := by simp
  mul := fun {_ _ a b} ha hb h => by
    classical
    exact (Finset.mem_union.1 (vars_mul a b h)).elim ha hb

end graded_subgroup_construction

theorem graded_inverse_approximation_existence_instance : graded_subgroup_construction := by
  intro p _ K _ _ ι dep m y
  refine ⟨bounded_height_framework.height_bound_implications.derivation_on_polynomial_ring.witt_vector_char_poly_partial_sum (m + 1) y, ?_, ?_, ?_⟩
  · rw [bounded_height_framework.height_bound_implications.derivation_on_polynomial_ring.truncate_frobenius_times_teichmuller]
    exact congrArg _ (map_pow _ _ _).symm
  · intro ω lam _ _ hy j hj
    have hI : valuation_weight_filtration.coeff_in_filter_scaled (graded_subgroup_construction.graded_subgroup_instance p K dep m ω lam) 1 m y := fun i hi => by
      show y.coeff i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω _
      convert hy i hi using 2
      push_cast
      ring
    have h := bounded_height_framework.height_bound_implications.derivation_on_polynomial_ring.frobenius_preserves_weighted_homogeneous (m + 1) hI j hj
    change _ ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω _ at h
    convert h using 2
    push_cast
    ring
  · intro u hu j hj
    exact bounded_height_framework.height_bound_implications.derivation_on_polynomial_ring.frobenius_preserves_weighted_homogeneous (Φ := graded_subgroup_construction.vars_avoiding_subgroup K dep u) (m + 1) (D := y)
        (fun i hi => hu i hi) j hj

end bounded_height_framework.height_bound_framework.polynomial_data_structure

end

end

section

noncomputable section
namespace bounded_height_framework.height_bound_framework.polynomial_data_structure
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework.height_bound_monomial_system bounded_height_framework.height_bound_framework

namespace valuation_set_submodule_bounds

section valuation_linear_combination_transcendence
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}

theorem norm_monotonicity {ω : ι → ℝ} {γ γ' : ℝ} (h : γ ≤ γ') {Q : computable_with_exp_bound K dep} (hQ : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω γ) :
    Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω γ' :=
  mem_closed_sublevel_iff.2 fun a ha => (mem_closed_sublevel_iff.1 hQ a ha).trans h

theorem valuation_set_contains_scalars (ω : ι → ℝ) (c : K) : algebraMap K (computable_with_exp_bound K dep) c ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω 0 := by
  have h := pow_mem_valuation_set_graded_ideal_witt_constructions_2 (Submodule.zero_mem (weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω 0)) 0
  rw [pow_zero, Nat.cast_zero, zero_mul] at h
  rw [Algebra.algebraMap_eq_smul_one]
  exact Submodule.smul_mem _ _ h

theorem submodule_valuation_monotone (N : Submodule K (computable_with_exp_bound K dep)) {c c' : ℝ} (h : c ≤ c') {x : computable_with_exp_bound K dep}
    (hx : x ∈ N * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 c) : x ∈ N * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 c' :=
  Submodule.mul_le.2 (fun _ hu _ boolean_component_weight => Submodule.mul_mem_mul hu (norm_monotonicity h boolean_component_weight)) hx

omit [Fact p.Prime] in
theorem submodule_join_filtration (N N' : Submodule K (computable_with_exp_bound K dep)) {c : ℝ} {x : computable_with_exp_bound K dep}
    (hx : x ∈ N * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 c) :
    x ∈ (N' ⊔ N) * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 c :=
  Submodule.mul_le.2 (fun _ hu _ boolean_component_weight => Submodule.mul_mem_mul (Submodule.mem_sup_right hu) boolean_component_weight) hx

theorem mul_mem_span_mul_ball_add (N : Submodule K (computable_with_exp_bound K dep)) {c c' : ℝ} {x y : computable_with_exp_bound K dep}
    (hx : x ∈ N * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 c) (hy : y ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 c') :
        x * y ∈ N * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 (c + c') := by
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
  refine norm_monotonicity ?_ (mul_mem_valuation_set_graded_ideal_witt_constructions_2 (pow_mem_valuation_set_graded_ideal_witt_constructions_2 hx i) (pow_mem_valuation_set_graded_ideal_witt_constructions_2 hy (n - 1 - i)))
  have h : (i : ℝ) + ((n - 1 - i : ℕ) : ℝ) ≤ n := by
    rw [← Nat.cast_add]
    exact Nat.cast_le.2 (by omega)
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right h hc

end valuation_linear_combination_transcendence

theorem degree_bound_lower_estimate_valuation_set_submodule_bounds {q s l m κ r : ℕ} (hq : 1 ≤ q) (hr : 2 ≤ r) :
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
  have h_one_le_pow_2 : 1 ≤ r ^ 4 := Nat.one_le_pow _ _ (by omega)
  have hΨ : (r ^ 2 + 1) * r ^ 2 ≤ 2 * r ^ 4 := by nlinarith [Nat.one_le_pow 2 r (by omega)]
  have h1 : 2 * bound_r_s_l_m r s l m ≤ r ^ 4 * bound_m_times_base s l m := by
    calc 2 * bound_r_s_l_m r s l m ≤ r * (2 * (spectral_decomposition_core m * l)) := by nlinarith
      _ ≤ r ^ 4 * bound_m_times_base s l m := Nat.mul_le_mul h_r_le_r_pow4 hC
  have h2 : bound_s_l_m_alt s l m * ((r ^ 2 + 1) * r ^ 2) ≤ r ^ 4 * bound_m_times_base s l m := by
    calc bound_s_l_m_alt s l m * ((r ^ 2 + 1) * r ^ 2) ≤ spectral_decomposition_core m * l * (2 * r ^ 4) := Nat.mul_le_mul hG hΨ
      _ = r ^ 4 * (2 * (spectral_decomposition_core m * l)) := by ring
      _ ≤ r ^ 4 * bound_m_times_base s l m := Nat.mul_le_mul_left _ hC
  have h3 : bound_s_l_m_alt s l m ≤ r ^ 4 * bound_m_times_base s l m :=
    (hG.trans (by omega)).trans (Nat.le_mul_of_pos_left _ h_one_le_pow_2)
  set Y := bound_q_m q m + bound_m_times_base s l m + bound_q_s_l_m q s l m + power_sum_coefficient_sequence 1 q s l m κ (1 + 1) with hY
  have hY' : power_sum_coefficient_sequence 1 q s l m κ (1 + 1) = 64 * (bound_q_s_l_m q s l m + κ + 1) := by
    simp [power_sum_coefficient_sequence, bound_with_kappa]
  have hqr : 1 ≤ q * r ^ 4 := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
  have h_r_bound_le_qy : r ^ 4 * bound_m_times_base s l m ≤ q * r ^ 4 * Y :=
    calc r ^ 4 * bound_m_times_base s l m ≤ q * r ^ 4 * bound_m_times_base s l m := by nlinarith
      _ ≤ q * r ^ 4 * Y := Nat.mul_le_mul_left _ (by omega)
  have h_bound_plus_kappa : bound_q_s_l_m q s l m + κ ≤ q * r ^ 4 * Y :=
      (show bound_q_s_l_m q s l m + κ ≤ Y by omega).trans (Nat.le_mul_of_pos_left _ hqr)
  have hA : bound_q_m q m * bound_s_l_m_alt s l m = bound_q_s_l_m q s l m := rfl
  have e : bound_s_l_m_alt s l m * (bound_q_m q m + (r ^ 2 + 1) * r ^ 2 + 1) =
      bound_q_s_l_m q s l m + bound_s_l_m_alt s l m * ((r ^ 2 + 1) * r ^ 2) + bound_s_l_m_alt s l m := by
    rw [← hA]; ring
  rw [hA, e, show global_bound_constant 1 q r s l m κ = 100 * (q * r ^ 4 * Y) by unfold global_bound_constant; ring]
  omega

end valuation_set_submodule_bounds

end bounded_height_framework.height_bound_framework.polynomial_data_structure

end

end

section

noncomputable section
namespace bounded_height_framework.height_bound_framework.polynomial_data_structure
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework.height_bound_monomial_system bounded_height_framework.height_bound_framework

namespace valuation_set_filtration_properties

section holds
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [Field K] {ω : ι → ℝ}

theorem poly_weight_monotone {x y : ℝ} {Q : computable_with_exp_bound K dep} (hQ : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω x) (h : x ≤ y) :
    Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω y :=
  mem_closed_sublevel_iff.2 fun a ha => (mem_closed_sublevel_iff.1 hQ a ha).trans h

theorem product_submodule_monotone_filtered_submodule_main_theorem {M M' N N' : Submodule K (computable_with_exp_bound K dep)} (hM : M ≤ M') (hN : N ≤ N') {x : computable_with_exp_bound K dep}
    (hx : x ∈ M * N) : x ∈ M' * N' :=
  Submodule.mul_le.2 (fun _ ha _ hb => Submodule.mul_mem_mul (hM ha) (hN hb)) hx

theorem weighted_set_monotone {x y : ℝ} (h : x ≤ y) : weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω x ≤ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω y :=
  fun _ hQ => poly_weight_monotone hQ h

end holds

section power_two_le_n
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

theorem constant_poly_membership {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ) (y : ι) :
    map_stab p (fun _ : ι => m + 1) K (X y) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => m + 1) K 1 1 := by
  simpa using witt_filtration_valuation_bound.weight_eq_subset_weight_le (algebra_map_homogeneous_degree_bound (p := p) (dep := fun _ : ι => m + 1) (K := K)
    (fun _ => Nat.le_add_left 1 m) (isHomogeneous_X K y))

end power_two_le_n

section block_diagonal_algebra_embedding
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

omit [Fact p.Prime] in
theorem null_space_step {ι κ φ : Type} {n k : ℕ} {rr : tree_lift_data p κ (computable_with_exp_bound K fun _ : ι => n)}
    {τ : ι → ℝ} {γ : ℕ → ℝ} {U : ℕ → φ → computable_with_exp_bound K fun _ : ι => n} {j : ℕ} {x : computable_with_exp_bound K fun _ : ι => n}
    (h1 : x ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K 1 k) (h2 : x ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K τ (γ j))
    (h3 : ∀ f, x ∈ (Submodule.span K {U j f} ⊔ evaluation_submodule_bounded_height_framework p K n k rr ⊔ bounded_height_framework.null p K n k rr τ γ U j) *
      weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K 1 k) :
    x ∈ bounded_height_framework.null p K n k rr τ γ U (j + 1) := by
  rw [bounded_height_framework.null]
  exact Submodule.mem_sup_right (Submodule.mem_inf.2
      ⟨Submodule.mem_inf.2 ⟨h1, h2⟩, (Submodule.mem_iInf _).2 h3⟩)

end block_diagonal_algebra_embedding

theorem constants_pos_and_bounds {q s l m κ d r : ℕ} (hd : 1 ≤ d) (hq : 1 ≤ q) (hr : 2 ≤ r) :
    d * global_bound_constant 1 q r s l m κ ≤ global_bound_constant d q r s l m κ ∧
    2 * bound_div_16 q r s l m κ + bound_r_s_l_m r s l m + κ + bound_q_s_l_m q s l m ≤ global_bound_constant 1 q r s l m κ / 2 ∧
    bound_s_l_m_alt s l m + 2 * bound_div_16 q r s l m κ ≤ global_bound_constant 1 q r s l m κ := by
  have hB : power_sum_coefficient_sequence 1 q s l m κ (1 + 1) ≤ power_sum_coefficient_sequence d q s l m κ (d + 1) := by
    simp only [power_sum_coefficient_sequence]
    refine Nat.mul_le_mul_right _ ((Nat.pow_le_pow_right (by norm_num)
        (by omega : 1 + 1 ≤ d + 1)).trans
      (Nat.pow_le_pow_left (by omega) _))
  have hκ : κ ≤ power_sum_coefficient_sequence 1 q s l m κ (1 + 1) := by
    simp only [power_sum_coefficient_sequence, bound_with_kappa]
    rw [show (8 * 1) ^ (1 + 1) = 64 by norm_num]; omega
  have hlead : bound_s_l_m_alt s l m ≤ bound_q_s_l_m q s l m := by
    unfold bound_q_s_l_m bound_q_m; exact Nat.le_mul_of_pos_left _ (by positivity)
  have h_product_rule : bound_r_s_l_m r s l m ≤ r * bound_m_times_base s l m := by
    have h1 : bound_r_s_l_m r s l m ≤ r * (spectral_decomposition_core m * l) := by
      unfold bound_r_s_l_m
      calc spectral_decomposition_core m * ((r - 1) * l - (s + 1) * r) ≤ spectral_decomposition_core m * (r * l) :=
            Nat.mul_le_mul_left _ ((Nat.sub_le _ _).trans (Nat.mul_le_mul_right l (Nat.sub_le r 1)))
        _ = r * (spectral_decomposition_core m * l) := by ring
    have h2 : spectral_decomposition_core m * l ≤ bound_m_times_base s l m := by
      unfold bound_m_times_base bound_s_l_m
      have e : 2 * spectral_decomposition_core m * (l + s) = spectral_decomposition_core m * l + (spectral_decomposition_core m * l + 2 * spectral_decomposition_core m * s) := by ring
      calc spectral_decomposition_core m * l ≤ 2 * spectral_decomposition_core m * (l + s) := by rw [e]; exact Nat.le_add_right _ _
        _ ≤ (m + 1) * (2 * spectral_decomposition_core m * (l + s)) := Nat.le_mul_of_pos_left _ (by omega)
    exact h1.trans (Nat.mul_le_mul_left _ h2)
  set X₁ := bound_q_m q m + bound_m_times_base s l m + bound_q_s_l_m q s l m + power_sum_coefficient_sequence 1 q s l m κ (1 + 1) with hX₁
  have h_r_le_r_pow4 : r ≤ r ^ 4 := Nat.le_self_pow (by norm_num) r
  have h_poly_eval : bound_r_s_l_m r s l m ≤ r ^ 4 * X₁ := h_product_rule.trans (Nat.mul_le_mul h_r_le_r_pow4 (by omega))
  have norm_map_le_2 : X₁ ≤ r ^ 4 * X₁ := Nat.le_mul_of_pos_left _ (by positivity)
  have h_pow_bound_2 : r ^ 4 * X₁ ≤ q * (r ^ 4 * X₁) := Nat.le_mul_of_pos_left _ (by omega)
  have hS1 : global_bound_constant 1 q r s l m κ = 100 * (q * (r ^ 4 * X₁)) := by
    simp only [global_bound_constant, hX₁]; ring
  have hSd : global_bound_constant d q r s l m κ = 100 * d * q * r ^ 4 *
      (bound_q_m q m + bound_m_times_base s l m + bound_q_s_l_m q s l m + power_sum_coefficient_sequence d q s l m κ (d + 1)) := rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [hS1, hSd]
    have : X₁ ≤ bound_q_m q m + bound_m_times_base s l m + bound_q_s_l_m q s l m + power_sum_coefficient_sequence d q s l m κ
        (d + 1) := by omega
    calc d * (100 * (q * (r ^ 4 * X₁))) = 100 * d * q * r ^ 4 * X₁ := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ this
  · unfold bound_div_16; rw [hS1]; omega
  · unfold bound_div_16; rw [hS1]; omega

end valuation_set_filtration_properties

end bounded_height_framework.height_bound_framework.polynomial_data_structure

end

end
