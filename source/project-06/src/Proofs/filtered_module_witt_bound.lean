module
public import Proofs.teichmuller_witt_scaling
public import Proofs.witt_vector_factorization
public import Proofs.witt_vector_filtration
public import Proofs.polynomial_weight_bounds_2
public import Proofs.weight_grading_norm_formula

@[expose] public section

noncomputable section
namespace bounded_height_framework.height_bound_framework.polynomial_data_structure
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

namespace witt_vector_truncation_bound_weighted_homogeneous_ideal_bound

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

theorem weighted_homogeneous_in_filtered_module {m N₀ D : ℕ} {P : computable_with_exp_bound K (const_fin_fun 2 (m + 1))}
    (hP : P.IsWeightedHomogeneous (weight_power_map p (const_fin_fun 2 (m + 1))) N₀) (hN : N₀ ≤ p ^ m * D) :
    P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 D := by
  refine mem_closed_sublevel_iff.2 fun a ha => ?_
  have hw : Finsupp.weight (weight_power_map p (const_fin_fun 2 (m + 1))) a = N₀ := hP (mem_support_iff.1 ha)
  have hw' : (N₀ : ℝ) = ∑ v ∈ a.support, (a v : ℝ) * (p : ℝ) ^ v.1.2 := by
    rw [← hw, Finsupp.weight_apply, Finsupp.sum]
    push_cast
    simp [weight_power_map, smul_eq_mul]
  have pm_intertwining : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  rw [polynomial_weight_bounds.poly_weight_finsupp_sum]
  simp_rw [← mul_div_assoc]
  rw [← Finset.sum_div, ← hw', div_le_iff₀ pm_intertwining]
  have : ((N₀ : ℕ) : ℝ) ≤ ((p ^ m * D : ℕ) : ℝ) := Nat.cast_le.2 hN
  push_cast at this
  linarith

theorem coeff_zero_in_witt_subgroup (r m q : ℕ) (g₀ : WittVector p K) (θ : Fin q → WittVector p K) (v : Fin q) :
    (interpolation_product p K r m g₀ θ v).coeff 0 ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim r m) K 1 (q / p ^ m) := by
  have hu : ∀ l, (teichm_ller_lift p (ring_dim r m) K l).coeff 0 ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim r m) K 1 (1 / p ^ m) := fun l => by
    simpa using witt_vector_coefficient_valuation_bounds.coeff_j_in_p_pow_ball (ω := 1) m l rfl 0 (Nat.zero_le m)
  have hf : ∀ u ∈ Finset.univ.erase v, (teichm_ller_lift p (ring_dim r m) K move_type.index_one_index_type_constructors_3).coeff 0 -
      C ((θ u).coeff 0) * (teichm_ller_lift p (ring_dim r m) K move_type.index_zero_index_type_constructors_3).coeff 0 ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim r m) K 1 (1 / p ^ m) :=
    fun u _ => sub_mem (hu _) (by simpa using mul_mem_valuation_set_graded_ideal_witt_constructions_2 (witt_vector_coefficient_valuation_bounds.constant_norm_zero ((θ u).coeff 0)) (hu _))
  have H_product_rule := polynomial_weight_bounds.product_in_weight_sum (Finset.univ.erase v) _ (fun _ => 1) _ hf
  simp only [pow_one, Nat.cast_one, one_mul, Finset.sum_const, nsmul_eq_mul] at H_product_rule
  rw [← WittVector.constantCoeff_apply]
  simp only [interpolation_product, map_mul, map_prod, map_sub, WittVector.constantCoeff_apply, WittVector.map_coeff]
  refine witt_vector_coefficient_valuation_bounds.valuation_set_monotone_valuation_set_filtration_properties ?_ (mul_mem_valuation_set_graded_ideal_witt_constructions_2 (witt_vector_coefficient_valuation_bounds.constant_norm_zero (g₀.coeff 0)) H_product_rule)
  have hcard : ((Finset.univ.erase v).card : ℝ) ≤ q := by
    exact_mod_cast (Finset.card_erase_le).trans (by simp)
  have pm_intertwining : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  rw [zero_add, ← div_eq_mul_one_div]
  exact div_le_div_of_nonneg_right hcard pm_intertwining.le

theorem submodule_valuation_mul {ι : Type} {dep : ι → ℕ} {ω : ι → ℝ} {I : Submodule K (computable_with_exp_bound K dep)} {A B : ℝ}
    {s t : computable_with_exp_bound K dep} (hs : s ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω B) (ht : t ∈ I * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω A) :
    s * t ∈ I * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (A + B) := by
  induction ht using Submodule.mul_induction_on' with
  | mem_mul_mem i hi u hu =>
    rw [mul_left_comm]
    exact Submodule.mul_mem_mul hi (by rw [mul_comm]; exact mul_mem_valuation_set_graded_ideal_witt_constructions_2 hu hs)
  | add x _ z _ hx hz =>
    rw [mul_add]
    exact add_mem hx hz

end witt_vector_truncation_bound_weighted_homogeneous_ideal_bound

open witt_vector_truncation_bound_weighted_homogeneous_ideal_bound in
theorem instance_weighted_homogeneous_ideal_bound : witt_vector_truncation_bound_weighted_homogeneous_ideal_bound := by
  intro p _ K _ r m k q g₀ θ v ρ j₀ c' Y w P N₀ D Λ Γ hw hG hP hN mul_ineq hΛ hΓ hx0 hx1 h_nat_degree_eq_2
  set y := interpolation_product p K r m g₀ θ v with hy
  set c := y.coeff 0 ^ (m + 1) with hc
  set x : tree_truncation_data p (Fin 2) (computable_with_exp_bound K (ring_dim r m)) :=
    ![WittVector.teichmuller p c * teichm_ller_lift p (ring_dim r m) K move_type.index_zero_index_type_constructors_3,
      WittVector.map C (θ v) * (WittVector.teichmuller p c * teichm_ller_lift p (ring_dim r m) K move_type.index_zero_index_type_constructors_3) + Y * w] with hx
  set e : tree_truncation_data p (Fin 2) (computable_with_exp_bound K (ring_dim r m)) := ![0, WittVector.map C c' * evaluate_polynomials p K r m ρ j₀ * w] with he
  have homogeneous_scaling_identity : c ^ N₀ * ev K _ (base_pair p K r m) P = ev K _ (x + e) P := by
    rw [← witt_teichmuller_bundle p K (const_fin_fun 2 (m + 1)) _ (base_pair p K r m) c N₀ P hP]
    congr 1
    apply ev_truncate_congruence
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · simp only [x, e, base_pair, Pi.add_apply, Matrix.cons_val_zero, add_zero]
    · have hs := witt_vector_result_alias p K r m q g₀ θ v w hw
      rw [hG, ← hy, ← hc] at hs
      simp only [x, e, base_pair, Pi.add_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [show const_fin_fun 2 (m + 1) 1 = m + 1 from rfl, hs]
      exact congrArg (WittVector.truncate (m + 1)) (by ring)
  have house_pow_le_pow_house : y.coeff 0 ^ (p ^ m * ((m + 1) * D)) = c ^ (p ^ m * D - N₀) * c ^ N₀ := by
    rw [← pow_add, Nat.sub_add_cancel hN, hc, ← pow_mul]
    ring_nf
  have h_pow_bound_8 := evaluation_difference_bound_witt_vector_decomposition p K r m k ρ j₀ c' P x w D Λ Γ (weighted_homogeneous_in_filtered_module hP hN) mul_ineq hΛ hΓ
    (by intro i; fin_cases i; exacts [hx0, hx1]) h_nat_degree_eq_2
  have total_degree_bound_2 : c ^ (p ^ m * D - N₀) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim r m) K 1 ((m + 1) * q * D) := by
    have h1 := pow_mem_valuation_set_graded_ideal_witt_constructions_2 (pow_mem_valuation_set_graded_ideal_witt_constructions_2 (coeff_zero_in_witt_subgroup r m q g₀ θ v) (m + 1)) (p ^ m * D - N₀)
    refine witt_vector_coefficient_valuation_bounds.valuation_set_monotone_valuation_set_filtration_properties ?_ h1
    have pm_intertwining : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
    have hE : ((p ^ m * D - N₀ : ℕ) : ℝ) ≤ (p : ℝ) ^ m * D := by exact_mod_cast Nat.sub_le _ _
    have h_k_exists : ((p ^ m * D - N₀ : ℕ) : ℝ) / (p : ℝ) ^ m ≤ D := by
      rw [div_le_iff₀ pm_intertwining]; linarith
    calc ((p ^ m * D - N₀ : ℕ) : ℝ) * ((m + 1 : ℕ) * (q / (p : ℝ) ^ m))
        = (m + 1) * q * (((p ^ m * D - N₀ : ℕ) : ℝ) / (p : ℝ) ^ m) := by push_cast; ring
      _ ≤ (m + 1) * q * D := mul_le_mul_of_nonneg_left h_k_exists (by positivity)
  have hmul := submodule_valuation_mul total_degree_bound_2 h_pow_bound_8
  have heq : ((Λ + Γ + (m + 1) * q) * D : ℝ) = (Λ + Γ) * D + (m + 1) * q * D := by ring
  rw [heq, house_pow_le_pow_house, mul_assoc (c ^ (p ^ m * D - N₀)), homogeneous_scaling_identity, ← mul_sub]
  exact hmul

end bounded_height_framework.height_bound_framework.polynomial_data_structure
