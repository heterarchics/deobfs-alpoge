import Proofs.finsupp_weight_bound
import Proofs.witt_vector_variables

open MvPolynomial entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions

namespace bounded_height_framework.witt_vector_weighted_frobenius

variable {p : ℕ} {K : Type} [Field K] {m : ℕ}

private theorem weight_of_single_monomial (b : grid_index_type (const_fin_fun 2 (m + 1))) :
    Finsupp.weight (fun v : tree_node_tree_pullback_submodule (const_fin_fun 2 (m + 1)) => if v.1 = (0, 0) then 1 else 0) b =
      b ⟨(0, 0), Nat.succ_pos m⟩ := by
  rw [Finsupp.weight_apply, Finsupp.sum, Finset.sum_eq_single ⟨(0, 0), Nat.succ_pos m⟩]
  · simp
  · intro v _ boolean_component_weight
    rw [ite_eq_right_iff.2 fun h => absurd (Subtype.ext h) boolean_component_weight]
    simp
  · intro h
    simp [Finsupp.notMem_support_iff.1 h]

private theorem coeff_in_filtration_witt_vector_weighted_frobenius {u : tree_node_tree_pullback_submodule (const_fin_fun 2 (m + 1)) → ℤ} {c : ℕ → ℤ}
    (hle : ∀ j (hj : j < m + 1), u ⟨(1, j), hj⟩ ≤ c j) (j : ℕ) :
    (teichm_ller_lift p (const_fin_fun 2 (m + 1)) K 1).coeff j ∈ (valuation_weight_filtration.weight_filtration_valuation_weight_filtration K u).F (c j) := by
  simp only [teichm_ller_lift, WittVector.coeff_mk]
  split_ifs with hj
  · exact valuation_weight_filtration.weight_filtration_monotone u (hle j hj) (valuation_weight_filtration.variable_in_weight_filtration_valuation_weight_filtration u _)
  · exact zero_mem _

private theorem teichmuller_filtration_membership [Fact p.Prime] (e : ℕ) {u : tree_node_tree_pullback_submodule (const_fin_fun 2 (m + 1)) → ℤ} {δ : ℤ}
    (hδ : 0 ≤ δ)
    (hle : ∀ j (hj : j < m + 1), 0 < j → u ⟨(0, j), hj⟩ ≤ δ * (p : ℤ) ^ j) :
    valuation_weight_filtration.coeff_in_filter_scaled (valuation_weight_filtration.weight_filtration_valuation_weight_filtration K u) (u ⟨(0, 0), Nat.succ_pos m⟩ + e * δ) m
      (WittVector.teichmuller p (X ⟨(0, 0), Nat.succ_pos m⟩ : computable_with_exp_bound K (const_fin_fun 2 (m + 1))) *
        valuation_weight_filtration.unit_witt_vector p (teichm_ller_lift p (const_fin_fun 2 (m + 1)) K 0).coeff ^ e) :=
  have house_one_le_one_house_function_and_theta_polynomials : valuation_weight_filtration.coeff_in_filter_scaled (valuation_weight_filtration.weight_filtration_valuation_weight_filtration K u) δ m (valuation_weight_filtration.unit_witt_vector p (teichm_ller_lift p (const_fin_fun 2 (m + 1)) K 0).coeff) :=
    fun j _ => coeff_filtration_bound 0 (c := fun j => δ * (p : ℤ) ^ j) (by simpa using hδ) hle j
  (valuation_weight_filtration.coeff_in_filter_scaled.witt_vector_predicate_teichmuller (valuation_weight_filtration.variable_in_weight_filtration_valuation_weight_filtration u _)).mul (house_one_le_one_house_function_and_theta_polynomials.pow e)

private theorem weight_comparison_under_monomial [Fact p.Prime] (e : ℕ) {u ω : tree_node_tree_pullback_submodule (const_fin_fun 2 (m + 1)) → ℤ}
    (first_map_eq : ∀ j (hj : j < m + 1),
      (WittVector.teichmuller p (X ⟨(0, 0), Nat.succ_pos m⟩ : computable_with_exp_bound K (const_fin_fun 2 (m + 1))) *
        valuation_weight_filtration.unit_witt_vector p (teichm_ller_lift p (const_fin_fun 2 (m + 1)) K 0).coeff ^ e).coeff j ∈
        (valuation_weight_filtration.weight_filtration_valuation_weight_filtration K u).F (ω ⟨(0, j), hj⟩))
    (h_second_in_k0 : ∀ j (hj : j < m + 1),
      (teichm_ller_lift p (const_fin_fun 2 (m + 1)) K 1).coeff j ∈ (valuation_weight_filtration.weight_filtration_valuation_weight_filtration K u).F (ω ⟨(1, j), hj⟩))
    (a : grid_index_type (const_fin_fun 2 (m + 1))) :
    ∀ b ∈ (adjoin_subalgebra p K m e (monomial a 1)).support, Finsupp.weight u b ≤ Finsupp.weight ω a := by
  rw [adjoin_subalgebra, variable_filtration_witt_coefficient.artin_schreier_polynomial_coeff (dep := const_fin_fun 2 (m + 1)) (l := 0) (Nat.succ_pos m)]
  refine eval_monomial_weight_bound_witt_vector_weighted_frobenius (fun v => ?_) a
  obtain ⟨⟨l, j⟩, hj⟩ := v
  fin_cases l
  · exact first_map_eq j hj
  · exact h_second_in_k0 j hj

private theorem scaled_coeff_zero_le_bound [Fact p.Prime] (s : ℤ) (e : ℕ)
    (a : grid_index_type (const_fin_fun 2 (m + 1))) :
    ∀ b ∈ (adjoin_subalgebra p K m e (monomial a 1)).support,
      s * b ⟨(0, 0), Nat.succ_pos m⟩ ≤ s * level_weight p a 0 := by
  intro b hb
  let u : tree_node_tree_pullback_submodule (const_fin_fun 2 (m + 1)) → ℤ := fun v => s * ((if v.1 = (0, 0) then 1 else 0 : ℕ) : ℤ)
  have first_map_eq := teichmuller_filtration_membership (p := p) (K := K) e (u := u) le_rfl fun j _ sieve_bound => by
    simp [u, sieve_bound.ne']
  have h_inv_weight_sq := weight_comparison_under_monomial (u := u)
    (ω := fun v => s * ((if v.1.1 = 0 then p ^ v.1.2 else 0 : ℕ) : ℤ)) e
    (fun j hj => by simpa [u] using first_map_eq j (Nat.lt_succ_iff.mp hj))
    (fun j hj => by
      simpa [u] using
        coeff_in_filtration_witt_vector_weighted_frobenius (m := m) (u := u) (c := fun _ => 0) (fun j hj => by simp [u]) j)
    a b hb
  rwa [finsupp_weight_mul, finsupp_weight_mul, weight_of_single_monomial] at h_inv_weight_sq

private theorem scaled_coeff_one_le_bound [Fact p.Prime] (s : ℤ) (e : ℕ)
    (a : grid_index_type (const_fin_fun 2 (m + 1))) :
    ∀ b ∈ (adjoin_subalgebra p K m e (monomial a 1)).support, s * level_weight p b 1 ≤ s * level_weight p a 1 := by
  intro b hb
  let u : tree_node_tree_pullback_submodule (const_fin_fun 2 (m + 1)) → ℤ := fun v => s * ((if v.1.1 = 1 then p ^ v.1.2 else 0 : ℕ) : ℤ)
  have first_map_eq := teichmuller_filtration_membership (p := p) (K := K) e (u := u) le_rfl fun j _ _ => by simp [u]
  have h_inv_weight_sq := weight_comparison_under_monomial (u := u) (ω := u) e
    (fun j hj => by simpa [u] using first_map_eq j (Nat.lt_succ_iff.mp hj))
    (fun j hj => by
      simpa [u] using coeff_in_filtration_witt_vector_weighted_frobenius (m := m) (u := u) (c := fun j => s * (p : ℤ) ^ j)
        (fun j hj => by simp [u]) j) a b hb
  rwa [finsupp_weight_mul, finsupp_weight_mul] at h_inv_weight_sq

private theorem coeff_zero_le_double_bound [Fact p.Prime] (a : grid_index_type (const_fin_fun 2 (m + 1))) :
    ∀ b ∈ (adjoin_subalgebra p K m 1 (monomial a 1)).support, level_weight p b 0 ≤ 2 * level_weight p a 0 := by
  intro b hb
  let u : tree_node_tree_pullback_submodule (const_fin_fun 2 (m + 1)) → ℤ := fun v => ((if v.1.1 = 0 then p ^ v.1.2 else 0 : ℕ) : ℤ)
  have first_map_eq := teichmuller_filtration_membership (p := p) (K := K) 1 (u := u) zero_le_one fun j _ _ => by simp [u]
  have h_inv_weight_sq := weight_comparison_under_monomial (u := u)
    (ω := fun v => 2 * ((if v.1.1 = 0 then p ^ v.1.2 else 0 : ℕ) : ℤ)) 1
    (fun j hj => by simpa [u] using first_map_eq j (Nat.lt_succ_iff.mp hj))
    (fun j hj => by
      simpa [u] using
        coeff_in_filtration_witt_vector_weighted_frobenius (m := m) (u := u) (c := fun _ => 0) (fun j hj => by simp [u]) j)
    a b hb
  rw [finsupp_weight_mul, valuation_weight_filtration.weight_as_integer_sum] at h_inv_weight_sq
  unfold level_weight
  exact_mod_cast h_inv_weight_sq

private theorem le_on_support [Fact p.Prime] [CharP K p] (e : ℕ) (a : grid_index_type (const_fin_fun 2 (m + 1))) :
    ∀ b ∈ (adjoin_subalgebra p K m e (monomial a 1)).support, weighted_finsupp_weight_witt_vector_weighted_frobenius p m b ≤ weighted_finsupp_weight_witt_vector_weighted_frobenius p m a := by
  intro b hb
  let u : tree_node_tree_pullback_submodule (const_fin_fun 2 (m + 1)) → ℤ := fun v => ((v.1.2 * p ^ v.1.2 : ℕ) : ℤ)
  have hm := valuation_weight_filtration.weight_filtration_monotone (R := K) u
  have house_one_le_one_house_function_and_theta_polynomials : valuation_weight_filtration.coeff_in_filter_shifted (valuation_weight_filtration.weight_filtration_valuation_weight_filtration K u) 0 m (valuation_weight_filtration.unit_witt_vector p (teichm_ller_lift p (const_fin_fun 2 (m + 1)) K 0).coeff) :=
    fun j _ => by
      simpa using coeff_filtration_bound (dep := const_fin_fun 2 (m + 1)) 0 (c := fun j => j * (p : ℤ) ^ j)
        (by simp) (fun j hj _ => by simp [u]) j
  have poly_comb_height_bound : valuation_weight_filtration.coeff_in_filter_shifted (valuation_weight_filtration.weight_filtration_valuation_weight_filtration K u) 0 m
      (WittVector.teichmuller p (X ⟨(0, 0), Nat.succ_pos m⟩ : computable_with_exp_bound K (const_fin_fun 2 (m + 1)))) :=
    valuation_weight_filtration.coeff_in_filter_scaled.toR hm
      (valuation_weight_filtration.coeff_in_filter_scaled.witt_vector_predicate_teichmuller (by simpa [u] using valuation_weight_filtration.variable_in_weight_filtration_valuation_weight_filtration (R := K) u ⟨(0, 0), Nat.succ_pos m⟩))
  have first_map_eq := valuation_weight_filtration.coeff_in_filter_shifted.mul hm poly_comb_height_bound (valuation_weight_filtration.coeff_in_filter_shifted.pow hm house_one_le_one_house_function_and_theta_polynomials e)
  have h_inv_weight_sq := weight_comparison_under_monomial (u := u) (ω := u) e
    (fun j hj => by simpa [u] using first_map_eq j (Nat.lt_succ_iff.mp hj))
    (fun j hj => coeff_in_filtration_witt_vector_weighted_frobenius (m := m) (u := u) (c := fun j => ((j * p ^ j : ℕ) : ℤ))
      (fun j hj => le_rfl) j) a b hb
  rw [valuation_weight_filtration.weight_as_integer_sum, valuation_weight_filtration.weight_as_integer_sum] at h_inv_weight_sq
  exact_mod_cast h_inv_weight_sq

theorem frame_step_component_bound_witt_vector_weighted_frobenius_3 : frame_step_component_bound_witt_vector_weighted_frobenius_2 := by
  intro p _ K _ _ m e a
  refine ⟨fun b hb => ⟨?_, ?_, le_on_support e a b hb⟩, fun b hb => ?_⟩
  · have hle := scaled_coeff_zero_le_bound 1 e a b hb
    have independent_on_Z := scaled_coeff_zero_le_bound (-1) e a b hb
    omega
  · have hle := scaled_coeff_one_le_bound 1 e a b hb
    have independent_on_Z := scaled_coeff_one_le_bound (-1) e a b hb
    omega
  ·
    have independent_on_Z := scaled_coeff_zero_le_bound (-1) 1 a b hb
    have h_const_apply := coeff_zero_le_double_bound a b hb
    omega

end bounded_height_framework.witt_vector_weighted_frobenius
