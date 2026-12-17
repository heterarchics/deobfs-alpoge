import Proofs.witt_frobenius_weighted

open MvPolynomial entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions

namespace bounded_height_framework_2.witt_vector_weighted_frobenius

variable {p : ℕ} {K : Type} [Field K] {m : ℕ}

private theorem finsupp_weight_scalar_multiplication {σ : Type} (s : ℤ) (w : σ → ℕ) (a : σ →₀ ℕ) :
    Finsupp.weight (fun v => s * (w v : ℤ)) a = s * Finsupp.weight w a := by
  simp [Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, mul_left_comm]

private theorem weight_of_indicator_function (b : spanning_communicator_condition (const_fin_fun 2 (m + 1))) :
    Finsupp.weight (fun v : tree_node_tree_pullback_submodule (const_fin_fun 2 (m + 1)) => if v.1 = (0, 0) then 1 else 0) b =
      b ⟨(0, 0), Nat.succ_pos m⟩ := by
  rw [Finsupp.weight_apply, Finsupp.sum, Finset.sum_eq_single ⟨(0, 0), Nat.succ_pos m⟩]
  · simp
  · intro v _ ratio_le_sum_cross
    rw [ite_eq_right_iff.2 fun h => absurd (Subtype.ext h) ratio_le_sum_cross]
    simp
  · intro h
    simp [Finsupp.notMem_support_iff.1 h]

private theorem evaluation_support_weight_bound {u ω : tree_node_tree_pullback_submodule (const_fin_fun 2 (m + 1)) → ℤ}
    {z : valuation_ring_structure p (Fin 2) (computable_with_exp_bound K (const_fin_fun 2 (m + 1)))}
    (hz : ∀ v : tree_node_tree_pullback_submodule (const_fin_fun 2 (m + 1)), (z v.1.1).coeff v.1.2 ∈ (valuation_weight_filtration.weight_filtration_valuation_weight_filtration K u).F (ω v))
    (a : spanning_communicator_condition (const_fin_fun 2 (m + 1))) :
    ∀ b ∈ (ev K _ z (monomial a 1)).support, Finsupp.weight u b ≤ Finsupp.weight ω a := by
  refine valuation_weight_filtration.weight_filtration_mem_iff.1 (valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant.aeval_in_filtered_ring_exact_weight _ (fun r => ?_) ω _ _ _ (fun v _ => hz v) fun b hb => ?_)
  · rw [algebraMap_eq]; exact valuation_weight_filtration.constant_in_weight_filtration_zero u r
  · rw [Finset.mem_singleton.1 (support_monomial_subset hb)]

private theorem coeff_zero_of_X_is_X :
    (teichm_ller_lift p (const_fin_fun 2 (m + 1)) K 0).coeff 0 = (X ⟨(0, 0), Nat.succ_pos m⟩ : computable_with_exp_bound K (const_fin_fun 2 (m + 1))) := by
  simp [teichm_ller_lift]

private theorem coeff_filter_membership_from_bounds {u : tree_node_tree_pullback_submodule (const_fin_fun 2 (m + 1)) → ℤ} {c : ℕ → ℤ} (h₀ : 0 ≤ c 0)
    (h : ∀ j (hj : j < m + 1), 0 < j → u ⟨(0, j), hj⟩ ≤ c j) (j : ℕ) :
    (valuation_weight_filtration.unit_witt_vector p (teichm_ller_lift p (const_fin_fun 2 (m + 1)) K 0).coeff).coeff j ∈ (valuation_weight_filtration.weight_filtration_valuation_weight_filtration K u).F (c j) := by
  simp only [valuation_weight_filtration.unit_witt_vector, teichm_ller_lift, WittVector.coeff_mk]
  split_ifs with h₁ h₂
  · subst h₁; exact valuation_weight_filtration.weight_filtration_monotone u h₀ (valuation_weight_filtration.weight_filtration_valuation_weight_filtration K u).one
  · exact valuation_weight_filtration.weight_filtration_monotone u (h j h₂ (Nat.pos_of_ne_zero h₁)) (valuation_weight_filtration.variable_in_weight_filtration_valuation_weight_filtration u _)
  · exact zero_mem _

private theorem coeff_one_filtration_membership {u : tree_node_tree_pullback_submodule (const_fin_fun 2 (m + 1)) → ℤ} {c : ℕ → ℤ}
    (h : ∀ j (hj : j < m + 1), u ⟨(1, j), hj⟩ ≤ c j) (j : ℕ) :
    (teichm_ller_lift p (const_fin_fun 2 (m + 1)) K 1).coeff j ∈ (valuation_weight_filtration.weight_filtration_valuation_weight_filtration K u).F (c j) := by
  simp only [teichm_ller_lift, WittVector.coeff_mk]
  split_ifs with h₁
  · exact valuation_weight_filtration.weight_filtration_monotone u (h j h₁) (valuation_weight_filtration.variable_in_weight_filtration_valuation_weight_filtration u _)
  · exact zero_mem _

private theorem teichmuller_power_support_weight_bound [Fact p.Prime] (e : ℕ) {u ω : tree_node_tree_pullback_submodule (const_fin_fun 2 (m + 1)) → ℤ}
    (h₀ : ∀ j (hj : j < m + 1),
      (WittVector.teichmuller p (X ⟨(0, 0), Nat.succ_pos m⟩ : computable_with_exp_bound K (const_fin_fun 2 (m + 1))) *
        valuation_weight_filtration.unit_witt_vector p (teichm_ller_lift p (const_fin_fun 2 (m + 1)) K 0).coeff ^ e).coeff j ∈
        (valuation_weight_filtration.weight_filtration_valuation_weight_filtration K u).F (ω ⟨(0, j), hj⟩))
    (h₁ : ∀ j (hj : j < m + 1),
      (teichm_ller_lift p (const_fin_fun 2 (m + 1)) K 1).coeff j ∈ (valuation_weight_filtration.weight_filtration_valuation_weight_filtration K u).F (ω ⟨(1, j), hj⟩))
    (a : spanning_communicator_condition (const_fin_fun 2 (m + 1))) :
    ∀ b ∈ (fin2_decompose p K m e (monomial a 1)).support, Finsupp.weight u b ≤ Finsupp.weight ω a := by
  rw [fin2_decompose, coeff_zero_of_X_is_X]
  refine evaluation_support_weight_bound (fun v => ?_) a
  obtain ⟨⟨l, j⟩, hj⟩ := v
  fin_cases l
  · exact h₀ j hj
  · exact h₁ j hj

private theorem scaled_zero_component_weight_inequality [Fact p.Prime] [CharP K p] (s : ℤ) (e : ℕ)
    (a : spanning_communicator_condition (const_fin_fun 2 (m + 1))) :
    ∀ b ∈ (fin2_decompose p K m e (monomial a 1)).support,
      s * b ⟨(0, 0), Nat.succ_pos m⟩ ≤ s * iterated_power_tower_bounded_height_finiteness p a 0 := by
  intro b hb
  let u : tree_node_tree_pullback_submodule (const_fin_fun 2 (m + 1)) → ℤ := fun v => s * ((if v.1 = (0, 0) then 1 else 0 : ℕ) : ℤ)
  have hW : valuation_weight_filtration.coeff_in_filter_scaled (valuation_weight_filtration.weight_filtration_valuation_weight_filtration K u) 0 m (valuation_weight_filtration.unit_witt_vector p (teichm_ller_lift p (const_fin_fun 2 (m + 1)) K 0).coeff) :=
    fun j _ =>
      coeff_filter_membership_from_bounds (m := m) (c := fun j => 0 * (p : ℤ) ^ j) (by simp)
        (fun j hj sieve_bound => by simp [u, sieve_bound.ne']) j
  have hz := (valuation_weight_filtration.coeff_in_filter_scaled.poly_radius_teichmuller (m := m) (p := p)
    (valuation_weight_filtration.variable_in_weight_filtration_valuation_weight_filtration (R := K) u ⟨(0, 0), Nat.succ_pos m⟩)).mul
    (hW.pow e)
  have := teichmuller_power_support_weight_bound (u := u)
    (ω := fun v => s * ((if v.1.1 = 0 then p ^ v.1.2 else 0 : ℕ) : ℤ)) e
    (fun j hj => by simpa [u] using hz j (Nat.lt_succ_iff.mp hj))
    (fun j hj => by
      simpa [u] using
        coeff_one_filtration_membership (m := m) (u := u) (c := fun _ => 0) (fun j hj => by simp [u]) j)
    a b hb
  rwa [finsupp_weight_scalar_multiplication, finsupp_weight_scalar_multiplication, weight_of_indicator_function] at this

private theorem scaled_first_component_weight_inequality [Fact p.Prime] [CharP K p] (s : ℤ) (e : ℕ)
    (a : spanning_communicator_condition (const_fin_fun 2 (m + 1))) :
    ∀ b ∈ (fin2_decompose p K m e (monomial a 1)).support, s * iterated_power_tower_bounded_height_finiteness p b 1 ≤ s * iterated_power_tower_bounded_height_finiteness p a 1 := by
  intro b hb
  let u : tree_node_tree_pullback_submodule (const_fin_fun 2 (m + 1)) → ℤ := fun v => s * ((if v.1.1 = 1 then p ^ v.1.2 else 0 : ℕ) : ℤ)
  have hW : valuation_weight_filtration.coeff_in_filter_scaled (valuation_weight_filtration.weight_filtration_valuation_weight_filtration K u) 0 m (valuation_weight_filtration.unit_witt_vector p (teichm_ller_lift p (const_fin_fun 2 (m + 1)) K 0).coeff) :=
    fun j _ =>
      coeff_filter_membership_from_bounds (m := m) (c := fun j => 0 * (p : ℤ) ^ j) (by simp)
        (fun j hj _ => by simp [u]) j
  have hz := (valuation_weight_filtration.coeff_in_filter_scaled.poly_radius_teichmuller (m := m) (p := p)
    (valuation_weight_filtration.variable_in_weight_filtration_valuation_weight_filtration (R := K) u ⟨(0, 0), Nat.succ_pos m⟩)).mul
    (hW.pow e)
  have := teichmuller_power_support_weight_bound (u := u) (ω := u) e
    (fun j hj => by simpa [u] using hz j (Nat.lt_succ_iff.mp hj))
    (fun j hj => by
      simpa [u] using coeff_one_filtration_membership (m := m) (u := u) (c := fun j => s * (p : ℤ) ^ j)
        (fun j hj => by simp [u]) j) a b hb
  rwa [finsupp_weight_scalar_multiplication, finsupp_weight_scalar_multiplication] at this

private theorem support_coefficient_bound [Fact p.Prime] [CharP K p] (a : spanning_communicator_condition (const_fin_fun 2 (m + 1))) :
    ∀ b ∈ (fin2_decompose p K m 1 (monomial a 1)).support, iterated_power_tower_bounded_height_finiteness p b 0 ≤ 2 * iterated_power_tower_bounded_height_finiteness p a 0 := by
  intro b hb
  let u : tree_node_tree_pullback_submodule (const_fin_fun 2 (m + 1)) → ℤ := fun v => 1 * ((if v.1.1 = 0 then p ^ v.1.2 else 0 : ℕ) : ℤ)
  have hW : valuation_weight_filtration.coeff_in_filter_scaled (valuation_weight_filtration.weight_filtration_valuation_weight_filtration K u) 1 m (valuation_weight_filtration.unit_witt_vector p (teichm_ller_lift p (const_fin_fun 2 (m + 1)) K 0).coeff) :=
    fun j _ =>
      coeff_filter_membership_from_bounds (m := m) (c := fun j => 1 * (p : ℤ) ^ j) (by simp)
        (fun j hj _ => by simp [u]) j
  have hz := (valuation_weight_filtration.coeff_in_filter_scaled.poly_radius_teichmuller (m := m) (p := p)
    (valuation_weight_filtration.variable_in_weight_filtration_valuation_weight_filtration (R := K) u ⟨(0, 0), Nat.succ_pos m⟩)).mul
    (hW.pow 1)
  have := teichmuller_power_support_weight_bound (u := u)
    (ω := fun v => 2 * ((if v.1.1 = 0 then p ^ v.1.2 else 0 : ℕ) : ℤ)) 1
    (fun j hj => by
      convert hz j (Nat.lt_succ_iff.mp hj) using 2
      simp [u])
    (fun j hj => by
      simpa [u] using
        coeff_one_filtration_membership (m := m) (u := u) (c := fun _ => 0) (fun j hj => by simp [u]) j)
    a b hb
  rw [finsupp_weight_scalar_multiplication, finsupp_weight_scalar_multiplication, one_mul] at this
  unfold iterated_power_tower_bounded_height_finiteness
  exact_mod_cast this

private theorem support_weight_monotone [Fact p.Prime] [CharP K p] (e : ℕ) (a : spanning_communicator_condition (const_fin_fun 2 (m + 1))) :
    ∀ b ∈ (fin2_decompose p K m e (monomial a 1)).support, weighted_finsupp_weight_witt_vector_weighted_frobenius p m b ≤ weighted_finsupp_weight_witt_vector_weighted_frobenius p m a := by
  intro b hb
  let u : tree_node_tree_pullback_submodule (const_fin_fun 2 (m + 1)) → ℤ := fun v => ((v.1.2 * p ^ v.1.2 : ℕ) : ℤ)
  have hm := valuation_weight_filtration.weight_filtration_monotone (R := K) u
  have hW : valuation_weight_filtration.coeff_in_filter_shifted (valuation_weight_filtration.weight_filtration_valuation_weight_filtration K u) 0 m (valuation_weight_filtration.unit_witt_vector p (teichm_ller_lift p (const_fin_fun 2 (m + 1)) K 0).coeff) :=
    fun j _ =>
      coeff_filter_membership_from_bounds (m := m) (c := fun j => (0 + j) * (p : ℤ) ^ j) (by simp)
        (fun j hj _ => by simp [u]) j
  have hT : valuation_weight_filtration.coeff_in_filter_shifted (valuation_weight_filtration.weight_filtration_valuation_weight_filtration K u) 0 m
      (WittVector.teichmuller p (X ⟨(0, 0), Nat.succ_pos m⟩ : computable_with_exp_bound K (const_fin_fun 2 (m + 1)))) :=
    valuation_weight_filtration.coeff_in_filter_scaled.toR hm
      (valuation_weight_filtration.coeff_in_filter_scaled.poly_radius_teichmuller (by simpa [u] using valuation_weight_filtration.variable_in_weight_filtration_valuation_weight_filtration (R := K) u ⟨(0, 0), Nat.succ_pos m⟩))
  have hz := valuation_weight_filtration.coeff_in_filter_shifted.mul hm hT (valuation_weight_filtration.coeff_in_filter_shifted.pow hm hW e)
  have := teichmuller_power_support_weight_bound (u := u) (ω := u) e
    (fun j hj => by simpa [u] using hz j (Nat.lt_succ_iff.mp hj))
    (fun j hj => coeff_one_filtration_membership (m := m) (u := u) (c := fun j => ((j * p ^ j : ℕ) : ℤ))
      (fun j hj => le_rfl) j) a b hb
  rw [valuation_weight_filtration.weight_nat_to_int_cast, valuation_weight_filtration.weight_nat_to_int_cast] at this
  exact_mod_cast this

theorem frame_step_component_bound_holds : frame_step_component_bound_witt_vector_weighted_frobenius_2 := by
  intro p _ K _ _ m e a
  refine ⟨fun b hb => ⟨?_, ?_, support_weight_monotone e a b hb⟩, fun b hb => ?_⟩
  · have h₁ := scaled_zero_component_weight_inequality 1 e a b hb
    have h₂ := scaled_zero_component_weight_inequality (-1) e a b hb
    omega
  · have h₁ := scaled_first_component_weight_inequality 1 e a b hb
    have h₂ := scaled_first_component_weight_inequality (-1) e a b hb
    omega
  · have h₁ := scaled_zero_component_weight_inequality 1 1 a b hb
    have h₂ := scaled_zero_component_weight_inequality (-1) 1 a b hb
    have h₃ := support_coefficient_bound a b hb
    omega

end bounded_height_framework_2.witt_vector_weighted_frobenius
