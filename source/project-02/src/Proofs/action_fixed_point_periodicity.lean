import Proofs.cocycle_weight_differences
import Proofs.langlands_walk_bounds
import Proofs.sublist_periodic_construction

open Function

namespace bounded_height_framework.height_bound_conjectures_2.resolution_approximation_system.cocycle_weight_difference
open bounded_height_framework.height_bound_conjectures_2.Order bounded_height_framework.height_bound_conjectures_2.group_cocycle_and_valuation_axioms

private lemma action_power_fixed_point_nat (hW : cocycle_action_axioms) {d : ℕ} {V : Type} [DecidableEq V] [Fintype V]
    (ε : Fin (d + 2) → Sym2 V) (v : V) (x : Order.involution_group (d + 2)) (h1 : minimal_poly_product ε v x = 1) (frame_derivative_formula : transport_vertex ε v x = v) :
    ∀ n : ℕ, minimal_poly_product ε v (x ^ n) = 1 ∧ transport_vertex ε v (x ^ n) = v
  | 0 => by simp [(hW d V ε v).2.1, (hW d V ε v).2.2.1]
  | n + 1 => by
    obtain ⟨ih1, ih2⟩ := action_power_fixed_point_nat hW ε v x h1 frame_derivative_formula n
    have hm := ((hW d V ε v).2.2.2.2 (x ^ n)).1 x
    rw [pow_succ, hm.1, hm.2, ih1, ih2, frame_derivative_formula, h1, mul_one]
    exact ⟨rfl, rfl⟩

private lemma action_power_fixed_point_int (hW : cocycle_action_axioms) {d : ℕ} {V : Type} [DecidableEq V] [Fintype V]
    (ε : Fin (d + 2) → Sym2 V) (v : V) (x : Order.involution_group (d + 2)) (h1 : minimal_poly_product ε v x = 1) (frame_derivative_formula : transport_vertex ε v x = v)
    (n : ℤ) : minimal_poly_product ε v (x ^ n) = 1 ∧ transport_vertex ε v (x ^ n) = v := by
  have hm := ((hW d V ε v).2.2.2.2 x).1 x⁻¹
  rw [mul_inv_cancel, frame_derivative_formula] at hm
  have hd : transport_vertex ε v x⁻¹ = v := hm.1.symm.trans (hW d V ε v).2.1
  have hi : minimal_poly_product ε v x⁻¹ = 1 := by
    have := hm.2.symm.trans (hW d V ε v).2.2.1
    rwa [h1, one_mul] at this
  cases n with
  | ofNat n => simpa using action_power_fixed_point_nat hW ε v x h1 frame_derivative_formula n
  | negSucc n =>
    rw [zpow_negSucc, ← inv_pow]
    exact action_power_fixed_point_nat hW ε v x⁻¹ hi hd (n + 1)

private lemma iterate_of_action_power (hW : cocycle_action_axioms) {d : ℕ} {V : Type} [DecidableEq V] [Fintype V]
    (ε : Fin (d + 2) → Sym2 V) (S : Finset (Fin (d + 2))) (v : V) :
    ∀ n : ℕ, transport_vertex ε v (involution_of_finset S ^ n) = (fun w => transport_vertex ε w (involution_of_finset S))^[n] v
  | 0 => by simp [(hW d V ε v).2.1]
  | n + 1 => by
    rw [pow_succ, (((hW d V ε v).2.2.2.2 _).1 _).1, iterate_of_action_power hW ε S v n, iterate_succ_apply']

private lemma periodic_sum_multiples {a : ℕ → ℤ} {p : ℕ} (ha : ∀ j, a (p + j) = a j) :
    ∀ k : ℕ, ∑ j ∈ Finset.range (p * k), a j = k * ∑ j ∈ Finset.range p, a j
  | 0 => by simp
  | k + 1 => by
    have hper : ∀ j, a (p * k + j) = a j := by
      intro j
      induction k with
      | zero => simp
      | succ k ih => rw [mul_add, mul_one, add_comm (p * k) p, add_assoc, ha, ih]
    rw [mul_add, mul_one, Finset.sum_range_add, periodic_sum_multiples ha k]
    simp only [hper]
    push_cast
    ring

private lemma minimal_period_expansion (hN : rigidity_property) (hB : tower_solution) (hW : cocycle_action_axioms) (hBC : length_formula_axioms)
    {d : ℕ} {V : Type} [DecidableEq V] [Fintype V] (ε : Fin (d + 2) → Sym2 V) (hε : ∀ i, ¬(ε i).IsDiag)
    (S : Finset (Fin (d + 2))) (v : V) (frame_derivative_formula : ring_like_structure_on_relation ε S v) :
    0 < minimalPeriod (fun w => transport_vertex ε w (involution_of_finset S)) v ∧
      minimal_poly_product ε v (involution_of_finset S ^ minimalPeriod (fun w => transport_vertex ε w (involution_of_finset S)) v) = 1 := by
  classical
  set f := fun w => transport_vertex ε w (involution_of_finset S)
  set p := minimalPeriod f v
  have hex : ∃ n : ℕ, 0 < n ∧ minimal_poly_product ε v (involution_of_finset S ^ n) = 1 := frame_derivative_formula
  set N := Nat.find hex
  obtain ⟨valuation_bound_submodule_2, hN1⟩ : 0 < N ∧ minimal_poly_product ε v (involution_of_finset S ^ N) = 1 := Nat.find_spec hex
  have exists_orthogonal_nilpotent_element : ∀ j, 0 < j → j < N → minimal_poly_product ε v (involution_of_finset S ^ j) ≠ 1 :=
    fun j hj h_power_eq_3 h => Nat.find_min hex h_power_eq_3 ⟨hj, h⟩
  have hsum := bounded_height_framework.height_bound_conjectures_2.group_cocycle_and_valuation_axioms.smooth_approximation_tools_2.permutation_cycle_identities.approx_construction_roundtrip_and_pairwise.sum_length_equals_2n_minus_2 hN hB hW hBC ε S v N valuation_bound_submodule_2 hN1 exists_orthogonal_nilpotent_element
  have hper := bounded_height_framework.height_bound_conjectures_2.group_cocycle_and_valuation_axioms.smooth_approximation_tools_2.permutation_cycle_identities.list_walk_construction_and_periodic_sums.periodic_sum_equals_double_period_minus_two hN hB hW hBC ε hε S v frame_derivative_formula
  have h_fixed_point_3 : f^[N] v = v := by
    rw [← iterate_of_action_power hW ε S v N, ← (hW d V ε v).2.2.2.2 _ |>.2.1, hN1, (hW d V ε v).2.1]
  have h_prime_contains : p ∣ N := IsPeriodicPt.minimalPeriod_dvd h_fixed_point_3
  have hp0 : 0 < p := minimalPeriod_pos_of_mem_periodicPts ⟨N, valuation_bound_submodule_2, h_fixed_point_3⟩
  obtain ⟨k, hk⟩ := h_prime_contains
  have h_selector_def : IsPeriodicPt f p v := isPeriodicPt_minimalPeriod f v
  set a : ℕ → ℤ := fun j => ((approx_construction (minimal_poly_product ε (f^[j] v) (involution_of_finset S))).length : ℤ) with ha
  have periodic_2 : ∀ j, a (p + j) = a j := by
    intro j
    simp only [ha]
    rw [Nat.add_comm p j, iterate_add_apply, h_selector_def.eq]
  have hsum' : ∑ j ∈ Finset.range N, a j = 2 * N - 2 := by
    rw [← hsum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [ha, iterate_of_action_power hW ε S v j]
    rfl
  rw [hk, periodic_sum_multiples periodic_2 k] at hsum'
  change ∑ j ∈ Finset.range p, a j = 2 * (p : ℤ) - 2 at hper
  rw [hper] at hsum'
  have from_membership : (k : ℤ) = 1 := by push_cast at hsum'; nlinarith
  have : N = p := by rw [hk]; simp [show k = 1 by exact_mod_cast from_membership]
  rw [← this]
  exact ⟨valuation_bound_submodule_2, hN1⟩

theorem main_4 : hypothesis_bundle_implies_fixed_point_triviality := by
  intro hw d V _ _ ε S v hε frame_derivative_formula g hg h_offset_bound
  have hW := hw.vanishing_ideal_implies_cocycle_axioms_2
  have hL := fun z => hW d V ε z
  set f := fun w => transport_vertex ε w (involution_of_finset S)
  set p := minimalPeriod f v
  have hoff : ¬twisted_all_steps_in_complement ε S v g := fun h => ((hw.chain d V ε S v).2 g hg h).1 frame_derivative_formula
  simp only [twisted_all_steps_in_complement, not_forall, not_not] at hoff
  obtain ⟨n, hn⟩ := hoff
  have hdn : transport_vertex ε v (involution_of_finset S ^ n) = v := by
    rw [← (hL v).2.2.2.2 _ |>.2.1, ← hn, (hL v).2.2.2.2 _ |>.2.1, h_offset_bound]
  obtain ⟨hp0, hP⟩ := minimal_period_expansion hw.normalForm hw.branch hW hw.restricted_log_height_good_points_derivations ε hε S v frame_derivative_formula
  have h_divides : transport_vertex ε v (involution_of_finset S ^ p) = v := by
    rw [iterate_of_action_power hW ε S v p]
    exact (isPeriodicPt_minimalPeriod f v).eq
  obtain ⟨integral_valued_implies_bounded_denominator, h_fourth_component_3⟩ := action_power_fixed_point_int hW ε v _ hP h_divides (n / p)
  have hr0 : 0 ≤ n % (p : ℤ) := Int.emod_nonneg _ (by exact_mod_cast hp0.ne')
  have hsplit : involution_of_finset S ^ n = (involution_of_finset S ^ p) ^ (n / p) * involution_of_finset S ^ (n % (p : ℤ)).toNat := by
    rw [← zpow_natCast (involution_of_finset S) p, ← zpow_mul, ← zpow_natCast (involution_of_finset S) (n % (p : ℤ)).toNat,
      Int.toNat_of_nonneg hr0, ← zpow_add, Int.mul_ediv_add_emod]
  set r := (n % (p : ℤ)).toNat
  have hm := ((hL v).2.2.2.2 ((involution_of_finset S ^ p) ^ (n / p))).1 (involution_of_finset S ^ r)
  rw [← hsplit, h_fourth_component_3, integral_valued_implies_bounded_denominator, one_mul] at hm
  have hrp : r < p := by
    have := Int.emod_lt_of_pos n (show (0 : ℤ) < p by exact_mod_cast hp0)
    omega
  have hfr : IsPeriodicPt f r v := by
    change f^[r] v = v
    rw [← iterate_of_action_power hW ε S v r, ← hm.1, hdn]
  have hr' : r = 0 := hfr.eq_zero_of_lt_minimalPeriod hrp
  rw [hn, hm.2, hr', pow_zero, (hL v).2.2.1]

end bounded_height_framework.height_bound_conjectures_2.resolution_approximation_system.cocycle_weight_difference
