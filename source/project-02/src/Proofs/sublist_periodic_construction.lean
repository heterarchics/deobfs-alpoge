import Proofs.cocycle_artin_hasse
import Proofs.palindrome_generator_involutions

open Function

namespace bounded_height_framework.height_bound_conjectures_2.group_cocycle_and_valuation_axioms.smooth_approximation_tools_2.permutation_cycle_identities.list_walk_construction_and_periodic_sums
open bounded_height_framework.height_bound_conjectures_2.group_cocycle_and_valuation_axioms bounded_height_framework.height_bound_conjectures_2.Order

variable {d : ℕ} {V : Type} [DecidableEq V]

private theorem sublist_of_filter (ε : Fin d → Sym2 V) : ∀ (v : V) (l : List (Fin d)), (apply_swaps_along_list ε v l).2.Sublist l
  | _, [] => by simp [apply_swaps_along_list]
  | v, i :: l => by
    by_cases h : v ∈ ε i
    · simp only [apply_swaps_along_list, h, ↓reduceIte]
      exact (sublist_of_filter ε _ l).cons_cons i
    · simp only [apply_swaps_along_list, h, ↓reduceIte]
      exact (sublist_of_filter ε v l).cons i

private theorem inverse_roundtrip (hN : rigidity_property) (k : List (Fin d)) (hk : valuation_compatibility_lattice_reduction_main k) : approx_construction (product_eval k) = k := by
  obtain ⟨l, _, hu⟩ := hN d (product_eval k)
  have hs : valuation_compatibility_lattice_reduction_main (approx_construction (product_eval k)) ∧ product_eval (approx_construction (product_eval k)) = product_eval k :=
    Classical.epsilon_spec (p := fun l => valuation_compatibility_lattice_reduction_main l ∧ product_eval l = product_eval k) ⟨k, hk, rfl⟩
  exact (hu _ hs).trans (hu k ⟨hk, rfl⟩).symm

private theorem equals_length_minus_one : ∀ k : List (Fin d), k.Pairwise (· < ·) → k ≠ [] → list_sign_sum k = k.length - 1
  | [], _, h => (h rfl).elim
  | [a], _, _ => by simp [list_sign_sum]
  | a :: b :: l, hk, _ => by
    have hab : a < b := List.rel_of_pairwise_cons hk (by simp)
    have ih := equals_length_minus_one (b :: l) hk.of_cons (by simp)
    have hlt : (a : ℕ) < b := hab
    rw [list_sign_sum, ih]
    simp only [borel_step, List.length_cons]
    rw [Int.sign_eq_one_of_pos (by omega)]
    push_cast
    ring

private theorem pass [Fintype V] (hN : rigidity_property) (hB : tower_solution) (hW : cocycle_action_axioms) (ε : Fin (d + 2) → Sym2 V)
    (S : Finset (Fin (d + 2))) (w : V) : ∃ k : List (Fin (d + 2)), minimal_poly_product ε w (involution_of_finset S) = product_eval k ∧
      approx_construction (minimal_poly_product ε w (involution_of_finset S)) = k ∧ (k ≠ [] → involution_weight (minimal_poly_product ε w (involution_of_finset S)) = k.length - 1) := by
  set h_zero_smul := (List.finRange (d + 2)).filter (· ∈ S)
  have hc : involution_of_finset S = product_eval h_zero_smul := rfl
  refine ⟨(apply_swaps_along_list ε w h_zero_smul).2, ?_⟩
  have h_deriv_formula : minimal_poly_product ε w (involution_of_finset S) = product_eval (apply_swaps_along_list ε w h_zero_smul).2 := by rw [hc]; exact ((hW d V ε w).1 h_zero_smul).2
  have h_submodule_pow_le : ((apply_swaps_along_list ε w h_zero_smul).2).Pairwise (· < ·) :=
    (((List.pairwise_lt_finRange (d + 2)).filter _)).sublist (sublist_of_filter ε w h_zero_smul)
  have h_main_bound_4 : valuation_compatibility_lattice_reduction_main (apply_swaps_along_list ε w h_zero_smul).2 := h_submodule_pow_le.isChain.imp (fun _ _ h => ne_of_lt h)
  refine ⟨h_deriv_formula, by rw [h_deriv_formula, inverse_roundtrip hN _ h_main_bound_4], fun kernel_nonzero => ?_⟩
  rw [h_deriv_formula, (hB (d + 2)).1 _ h_main_bound_4, equals_length_minus_one _ h_submodule_pow_le kernel_nonzero]

theorem periodic_sum_equals_double_period_minus_two (hN : rigidity_property) (hB : tower_solution) (hW : cocycle_action_axioms) (hC : length_formula_axioms)
    {d : ℕ} {V : Type} [DecidableEq V] [Fintype V] (ε : Fin (d + 2) → Sym2 V) (hε : ∀ i, ¬(ε i).IsDiag)
    (S : Finset (Fin (d + 2))) (v : V) (frame_derivative_formula : ring_like_structure_on_relation ε S v) :
    ∑ j ∈ Finset.range (minimalPeriod (fun w => transport_vertex ε w (involution_of_finset S)) v),
        ((approx_construction (minimal_poly_product ε ((fun w => transport_vertex ε w (involution_of_finset S))^[j] v) (involution_of_finset S))).length : ℤ) =
      2 * (minimalPeriod (fun w => transport_vertex ε w (involution_of_finset S)) v : ℤ) - 2 := by
  classical
  set c := involution_of_finset S with hc
  set f : V → V := fun w => transport_vertex ε w c with hf
  have W := hW d V ε
  have house_pow_le_pow_house : ∀ j v, transport_vertex ε v (c ^ j) = f^[j] v := by
    intro j
    induction j with
    | zero => intro v; simp [(W v).2.1]
    | succ j ih =>
      intro v
      rw [pow_succ, (((W v).2.2.2.2 _).1 c).1, ih, iterate_succ_apply']
  set len : V → ℤ := fun w => ((approx_construction (minimal_poly_product ε w c)).length : ℤ) with hlen
  change ∑ j ∈ Finset.range (minimalPeriod f v), len (f^[j] v) = 2 * (minimalPeriod f v : ℤ) - 2
  have hm := Nat.find_spec frame_derivative_formula
  set m := Nat.find frame_derivative_formula with h_m_def
  have exists_orthogonal_nilpotent_element : ∀ j, 0 < j → j < m → minimal_poly_product ε v (c ^ j) ≠ 1 := fun j hj hjm h =>
    Nat.find_min frame_derivative_formula hjm ⟨hj, h⟩
  have hsum : ∑ j ∈ Finset.range m, len (f^[j] v) = 2 * (m : ℤ) - 2 := by
    obtain ⟨n, hn⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
    rcases n with _ | n
    ·
      have h1 : minimal_poly_product ε v c = 1 := by simpa [hn] using hm.2
      obtain ⟨k, hk, bounded_integer_matrix_span, -⟩ := pass hN hB hW ε S v
      have transition_matrix_existence : k = [] := by
        rw [← bounded_integer_matrix_span, h1, show (1 : Order.involution_group (d + 2)) = product_eval [] from rfl, inverse_roundtrip hN [] List.isChain_nil]
      rw [hn]
      simp only [zero_add, Finset.sum_range_one, iterate_zero_apply, Nat.cast_one]
      show ((approx_construction (minimal_poly_product ε v (involution_of_finset S))).length : ℤ) = 2 * 1 - 2
      rw [bounded_integer_matrix_span, transition_matrix_existence]
      simp
    · have hbc := (hC d V ε S).1 v n (fun j hj => exists_orthogonal_nilpotent_element j (by simp at hj; omega) (by simp at hj; omega))
      set u := f^[n + 1] v with hu
      have hmul : minimal_poly_product ε v (c ^ (n + 1)) * minimal_poly_product ε u c = 1 := by
        rw [hu, ← house_pow_le_pow_house, ← (((W v).2.2.2.2 _).1 c).2, ← pow_succ, ← hn]
        exact hm.2
      have hinv : minimal_poly_product ε v (c ^ (n + 1)) = (minimal_poly_product ε u c)⁻¹ := eq_inv_of_mul_eq_one_left hmul
      obtain ⟨k, hk, bounded_integer_matrix_span, hw⟩ := pass hN hB hW ε S u
      have k_ne_m : k ≠ [] := by
        rintro rfl
        apply exists_orthogonal_nilpotent_element (n + 1) (by omega) (by omega)
        rw [hinv]
        show (minimal_poly_product ε u (involution_of_finset S))⁻¹ = 1
        rw [hk]
        simp [product_eval]
      rw [hinv, (hB (d + 2)).2.2.1, ← hc, hw k_ne_m] at hbc
      have hsum' : ∑ j ∈ Finset.range (n + 1), ((approx_construction (minimal_poly_product ε (transport_vertex ε v (involution_of_finset S ^ j)) (involution_of_finset S))).length : ℤ) =
          ∑ j ∈ Finset.range (n + 1), len (f^[j] v) :=
        Finset.sum_congr rfl fun j _ => by rw [← hc, house_pow_le_pow_house]
      rw [hsum'] at hbc
      have hlu : len u = k.length := by
        show ((approx_construction (minimal_poly_product ε u (involution_of_finset S))).length : ℤ) = k.length
        rw [bounded_integer_matrix_span]
      rw [hn, Finset.sum_range_succ, ← hu, hlu]
      push_cast
      linarith
  have hper : IsPeriodicPt f m v := by
    show f^[m] v = v
    rw [← house_pow_le_pow_house, ← ((W v).2.2.2.2 _).2.1, hm.2, (W v).2.1]
  set p := minimalPeriod f v with poly_map_exists
  have hp : 0 < p := hper.minimalPeriod_pos hm.1
  obtain ⟨q, hq⟩ := hper.minimalPeriod_dvd
  have hrep : ∀ r, ∑ j ∈ Finset.range (p * r), len (f^[j] v) = r * ∑ j ∈ Finset.range p, len (f^[j] v) := by
    intro r
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Nat.mul_succ, Finset.sum_range_add, ih]
      have hpr : f^[p * r] v = v := (isPeriodicPt_minimalPeriod f v).mul_const r
      have : ∀ x ∈ Finset.range p, len (f^[p * r + x] v) = len (f^[x] v) := fun x _ => by
        rw [add_comm, iterate_add_apply, hpr]
      rw [Finset.sum_congr rfl this]
      push_cast
      ring
  have hqm := hrep q
  rw [← hq, hsum] at hqm
  set L := ∑ j ∈ Finset.range p, len (f^[j] v)
  have zero_character_bounded_denominator : 0 < q := by
    rcases Nat.eq_zero_or_pos q with h | h
    · rw [h] at hq; omega
    · exact h
  have integrality_iff_real_cast : (m : ℤ) = p * q := by rw [hq]; push_cast; ring
  rcases Nat.lt_or_ge q 2 with integral_valued_implies_bounded_denominator | norm_inv_two_rat_le_one
  · have : q = 1 := by omega
    subst this
    rw [integrality_iff_real_cast] at hqm
    push_cast at hqm
    linarith
  · exfalso
    have h_valuation_le_2 : (2 : ℤ) ≤ q := by exact_mod_cast norm_inv_two_rat_le_one
    have log_bound_2 : (q : ℤ) * (2 * p - L) = 2 := by rw [integrality_iff_real_cast] at hqm; linarith
    have hx : 0 < 2 * (p : ℤ) - L := by
      by_contra hx
      push Not at hx
      nlinarith
    have h_approx_4 : q = 2 := by
      have : (q : ℤ) ≤ 2 := by nlinarith
      omega
    subst h_approx_4
    set g := minimal_poly_product ε v (c ^ p) with hg
    have hg1 : g ≠ 1 := exists_orthogonal_nilpotent_element p hp (by omega)
    have h_offset_bound : transport_vertex ε v g = v := by
      rw [hg, ((W v).2.2.2.2 _).2.1, house_pow_le_pow_house]
      exact isPeriodicPt_minimalPeriod f v
    have hgg : g * g = 1 := by
      have h2 := hm.2
      rw [hq, pow_mul, pow_two, (((W v).2.2.2.2 _).1 _).2, house_pow_le_pow_house, isPeriodicPt_minimalPeriod f v] at h2
      exact h2
    exact palindrome_group_product_properties.no_involutions_under_conditions hN hW ε hε v g (((W v).2.2.2.2 _).2.2.1) h_offset_bound hg1 hgg

end bounded_height_framework.height_bound_conjectures_2.group_cocycle_and_valuation_axioms.smooth_approximation_tools_2.permutation_cycle_identities.list_walk_construction_and_periodic_sums
