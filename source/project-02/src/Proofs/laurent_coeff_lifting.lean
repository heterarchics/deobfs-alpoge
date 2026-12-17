import Proofs.jacobian_chart_compatibility

noncomputable section

open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.coefficient_bundle

open HahnSeries (single)

variable {R : Type} [CommRing R]

private theorem monotone_in_M_jacobian_chart_compatibility_lifting {S : Set R} {k M M' : ℕ} {y : R⸨X⸩} (h : coeffs_in_set_up_to_degree S k M y) (hM : M' ≤ M) :
    coeffs_in_set_up_to_degree S k M' y :=
  fun w hw => h w (hw.trans hM)

private theorem implies_jacobian_chart_compatibility_lifting {S : Set R} {k M : ℕ} {y : R⸨X⸩} (h : bounded_support_step S y) : coeffs_in_set_up_to_degree S k M y :=
  fun _ _ => h _

private theorem single_is (S : Subring R) (n : ℤ) : bounded_support_step (S : Set R) (single n (1 : R)) := by
  intro m
  rw [HahnSeries.coeff_single]
  split_ifs
  · exact S.one_mem
  · exact S.zero_mem

private theorem nat_cast_isunit_in_subring {S : Subring R} {g n : ℕ} (hS : IsUnit (small g : S)) (hn : 0 < n)
    (hn' : n ≤ (4 * g + 2) ^ 4) : IsUnit (n : S) :=
  isUnit_of_dvd_unit (Nat.cast_dvd_cast (Nat.dvd_factorial hn hn')) hS

private theorem linear_bound_by_quartic (g : ℕ) : 4 * g + 1 ≤ (4 * g + 2) ^ 4 :=
  (Nat.le_succ _).trans (Nat.le_self_pow (by norm_num) _)

private theorem coprime_factors_transfer (hrel : integral_degree_bound) (h_lift_preserves_pair : Pair) [IsDomain R] {S : Subring R} {g : ℕ}
    {C : step_function_structure_matrix_step_filtration_foundations R g} (hC : C.good_hypotheses) {a b : ℕ} {y z : R⸨X⸩} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    (hu : IsUnit (a : S)) (hy : leading_term_at_k a y) (hz : leading_term_at_k b z) (h_c_exists_3 : y ∈ C.ring) (hzC : z ∈ C.ring)
    (hyS : bounded_support_step (S : Set R) y) (h_witness_5 : coeffs_in_set_up_to_degree (S : Set R) b (a * b) z) : bounded_support_step (S : Set R) z := by
  obtain ⟨F, hF⟩ := (hrel R a b y z ha hb hab hy hz).2.2.2 g C inferInstance hC h_c_exists_3 hzC
  have h_deg := (hrel R a b y z ha hb hab hy hz).2.1 F S hF (implies_jacobian_chart_compatibility_lifting hyS) h_witness_5
  exact h_lift_preserves_pair R S a b y z F ha hu hy hz hF h_deg hyS

private theorem coprime_succ (n : ℕ) : n.Coprime (n + 1) :=
  Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)

private theorem good_sequence_definition.exists_bounded (hrel : integral_degree_bound) (h_lift_preserves_pair : Pair) [IsDomain R] {S : Subring R} {g : ℕ}
    {C : step_function_structure_matrix_step_filtration_foundations R g} (hg : 0 < g) (hS : IsUnit (small g : S)) (hC : C.good_hypotheses) {y : ℕ → R⸨X⸩}
    (hy : good_sequence_definition g C.ring y)
    (hyS : ∀ j ∈ Set.Icc (2 * g) (4 * g + 1), coeffs_in_set_up_to_degree (S : Set R) j ((4 * g + 2) ^ 2) (y j)) :
    ∀ j ∈ Set.Icc (2 * g) (4 * g + 1), bounded_support_step (S : Set R) (y j) := by
  have key : ∀ k, k ≤ 2 * g + 1 → bounded_support_step (S : Set R) (y (2 * g + k)) := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [Nat.add_zero, hy.1]
      exact single_is S _
    | succ k ih =>
      intro hk
      have hA := hy.2 (2 * g + k) ⟨by omega, by omega⟩
      have hB := hy.2 (2 * g + (k + 1)) ⟨by omega, by omega⟩
      have hunit : IsUnit ((2 * g + k : ℕ) : S) :=
        nat_cast_isunit_in_subring hS (by omega) ((show 2 * g + k ≤ 4 * g + 1 by omega).trans (linear_bound_by_quartic g))
      refine coprime_factors_transfer hrel h_lift_preserves_pair hC (by omega) (by omega) ?_ hunit hA.2 hB.2 hA.1 hB.1 (ih (by omega)) ?_
      · rw [show 2 * g + (k + 1) = 2 * g + k + 1 by omega]
        exact coprime_succ _
      · refine monotone_in_M_jacobian_chart_compatibility_lifting (hyS (2 * g + (k + 1)) ⟨by omega, by omega⟩) ?_
        have h1 : 2 * g + k ≤ 4 * g + 2 := by omega
        have h2 : 2 * g + (k + 1) ≤ 4 * g + 2 := by omega
        calc (2 * g + k) * (2 * g + (k + 1)) ≤ (4 * g + 2) * (4 * g + 2) := Nat.mul_le_mul h1 h2
          _ = (4 * g + 2) ^ 2 := (sq _).symm
  intro j hj
  obtain ⟨hj1, hj2⟩ := hj
  obtain ⟨k, rfl⟩ : ∃ k, j = 2 * g + k := ⟨j - 2 * g, by omega⟩
  exact key k (by omega)

private theorem good_sequence_definition.of_vanishing_and (hrel : integral_degree_bound) (h_lift_preserves_pair : Pair) [IsDomain R] {S : Subring R} {g : ℕ}
    {C : step_function_structure_matrix_step_filtration_foundations R g} (hg : 0 < g) (hS : IsUnit (small g : S)) (hC : C.good_hypotheses) {y : ℕ → R⸨X⸩}
    (hy : good_sequence_definition g C.ring y) (hy_witness : ∀ j ∈ Set.Icc (2 * g) (4 * g + 1), bounded_support_step (S : Set R) (y j))
    {h : R⸨X⸩} (hh : h ∈ C.ring) (h0 : ∀ n < -(2 * g : ℤ), h.coeff n = 0)
    (hW : coeffs_in_set_up_to_degree (S : Set R) (2 * g) (2 * g * (2 * g + 1)) h) : bounded_support_step (S : Set R) h := by
  have hA := hy.2 (2 * g) ⟨le_rfl, by omega⟩
  have hB := hy.2 (2 * g + 1) ⟨by omega, by omega⟩
  have h_choose_7 := hy_witness (2 * g + 1) ⟨by omega, by omega⟩
  have hz : leading_term_at_k (2 * g + 1) (y (2 * g + 1) + h) := by
    refine ⟨?_, fun n hn => ?_⟩
    · rw [HahnSeries.coeff_add, hB.2.1, h0 _ (by push_cast; omega), add_zero]
    · rw [HahnSeries.coeff_add, hB.2.2 n hn, h0 n (by push_cast at hn; omega), add_zero]
  have h_witness_5 : coeffs_in_set_up_to_degree (S : Set R) (2 * g + 1) (2 * g * (2 * g + 1)) (y (2 * g + 1) + h) := by
    intro w hw
    rw [HahnSeries.coeff_add]
    refine S.add_mem (h_choose_7 _) ?_
    rcases w with _ | w
    · rw [h0 _ (by push_cast; omega)]
      exact S.zero_mem
    · have hw' := hW w (by omega)
      have e : ((w + 1 : ℕ) : ℤ) - ((2 * g + 1 : ℕ) : ℤ) = (w : ℤ) - ((2 * g : ℕ) : ℤ) := by
        push_cast
        ring
      rw [e]
      exact hw'
  have hunit : IsUnit ((2 * g : ℕ) : S) :=
    nat_cast_isunit_in_subring hS (by omega) ((show 2 * g ≤ 4 * g + 1 by omega).trans (linear_bound_by_quartic g))
  have h_witness_141 := coprime_factors_transfer hrel h_lift_preserves_pair hC (by omega) (by omega) (coprime_succ _) hunit hA.2 hz hA.1
    (C.ring.add_mem hB.1 hh) (hy_witness _ ⟨le_rfl, by omega⟩) h_witness_5
  intro n
  have e : h.coeff n = (y (2 * g + 1) + h).coeff n - (y (2 * g + 1)).coeff n := by
    rw [HahnSeries.coeff_add]
    ring
  rw [e]
  exact S.sub_mem (h_witness_141 n) (h_choose_7 n)

private theorem curve_f_vanishing_below {g : ℕ} {C : step_function_structure_matrix_step_filtration_foundations R g} (hC : C.good_hypotheses) {l : ℕ} (hl : l < 2 * g) {n : ℤ}
    (hn : n < -(2 * g : ℤ)) : (C.f l).coeff n = 0 := by
  by_cases hlg : l ∈ C.cardinality_delta_norm_bounds
  · rw [hC.zero l hlg, HahnSeries.coeff_zero]
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = -(k : ℤ) := ⟨(-n).toNat, by omega⟩
    have hk : k ∉ C.cardinality_delta_norm_bounds := fun hk => by have := (hC.range k hk).2; omega
    rw [hC.valuation_subring_span_decomposition l hlg k hk]
    split_ifs with h
    · omega
    · rfl

private theorem all_curve_f_are (hbl : ring_span_characterization) {S : Subring R} {g : ℕ} {C : step_function_structure_matrix_step_filtration_foundations R g} (hg : 0 < g)
    (hC : C.good_hypotheses)
    (hN : C.sub_equiv_mapped_inductive) (ideal_restriction_norm_bound : ∀ j ≤ 4 * g + 1, bounded_support_step (S : Set R) (C.f j)) : ∀ j, bounded_support_step (S : Set R) (C.f j) := by
  obtain ⟨hsum, h_nat_degree_bound_3, -⟩ := hbl R g C hC
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  by_cases hj : j ≤ 4 * g + 1
  · exact ideal_restriction_norm_bound j hj
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 2 * g := ⟨j - 2 * g, by omega⟩
  have h_partition_prop : m + 2 * g ∉ C.cardinality_delta_norm_bounds := fun h => by have := (hC.range _ h).2; omega
  have threshold_bound : bounded_support_step (S : Set R) (C.f m) := ih m (by omega)
  have H_product_rule : ∀ n, (single (-(2 * g : ℕ) : ℤ) (1 : R) * C.f m).coeff n = (C.f m).coeff (n + 2 * g) := by
    intro n
    rw [HahnSeries.coeff_single_mul, one_mul]
    congr 1
    push_cast
    ring
  have h_bounded_support_3 : bounded_support_step (S : Set R) (single (-(2 * g : ℕ) : ℤ) (1 : R) * C.f m) := fun n => by
    rw [H_product_rule]
    exact threshold_bound _
  set d := C.f (m + 2 * g) - single (-(2 * g : ℕ) : ℤ) 1 * C.f m with hd
  have h_bound_44 : d ∈ C.ring := by
    rw [hd, ← hN.1]
    exact C.ring.sub_mem (Algebra.subset_adjoin ⟨_, rfl⟩)
      (C.ring.mul_mem (Algebra.subset_adjoin ⟨_, rfl⟩) (Algebra.subset_adjoin ⟨_, rfl⟩))
  have log_height_bound : ∀ l : ℕ, bounded_support_step (S : Set R) (d.coeff (-(l : ℤ)) • C.f l) := by
    intro l n
    rw [HahnSeries.coeff_smul, smul_eq_mul]
    by_cases hlg : l ∈ C.cardinality_delta_norm_bounds
    · rw [hC.zero l hlg, HahnSeries.coeff_zero, mul_zero]
      exact S.zero_mem
    rcases lt_or_ge l (m + 2 * g) with hl | hl
    · refine S.mul_mem ?_ (ih l hl n)
      rw [hd, HahnSeries.coeff_sub, hC.valuation_subring_span_decomposition _ h_partition_prop l hlg]
      refine S.sub_mem ?_ (h_bounded_support_3 _)
      split_ifs
      · exact S.one_mem
      · exact S.zero_mem
    · have hm : leading_term_at_k m (C.f m) := h_nat_degree_bound_3 m (by omega)
      have hj' : leading_term_at_k (m + 2 * g) (C.f (m + 2 * g)) := h_nat_degree_bound_3 _ (by omega)
      have house_zero_eq_zero_house_function_and_theta_polynomials : d.coeff (-(l : ℤ)) = 0 := by
        rw [hd, HahnSeries.coeff_sub, H_product_rule]
        rcases hl.lt_or_eq with hl | rfl
        · rw [hj'.2 _ (by push_cast; omega), hm.2 _ (by omega), sub_zero]
        · rw [hj'.1, show -(((m + 2 * g : ℕ)) : ℤ) + 2 * g = -(m : ℤ) by push_cast; ring, hm.1, sub_self]
      rw [house_zero_eq_zero_house_function_and_theta_polynomials, zero_mul]
      exact S.zero_mem
  have total_degree_le_n : bounded_support_step (S : Set R) d := by
    rw [(hsum d).mp h_bound_44]
    refine finsum_induction (fun x => bounded_support_step (S : Set R) x) (fun n => ?_) (fun x y hx hy n => ?_) log_height_bound
    · rw [HahnSeries.coeff_zero]
      exact S.zero_mem
    · rw [HahnSeries.coeff_add]
      exact S.add_mem (hx n) (hy n)
  intro n
  rw [← sub_add_cancel (C.f (m + 2 * g)) (single (-(2 * g : ℕ) : ℤ) 1 * C.f m), ← hd, HahnSeries.coeff_add]
  exact S.add_mem (total_degree_le_n n) (h_bounded_support_3 n)

theorem local_kahler_spanning_instance : chart_ring_interpolation_pair_implies_kahler_spanning := by
  intro hbl hrel h_lift_preserves_pair R _ _ S g C hg hS hC
  refine ⟨fun y hy hyS => ⟨good_sequence_definition.exists_bounded hrel h_lift_preserves_pair hg hS hC hy hyS, fun h hh h0 hW =>
    good_sequence_definition.of_vanishing_and hrel h_lift_preserves_pair hg hS hC hy (good_sequence_definition.exists_bounded hrel h_lift_preserves_pair hg hS hC hy hyS) hh h0 hW⟩,
    fun hN height_product_bound_height_invariance_and_dependence => ?_⟩
  have h_nat_degree_bound_3 := (hbl R g C hC).2.1
  have hy : good_sequence_definition g C.ring C.f := ⟨hN.1, fun j hj => ⟨Algebra.subset_adjoin ⟨j, rfl⟩, h_nat_degree_bound_3 j hj.1⟩⟩
  have hyS : ∀ j ∈ Set.Icc (2 * g) (4 * g + 1), coeffs_in_set_up_to_degree (S : Set R) j ((4 * g + 2) ^ 2) (C.f j) := by
    intro j hj w hw
    obtain ⟨hj1, hj2⟩ := hj
    have hp : ((j, (w : ℤ)) : ℕ × ℤ) ∈ full_index_range g := by
      simp only [full_index_range, Finset.mem_product, Finset.mem_range, Finset.mem_Icc]
      exact ⟨by omega, by omega, by exact_mod_cast hw⟩
    exact height_product_bound_height_invariance_and_dependence _ hp
  have hmid := good_sequence_definition.exists_bounded hrel h_lift_preserves_pair hg hS hC hy hyS
  have ideal_restriction_norm_bound : ∀ j ≤ 4 * g + 1, bounded_support_step (S : Set R) (C.f j) := by
    intro j hj
    by_cases h2 : 2 * g ≤ j
    · exact hmid j ⟨h2, hj⟩
    refine good_sequence_definition.of_vanishing_and hrel h_lift_preserves_pair hg hS hC hy hmid (Algebra.subset_adjoin ⟨j, rfl⟩)
      (fun n hn => curve_f_vanishing_below hC (by omega) hn) ?_
    intro w hw
    have hw' : (w : ℤ) ≤ 2 * g * (2 * g + 1) := by exact_mod_cast hw
    have hp : ((j, (w : ℤ) - 2 * g + j) : ℕ × ℤ) ∈ full_index_range g := by
      simp only [full_index_range, Finset.mem_product, Finset.mem_range, Finset.mem_Icc]
      refine ⟨by omega, by omega, ?_⟩
      have : (j : ℤ) < 2 * g := by exact_mod_cast (not_le.mp h2)
      nlinarith
    have hc := height_product_bound_height_invariance_and_dependence _ hp
    dsimp only [step_function_structure_matrix_step_filtration_foundations.c] at hc
    rwa [show (w : ℤ) - 2 * g + j - j = (w : ℤ) - ((2 * g : ℕ) : ℤ) by push_cast; ring] at hc
  intro j w
  exact all_curve_f_are hbl hg hC hN ideal_restriction_norm_bound j (w - j)

end bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.coefficient_bundle
