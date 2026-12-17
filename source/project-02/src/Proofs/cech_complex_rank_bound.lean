import Proofs.jacobian_chart_compatibility
import Proofs.hahn_series_order_set
import Proofs.valuation_pole_order

noncomputable section

open scoped LaurentSeries
open Classical Polynomial

namespace bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.coefficient_bundle
open bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.coefficient_bundle.smooth_approximation_tools_2.order_valuation.subalgebra_order_set_structure bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.coefficient_bundle.smooth_approximation_tools_2.order_valuation.pole_order_valuation_properties

variable {K : Type} [Field K]

private theorem congruence_ring_in_span {g : ℕ} {C : step_function_structure_matrix_step_filtration_foundations K g} (hC : C.good_hypotheses) {v : K⸨X⸩}
    (frame_derivative_formula : v ∈ C.ring) : v ∈ Submodule.span K (Set.range C.f) := by
  have hleft : ∀ i y, y ∈ Submodule.span K (Set.range C.f) →
      C.f i * y ∈ Submodule.span K (Set.range C.f) := by
    intro i y hy
    induction hy using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨j, rfl⟩ := hz
      exact hC.mul i j
    | zero => simp
    | add z w _ _ hz hw =>
      rw [mul_add]
      exact Submodule.add_mem _ hz hw
    | smul a z _ hz =>
      rw [smul_eq_algebraMap_mul, mul_left_comm, ← smul_eq_algebraMap_mul]
      exact Submodule.smul_mem _ a hz
  have hmul : ∀ x y, x ∈ Submodule.span K (Set.range C.f) → y ∈ Submodule.span K (Set.range C.f) →
      x * y ∈ Submodule.span K (Set.range C.f) := by
    intro x y hx hy
    induction hx using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨i, rfl⟩ := hz
      exact hleft i y hy
    | zero => simp
    | add z w _ _ hz hw =>
      rw [add_mul]
      exact Submodule.add_mem _ hz hw
    | smul a z _ hz =>
      rw [smul_eq_algebraMap_mul, mul_assoc, ← smul_eq_algebraMap_mul]
      exact Submodule.smul_mem _ a hz
  have house_one_le_one_house_function_and_theta_polynomials : (1 : K⸨X⸩) ∈ Submodule.span K (Set.range C.f) :=
    Submodule.subset_span ⟨0, hC.one⟩
  induction frame_derivative_formula using Algebra.adjoin_induction with
  | mem z hz => exact Submodule.subset_span hz
  | algebraMap r =>
    rw [← mul_one (algebraMap K K⸨X⸩ r), ← smul_eq_algebraMap_mul]
    exact Submodule.smul_mem _ r house_one_le_one_house_function_and_theta_polynomials
  | add z w _ _ hz hw => exact Submodule.add_mem _ hz hw
  | mul z w _ _ hz hw => exact hmul z w hz hw

private theorem span_decomposition_coefficient {g : ℕ} {C : step_function_structure_matrix_step_filtration_foundations K g} (hC : C.good_hypotheses) {v : K⸨X⸩}
    (frame_derivative_formula : v ∈ Submodule.span K (Set.range C.f)) :
    ∃ F : Finset ℕ, v = ∑ l ∈ F, v.coeff (-(l : ℤ)) • C.f l := by
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp frame_derivative_formula
  have hcoeff : ∀ l ∉ C.cardinality_delta_norm_bounds, v.coeff (-(l : ℤ)) = c l := by
    intro l hl
    rw [← hc, Finsupp.sum, HahnSeries.coeff_sum]
    simp only [HahnSeries.coeff_smul, smul_eq_mul]
    rw [Finset.sum_eq_single l]
    · rw [hC.valuation_subring_span_decomposition l hl l hl]
      simp
    · intro i _ zero_set_degree_bound_degree_bounds_and_linear_dependence
      by_cases hi : i ∈ C.cardinality_delta_norm_bounds
      · rw [hC.zero i hi]
        simp
      · rw [hC.valuation_subring_span_decomposition i hi l hl]
        simp [Ne.symm zero_set_degree_bound_degree_bounds_and_linear_dependence]
    · intro hl'
      rw [Finsupp.notMem_support_iff.mp hl', zero_mul]
  refine ⟨c.support, ?_⟩
  conv_lhs => rw [← hc]
  rw [Finsupp.sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ C.cardinality_delta_norm_bounds
  · rw [hC.zero i hi, smul_zero, smul_zero]
  · rw [hcoeff i hi]

private theorem ring_element_order_nonpositive {g : ℕ} {C : step_function_structure_matrix_step_filtration_foundations K g} (hC : C.good_hypotheses) {v : K⸨X⸩}
    (frame_derivative_formula : v ∈ C.ring) : v.order ≤ 0 := by
  obtain ⟨F, hF⟩ := span_decomposition_coefficient hC (congruence_ring_in_span hC frame_derivative_formula)
  by_contra h_diag_im_lower_bound
  have hpos := not_le.mp h_diag_im_lower_bound
  have hz : ∀ l : ℕ, v.coeff (-(l : ℤ)) = 0 := fun l =>
    HahnSeries.coeff_eq_zero_of_lt_order (by omega)
  have cons_le_sum_pairs : v = 0 := by
    rw [hF]
    simp [hz]
  rw [cons_le_sum_pairs, HahnSeries.order_zero] at hpos
  exact lt_irrefl _ hpos

private theorem generator_coefficient_vanishing {g : ℕ} {C : step_function_structure_matrix_step_filtration_foundations K g} (hC : C.good_hypotheses) {l N : ℕ}
    (hl : l ≤ N) (hN : 2 * g ≤ N) : ∀ n < -(N : ℤ), (C.f l).coeff n = 0 := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = -(m : ℤ) := ⟨(-n).toNat, by omega⟩
  by_cases hlg : l ∈ C.cardinality_delta_norm_bounds
  · rw [hC.zero l hlg]
    simp
  · have hm : m ∉ C.cardinality_delta_norm_bounds := fun hm => by
      have := (hC.range m hm).2
      omega
    rw [hC.valuation_subring_span_decomposition l hlg m hm]
    simp only [ite_eq_right_iff, one_ne_zero, imp_false]
    omega

private theorem ring_element_in_finite_span {g : ℕ} {C : step_function_structure_matrix_step_filtration_foundations K g} (hC : C.good_hypotheses) {v : K⸨X⸩}
    (frame_derivative_formula : v ∈ C.ring) {N : ℕ} (ideal_restriction_norm_bound : ∀ n < -(N : ℤ), v.coeff n = 0) :
    v ∈ Submodule.span K
      (↑(((Finset.range (N + 1)).filter (· ∉ C.cardinality_delta_norm_bounds)).image C.f) : Set K⸨X⸩) := by
  obtain ⟨F, hF⟩ := span_decomposition_coefficient hC (congruence_ring_in_span hC frame_derivative_formula)
  rw [hF]
  refine Submodule.sum_mem _ fun l _ => ?_
  by_cases hl : l ∈ C.cardinality_delta_norm_bounds
  · rw [hC.zero l hl, smul_zero]
    exact Submodule.zero_mem _
  by_cases h_mem_cast : l ≤ N
  · refine Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_coe.mpr
      (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hl⟩))))
  · rw [ideal_restriction_norm_bound _ (by omega), zero_smul]
    exact Submodule.zero_mem _

private theorem dual_basis_linear_independence (s : Finset ℕ) (v : ℕ → K⸨X⸩)
    (frame_derivative_formula : ∀ i ∈ s, ∀ j ∈ s, (v j).coeff (-(i : ℤ)) = if i = j then 1 else 0) :
    LinearIndependent K (fun i : s => v i) := by
  rw [linearIndependent_iff']
  intro t c hsum i hi
  have h := congrArg (fun z : K⸨X⸩ => z.coeff (-(i.1 : ℤ))) hsum
  simp only [HahnSeries.coeff_sum, HahnSeries.coeff_smul, smul_eq_mul, HahnSeries.coeff_zero] at h
  rw [Finset.sum_eq_single i] at h
  · rw [frame_derivative_formula i.1 i.2 i.1 i.2] at h
    simpa using h
  · intro j _ hji
    have kernel_nonzero : i.1 ≠ j.1 := fun h => hji (Subtype.ext h.symm)
    rw [frame_derivative_formula i.1 i.2 j.1 j.2]
    simp [kernel_nonzero]
  · intro h'
    exact absurd hi h'

private theorem cardinality_bound_via_span (s t : Finset ℕ) (v w : ℕ → K⸨X⸩)
    (hli : LinearIndependent K (fun i : s => v i))
    (homogeneous_submodule_as_span : ∀ i ∈ s, v i ∈ Submodule.span K (↑(t.image w) : Set K⸨X⸩)) : s.card ≤ t.card := by
  have h := linearIndependent_le_span_aux' (fun i : s => v i) hli (↑(t.image w) : Set K⸨X⸩)
    (by rintro _ ⟨i, rfl⟩; exact homogeneous_submodule_as_span i.1 i.2)
  calc s.card = Fintype.card s := (Fintype.card_coe s).symm
    _ ≤ Fintype.card (↑(t.image w) : Set K⸨X⸩) := h
    _ = (t.image w).card := by simp
    _ ≤ t.card := Finset.card_image_le

private theorem cech_complex_rank_equals_g {g : ℕ} {C : step_function_structure_matrix_step_filtration_foundations K g} (hC : C.good_hypotheses)
    {A : Subalgebra K K⸨X⸩} (hCA : C.ring = A) {N : ℕ} (hN : 2 * g ≤ N) :
    ((Finset.range (N + 1)).filter (· ∉ subalgebra_order_set A)).card = g := by
  have hA : ∀ f ∈ A, f.order ≤ 0 := fun f hf => ring_element_order_nonpositive hC (hCA ▸ hf)
  choose! E hE using fun j (hj : j ∈ subalgebra_order_set A) => order_set_has_basis_element A j hj
  set P := (Finset.range (N + 1)).filter (· ∈ subalgebra_order_set A) with hP
  set Q := (Finset.range (N + 1)).filter (· ∉ C.cardinality_delta_norm_bounds) with hQ
  have hPQ : P.card ≤ Q.card := by
    refine cardinality_bound_via_span P Q E C.f ?_ ?_
    · refine dual_basis_linear_independence P E fun i hi j hj => ?_
      have hi' := (Finset.mem_filter.mp hi).2
      have hj' := (Finset.mem_filter.mp hj).2
      by_cases hij : i = j
      · subst hij
        simpa using (hE i hi').2.2.1
      · simpa [hij] using (hE j hj').2.2.2 i hi' hij
    · intro i hi
      have epsilon_bound_v2 : i < N + 1 := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
      have hi' := (Finset.mem_filter.mp hi).2
      refine ring_element_in_finite_span hC (hCA ▸ (hE i hi').1) fun n hn => ?_
      exact (hE i hi').2.1 n (by omega)
  have hQP : Q.card ≤ P.card := by
    refine cardinality_bound_via_span Q P C.f E ?_ ?_
    · exact dual_basis_linear_independence Q C.f fun i hi j hj =>
        hC.valuation_subring_span_decomposition j (Finset.mem_filter.mp hj).2 i (Finset.mem_filter.mp hi).2
    · intro l hl
      have h_mem_cast : l < N + 1 := Finset.mem_range.mp (Finset.mem_filter.mp hl).1
      have hmem : C.f l ∈ A := hCA ▸ Algebra.subset_adjoin ⟨l, rfl⟩
      rw [order_set_finite_linear_combination hA hE hmem N (generator_coefficient_vanishing hC (by omega) hN)]
      refine Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
      exact Finset.mem_coe.mpr (Finset.mem_image_of_mem E hj)
  have hr_intro : (Finset.range (N + 1)).filter (· ∈ C.cardinality_delta_norm_bounds) = C.cardinality_delta_norm_bounds := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, and_iff_right_iff_imp]
    intro hi
    have := (hC.range i hi).2
    omega
  have card_filter_split_2 := Finset.card_filter_add_card_filter_not (s := Finset.range (N + 1))
    (fun i => i ∈ C.cardinality_delta_norm_bounds)
  have card_filter_split := Finset.card_filter_add_card_filter_not (s := Finset.range (N + 1))
    (fun i => i ∈ subalgebra_order_set A)
  rw [hr_intro, hC.card] at card_filter_split_2
  simp only [Finset.card_range] at card_filter_split_2 card_filter_split
  have hQ' : Q.card = N + 1 - g := by rw [hQ]; omega
  have hP' : P.card = N + 1 - g := by omega
  rw [hP] at hP'
  omega

private theorem excluded_index_bounded {g : ℕ} {C : step_function_structure_matrix_step_filtration_foundations K g} (hC : C.good_hypotheses)
    {A : Subalgebra K K⸨X⸩} (hCA : C.ring = A) {k : ℕ} (hk : k ∉ subalgebra_order_set A) : k ≤ 2 * g := by
  by_contra hle
  have hlt : 2 * g < k := Nat.lt_of_not_le hle
  have h_j_bound_5 := cech_complex_rank_equals_g hC hCA (le_refl (2 * g))
  have h_vanishing_graded := cech_complex_rank_equals_g hC hCA hlt.le
  have hsub : (Finset.range (2 * g + 1)).filter (· ∉ subalgebra_order_set A) ⊂
      (Finset.range (k + 1)).filter (· ∉ subalgebra_order_set A) := by
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨k, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_range]
        exact ⟨by omega, hk⟩
      · simp only [Finset.mem_filter, Finset.mem_range, not_and]
        intro h
        exact absurd h (by omega)
    · refine Finset.filter_subset_filter _ fun x hx => ?_
      simp only [Finset.mem_range] at hx ⊢
      omega
  have := Finset.card_lt_card hsub
  omega

private theorem card_neg_order_set_eq_g {g : ℕ} {C : step_function_structure_matrix_step_filtration_foundations K g} (hC : C.good_hypotheses) {A : Subalgebra K K⸨X⸩}
    (hCA : C.ring = A) : {k : ℕ | ∀ f ∈ A, f.order ≠ -k}.encard = g := by
  have h_set_eq_singleton : {k : ℕ | ∀ f ∈ A, f.order ≠ -k} =
      ↑((Finset.range (2 * g + 1)).filter (· ∉ subalgebra_order_set A)) := by
    ext k
    simp only [Finset.coe_filter, Finset.mem_range]
    show (∀ f ∈ A, f.order ≠ -(k : ℤ)) ↔ _
    constructor
    · intro h
      have hk : k ∉ subalgebra_order_set A := fun ⟨f, hf, finrank_pos_6⟩ => h f hf finrank_pos_6
      exact ⟨Nat.lt_succ_of_le (excluded_index_bounded hC hCA hk), hk⟩
    · rintro ⟨_, hk⟩ f hf finrank_pos_6
      exact hk ⟨f, hf, finrank_pos_6⟩
  rw [h_set_eq_singleton, Set.encard_coe_eq_coe_finsetCard, cech_complex_rank_equals_g hC hCA (le_refl _)]

theorem opaque_implication_theorem : chart_ring_implies_bounded_order_subalgebra := by
  intro _ K _ g A
  refine ⟨fun hA hr_intro => exists_containment_element hA hr_intro, fun C hC hCA => ?_⟩
  have hA : ∀ f ∈ A, f.order ≤ 0 := fun f hf => ring_element_order_nonpositive hC (hCA ▸ hf)
  refine ⟨hA, card_neg_order_set_eq_g hC hCA, fun a y hy ha => ?_⟩
  exact adjoin_finite_rank_equals_valuation hA (fun k hk => excluded_index_bounded hC hCA hk) y hy ha

end bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.coefficient_bundle
