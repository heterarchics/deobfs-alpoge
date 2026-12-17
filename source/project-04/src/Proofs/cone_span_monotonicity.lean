import Proofs.fast_growing_iterate_bounds
import Proofs.poly_coefficient_norms
import Proofs.monomial_adjoin_degree
import Proofs.trace_valuation_adjoin
import Proofs.algebraic_independence_inversion
import Proofs.cone_valuation_height_bounds

noncomputable section

namespace bounded_height_framework.height_bound_conjectures_2.Cone

open MvPolynomial Module bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding reduction_axioms
open MvPolynomial Module bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding reduction_axioms

namespace cone_spanning_and_dual_construction

theorem evaluation_divisibility_monotone {g g' : ℕ} {σ K : Type} [CommRing K] {y : σ → K} {x : K}
    (h : bounded_dependence_with_constant g y x) (hg : g ≤ g') : bounded_dependence_with_constant g' y x := by
  obtain ⟨H, hH, ⟨hd, hc⟩, hz⟩ := h
  exact ⟨H, hH, ⟨hd.trans hg, hc.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩, hz⟩

theorem monotone_in_order_parameter {K : Type} [Field K] [CharZero K] {n s s' : ℕ} {τ : Fin n → K}
    {O : ValuationSubring K} (h : valuation_subring_specialization s τ O) (hs : s ≤ s') : valuation_subring_specialization s' τ O := by
  obtain ⟨z, hz, hs', hP⟩ := h
  exact ⟨z, hz, fun i => evaluation_divisibility_monotone (hs' i) hs, hP⟩

theorem cone_rank_monotone {n r s s' : ℕ} {X : transcendence_cone_data n} {e : Fin r → X.K} (h : X.good_tuple_structure_truncated_gauge_approximation s e) (hs : s ≤ s') :
    X.good_tuple_structure_truncated_gauge_approximation s' e :=
  ⟨h.1.trans hs, fun i => evaluation_divisibility_monotone (h.2 i) hs⟩

theorem genericity_monotone_in_degree_field {K : Type} [Field K] [CharZero K] {n g g' : ℕ} {z : Fin n → K}
    (h : has_rational_expansion g z) (hg : g ≤ g') : has_rational_expansion g' z := by
  obtain ⟨hi, hn, s', hs', w, hw, hgen⟩ := h
  exact ⟨hi, hn.trans hg, s', hs'.trans hg, w, fun l => evaluation_divisibility_monotone (hw l) hg, hgen⟩

theorem integer_scalar_in_span {K : Type} [Field K] [CharZero K] {N : ℕ} (e : Fin N → K) (a : ℤ)
    (i : Fin N) : (a : K) * e i ∈ matrix_image e := by
  have : (a : K) * e i = (a : ℚ) • e i := by rw [Rat.smul_def, Rat.cast_intCast]
  rw [this]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

abbrev cone_mk {n : ℕ} (X : transcendence_cone_data n) : alg_indep_data_algebraic_independence_bounding :=
  { K := X.K, τ := Fin n, y := X.τ, indep := X.basis.1 }

theorem cone_map_distributes_over_sum {n N : ℕ} {B : transcendence_cone_data n} (C : noether_normalization_data B) (y : B.K) (e : Fin N → B.K)
    (q : Fin N → ℚ) (c : C.Y.K) :
    C.a * C.ι (y * ∑ j, q j • e j) * c = ∑ j, q j • (C.a * C.ι (y * e j) * c) := by
  simp only [Rat.smul_def, Finset.mul_sum, map_sum, map_mul, map_ratCast, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem cone_map_preserves_span {n N : ℕ} {B : transcendence_cone_data n} (C : noether_normalization_data B) (y : B.K) (e : Fin N → B.K)
    (f : B.K) (hf : f ∈ matrix_image e) : C.a * C.ι (y * f) ∈ matrix_image (fun j => C.a * C.ι (y * e j)) := by
  rw [Submodule.mem_span_range_iff_exists_fun] at hf ⊢
  obtain ⟨q, rfl⟩ := hf
  exact ⟨q, by simpa using (cone_map_distributes_over_sum C y e q 1).symm⟩

theorem sequence_selector_def {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (hML : cone_universality_property) (hS : size_bound_class.entropy_admissibility G) {s n N : ℕ}
    {P : cone_cover_data n} {e : Fin N → P.B.K} (hP : P.size_bound_class s) (he : P.B.good_tuple_structure_truncated_gauge_approximation s e) :
    ∀ C ∈ P.log, ∀ i j, bounded_dependence_with_constant (G^[2] s) C.Y.τ (C.a * C.ι (P.y i * e j)) := by
  intro C hC i j
  have hs : s ≤ G s := (hG.lower_tail_sup s).le
  have h1 : bounded_dependence_with_constant (G s) P.B.τ (P.y i * e j) :=
    (hS.1 (cone_mk P.B) s _ _ (hP.2.1.2 i) (he.2 j)).2.1
  have h2 : bounded_dependence_with_constant (G s) C.Y.τ (C.ι (P.y i * e j)) :=
    (((hML n C.Y).1 P.B C.ι C.map).2.2.1 (G s) _).2 h1
  exact (hS.1 (cone_mk C.Y) (G s) _ _ (evaluation_divisibility_monotone (hP.2.2.2 C hC).2.2 hs) h2).2.1

theorem cone_log_separation {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (hML : cone_universality_property) (hS : size_bound_class.entropy_admissibility G)
    (h_finrank_le_s : cone_negative_le_condition G) (hRS : cone_dichotomy_property G) {s n L N : ℕ} {P : cone_cover_data n}
    {e : Fin N → P.B.K} (hP : P.size_bound_class s) (he : P.B.good_tuple_structure_truncated_gauge_approximation s e) (hL : L ≤ s) {l : Fin N}
    (hl : ¬ P.combined_valuation_property L (e l)) :
    ∃ C ∈ P.log, ∃ (i : Fin P.N) (O : ValuationSubring C.Y.K) (l' : C.Y.K),
      valuation_subring_specialization (G^[3] s) C.Y.τ O ∧ bounded_dependence_with_constant (G^[3] s) C.Y.τ l' ∧
      C.a * C.ι (P.y i * e l) * l' ∉ O ∧
      ∀ f ∈ matrix_image e, (∀ k, P.valid_transition 1 (P.y k * f)) → C.a * C.ι (P.y i * f) * l' ∈ O := by
  have hs0 : s ≤ G^[0] s := le_rfl
  have h2 : s ≤ G^[2] s := hG.up hs0 (by norm_num)
  have h3 : G (G^[2] s) ≤ G^[3] s := hG.iterate_bound_apply_g le_rfl
  have hw := sequence_selector_def hG hML hS hP he
  obtain ⟨i, hi⟩ := not_forall.mp hl
  by_cases nonvanishing_log_representation : ∀ C ∈ P.log, C.Y.cone_valuation_bounded_lift C.t P.m (C.a * C.ι (P.y i * e l))
  · have ht_result : ∃ C ∈ P.reg, ∃ O, rationals_and_elements_in_valuation_subring O C.t ∧
        ¬ C.Y.relaxed_valuation_bound O L P.m (C.a * C.ι (P.y i * e l)) := by
      by_contra h
      push Not at h
      exact hi ⟨nonvanishing_log_representation, h⟩
    obtain ⟨C, hC, O, hO, hnot⟩ := ht_result
    have hCs := hP.2.2.2 C (P.sub hC)
    rcases hRS (G^[2] s) n L P.m C.r C.Y C.t _ O (genericity_monotone_in_degree_field hCs.1 h2) (cone_rank_monotone hCs.2.1 h2)
      (hL.trans h2) (hP.2.2.1.trans h2) (hw C (P.sub hC) i l) hO with h | h
    · exact absurd h hnot
    obtain ⟨O', l', aeval_homogeneous_scaling_span_integrality_transcendence, hl', hout, opaque_X_property_from_group_data⟩ := h
    refine ⟨C, P.sub hC, i, O', l', monotone_in_order_parameter aeval_homogeneous_scaling_span_integrality_transcendence h3, evaluation_divisibility_monotone hl' h3, hout, ?_⟩
    intro f _ h_solution_exists
    exact opaque_X_property_from_group_data _ (by simpa using (h_solution_exists i).2 C hC)
  · push Not at nonvanishing_log_representation
    obtain ⟨C, hC, hnot⟩ := nonvanishing_log_representation
    have hCs := hP.2.2.2 C hC
    obtain ⟨O', l', aeval_homogeneous_scaling_span_integrality_transcendence, hl', hout, opaque_X_property_from_group_data⟩ := h_finrank_le_s (G^[2] s) n P.m N C.r C.Y
      (fun j => C.a * C.ι (P.y i * e j)) C.t _ (genericity_monotone_in_degree_field hCs.1 h2)
      ⟨he.1.trans h2, fun j => hw C hC i j⟩ (cone_rank_monotone hCs.2.1 h2) (hP.2.2.1.trans h2) hnot
    refine ⟨C, hC, i, O', l', monotone_in_order_parameter aeval_homogeneous_scaling_span_integrality_transcendence h3, evaluation_divisibility_monotone hl' h3, hout, ?_⟩
    intro f hf h_solution_exists
    exact opaque_X_property_from_group_data _ ⟨cone_map_preserves_span C _ e f hf, by simpa using (h_solution_exists i).1 C hC⟩

end cone_spanning_and_dual_construction

open cone_spanning_and_dual_construction in
theorem cone_spanning_and_dual_construction : height_power_bounds := by
  intro hML G G' h_inj_result hS h_alg_indep_basis h_finrank_le_s hRS s n L N P e hP he hL hex
  obtain ⟨l, hl⟩ := hex
  have hG := h_inj_result.1
  have h_extra_32 := hS.1
  have up : ∀ {x i k : ℕ}, x ≤ G^[i] s → i ≤ k → x ≤ G^[k] s := fun hx hik => hG.up hx hik
  have hs0 : s ≤ G^[0] s := le_rfl
  obtain ⟨C, hC, i, O, l', hO, hl', hout, opaque_X_property_from_group_data⟩ := cone_log_separation hG hML hS h_finrank_le_s hRS hP he hL hl
  have hCs := hP.2.2.2 C hC
  have hw := sequence_selector_def hG hML hS hP he C hC i
  have hφ : ∀ j, bounded_dependence_with_constant (G^[4] s) C.Y.τ (C.a * C.ι (P.y i * e j) * l') := fun j =>
    (h_extra_32 (cone_mk C.Y) (G^[3] s) _ _ (evaluation_divisibility_monotone (hw j) (up le_rfl (by norm_num))) hl').2.1
  obtain ⟨A, h_poly_coeff_nonneg, prod_in_weight_submodule, h_iteration⟩ := ((h_alg_indep_basis (G^[4] s) n C.Y
    (genericity_monotone_in_degree_field hCs.1 (up hs0 (by norm_num)))).2.2 (N + 1)
    (fun j => C.a * C.ι (P.y i * e j) * l') O
    ⟨he.1.trans (up hs0 (by norm_num)), hφ⟩).2
    (monotone_in_order_parameter hO (up le_rfl (by norm_num))) ⟨l, hout⟩
  obtain ⟨i0, kernel_preservation_bounded_height_polynomials_and_eigenform_exi⟩ := Function.ne_iff.mp h_poly_coeff_nonneg
  have h_not_in_ideal : A i0 ≠ 0 := kernel_preservation_bounded_height_polynomials_and_eigenform_exi
  have hAK : ∀ j, bounded_dependence_with_constant (G^[7] s) P.B.τ ((A j : ℤ) : P.B.K) := fun j =>
    (h_extra_32 (cone_mk P.B) (G^[6] s) (e l) (e l) (evaluation_divisibility_monotone (he.2 l) (up hs0 (by norm_num)))
      (evaluation_divisibility_monotone (he.2 l) (up hs0 (by norm_num)))).2.2.2.2.2 (A j)
      ((prod_in_weight_submodule j).trans (Nat.pow_le_pow_right (by norm_num)
        (hG.iterate_bound_apply_g (up le_rfl (by norm_num) : G^[4] s ≤ G^[5] s))))
  refine ⟨fun k => (A i0 : P.B.K) * e (i0.succAbove k) - (A (i0.succAbove k) : P.B.K) * e i0,
    ⟨(Nat.le_succ N).trans (he.1.trans (h_inj_result.le hs0 (by norm_num))), fun k => ?_⟩,
    fun k => sub_mem (integer_scalar_in_span e _ _) (integer_scalar_in_span e _ _), ?_⟩
  · have hp : ∀ (j j' : Fin (N + 1)), bounded_dependence_with_constant (G^[8] s) P.B.τ ((A j : P.B.K) * e j') :=
      fun j j' => (h_extra_32 (cone_mk P.B) (G^[7] s) _ _ (hAK j)
        (evaluation_divisibility_monotone (he.2 j') (up hs0 (by norm_num)))).2.1
    have hn : bounded_dependence_with_constant (G^[9] s) P.B.τ (-((A (i0.succAbove k) : P.B.K) * e i0)) :=
      (h_extra_32 (cone_mk P.B) (G^[8] s) _ _ (hp (i0.succAbove k) i0) (hp (i0.succAbove k) i0)).2.2.1
    have hsum := (h_extra_32 (cone_mk P.B) (G^[9] s) _ _
      (evaluation_divisibility_monotone (hp i0 (i0.succAbove k)) (up le_rfl (by norm_num))) hn).1
    rw [← sub_eq_add_neg] at hsum
    exact evaluation_divisibility_monotone hsum (h_inj_result.le (hG.iterate_bound_apply_g (i := 9) le_rfl) (by norm_num))
  · intro f hf h_bound_72
    have valuation_lt_one_5 := opaque_X_property_from_group_data f hf h_bound_72
    rw [Submodule.mem_span_range_iff_exists_fun] at hf ⊢
    obtain ⟨q, rfl⟩ := hf
    have hmem : ∑ j, q j • (C.a * C.ι (P.y i * e j) * l') ∈ O := by
      rw [← cone_map_distributes_over_sum]; exact valuation_lt_one_5
    have hq := h_iteration q hmem
    have hK : ∑ j, (q j : P.B.K) * (A j : P.B.K) = 0 := by
      have := congrArg (Rat.cast : ℚ → P.B.K) hq
      push_cast at this
      exact this
    have hA : (A i0 : P.B.K) ≠ 0 := Int.cast_ne_zero.mpr h_not_in_ideal
    rw [Fin.sum_univ_succAbove _ i0] at hK
    refine ⟨fun k => q (i0.succAbove k) / A i0, ?_⟩
    rw [Fin.sum_univ_succAbove _ i0]
    simp only [Rat.smul_def]
    push_cast
    have hrel : ∑ k, (q (i0.succAbove k) : P.B.K) * (A (i0.succAbove k) : P.B.K) =
        -((q i0 : P.B.K) * (A i0 : P.B.K)) := by linear_combination hK
    calc ∑ k, (q (i0.succAbove k) : P.B.K) / (A i0 : P.B.K) *
          ((A i0 : P.B.K) * e (i0.succAbove k) - (A (i0.succAbove k) : P.B.K) * e i0)
        = ∑ k, (q (i0.succAbove k) : P.B.K) * e (i0.succAbove k) -
          (∑ k, (q (i0.succAbove k) : P.B.K) * (A (i0.succAbove k) : P.B.K)) /
            (A i0 : P.B.K) * e i0 := by
          rw [Finset.sum_div, Finset.sum_mul, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun k _ => ?_
          field_simp
      _ = (q i0 : P.B.K) * e i0 + ∑ k, (q (i0.succAbove k) : P.B.K) * e (i0.succAbove k) := by
          rw [hrel]
          field_simp
          ring

end bounded_height_framework.height_bound_conjectures_2.Cone
