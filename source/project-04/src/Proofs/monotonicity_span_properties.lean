import Proofs.fast_growing_iterate_bounds
import Proofs.poly_coefficient_norms
import Proofs.monomial_adjoin_degree
import Proofs.trace_valuation_adjoin
import Proofs.algebraic_independence_inversion
import Proofs.transcendence_valuation_subring

noncomputable section

namespace bounded_height_framework.height_bound_conjectures_2.reduction_axioms

open MvPolynomial Module bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding
open MvPolynomial Module bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding

namespace main_theorem_2

theorem evaluation_divisibility_monotone {g g' : ℕ} {σ K : Type} [CommRing K] {y : σ → K} {x : K}
    (h : bounded_dependence_with_constant g y x) (hg : g ≤ g') : bounded_dependence_with_constant g' y x := by
  obtain ⟨H, hH, ⟨hd, hc⟩, hz⟩ := h
  exact ⟨H, hH, ⟨hd.trans hg, hc.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩, hz⟩

theorem monotone_in_order_parameter {K : Type} [Field K] [CharZero K] {n s s' : ℕ} {τ : Fin n → K}
    {O : ValuationSubring K} (h : valuation_subring_specialization s τ O) (hs : s ≤ s') : valuation_subring_specialization s' τ O := by
  obtain ⟨z, hz, hs', hP⟩ := h
  exact ⟨z, hz, fun i => evaluation_divisibility_monotone (hs' i) hs, hP⟩

theorem cone_rank_monotone {d s s' N : ℕ} {X : transcendence_basis_structure d} {e : Fin N → X.K} (h : X.good_tuple_structure_truncated_gauge_approximation s e) (hs : s ≤ s') :
    X.good_tuple_structure_truncated_gauge_approximation s' e :=
  ⟨h.1.trans hs, fun i => evaluation_divisibility_monotone (h.2 i) hs⟩

theorem implies_second_property_monotonicity_and_span_properties {d m : ℕ} {X : transcendence_basis_structure d} {f : X.K} (h : X.separated_uniform_bound m f) : X.cone_valuation_bounded_lift m f :=
  fun O hO => (h O hO).imp fun _ hu => hu.2

theorem product_of_span_elements_in_submodule {K : Type} [Field K] [CharZero K] {N : ℕ} (e : Fin N → K) (c f : K)
    (hf : f ∈ matrix_image e) : c * f ∈ matrix_image (fun i => c * e i) := by
  rw [Submodule.mem_span_range_iff_exists_fun] at hf ⊢
  obtain ⟨q, rfl⟩ := hf
  exact ⟨q, by rw [Finset.mul_sum]; simp⟩

theorem integer_scalar_in_span {K : Type} [Field K] [CharZero K] {N : ℕ} (e : Fin N → K) (a : ℤ)
    (i : Fin N) : (a : K) * e i ∈ matrix_image e := by
  have : (a : K) * e i = (a : ℚ) • e i := by rw [Rat.smul_def, Rat.cast_intCast]
  rw [this]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

abbrev cone_mk {d : ℕ} (X : transcendence_basis_structure d) : alg_indep_data_algebraic_independence_bounding :=
  { K := X.K, τ := Fin X.n, y := X.τ, indep := X.basis.1 }

end main_theorem_2

open main_theorem_2 in
theorem main_theorem_2 : main_log_height_bound_2 := by
  intro G G' h_inj_result hS h_zero_locus_line three_div_sqrt_t h_intro_var_31 s d L m j N X e hy he l_pos hs hex
  obtain ⟨l, hl⟩ := hex
  have hG := h_inj_result.1
  have h_extra_32 := hS.1
  have h_intro_var_46 := hS.2.1
  have up : ∀ {x i k : ℕ}, x ≤ G^[i] s → i ≤ k → x ≤ G^[k] s := fun hx hik => hG.up hx hik
  have hs0 : s ≤ G^[0] s := le_rfl
  obtain ⟨c, O, l', hc, hO, hl', hout, opaque_X_property_from_group_data⟩ : ∃ (c : X.K) (O : ValuationSubring X.K) (l' : X.K),
      bounded_dependence_with_constant (G^[3] s) X.τ c ∧ valuation_subring_specialization (G^[3] s) X.τ O ∧ bounded_dependence_with_constant (G^[3] s) X.τ l' ∧
      c * e l * l' ∉ O ∧ ∀ f ∈ matrix_image e, (∀ a, X.separated_uniform_bound m (X.y a ^ j * f)) → c * f * l' ∈ O := by
    by_cases nonvanishing_log_representation : ∀ a, X.cone_valuation_bounded_lift m (X.y a ^ j * e l)
    · have ht_result : ∃ O, X.good_function_structure_probabilistic_independence_bounds O ∧ ¬ X.relaxed_valuation_bound O L m (e l) := by
        by_contra h
        push Not at h
        exact hl ⟨nonvanishing_log_representation, h⟩
      obtain ⟨O, cone_satisfaction, hreg⟩ := ht_result
      rcases h_intro_var_31 s d L m X (e l) O hy l_pos (by omega) (by omega) (he.2 l) cone_satisfaction with h | h
      · exact absurd h hreg
      obtain ⟨O', l', aeval_homogeneous_scaling_span_integrality_transcendence, hl', hout, opaque_X_property_from_group_data⟩ := h
      have h1 : bounded_dependence_with_constant (G s) X.τ ((1 : ℤ) : X.K) :=
        ((h_extra_32 (cone_mk X) s (e l) (e l) (he.2 l) (he.2 l)).2.2.2.2.2 1
          (by simpa using Nat.one_le_two_pow))
      have h_q_2 : G s ≤ G^[3] s := up (hG.iterate_bound_apply_g hs0) (by norm_num)
      refine ⟨1, O', l', ?_, monotone_in_order_parameter aeval_homogeneous_scaling_span_integrality_transcendence h_q_2, evaluation_divisibility_monotone hl' h_q_2, by simpa using hout, ?_⟩
      · simpa using evaluation_divisibility_monotone h1 h_q_2
      · intro f _ hf
        have := opaque_X_property_from_group_data f (by simpa [X.one] using hf 1)
        simpa using this
    · push Not at nonvanishing_log_representation
      obtain ⟨a, ha⟩ := nonvanishing_log_representation
      have hq : bounded_rational_expression s X.y (X.y a ^ j) := by
        refine ⟨MvPolynomial.X a ^ j, 1, ⟨?_, ?_⟩, ⟨?_, ?_⟩, by simp, by simp⟩
        · rw [totalDegree_X_pow]; omega
        · rw [X_pow_eq_monomial, support_monomial]; simpa using Nat.one_le_two_pow
        · simp
        · simpa [support_one] using Nat.one_le_two_pow
      have hc : bounded_dependence_with_constant (G s) X.τ (X.y a ^ j) := (h_intro_var_46 (cone_mk X) s (Fin (d + 2))).1 X.y _
        (fun i => hy.2 i) hq
      have hc1 : bounded_dependence_with_constant (G^[1] s) X.τ (X.y a ^ j) := hc
      have he1 : ∀ i, bounded_dependence_with_constant (G^[2] s) X.τ (X.y a ^ j * e i) := fun i =>
        evaluation_divisibility_monotone ((h_extra_32 (cone_mk X) (G^[1] s) _ _ hc1
          (evaluation_divisibility_monotone (he.2 i) (up hs0 (by norm_num)))).2.1) (hG.iterate_bound_apply_g le_rfl)
      have hF := three_div_sqrt_t (G^[2] s) d m (N + 1) X (fun i => X.y a ^ j * e i) (X.y a ^ j * e l)
        (cone_rank_monotone hy (up hs0 (by norm_num)))
        ⟨he.1.trans (up hs0 (by norm_num)), he1⟩
        (by have := up hs0 (k := 2) (by norm_num); omega) ha
      obtain ⟨O', l', aeval_homogeneous_scaling_span_integrality_transcendence, hl', hout, opaque_X_property_from_group_data⟩ := hF
      have h3 : G (G^[2] s) ≤ G^[3] s := hG.iterate_bound_apply_g le_rfl
      refine ⟨X.y a ^ j, O', l', evaluation_divisibility_monotone hc1 (up le_rfl (by norm_num)),
        monotone_in_order_parameter aeval_homogeneous_scaling_span_integrality_transcendence h3, evaluation_divisibility_monotone hl' h3, hout, ?_⟩
      intro f hf h_bound_72
      exact opaque_X_property_from_group_data _ ⟨product_of_span_elements_in_submodule e _ f hf, implies_second_property_monotonicity_and_span_properties (h_bound_72 a)⟩
  have hφ : ∀ i, bounded_dependence_with_constant (G^[5] s) X.τ (c * e i * l') := fun i => by
    have h4 : bounded_dependence_with_constant (G^[4] s) X.τ (c * e i) :=
      (h_extra_32 (cone_mk X) (G^[3] s) _ _ hc (evaluation_divisibility_monotone (he.2 i) (up hs0 (by norm_num)))).2.1
    exact (h_extra_32 (cone_mk X) (G^[4] s) _ _ h4 (evaluation_divisibility_monotone hl' (up le_rfl (by norm_num)))).2.1
  obtain ⟨A, h_poly_coeff_nonneg, prod_in_weight_submodule, h_iteration⟩ := h_zero_locus_line (G^[5] s) d (N + 1) X (fun i => c * e i * l') O
    (cone_rank_monotone hy (up hs0 (by norm_num))) ⟨he.1.trans (up hs0 (by norm_num)), hφ⟩
    (monotone_in_order_parameter hO (up le_rfl (by norm_num))) ⟨l, hout⟩
  obtain ⟨i0, kernel_preservation_bounded_height_polynomials_and_eigenform_exi⟩ := Function.ne_iff.mp h_poly_coeff_nonneg
  have h_not_in_ideal : A i0 ≠ 0 := kernel_preservation_bounded_height_polynomials_and_eigenform_exi
  have hAK : ∀ i, bounded_dependence_with_constant (G^[7] s) X.τ ((A i : ℤ) : X.K) := fun i =>
    (h_extra_32 (cone_mk X) (G^[6] s) (e l) (e l) (evaluation_divisibility_monotone (he.2 l) (up hs0 (by norm_num)))
      (evaluation_divisibility_monotone (he.2 l) (up hs0 (by norm_num)))).2.2.2.2.2 (A i)
      ((prod_in_weight_submodule i).trans (Nat.pow_le_pow_right (by norm_num) (hG.iterate_bound_apply_g le_rfl)))
  refine ⟨fun k => (A i0 : X.K) * e (i0.succAbove k) - (A (i0.succAbove k) : X.K) * e i0,
    ⟨(Nat.le_succ N).trans (he.1.trans (h_inj_result.le hs0 (by norm_num))), fun k => ?_⟩,
    fun k => sub_mem (integer_scalar_in_span e _ _) (integer_scalar_in_span e _ _), ?_⟩
  · have hp : ∀ (i i' : Fin (N + 1)), bounded_dependence_with_constant (G^[8] s) X.τ ((A i : X.K) * e i') := fun i i' =>
      (h_extra_32 (cone_mk X) (G^[7] s) _ _ (hAK i) (evaluation_divisibility_monotone (he.2 i') (up hs0 (by norm_num)))).2.1
    have hn : bounded_dependence_with_constant (G^[9] s) X.τ (-((A (i0.succAbove k) : X.K) * e i0)) :=
      (h_extra_32 (cone_mk X) (G^[8] s) _ _ (hp (i0.succAbove k) i0) (hp (i0.succAbove k) i0)).2.2.1
    have hsum := (h_extra_32 (cone_mk X) (G^[9] s) _ _
      (evaluation_divisibility_monotone (hp i0 (i0.succAbove k)) (up le_rfl (by norm_num))) hn).1
    rw [← sub_eq_add_neg] at hsum
    exact evaluation_divisibility_monotone hsum (h_inj_result.le (hG.iterate_bound_apply_g (i := 9) le_rfl) (by norm_num))
  · intro f hf h_bound_72
    have valuation_lt_one_5 := opaque_X_property_from_group_data f hf h_bound_72
    rw [Submodule.mem_span_range_iff_exists_fun] at hf ⊢
    obtain ⟨q, rfl⟩ := hf
    have hmem : ∑ i, q i • (c * e i * l') ∈ O := by
      convert valuation_lt_one_5 using 1
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Rat.smul_def, Rat.smul_def]; ring
    have hq := h_iteration q hmem
    have hK : ∑ i, (q i : X.K) * (A i : X.K) = 0 := by
      have := congrArg (Rat.cast : ℚ → X.K) hq
      push_cast at this
      exact this
    have hA : (A i0 : X.K) ≠ 0 := Int.cast_ne_zero.mpr h_not_in_ideal
    rw [Fin.sum_univ_succAbove _ i0] at hK
    refine ⟨fun k => q (i0.succAbove k) / A i0, ?_⟩
    rw [Fin.sum_univ_succAbove _ i0]
    simp only [Rat.smul_def]
    push_cast
    have hrel : ∑ k, (q (i0.succAbove k) : X.K) * (A (i0.succAbove k) : X.K) =
        -((q i0 : X.K) * (A i0 : X.K)) := by linear_combination hK
    calc ∑ k, (q (i0.succAbove k) : X.K) / (A i0 : X.K) *
          ((A i0 : X.K) * e (i0.succAbove k) - (A (i0.succAbove k) : X.K) * e i0)
        = ∑ k, (q (i0.succAbove k) : X.K) * e (i0.succAbove k) -
          (∑ k, (q (i0.succAbove k) : X.K) * (A (i0.succAbove k) : X.K)) / (A i0 : X.K) * e i0 := by
          rw [Finset.sum_div, Finset.sum_mul, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun k _ => ?_
          field_simp
      _ = (q i0 : X.K) * e i0 + ∑ k, (q (i0.succAbove k) : X.K) * e (i0.succAbove k) := by
          rw [hrel]
          field_simp
          ring

end bounded_height_framework.height_bound_conjectures_2.reduction_axioms
