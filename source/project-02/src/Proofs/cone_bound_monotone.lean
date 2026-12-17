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

namespace cone_main_result_cone_fundamental_theory_6

theorem evaluation_divisibility_monotone {g g' : ℕ} (hg : g ≤ g') {τ K : Type} [CommRing K] {y : τ → K}
    {x : K} (h : bounded_dependence_with_constant g y x) : bounded_dependence_with_constant g' y x := by
  obtain ⟨H, hH, ⟨hd, hc⟩, hz⟩ := h
  exact ⟨H, hH, ⟨hd.trans hg, hc.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩, hz⟩

theorem cone_rank_monotone {n : ℕ} (X : transcendence_cone_data n) {g g' : ℕ} (hg : g ≤ g') {N : ℕ} {e : Fin N → X.K}
    (h : X.good_tuple_structure_truncated_gauge_approximation g e) : X.good_tuple_structure_truncated_gauge_approximation g' e :=
  ⟨h.1.trans hg, fun i => evaluation_divisibility_monotone hg (h.2 i)⟩

theorem genericity_monotone_in_degree_field {n : ℕ} {K : Type} [Field K] [CharZero K] {z : Fin n → K} {g g' : ℕ}
    (hg : g ≤ g') (h : has_rational_expansion g z) : has_rational_expansion g' z := by
  obtain ⟨hi, hn, s, hs, w, hw, hgen⟩ := h
  exact ⟨hi, hn.trans hg, s, hs.trans hg, w, fun l => evaluation_divisibility_monotone hg (hw l), hgen⟩

theorem size_monotone_inductive_step_arithmetic {n : ℕ} (P : cone_cover_data n) {g g' : ℕ} (hg : g ≤ g') (h : P.has_nat_size g) :
    P.has_nat_size g' := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨genericity_monotone_in_degree_field hg h1, cone_rank_monotone P.B hg h2, h3.trans hg, fun C hC => ?_⟩
  obtain ⟨c1, c2, matrix_divisibility_implies_subspace_preservation⟩ := h4 C hC
  exact ⟨genericity_monotone_in_degree_field hg c1, cone_rank_monotone C.Y hg c2, evaluation_divisibility_monotone hg matrix_divisibility_implies_subspace_preservation⟩

theorem nonzero_member_implies_nonzero_element {K : Type} [Field K] [CharZero K] {N : ℕ} {e : Fin N → K} {f : K}
    (hf : f ∈ span_closed e) (h0 : f ≠ 0) : ∃ l, e l ≠ 0 := by
  by_contra kernel_nonzero
  push Not at kernel_nonzero
  apply h0
  have : span_closed e = ⊥ := by
    rw [Submodule.span_eq_bot]
    rintro _ ⟨l, rfl⟩
    exact kernel_nonzero l
  rw [this] at hf
  exact (Submodule.mem_bot ℚ).mp hf

theorem rec {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (hS : cone_replacement_property G) (s n L : ℕ) (P : cone_cover_data n)
    (hP : P.has_nat_size s) (hs : L ≤ s) :
    ∀ (N k : ℕ) (e : Fin N → P.B.K), k + N ≤ s → P.B.good_tuple_structure_truncated_gauge_approximation (G^[k] s) e →
      ∀ f ∈ span_closed e, f ≠ 0 → (∀ i, P.valid_transition 1 (P.y i * f)) →
        ∃ b ∈ span_closed e, b ≠ 0 ∧ bounded_dependence_with_constant (G^[s] s) P.B.τ b ∧ P.generic_valuation_property L b := by
  intro N
  induction N with
  | zero =>
    intro k e _ _ f hf h0 _
    obtain ⟨l, _⟩ := nonzero_member_implies_nonzero_element hf h0
    exact l.elim0
  | succ N ih =>
    intro k e hk he f hf h0 h_solution_exists
    by_cases hA : ∃ l, ¬ P.generic_valuation_property L (e l)
    · have hst : s ≤ G^[k] s := hG.le_iterate_self k s
      obtain ⟨e', coroot_commutes_with_other_e, hsub, h_deformation⟩ :=
        hS (G^[k] s) n L N P e (size_monotone_inductive_step_arithmetic P hst hP) he (hs.trans hst) hA
      have he'' : P.B.good_tuple_structure_truncated_gauge_approximation (G^[k + 1] s) e' := by
        rwa [Function.iterate_succ_apply']
      obtain ⟨b, hb, corollary_Q, hbs, hba⟩ :=
        ih (k + 1) e' (by omega) he'' f (h_deformation f hf h_solution_exists) h0 h_solution_exists
      refine ⟨b, ?_, corollary_Q, hbs, hba⟩
      have hle : span_closed e' ≤ span_closed e :=
        Submodule.span_le.mpr (Set.range_subset_iff.mpr hsub)
      exact hle hb
    · push Not at hA
      obtain ⟨l, hl⟩ := nonzero_member_implies_nonzero_element hf h0
      exact ⟨e l, Submodule.subset_span ⟨l, rfl⟩, hl,
        evaluation_divisibility_monotone (hG.lift_iterate_monotone (by omega) le_rfl) (he.2 l), hA l⟩

end cone_main_result_cone_fundamental_theory_6

theorem cone_main_result_cone_fundamental_theory_6 : cone_lift_transfer_9 := by
  intro G G' left_kernel_of_one_minus_eps hS s n L N P e hP he hL f hf h0 h_solution_exists
  obtain ⟨b, hb, corollary_Q, hbs, hba⟩ :=
    cone_main_result_cone_fundamental_theory_6.rec left_kernel_of_one_minus_eps.1 hS s n L P hP hL N 0 e (by simpa using he.1)
      (by simpa using he) f hf h0 h_solution_exists
  refine ⟨b, hb, corollary_Q, cone_main_result_cone_fundamental_theory_6.evaluation_divisibility_monotone ?_ hbs, hba⟩
  have h1 : s ≤ G^[99] s := left_kernel_of_one_minus_eps.1.le_iterate_self 99 s
  exact (left_kernel_of_one_minus_eps.1.lift_iterate_monotone h1 le_rfl).trans (left_kernel_of_one_minus_eps.2 s)

end bounded_height_framework.height_bound_conjectures_2.Cone
