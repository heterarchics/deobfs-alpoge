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

namespace order_prop_nine

theorem evaluation_divisibility_monotone {g g' : ℕ} (hg : g ≤ g') {τ K : Type} [CommRing K] {y : τ → K}
    {x : K} (h : bounded_dependence_with_constant g y x) : bounded_dependence_with_constant g' y x := by
  obtain ⟨H, hH, ⟨hd, hc⟩, hz⟩ := h
  exact ⟨H, hH, ⟨hd.trans hg, hc.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩, hz⟩

theorem cone_rank_monotone {d : ℕ} (X : transcendence_basis_structure d) {g g' : ℕ} (hg : g ≤ g') {N : ℕ} {e : Fin N → X.K}
    (h : X.good_tuple_structure_truncated_gauge_approximation g e) : X.good_tuple_structure_truncated_gauge_approximation g' e :=
  ⟨h.1.trans hg, fun i => evaluation_divisibility_monotone hg (h.2 i)⟩

theorem nonzero_member_implies_nonzero_element {K : Type} [Field K] [CharZero K] {N : ℕ} {e : Fin N → K} {f : K}
    (hf : f ∈ matrix_image e) (h0 : f ≠ 0) : ∃ l, e l ≠ 0 := by
  by_contra kernel_nonzero
  push Not at kernel_nonzero
  apply h0
  have : matrix_image e = ⊥ := by
    rw [Submodule.span_eq_bot]
    rintro _ ⟨l, rfl⟩
    exact kernel_nonzero l
  rw [this] at hf
  exact (Submodule.mem_bot ℚ).mp hf

theorem rec {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (hS : field_lifting_and_implicit_function G) (s d L m j : ℕ) (X : transcendence_basis_structure d)
    (hy : X.good_tuple_structure_truncated_gauge_approximation s X.y) (hL : 0 < L) (hs : L + m + j ≤ s) :
    ∀ (N k : ℕ) (e : Fin N → X.K), k + N ≤ s → X.good_tuple_structure_truncated_gauge_approximation (G^[k] s) e →
      ∀ f ∈ matrix_image e, f ≠ 0 →
      (∀ a, X.separated_uniform_bound m (X.y a ^ j * f)) →
        ∃ b ∈ matrix_image e, b ≠ 0 ∧ bounded_dependence_with_constant (G^[s] s) X.τ b ∧ X.combined_valuation_property L m j b := by
  intro N
  induction N with
  | zero =>
    intro k e _ _ f hf h0 _
    obtain ⟨l, _⟩ := nonzero_member_implies_nonzero_element hf h0
    exact l.elim0
  | succ N ih =>
    intro k e hk he f hf h0 group_convolution_form
    by_cases hA : ∃ l, ¬ X.combined_valuation_property L m j (e l)
    · have hst : s ≤ G^[k] s := hG.le_iterate_self k s
      obtain ⟨e', coroot_commutes_with_other_e, hsub, h_deformation⟩ :=
        hS (G^[k] s) d L m j N X e (cone_rank_monotone X hst hy) he hL (hs.trans hst) hA
      have he'' : X.good_tuple_structure_truncated_gauge_approximation (G^[k + 1] s) e' := by
        rwa [Function.iterate_succ_apply']
      obtain ⟨b, hb, corollary_Q, hbs, hba⟩ :=
        ih (k + 1) e' (by omega) he'' f (h_deformation f hf group_convolution_form) h0 group_convolution_form
      refine ⟨b, ?_, corollary_Q, hbs, hba⟩
      have hle : matrix_image e' ≤ matrix_image e :=
        Submodule.span_le.mpr (Set.range_subset_iff.mpr hsub)
      exact hle hb
    · push Not at hA
      obtain ⟨l, hl⟩ := nonzero_member_implies_nonzero_element hf h0
      exact ⟨e l, Submodule.subset_span ⟨l, rfl⟩, hl,
        evaluation_divisibility_monotone (hG.lift_iterate_monotone (by omega) le_rfl) (he.2 l), hA l⟩

end order_prop_nine

theorem order_prop_nine : relation_preserves_property_i := by
  intro G G' left_kernel_of_one_minus_eps hS s d L m j N X e hy he hL hs f hf h0 group_convolution_form
  obtain ⟨b, hb, corollary_Q, hbs, hba⟩ :=
    order_prop_nine.rec left_kernel_of_one_minus_eps.1 hS s d L m j X hy hL hs N 0 e (by simpa using he.1)
      (by simpa using he) f hf h0 group_convolution_form
  refine ⟨b, hb, corollary_Q, order_prop_nine.evaluation_divisibility_monotone ?_ hbs, hba⟩
  have h1 : s ≤ G^[99] s := left_kernel_of_one_minus_eps.1.le_iterate_self 99 s
  exact (left_kernel_of_one_minus_eps.1.lift_iterate_monotone h1 le_rfl).trans (left_kernel_of_one_minus_eps.2 s)

end bounded_height_framework.height_bound_conjectures_2.reduction_axioms
