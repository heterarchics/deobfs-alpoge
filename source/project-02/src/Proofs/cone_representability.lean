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

namespace cone_point_representability

theorem cone_point_representable {n : ℕ} (X : transcendence_cone_data n) (x : X.K) : ∃ g, bounded_dependence_with_constant g X.τ x := by
  by_contra hno
  push Not at hno
  have hnot : ¬ AlgebraicIndependent ℤ (fun o : Option (Fin n) => o.elim x X.τ) := by
    intro h
    have : Algebra.IsAlgebraic ℤ ℚ := IsLocalization.isAlgebraic ℚ (nonZeroDivisors ℤ)
    have hq : AlgebraicIndependent ℚ (fun o : Option (Fin n) => o.elim x X.τ) :=
      h.extendScalars ℚ
    exact (X.basis.1.option_iff_transcendental x).1 hq (X.basis.isAlgebraic.isAlgebraic x)
  apply hnot
  rw [algebraicIndependent_iff_injective_aeval]
  refine (injective_iff_map_eq_zero _).2 fun H hH => ?_
  by_contra h_alg_indep_apply
  exact hno (H.totalDegree + ∑ a ∈ H.support, (H.coeff a).natAbs)
    ⟨H, h_alg_indep_apply, ⟨Nat.le_add_right _ _, (Nat.le_add_left _ _).trans Nat.lt_two_pow_self.le⟩, hH⟩

theorem evaluation_divisibility_monotone {g g' : ℕ} {K : Type} [CommRing K] {n : ℕ} {y : Fin n → K} {x : K}
    (h : bounded_dependence_with_constant g y x) (hg : g ≤ g') : bounded_dependence_with_constant g' y x := by
  obtain ⟨H, hH, hb, he⟩ := h
  exact ⟨H, hH, ((bounded_poly_closure_properties_holds _ Empty g g' H 0).1 hg hb), he⟩

theorem cone_section_exists {n : ℕ} (X : transcendence_cone_data n) : ∃ s, has_rational_expansion s X.τ := by
  classical
  obtain ⟨S, hS⟩ := X.fg
  choose g hg using cone_point_representable X
  refine ⟨n + S.card + ∑ x ∈ S, g x, X.basis.1, by omega, S.card, by omega,
    fun i => (S.equivFin.symm i : X.K), fun i => ?_, ?_⟩
  · refine evaluation_divisibility_monotone (hg (S.equivFin.symm i : X.K)) ?_
    have := Finset.single_le_sum (f := g) (fun _ _ => Nat.zero_le _) (S.equivFin.symm i).2
    omega
  · have hr : Set.range (fun i => (S.equivFin.symm i : X.K)) = ↑S := by
      ext x
      constructor
      · rintro ⟨i, rfl⟩
        exact (S.equivFin.symm i).2
      · intro hx
        exact ⟨S.equivFin ⟨x, hx⟩, by simp⟩
    simp only [gen, hr, hS]

theorem cone_composition_index_map {n : ℕ} (X : transcendence_cone_data n) (s : ℕ) (x : X.K)
    (hx : x = 0 ∨ x = 1 ∨ ∃ l, X.τ l = x) : bounded_dependence_with_constant (2 * s + 2) X.τ x := by
  let V : Option (Fin n) → MvPolynomial (Option (Fin n)) ℤ := MvPolynomial.X
  have hB := bounded_poly_closure_properties_holds (Option (Fin n)) Empty
  have hV : ∀ o, bounded_height_number_field_structure 1 (V o) := (hB 1 1 0 0).2.2.1
  have bound_monotone_exponent : ∀ P, bounded_height_number_field_structure 2 P → bounded_height_number_field_structure (2 * s + 2) P := fun P =>
    (hB 2 (2 * s + 2) P 0).1 (by omega)
  rcases hx with rfl | rfl | ⟨l, rfl⟩
  · exact ⟨V none, MvPolynomial.X_ne_zero _, bound_monotone_exponent _ ((hB 1 2 (V none) 0).1 (by omega) (hV _)),
      by simp [V]⟩
  · have hC : bounded_height_number_field_structure 1 (C 1 : MvPolynomial (Option (Fin n)) ℤ) :=
      (hB 1 1 0 0).2.2.2.1 1 (by norm_num)
    have h2 : bounded_height_number_field_structure 2 (V none + -C 1) :=
      (hB 1 1 (V none) (-C 1)).2.2.2.2.2.1 (hV _) ((hB 1 1 (C 1) 0).2.2.2.2.1 hC)
    refine ⟨V none + -C 1, fun h0 => ?_, bound_monotone_exponent _ h2, by simp [V]⟩
    have := congrArg (MvPolynomial.eval fun _ => (0 : ℤ)) h0
    simp [V] at this
  · have h2 : bounded_height_number_field_structure 2 (V none + -V (some l)) :=
      (hB 1 1 (V none) (-V (some l))).2.2.2.2.2.1 (hV _) ((hB 1 1 (V (some l)) 0).2.2.2.2.1 (hV _))
    refine ⟨V none + -V (some l), fun h0 => ?_, bound_monotone_exponent _ h2, by simp [V]⟩
    have := congrArg (MvPolynomial.eval fun o : Option (Fin n) => o.elim (1 : ℤ) fun _ => 0) h0
    simp [V] at this

theorem exists_weighted_cover {n : ℕ} (X : transcendence_cone_data n) (s : ℕ) (hs : has_rational_expansion s X.τ) :
    ∃ (d : ℕ) (y : Fin (d + 2) → X.K) (T : Fin n → Fin (d + 2)), Function.Injective y ∧ y 0 = 0 ∧
      y 1 = 1 ∧ gen y = ⊤ ∧ y ∘ T = X.τ ∧ X.good_tuple_structure_truncated_gauge_approximation (2 * s + 2) y := by
  classical
  obtain ⟨_, hn, k, hk, w, hw, hgen⟩ := hs
  set A : Finset X.K :=
    (Finset.univ.image X.τ ∪ Finset.univ.image w).filter (fun x => x ≠ 0 ∧ x ≠ 1) with hA
  have height_zero_one_bound : ∀ l, X.τ l ≠ 0 ∧ X.τ l ≠ 1 := fun l => by
    have ht := X.basis.1.transcendental l
    exact ⟨fun h => ht (h ▸ isAlgebraic_zero), fun h => ht (h ▸ isAlgebraic_one)⟩
  have h_result_8 : ∀ l, X.τ l ∈ A := fun l => by
    simp only [hA, Finset.mem_filter, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
      true_and]
    exact ⟨Or.inl ⟨l, rfl⟩, height_zero_one_bound l⟩
  have h_result_12 : ∀ x ∈ A, x ≠ 0 ∧ x ≠ 1 := fun x hx => (Finset.mem_filter.1 hx).2
  let e : Fin A.card ≃ A := A.equivFin.symm
  let f : Fin A.card → X.K := fun j => (e j : X.K)
  let y : Fin (A.card + 2) → X.K :=
    Fin.cons (α := fun _ => X.K) 0 (Fin.cons (α := fun _ => X.K) 1 f)
  have h_nonzero_denom : ∀ j, y j.succ.succ = f j := fun j => by simp [y]
  refine ⟨A.card, y, fun l => (e.symm ⟨X.τ l, h_result_8 l⟩).succ.succ, ?_, by simp [y], ?_, ?_, ?_,
    ?_⟩
  · refine Fin.cons_injective_iff.2 ⟨?_, Fin.cons_injective_iff.2 ⟨?_, ?_⟩⟩
    · rintro ⟨i, hi⟩
      cases i using Fin.cases with
      | zero => simp at hi
      | succ j => exact (h_result_12 _ (e j).2).1 (by simpa [f] using hi)
    · rintro ⟨j, hj⟩
      exact (h_result_12 _ (e j).2).2 hj
    · exact Subtype.val_injective.comp e.injective
  · show Fin.cons (α := fun _ => X.K) 0 (Fin.cons (α := fun _ => X.K) 1 f) (Fin.succ 0) = 1
    simp
  · rw [eq_top_iff, ← hgen]
    refine IntermediateField.adjoin.mono _ _ _ ?_
    rintro _ ⟨l, rfl⟩
    by_cases h0 : w l = 0
    · exact ⟨0, by simp [y, h0]⟩
    by_cases h1 : w l = 1
    · exact ⟨Fin.succ 0, by simp [y, h1]⟩
    have h_w_ne_zero : w l ∈ A := by
      simp only [hA, Finset.mem_filter, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
        true_and]
      exact ⟨Or.inr ⟨l, rfl⟩, h0, h1⟩
    exact ⟨(e.symm ⟨w l, h_w_ne_zero⟩).succ.succ, by rw [h_nonzero_denom]; simp [f]⟩
  · funext l
    simp only [Function.comp_apply, h_nonzero_denom, f, Equiv.apply_symm_apply]
  · refine ⟨?_, fun i => ?_⟩
    · have h1 := Finset.card_filter_le (Finset.univ.image X.τ ∪ Finset.univ.image w)
        (fun x => x ≠ 0 ∧ x ≠ 1)
      have h2 := Finset.card_union_le (Finset.univ.image X.τ) (Finset.univ.image w)
      have h3 := Finset.card_image_le (s := (Finset.univ : Finset (Fin n))) (f := X.τ)
      have h4 := Finset.card_image_le (s := (Finset.univ : Finset (Fin k))) (f := w)
      simp only [Finset.card_univ, Fintype.card_fin] at h3 h4
      rw [← hA] at h1
      omega
    · cases i using Fin.cases with
      | zero => exact cone_composition_index_map X s _ (Or.inl (by simp [y]))
      | succ i =>
        cases i using Fin.cases with
        | zero => exact cone_composition_index_map X s _ (Or.inr (Or.inl (by simp [y])))
        | succ j =>
          rw [h_nonzero_denom]
          have hm := (Finset.mem_filter.1 (e j).2).1
          simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hm
          rcases hm with ⟨l, hl⟩ | ⟨l, hl⟩
          · exact cone_composition_index_map X s _ (Or.inr (Or.inr ⟨l, hl⟩))
          · show bounded_dependence_with_constant _ _ (e j : X.K)
            rw [← hl]
            exact evaluation_divisibility_monotone (hw l) (by omega)

end cone_point_representability

theorem cone_point_representability : cone_generating_tuple_property := fun _ X =>
  ⟨cone_point_representability.cone_section_exists X, fun s hs => cone_point_representability.exists_weighted_cover X s hs⟩

end bounded_height_framework.height_bound_conjectures_2.Cone
