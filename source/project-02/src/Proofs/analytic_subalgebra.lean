import Proofs.hahn_series_approximation
import Proofs.hahn_series_homomorphism

noncomputable section

open Set Filter Polynomial
open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main_3
open integral_covering_and_lifting discriminant_fiber_algebra
open main_multivariable_approximation (lifting_data_valuation_ring_axioms)

variable {B Y : Type} [TopologicalSpace Y] {n : ℕ}

def analytic_subalgebra_on_open_set (l : covering_algebraic_closure_properties) {U : structure_with_polynomial_data Y n} (hU : U.valid_branch_chart) : Subalgebra ℂ (Y → ℂ) where
  carrier := {f | U.polynomial_growth_holomorphic f}
  mul_mem' hf hg := ((l n Y U hU).2.1 _ _ hf hg).2
  add_mem' hf hg := ((l n Y U hU).2.1 _ _ hf hg).1
  algebraMap_mem' c := (l n Y U hU).2.2.1 _ _ ((l n Y U hU).1 (MvPolynomial.C c)) fun _ _ => MvPolynomial.eval_C c

theorem polynomial_eval_preserves_analyticity {T : structure_with_polynomial_data Y n} {S : Subalgebra ℂ (B → ℂ)} {q : Y → B} {t : Y → ℂ}
    (hS : ∀ f ∈ S, T.monodromy_around_circle fun z => f (q z)) (ht : T.monodromy_around_circle t) (Q : S[X]) :
    T.monodromy_around_circle fun z => Q.eval₂ (ring_hom_from_pq S (q z)) (t z) := fun O σ hσ => by
  simp only [eval₂_eq_sum_range, Function.comp_def]
  exact DifferentiableOn.fun_sum fun i _ => (hS _ (Q.coeff i).2 O σ hσ).mul ((ht O σ hσ).pow i)

theorem implication_chain_o_hahn_series_approximation : prop_implication_chain_o_hahn_series_approximation := by
  intro l e teichmuller_rep_eval du power_2 fb int_to_zmod_reduction g B _ U C G hg hU hC hc
  have hk : 0 < 2 * g := by omega
  obtain ⟨u, E, Q, N, hu, H⟩ := eigenform_decomposition_span e teichmuller_rep_eval du hg (analytic_subalgebra_on_open_set l.weakly_differentiable_of_norm_bounded hU)
    (fun x => ⟨(hC x).1, (hC x).2.1, (hC x).2.2.1⟩) hc
  choose φ f a D intertwining_structured_decomposition_partition_3 ha hE H using H
  have hsum : ∀ x t, ∑ i : Fin (E.natDegree + 1), (E.coeff i).1 x * t ^ (i : ℕ) = E.eval₂ (ring_hom_from_pq _ x) t := fun x t => by
    rw [eval₂_eq_sum_range, Finset.sum_range]
    rfl
  obtain ⟨T, hT, hp, hY, hB, kernel_nonzero, sym_implies⟩ := int_to_zmod_reduction _ _ E.natDegree B U u (fun i => (E.coeff i).1) hk hU hu
    (fun i => (E.coeff i).2) fun x _ => ⟨by
      obtain ⟨t, ht⟩ := hE x
      obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hsum x t ▸ ht)
      exact ⟨i, left_ne_zero_of_mul hi⟩, fun t ht => (H x t (hsum x t ▸ ht)).1⟩
  replace H := fun (z : B × ℂ × ℂ) (hz : z ∈ T.Ω) => H z.1 z.2.1 (hsum z.1 z.2.1 ▸ kernel_nonzero z hz)
  have ht : T.monodromy_around_circle fun z => z.2.1 := by simpa [hp] using ((l.weakly_differentiable_of_norm_bounded 2 _ T hT.2.1).1 (MvPolynomial.X 1)).1
  have hQ := polynomial_eval_preserves_analyticity (S := analytic_subalgebra_on_open_set l.weakly_differentiable_of_norm_bounded hU) (fun f hf => hB f hf.1) ht
  let h (i : Fin g) (z : B × ℂ × ℂ) : ℂ :=
    (∑ j, (N i j).eval₂ (ring_hom_from_pq _ z.1) z.2.1 * z.2.2 ^ (j : ℕ)) / (Q i).eval₂ (ring_hom_from_pq _ z.1) z.2.1
  have hh : ∀ i, T.monodromy_around_circle (h i) := fun i O σ hσ =>
    (DifferentiableOn.fun_sum fun j _ => (hQ (N i j) O σ hσ).mul ((hY.1 O σ hσ).pow j)).mul
      ((hQ (Q i) O σ hσ).inv fun ξ hξ => ((H _ (hσ.2.2 ξ hξ).1).2 i).1)
  refine ⟨T, h, hT, hh, fun x hx M hM => ?_⟩
  have hF := ((power_2 0 B _ U T Prod.fst hT).2.2 x hx).1
  obtain ⟨w, hw, hbij⟩ := implicit_function_construction_hahn_series_approximation e.disc_and_sep e.section_space_on_open (e.subalgebra_genus_properties_2.1 g _ (hC x).1) hk (intertwining_structured_decomposition_partition_3 x).1
    (intertwining_structured_decomposition_partition_3 x).2.1 (hC x).2.2.2 hx (intertwining_structured_decomposition_partition_3 x).2.2.1 hp sym_implies fun z hz => (H z hz).1
  refine fb g _ (C x) (φ x) (f x) (a x) (D x) M _ _ w h (hC x).1 (hC x).2.2.2 hk (intertwining_structured_decomposition_partition_3 x).1 (intertwining_structured_decomposition_partition_3 x).2.1 (ha x) hM hF hbij
    ((l.weakly_differentiable_of_norm_bounded 1 _ _ hF).2.2.1 _ _ (hT.property_preserved_under_substitution_hahn_series_approximation_3 l.slice hx hY) fun z hz => (hw z hz).2.symm)
    fun i => ⟨hT.property_preserved_under_substitution_hahn_series_approximation_2 l.slice hx (hh i), fun z hz => ?_⟩
  obtain rfl : z.1 = x := hz.2
  have hz' : (fiber_construction_hahn_series_approximation U T Prod.fst z.1).p z 0 = z.2.1 := by simp [fiber_construction_hahn_series_approximation, hp]
  rw [hz', ← ((H z hz.1).2 i).2 (w z) (hw z hz).1, (hw z hz).2]

end bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main_3
