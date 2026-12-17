import Proofs.polynomial_substitution_slice

noncomputable section

open Set Filter Polynomial
open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main_3
open integral_covering_and_lifting discriminant_fiber_algebra
open main_multivariable_approximation (lifting_data_valuation_ring_axioms)

theorem implicit_function_construction_hahn_series_approximation (fl : discriminant_and_separability) (fn : analytic_characterization_of_fibers) {A : Subalgebra ℂ ℂ⸨X⸩} {γ k d : ℕ} {φ f : A}
    (hA : order_gap_property A γ) (hk : 0 < k) (hφ : leading_term_at_k k φ.1) (hf : leading_term_at_k (k + 1) f.1) (hn : IsIntegrallyClosed A)
    {B : Type} {U : structure_with_polynomial_data B 1} {u : B → integral_data k d} {T : structure_with_polynomial_data (B × ℂ × ℂ) 2} {x : B} (hx : x ∈ U.Ω)
    (hu : denominator_2 (u x).1 φ f = 0) (hp : ∀ z, T.p z = ![U.p z.1 0, z.2.1])
    (sym_implies : T.Ω = {z | z.1 ∈ U.Ω ∧ MvPolynomial.eval (T.p z) T.Δ ≠ 0 ∧ ((u z.1).F z.2.1).IsRoot z.2.2})
    (hs : ∀ z ∈ T.Ω, ((u z.1).F z.2.1).Separable) : ∃ w : B × ℂ × ℂ → A →ₐ[ℂ] ℂ,
      (∀ z ∈ (fiber_construction_hahn_series_approximation U T Prod.fst x).Ω, w z φ = z.2.1 ∧ w z f = z.2.2) ∧
      ∀ t, MvPolynomial.eval t (fiber_construction_hahn_series_approximation U T Prod.fst x).Δ ≠ 0 →
        BijOn w ((fiber_construction_hahn_series_approximation U T Prod.fst x).fiber_of_p t) (adjoin_element_of_sequence φ (t 0)) := by
  obtain ⟨-, v, -, -, frame_derivative_formula, -⟩ := fn A γ k d φ f (u x) hA hk hφ hf hu hn
  have hF := ((fl A γ k φ f hA hk hφ hf).2.2.2 d (u x) hu).2
  have hw : ∀ z ∈ (fiber_construction_hahn_series_approximation U T Prod.fst x).Ω, v z.2 φ = z.2.1 ∧ v z.2 f = z.2.2 := by
    rintro z ⟨hz, rfl⟩
    exact frame_derivative_formula z.2 ⟨mem_univ _, hs z hz, (sym_implies.subset hz).2.2⟩
  have last_component_3 : ∀ t z, z ∈ (fiber_construction_hahn_series_approximation U T Prod.fst x).fiber_of_p t ↔ z ∈ (fiber_construction_hahn_series_approximation U T Prod.fst x).Ω ∧ z.2.1 = t 0 := fun t z => by
    simp [structure_with_polynomial_data.fiber_of_p, fiber_construction_hahn_series_approximation, hp, funext_iff, Fin.forall_fin_one]
  refine ⟨fun z => v z.2, hw, fun t ht => ⟨fun z hz => ?_, fun z hz z' hz' h => ?_, fun w hw' => ?_⟩⟩
  · exact (hw z hz.1).1.trans ((last_component_3 t z).1 hz).2
  · refine Prod.ext (hz.1.2.trans hz'.1.2.symm) (Prod.ext ?_ ?_)
    · rw [((last_component_3 t z).1 hz).2, ((last_component_3 t z').1 hz').2]
    · rw [← (hw z hz.1).2, ← (hw z' hz'.1).2]
      exact congrArg (· f) h
  · have hmem : ∀ y, ((u x).F (t 0)).IsRoot y → (x, t 0, y) ∈ T.Ω := fun y hy =>
      sym_implies.superset ⟨hx, by rwa [hp, ← eval_delta_of_substitution U T Prod.fst], hy⟩
    obtain ⟨y, hy⟩ := IsAlgClosed.exists_root ((u x).F (t 0))
      (natDegree_pos_iff_degree_pos.1 (hk.trans_eq (hF (t 0)).2.1.symm)).ne'
    have hb := (hF (t 0)).2.2 (hs (x, t 0, y) (hmem y hy))
    have hz : (x, t 0, w f) ∈ (fiber_construction_hahn_series_approximation U T Prod.fst x).Ω :=
      ⟨hmem _ (by simpa using (mem_rootSet.1 (hb.mapsTo hw')).2), rfl⟩
    exact ⟨_, (last_component_3 t _).2 ⟨hz, rfl⟩, hb.injOn (hw _ hz).1 hw' (hw _ hz).2⟩

end bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main_3
