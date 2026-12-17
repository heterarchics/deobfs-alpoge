import Proofs.laurent_pole_approximation

noncomputable section

open Set

namespace bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main_3
open main_multivariable_approximation (lifting_data_valuation_ring_axioms)

variable {B Y : Type}

theorem eval_delta_of_substitution (C : structure_with_polynomial_data B 1) (T : structure_with_polynomial_data Y 2) (q : Y → B) (x : B) (t : lifting_data_valuation_ring_axioms 1) :
    MvPolynomial.eval t (fiber_construction_hahn_series_approximation C T q x).Δ = MvPolynomial.eval ![C.p x 0, t 0] T.Δ := by
  rw [fiber_construction_hahn_series_approximation, MvPolynomial.aeval_def, MvPolynomial.eval_eval₂]
  have : (MvPolynomial.eval t).comp (algebraMap ℂ (MvPolynomial (Fin 1) ℂ)) = RingHom.id ℂ := by ext; simp
  rw [this, MvPolynomial.eval₂_id]
  congr 2
  funext i
  fin_cases i <;> simp

theorem delta_slice_equals_substitution_delta (C : structure_with_polynomial_data B 1) (T : structure_with_polynomial_data Y 2) (q : Y → B) (x : B) :
    (T.slice (Pi.single 0 (C.p x 0))).Δ = (fiber_construction_hahn_series_approximation C T q x).Δ := by
  simp only [structure_with_polynomial_data.slice, fiber_construction_hahn_series_approximation]
  congr 2
  funext i
  fin_cases i <;> simp

theorem polynomial_part_slice_equals_substitution (C : structure_with_polynomial_data B 1) (T : structure_with_polynomial_data Y 2) (q : Y → B) (x : B) (a : lifting_data_valuation_ring_axioms 2) :
    (T.slice a).p = (fiber_construction_hahn_series_approximation C T q x).p := by
  funext y i
  fin_cases i
  rfl

variable [TopologicalSpace B] [TopologicalSpace Y] {C : structure_with_polynomial_data B 1} {T : structure_with_polynomial_data Y 2} {q : Y → B} {x : B} {f : Y → ℂ}

theorem valid_fibration_data.omega_subset_of_slice_omega (h : valid_fibration_data C T q) (x : B) :
    (fiber_construction_hahn_series_approximation C T q x).Ω ⊆ (T.slice (Pi.single 0 (C.p x 0))).Ω := by
  rintro y ⟨hy, rfl⟩
  exact ⟨hy, by simp [(h.2.2.2.1 y hy).2]⟩

theorem valid_fibration_data.property_transfer_from_slice_to_substitution (h : valid_fibration_data C T q) (hf : (T.slice (Pi.single 0 (C.p x 0))).monodromy_around_circle f) :
    (fiber_construction_hahn_series_approximation C T q x).monodromy_around_circle f := fun O σ hσ =>
  hf O σ ⟨hσ.1, hσ.2.1, fun ξ hξ => ⟨h.omega_subset_of_slice_omega x (hσ.2.2 ξ hξ).1,
    by rw [polynomial_part_slice_equals_substitution C T q x]; exact (hσ.2.2 ξ hξ).2⟩⟩

theorem valid_fibration_data.property_preserved_under_substitution_hahn_series_approximation_2 (l : covering_slice_properties) (h : valid_fibration_data C T q) (hx : x ∈ C.Ω) (hf : T.monodromy_around_circle f) :
    (fiber_construction_hahn_series_approximation C T q x).monodromy_around_circle f :=
  h.property_transfer_from_slice_to_substitution (((l 1 Y T h.2.1).2 _ (by rw [delta_slice_equals_substitution_delta C T q x]; exact h.2.2.2.2 x hx)).2.2.1 f hf)

theorem valid_fibration_data.property_preserved_under_substitution_hahn_series_approximation_3 (l : covering_slice_properties) (h : valid_fibration_data C T q) (hx : x ∈ C.Ω) (hf : T.polynomial_growth_holomorphic f) :
    (fiber_construction_hahn_series_approximation C T q x).polynomial_growth_holomorphic f := by
  obtain ⟨h1, a, c, hc⟩ :=
    ((l 1 Y T h.2.1).2 _ (by rw [delta_slice_equals_substitution_delta C T q x]; exact h.2.2.2.2 x hx)).2.2.2.1 f hf
  rw [delta_slice_equals_substitution_delta C T q x, polynomial_part_slice_equals_substitution C T q x] at hc
  exact ⟨h.property_transfer_from_slice_to_substitution h1, a, c, fun y hy => hc y (h.omega_subset_of_slice_omega x hy)⟩

end bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main_3
