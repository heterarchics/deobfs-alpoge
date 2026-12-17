import Proofs.complex_integral_bounds

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace bounded_height_framework.height_bound_conjectures_2.submodule_generation_predicate.zarin_density_algebraic_independence
open main_multivariable_approximation (lifting_data_valuation_ring_axioms squared_norm_sum_main_multivariable_approximation)

def zarin_property {E κ : Type} (Z : Set E) (A : E → κ → ℂ) : Prop :=
  ∀ P : MvPolynomial κ ℂ, (∀ z ∈ Z, MvPolynomial.eval (A z) P = 0) → P = 0

theorem zarin_property.comp {E κ κ' : Type} {Z : Set E} {A : E → κ → ℂ} (h : zarin_property Z A) {e : κ' → κ}
    (he : Function.Injective e) : zarin_property Z fun z => A z ∘ e := fun P hP =>
  MvPolynomial.rename_injective e he <| by
    rw [map_zero]
    exact h _ fun z hz => by rw [MvPolynomial.eval_rename]; exact hP z hz

private theorem algebraic_independence_equiv_zarin {E κ R : Type} [CommRing R] [Algebra ℂ R] {Z : Set E}
    {φ : Z → R →ₐ[ℂ] ℂ} (hφ : ∀ r, (∀ z, φ z r = 0) → r = 0) {y : κ → R} {A : E → κ → ℂ}
    (hA : ∀ (z : Z) j, φ z (y j) = A z j) : AlgebraicIndependent ℂ y ↔ zarin_property Z A := by
  have key : ∀ (z : Z) (P : MvPolynomial κ ℂ), φ z (MvPolynomial.aeval y P) = MvPolynomial.eval (A z) P := by
    intro z P
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval, funext (hA z), MvPolynomial.aeval_eq_eval]
  rw [algebraicIndependent_iff]
  exact ⟨fun h P hP => h P (hφ _ fun z => (key z P).trans (hP z z.2)),
    fun h P hP => h P fun z hz => by rw [← key ⟨z, hz⟩, hP, map_zero]⟩

private theorem bounded_zarin_from_adjoin_and_separation {ι R : Type} [Fintype ι] [CommRing R] [IsDomain R] [Algebra ℂ R]
    {Z : Set (ι → ℂ)} {φ : Z → R →ₐ[ℂ] ℂ} (hφ : ∀ r, (∀ z, φ z r = 0) → r = 0) {w : ι → R}
    (hw : Algebra.adjoin ℂ (range w) = ⊤) (hφw : ∀ (z : Z) i, φ z (w i) = z.1 i) :
    ∃ (k : ℕ) (A : (ι → ℂ) →ₗ[ℂ] Fin k → ℂ) (C : ℝ), zarin_property Z A ∧ (∀ z ∈ Z, ‖A z‖ ≤ 1 → ‖z‖ ≤ C) ∧
      ∀ (m : ℕ) (b : Fin m → ι), (zarin_property Z fun z => z ∘ b) → m ≤ k := by
  obtain ⟨k, v, frame_derivative_formula, hi, hint⟩ := algebraically_independent_integral_extension _ (w ∘ (Fintype.equivFin ι).symm)
  rw [(Fintype.equivFin ι).symm.surjective.range_comp] at frame_derivative_formula
  have hint' : ∀ i, IsIntegral (Algebra.adjoin ℂ (range v)) (w i) := fun i => by
    simpa using hint (Fintype.equivFin ι i)
  choose c hc using fun j => (Submodule.mem_span_range_iff_exists_fun ℂ).1 (frame_derivative_formula j)
  have hA : ∀ (z : Z) j, φ z (v j) = (Matrix.of c).mulVecLin z j := fun z j => by
    simp [← hc j, hφw, Matrix.mulVec, dotProduct]
  choose C hC using fun i => integral_element_bounded_by_complex_hom (hint' i)
  obtain ⟨B, hB⟩ := (finite_range C).bddAbove
  refine ⟨k, (Matrix.of c).mulVecLin, max B 0, (algebraic_independence_equiv_zarin hφ hA).1 hi, fun z hz h => ?_,
    fun m b hb => cardinality_bound_algebraic_independence_matrix_quadratic_forms hw hint' (y := w ∘ b)
      ((algebraic_independence_equiv_zarin hφ fun z j => hφw z (b j)).2 hb)⟩
  refine (pi_norm_le_iff_of_nonneg (le_max_right _ _)).2 fun i => ?_
  have := hC i (φ ⟨z, hz⟩) fun j => by rw [hA]; exact (norm_le_pi_norm _ j).trans h
  rw [hφw] at this
  exact this.trans ((hB (mem_range_self i)).trans (le_max_left _ _))

theorem zarin_bound_from_irreducibility_condition {ι : Type} [Fintype ι] {Z : Set (ι → ℂ)} (morphism_evaluation_at_points : Z.Nonempty)
    (hirr : ∀ P Q : MvPolynomial ι ℂ, (∀ z ∈ Z, MvPolynomial.eval z P * MvPolynomial.eval z Q = 0) →
      (∀ z ∈ Z, MvPolynomial.eval z P = 0) ∨ ∀ z ∈ Z, MvPolynomial.eval z Q = 0) :
    ∃ (k : ℕ) (A : (ι → ℂ) →ₗ[ℂ] Fin k → ℂ) (C : ℝ), zarin_property Z A ∧ (∀ z ∈ Z, ‖A z‖ ≤ 1 → ‖z‖ ≤ C) ∧
      ∀ (m : ℕ) (b : Fin m → ι), (zarin_property Z fun z => z ∘ b) → m ≤ k := by
  have hprime : (MvPolynomial.vanishingIdeal ℂ Z).IsPrime := by
    refine ⟨fun h => ?_, fun {P Q} h => ?_⟩
    · obtain ⟨z, hz⟩ := morphism_evaluation_at_points
      simpa using (Ideal.eq_top_iff_one _).1 h z hz
    · simpa only [MvPolynomial.mem_vanishingIdeal_iff, MvPolynomial.aeval_eq_eval] using
        hirr P Q fun z hz => by simpa using h z hz
  refine bounded_zarin_from_adjoin_and_separation (R := MvPolynomial ι ℂ ⧸ MvPolynomial.vanishingIdeal ℂ Z)
    (φ := fun z => Ideal.Quotient.liftₐ _ (MvPolynomial.aeval z.1) fun _ hP => hP z.1 z.2)
    (w := fun i => Ideal.Quotient.mkₐ ℂ _ (MvPolynomial.X i)) (fun r hr => ?_) ?_ fun z i => by simp
  · obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective r
    exact Ideal.Quotient.eq_zero_iff_mem.2 fun z hz => hr ⟨z, hz⟩
  · rw [← Function.comp_def, range_comp, ← AlgHom.map_adjoin, MvPolynomial.adjoin_range_X, Algebra.map_top,
      AlgHom.range_eq_top]
    exact Ideal.Quotient.mkₐ_surjective ℂ _

end bounded_height_framework.height_bound_conjectures_2.submodule_generation_predicate.zarin_density_algebraic_independence
