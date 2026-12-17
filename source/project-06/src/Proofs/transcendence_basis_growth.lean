module
public import Proofs.growth_function_iterates
public import Proofs.transcendence_degree_height_2
public import Proofs.bounded_dependence_growth

@[expose] public section

noncomputable section
namespace bounded_height_framework.transcendence_degree_height_bounds
open MvPolynomial bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.height_bound_counting_lift.error_bound_with_log_factor

namespace bounded_dependence_growth

theorem pair_gives_transcendence_basis {K : Type} [Field K] [CharZero K] {n : ℕ} {z z' : Fin n → K} (hz : IsTranscendenceBasis ℚ z)
    (hz' : AlgebraicIndependent ℚ z') : IsTranscendenceBasis ℚ z' :=
  hz'.isTranscendenceBasis_of_trdeg_le_of_finite hz.cardinalMk_eq_trdeg.symm.le

theorem growth_under_G {a : ℕ} {G : ℕ → ℕ} (hG : admissible_growth a G) {K : Type} [Field K] [CharZero K] {n : ℕ}
    {z y : Fin n → K} (hz : IsTranscendenceBasis ℚ z) (hn : n ≤ a) (hy : IsTranscendenceBasis ℚ y) {g : ℕ}
    (hyg : ∀ l, bounded_dependence_with_constant g z (y l)) {x : K} (hx : bounded_dependence_with_constant g z x) : bounded_dependence_with_constant (G g) y x := by
  haveI := hy.isAlgebraic
  exact (hG.field K n z hz hn).base g (Fin n) y x hy.1 hyg hx (Algebra.IsAlgebraic.isAlgebraic x)

end bounded_dependence_growth

theorem degree_transfer_shifted_sequence_result : bounded_dependence_growth := by
  intro a G G' matrix_reduction g K _ _ n z z' h_deformation hz' hdet_eq
  have hG : admissible_growth a G := matrix_reduction.1
  obtain ⟨hz, hn, s, hs, w, hw, hgen⟩ := h_deformation
  have hb : IsTranscendenceBasis ℚ z' := bounded_dependence_growth.pair_gives_transcendence_basis hz hz'
  have hb' : IsTranscendenceBasis ℚ z := hz
  have fwd : ∀ h, g ≤ h → ∀ x, bounded_dependence_with_constant h z x → bounded_dependence_with_constant (G h) z' x := fun h hgh x hx =>
    bounded_dependence_growth.growth_under_G hG hz hn hb (fun l => property_monotone_degree_transcendence_basis_existence_3_3 hgh (hdet_eq l)) hx
  have z_decomposition : ∀ l, bounded_dependence_with_constant (G (g + 1)) z' (z l) := fun l =>
    fwd (g + 1) (by omega) (z l) (property_monotone_degree_transcendence_basis_existence_3_3 (by omega) (height_bound_valuation_framework.bounded_dependence_growth.singleton_element z l))
  have one : ∀ h, G h ≤ G' h := fun h => show G^[1] h ≤ G' h from matrix_reduction.le (by norm_num) le_rfl
  refine ⟨⟨hb, hn, s, hs, w, fun l => property_monotone_degree_transcendence_basis_existence_3_3 (one g) (fwd g le_rfl (w l) (hw l)), hgen⟩,
    fun h hh x => ⟨fun hx => property_monotone_degree_transcendence_basis_existence_3_3 (one h) (fwd h hh x hx), fun hx => ?_⟩⟩
  have norm_le_one_2 : h + 1 ≤ G (h + 1) := hG.iterate_growth_lower_bound_field_lifting_and_implicit_function 1 (h + 1)
  have h_rk_apply : bounded_dependence_with_constant (G (G (h + 1))) z x :=
    bounded_dependence_growth.growth_under_G hG hb hn hb' (g := G (h + 1))
      (fun l => property_monotone_degree_transcendence_basis_existence_3_3 (hG.mono (by omega)) (z_decomposition l)) (property_monotone_degree_transcendence_basis_existence_3_3 (by omega) hx)
  have bound_monotone_exponent : h + 1 ≤ G h := by have := hG.c_plus_8_le_C h; omega
  exact property_monotone_degree_transcendence_basis_existence_3_3 ((hG.mono (hG.mono bound_monotone_exponent)).trans (show G^[3] h ≤ G' h from matrix_reduction.le (by norm_num) le_rfl))
    h_rk_apply

end bounded_height_framework.transcendence_degree_height_bounds
