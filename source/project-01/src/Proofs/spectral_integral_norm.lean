import Proofs.local_analytic_factorization
set_option autoImplicit false

noncomputable section
open MvPolynomial Topology MeasureTheory UniformSpace
open Filter hiding map
open Matrix hiding vec
open scoped ContDiff ComplexOrder InnerProductSpace
open derivation_frame_existence derivation_frame_existence.spectral_sl2_analytic
namespace ideal_saturation_main_theorems.spectral_sl2_analytic
theorem implication_of_properties : full_hypothesis_bundle_spectral_sl2_analytic → integral_norm_identity := by
  intro o σ J J' _ _ D hD p U G G' P hc y hy
  obtain ⟨-, h1, h2⟩ := hD (G' y) (o.zeta_theta_valuation_subring _ _ _ _ 0 0 J' U G' hc.top y hy)
  have t := (h2 (G y) (P y) (hc.patch y hy)).1.1
  obtain ⟨b, -, ι, fr, -, h⟩ := h1 _ rfl
  obtain ⟨-, one_le_two_pow_nat, -, K_Co_le, n0_pow3_le_no⟩ := o.complex_real_smoothness_bridge _ _ D.𝒢 _ (D.K (G' y)) _ t
  obtain ⟨-, -, -, -, -, -, -, chart_existence, -, -, card_bound_2⟩ := o.polynomial_structure_invariance _ _ ((o.ideal_witness_finite_set_property _ _ D.𝒢 _).2 (D.K (G' y))).1 _ b fr
  refine ⟨(o.chart_integral_determinant_bounds _ _ D.𝒢 _ (D.K (G' y)) _ t).1, ?_⟩
  rw [iterate_system, h (P y) 0 _ (fun i => i.elim0) fun i => i.elim0, LinearIsometry.norm_map, ← n0_pow3_le_no, ← Completion.norm_coe ((D.K (G' y)).top _),
    ← (chart_existence _).2.1 (card_bound_2 _ one_le_two_pow_nat K_Co_le), cone_data_transcendence_cone_existence.mk_word, List.ofFn_zero, List.map_nil, List.prod_nil, one_mulVec]
  exact EuclideanSpace.norm_sq_eq _

end ideal_saturation_main_theorems.spectral_sl2_analytic
