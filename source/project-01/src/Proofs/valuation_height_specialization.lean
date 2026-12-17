import Proofs.valuation_dichotomy_height
import Proofs.homogeneous_poly_approximation

open MvPolynomial bounded_height_framework_2 bounded_height_framework_2.V.extended_scheme_height_properties bounded_height_framework_2.main_multivariable_approximation

namespace derivation_frame_existence

theorem place_wise_height_bound.ef (m_theorem : is_regular_at_valuation_homogeneous_polynomials_3) {K : Type} [Field K] [CharZero K] {p m : ℕ} {τ : Fin p → K} {f : K} {Y : cone_data_transcendence_cone_existence ℚ K} {Δ : schneider_transcendence_height.delta_structure Y} {j : Fin Δ.count}
    {U : ValuationSubring K → Prop} (kronecker_delta_index : Δ.weight j = 0) (alt : ∀ O, Over ℚ O → U O ∨ ∃ w, Δ.good_polynomial_structure_valuation_extension_main_theorems O j w ∧ O.valuation w < 1) (p0 : 0 < p)
    (ind : AlgebraicIndependent ℚ τ) (pair_zero_eq_eq : f ≠ 0) (fr : ∀ O, Over ℚ O → ∃ ρ, Frame ℚ O {z | U O → O.valuation z = 1} τ ρ ∧ ∀ i, f * one_2 τ i * ρ ^ m ∈ O) :
    Δ.delta_solution_property m τ fun i => f * one_2 τ i := by
  refine ⟨p0, (m_theorem ℚ K p m τ f).1 ind pair_zero_eq_eq, fun i O o => ?_⟩
  obtain ⟨ρ, a, b⟩ := fr O o
  obtain ⟨t, c, z, c1, term_one_x, e⟩ := (m_theorem ℚ K p m τ (f * one_2 τ i)).2 O _ ρ o a (b i)
  have l : ∀ a, O.valuation (c a) ^ Δ.level ≤ 1 := fun a => pow_le_one' ((O.valuation_le_one_iff _).2 (c1 a)) _
  rcases alt O o with g | g
  · exact ⟨t, c, z, fun _ _ _ => none, fun a e i => (term_one_x a e i).2 g, fun a => (l a).trans_eq (by simp), e⟩
  · exact ⟨t, c, z, fun _ _ _ => some j, fun _ _ _ => Or.inr ⟨kronecker_delta_index, g⟩, fun a => (l a).trans_eq (by simp [kronecker_delta_index]), e⟩

theorem height_bound_algebraic_independent_specialization_derivation_frame_existence_2 : schneider_transcendence_height.main_height_inequality_schneider_transcendence_height_3 → is_regular_at_valuation_homogeneous_polynomials_3 → auxiliary_height_bound_property_derivation_frame_existence → height_bound_algebraic_independent_specialization_derivation_frame_existence_3 := by
  intro paired_weight_bracket_h_e_op_o m_theorem open_ball K ι _ _ _ s p m x ψ τ f det_nonzero_adjoin combined_map_first_component ind pair_zero_eq_eq fr
  rcases p.eq_zero_or_pos with rfl | p0
  · exact ⟨1, fun a => a.elim0, by simp, fun a => a.elim0, fun _ => ⟨0, fun _ _ _ _ _ _ _ _ _ _ a => a.elim0⟩⟩
  obtain ⟨Y, Δ, j, π, pi_ne_zero_3, hπ, kronecker_delta_index, alt, -, option_condition⟩ := open_ball K ι s x ψ det_nonzero_adjoin combined_map_first_component
  obtain ⟨e, q, c, c0, hq⟩ := place_wise_height_bound.triple_from_pair Y.x_zero Y.adjoin_eq_top_2 fun i => f * one_2 τ i
  obtain ⟨G, g, -, g_at_base, h⟩ := paired_weight_bracket_h_e_op_o ℚ K Y Δ p m e τ _ q c (place_wise_height_bound.ef m_theorem kronecker_delta_index alt p0 ind pair_zero_eq_eq fr) hq 1 one_pos
  obtain ⟨u, w, u0, hw, t⟩ := place_wise_height_bound.pull pi_ne_zero_3 hπ c0 pair_zero_eq_eq (fun i => (hq i).2) g_at_base
  refine ⟨u, w, u0, hw, fun r => ?_⟩
  obtain ⟨C, h⟩ := h r
  refine ⟨2 * m * r + |C|, fun F _ _ y N hr theta_nonvanishing_bound on n good a => ?_⟩
  obtain ⟨t1, t2, bound_on_bind_one_pow_height_bound_parameters, -, height_decrease_and_nor_bound_conclusion⟩ := t F y _ rfl on n
  have b := option_condition F y N theta_nonvanishing_bound on good
  rw [hr] at b
  rw [height_decrease_and_nor_bound_conclusion]
  exact place_wise_height_bound.bound (h F hr _ ⟨t1, fun P _ _ => t2 P⟩ bound_on_bind_one_pow_height_bound_parameters) b a

end derivation_frame_existence
