import Proofs.valuation_axiom_hierarchy

noncomputable section
namespace bounded_height_framework.filter_structure_shift_lift_convexity.transcendental_approximation
open valuation_derivation_degree.V IsLocalRing

variable {K L : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field L] [Algebra K L] [transcendence_cone_data K L]
  {W : ValuationSubring K}

theorem valuation_ring_characterization_transcendental_approximation (h : has_contract_property) (hW : ∀ q : ℚ, (q : K) ∈ W) (b : tower_solution L W) :
    weighted_homogeneous_support_condition W b.ring ∧ ∀ x, ¬ row_op_closed_property K b.ring x ∧ (x ∈ b.ring ↔ x ∈ b.1.V ∧ b.2.1 (b.1.subgroup_map x) ≤ 1) ∧
      (b.ring.valuation x < 1 ↔ x ∈ b.1.V ∧ b.2.1 (b.1.subgroup_map x) < 1) :=
  (h.basic K L W hW).2.2.2.1 b

theorem product_space_construction (h : has_contract_property) (hW : ∀ q : ℚ, (q : K) ∈ W) {f : L} (hf : Transcendental K f)
    (c : tangent_data W f) {x₀ x₁ : L} (h₀ : x₀ ∈ bounded_element_submodule c.D) (h₁ : x₁ ∈ bounded_element_submodule c.D) (m₀ : ∀ V ∈ relevant_valuations_set W f, x₀ ∈ V.V)
    (m₁ : ∀ V ∈ relevant_valuations_set W f, x₁ ∈ V.V) (conclusion_from_hypotheses_matrix_norm_approximation : ∀ b : tower_solution L W, b.1 ∈ relevant_valuations_set W f →
      b.2.1 (b.1.subgroup_map x₀) = WithZero.exp (c.E b.1 b.2) ∨ b.2.1 (b.1.subgroup_map x₁) = WithZero.exp (c.E b.1 b.2))
    (U : ValuationSubring L) (hU : weighted_homogeneous_support_condition W U) (hm : ¬ row_op_closed_property K U f) :
    x₀ / c.t (center_subring W f U) ∈ center_subring W f U ∧ x₁ / c.t (center_subring W f U) ∈ center_subring W f U ∧
      ((x₀ / c.t (center_subring W f U))⁻¹ ∈ center_subring W f U ∨ (x₁ / c.t (center_subring W f U))⁻¹ ∈ center_subring W f U) := by
  obtain ⟨-, s2⟩ := (h.sections K L W hW f hf).1 c
  refine ⟨(s2 x₀ h₀ m₀).1 U hU hm, (s2 x₁ h₁ m₁).1 U hU hm, ?_⟩
  obtain ⟨b, hb1, hb⟩ := (h.efficient_chart_covering K L W hW f hf U hU hm).1
  rw [← hb]
  obtain ⟨h_sq_eq, hB⟩ := valuation_ring_characterization_transcendental_approximation h hW b
  have key : ∀ x, x ∈ bounded_element_submodule c.D → (∀ V ∈ relevant_valuations_set W f, x ∈ V.V) →
      b.2.1 (b.1.subgroup_map x) = WithZero.exp (c.E b.1 b.2) → (x / c.t (b.center_subring f))⁻¹ ∈ b.center_subring f := by
    intro x hx interleave_sequences_transcendental_element_existence ex
    have mem : x / c.t (b.center_subring f) ∈ b.center_subring f := by rw [hb]; exact (s2 x hx interleave_sequences_transcendental_element_existence).1 U hU hm
    obtain ⟨-, -, matrix_divisibility_implies_subspace_preservation, four_element_fin_vector, -⟩ := (h.valuation_subring_set K L W hW f hf) b.ring h_sq_eq
    refine four_element_fin_vector _ mem ?_
    have hu := c.unit b hb1
    have chart_det_nonzero : b.1.subgroup_map (c.t (b.center_subring f)) ≠ 0 := b.1.valuation_eq_one_iff_unit_map_nonzero.2 hu
    have witt_vector_iterated_verschiebung : b.2.1 (b.1.subgroup_map (c.t (b.center_subring f))) = WithZero.exp (c.E b.1 b.2) := by
      rw [b.2.v_factors_through_W chart_det_nonzero, c.closed b hb1]
    have r : b.1.subgroup_map (x / c.t (b.center_subring f)) = b.1.subgroup_map x / b.1.subgroup_map (c.t (b.center_subring f)) := b.1.red_div (interleave_sequences_transcendental_element_existence _ hb1) hu
    have v1 : b.2.1 (b.1.subgroup_map (x / c.t (b.center_subring f))) = 1 := by
      rw [r, map_div₀, ex, witt_vector_iterated_verschiebung, div_self WithZero.exp_ne_zero]
    have matrix_norm_lt_iff_entries_lt : ¬ b.ring.valuation (x / c.t (b.center_subring f)) < 1 := fun l => by
      have := ((hB _).2.2.1 l).2
      rw [v1] at this
      exact lt_irrefl _ this
    exact le_antisymm ((b.ring.valuation_le_one_iff _).2 (matrix_divisibility_implies_subspace_preservation mem)) (not_lt.1 matrix_norm_lt_iff_entries_lt)
  rcases conclusion_from_hypotheses_matrix_norm_approximation b hb1 with e | e
  · exact .inl (key x₀ h₀ m₀ e)
  · exact .inr (key x₁ h₁ m₁ e)

theorem valuation_subring_equality (h : has_contract_property) (hW : ∀ q : ℚ, (q : K) ∈ W) {f f' : L} (hf : Transcendental K f)
    (hf' : Transcendental K f') (hl : ∀ U, weighted_homogeneous_support_condition W U → ¬ row_op_closed_property K U f → f' ∈ center_subring W f U ∨ f'⁻¹ ∈ center_subring W f U)
    (frame_derivative_formula : ∀ V ∈ relevant_valuations_set W f, row_op_closed_property K V.V f') : relevant_valuations_set W f' = relevant_valuations_set W f := by
  ext V
  refine ⟨fun hV => ?_, frame_derivative_formula V⟩
  by_contra hn
  have main_classification_result := ((h.valuation_subring_set K L W hW f hf) V.V V.above).2.2.2.2.2.2.1 hn
  have nm : ∀ x ∈ center_subring W f V.V, ¬ row_op_closed_property K V.V x := fun x hx h_deriv_on_ratfunc => by
    obtain ⟨a, -, ha⟩ := main_classification_result x hx
    exact not_le.2 ha (h_deriv_on_ratfunc.2 a)
  rcases hl V.V V.above hn with e | e
  · exact nm _ e hV
  · have := (h.closure K L W hW f' hf').2.2.1
    exact nm _ e (show V ∈ relevant_valuations_set W f'⁻¹ by rw [this]; exact hV)

theorem valuation_subring_transfer_transcendental_approximation (h : has_contract_property) (hW : ∀ q : ℚ, (q : K) ∈ W) {f f' : L} (hf : Transcendental K f)
    (hf' : Transcendental K f') (hl : ∀ U, weighted_homogeneous_support_condition W U → ¬ row_op_closed_property K U f → f' ∈ center_subring W f U ∨ f'⁻¹ ∈ center_subring W f U)
    {U U' : ValuationSubring L} (hU : weighted_homogeneous_support_condition W U) (hm : ¬ row_op_closed_property K U f) (hU' : weighted_homogeneous_support_condition W U')
    (e : center_subring W f U = center_subring W f U') : center_subring W f' U = center_subring W f' U' :=
  (((h.valuation_subring_set K L W hW f hf) U hU).2.2.2.2.2.2.2.2 f' hf' (hl U hU hm)).2 U' hU' e

def transfer (h : has_contract_property) (hW : ∀ q : ℚ, (q : K) ∈ W) {f f' : L} {m : ℕ} {Q : Fin m → place_type_measure_minkowski_constructions K L}
    (ν : counting_bound_axioms W f Q) (hf' : Transcendental K f') (hc : relevant_valuations_set W f' = relevant_valuations_set W f)
    (hl : ∀ U, weighted_homogeneous_support_condition W U → ¬ row_op_closed_property K U f → f' ∈ center_subring W f U ∨ f'⁻¹ ∈ center_subring W f U) : counting_bound_axioms W f' Q where
  N := ν.N
  log_val_sum_bound := ν.log_val_sum_bound
  tr := hf'
  on b hb := hc ▸ ν.on b hb
  log_sum_in_factorization j := hc ▸ ν.log_sum_in_factorization j
  pair b hb := by
    obtain ⟨b', hb', ne, e⟩ := ν.pair b hb
    exact ⟨b', hb', ne, valuation_subring_transfer_transcendental_approximation h hW ν.tr hf' hl (valuation_ring_characterization_transcendental_approximation h hW b').1 ((valuation_ring_characterization_transcendental_approximation h hW b').2 f).1
      (valuation_ring_characterization_transcendental_approximation h hW b).1 e⟩
  off := ν.off
  inj := ν.inj
  centre j := valuation_subring_transfer_transcendental_approximation h hW ν.tr hf' hl (valuation_ring_characterization_transcendental_approximation h hW _).1 ((valuation_ring_characterization_transcendental_approximation h hW _).2 f).1
    ((h.basic K L W hW).2.2.2.2 (Q j)).1 (ν.centre j)
  count := by rw [hc]; exact ν.count

end bounded_height_framework.filter_structure_shift_lift_convexity.transcendental_approximation
