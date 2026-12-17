import Proofs.stalk_function_field_algebra

noncomputable section
namespace bounded_height_framework.filter_structure_shift_lift_convexity
open valuation_derivation_degree.V Polynomial smooth_proper_integral_curve CategoryTheory AlgebraicGeometry KaehlerDifferential derivation_quasi_equality_stalk

theorem main_implication_valuation_ring_axioms_4 (h : something_with_final_condition) : differential_form_with_local_trivialization := by
  intro K L _ _ _ _ _ _ m Q d k A S _ pos
  let w : reduction_problem_data K L m → L := fun c => d c.φ / c.val (derivative c.G)
  have good : ∀ j ∈ A.J, ∀ b, ∀ c ∈ (A.Δ j).torsor_construction b, c.good_function_structure_probabilistic_independence_bounds (witt_bilinear_form A.ρ j) Q ∧ d c.φ ≠ 0 ∧ w c ≠ 0 ∧
      ∀ y, c.ring (witt_bilinear_form A.ρ j) ≤ S.X.computable_with_exp_bound y → quasi_equality_of_subrings (c.ring (witt_bilinear_form A.ρ j)) (S.X.computable_with_exp_bound y) := fun j hj b c hc => by
    obtain ⟨e, g, -, i, u⟩ := (A.good j hj).local_deriv_bound b c hc
    have n : d c.φ ≠ 0 := fun z => u.1 (by simp [reduction_problem_data.log_of_bounded, z, pos.ne'])
    refine ⟨g, n, div_ne_zero n (h.linear_vars_excluding K L m Q _ c g).2.1, fun y le => ?_⟩
    have le' : (A.Δ j).ring (witt_bilinear_form A.ρ j) b ≤ c.ring (witt_bilinear_form A.ρ j) :=
      gen_le_iff.2 ⟨fun _ => algebra_map_mem_gen, Set.range_subset_iff.2 i⟩
    have hU := (S.local_deriv_bound j hj).2.1 b
    exact (stalk_is_quasi_equality_of_subrings hU ((hU.2.2.2 y).2 (le'.trans le))).mono le' le
  have cmp : ∀ j ∈ A.J, ∀ b, ∀ c ∈ (A.Δ j).torsor_construction b, ∀ j' ∈ A.J, ∀ b', ∀ c' ∈ (A.Δ j').torsor_construction b', ∀ y,
      c.ring (witt_bilinear_form A.ρ j) ≤ S.X.computable_with_exp_bound y → c'.ring (witt_bilinear_form A.ρ j') ≤ S.X.computable_with_exp_bound y → is_unit_in_subring_valuation_ring_axioms (S.X.computable_with_exp_bound y) (w c / w c') :=
    fun j hj b c hc j' hj' b' c' hc' y le le' => by
      obtain ⟨g, n, z, l⟩ := good j hj b c hc
      obtain ⟨g', n', z', l'⟩ := good j' hj' b' c' hc'
      exact ⟨div_ne_zero z z', derivation_ratio_in_subring h.linear_vars_excluding h.section_map_from_spec_open g g' (l y le) (l' y le') d n',
        inv_div (w c) (w c') ▸ derivation_ratio_in_subring h.linear_vars_excluding h.section_map_from_spec_open g' g (l' y le') (l y le) d n⟩
  choose j hj b c hc O mem le local_deriv_bound using S.chart_scheme
  have on : ∀ y, ∀ z ∈ O y, (c y).ring (witt_bilinear_form A.ρ (j y)) ≤ S.X.computable_with_exp_bound z := fun y z => ((local_deriv_bound y).2.2.2 z).1
  obtain ⟨f, -, eval_shifted⟩ := on (genericPoint _) _ (mem _) (mem_gen_of_mem_set (.inl rfl))
  have ne : d (S.X.ι f) ≠ 0 := eval_shifted ▸ (good _ (hj _) _ _ (hc _)).2.1
  have ex : ∀ y, ∃ e, derivation_condition_on_open S.π (O y) (e • D _ _ f) ∧
      is_unit_in_subring_valuation_ring_axioms ((c y).ring (witt_bilinear_form A.ρ (j y))) (d (S.X.ι f) * S.X.ι e / w (c y)) := fun y => by
    obtain ⟨g, n, -⟩ := good _ (hj y) _ _ (hc y)
    obtain ⟨⟨δ, h₁, h₂, u⟩, -⟩ := h.section_map_from_spec_open K L m Q _ _ g
    have u' := u ⟨_, mem_gen_of_mem_set (.inl rfl)⟩ rfl
    obtain ⟨hV, -, sup⟩ := S.local_deriv_bound _ (hj y)
    obtain ⟨e, e₁, e₂⟩ := derivation_extension_with_nonvanishing S hV (local_deriv_bound y) ((le y).trans (by rw [sup]; cases b y <;> simp)) h₁ h₂ _
      (div_ne_zero_iff.1 u'.1).1 f ne
    refine ⟨e, e₁, ?_⟩
    convert denominator_inv u' using 1
    rw [e₂]
    simp only [w]
    field_simp
  choose e nodal unit using ex
  have mat : S.canonical_table_structure (d (S.X.ι f)) e w := fun j' hj' b' c' hc' y le' => by
    convert vanishing_at_product (denominator_mono (unit y) (on y y (mem y)))
      (cmp _ (hj y) _ _ (hc y) j' hj' b' c' hc' y (on y y (mem y)) le') using 1
    rw [div_mul_div_cancel₀ (good _ (hj y) _ _ (hc y)).2.2.1]
  refine ⟨D _ _ f, e, d (S.X.ι f), fun z => ne ?_, fun y => ⟨O y, e y, mem y, nodal y, fun z hz => ?_⟩, mat⟩
  · obtain ⟨l, l₁, l₂⟩ := local_ring_lift S
    rw [← l₂, z, ← zero_smul S.X.X.functionField (0 : Ω[S.X.X.functionField⁄Base S.π]), l₁, map_zero, zero_mul]
  · rw [← membership_iff_integrality, map_div₀]
    convert vanishing_at_product (denominator_mono (unit y) (on y z hz)) (denominator_inv (mat _ (hj y) _ _ (hc y) z (on y z hz))) using 1
    have := (good _ (hj y) _ _ (hc y)).2.2.1
    field_simp

end bounded_height_framework.filter_structure_shift_lift_convexity
