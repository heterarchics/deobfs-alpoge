import Proofs.valuation_approximation_2

noncomputable section
namespace bounded_height_framework.filter_structure_shift_lift_convexity.valuation_approximation_integral_closure
open valuation_derivation_degree.V IsLocalRing Polynomial IntermediateField Module
open scoped Classical Polynomial.Bivariate
set_option linter.unusedSectionVars false

variable {K L : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field L] [Algebra K L] [transcendence_cone_data K L]
  {W : ValuationSubring K} [H : valuation_system_axioms W] {f x y z : L} {U U' : ValuationSubring L} {b b' : tower_solution L W} {V : lifted_valuation L W}
  {m : ℕ} {Q : Fin m → place_type_measure_minkowski_constructions K L} (ν : counting_bound_axioms W f Q)

theorem unit_valuation_properties_valuation_approximation_integral_closure {k F : Type} [Field k] [Field F] [Algebra k F] {P : place_type_measure_minkowski_constructions k F} {u : F} (h : P.to_fin_conversion u = 1) :
    u ≠ 0 ∧ P.1 u = WithZero.exp (-1) ∧ P.1 u < 1 := by
  have u0 : u ≠ 0 := by rintro rfl; simp [place_type_measure_minkowski_constructions.to_fin_conversion] at h
  exact ⟨u0, by rw [P.v_factors_through_W u0, h], (P.valuation_of_over_prime_positive u0).1 (by omega)⟩

theorem quotient_valuation_le_one {k F : Type} [Field k] [Field F] [Algebra k F] {P : place_type_measure_minkowski_constructions k F} {u x : F} (h : P.to_fin_conversion u = 1)
    (hx : P.1 x < 1) : P.1 (x / u) ≤ 1 := by
  rcases eq_or_ne x 0 with rfl | x0
  · simp
  have := (P.valuation_of_over_prime_positive x0).2 hx
  rw [map_div₀, P.v_factors_through_W x0, (unit_valuation_properties_valuation_approximation_integral_closure h).2.1, ← WithZero.exp_sub, ← WithZero.exp_zero, WithZero.exp_le_exp]
  omega

theorem approximation_uniqueness_valuation_approximation_integral_closure (hx : x ∈ b.1.V) {a a' : W} (h : b.2.1 (b.1.subgroup_map (x - algebraMap K L a)) < 1)
    (h' : b.2.1 (b.1.subgroup_map (x - algebraMap K L a')) < 1) :
    b.1.subgroup_map (x - algebraMap K L a) = b.1.subgroup_map (x - algebraMap K L a') := by
  rw [valuation_sub_algebra_map_valuation_approximation_integral_closure hx] at h h' ⊢
  rw [valuation_sub_algebra_map_valuation_approximation_integral_closure hx, valuation_ball_uniqueness _ h h']

theorem valuation_pair_separation (hb : b.1 ∈ relevant_valuations_set W f) (hb' : b'.1 ∈ relevant_valuations_set W f) (e : b.center_subring f = b'.center_subring f) (ne : b ≠ b') :
    b ∈ ν.N ∧ ∀ b'' : tower_solution L W, b''.1 ∈ relevant_valuations_set W f → b.center_subring f = b''.center_subring f → b'' = b ∨ b'' = b' :=
  (H.h.exact K L W H.rat f m Q ν).2.1 b b' hb hb' e ne

variable (f b z) in
structure flat_data_structure (a : W) : Prop where
  on : b.1 ∈ relevant_valuations_set W f
  mem : z ∈ integral_closure_gen_valuation_ring_axioms W.toSubring f
  lt : b.ring.valuation (f - algebraMap K L a) < 1
  one : b.2.to_fin_conversion (b.1.subgroup_map z) = 1
  two : ∀ b' : tower_solution L W, b'.1 ∈ relevant_valuations_set W f → b' ≠ b → b.center_subring f = b'.center_subring f →
    b'.2.1 (b'.1.subgroup_map z) < b'.2.1 (b'.1.subgroup_map (f - algebraMap K L a)) ∧
      b'.2.to_fin_conversion (b'.1.subgroup_map (f - algebraMap K L a)) = 1 ∧ b.2.to_fin_conversion (b.1.subgroup_map (f - algebraMap K L a)) = 1
  unit : ∀ b' : tower_solution L W, b'.1 ∈ relevant_valuations_set W f → b'.ring.valuation (f - algebraMap K L a) < 1 → b.center_subring f ≠ b'.center_subring f →
    b'.2.1 (b'.1.subgroup_map z - 1) < b'.2.1 (b'.1.subgroup_map (f - algebraMap K L a))

theorem flat_data_existence (hb : b.1 ∈ relevant_valuations_set W f) (hr : f ∈ b.ring)
    (hN : ∀ b' ∈ ν.N, b'.center_subring f = b.center_subring f → ∃ a ∈ W, b'.2.to_fin_conversion (b'.1.subgroup_map (f - algebraMap K L a)) = 1) :
    ∃ z a, flat_data_structure f z b a := by
  obtain ⟨a, ha⟩ := exists_element_with_small_valuation_difference hr
  have lt (b' : tower_solution L W) (e : b.center_subring f = b'.center_subring f) := valuation_transfer_valuation_approximation_integral_closure ν.tr (valuation_subring_from_ball b) (valuation_subring_from_ball b') e
    (integral_closure_le_valuation_approximation_integral_closure ν.tr (valuation_subring_from_ball b) hr (difference_in_subring_membership a)) ha
  have hN' (b') (h : b' ∈ ν.N) (e : b.center_subring f = b'.center_subring f) : b'.2.to_fin_conversion (b'.1.subgroup_map (f - algebraMap K L a)) = 1 := by
    obtain ⟨a', m', h'⟩ := hN b' h e.symm
    rwa [approximation_uniqueness_valuation_approximation_integral_closure (ν.on b' h).1 (a' := ⟨a', m'⟩) (valuation_lt_one_iff_mem_and_residue_lt_one.1 (lt b' e)).2 (unit_valuation_properties_valuation_approximation_integral_closure h').2.2]
  obtain ⟨z, hz, h⟩ := truncation_submodule ν (finiteness_of_small_valuation_set ν.tr a)
    (fun b' => if b.center_subring f = b'.center_subring f then if b' = b then b'.2.u else 0 else 1)
    (fun b' => if b' = b then b'.2.1 b'.2.u else b'.2.1 (b'.1.subgroup_map (f - algebraMap K L a))) (fun b' h1 _ => by
      constructor
      · split_ifs <;> simp [(valuation_unit_strictly_less_than_one _).le]
      · split_ifs <;> simp [valuation_unit_nonzero_valuation_derivation_degree_3, nonvanishing_of_difference_under_valuation h1]) fun b₁ _ b₂ _ _ e => by
      have z (b' : tower_solution L W) : b'.2.ev (if b' = b then b'.2.u else 0) = 0 := b'.2.valuation_residue_unique (by
        split_ifs <;> simp [valuation_unit_strictly_less_than_one])
      have o (b' : tower_solution L W) : b'.2.ev 1 = 1 := b'.2.valuation_residue_unique (by simp)
      rw [← e]
      by_cases c : b.center_subring f = b₁.center_subring f
      · rw [if_pos c, if_pos c, z, z]
      · rw [if_neg c, if_neg c, o, o]
  refine ⟨z, a, hb, hz, ha, ?_, fun b' h1 ne e => ⟨?_, hN' b' (valuation_pair_separation ν h1 hb e.symm ne).1 e,
    hN' b (valuation_pair_separation ν hb h1 e ne.symm).1 rfl⟩, fun b' h1 h2 ne => ?_⟩
  · have := h b ⟨hb, ha⟩ hb hr
    simp only [if_true] at this
    rw [place_type_measure_minkowski_constructions.to_fin_conversion, b.2.1.map_eq_of_sub_lt this]
    exact b.2.valuation_uniformizer_properties.2.1
  · simpa [ne, e] using h b' ⟨h1, lt b' e⟩ h1 (div_by_val_lt_mem_V (lt b' e))
  · have : b' ≠ b := fun c => ne (c ▸ rfl)
    simpa [ne, this] using h b' ⟨h1, h2⟩ h1 (div_by_val_lt_mem_V h2)

variable {a : W} (c : flat_data_structure f z b a)
include c

theorem flat_data_structure.step_update : f ∈ b.ring := div_by_val_lt_mem_V c.lt

theorem flat_data_structure.flat_data_z_valuation_lt_one : b.ring.valuation z < 1 := valuation_lt_one_iff_mem_and_residue_lt_one.2 ⟨by
  by_contra h; exact (unit_valuation_properties_valuation_approximation_integral_closure c.one).1 (b.1.extend_valuation_not_mem h), (unit_valuation_properties_valuation_approximation_integral_closure c.one).2.2⟩

theorem flat_data_structure.unit' (h1 : b'.1 ∈ relevant_valuations_set W f) (h2 : b'.ring.valuation (f - algebraMap K L a) < 1)
    (ne : b.center_subring f ≠ b'.center_subring f) : b'.2.1 (b'.1.subgroup_map z) = 1 := by
  simpa using b'.2.1.map_eq_of_sub_lt (x := 1) (by simpa using (c.unit b' h1 h2 ne).trans (valuation_lt_one_iff_mem_and_residue_lt_one.1 h2).2)

include ν

theorem flat_data_structure.flat (hx : x ∈ integral_closure_gen_valuation_ring_axioms W.toSubring f) : ∃ (c₀ c₁ : W) (x' : L),
    x = algebraMap K L c₀ + (f - algebraMap K L a) * algebraMap K L c₁ + x' ∧ b.ring.valuation x' < 1 ∧
      ∀ b' : tower_solution L W, b'.1 ∈ relevant_valuations_set W f → b' ≠ b → b.center_subring f = b'.center_subring f →
        b'.2.1 (b'.1.subgroup_map x') < b'.2.1 (b'.1.subgroup_map (f - algebraMap K L a)) := by
  have hl := integral_closure_le_valuation_approximation_integral_closure ν.tr (valuation_subring_from_ball b) c.step_update
  obtain ⟨c₀, h₀⟩ := exists_element_with_small_valuation_difference (subset_U ν.tr (valuation_subring_from_ball b) (hl hx))
  have m₀ := sub_mem hx (algebra_map_mem_adjoin_phi (R := W.toSubring) c₀.2)
  by_cases h : ∃ b' : tower_solution L W, b'.1 ∈ relevant_valuations_set W f ∧ b' ≠ b ∧ b.center_subring f = b'.center_subring f
  · obtain ⟨b', h1, ne, e⟩ := h
    have o := (c.two b' h1 ne e).2.1
    have l := valuation_lt_one_iff_mem_and_residue_lt_one.1 (valuation_transfer_valuation_approximation_integral_closure ν.tr (valuation_subring_from_ball b) (valuation_subring_from_ball b') e (hl m₀) h₀)
    have mt := integral_closure_mem_V ν.tr h1 (difference_in_subring_membership a)
    obtain ⟨c₁, e₁⟩ := residue_surjective
      (b'.2.ev (b'.1.subgroup_map (x - algebraMap K L c₀) / b'.1.subgroup_map (f - algebraMap K L a)))
    have m₁ := (b'.1.above _).2 c₁.2
    refine ⟨c₀, c₁, x - algebraMap K L c₀ - (f - algebraMap K L a) * algebraMap K L c₁, by ring, ?_,
      fun b'' h2 ne' e' => ?_⟩
    · refine b.ring.valuation.map_sub_lt h₀ ?_
      rw [map_mul]
      exact mul_lt_one_of_lt_of_le c.lt (instance_size_le_iff.2 ((valuation_subring_from_ball b _).2 c₁.2))
    · obtain rfl := ((valuation_pair_separation ν c.on h1 e ne.symm).2 b'' h2 e').resolve_left ne'
      have := b''.2.valuation_sub_algebra_map_lt_one (quotient_valuation_le_one o l.2)
      rw [← e₁, div_sub' (unit_valuation_properties_valuation_approximation_integral_closure o).1, map_div₀, div_lt_one₀ (by simpa [zero_lt_iff] using (unit_valuation_properties_valuation_approximation_integral_closure o).1)] at this
      rwa [b''.1.red_sub l.1 (mul_mem mt m₁), b''.1.cast_zmod_mul mt m₁, b''.1.extend_valuation_algebra_map]
  · exact ⟨c₀, 0, _, by simp, h₀, fun b' h1 h2 h3 => (h ⟨b', h1, h2, h3⟩).elim⟩

theorem flat_data_structure.split (hx : x ∈ integral_closure_gen_valuation_ring_axioms W.toSubring f) : ∃ c₀ μ : W, W.valuation (μ : K) < 1 ∧ ∃ u ∈ integral_closure_gen_valuation_ring_axioms W.toSubring f,
    ∃ v ∈ integral_closure_gen_valuation_ring_axioms W.toSubring f, ∃ r ∈ integral_closure_gen_valuation_ring_axioms W.toSubring f,
      x = algebraMap K L c₀ + ((f - algebraMap K L a) * u + z * v + algebraMap K L μ * r) := by
  obtain ⟨c₀, c₁, x', e, h1, h2⟩ := c.flat ν hx
  have ht := difference_in_subring_membership (f := f) a
  have hx' : x' ∈ integral_closure_gen_valuation_ring_axioms W.toSubring f := by
    have := sub_mem hx (add_mem (algebra_map_mem_adjoin_phi (R := W.toSubring) c₀.2) (mul_mem ht (algebra_map_mem_adjoin_phi c₁.2)))
    rwa [e, add_sub_cancel_left] at this
  have r₀ := quotient_valuation_le_one c.one (valuation_lt_one_iff_mem_and_residue_lt_one.1 h1).2
  set α : ∀ b' : tower_solution L W, b'.1.residue_field_of_lift := fun b' => if b.center_subring f = b'.center_subring f ∧ b' ≠ b then
    algebraMap _ _ (b.2.ev (b.1.subgroup_map x' / b.1.subgroup_map z)) else if b'.ring.valuation (f - algebraMap K L a) < 1 then
      b'.1.subgroup_map x' / b'.1.subgroup_map z else 0 with hα
  obtain ⟨v, frame_derivative_formula, h⟩ := truncation_submodule ν (finiteness_of_small_valuation_set ν.tr a) α (fun b' => b'.2.1 (b'.1.subgroup_map (f - algebraMap K L a)))
    (fun b' ceiling_quotient_formula degree_formula_local_embedding_approximation => ⟨by
      simp only [hα]
      split_ifs with choice_I2_lower_bound choice_alpha_exponential_bound
      · exact valuation_unit_bound_valuation_derivation_degree _ _
      · by_cases e : b.center_subring f = b'.center_subring f
        · obtain rfl : b' = b := by simpa [e] using choice_I2_lower_bound
          exact r₀
        · rw [map_div₀, c.unit' ceiling_quotient_formula choice_alpha_exponential_bound e, div_one]; exact valuation_bound_on_subring_element ν.tr degree_formula_local_embedding_approximation hx'
      · simp, by simp [nonvanishing_of_difference_under_valuation ceiling_quotient_formula]⟩) fun b₁ n₁ b₂ n₂ k e => by
      by_cases i : b.center_subring f = b₁.center_subring f
      · have (b' : tower_solution L W) (i : b.center_subring f = b'.center_subring f) : b'.2.ev (α b') = b.2.ev (b.1.subgroup_map x' / b.1.subgroup_map z) := by
          rcases eq_or_ne b' b with rfl | ne
          · simp [hα, c.lt]
          · exact b'.2.valuation_residue_unique (by simp [hα, i, ne])
        rw [this _ i, this _ (i.trans e)]
      · have i' : ¬ b.center_subring f = b₂.center_subring f := e ▸ i
        have l := integral_closure_le_valuation_approximation_integral_closure ν.tr (valuation_subring_from_ball b₁) k ht
        simp only [hα, i, i', false_and, if_false]
        by_cases j : b₁.ring.valuation (f - algebraMap K L a) < 1
        · rw [if_pos j, if_pos (valuation_transfer_valuation_approximation_integral_closure ν.tr (valuation_subring_from_ball b₁) (valuation_subring_from_ball b₂) e l j)]
          exact residue_map_unit_div ν.tr k e hx' c.mem (c.unit' (ν.on _ n₁) j i)
        · rw [if_neg j, if_neg fun j' => j (valuation_transfer_valuation_approximation_integral_closure ν.tr (valuation_subring_from_ball b₂) (valuation_subring_from_ball b₁) e.symm
            (show _ ∈ b₂.center_subring f from e ▸ l) j'), (b₁.2.residue_map_eq_zero_iff (by simp)).2 (by simp),
            (b₂.2.residue_map_eq_zero_iff (by simp)).2 (by simp)]
  obtain ⟨u, hu, μ, hμ, r, hr, e'⟩ := away_eval_at_Xk ν a (sub_mem hx' (mul_mem c.mem frame_derivative_formula)) fun b' ceiling_quotient_formula degree_formula_local_embedding_approximation => by
    have k := div_by_val_lt_mem_V degree_formula_local_embedding_approximation
    have := h b' ⟨ceiling_quotient_formula, degree_formula_local_embedding_approximation⟩ ceiling_quotient_formula k
    rw [b'.1.red_sub (integral_closure_mem_V ν.tr ceiling_quotient_formula hx') (integral_closure_mem_V ν.tr ceiling_quotient_formula (mul_mem c.mem frame_derivative_formula)),
      b'.1.cast_zmod_mul (integral_closure_mem_V ν.tr ceiling_quotient_formula c.mem) (integral_closure_mem_V ν.tr ceiling_quotient_formula frame_derivative_formula)]
    by_cases i : b.center_subring f = b'.center_subring f ∧ b' ≠ b
    · refine b'.2.1.map_sub_lt (h2 b' ceiling_quotient_formula i.2 i.1) ?_
      rw [map_mul]
      exact (mul_le_of_le_one_right' (valuation_bound_on_subring_element ν.tr k frame_derivative_formula)).trans_lt (c.two b' ceiling_quotient_formula i.2 i.1).1
    · simp only [hα, i, degree_formula_local_embedding_approximation, if_true, if_false] at this
      have z0 : b'.1.subgroup_map z ≠ 0 := by
        by_cases e : b.center_subring f = b'.center_subring f
        · obtain rfl : b' = b := by simpa [e] using i
          exact (unit_valuation_properties_valuation_approximation_integral_closure c.one).1
        · exact fun z0 => by simpa [z0] using c.unit' ceiling_quotient_formula degree_formula_local_embedding_approximation e
      rw [b'.2.1.map_sub_swap, ← mul_div_cancel₀ (b'.1.subgroup_map x') z0, ← mul_sub, map_mul]
      exact (mul_le_of_le_one_left' (valuation_bound_on_subring_element ν.tr k c.mem)).trans_lt this
  exact ⟨c₀, μ, hμ, u + algebraMap K L c₁, add_mem hu (algebra_map_mem_adjoin_phi c₁.2), v, frame_derivative_formula, r, hr, by
    linear_combination e + e'⟩

end bounded_height_framework.filter_structure_shift_lift_convexity.valuation_approximation_integral_closure
