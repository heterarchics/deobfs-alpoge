import Proofs.valuation_axiom_hierarchy

namespace bounded_height_framework.filter_structure_shift_lift_convexity.valuation_structure_existence
open valuation_derivation_degree.V IsLocalRing Module
open scoped Classical
variable {K L : Type} [Field K] [Field L] [Algebra K L] {W : ValuationSubring K} {m : ℕ} {Q : Fin m → place_type_measure_minkowski_constructions K L}
  {d : Derivation K L L} {C : valuation_finsupp_type K L} {f η : L}

variable (W Q d C f η) in
structure existence_data_structure : Prop where
  chain_from_atTop_convergence : ∃ ν : counting_bound_axioms W f Q, ν.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation ∧
    ∀ V ∈ relevant_valuations_set W f, 2 * V.g - 1 + ν.count_in_N V ≤ (monomial_weight (ResidueField W) (V.subgroup_map f))⁻.degree
  ne : η ≠ 0
  div : monomial_weight K η + 16 • (C + ∑ j, scaled_y0 (Q j)) = 2 • (monomial_weight K f)⁻
  unit : ∀ V ∈ relevant_valuations_set W f, V.V.valuation (η / d f ^ 16) = 1

theorem valuation_unit_has_val_one {U : ValuationSubring L} {x : L} (h0 : x ≠ 0) (h : x ∈ U) (h' : x⁻¹ ∈ U) : U.valuation x = 1 := by
  have := (U.valuation_le_one_iff _).2 h'
  rw [map_inv₀, inv_le_one₀ ((Valuation.pos_iff _).2 h0)] at this
  exact le_antisymm ((U.valuation_le_one_iff _).2 h) this

theorem valuation_eq_one_of_integral_unit {U : ValuationSubring L} {x : L} (h : row_op_closed_property K U x) : U.valuation x = 1 :=
  le_antisymm ((U.valuation_le_one_iff _).2 h.1) (by simpa using h.2 0)

theorem nu_fields_determined_by_invariants {f' : L} {ν : counting_bound_axioms W f Q} {ν' : counting_bound_axioms W f' Q} (h : ν'.N = ν.N) (h' : ν'.log_val_sum_bound = ν.log_val_sum_bound)
    (V : lifted_valuation L W) : ν'.count_in_N V = ν.count_in_N V ∧ ν'.total_count V = ν.total_count V := by
  simp only [counting_bound_axioms.total_count, counting_bound_axioms.count_in_N, h, h', and_self]

variable [IsAlgClosed K] [CharZero K] [transcendence_cone_data K L] (h : has_generate_property) (hW : ∀ q : ℚ, (q : K) ∈ W)
include h hW

theorem valuation_ratio_eq_one (hd : d ≠ 0) (V : lifted_valuation L W) {x y : L} (hx : row_op_closed_property K V.V x) (hy : row_op_closed_property K V.V y) :
    V.V.valuation (d x / d y) = 1 := by
  obtain ⟨x0, -, _, -, a⟩ := h.derive K L W hW d hd V x hx
  obtain ⟨residual_vector, -, _, -, b⟩ := h.derive K L W hW d hd V y hy
  exact valuation_unit_has_val_one (div_ne_zero x0 residual_vector) (b x hx.1).1 (by rw [inv_div]; exact (a y hy.1).1)

theorem mono_submodule_stabilizes (hQ : Function.Injective Q) (hg : 2 < 2 * genus_2 K L + m) :
    ∃ (f : L) (ν : counting_bound_axioms W f Q), ν.patching_data_valuation_ring_core := by
  obtain ⟨f, ⟨ν⟩⟩ := h.valuation_independence K L W hW m Q hQ
  induction e : (relevant_valuations_set W f).ncard using Nat.strong_induction_on generalizing f with
  | _ n ih =>
    by_cases c : ν.patching_data_valuation_ring_core
    · exact ⟨f, ν, c⟩
    · obtain ⟨f', ⟨ν'⟩, lt⟩ := h.contract K L W hW f m Q ν hg c
      exact ih _ (e ▸ lt) f' ν' rfl

theorem strengthen_existence_with (ν : counting_bound_axioms W f Q) (hν : ν.patching_data_valuation_ring_core) : ∃ (f : L) (ν : counting_bound_axioms W f Q), ν.patching_data_valuation_ring_core ∧ ν.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation := by
  obtain ⟨-, ⟨c, -, -, hc⟩, level_weight⟩ := h.sections K L W hW f ν.tr
  obtain ⟨_, _, hV, -⟩ := h.basic K L W hW
  obtain ⟨n, hn⟩ := ((h.closure K L W hW f ν.tr).1.image fun V => 2 * V.g + 2 * ν.total_count V + 2).bddAbove
  obtain ⟨c', -, -, hc'⟩ := level_weight c c |n|
  obtain ⟨_, f', ν', -, e, e₁, e₂, t, -⟩ := h.onepoint_action K L W hW f m Q ν c' fun V hf => by
    have := (hV V).1
    have tr := ((hV V).2.2.1 f).1 hf
    have := transcendental_finite_dimensional_valuation_derivation_degree tr
    have p : (1 : ℤ) ≤ (c.E V).degree := by
      rw [hc V hf, transcendental_negative_degree tr]; exact_mod_cast finrank_pos
    have := hn ⟨V, hf, rfl⟩
    rw [hc', map_add, map_zsmul, smul_eq_mul]
    have := mul_le_mul_of_nonneg_left p (abs_nonneg n)
    have := le_abs_self n
    dsimp only at *
    omega
  exact ⟨f', ν', fun V hf => by rw [(nu_fields_determined_by_invariants e₁ e₂ V).2]; exact hν V (e ▸ hf), t⟩

theorem construct_main_structure (hd : d ≠ 0) (hC : derivation_valuation_condition_valuation_derivation_degree d C) (ν : counting_bound_axioms W f Q) (hν : ν.patching_data_valuation_ring_core) (ht : ν.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation) :
    ∃ f η, existence_data_structure W Q d C f η := by
  obtain ⟨-, ⟨c, hD, hc⟩, -⟩ := h.torsor_construction K L W hW f m Q ν ht d C hd hC
  obtain ⟨c', -, hD', hc'⟩ := (h.sections K L W hW f ν.tr).2.2 c c 7
  have deg : ∀ V ∈ relevant_valuations_set W f, (c'.E V).degree = 8 * (2 * V.g - 2 + ν.total_count V) := fun V hf => by
    rw [hc', map_add, map_zsmul, smul_eq_mul, hc V hf]; ring
  obtain ⟨η, f', ν', div, e, e₁, e₂, t, hV⟩ := h.onepoint_action K L W hW f m Q ν c' fun V hf => by
    have := hν V hf
    have : 0 ≤ V.g := Int.natCast_nonneg _
    rw [deg V hf]; omega
  obtain ⟨V₀, v_bound⟩ := (h.closure K L W hW f ν.tr).2.1
  have eta_pos : η ≠ 0 := fun z => by simpa [z] using (hV V₀ v_bound).1
  have d0 := nonzero_derivation_nonzero_on_transcendental_valuation_derivation_degree hd ν.tr
  refine ⟨f', η * η * d f ^ 16, ⟨ν', t, fun V hf => ?_⟩, by simp [eta_pos, d0], ?_, fun V hf => ?_⟩
  · rw [e] at hf
    have := hν V hf
    have : ν.count_in_N V ≤ ν.total_count V := le_add_of_nonneg_right (Int.natCast_nonneg _)
    rw [(hV V hf).2, deg V hf, (nu_fields_determined_by_invariants e₁ e₂ V).1]; omega
  · rw [← div, hD', hD, p_adic_val_times_p_pow_m (mul_ne_zero eta_pos eta_pos) (pow_ne_zero _ d0), p_adic_val_times_p_pow_m eta_pos eta_pos, ← zpow_natCast, valuation_pow_valuation_derivation_degree]
    module
  · rw [mul_div_assoc, ← div_pow, map_mul, map_mul, map_pow, valuation_ratio_eq_one h hW hd V (e ▸ hf :) hf, (hV V (e ▸ hf)).1]
    simp

theorem existence_data_structure.one_inv_x (hd : d ≠ 0) (hC : derivation_valuation_condition_valuation_derivation_degree d C) (H : existence_data_structure W Q d C f η) : existence_data_structure W Q d C f⁻¹ (η * f ^ 2) := by
  obtain ⟨ν, t, deg⟩ := H.chain_from_atTop_convergence
  obtain ⟨⟨ν', e₁, e₂, t'⟩, -⟩ := h.torsor_construction K L W hW f m Q ν t d C hd hC
  have e := (h.closure K L W hW f ν.tr).2.2.1
  have pair_zero_eq_encode_decode_state : f ≠ 0 := fun z => ν.tr (z ▸ isAlgebraic_zero)
  obtain ⟨_, _, hV, -⟩ := h.basic K L W hW
  refine ⟨⟨ν', t', fun V hf => ?_⟩, mul_ne_zero H.ne (pow_ne_zero _ pair_zero_eq_encode_decode_state), ?_, fun V hf => ?_⟩
  · rw [e] at hf
    have := (hV V).1
    have tr := ((hV V).2.2.1 f).1 hf
    rw [(nu_fields_determined_by_invariants e₁ e₂ V).1, V.red_inv_val_eq_one (valuation_eq_one_of_integral_unit hf), ← zpow_neg_one, valuation_pow_valuation_derivation_degree, neg_one_zsmul, negPart_neg,
      transcendental_positive_degree tr, ← transcendental_negative_degree tr]
    exact deg V hf
  · rw [p_adic_val_times_p_pow_m H.ne (pow_ne_zero _ pair_zero_eq_encode_decode_state), add_right_comm, H.div, ← zpow_neg_one, ← zpow_natCast, valuation_pow_valuation_derivation_degree, valuation_pow_valuation_derivation_degree,
      neg_one_zsmul, negPart_neg, eq_add_of_sub_eq (posPart_sub_negPart (monomial_weight K f))]
    module
  · have hf' : V ∈ relevant_valuations_set W f := e ▸ hf
    have d0 := nonzero_derivation_nonzero_on_transcendental_valuation_derivation_degree hd ν.tr
    have : η * f ^ 2 / d f⁻¹ ^ 16 = η / d f ^ 16 * f ^ 2 * (d f / d f⁻¹) ^ 16 := by
      rw [div_pow]; field_simp
    rw [this, map_mul, map_mul, map_pow, map_pow, H.unit V hf', valuation_eq_one_of_integral_unit hf', valuation_ratio_eq_one h hW hd V hf' hf]
    simp

end bounded_height_framework.filter_structure_shift_lift_convexity.valuation_structure_existence
