import Proofs.eighth_power_conjecture_variants
import Proofs.edge_valuation_propagation
import Proofs.derivation_approximation
import Proofs.valuation_embedding_approximation

noncomputable section
namespace bounded_height_framework.valuation_derivation_core
open Classical bounded_height_framework.derivation_valuation_complex bounded_height_framework.valuation_derivation_framework bounded_height_framework.valuation_derivation_core.galois_orbit_finiteness_3 bounded_height_framework.valuation_derivation_core.lexicographic_value_group bounded_height_framework.valuation_derivation_core.local_approximation_and_group_action bounded_height_framework.valuation_derivation_core.valuation_edge_monotonicity bounded_height_framework.valuation_derivation_core.problem_valid

theorem main_conjecture_variant_proof : conjecture_variant := by
  intro K F _ _ _ _ _ _ D a la h2
  show integral_section_main D → mirror_pair_structure D a la → algebraic_cocycle_data D a la
  intro hW hs G μ κ π residual_vector parameter_y_at_least_one hG hμ hμ1 hsi h_map_pow_ne_zero hκ hy0 hy1 group_action_jet_smoothness
  have hπ : π ≠ 0 := by
    rintro rfl
    rw [norm_zero] at hκ
    nlinarith [norm_nonneg (2 * κ), sq_nonneg μ]
  have hD : D (a 1) ≠ 0 := by
    have := hs.constrained_kernel_image_submodule.coprime_quadruple_derivative_nonzero 1 3 (by decide)
    intro h; apply this
    rw [pairwise_wronskian, hs.one, Derivation.map_one_eq_zero, h]; ring
  have height_of_finite_family_nonneg : a 1 ≠ 0 := hs.constrained_kernel_image_submodule.ne 1
  let Y : (F → F) → F := fun δ => (algebraMap K F κ * delta_derivative_ratios.scaled_cross_difference D δ a 3 / algebraMap K F la - residual_vector) / algebraMap K F π
  let Y' : (F → F) → F := fun δ =>
    (-(algebraMap K F κ * delta_derivative_ratios.scaled_cross_difference D δ a 1) / (a 1 * algebraMap K F la) - parameter_y_at_least_one) / algebraMap K F π
  let base : Set F := {1, a 1, residual_vector, parameter_y_at_least_one} ∪ Set.range a ∪ Set.range (fun nat_log_eval : Fin 4 × Fin 4 => matrix_entry_ratio D a la nat_log_eval.1 nat_log_eval.2) ∪
    Prod.snd '' G
  let closure_set : (F → F) → Set F := fun δ => {a 1, (a 1)⁻¹, algebraMap K F (8 * κ / π), Y δ, Y' δ, Y δ / 1 ^ 3,
    Y' δ / 1 ^ 3, Y δ / a 1 ^ 3, Y' δ / a 1 ^ 3} ∪ Set.range a ∪
    Set.range (fun nat_log_eval : Fin 4 × Fin 4 => matrix_entry_ratio D a la nat_log_eval.1 nat_log_eval.2) ∪ Prod.snd '' G ∪ (fun s : ℕ × F => s.2 / a 1 ^ s.1) '' G
  have hbf : base.Finite :=
    (((Set.toFinite _).union (Set.finite_range _)).union (Set.finite_range _)).union (hG.image _)
  have htf : ∀ δ, (closure_set δ).Finite := fun δ =>
    ((((Set.toFinite _).union (Set.finite_range _)).union (Set.finite_range _)).union (hG.image _)).union (hG.image _)
  obtain ⟨C, ⟨core⟩, derivation_valuation_transfer_from_hypotheses, hcov, hlast⟩ := hW base closure_set hbf htf
  have hN : ∀ x, valuation_respects_norm K (C.S x).base_valuation := fun x => (derivation_valuation_transfer_from_hypotheses x).2
  have hc : ∀ x, valuation_dichotomy_main.set_derivative_valuation_condition (C.S x) ∅ := fun x => (derivation_valuation_transfer_from_hypotheses x).1
  have h1 : (1 : F) ∈ base := by simp [base]
  have imaginary_part_inequality : a 1 ∈ base := by simp [base]
  have hab : ∀ i, a i ∈ base := fun i => by simp [base]
  have hpb : ∀ i j, matrix_entry_ratio D a la i j ∈ base := fun i j => Or.inl (Or.inr ⟨(i, j), rfl⟩)
  have hyb : residual_vector ∈ base ∧ parameter_y_at_least_one ∈ base := ⟨by simp [base], by simp [base]⟩
  have approx_comap_prop : ∀ s ∈ G, s.2 ∈ base := fun s hs => Or.inr ⟨s, hs, rfl⟩
  have h_tendsto : ∀ δ, a 1 ∈ closure_set δ ∧ (a 1)⁻¹ ∈ closure_set δ := fun δ => ⟨by simp [closure_set], by simp [closure_set]⟩
  have hcov' : ∀ w ∈ height_bound_system K (a 1), ∃ x, (C.S x).base_valuation.IsEquiv w := fun w hw =>
    hcov (a 1) imaginary_part_inequality 1 h1 w (by rwa [div_one])
  obtain ⟨x0, hx0⟩ := exists_satisfying_predicate C core hN h1 imaginary_part_inequality (fun δ => (h_tendsto δ).1) hD
  obtain ⟨θ, hθ, hF, hF'⟩ : ∃ θ < 0, good_tuple_structure_truncated_gauge_approximation C Y (a 1) 3 θ ∧ good_tuple_structure_truncated_gauge_approximation C Y' (a 1) 3 θ :=
    valuation_bounds_and_approximation.existence_of_negative_exponent_approximation C core hN hs h2 hμ hκ hπ hy0 hy1 h1 hab hpb hyb fun δ =>
      ⟨(h_tendsto δ).1, (h_tendsto δ).2, by simp [closure_set], fun i => Or.inl (Or.inl (Or.inl (Or.inr ⟨i, rfl⟩))),
        fun i j => Or.inl (Or.inl (Or.inr ⟨(i, j), rfl⟩)), by simp [closure_set, Y], by simp [closure_set, Y']⟩
  have homogeneous_lift_valuation_coefficient_matrix_encoding : ∀ z : C.V, ¬ valuation_in_pred C (a 1) z → log_cubed_bound ((C.S z).base_valuation (a 1)) = 0 → ∀ d, valuation_int_part ((C.S z).w d (a 1)) = 0 :=
    fun z hz h0 d => by rw [flat (C.S z) height_of_finite_family_nonneg (fun ⟨p, q⟩ => hz (valuation_in_special_set _ (hN z) p q)) h0 d, one_valuation_int_part_algebraic_laws]
  have hsG : ∀ x, valuation_in_pred C (a 1) x → (C.S x).base_valuation (a 1 ^ 7 * Y (C.S x).δ0 + Y' (C.S x).δ0) ≤ 1 := by
    intro x hx
    have L := derivation_approximation_bounds.last_active_index (C.S x) hx hs h2 hμ hμ1 hsi h_map_pow_ne_zero hκ hπ residual_vector parameter_y_at_least_one
    have hs1 : (C.S x).base_valuation ((algebraMap K F κ * quartic_expression a ^ 2 * matrix_entry_ratio D a la 0 2 / 2 - a 1 ^ 7 * residual_vector - parameter_y_at_least_one) /
        algebraMap K F π) ≤ 1 := by
      rw [map_div₀, div_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 ((map_ne_zero _).2 hπ)))]
      exact group_action_jet_smoothness _ hx π le_rfl
    rw [show a 1 ^ 7 * Y (C.S x).δ0 + Y' (C.S x).δ0 =
      (algebraMap K F κ * quartic_expression a ^ 2 * matrix_entry_ratio D a la 0 2 / 2 - a 1 ^ 7 * residual_vector - parameter_y_at_least_one) / algebraMap K F π -
      ((algebraMap K F κ * quartic_expression a ^ 2 * matrix_entry_ratio D a la 0 2 / 2 - a 1 ^ 7 * residual_vector - parameter_y_at_least_one) / algebraMap K F π -
        a 1 ^ 7 * Y (C.S x).δ0 - Y' (C.S x).δ0) by ring]
    exact (Valuation.map_sub _ _ _).trans (max_le hs1 L.le)
  have hb := height_nonpositive_under_constraint hF hF' hθ height_of_finite_family_nonneg imaginary_part_inequality homogeneous_lift_valuation_coefficient_matrix_encoding hx0 hsG
  refine ⟨param_matrix hc hcov' ⟨x0, hx0⟩, structure_property_gamma core hN hc hcov' ⟨x0, hx0⟩ G hD h1 imaginary_part_inequality approx_comap_prop
    (fun δ => ⟨(h_tendsto δ).1, (h_tendsto δ).2, fun s hs => ⟨Or.inl (Or.inr ⟨s, hs, rfl⟩), Or.inr ⟨s, hs, rfl⟩⟩⟩) hlast,
    fun x => Y (C.S x.1).δ0, fun x => Y' (C.S x.1).δ0,
    global_valuation_construction hN hc hcov' ⟨x0, hx0⟩ hF hθ height_of_finite_family_nonneg imaginary_part_inequality (fun δ => by simp [closure_set]) (fun δ => by simp [closure_set])
      (fun z => (hb z).1) hlast,
    global_valuation_construction hN hc hcov' ⟨x0, hx0⟩ hF' hθ height_of_finite_family_nonneg imaginary_part_inequality (fun δ => by simp [closure_set]) (fun δ => by simp [closure_set])
      (fun z => (hb z).2) hlast,
    fun x => derivation_approximation_bounds.last_active_index (C.S x.1) x.2 hs h2 hμ hμ1 hsi h_map_pow_ne_zero hκ hπ residual_vector parameter_y_at_least_one⟩

end bounded_height_framework.valuation_derivation_core
