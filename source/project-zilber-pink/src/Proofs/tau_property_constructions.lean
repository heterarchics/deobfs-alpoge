module
public import Proofs.diophantine_triple_setup
public import Proofs.prime_density_filter

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators

noncomputable section

namespace entropy_decomposition_determinant.module_map_teichmuller
open measure_minkowski_constructions

variable {X : root_system_parameters} {D : pairing_on_zmod_type} {R : ultrafilter_growth_data} {τ : Fin 7 → ℝ≥0}

private theorem exists_element_with_given_label {n : ℕ} (hn : 0 < n) (l : Fin 7) : ∃ β : partition_block n, β.b_matrix_equality_from_gamma = l := by
  by_cases h : l = 6
  · exact ⟨none, h ▸ rfl⟩
  · refine ⟨some (⟨l, ?_⟩, ⟨0, hn⟩), Fin.ext rfl⟩
    have : (l : ℕ) ≠ 6 := fun e => h (Fin.ext e)
    omega

private theorem nonzero_value_implies_nonzero_function {n : ℕ} {t : partition_block n → ℝ≥0} (β : partition_block n) (h : t β ≠ 0) : t ≠ 0 :=
  fun e => h (by simp [e])

private theorem M_property (s : sieve_parameter_context) (h0 : good_sequence_properties R τ 0) :
    (s.M (V := triplet_structure integer_sequences) R.n).holds_free_lattice_evaluation fun a => good_sequence_properties R τ a.y ∧ a.transcendence_setup_transcendence_approximation_main := by
  simp only [sieve_parameter_context.M, boolean_formula.append_predicate_iff, boolean_formula.holds_atom, List.mem_map]
  refine ⟨⟨h0, Or.inl (nonzero_value_implies_nonzero_function none (by simp [sieve_parameter_context.atom_2]))⟩, ?_⟩
  rintro _ ⟨β, -, rfl⟩
  exact ⟨⟨h0, Or.inl (nonzero_value_implies_nonzero_function β (by simp [sieve_parameter_context.atom_2]))⟩, h0, Or.inr (nonzero_value_implies_nonzero_function β (by simp))⟩

private theorem supports_tau_property (s : sieve_parameter_context) (h0 : good_sequence_properties R τ 0) :
    (s.main_hypotheses_bundle_automorphic_transfer_framework_2 (V := triplet_structure integer_sequences) R.n).holds_free_lattice_evaluation fun a => good_sequence_properties R τ a.y ∧ a.transcendence_setup_transcendence_approximation_main := by
  refine ⟨M_property s h0, ?_⟩
  simp only [boolean_formula.list_operation_preserves_predicate, boolean_formula.holds_atom, List.mem_map]
  refine ⟨⟨h0, Or.inr (nonzero_value_implies_nonzero_function none (by simp [sieve_parameter_context.predicate_monotone_in_radius_v2]))⟩, ?_⟩
  rintro _ ⟨β, -, rfl⟩
  exact ⟨h0, Or.inl (nonzero_value_implies_nonzero_function β (by simp [sieve_parameter_context.atom_2]))⟩

theorem sieve_parameter_context.S_property (s : sieve_parameter_context) (h0 : good_sequence_properties R τ 0) (hn : 0 < R.n) {x : move_type (triplet_structure integer_sequences)} (hx : x.base_change_data ∧ x.good_sequence_properties R τ) :
    (s.S R.n x).holds_free_lattice_evaluation fun a => good_sequence_properties R τ a.y ∧ a.transcendence_setup_transcendence_approximation_main := by
  obtain ⟨h_theta_param, hadm⟩ := hx
  cases x with
  | t z T θ =>
    obtain ⟨l, hl⟩ := h_theta_param.1
    obtain ⟨β, hβ⟩ := exists_element_with_given_label hn l
    refine ⟨⟨M_property s h0, hadm, Or.inl (nonzero_value_implies_nonzero_function β ?_)⟩, supports_tau_property s h0⟩
    simp [sieve_parameter_context.Z_satisfies_relation, hβ, hl]
  | c ω γ =>
    obtain ⟨l, hl⟩ := h_theta_param.2.1
    obtain ⟨β, hβ⟩ := exists_element_with_given_label hn l
    refine ⟨⟨M_property s h0, h0, Or.inr (nonzero_value_implies_nonzero_function β ?_)⟩, supports_tau_property s h0⟩
    have : ω l ≠ 0 := fun e => by simp [e] at hl
    simpa [sieve_parameter_context.predicate_monotone_in_radius_v2, hβ] using this

private theorem map_M_unit_to_V (s : sieve_parameter_context) (n : ℕ) {V V' : Type} [Zero V] [Zero V'] (f : V → V') (hf : f 0 = 0) :
    (s.M (V := V) n).map (step_data_transference_main.map f) = s.M n := by
  simp [sieve_parameter_context.M, boolean_formula.map, boolean_formula.append_map_commute, boolean_formula.bind_inf, boolean_formula.bind_atom, List.map_map, Function.comp_def,
    step_data_transference_main.map, sieve_parameter_context.atom_2, hf]

private theorem map_unit_to_V (s : sieve_parameter_context) (n : ℕ) {V V' : Type} [Zero V] [Zero V'] (f : V → V') (hf : f 0 = 0) :
    (s.main_hypotheses_bundle_automorphic_transfer_framework_2 (V := V) n).map (step_data_transference_main.map f) = s.main_hypotheses_bundle_automorphic_transfer_framework_2 n := by
  rw [sieve_parameter_context.main_hypotheses_bundle_automorphic_transfer_framework_2, sieve_parameter_context.main_hypotheses_bundle_automorphic_transfer_framework_2, boolean_formula.map, boolean_formula.bind_inf, ← boolean_formula.map, map_M_unit_to_V s n f hf]
  simp [boolean_formula.cons_map_commute, boolean_formula.bind_atom, List.map_map, Function.comp_def, step_data_transference_main.map, sieve_parameter_context.atom_2,
    sieve_parameter_context.predicate_monotone_in_radius_v2, hf]

private theorem scalar_map_commutes_with_f (s : sieve_parameter_context) (n : ℕ) {V V' : Type} [Zero V] [Zero V'] (f : V → V') (hf : f 0 = 0)
    (a : move_type V) : (s.S n a).map (step_data_transference_main.map f) = s.S n (a.map f) := by
  have hM := map_M_unit_to_V s n f hf
  have hO := map_unit_to_V s n f hf
  simp only [boolean_formula.map] at hM hO
  cases a <;>
    simp only [sieve_parameter_context.S, move_type.map, boolean_formula.map, boolean_formula.bind_sup, boolean_formula.bind_inf, boolean_formula.bind_atom, hM, hO] <;>
    simp [step_data_transference_main.map, sieve_parameter_context.Z_satisfies_relation, sieve_parameter_context.predicate_monotone_in_radius_v2, hf]

theorem sieve_parameter_context.S_map_commutes (s : sieve_parameter_context) (n : ℕ) {V V' : Type} [Zero V] [Zero V'] (f : V → V') (hf : f 0 = 0)
    (x : boolean_formula (move_type V)) : (x.bind_2 (s.S n)).map (step_data_transference_main.map f) = (x.map (move_type.map f)).bind_2 (s.S n) := by
  rw [boolean_formula.map, boolean_formula.map, boolean_formula.bind_bind_assoc, boolean_formula.bind_bind_assoc]
  congr 1
  funext a
  rw [boolean_formula.bind_atom, ← boolean_formula.map, scalar_map_commutes_with_f s n f hf]

private theorem coeff_vanishes_at_zero (i m : ℕ) : lift_zmod_equidistribution_approximation i m 0 = 0 := by
  funext l
  simp [lift_zmod_equidistribution_approximation]

private theorem locally_eventually (W : filtration_structure_module_map_teichmuller_2 X R τ) (s : sieve_parameter_context) (hn : 0 < R.n) (h0 : good_sequence_properties R τ 0) {q : pair_of_bounded_degree_submodules (triplet_structure integer_sequences)}
    (hq : (q.1.holds_free_lattice_evaluation fun x => x.base_change_data ∧ x.good_sequence_properties R τ) ∧ q.2.holds_free_lattice_evaluation fun x => x.base_change_data ∧ x.good_sequence_properties R τ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ p in R.density_zero_filter_primes, |valued_lattice.rel (W.ev s q.1) (W.ev s q.2) -
      valued_lattice.rel (((q.1.map (move_type.map (lift_zmod_equidistribution_approximation p.1 _))).bind_2 (s.S R.n)).eval (step_construction (W.ζ p) (W.E p) (W.σ p)))
        (((q.2.map (move_type.map (lift_zmod_equidistribution_approximation p.1 _))).bind_2 (s.S R.n)).eval (step_construction (W.ζ p) (W.E p) (W.σ p)))| ≤ δ := by
  have cubic_diophantine_bound_for_helper_fn : ∀ x : boolean_formula (move_type (triplet_structure integer_sequences)), x.holds_free_lattice_evaluation (fun x => x.base_change_data ∧ x.good_sequence_properties R τ) →
      (x.bind_2 (s.S R.n)).holds_free_lattice_evaluation fun a => good_sequence_properties R τ a.y ∧ a.transcendence_setup_transcendence_approximation_main :=
    fun x hx => boolean_formula.holds_free_lattice_evaluation.bind_2 (fun _ ha => s.S_property h0 hn ha) hx
  filter_upwards [Metric.tendsto_nhds.1 (W.red _ _ (cubic_diophantine_bound_for_helper_fn _ hq.1) (cubic_diophantine_bound_for_helper_fn _ hq.2)) δ hδ] with p hp
  rw [Real.dist_eq, sieve_parameter_context.S_map_commutes s R.n _ (coeff_vanishes_at_zero p.1 _), sieve_parameter_context.S_map_commutes s R.n _ (coeff_vanishes_at_zero p.1 _)] at hp
  rw [abs_sub_comm]
  exact hp.le

theorem filtration_structure_module_map_teichmuller_2.approx (W : filtration_structure_module_map_teichmuller_2 X R τ) (hD : equidistribution_property X D) (hn : 0 < R.n) (h0 : good_sequence_properties R τ 0) (𝒲 : List (pair_of_bounded_degree_submodules (triplet_structure integer_sequences)))
    (h_10 : ∀ q ∈ 𝒲, (q.1.holds_free_lattice_evaluation fun x => x.base_change_data ∧ x.good_sequence_properties R τ) ∧ q.2.holds_free_lattice_evaluation fun x => x.base_change_data ∧ x.good_sequence_properties R τ) {η : ℝ} (hη : 0 < η) :
    ∃ s : sieve_parameter_context, ∀ᶠ p in R.density_zero_filter_primes, ∃ ℓ > 0, ∀ q ∈ 𝒲,
      |valued_lattice.rel (W.ev s q.1) (W.ev s q.2) - ℓ * D p.2 R.n (s.N * W.σ p)
        (q.1.map (move_type.map (lift_zmod_equidistribution_approximation p.1 _))) (q.2.map (move_type.map (lift_zmod_equidistribution_approximation p.1 _)))| ≤ η * ℓ := by
  obtain ⟨s, v₀, σ₀, hv₀, hs⟩ := hD R.n 𝒲 (η / 2) hn
    (fun q hq => ⟨(h_10 q hq).1.mono fun _ h => h.1, (h_10 q hq).2.mono fun _ h => h.1⟩) (half_pos hη)
  refine ⟨s, ?_⟩
  have hδ : 0 < η * v₀ / 2 := by positivity
  have box_extension_bound := (Filter.eventually_all_finite 𝒲.finite_toSet).2
    fun q hq => locally_eventually W s hn h0 (h_10 q hq) hδ
  have key : ∀ {a b c ℓ : ℝ}, v₀ ≤ ℓ → |a - b| ≤ η * v₀ / 2 → |b - c| ≤ η / 2 * ℓ → |a - c| ≤ η * ℓ := by
    intro a b c ℓ hℓ hab hbc
    have := abs_sub_le a b c
    have := mul_le_mul_of_nonneg_left hℓ hη.le
    linarith
  filter_upwards [W.ex, W.tower_one_lower_bound.eventually_ge_atTop σ₀, W.small 1, box_extension_bound] with p hex h_det_norm_lower_bound h_j_bound_2 hp
  obtain ⟨boolean_component_weight, hq⟩ :=
    hs p.2 (W.W p.2) (W.ζ p) (W.σ p) (W.E p) (lift_zmod_equidistribution_approximation p.1 _) hex.1 hex.2 h_det_norm_lower_bound (by simpa using h_j_bound_2)
  exact ⟨_, hv₀.trans_le boolean_component_weight, fun q hq' => key boolean_component_weight (hp q hq') (hq q hq')⟩

end entropy_decomposition_determinant.module_map_teichmuller
