module
public import Proofs.abc_conjecture_valuation
import Proofs.hilbert_property_config

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators

noncomputable section

namespace entropy_decomposition_determinant.module_map_teichmuller
open measure_minkowski_constructions

variable {R : ultrafilter_growth_data} {δ : ℝ} {a b c : ℕ → ℕ} (h : diophantine_triple_conditions R δ a b c) {k : natural_params_struct} (hk : k.parameter_constraints_weight_vector_atoms)
  (ha : (transcendental_witness.fin a).depth R < k.nonneg_real_field) (F : factorization_data_structure R k.r₀ a b c)

private def bounded_log_membership (R : ultrafilter_growth_data) (t : ℝ≥0) (u : integer_sequences) : Prop :=
  R.subexponential_growth_ultrafilter_limit_independence u ∧ R.weight_function_sieve_bilinear_intersection_axioms (fun i => Real.log (max 1 |(u i : ℝ)|)) < t

private theorem base_case_measure_bound {t : ℝ≥0} (ht : 0 < t) : bounded_log_membership R t 0 := by
  simpa [bounded_log_membership] using integral_point_to_lattice R (τ := fun _ => t) (fun _ => ht) 0 0

include h in
private theorem depth_implies_measure_bound {t : ℝ≥0} {u : ℕ → ℕ} (hu : ∀ i, 0 < u i ∧ u i ≤ c i) (ht : (transcendental_witness.fin u).depth R < t) :
    bounded_log_membership R t (ring_hom_agreement_on_vanishing_elements u) := by
  obtain ⟨h₁, -, -, h₂⟩ := h.depth_properties_of_bounded_sequence hu
  exact ⟨h₁, h₂ ▸ ht⟩

include h in
private theorem half_lt_implies_measure_bound {t : ℝ≥0} {u : ℕ → ℕ} (hu : ∀ i, 0 < u i ∧ u i ≤ c i) (ht : 1 / 2 < t) :
    bounded_log_membership R t (ring_hom_agreement_on_vanishing_elements u) :=
  depth_implies_measure_bound h hu ((h.depth_properties_of_bounded_sequence hu).2.2.1.trans_lt (by exact_mod_cast ht))

include h in
private theorem vec3_entries_positive_bounded (v : Fin 3) (i : ℕ) : 0 < ![a, b, c] v i ∧ ![a, b, c] v i ≤ c i := by
  have h₁ := h.pos i
  have h₂ := h.add i
  fin_cases v <;> simp <;> omega

include h in
private theorem exp_bound_by_pi (f : F.ι) :
    (∀ i, 0 < F.u f i ∧ F.u f i ≤ c i) ∧ ∀ i, 0 < F.u' f i ∧ F.u' f i ≤ c i := by
  have key : ∀ i, 0 < F.u f i ∧ F.u f i ≤ c i ∧ 0 < F.u' f i ∧ F.u' f i ≤ c i := fun i => by
    obtain ⟨boolean_component_weight, hc⟩ := vec3_entries_positive_bounded h (F.v f) i
    rw [F.eq f i] at boolean_component_weight hc
    have he : F.e f ≠ 0 := by have := (F.he f).1; omega
    have hu' := Nat.pos_of_mul_pos_left boolean_component_weight
    have hu := Nat.pos_of_mul_pos_right boolean_component_weight
    exact ⟨Nat.pos_of_ne_zero fun h₀ => by simp [h₀, he] at hu,
      (Nat.le_self_pow he _).trans ((Nat.le_mul_of_pos_right _ hu').trans hc), hu', (Nat.le_mul_of_pos_left _ hu).trans hc⟩
  exact ⟨fun i => ⟨(key i).1, (key i).2.1⟩, fun i => (key i).2.2⟩

private theorem satisfaction_iff_in {k : natural_params_struct} {x : triplet_structure integer_sequences} (h₀ : bounded_log_membership R k.nonneg_real_field (x 0)) (h₁ : bounded_log_membership R k.transition_from_sum_type (x 1))
    (h₂ : bounded_log_membership R k.nonneg_real_field (x 2)) (h₃ : bounded_log_membership R k.transition_from_sum_type (x 3)) (h₄ : bounded_log_membership R 1 (x 4)) (h₅ : bounded_log_membership R 1 (x 5))
    (h₆ : bounded_log_membership R (3 / 2) (x 6)) : good_sequence_properties R k.τ x := by
  intro l
  fin_cases l
  exacts [h₀, h₁, h₂, h₃, h₄, h₅, h₆]

include h hk ha in
theorem all_cases_satisfy_target : good_sequence_properties R k.τ (z₁ a b) ∧ good_sequence_properties R k.τ (z₂ a b) ∧ (∀ f, good_sequence_properties R k.τ (vector_x a b (F.u f) (F.u' f))) ∧
    ∀ v, good_sequence_properties R k.τ (evaluate_over_D a b (![a, b, c] v)) := by
  have hA : bounded_log_membership R k.nonneg_real_field (ring_hom_agreement_on_vanishing_elements a) := depth_implies_measure_bound h (vec3_entries_positive_bounded h 0) ha
  have hB : bounded_log_membership R k.transition_from_sum_type (ring_hom_agreement_on_vanishing_elements b) := half_lt_implies_measure_bound h (vec3_entries_positive_bounded h 1) hk.transition_from_sum_type.1
  have hb : 0 < k.transition_from_sum_type := lt_trans (by norm_num) hk.transition_from_sum_type.1
  refine ⟨satisfaction_iff_in hA hB (base_case_measure_bound hk.nonneg_real_field.1) (base_case_measure_bound hb) (base_case_measure_bound one_pos) (base_case_measure_bound one_pos)
      (base_case_measure_bound (by norm_num)), satisfaction_iff_in hA hB hA hB (base_case_measure_bound one_pos) (base_case_measure_bound one_pos)
      (base_case_measure_bound (by norm_num)), fun f => ?_, fun v => ?_⟩
  · obtain ⟨hu, hu'⟩ := exp_bound_by_pi h F f
    exact satisfaction_iff_in hA hB (base_case_measure_bound hk.nonneg_real_field.1) (base_case_measure_bound hb) (half_lt_implies_measure_bound h hu (by norm_num))
      (half_lt_implies_measure_bound h hu' (by norm_num)) (half_lt_implies_measure_bound h hu (by norm_num))
  · exact satisfaction_iff_in hA hB hA hB (base_case_measure_bound one_pos) (base_case_measure_bound one_pos) 
      (half_lt_implies_measure_bound h (vec3_entries_positive_bounded h v) (by norm_num))

private theorem sup_satisfies_predicate_iff {α : Type} {q : α → Prop} {x y : boolean_formula α} : (x ⊔ y).holds_free_lattice_evaluation q ↔ x.holds_free_lattice_evaluation q ∧ y.holds_free_lattice_evaluation q := Iff.rfl

private theorem union_coverage_by_cases {P : pair_of_bounded_degree_submodules (triplet_structure integer_sequences) → Prop} (h₁ : ∀ f, 0 < k.g (F.e f) → ∀ q ∈ k.edge_list_f F f, P q)
    (h₂ : ∀ v, ∀ q ∈ k.edge_list_v a b c v, P q) : ∀ q ∈ k.rule_pair_list F, P q := by
  intro q hq
  simp only [natural_params_struct.rule_pair_list, List.mem_append, List.mem_flatMap, Finset.mem_toList, Finset.mem_filter] at hq
  rcases hq with (⟨f, ⟨-, hf⟩, hq⟩ | hq) | hq
  exacts [h₁ f hf q hq, h₂ 1 q hq, h₂ 2 q hq]

include h hk ha in
theorem all_pairs_degree_bounded : ∀ q ∈ k.last_active_index a b :: k.rule_pair_list F,
    (q.1.holds_free_lattice_evaluation fun x => x.base_change_data ∧ x.good_sequence_properties R k.τ) ∧ q.2.holds_free_lattice_evaluation fun x => x.base_change_data ∧ x.good_sequence_properties R k.τ := by
  obtain ⟨h₁, h₂, hf, boolean_component_weight⟩ := all_cases_satisfy_target h hk ha F
  have hθ := hk.θ.le
  have update_fields : ∀ {z T θ}, good_sequence_properties R k.τ z → T.Nonempty → 0 ≤ θ →
      (boolean_formula.atom (move_type.t z T θ)).holds_free_lattice_evaluation fun x : move_type (triplet_structure integer_sequences) => x.base_change_data ∧ x.good_sequence_properties R k.τ :=
    fun hz hT hθ => (boolean_formula.holds_atom _ _).2 ⟨⟨hT, hθ⟩, hz⟩
  have hH : (k.h : boolean_formula (move_type (triplet_structure integer_sequences))).holds_free_lattice_evaluation fun x => x.base_change_data ∧ x.good_sequence_properties R k.τ :=
    (boolean_formula.holds_atom _ _).2 ⟨natural_params_struct.nonnegative_theta_has_hilbert_property hθ, trivial⟩
  have hU := Finset.univ_nonempty (α := Fin 7)
  refine List.forall_mem_cons.2 ⟨⟨update_fields h₂ hU hθ, hk.up_preserves_with_tau R hk.k2_satisfies_weight_vector_atoms⟩, union_coverage_by_cases F (fun f _ q hq => ?_) (fun v q hq => ?_)⟩
  · simp only [natural_params_struct.edge_list_f, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact ⟨update_fields h₁ nonempty_type_x (by linarith), sup_satisfies_predicate_iff.2 ⟨update_fields (hf f) nonempty_type_x (by linarith), hH⟩⟩
    · exact ⟨update_fields (hf f) nonempty_type_x (by linarith), hk.up_preserves_with_tau R (hk.a_components_have_property _ _)⟩
    · exact ⟨update_fields (hf f) nonempty_type_x (by linarith), update_fields (hf f) (Finset.singleton_nonempty _) (by linarith)⟩
  · simp only [natural_params_struct.edge_list_v, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ⟨update_fields h₂ hU hθ, sup_satisfies_predicate_iff.2 ⟨update_fields (boolean_component_weight v) hU (by linarith), hH⟩⟩
    · exact ⟨update_fields (boolean_component_weight v) hU (by linarith), sup_satisfies_predicate_iff.2 ⟨update_fields h₁ nonempty_type_x (by linarith), hH⟩⟩
    · exact ⟨update_fields (boolean_component_weight v) hU (by linarith), hk.up_preserves_with_tau R (hk.d_components_have_property v)⟩
    · exact ⟨update_fields (boolean_component_weight v) hU (by linarith), update_fields (boolean_component_weight v) (Finset.singleton_nonempty _) (by linarith)⟩

variable {D : pairing_on_zmod_type} {p : ℕ} [Fact p.Prime] {N : ℝ} (hF : k.correlation_vanishing_condition D p N) (i : ℕ)

include h hk hF in
private theorem d_vanishes_on_f_family (f : F.ι) (hf : 0 < k.g (F.e f)) : ∀ q ∈ k.edge_list_f F f,
    D p k.n N (q.1.map (move_type.map (lift_zmod_equidistribution_approximation i _))) (q.2.map (move_type.map (lift_zmod_equidistribution_approximation i _))) = 0 := by
  have hθ := hk.θ.le
  intro q hq
  simp only [natural_params_struct.edge_list_f, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact hF.corr_vanishing _ _ one_2 one_2 _ subset_rfl
      (fun l _ hl => by simp only [lift_zmod_equidistribution_approximation, z1_eq_for_small_l a b (F.u f) (F.u' f) hl]) (by linarith)
  · show D p k.n N (.atom (.t (lift_zmod_equidistribution_approximation i _ (vector_x a b (F.u f) (F.u' f))) one_2 (3 * k.θ + k.θ)))
      ((up integer_sequences (k.a (F.v f) (F.e f))).map (move_type.map (lift_zmod_equidistribution_approximation i _))) = 0
    rw [up_map_commutes_with, of_with_factorization i _ (h.add i) (F.eq f i), show 3 * k.θ + k.θ = 4 * k.θ by ring]
    exact hF.correlation_vanishing (F.v f, F.e f) (natural_params_struct.pair_in_types (F.he f) hf) _
  · exact hF.free _ _ {6} one_2 _ (by decide) (fun _ _ => rfl) (by linarith)

include h hk hF in
private theorem d_vanishes_on_v_family (v : Fin 3) : ∀ q ∈ k.edge_list_v a b c v,
    D p k.n N (q.1.map (move_type.map (lift_zmod_equidistribution_approximation i _))) (q.2.map (move_type.map (lift_zmod_equidistribution_approximation i _))) = 0 := by
  have hθ := hk.θ.le
  intro q hq
  simp only [natural_params_struct.edge_list_v, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact hF.corr_vanishing _ _ _ _ _ subset_rfl
      (fun l _ hl => by simp only [lift_zmod_equidistribution_approximation, z2_eq_for_small_l a b (![a, b, c] v) hl]) hθ
  · exact hF.corr_vanishing _ _ one_2 _ _ (Finset.subset_univ _)
      (fun l hl h4 => by simp only [lift_zmod_equidistribution_approximation, eq_z1_for_small_l a b (![a, b, c] v) hl h4]) (by linarith)
  · show D p k.n N (.atom (.t (lift_zmod_equidistribution_approximation i _ (evaluate_over_D a b (![a, b, c] v))) Finset.univ (k.θ + k.θ)))
      ((up integer_sequences (k.d v)).map (move_type.map (lift_zmod_equidistribution_approximation i _))) = 0
    rw [up_map_commutes_with, of_with_cyclic i _ (h.add i) v, show k.θ + k.θ = 2 * k.θ by ring]
    exact hF.corr_vanishing_cond v _
  · exact hF.free _ _ {6} _ _ (Finset.subset_univ _) (fun _ _ => rfl) (by linarith)

include h hk hF in
theorem d_vanishes_on_full_collection : ∀ q ∈ k.rule_pair_list F,
    D p k.n N (q.1.map (move_type.map (lift_zmod_equidistribution_approximation i _))) (q.2.map (move_type.map (lift_zmod_equidistribution_approximation i _))) = 0 :=
  union_coverage_by_cases F (fun f hf => d_vanishes_on_f_family h hk F hF i f hf) (fun v => d_vanishes_on_v_family h hk hF i v)

private theorem zmod_coprime_is_unit {x : ℕ} (hx : ¬ p ∣ x) (n : ℕ) : IsUnit (x : ZMod (p ^ n)) :=
  (ZMod.isUnit_iff_coprime x (p ^ n)).2
    (Nat.Coprime.pow_left n ((Nat.Prime.coprime_iff_not_dvd Fact.out).2 hx)).symm

include h hF in
theorem d_lower_bound_for (hb : ¬ p ∣ b i) (hc : ¬ p ∣ c i) : k.real_to_complex ≤
    D p k.n N ((k.last_active_index a b).1.map (move_type.map (lift_zmod_equidistribution_approximation i _))) ((k.last_active_index a b).2.map (move_type.map (lift_zmod_equidistribution_approximation i _))) := by
  show k.real_to_complex ≤ D p k.n N (.atom (.t (lift_zmod_equidistribution_approximation i _ (z₂ a b)) Finset.univ k.θ)) ((up integer_sequences k.k₂).map (move_type.map (lift_zmod_equidistribution_approximation i _)))
  rw [up_map_commutes_with, of_z2]
  have hab : (a i : ZMod (p ^ k.n)) + b i = (c i : ℕ) := by rw [← h.add i]; push_cast; rfl
  exact hF.unit_sum_condition _ _ (zmod_coprime_is_unit hb k.n) (hab ▸ zmod_coprime_is_unit hc k.n)

end entropy_decomposition_determinant.module_map_teichmuller
