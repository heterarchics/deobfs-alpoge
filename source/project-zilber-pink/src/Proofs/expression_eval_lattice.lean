module
public import Proofs.bounded_log_measure_bound
public import Proofs.tau_property_constructions

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators

noncomputable section

namespace entropy_decomposition_determinant.module_map_teichmuller
open measure_minkowski_constructions

variable {X : root_system_parameters} {R : ultrafilter_growth_data} {δ : ℝ} {a b c : ℕ → ℕ}

section set_indicator_representation
variable {τ : Fin 7 → ℝ≥0} (W : filtration_structure_module_map_teichmuller_2 X R τ) (s : sieve_parameter_context)
private theorem filtration_structure_module_map_teichmuller_2.eval_atom_eq_eval (x : move_type (triplet_structure integer_sequences)) : W.ev s (.atom x) = (s.S R.n x).eval W.val := by
  simp [filtration_structure_module_map_teichmuller_2.ev, boolean_formula.bind_atom]
private theorem filtration_structure_module_map_teichmuller_2.eval_sup_distributes (x y : boolean_formula (move_type (triplet_structure integer_sequences))) : W.ev s (x ⊔ y) = W.ev s x ⊔ W.ev s y := by
  simp [filtration_structure_module_map_teichmuller_2.ev, boolean_formula.bind_sup, boolean_formula.eval_sup]

private theorem filtration_structure_module_map_teichmuller_2.eval_up_int (x : boolean_formula (move_type (triplet_structure ℤ))) :
    W.ev s (up _ x) = x.eval fun a => W.ev s (.atom (a.map fun z l => (z l : integer_sequences))) := by
  simp [filtration_structure_module_map_teichmuller_2.ev, up, boolean_formula.eval_bind_eval, boolean_formula.divisibility_map_eval_commutes, boolean_formula.bind_atom]; rfl
private theorem filtration_structure_module_map_teichmuller_2.eval_up_inf_distributes (x y : boolean_formula (move_type (triplet_structure ℤ))) :
    W.ev s (up _ (x ⊓ y)) = W.ev s (up _ x) ⊓ W.ev s (up _ y) := by
  simp only [filtration_structure_module_map_teichmuller_2.eval_up_int, boolean_formula.eval_inf]
private theorem filtration_structure_module_map_teichmuller_2.eval_up_sup_distributes (x y : boolean_formula (move_type (triplet_structure ℤ))) :
    W.ev s (up _ (x ⊔ y)) = W.ev s (up _ x) ⊔ W.ev s (up _ y) := by
  simp only [filtration_structure_module_map_teichmuller_2.eval_up_int, boolean_formula.eval_sup]
private theorem up_atom_c_idempotent (ω : Fin 7 → ℝ≥0) (γ : ℝ) : up integer_sequences (.atom (.c ω γ)) = .atom (.c ω γ) := rfl
private theorem up_t_atom (γ : ℝ) : up integer_sequences (natural_params_struct.o γ) = .atom (.t 0 {6} γ) := by
  show boolean_formula.atom (move_type.t (fun l => ((0 : triplet_structure ℤ) l : integer_sequences)) {6} γ) = _
  congr

private theorem filtration_structure_module_map_teichmuller_2.eval_bounds (x₀ : boolean_formula (move_type (triplet_structure ℤ))) (l : List (boolean_formula (move_type (triplet_structure ℤ)))) :
    W.ev s (up _ x₀) ≤ W.ev s (up _ (.supList x₀ l)) ∧ ∀ x ∈ l, W.ev s (up _ x) ≤ W.ev s (up _ (.supList x₀ l)) := by
  simp only [filtration_structure_module_map_teichmuller_2.eval_up_int]; exact (boolean_formula.cons_eval_le_iff_free_lattice_evaluation_3 _).1 le_rfl

private theorem filtration_structure_module_map_teichmuller_2.eval_M_le_val (t : partition_block R.n → ℝ≥0) : (s.M R.n).eval W.val ≤ W.val ⟨0, 0, t, 0⟩ := by
  simp only [sieve_parameter_context.M]
  refine W.corner t _ fun β => (((boolean_formula.append_eval_ge_iff W.val).1 le_rfl).2 _
    (List.mem_map.2 ⟨β, Finset.mem_toList.2 (Finset.mem_univ β), rfl⟩)).trans ?_
  rw [boolean_formula.eval_inf, boolean_formula.eval_atom, boolean_formula.eval_atom]; exact inf_le_right

private def is_good_element_predicate {n : ℕ} (x : step_data_transference_main (triplet_structure integer_sequences) n) : Prop := x.y = 0 ∧ x.s ≤ x.t ∧ x.transcendence_setup_transcendence_approximation_main
private theorem membership_of_meet {α : Type} (q : α → Prop) (x y : boolean_formula α) : (x ⊓ y).holds_free_lattice_evaluation q ↔ x.holds_free_lattice_evaluation q ∧ y.holds_free_lattice_evaluation q := Iff.rfl
private theorem scaled_element_is_good_module_map_teichmuller {n : ℕ} (β : partition_block n) (α : ℝ) : is_good_element_predicate (sieve_parameter_context.atom_2 n β α : step_data_transference_main (triplet_structure integer_sequences) n) :=
  ⟨rfl, le_rfl, .inl fun h => by simpa [sieve_parameter_context.atom_2] using congrFun h β⟩
private theorem dep_surjective_index {n : ℕ} (hn : 0 < n) (l : Fin 7) : ∃ β : partition_block n, β.b_matrix_equality_from_gamma = l := by
  cases l using Fin.lastCases with
  | last => exact ⟨none, rfl⟩
  | cast i => exact ⟨some (i, ⟨0, hn⟩), rfl⟩
private theorem weighted_element_is_good {n : ℕ} (hn : 0 < n) {ω : Fin 7 → ℝ≥0} (hω : ω ≠ 0) (γ : ℝ) :
    is_good_element_predicate (s.predicate_monotone_in_radius_v2 n ω γ : step_data_transference_main (triplet_structure integer_sequences) n) := by
  obtain ⟨l, hl⟩ := Function.ne_iff.1 hω
  obtain ⟨β, rfl⟩ := dep_surjective_index hn l
  exact ⟨rfl, zero_le, .inr fun h => hl (by simpa [sieve_parameter_context.predicate_monotone_in_radius_v2] using congrFun h β)⟩
private theorem M_is_good (n : ℕ) : (s.M n : boolean_formula (step_data_transference_main (triplet_structure integer_sequences) n)).holds_free_lattice_evaluation is_good_element_predicate := by
  simp only [sieve_parameter_context.M, boolean_formula.append_predicate_iff, boolean_formula.holds_atom, List.mem_map, Finset.mem_toList]
  refine ⟨scaled_element_is_good_module_map_teichmuller _ _, ?_⟩
  rintro _ ⟨β, -, rfl⟩
  exact ⟨scaled_element_is_good_module_map_teichmuller _ _, rfl, zero_le, .inr fun h => by simpa using congrFun h β⟩
private theorem v_is_good {n : ℕ} (hn : 0 < n) : (s.main_hypotheses_bundle_automorphic_transfer_framework_2 n : boolean_formula (step_data_transference_main (triplet_structure integer_sequences) n)).holds_free_lattice_evaluation is_good_element_predicate := by
  refine (membership_of_meet _ _ _).2 ⟨M_is_good s n, ?_⟩
  simp only [boolean_formula.list_operation_preserves_predicate, boolean_formula.holds_atom, List.mem_map, Finset.mem_toList]
  exact ⟨weighted_element_is_good s hn one_ne_zero 1, by rintro _ ⟨β, -, rfl⟩; exact scaled_element_is_good_module_map_teichmuller _ _⟩

private theorem filtration_structure_module_map_teichmuller_2.eval_mem_tight {z} (hz : good_sequence_properties R τ z) {x : boolean_formula (step_data_transference_main (triplet_structure integer_sequences) R.n)} (hx : x.holds_free_lattice_evaluation is_good_element_predicate) :
    x.eval W.val ∈ W.Tight z := by
  refine boolean_formula.holds_free_lattice_evaluation.eval2_mv_poly_in_S W.val (W.tight_sup_closed z hz) (W.inf_closed_tight z hz) (hx.mono ?_)
  rintro ⟨y, s, t, β⟩ ⟨rfl, hst, hp⟩
  have := W.val_x_in ⟨z, s, t, β⟩ hz hp
  rwa [W.val_inv z s t β hz hst] at this
private theorem filtration_structure_module_map_teichmuller_2.val_mem_tight (hn : 0 < R.n) {z} (hz : good_sequence_properties R τ z) {T : Finset (Fin 7)} (hT : T.Nonempty) (θ : ℝ) :
    W.val (s.Z_satisfies_relation R.n z T θ) ∈ W.Tight z := by
  obtain ⟨l, hl⟩ := hT
  obtain ⟨β, hβ⟩ := dep_surjective_index hn l
  exact W.val_x_in (s.Z_satisfies_relation R.n z T θ) hz (.inl fun h => by simpa [sieve_parameter_context.Z_satisfies_relation, hβ, hl] using congrFun h β)
private theorem at_zero_holds (hτ : ∀ l, 0 < τ l) : good_sequence_properties R τ 0 := by
  convert integral_point_to_lattice R hτ 0 using 1

variable {W} {u : ℕ → ℕ} {g : ℝ} (hu : (transcendental_witness.fin u).base_change_data R) (hg : 0 ≤ g)
include hu hg

private theorem filtration_structure_module_map_teichmuller_2.antitone_left {S S' : W.𝔏} (h : S ≤ S') : W.fintype_index u g S S' ≤ 0 :=
  (W.upper_bound_depth_rel u g S S' hu hg).trans (by rw [valued_lattice.rel_zero_of_le h, mul_zero])

end set_indicator_representation

section
variable {τ : Fin 7 → ℝ≥0} (W : filtration_structure_module_map_teichmuller_2 X R τ) (s : sieve_parameter_context) (hτ : ∀ l, 0 < τ l) (hn : 0 < R.n)
include hτ hn

set_option linter.unusedSectionVars false in
theorem filtration_structure_module_map_teichmuller_2.atom_t_in_tight_set {z} (hz : good_sequence_properties R τ z) {T : Finset (Fin 7)} (hT : T.Nonempty) (θ : ℝ) :
    W.ev s (.atom (.t z T θ)) ∈ W.Tight z := by
  rw [W.eval_atom_eq_eval]; simp only [sieve_parameter_context.S, boolean_formula.eval_sup, boolean_formula.eval_inf, boolean_formula.eval_atom]
  exact W.tight_sup_closed z hz _ (W.inf_closed_tight z hz _ (W.eval_mem_tight hz (M_is_good s _)) _ (W.val_mem_tight s hn hz hT θ)) _
    (W.eval_mem_tight hz (v_is_good s hn))

set_option linter.unusedSectionVars false in
theorem filtration_structure_module_map_teichmuller_2.atom_c_in_tight_set {z} (hz : good_sequence_properties R τ z) {ω : Fin 7 → ℝ≥0} (hω : ω ≠ 0) (γ : ℝ) :
    W.ev s (.atom (.c ω γ)) ∈ W.Tight z := by
  rw [W.eval_atom_eq_eval]; simp only [sieve_parameter_context.S, boolean_formula.eval_sup, boolean_formula.eval_inf, boolean_formula.eval_atom]
  exact W.tight_sup_closed z hz _ (W.inf_closed_tight z hz _ (W.eval_mem_tight hz (M_is_good s _)) _
    (W.eval_mem_tight (x := .atom _) hz (weighted_element_is_good s hn hω γ))) _ (W.eval_mem_tight hz (v_is_good s hn))

theorem filtration_structure_module_map_teichmuller_2.up_integer_in_tight_zero {x : boolean_formula (move_type (triplet_structure ℤ))} (hx : x.holds_free_lattice_evaluation move_type.base_change_data) : W.ev s (up _ x) ∈ W.Tight 0 := by
  have h0 : good_sequence_properties R τ 0 := at_zero_holds hτ
  rw [W.eval_up_int]
  refine boolean_formula.holds_free_lattice_evaluation.eval2_mv_poly_in_S _ (W.tight_sup_closed 0 h0) (W.inf_closed_tight 0 h0) (hx.mono ?_)
  rintro (⟨y, T, θ⟩ | ⟨ω, γ⟩) h
  · have := W.atom_t_in_tight_set s hτ hn (integral_point_to_lattice R hτ y) h.1 θ
    rwa [W.int_coe_eq_zero] at this
  · obtain ⟨l, hl⟩ := h.2.1
    exact W.atom_c_in_tight_set s hτ hn h0 (fun h' => by simp [h'] at hl) γ

theorem filtration_structure_module_map_teichmuller_2.atom_bound {u g z} (θ : ℝ) (hu : (transcendental_witness.fin u).base_change_data R) (hd : 0 < (transcendental_witness.fin u).depth R)
    (h2 : 2 * (transcendental_witness.fin u).depth R < τ 6) (hg : 0 ≤ g) (hz : good_sequence_properties R τ z) (e : z 6 = ring_hom_agreement_on_vanishing_elements u) :
    W.fintype_index u (g * s.N) (W.ev s (.atom (.t z {6} θ))) (W.ev s (up _ (natural_params_struct.o (g + θ)))) ≤ 0 := by
  have h0 : good_sequence_properties R τ 0 := at_zero_holds hτ
  have hg' : 0 ≤ g * s.N := mul_nonneg hg s.ratio_pos_x.le
  have nonzero_weight_existence_main_implication_chains_2 : (s.Z_satisfies_relation R.n (0 : triplet_structure integer_sequences) {6} (g + θ)) =
      ⟨0, (s.Z_satisfies_relation R.n z {6} θ).s, 0, (s.Z_satisfies_relation R.n z {6} θ).β - g * s.N⟩ := by
    simp only [sieve_parameter_context.Z_satisfies_relation, step_data_transference_main.mk.injEq, true_and]; ring
  have hcon := W.con u (g * s.N) z (s.Z_satisfies_relation R.n z {6} θ).s (s.Z_satisfies_relation R.n z {6} θ).β hu hd h2 hg' hz e
    (fun b => by simp [sieve_parameter_context.Z_satisfies_relation])
  rw [← nonzero_weight_existence_main_implication_chains_2] at hcon
  rw [up_t_atom, W.eval_atom_eq_eval, W.eval_atom_eq_eval]; simp only [sieve_parameter_context.S, boolean_formula.eval_sup, boolean_formula.eval_inf, boolean_formula.eval_atom]
  set M := (s.M R.n).eval W.val
  set O := (s.main_hypotheses_bundle_automorphic_transfer_framework_2 R.n).eval W.val
  set A := W.val (s.Z_satisfies_relation R.n z {6} θ)
  set B := W.val (s.Z_satisfies_relation R.n (0 : triplet_structure integer_sequences) {6} (g + θ))
  have M_component : ∀ z, good_sequence_properties R τ z → M ∈ W.Tight z := fun z hz => W.eval_mem_tight hz (M_is_good s _)
  have commuting_subalgebra_def : A ∈ W.Tight z := W.val_mem_tight s hn hz (Finset.singleton_nonempty 6) θ
  have auxiliary_expr_a23 : B ∈ W.Tight 0 := W.val_mem_tight s hn h0 (Finset.singleton_nonempty 6) _
  have matrix_right_inverse := W.sup_subadditive_sieve_tower_construction u _ z (M ⊓ B ⊔ O) hu hg' hz _ (W.inf_closed_tight z hz _ (M_component z hz) _ commuting_subalgebra_def) _ (W.eval_mem_tight hz (v_is_good s hn))
  have matrix_left_inverse := filtration_structure_module_map_teichmuller_2.antitone_left hu hg' (le_sup_right : O ≤ M ⊓ B ⊔ O)
  have unit_shift_lemma := W.triangle_inequality_sieve_tower_construction_3 u _ (M ⊓ A) (M ⊓ B) (M ⊓ B ⊔ O) hu hg'
  have pair_four_eq_neg_2 := filtration_structure_module_map_teichmuller_2.antitone_left hu hg' (le_sup_left : M ⊓ B ≤ M ⊓ B ⊔ O)
  have K_difference_in_span := W.inf_subadditive_sieve_tower_construction u _ 0 (M ⊓ A) hu hg' h0 _ (M_component 0 h0) _ auxiliary_expr_a23
  have bounded_isotropic_set_cardinality := filtration_structure_module_map_teichmuller_2.antitone_left hu hg' (inf_le_left : M ⊓ A ≤ M)
  have ackermann_7_realization := W.triangle_inequality_sieve_tower_construction_3 u _ (M ⊓ A) A B hu hg'
  have ackermann_8_realization := filtration_structure_module_map_teichmuller_2.antitone_left hu hg' (inf_le_right : M ⊓ A ≤ A)
  have phi_vanishes_on_const : W.fintype_index u (g * s.N) A B ≤ 0 := hcon
  linarith

omit hτ hn in
theorem filtration_structure_module_map_teichmuller_2.eval_le_M_eval (x : boolean_formula (move_type (triplet_structure integer_sequences))) : W.ev s x ≤ (s.M R.n).eval W.val := by
  have hO : (s.main_hypotheses_bundle_automorphic_transfer_framework_2 R.n).eval W.val ≤ (s.M R.n).eval W.val := by
    simp only [sieve_parameter_context.main_hypotheses_bundle_automorphic_transfer_framework_2, boolean_formula.eval_inf]; exact inf_le_left
  induction x with
  | atom a =>
    rw [W.eval_atom_eq_eval]
    cases a <;> simp only [sieve_parameter_context.S, boolean_formula.eval_sup, boolean_formula.eval_inf, boolean_formula.eval_atom] <;> exact sup_le inf_le_left hO
  | sup x y hx hy => exact (W.eval_sup_distributes s x y).trans_le (sup_le hx hy)
  | inf x y hx hy =>
    have e : W.ev s (x ⊓ y) = W.ev s x ⊓ W.ev s y := by simp [filtration_structure_module_map_teichmuller_2.ev, boolean_formula.bind_inf, boolean_formula.eval_inf]
    exact e.trans_le (inf_le_of_left_le hx)

private theorem filtration_structure_module_map_teichmuller_2.valuation_subring_from_prime_ideal_valuation_galois_descent {u g z} (θ : ℝ) (hu : (transcendental_witness.fin u).base_change_data R) (hd : 0 < (transcendental_witness.fin u).depth R)
    (h2 : 2 * (transcendental_witness.fin u).depth R < τ 6) (hg : 0 ≤ g) (hz : good_sequence_properties R τ z) (e : z 6 = ring_hom_agreement_on_vanishing_elements u) {S S' H P K : W.𝔏} {r ρ : ℝ}
    (tsum_power_series : S' ∈ W.Tight z) (quadruple_a_plus_eight_b_plus_five : H ∈ W.Tight z) (eval_zero_iff : P ∈ W.Tight 0) (h₁ : valued_lattice.rel S (S' ⊔ H) ≤ r)
    (h₂ : valued_lattice.rel S' P ≤ ρ) (h₃ : valued_lattice.rel S' (W.ev s (.atom (.t z {6} θ))) ≤ r) (tensor_extension_with_matrix_compatibility : H ≤ K)
    (good_data : P ⊓ W.ev s (up _ (natural_params_struct.o (g + θ))) ≤ K) :
    W.fintype_index u (g * s.N) S K ≤ (transcendental_witness.fin u).depth R * (g * s.N) * (2 * r + ρ) := by
  have h0 : good_sequence_properties R τ 0 := at_zero_holds hτ
  have hg' : 0 ≤ g * s.N := mul_nonneg hg s.ratio_pos_x.le
  have moller_character_formula : 0 ≤ (transcendental_witness.fin u).depth R * (g * s.N) := mul_nonneg hd.le hg'
  set T := W.ev s (.atom (.t z {6} θ))
  set O := W.ev s (up _ (natural_params_struct.o (g + θ)))
  have h_flat_case_cond : O ∈ W.Tight 0 := by
    simp only [O, up_t_atom]; exact W.atom_t_in_tight_set s hτ hn h0 (Finset.singleton_nonempty 6) _
  have b : ∀ {X Y : W.𝔏} {t : ℝ}, valued_lattice.rel X Y ≤ t → W.fintype_index u (g * s.N) X Y ≤ (transcendental_witness.fin u).depth R * (g * s.N) * t :=
    fun h => (W.upper_bound_depth_rel u _ _ _ hu hg').trans (mul_le_mul_of_nonneg_left h moller_character_formula)
  have matrix_right_inverse := W.triangle_inequality_sieve_tower_construction_3 u _ S (S' ⊔ H) K hu hg'
  have matrix_left_inverse := W.sup_subadditive_sieve_tower_construction u _ z K hu hg' hz _ tsum_power_series _ quadruple_a_plus_eight_b_plus_five
  have unit_shift_lemma := filtration_structure_module_map_teichmuller_2.antitone_left hu hg' tensor_extension_with_matrix_compatibility
  have pair_four_eq_neg_2 := W.triangle_inequality_sieve_tower_construction_3 u _ S' (P ⊓ O) K hu hg'
  have K_difference_in_span := filtration_structure_module_map_teichmuller_2.antitone_left hu hg' good_data
  have bounded_isotropic_set_cardinality := W.inf_subadditive_sieve_tower_construction u _ 0 S' hu hg' h0 _ eval_zero_iff _ h_flat_case_cond
  have ackermann_7_realization := W.triangle_inequality_sieve_tower_construction_3 u _ S' T O hu hg'
  have ackermann_8_realization := W.atom_bound s hτ hn θ hu hd h2 hg hz e
  have := b h₁; have := b h₂; have := b h₃
  linarith

omit hτ hn in
private theorem filtration_structure_module_map_teichmuller_2.pairwise_relation_bound {ι : Type} [Fintype ι] {u : ι → ℕ → ℕ} {g : ι → ℝ} {z} {ω : Fin 7 → ℝ≥0} {γ ρ : ℝ}
    {x y : boolean_formula (move_type (triplet_structure integer_sequences))} (hu : ∀ f, (transcendental_witness.fin (u f)).base_change_data R ∧ 0 ≤ g f)
    (disjoint_spans_preserved : Pairwise fun f f' => (transcendental_witness.fin (u f)).places_are_coprime R (.fin (u f'))) (hz : good_sequence_properties R τ z)
    (hω : ∀ l, ω l = τ l ∨ ω l = 0 ∧ z l = 0) (omega_ne_zero_x : ω ≠ 0) (h_gamma_nonneg : 0 ≤ γ) (hγ : γ < ∑ f, (transcendental_witness.fin (u f)).depth R * g f)
    (commutator_defect_with_ab : W.ev s x ∈ W.Tight z) (ty : W.ev s y ∈ W.Tight 0) (cut : W.ev s (.atom (.c ω γ)) ≤ W.ev s y)
    (card_bound_option : ∀ f, W.fintype_index (u f) (g f * s.N) (W.ev s x) (W.ev s y) ≤ (transcendental_witness.fin (u f)).depth R * (g f * s.N) * ρ) :
    valued_lattice.rel (W.ev s x) (W.ev s y) ≤
      (∑ f, (transcendental_witness.fin (u f)).depth R * g f) / (∑ f, (transcendental_witness.fin (u f)).depth R * g f - γ) * ρ := by
  set D := ∑ f, (transcendental_witness.fin (u f)).depth R * g f
  have hN := s.ratio_pos_x
  have h_k_g_snd : (W.ev s x ⊔ W.ev s y) ⊓ W.val ⟨0, 0, fun β => ω β.b_matrix_equality_from_gamma, γ * s.N⟩ ≤ W.ev s y := by
    refine le_trans ?_ cut
    rw [W.eval_atom_eq_eval]; simp only [sieve_parameter_context.S, boolean_formula.eval_sup, boolean_formula.eval_inf, boolean_formula.eval_atom]
    exact le_sup_of_le_left (inf_le_inf_right _ (sup_le (W.eval_le_M_eval s x) (W.eval_le_M_eval s y)))
  have key := W.sum_lower_bound_sieve_tower_construction_3 u (fun f => g f * s.N) z ω (γ * s.N) (W.ev s x) (W.ev s y)
    (fun f => ⟨(hu f).1, mul_nonneg (hu f).2 hN.le⟩) disjoint_spans_preserved hz hω omega_ne_zero_x (mul_nonneg h_gamma_nonneg hN.le) commutator_defect_with_ab ty
    ((W.eval_le_M_eval s x).trans (W.eval_M_le_val s _)) h_k_g_snd
  have hsum : ∑ f, (transcendental_witness.fin (u f)).depth R * (g f * s.N) = D * s.N := by
    simp only [D, Finset.sum_mul]; exact Finset.sum_congr rfl fun f _ => by ring
  have bound_monotone_exponent : ∑ f, W.fintype_index (u f) (g f * s.N) (W.ev s x) (W.ev s y) ≤ D * s.N * ρ := by
    calc _ ≤ ∑ f, (transcendental_witness.fin (u f)).depth R * (g f * s.N) * ρ := Finset.sum_le_sum fun f _ => card_bound_option f
      _ = D * s.N * ρ := by rw [← Finset.sum_mul, hsum]
  rw [hsum] at key
  have hk := key.trans bound_monotone_exponent
  rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
  exact le_of_mul_le_mul_right (by linarith) hN

end

section evaluation_continuity_factorization
variable {k : natural_params_struct} (hk : k.parameter_constraints_weight_vector_atoms)
include hk
omit hk in
private theorem nonempty_type_x : one_2.Nonempty := ⟨0, by simp [one_2]⟩
omit hk in
private theorem iff_t {z : triplet_structure ℤ} {T : Finset (Fin 7)} (hT : T.Nonempty) {θ : ℝ} (h : 0 ≤ θ) :
    (boolean_formula.atom (move_type.t z T θ)).holds_free_lattice_evaluation move_type.base_change_data := ⟨hT, h⟩
private theorem h_satisfies : (k.h (V := triplet_structure ℤ)).holds_free_lattice_evaluation move_type.base_change_data :=
  ⟨fun l => by fin_cases l <;> simp [natural_params_struct.default_weight_vector], ⟨4, by norm_num [natural_params_struct.default_weight_vector]⟩, hk.θ.le⟩
private theorem a_satisfies (v : Fin 3) (e : ℕ) : (k.a v e).holds_free_lattice_evaluation move_type.base_change_data := by
  simp only [natural_params_struct.a, boolean_formula.list_operation_preserves_predicate, List.mem_map]
  refine ⟨iff_t nonempty_type_x (by linarith [hk.θ]), ?_⟩
  rintro _ ⟨z, -, rfl⟩; exact iff_t nonempty_type_x (by linarith [hk.θ])
private theorem d_satisfies (v : Fin 3) : (k.d v).holds_free_lattice_evaluation move_type.base_change_data := by
  simp only [natural_params_struct.d, boolean_formula.list_operation_preserves_predicate, List.mem_map]
  refine ⟨iff_t Finset.univ_nonempty (by linarith [hk.θ]), ?_⟩
  rintro _ ⟨z, -, rfl⟩; exact iff_t Finset.univ_nonempty (by linarith [hk.θ])
private theorem k1_satisfies_module_map_teichmuller : k.k₁.holds_free_lattice_evaluation move_type.base_change_data := by
  simp only [natural_params_struct.k₁, boolean_formula.list_operation_preserves_predicate, List.mem_map, Finset.mem_toList]
  refine ⟨⟨h_satisfies hk, fun l => by fin_cases l <;> simp [natural_params_struct.w₁, hk.nonneg_real_field.2, hk.transition_from_sum_type.2], ⟨1, by simpa [natural_params_struct.w₁] using hk.transition_from_sum_type.1.le⟩,
    hk.γ₁⟩, ?_⟩
  rintro _ ⟨q, hq, rfl⟩
  have := (Finset.mem_filter.1 hq).2
  exact ⟨a_satisfies hk _ _, iff_t (Finset.singleton_nonempty 6) (by linarith [hk.θ])⟩
private theorem k2_satisfies_module_map_teichmuller : k.k₂.holds_free_lattice_evaluation move_type.base_change_data := by
  simp only [natural_params_struct.k₂, boolean_formula.list_operation_preserves_predicate, List.mem_map]
  refine ⟨⟨h_satisfies hk, fun l => by fin_cases l <;> simp [natural_params_struct.w₂, hk.nonneg_real_field.2, hk.transition_from_sum_type.2], ⟨1, by simpa [natural_params_struct.w₂] using hk.transition_from_sum_type.1.le⟩,
    hk.γ₂.1⟩, ?_⟩
  rintro _ ⟨v, -, rfl⟩
  exact ⟨⟨k1_satisfies_module_map_teichmuller hk, d_satisfies hk v⟩, iff_t (Finset.singleton_nonempty 6) (by linarith [hk.θ, hk.γ₂.1, hk.γ₂.2])⟩
private theorem tau_positive (l : Fin 7) : 0 < k.τ l := by
  have := hk.nonneg_real_field.1; have := hk.transition_from_sum_type.1
  fin_cases l <;> simp [natural_params_struct.τ] <;> first | assumption | exact lt_trans (by norm_num : (0 : ℝ≥0) < 1 / 2) ‹_›
omit hk in
private theorem tau_six_equals_three_half : (k.τ 6 : ℝ) = 3 / 2 := by norm_num [natural_params_struct.τ]
omit hk in
private theorem default_weight_vector_nonzero : natural_params_struct.default_weight_vector ≠ 0 := fun h => by simpa [natural_params_struct.default_weight_vector] using congrFun h 4
private theorem weight_one_nonzero : k.w₁ ≠ 0 := fun h => by
  have := hk.transition_from_sum_type.1; have h1 := congrFun h 1; simp [natural_params_struct.w₁] at h1; simp [h1] at this
private theorem weight_two_nonzero : k.w₂ ≠ 0 := fun h => by
  have := hk.transition_from_sum_type.1; have h1 := congrFun h 1; simp [natural_params_struct.w₂] at h1; simp [h1] at this

end evaluation_continuity_factorization

section theta_kernel_operator_norm
variable {τ : Fin 7 → ℝ≥0} (W : filtration_structure_module_map_teichmuller_2 X R τ) (s : sieve_parameter_context) (k : natural_params_struct)

private theorem filtration_structure_module_map_teichmuller_2.k1_bound_and_type_intersection : W.ev s k.h ⊔ W.ev s (.atom (.c k.w₁ k.γ₁)) ≤ W.ev s (up _ k.k₁) ∧ ∀ q ∈ k.types,
    W.ev s (up _ (k.a q.1 q.2)) ⊓ W.ev s (up _ (natural_params_struct.o (k.g q.2 + 4 * k.θ))) ≤ W.ev s (up _ k.k₁) := by
  have := W.eval_bounds s (k.h ⊔ .atom (.c k.w₁ k.γ₁))
    (k.types.toList.map fun q => k.a q.1 q.2 ⊓ natural_params_struct.o (k.g q.2 + 4 * k.θ))
  refine ⟨by have h1 := this.1; rw [filtration_structure_module_map_teichmuller_2.eval_up_sup_distributes] at h1; exact h1, fun q hq => ?_⟩
  have := this.2 _ (List.mem_map.2 ⟨q, Finset.mem_toList.2 hq, rfl⟩)
  rwa [filtration_structure_module_map_teichmuller_2.eval_up_inf_distributes] at this

private theorem filtration_structure_module_map_teichmuller_2.k2_bound_and_type_intersection : W.ev s k.h ⊔ W.ev s (.atom (.c k.w₂ k.γ₂)) ≤ W.ev s (up _ k.k₂) ∧ ∀ v ∈ [(1 : Fin 3), 2],
    W.ev s (up _ (k.k₁ ⊓ k.d v)) ⊓ W.ev s (up _ (natural_params_struct.o (k.g₂ + 2 * k.θ))) ≤ W.ev s (up _ k.k₂) := by
  have := W.eval_bounds s (k.h ⊔ .atom (.c k.w₂ k.γ₂))
    ([(1 : Fin 3), 2].map fun v => k.k₁ ⊓ k.d v ⊓ natural_params_struct.o (k.g₂ + 2 * k.θ))
  refine ⟨by have h1 := this.1; rw [filtration_structure_module_map_teichmuller_2.eval_up_sup_distributes] at h1; exact h1, fun v boolean_component_weight => ?_⟩
  have := this.2 _ (List.mem_map.2 ⟨v, boolean_component_weight, rfl⟩)
  rwa [filtration_structure_module_map_teichmuller_2.eval_up_inf_distributes] at this

end theta_kernel_operator_norm

private theorem factorization_data_structure.u_bounded_between_zero_and_c (h : diophantine_triple_conditions R δ a b c) {r₀ : ℕ} (F : factorization_data_structure R r₀ a b c) (f : F.ι) (i : ℕ) :
    0 < F.u f i ∧ F.u f i ≤ c i := by
  have key : ∀ v : Fin 3, 0 < ![a, b, c] v i ∧ ![a, b, c] v i ≤ c i := by
    have := h.pos i; have := h.add i
    intro v; fin_cases v <;> simp <;> omega
  obtain ⟨hp, hle⟩ := key (F.v f)
  rw [F.eq f i] at hp hle
  have he := (F.he f).1
  have hu : 0 < F.u f i := Nat.pos_of_ne_zero fun h0 => by rw [h0, zero_pow (by omega), zero_mul] at hp; omega
  have hu' : 0 < F.u' f i := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hp; omega
  refine ⟨hu, le_trans ?_ hle⟩
  calc F.u f i ≤ F.u f i ^ F.e f := Nat.le_self_pow (by omega) _
    _ ≤ _ := Nat.le_mul_of_pos_right _ hu'

variable (h : diophantine_triple_conditions R δ a b c) {k : natural_params_struct} (hk : k.parameter_constraints_weight_vector_atoms) (ha : (transcendental_witness.fin a).depth R < k.nonneg_real_field) (F : factorization_data_structure R k.r₀ a b c)
  (hn : 0 < R.n) (W : filtration_structure_module_map_teichmuller_2 X R k.τ)
include h hk ha hn

theorem s1_k1_lipschitz_bound (hγ : k.γ₁ < ∑ f, (transcendental_witness.fin (F.u f)).depth R * k.g (F.e f)) : ∃ C ≥ 0, ∀ (s : sieve_parameter_context) (r : ℝ), 0 ≤ r →
    (∀ q ∈ k.rule_pair_list F, valued_lattice.rel (W.ev s q.1) (W.ev s q.2) ≤ r) →
    valued_lattice.rel (W.ev s (k.S₁ a b)) (W.ev s (up _ k.k₁)) ≤ C * r := by
  have hτ := tau_positive hk
  obtain ⟨h₁, -, hf, -⟩ := all_cases_satisfy_target h hk ha F
  set g' : F.ι → ℝ := fun f => max (k.g (F.e f)) 0
  set D := ∑ f, (transcendental_witness.fin (F.u f)).depth R * g' f
  have hD : k.γ₁ < D := hγ.trans_le (Finset.sum_le_sum fun f _ =>
    mul_le_mul_of_nonneg_left (le_max_left _ _) (F.ok f).2.le)
  have := hk.γ₁
  refine ⟨D / (D - k.γ₁) * 3, mul_nonneg (div_nonneg (by linarith) (by linarith)) (by norm_num),
    fun s r _ hq => ?_⟩
  have card_bound_option : ∀ f, W.fintype_index (F.u f) (g' f * s.N) (W.ev s (k.S₁ a b)) (W.ev s (up _ k.k₁)) ≤
      (transcendental_witness.fin (F.u f)).depth R * (g' f * s.N) * (2 * r + r) := by
    intro f
    rcases lt_or_ge 0 (k.g (F.e f)) with hg | hg
    · rw [show g' f = k.g (F.e f) from max_eq_left hg.le]
      have hp : ∀ q ∈ k.edge_list_f F f, valued_lattice.rel (W.ev s q.1) (W.ev s q.2) ≤ r := fun q hq' => hq q (by
        simp only [natural_params_struct.rule_pair_list, List.mem_append, List.mem_flatMap, Finset.mem_toList, Finset.mem_filter]
        exact .inl (.inl ⟨f, ⟨Finset.mem_univ _, hg⟩, hq'⟩))
      have not_indep_x := (h.depth_properties_of_bounded_sequence (factorization_data_structure.u_bounded_between_zero_and_c h F f)).2.2.1
      have hmem : (F.v f, F.e f) ∈ k.types := by simp [natural_params_struct.types, (F.he f).1, (F.he f).2, hg]
      refine W.valuation_subring_from_prime_ideal_valuation_galois_descent s hτ hn (3 * k.θ + k.θ) (F.ok f).1 (F.ok f).2 (by rw [tau_six_equals_three_half]; linarith) hg.le (hf f) rfl
        (S' := W.ev s (.atom (.t (vector_x a b (F.u f) (F.u' f)) one_2 (3 * k.θ + k.θ)))) (H := W.ev s k.h)
        (P := W.ev s (up _ (k.a (F.v f) (F.e f))))
        (W.atom_t_in_tight_set s hτ hn (hf f) nonempty_type_x _) (W.atom_c_in_tight_set s hτ hn (hf f) default_weight_vector_nonzero _)
        (W.up_integer_in_tight_zero s hτ hn (a_satisfies hk _ _)) ?_
        (hp (.atom (.t (vector_x a b (F.u f) (F.u' f)) one_2 (3 * k.θ + k.θ)), up _ (k.a (F.v f) (F.e f))) (by simp [natural_params_struct.edge_list_f]))
        (hp (.atom (.t (vector_x a b (F.u f) (F.u' f)) one_2 (3 * k.θ + k.θ)),
          .atom (.t (vector_x a b (F.u f) (F.u' f)) {6} (3 * k.θ + k.θ))) (by simp [natural_params_struct.edge_list_f]))
        (le_sup_left.trans (W.k1_bound_and_type_intersection s k).1) ?_
      · simpa only [filtration_structure_module_map_teichmuller_2.eval_sup_distributes] using
          hp (k.S₁ a b, .atom (.t (vector_x a b (F.u f) (F.u' f)) one_2 (3 * k.θ + k.θ)) ⊔ k.h) (by simp [natural_params_struct.edge_list_f])
      · rw [show k.g (F.e f) + (3 * k.θ + k.θ) = k.g (F.e f) + 4 * k.θ by ring]
        have h4 := (W.k1_bound_and_type_intersection s k).2 (F.v f, F.e f) hmem
        exact h4
    · rw [show g' f = 0 from max_eq_right hg]; simpa using W.upper_bound_depth_rel (F.u f) 0 (W.ev s (k.S₁ a b)) (W.ev s (up _ k.k₁)) (F.ok f).1 le_rfl
  have hω : ∀ l, k.w₁ l = k.τ l ∨ k.w₁ l = 0 ∧ z₁ a b l = 0 := by
    intro l; fin_cases l <;> simp [natural_params_struct.w₁, natural_params_struct.τ, z₁]
  have := W.pairwise_relation_bound s (u := F.u) (g := g') (fun f => ⟨(F.ok f).1, le_max_right _ _⟩) F.disjoint_spans_preserved h₁ hω (weight_one_nonzero hk) hk.γ₁
    hD (W.atom_t_in_tight_set s hτ hn h₁ nonempty_type_x _) (W.up_integer_in_tight_zero s hτ hn (k1_satisfies_module_map_teichmuller hk))
    (le_sup_right.trans (W.k1_bound_and_type_intersection s k).1) card_bound_option
  calc _ ≤ _ := this
    _ = _ := by ring

theorem lipschitz_bound_module_map_teichmuller {C : ℝ} (hC : 0 ≤ C) : ∃ C' ≥ 0, ∀ (s : sieve_parameter_context) (r : ℝ), 0 ≤ r →
    (∀ q ∈ k.rule_pair_list F, valued_lattice.rel (W.ev s q.1) (W.ev s q.2) ≤ r) →
    valued_lattice.rel (W.ev s (k.S₁ a b)) (W.ev s (up _ k.k₁)) ≤ C * r →
    valued_lattice.rel (W.ev s (k.last_active_index a b).1) (W.ev s (k.last_active_index a b).2) ≤ C' * r := by
  have hτ := tau_positive hk
  obtain ⟨-, h₂, -, boolean_component_weight⟩ := all_cases_satisfy_target h hk ha F
  obtain ⟨term_bwnyyi, factorial_invertible_in_subring_bounded, fourier_transform_sum_b_identity, col_dot_symm, b_c_map⟩ := h.card_bound_option
  have h_gamma_bound_11 := hk.γ₂
  have hg₂ : 0 ≤ k.g₂ := h_gamma_bound_11.1.trans h_gamma_bound_11.2.le
  refine ⟨k.g₂ / (k.g₂ - k.γ₂) * (4 + C), mul_nonneg (div_nonneg hg₂ (by linarith)) (by linarith),
    fun s r _ hq house_one_le_one_house_function_and_theta_polynomials => ?_⟩
  have infinite_place_two_eq_two : ∀ v ∈ [(1 : Fin 3), 2], (transcendental_witness.fin (![a, b, c] v)).base_change_data R → (transcendental_witness.fin (![a, b, c] v)).depth R = 1 / 2 →
      W.fintype_index (![a, b, c] v) (k.g₂ * s.N) (W.ev s (k.S₂ a b)) (W.ev s (up _ k.k₂)) ≤
        (transcendental_witness.fin (![a, b, c] v)).depth R * (k.g₂ * s.N) * (2 * r + (r + C * r + r)) := by
    intro v hv' hu hd
    have hp : ∀ q ∈ k.edge_list_v a b c v, valued_lattice.rel (W.ev s q.1) (W.ev s q.2) ≤ r := fun q hq' => hq q (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv'
      rcases hv' with rfl | rfl <;> simp [natural_params_struct.rule_pair_list, hq'])
    set poly_size_bound : boolean_formula (move_type (triplet_structure integer_sequences)) := .atom (.t (evaluate_over_D a b (![a, b, c] v)) Finset.univ (k.θ + k.θ))
    set T := W.ev s poly_size_bound
    have hK₁ : valued_lattice.rel T (W.ev s (up _ k.k₁)) ≤ r + C * r := by
      have pm_identity : valued_lattice.rel T (W.ev s (k.S₁ a b) ⊔ W.ev s k.h) ≤ r := by
        have := hp (poly_size_bound, .atom (.t (z₁ a b) one_2 (k.θ + k.θ + k.θ)) ⊔ k.h) (by simp [poly_size_bound, natural_params_struct.edge_list_v])
        rwa [filtration_structure_module_map_teichmuller_2.eval_sup_distributes, show k.θ + k.θ + k.θ = 3 * k.θ by ring] at this
      have hh : valued_lattice.rel (W.ev s k.h) (W.ev s (up _ k.k₁)) = 0 :=
        valued_lattice.rel_zero_of_le (le_sup_left.trans (W.k1_bound_and_type_intersection s k).1)
      linarith [valued_lattice.rel_triangle_ineq T (W.ev s (k.S₁ a b) ⊔ W.ev s k.h) (W.ev s (up _ k.k₁)),
        valued_lattice.rel_join_left_subadditive_modular_lattice_metric_3 (W.ev s (k.S₁ a b)) (W.ev s k.h) (W.ev s (up _ k.k₁))]
    refine W.valuation_subring_from_prime_ideal_valuation_galois_descent s hτ hn (k.θ + k.θ) hu (by rw [hd]; norm_num) (by rw [tau_six_equals_three_half, hd]; norm_num) hg₂ (boolean_component_weight v) rfl
      (S' := T) (H := W.ev s k.h) (P := W.ev s (up _ (k.k₁ ⊓ k.d v)))
      (W.atom_t_in_tight_set s hτ hn (boolean_component_weight v) Finset.univ_nonempty _) (W.atom_c_in_tight_set s hτ hn (boolean_component_weight v) default_weight_vector_nonzero _)
      (W.up_integer_in_tight_zero s hτ hn ⟨k1_satisfies_module_map_teichmuller hk, d_satisfies hk v⟩) ?_ ?_
      (hp (poly_size_bound, .atom (.t (evaluate_over_D a b (![a, b, c] v)) {6} (k.θ + k.θ))) (by simp [poly_size_bound, natural_params_struct.edge_list_v]))
      (le_sup_left.trans (W.k2_bound_and_type_intersection s k).1) ?_
    · simpa only [filtration_structure_module_map_teichmuller_2.eval_sup_distributes] using hp (k.S₂ a b, poly_size_bound ⊔ k.h) (by simp [poly_size_bound, natural_params_struct.edge_list_v])
    · rw [filtration_structure_module_map_teichmuller_2.eval_up_inf_distributes]
      linarith [valued_lattice.rel_subadditive_meet T (W.ev s (up _ k.k₁)) (W.ev s (up _ (k.d v))),
        hp (poly_size_bound, up _ (k.d v)) (by simp [poly_size_bound, natural_params_struct.edge_list_v])]
    · rw [show k.g₂ + (k.θ + k.θ) = k.g₂ + 2 * k.θ by ring]
      exact (W.k2_bound_and_type_intersection s k).2 v hv'
  let u : Fin 2 → ℕ → ℕ := ![b, c]
  have hD : ∑ f, (transcendental_witness.fin (u f)).depth R * k.g₂ = k.g₂ := by
    simp [Fin.sum_univ_two, u, fourier_transform_sum_b_identity, col_dot_symm]; ring
  have disjoint_spans_preserved : Pairwise fun f f' : Fin 2 => (transcendental_witness.fin (u f)).places_are_coprime R (.fin (u f')) := by
    have w_fraction_term : (transcendental_witness.fin c).places_are_coprime R (.fin b) := by simp only [transcendental_witness.places_are_coprime] at b_c_map ⊢; exact b_c_map.mono fun i h => h.symm
    intro f f' kernel_nonzero; fin_cases f <;> fin_cases f' <;> simp_all [u]
  have hω : ∀ l, k.w₂ l = k.τ l ∨ k.w₂ l = 0 ∧ z₂ a b l = 0 := by
    intro l; fin_cases l <;> simp [natural_params_struct.w₂, natural_params_struct.τ, z₂]
  have card_bound_option : ∀ f, W.fintype_index (u f) (k.g₂ * s.N) (W.ev s (k.S₂ a b)) (W.ev s (up _ k.k₂)) ≤
      (transcendental_witness.fin (u f)).depth R * (k.g₂ * s.N) * (2 * r + (r + C * r + r)) := by
    intro f; fin_cases f
    · exact infinite_place_two_eq_two 1 (by simp) term_bwnyyi fourier_transform_sum_b_identity
    · exact infinite_place_two_eq_two 2 (by simp) factorial_invertible_in_subring_bounded col_dot_symm
  have := W.pairwise_relation_bound s (u := u) (g := fun _ => k.g₂) (fun f => ⟨by fin_cases f <;> assumption, hg₂⟩) disjoint_spans_preserved h₂ hω
    (weight_two_nonzero hk) h_gamma_bound_11.1 (by rw [hD]; exact h_gamma_bound_11.2) (W.atom_t_in_tight_set s hτ hn h₂ Finset.univ_nonempty _)
    (W.up_integer_in_tight_zero s hτ hn (k2_satisfies_module_map_teichmuller hk)) (le_sup_right.trans (W.k2_bound_and_type_intersection s k).1) card_bound_option
  rw [hD] at this
  calc _ ≤ _ := this
    _ = _ := by ring

end entropy_decomposition_determinant.module_map_teichmuller
