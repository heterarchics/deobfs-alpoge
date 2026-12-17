import Proofs.valuation_covering_conditions
import Proofs.valuation_height_bounds_2
import Proofs.complex_uncountability
set_option autoImplicit false

noncomputable section
namespace transcendence_main_conjectures.computable_transcendence_bounds.W
open MvPolynomial IntermediateField Set Module transcendence_main_conjectures.W
open derivation_approximation_framework (full_diophantine_data cubic_rational_function_identity ht height_pos_derivation_approximation_framework height_monotone_in_family height_attained height_one_le_derivation_approximation_framework)
open reduction_valuation_roth (Over)
open Fintype (card)
open scoped Classical
theorem tower_bound_ordering {a R W B : ℕ → ℕ} (ha : ∀ s, a s ≤ E (100 ^ 1) s) (hR : ∀ s, R s ≤ E (100 ^ 1) s) (hW : ∀ s, W s ≤ E (100 ^ 1) s) (hB : ∀ s, B s ≤ E (100 ^ 5) s) (s : ℕ) :
    ∃ c₁ s₁ s₂ s₃ s₄, (s + 2 + a s) * (a s + 1) = c₁ ∧ s * c₁ + s = s₁ ∧ s + 2 + a s + R s₁ = s₂ ∧ s * (c₁ * (W s₂ + 1)) + s = s₃ ∧ W s₂ + s₃ + R s₃ + 1 = s₄ ∧ B s₄ ≤ E (100 ^ 6) s := by
  refine ⟨_, _, _, _, _, rfl, rfl, rfl, rfl, rfl, ?_⟩
  have box_power : bounded_by_m 7 100 s (a s) := bounded_by_m.mono (ha s)
  have n1 : bounded_by_m 7 102 s (s + 2 + a s) := .add (.step_succ .le_of_le_R) box_power.mono
  have c1 : bounded_by_m 7 103 s ((s + 2 + a s) * (a s + 1)) := .mul n1 (.step_succ box_power.mono)
  generalize (s + 2 + a s) * (a s + 1) = c₁ at c1 ⊢
  have s1 : bounded_by_m 7 105 s (s * c₁ + s) := .add (.mul .le_of_le_R c1) .le_of_le_R
  have r1 : bounded_by_m 7 205 s (R (s * c₁ + s)) := bounded_by_m.mono (bounded_by_m.ack_le_add_iter (hR _) s1)
  have s2 : bounded_by_m 7 206 s (s + 2 + a s + R (s * c₁ + s)) := .add n1.mono r1
  generalize s + 2 + a s + R (s * c₁ + s) = s₂ at s2 ⊢
  have w : bounded_by_m 7 306 s (W s₂) := bounded_by_m.mono (bounded_by_m.ack_le_add_iter (hW _) s2)
  have main_theorem_chain_2_main_implication_chains : bounded_by_m 7 310 s (s * (c₁ * (W s₂ + 1)) + s) := .add (.mul .le_of_le_R (.mul c1.mono (.step_succ w))) .le_of_le_R
  generalize s * (c₁ * (W s₂ + 1)) + s = s₃ at main_theorem_chain_2_main_implication_chains ⊢
  have real_inequality_convexity : bounded_by_m 7 410 s (R s₃) := bounded_by_m.mono (bounded_by_m.ack_le_add_iter (hR _) main_theorem_chain_2_main_implication_chains)
  have main_theorem_chain_3_main_implication_chains : bounded_by_m 7 413 s (W s₂ + s₃ + R s₃ + 1) := .step_succ (.add (.add w.mono main_theorem_chain_2_main_implication_chains.mono) real_inequality_convexity.mono)
  exact bounded_by_m.mono (bounded_by_m.ack_le_add_iter (hB _) main_theorem_chain_3_main_implication_chains)
section
variable {k K ι κ σ : Type} [Field k] [Field K] [Algebra k K] [Fintype ι] [Fintype κ] [Fintype σ] [DecidableEq σ] {D : σ → Derivation k K K}
theorem algebraic_dependence_scaling_algebraic_dependence_bounds {s s' l c : ℕ} {z : ι → K} {x : κ → K} {u : K} (h : bounded_degree_growth_condition_def D s l z u) (d : hensel_lift_main k z c x) (c0 : 0 < c) (e : s * c ≤ s') : ∃ u', bounded_degree_growth_condition_def D s' (l * c) x u' := by
  obtain ⟨le_E_j, u0, unit_determinant_in_group, v⟩ := h
  obtain ⟨φ, phi_is_nonzero, hφ⟩ := d
  refine ⟨φ * u ^ c, Nat.mul_pos le_E_j c0, mul_ne_zero phi_is_nonzero (pow_ne_zero _ u0), valuation_height_bounds.kernel_induced_distance unit_determinant_in_group φ c fun O o => ?_, fun j ring_int_embedding => ?_⟩
  · rw [inv_pow, mul_inv_le_iff₀ (pow_pos (height_pos_derivation_approximation_framework z O) c), mul_comm, le_mul_inv_iff₀ (height_pos_derivation_approximation_framework x O)]
    exact hφ O o
  · rw [mul_assoc]
    refine (v _ (Nat.mul_pos c0 ring_int_embedding)).trans (Nat.pow_le_pow_left ?_ _)
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ e
theorem transcendence_basis_degree_bound {n s : ℕ} {z : Fin (n + 1) → K} (poincare_series_poincare_series_automorphic_2 : n ≤ s) (tb : IsTranscendenceBasis k (z ∘ Fin.succ)) (top : adjoin k (range z) = ⊤) {P : MvPolynomial (Fin (n + 1)) k} (P0 : P ≠ 0)
    (Ps : P.totalDegree ≤ s) (transcendence_degree_inequalities : aeval z P = 0) : transcendence_main_conjectures.W.transcendence_basis_witness k s (z ∘ Fin.succ) (z 0) ∅ := by
  have t : adjoin k (insert (z 0) (range (z ∘ Fin.succ))) = ⊤ := (congrArg (adjoin k) (Fin.range_fin_succ z).symm).trans top
  obtain ⟨f, φ, phi_is_nonzero, h⟩ := hyp tb.1 t P0 Ps transcendence_degree_inequalities
  refine ⟨poincare_series_poincare_series_automorphic_2, tb, t, f, Nat.zero_le _, Finset.notMem_empty _, fun τ m => ⟨φ, phi_is_nonzero, fun O o => ?_⟩⟩
  obtain rfl : τ = z 0 := (Finset.mem_insert.1 m).resolve_right (Finset.notMem_empty _)
  obtain ⟨a, b⟩ := h O _ fun q e => valuation_height_bounds.valuation_bounded_by_height_power o (z ∘ Fin.succ) e
  obtain ⟨β, rfl | ⟨i, rfl⟩, -, e⟩ := height_attained ![z 0] O
  · rwa [← e, map_one, mul_one]
  · rwa [← e, Matrix.cons_val_fin_one]
theorem extend_to_large_algebraically_independent_set (main_result_instance_height_and_bounded_denominators : complexity_bound_axioms_ackermann_growth_bounds_2) [CharZero k] {n B : ℕ} (z : Fin (n + 1) → K) (Ξ : Finset K) (h : ∀ ξ ∈ Ξ, hensel_lift_main k (z ∘ Fin.succ) B ![ξ]) : ∃ (ι : Type) (_ : Fintype ι) (ξ : ι → K),
    card ι = n + 2 + Ξ.card ∧ 1 ∈ range ξ ∧ range z ⊆ range ξ ∧ (Ξ : Set K) ⊆ range ξ ∧ hensel_lift_main k z (card ι * (B + 1)) ξ := by
  refine ⟨Option (Fin (n + 1)) ⊕ Ξ, inferInstance, Sum.elim (·.elim 1 z) Subtype.val, by simp, ⟨.inl none, rfl⟩, range_subset_iff.2 fun i => ⟨.inl (some i), rfl⟩,
    fun a m => ⟨.inr ⟨a, m⟩, rfl⟩, ((main_result_instance_height_and_bounded_denominators k K _ _ z _ (B + 1) 0).2.2.1 fun i => ?_).1⟩
  have o : ∀ a ∈ insert 1 (range z), hensel_lift_main k z (B + 1) ![a] := fun a m =>
    ((main_result_instance_height_and_bounded_denominators k K _ _ z ![a] 1 (B + 1)).2.1 ((main_result_instance_height_and_bounded_denominators k K _ _ z ![a] 0 0).1 (range_subset_iff.2 fun i => by rwa [Matrix.cons_val_fin_one]))).1 (Nat.le_add_left 1 B)
  rcases i with (_ | i) | ⟨a, m⟩
  · exact o _ (.inl rfl)
  · exact o _ (.inr ⟨i, rfl⟩)
  · exact ((main_result_instance_height_and_bounded_denominators k K _ _ z ![a] (1 * B) (B + 1)).2.1 (((main_result_instance_height_and_bounded_denominators k K _ _ z (z ∘ Fin.succ) 1 B).2.1 ((main_result_instance_height_and_bounded_denominators k K _ _ z _ 0 0).1
      ((range_comp_subset_range _ z).trans (subset_insert _ _)))).2.2 _ _ (h a m))).1 (by omega)
end
theorem main_assembly_complexity_bound (main_result_instance_height_and_bounded_denominators : transcendence_main_conjectures.W.complexity_bound_axioms_ackermann_growth_bounds_2) (W_property_transfer : transcendence_main_conjectures.W.uniform_bounded_configuration) (graded_family_implies_derivation_complexity_bound : transcendence_main_conjectures.W.derivation_complexity_bound_ackermann_growth_bounds_2) (bounded_extension_from_three_hypotheses : transcendence_main_conjectures.W.bounded_extension_property_ackermann_growth_bounds_2) (core : transcendence_main_conjectures.W.parametric_bounded_length) : transcendence_main_conjectures.W.complex_base_case := by
  obtain ⟨a, mul_e2_eq_self, ha⟩ := W_property_transfer
  obtain ⟨R, h_block_diag_support, hR⟩ := graded_family_implies_derivation_complexity_bound
  obtain ⟨W, exponent_bound_approximation_framework, hW⟩ := bounded_extension_from_three_hypotheses
  obtain ⟨B, le_power_sum_bound, hB⟩ := core
  refine ⟨_, fun _ => le_rfl, ?_⟩
  rintro s K _ _ - n poincare_series_poincare_series_automorphic_2 z D l u n0 teichmuller_rep_eval top ⟨P, P0, Ps, transcendence_degree_inequalities⟩ v fin_function_fin_equiv_combinatorics
  obtain ⟨c₁, s₁, s₂, s₃, s₄, e1, e2, eval_rename_sum_inr_eq_aeval_map, bounded_rational_projection_with_lifting_main_implication_chains, main_implication_chain_main_implication_chains_2, fin⟩ := tower_bound_ordering mul_e2_eq_self h_block_diag_support exponent_bound_approximation_framework le_power_sum_bound s
  obtain ⟨Ξ, h_lift_cond_2, teichmuller_lift_data, color_branch_selection⟩ := ha s n ℂ K _ _ _ (transcendence_basis_degree_bound poincare_series_poincare_series_automorphic_2 teichmuller_rep_eval.tb top P0 Ps transcendence_degree_inequalities)
  obtain ⟨ι, _, ξ, h_cont_diff_3, one_le_I1, h_scalar_adjust, coeff_adjustment, d1⟩ := extend_to_large_algebraically_independent_set main_result_instance_height_and_bounded_denominators z Ξ teichmuller_lift_data
  have c0 : 0 < c₁ := e1 ▸ Nat.mul_pos (by omega) (Nat.succ_pos _)
  have cn : card (Fin n) ≤ s := (Fintype.card_fin n).trans_le poincare_series_poincare_series_automorphic_2
  replace d1 : hensel_lift_main ℂ z c₁ ξ := ((main_result_instance_height_and_bounded_denominators ℂ K _ _ z ξ _ c₁).2.1 d1).1 (e1 ▸ Nat.mul_le_mul_right _ (by omega))
  have main_conclusion_quotients_generate_valuation_conditions : ∀ {T : Set K}, range z ⊆ T → adjoin ℂ T = ⊤ := fun h => top_le_iff.1 (top.ge.trans (adjoin.mono _ _ _ h))
  obtain ⟨u₁, v₁⟩ := algebraic_dependence_scaling_algebraic_dependence_bounds v d1 c0 (Nat.le.intro e2)
  obtain ⟨M, arithmetic_galois_representation_data, x, fiber_map_x, d2, tm⟩ := hW s₂ ℂ K teichmuller_rep_eval.fg _ _ D teichmuller_rep_eval ι ξ (main_conclusion_quotients_generate_valuation_conditions h_scalar_adjust) (by omega) one_le_I1
    (valuation_height_bounds.rel (hR s₁ ℂ K teichmuller_rep_eval.fg _ _ D teichmuller_rep_eval ι ξ (main_conclusion_quotients_generate_valuation_conditions h_scalar_adjust) (by omega) _ _ v₁) (by omega) subset_rfl le_rfl) fun O o => by
      obtain ⟨A, β, h, p, q, r⟩ := color_branch_selection O o
      rw [Finset.coe_empty] at r
      exact ⟨A, β, h, p.trans coeff_adjustment, q, r⟩
  have d3 : hensel_lift_main ℂ z (c₁ * (W s₂ + 1)) x := ((main_result_instance_height_and_bounded_denominators ℂ K _ _ z ξ c₁ _).2.1 d1).2.2 _ x (((main_result_instance_height_and_bounded_denominators ℂ K _ _ ξ x _ _).2.1 d2).1 (Nat.le_succ _))
  have matrix_divisibility_implies_subspace_preservation : 0 < c₁ * (W s₂ + 1) := Nat.mul_pos c0 (Nat.succ_pos _)
  generalize c₁ * (W s₂ + 1) = c₃ at d3 matrix_divisibility_implies_subspace_preservation bounded_rational_projection_with_lifting_main_implication_chains
  obtain ⟨u₃, v₃⟩ := algebraic_dependence_scaling_algebraic_dependence_bounds v d3 matrix_divisibility_implies_subspace_preservation (Nat.le.intro bounded_rational_projection_with_lifting_main_implication_chains)
  obtain ⟨u₄, h_v1_v2_v3⟩ := algebraic_dependence_scaling_algebraic_dependence_bounds (s' := s₄) v d3 matrix_divisibility_implies_subspace_preservation (by omega)
  refine (Nat.le_mul_of_pos_right l matrix_divisibility_implies_subspace_preservation).trans (le_trans (hB s₄ ℂ K teichmuller_rep_eval.fg _ _ D teichmuller_rep_eval inferInstance complex_uncountable ⟨⟨0, n0⟩⟩ M (by omega) x _ u₄ (fiber_map_x one_le_I1) (main_conclusion_quotients_generate_valuation_conditions (h_scalar_adjust.trans fiber_map_x)) tm
    (valuation_height_bounds.rel (hR s₃ ℂ K teichmuller_rep_eval.fg _ _ D teichmuller_rep_eval _ x (main_conclusion_quotients_generate_valuation_conditions (h_scalar_adjust.trans fiber_map_x)) (by omega) _ _ v₃) (by omega) subset_rfl le_rfl) h_v1_v2_v3 fun m m0 => ?_) fin)
  obtain ⟨g, degree_bound_s, hg⟩ := fin_function_fin_equiv_combinatorics trivial m m0
  exact ⟨g, degree_bound_s, fun O o => (hg O o).mono ((pow_le_pow_left' (height_monotone_in_family (h_scalar_adjust.trans fiber_map_x)) _).trans (pow_le_pow_right' (height_one_le_derivation_approximation_framework x O) (by omega)))⟩
end transcendence_main_conjectures.computable_transcendence_bounds.W
