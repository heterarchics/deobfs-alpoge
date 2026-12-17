module
public import Proofs.sieve_pairing_bounds
public import Proofs.cone_integral_sieve
public import Proofs.cone_stabilizer_decomposition
public import Proofs.perm_homomorphism_commutes

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.normed_smul_metric_space

variable (w : main_construction_data_additive_combinatorics_sieve) {sc : sieve_parameter_context}

theorem property_preserved_under_trivial_reindexing {Γ : Type} [Fintype Γ] {E : saturation_set → Γ} (hE : proper_analytic_action_data E) : proper_analytic_action_data (fun ω (_ : Unit) => E ω) := by
  obtain ⟨⟨I, hI⟩, hpr⟩ := hE
  refine ⟨⟨I, ?_⟩, fun c => ?_⟩
  · intro x y h
    funext u
    exact hI h
  · have h_set_eq_singleton : (fun ω => (fun _ : Unit => E ω) = c) = fun ω => E ω = c () := by
      funext ω
      apply propext
      constructor
      · intro h; exact congrFun h ()
      · intro h; funext u; cases u; exact h
    rw [h_set_eq_singleton, hpr, Fintype.card_fun, Fintype.card_unit, pow_one]

theorem main_construction_data_additive_combinatorics_sieve.cone_lower_bound_field_galois_approximation (P : Nat.Primes) [Fact (P : ℕ).Prime] (hP : 7 ≤ (P : ℕ)) {n : ℕ}
    {a : ℕ → ℝ → ℝ≥0} (ha : decreasing_truncated_sequence_prop n a) {E : saturation_set → ZMod ((P : ℕ) ^ n)} (hE : proper_analytic_action_data E) (B : partition_block) :
    -additive_combinatorics_sieve.Cone.lift_sum_formula P n a ≤ fin_sum_inclusion (w.span_membership_set P n a E) (B.neg_2 (w.A.res P)) := by
  unfold main_construction_data_additive_combinatorics_sieve.span_membership_set
  rw [dif_pos hP]
  have hneg : B.neg_2 (w.A.res P) = (w.core P).core_morphism_map (B.neg_2 (w.core P).W') := by
    unfold partition_block.neg_2
    rw [(w.core P).map_preserves_group_smul, finset_construction (w.core P)]
  rw [hneg, ((w.core P).embedding_preserves_gram_and_norm _ _).1]
  have h := additive_combinatorics_sieve.Cone.cone_lower_bound_cone_evaluation_decomposition_3 (w.sys P hP) (σ := Unit) (A := fun _ => a) (F := fun ω _ => E ω)
    (fun _ => ha) (property_preserved_under_trivial_reindexing hE) B
  simpa [additive_combinatorics_sieve.Cone.cone_module_from_family, span_of_finset_pairwise] using h

theorem main_construction_data_additive_combinatorics_sieve.field_sieve_data.jacobian_distance_inequality {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0} (J : w.field_sieve_data sc q a)
    {X : saturation_set → ZMod q} (hX : proper_analytic_action_data X) (B : partition_block) :
    sc.ω.weight_exception_sum_bound sc.e fun P => dist (w.A.field_map P (J.Y X)) (w.A.field_map P (B.neg_2 w.A.toadmissible_structure_entropy_decomposition_determinant)) ≤
      sc.e + √((p_adic_norm_formula (J.Y X) + sc.e) ^ 2 + p_adic_norm_formula (B.neg_2 w.A.toadmissible_structure_entropy_decomposition_determinant) ^ 2 + 2 * single_weight_integral_sum sc.n a) := by
  have hN : sc.ω.weight_exception_sum_bound sc.e _ := J.names X hX
  refine prime_weight_structure.weight_exception_sum_bound.mono _ hN le_rfl ?_
  intro P hP hQ
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  obtain ⟨E, hE⟩ := J.existence_modular_lift w hX hP
  have h1 := hQ E hE
  have h_main_bound_2 : w.A.field_map P (B.neg_2 w.A.toadmissible_structure_entropy_decomposition_determinant) = B.neg_2 (w.A.res P) := by
    unfold partition_block.neg_2
    rw [projection_commutes_with_smul_probabilistic_independence_bounds_3, projection_commutes_with_finset_section]
  have hnB : p_adic_norm_formula (B.neg_2 (w.A.res P)) = p_adic_norm_formula (B.neg_2 w.A.toadmissible_structure_entropy_decomposition_determinant) := by
    rw [← h_main_bound_2]; exact matroid_structure_entropy_decomposition_determinant_3.map_preserves_lattice_configuration_box_element_4 P _
  rw [h_main_bound_2]
  have h7 : 7 ≤ (P : ℕ) := sc.ω.prime_lower_bound_2 P hP
  have hpos := w.cone_lower_bound_field_galois_approximation P h7 J.iterative_join hE.equiv_extension_preserves_injectivity B
  have top_val_eq : additive_combinatorics_sieve.Cone.lift_sum_formula P sc.n a = single_weight_integral_sum sc.n a :=
    cone_integral_equals_full_integral w.implies_cohomological_bound_hypotheses_3 P J.iterative_join.1 J.supp (sc.scaled_component_has P hP).1
  rw [top_val_eq] at hpos
  have hnc : p_adic_norm_formula (w.span_membership_set P sc.n a E) ≤ p_adic_norm_formula (J.Y X) + sc.e := by
    have distance_triangle_ineq := dist_triangle (w.span_membership_set P sc.n a E) (w.A.field_map P (J.Y X)) 0
    have h_coeff_eq_15 : dist (w.span_membership_set P sc.n a E) (w.A.field_map P (J.Y X)) ≤ sc.e := by rw [dist_comm]; exact h1
    have hc0 : p_adic_norm_formula (w.span_membership_set P sc.n a E) = dist (w.span_membership_set P sc.n a E) 0 := rfl
    have hr0 : p_adic_norm_formula (w.A.field_map P (J.Y X)) = dist (w.A.field_map P (J.Y X)) 0 := rfl
    have hr : p_adic_norm_formula (w.A.field_map P (J.Y X)) = p_adic_norm_formula (J.Y X) := matroid_structure_entropy_decomposition_determinant_3.map_preserves_lattice_configuration_box_element_4 P _
    linarith
  have hdc : dist (w.span_membership_set P sc.n a E) (B.neg_2 (w.A.res P)) ≤
      √((p_adic_norm_formula (J.Y X) + sc.e) ^ 2 + p_adic_norm_formula (B.neg_2 w.A.toadmissible_structure_entropy_decomposition_determinant) ^ 2 + 2 * single_weight_integral_sum sc.n a) := by
    apply Real.le_sqrt_of_sq_le
    rw [dist_sq_expansion_normed_cone_structure, hnB]
    have h0 := norm_nonneg_normed_cone_structure_3 (w.span_membership_set P sc.n a E)
    nlinarith
  calc dist (w.A.field_map P (J.Y X)) (B.neg_2 (w.A.res P))
      ≤ dist (w.A.field_map P (J.Y X)) (w.span_membership_set P sc.n a E) + dist (w.span_membership_set P sc.n a E) (B.neg_2 (w.A.res P)) :=
        dist_triangle _ _ _
    _ ≤ sc.e + √((p_adic_norm_formula (J.Y X) + sc.e) ^ 2 + p_adic_norm_formula (B.neg_2 w.A.toadmissible_structure_entropy_decomposition_determinant) ^ 2 + 2 * single_weight_integral_sum sc.n a) :=
        add_le_add h1 hdc

end additive_combinatorics_sieve
