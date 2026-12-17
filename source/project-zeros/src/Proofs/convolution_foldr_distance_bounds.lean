module

public import Proofs.box_shift_operator_laws

@[expose] public section

open scoped NNReal

noncomputable section

namespace spectral_character_approximation.canonical_submodule_pair.main_equidistribution_and_entropy_bounds

open spectral_character_approximation.canonical_submodule_pair.main_equidistribution_and_entropy_bounds.box_shift_operator_properties

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.canonical_submodule_pair spectral_character_approximation.canonical_submodule_pair.box_surjectivity_constructions

section path_x
variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {Γ Δ Δ' : Type} [Fintype Γ]

theorem convolution_associativity_main_equidistribution_and_entropy_bounds {β : product_finite_type → Δ} (hβ : Loc β) {Z : product_finite_type → Δ'} (h : Indep β Z) {y y' : w.A.M.F}
    (hy : stabilizer_of_coloring Z y) (hy' : stabilizer_of_coloring Z y') :
    kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant β ⊞₂ (y ⊞₂ y') = (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant β ⊞₂ y) ⊞₂ y' :=
  (dist_add_indep_eq h (loc_implies_of_construction hβ) (W_Z_satisfies_predicate hβ) hy hy').2

theorem foldr_y_congruence {ι : Type} (P : ι → approximation_data_field_sieve_construction w Γ) {B B' : product_finite_type → Γ} :
    ∀ l : List ι, (∀ j ∈ l, (P j).Y B = (P j).Y B') →
      ((l.map P).foldr add zero_2).Y B = ((l.map P).foldr add zero_2).Y B'
  | [], _ => rfl
  | j :: l, h => by
    simp only [List.map_cons, List.foldr_cons]
    show (P j).Y B ⊞₂ _ = (P j).Y B' ⊞₂ _
    rw [h j List.mem_cons_self, foldr_y_congruence P l fun k hk => h k (List.mem_cons_of_mem _ hk)]

theorem dist_foldr_bound_by_single {ι : Type} {β : product_finite_type → Δ} (hβ : Loc β) (P : ι → approximation_data_field_sieve_construction w Γ) {B B' : product_finite_type → Γ}
    (hB : uniform_random_variable B) (hB' : uniform_random_variable B') (h_nonneg_5 : Indep β B) (h_analytic_action_4 : Indep β B') (i₀ : ι)
    (hP : ∀ i, i ≠ i₀ → (P i).Y B = (P i).Y B') :
    ∀ l : List ι, l.Nodup →
      dist (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant β ⊞₂ ((l.map P).foldr add zero_2).Y B)
          (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant β ⊞₂ ((l.map P).foldr add zero_2).Y B') ≤
        dist (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant β ⊞₂ (P i₀).Y B) (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant β ⊞₂ (P i₀).Y B')
  | [], _ => by
    show dist (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant β ⊞₂ (0 : w.A.M.F)) (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant β ⊞₂ (0 : w.A.M.F)) ≤ _
    rw [dist_self]
    exact dist_nonneg
  | i :: l, hl => by
    obtain ⟨zero_set_degree_bound_degree_bounds_and_linear_dependence, hnd⟩ := List.nodup_cons.1 hl
    simp only [List.map_cons, List.foldr_cons]
    set R : approximation_data_field_sieve_construction w Γ := (l.map P).foldr add zero_2 with h_has_fderiv_2
    show dist (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant β ⊞₂ ((P i).Y B ⊞₂ R.Y B))
      (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant β ⊞₂ ((P i).Y B' ⊞₂ R.Y B')) ≤ _
    by_cases hi : i = i₀
    · subst hi
      have hR : R.Y B = R.Y B' :=
        foldr_y_congruence P l fun j hj => hP j fun hji => zero_set_degree_bound_degree_bounds_and_linear_dependence (hji ▸ hj)
      rw [convolution_associativity_main_equidistribution_and_entropy_bounds hβ h_nonneg_5 ((P i).fix B hB) (R.fix B hB),
        convolution_associativity_main_equidistribution_and_entropy_bounds hβ h_analytic_action_4 ((P i).fix B' hB') (R.fix B' hB'), hR]
      refine le_trans (op_lipschitz _ _ _ _) ?_
      simp
    · rw [op_commutativity ((P i).Y B), op_commutativity ((P i).Y B'),
        convolution_associativity_main_equidistribution_and_entropy_bounds hβ h_nonneg_5 (R.fix B hB) ((P i).fix B hB),
        convolution_associativity_main_equidistribution_and_entropy_bounds hβ h_analytic_action_4 (R.fix B' hB') ((P i).fix B' hB'), hP i hi]
      refine le_trans (op_lipschitz _ _ _ _) ?_
      simpa using dist_foldr_bound_by_single hβ P hB hB' h_nonneg_5 h_analytic_action_4 i₀ hP l hnd

end path_x

section Frame
variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {σ Pl h_pl_type : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]
  [Fintype h_pl_type] {e : root_continuity_and_factorization Pl h_pl_type σ} {Q : σ → ℕ} [∀ α, NeZero (Q α)] {a : ℕ} [∀ α, NeZero (e.rescale_modulus a Q α)]

theorem dist_box_shift_bound (h_log_deriv : e.parameter_constraints_modular_lift_approximations a Q) (J' : ∀ α, approximation_data_field_sieve_construction w (ZMod (e.rescale_modulus a Q α)))
    (h_approx_cond_12 : ∀ π, approximation_data_field_sieve_construction w (ZMod (Q (e.lo π)))) {Δ : Type} {β : product_finite_type → Δ} (hβ : Loc β) {B B' : product_finite_type → Box (e.rescale_modulus a Q)}
    (hB : uniform_random_variable B) (hB' : uniform_random_variable B') (h_nonneg_5 : Indep β B) (h_analytic_action_4 : Indep β B') (π₀ : Pl) (k : Δ → ℤ)
    (hk : ∀ d, (a : ℤ) ∣ k d)
    (h_lifted_poly : B' = fun o => box_add_at_index e 0 (fun π => if π = π₀ then k (β o) else 0) (B o)) :
    dist ((encoding_sum_construction e h_log_deriv J' h_approx_cond_12).Y B ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant β)
        ((encoding_sum_construction e h_log_deriv J' h_approx_cond_12).Y B' ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant β) ≤
      dist ((J' (e.up π₀)).Y (shift_label (fun o => B o (e.up π₀)) (k ∘ β)) ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant β)
        ((J' (e.up π₀)).Y (fun o => B o (e.up π₀)) ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant β) := by
  set F := kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant β with h_exists_f_2
  set P : Pl → approximation_data_field_sieve_construction w (Box (e.rescale_modulus a Q)) := fun π => add (preimage_2 (proj (e.up π)) (box_projection_surjective_box_surjectivity_constructions _) (J' (e.up π)))
    (preimage_2 (lifted_coordinate_map e a π) (lifted_coordinate_surjective e h_log_deriv π) (h_approx_cond_12 π)) with h_divides_2
  set I : h_pl_type → approximation_data_field_sieve_construction w (Box (e.rescale_modulus a Q)) := fun i =>
    preimage_2 (proj (e (Sum.inr i))) (box_projection_surjective_box_surjectivity_constructions _) (J' (e (Sum.inr i))) with hId
  have h_extra_hypothesis_4 : encoding_sum_construction e h_log_deriv J' h_approx_cond_12 = add (finite_sum_fold P) (finite_sum_fold I) := rfl
  have hc : ∀ o π, (a : ℤ) ∣ (if π = π₀ then k (β o) else 0) := by
    intro o π; split_ifs
    · exact hk _
    · exact dvd_zero _
  have ideal_restriction_norm_bound : ∀ π, (fun o => lifted_coordinate_map e a π (B' o)) = fun o => lifted_coordinate_map e a π (B o) := by
    intro π; funext o
    simp only [h_lifted_poly, lifted_coordinate_map]
    rw [scaled_box_shift_invariant e _ (hc o)]
  have bound_monotone_exponent : ∀ π, π ≠ π₀ → (fun o => B' o (e.up π)) = fun o => B o (e.up π) := by
    intro π hπ; funext o
    simp only [h_lifted_poly]
    rw [box_shift_up]
    simp [hπ]
  have h_prop_6 : ∀ i, (fun o => B' o (e (Sum.inr i))) = fun o => B o (e (Sum.inr i)) := by
    intro i; funext o
    simp only [h_lifted_poly]
    rw [box_shift_inr]
  have hP : ∀ π, π ≠ π₀ → (P π).Y B = (P π).Y B' := by
    intro π hπ
    show (J' (e.up π)).Y (fun o => B o (e.up π)) ⊞₂ (h_approx_cond_12 π).Y (fun o => lifted_coordinate_map e a π (B o)) =
      (J' (e.up π)).Y (fun o => B' o (e.up π)) ⊞₂ (h_approx_cond_12 π).Y (fun o => lifted_coordinate_map e a π (B' o))
    rw [bound_monotone_exponent π hπ, ideal_restriction_norm_bound π]
  have hI : (finite_sum_fold I).Y B = (finite_sum_fold I).Y B' :=
    foldr_y_congruence I _ fun i _ => by
      show (J' (e (Sum.inr i))).Y (fun o => B o (e (Sum.inr i))) =
        (J' (e (Sum.inr i))).Y (fun o => B' o (e (Sum.inr i)))
      rw [h_prop_6 i]
  rw [op_commutativity _ F, op_commutativity _ F, h_extra_hypothesis_4]
  show dist (F ⊞₂ ((finite_sum_fold P).Y B ⊞₂ (finite_sum_fold I).Y B)) (F ⊞₂ ((finite_sum_fold P).Y B' ⊞₂ (finite_sum_fold I).Y B')) ≤ _
  rw [convolution_associativity_main_equidistribution_and_entropy_bounds hβ h_nonneg_5 ((finite_sum_fold P).fix B hB) ((finite_sum_fold I).fix B hB),
    convolution_associativity_main_equidistribution_and_entropy_bounds hβ h_analytic_action_4 ((finite_sum_fold P).fix B' hB') ((finite_sum_fold I).fix B' hB'), hI]
  refine le_trans (op_lipschitz _ _ _ _) ?_
  rw [dist_self, add_zero]
  refine le_trans (dist_foldr_bound_by_single hβ P hB hB' h_nonneg_5 h_analytic_action_4 π₀ hP _ (Finset.nodup_toList _)) ?_
  set U := preimage_2 (proj (e.up π₀)) (box_projection_surjective_box_surjectivity_constructions _) (J' (e.up π₀)) with pairwise_disjoint_x
  set V := preimage_2 (lifted_coordinate_map e a π₀) (lifted_coordinate_surjective e h_log_deriv π₀) (h_approx_cond_12 π₀) with deriv_norm_bound
  have hV : V.Y B = V.Y B' := by
    show (h_approx_cond_12 π₀).Y (fun o => lifted_coordinate_map e a π₀ (B o)) = (h_approx_cond_12 π₀).Y (fun o => lifted_coordinate_map e a π₀ (B' o))
    rw [ideal_restriction_norm_bound π₀]
  show dist (F ⊞₂ (U.Y B ⊞₂ V.Y B)) (F ⊞₂ (U.Y B' ⊞₂ V.Y B')) ≤ _
  rw [convolution_associativity_main_equidistribution_and_entropy_bounds hβ h_nonneg_5 (U.fix B hB) (V.fix B hB), convolution_associativity_main_equidistribution_and_entropy_bounds hβ h_analytic_action_4 (U.fix B' hB') (V.fix B' hB'),
    hV]
  refine le_trans (op_lipschitz _ _ _ _) ?_
  rw [dist_self, add_zero, dist_comm, op_commutativity F, op_commutativity F]
  have h_approx_cond_14 : (fun o => B' o (e.up π₀)) = shift_label (fun o => B o (e.up π₀)) (k ∘ β) := by
    funext o
    simp only [h_lifted_poly, shift_label, Function.comp]
    rw [box_shift_up]
    simp
  show dist ((J' (e.up π₀)).Y (fun o => B' o (e.up π₀)) ⊞₂ F) ((J' (e.up π₀)).Y (fun o => B o (e.up π₀)) ⊞₂ F) ≤ _
  rw [h_approx_cond_14]

end Frame

end spectral_character_approximation.canonical_submodule_pair.main_equidistribution_and_entropy_bounds
