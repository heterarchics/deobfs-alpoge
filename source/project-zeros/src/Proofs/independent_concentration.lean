module

public import Proofs.predicate_height_bounds
public import Proofs.pairwise_sum_pythagorean_dist
public import Proofs.step_function_transfer
public import Proofs.laplace_transform_product
public import Proofs.renaming_agreement_properties
public import Proofs.independent_family_construction
public import Proofs.product_barycenter_decomposition

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.concentration_and_measure_bounds

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space
open matrix_word_data

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve}

theorem group_action_isometry_concentration_and_measure_bounds (g : equiv_relabeling_as_monodromy_matrix) (a b : w.A.M.F) : dist (g • a) (g • b) = dist a b := by
  rw [entropy_decomposition_determinant.admissible_structure_entropy_decomposition_determinant.smul_eq_smul_def, entropy_decomposition_determinant.admissible_structure_entropy_decomposition_determinant.smul_eq_smul_def]
  exact (w.A.toadmissible_structure_entropy_decomposition_determinant.action_isometry_admissible_group_action g).dist_eq a b

theorem depends_on_preserved_under_reindexing {Δ : Type} {g : equiv_relabeling_as_monodromy_matrix} {I I' : Finset pair_index_type_entropy_decomposition_determinant} (hg : related_by_perm_on_finset g I I') {Z : product_finite_type → Δ}
    (one_point_weighted_sum_probabilistic_independence_bounds : DependsOn Z (I : Set pair_index_type_entropy_decomposition_determinant)) : DependsOn (loc_action g Z) (I' : Set pair_index_type_entropy_decomposition_determinant) := by
  obtain ⟨τ, hτ, -, h_zero_locus_prop, -⟩ := hg
  intro ω ω' hω
  show Z (g.1.symm ω) = Z (g.1.symm ω')
  rw [hτ]
  apply one_point_weighted_sum_probabilistic_independence_bounds
  intro n hn
  rw [independent_family_measure.perm_symm_apply_eq, independent_family_measure.perm_symm_apply_eq]
  apply hω
  rw [← h_zero_locus_prop, Finset.coe_image]
  exact Set.mem_image_of_mem _ hn

theorem foldr_bounded_by_length_times_R {σ : Type} (u : σ → w.A.M.F) {R : ℝ} (h : ∀ i, step_function_threshold_probabilistic_independence_bounds (u i) R) :
    ∀ l : List σ, step_function_threshold_probabilistic_independence_bounds ((l.map u).foldr (· ⊞₂ ·) 0) (l.length * R)
  | [] => by simpa using (IsRat.zero_2 w.f_prime_additive).range
  | a :: l => by
    have := step_function_threshold_probabilistic_independence_bounds.box (h a) (foldr_bounded_by_length_times_R u h l)
    simp only [List.map_cons, List.foldr_cons, List.length_cons]
    convert this using 1
    push_cast
    ring

theorem val_zero_under_fold {σ : Type} (u : σ → w.A.M.F) (h : ∀ i, (u i).step_mean = 0) :
    ∀ l : List σ, ((l.map u).foldr (· ⊞₂ ·) 0).step_mean = 0
  | [] => by
    simp only [List.map_nil, List.foldr_nil]
    exact step_function_structure_entropy_decomposition_determinant.F_map_mean_zero
  | a :: l => by
    simp only [List.map_cons, List.foldr_cons]
    rw [step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, h a, val_zero_under_fold u h l, add_zero]

theorem independent_sum_concentration_and_mgf_factorization {Γ : Type} [Fintype Γ] {y : approximation_data_field_sieve_construction w Γ} {R D o : ℝ} {N : ℕ} {X : product_finite_type → (Fin N → Γ)}
    (hX : uniform_random_variable X) {J : Fin N → Finset pair_index_type_entropy_decomposition_determinant} (left_kernel_of_one_minus_eps : Pairwise fun i j => Disjoint (J i) (J j))
    (term_fwmjwm : ∀ i, DependsOn (fun ω => X ω i) (J i : Set pair_index_type_entropy_decomposition_determinant)) {u : Fin N → w.A.M.F}
    (hu : ∀ i, IsRat w.d (u i) R D)
    (hw : ∀ i a, matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive (step_function_set path_x.is_admissible_path_admissible_path_inner_product w.A.F (J i)) Unit ((u i).step a))
    (hd : ∀ i, dist (u i) (y.Y fun ω => X ω i) ≤ o) :
    step_function_threshold_probabilistic_independence_bounds (span_of_finset_pairwise Finset.univ u) (N * R) ∧ (span_of_finset_pairwise Finset.univ u).step_mean = 0 ∧
      dist (span_of_finset_pairwise Finset.univ u) ((approximation_data_field_sieve_construction.iInf_mem_x fun _ : Fin N => y).Y X) ≤ Real.sqrt N * o ∧
      ∀ s : ℝ, ∫ t, Real.exp (s * t) ∂(span_of_finset_pairwise Finset.univ u).pushforward_measure = ∏ i, ∫ t, Real.exp (s * t) ∂(u i).pushforward_measure := by
  have hU := (indep_pi_iff (E := fun i ω => X ω i)).1 hX
  refine ⟨?_, val_zero_under_fold u (fun i => (hu i).mean) _, ?_,
    disjoint_laplace_transform.laplace_transform_product_disjoint left_kernel_of_one_minus_eps (fun i => (hu i).fin) (fun i => (hu i).range) hw⟩
  · have := foldr_bounded_by_length_times_R u (fun i => (hu i).range) (Finset.univ : Finset (Fin N)).toList
    rw [Finset.length_toList, Finset.card_univ, Fintype.card_fin] at this
    exact this
  · have hx : ∀ i, renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 (J i) (u i) ∧ (u i).step_mean = 0 :=
      fun i => ⟨step_in_sub_implies_predicate fun a => finite_strict_complete_distance.cover_membership_implies_cover_op (hw i a), (hu i).mean⟩
    have hx' : ∀ i, renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 (J i) (y.Y fun ω => X ω i) ∧ (y.Y fun ω => X ω i).step_mean = 0 := fun i =>
      ⟨stabilizer_of_coloring.indep_implies_determined (fun g hg => y.fix _ (hU.1 i) g hg) (term_fwmjwm i), y.mean _ (hU.1 i)⟩
    have hb := disjoint_laplace_transform.dist_pairwise_sum_pythagorean left_kernel_of_one_minus_eps hx hx'
    change dist (span_of_finset_pairwise Finset.univ u) (span_of_finset_pairwise Finset.univ fun α => y.Y fun ω => X ω α) ≤ _
    have hsum : ∑ i, dist (u i) (y.Y fun ω => X ω i) ^ 2 ≤ N * o ^ 2 := by
      calc ∑ i, dist (u i) (y.Y fun ω => X ω i) ^ 2 ≤ ∑ _i : Fin N, o ^ 2 :=
            Finset.sum_le_sum fun i _ => by gcongr; exact hd i
        _ = N * o ^ 2 := by simp
    have hle : dist (span_of_finset_pairwise Finset.univ u) (span_of_finset_pairwise Finset.univ fun α => y.Y fun ω => X ω α) ≤
        Real.sqrt N * |o| := by
      calc _ ≤ |dist (span_of_finset_pairwise Finset.univ u) (span_of_finset_pairwise Finset.univ fun α => y.Y fun ω => X ω α)| := le_abs_self _
        _ ≤ Real.sqrt (N * o ^ 2) := Real.abs_le_sqrt (hb.trans_le hsum)
        _ = Real.sqrt N * |o| := by rw [Real.sqrt_mul (Nat.cast_nonneg N), Real.sqrt_sq_eq_abs]
    rcases Nat.eq_zero_or_pos N with hN | hN
    · subst hN
      simpa using hle
    · rwa [abs_of_nonneg (dist_nonneg.trans (hd ⟨0, hN⟩))] at hle

theorem nsmul_2 {Γ : Type} [Fintype Γ] {y : approximation_data_field_sieve_construction w Γ} {R D o : ℝ} (h : shift_invariance_bounds y R D o) (N : ℕ)
    (X₀ : product_finite_type → (Fin N → Γ)) (h_x_nonneg : uniform_random_variable X₀) :
    ∃ X : product_finite_type → (Fin N → Γ), uniform_random_variable X ∧ ∃ u : Fin N → w.A.M.F,
      (∀ i, IsRat w.d (u i) R D) ∧ (∀ i, dist (u i) (y.Y fun ω => X ω i) ≤ o) ∧
      (∀ i, norm_from_origin (u i) ≤ y_common_value y + o) ∧ step_function_threshold_probabilistic_independence_bounds (span_of_finset_pairwise Finset.univ u) (N * R) ∧
      (span_of_finset_pairwise Finset.univ u).step_mean = 0 ∧
      dist (span_of_finset_pairwise Finset.univ u) ((approximation_data_field_sieve_construction.iInf_mem_x fun _ : Fin N => y).Y X) ≤ Real.sqrt N * o ∧
      ∀ s : ℝ, ∫ t, Real.exp (s * t) ∂(span_of_finset_pairwise Finset.univ u).pushforward_measure = ∏ i, ∫ t, Real.exp (s * t) ∂(u i).pushforward_measure := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · obtain ⟨hR, hm, hd, exp_integral_prod⟩ := independent_sum_concentration_and_mgf_factorization (y := y) (R := R) (D := D) (o := o) h_x_nonneg
      (J := fun i => i.elim0) (by intro i; exact i.elim0) (fun i => i.elim0) (u := fun i => i.elim0)
      (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0)
    exact ⟨X₀, h_x_nonneg, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, hR, hm, hd, exp_integral_prod⟩
  · have hU := (indep_pi_iff (E := fun i ω => X₀ ω i)).1 h_x_nonneg
    have hX₁ : uniform_random_variable fun ω => X₀ ω ⟨0, hN⟩ := hU.1 ⟨0, hN⟩
    obtain ⟨u₀, h_u0_le_u, hd₀⟩ := h _ hX₁
    obtain ⟨I, hI⟩ := h_u0_le_u.fin.exists_index_set
    obtain ⟨I₂, hI₂⟩ := hX₁.1
    obtain ⟨σ, J, hσ, -, left_kernel_of_one_minus_eps⟩ := kernel_distance_bounds.existence_of_disjoint_families (I ∪ I₂) ∅
    have hw₀ := hI (I ∪ I₂) Finset.subset_union_left
    have one_point_weighted_sum_probabilistic_independence_bounds : DependsOn (fun ω => X₀ ω ⟨0, hN⟩) ((I ∪ I₂ : Finset pair_index_type_entropy_decomposition_determinant) : Set pair_index_type_entropy_decomposition_determinant) := fun ω ω' h' =>
      hI₂ fun n hn => h' n (by rw [Finset.coe_union]; exact Or.inr hn)
    have term_fwmjwm : ∀ i : Fin N, DependsOn (loc_action (σ i) fun ω => X₀ ω ⟨0, hN⟩) (J i : Set pair_index_type_entropy_decomposition_determinant) :=
      fun i => depends_on_preserved_under_reindexing (hσ i) one_point_weighted_sum_probabilistic_independence_bounds
    have hJ' : Pairwise fun i j : Fin N => Disjoint (J i) (J j) := fun i j hij => left_kernel_of_one_minus_eps (Fin.val_injective.ne hij)
    have hX : uniform_random_variable fun ω (i : Fin N) => loc_action (σ i) (fun ω => X₀ ω ⟨0, hN⟩) ω :=
      (indep_pi_iff (E := fun (i : Fin N) => loc_action (σ i) fun ω => X₀ ω ⟨0, hN⟩)).2
        ⟨fun i => hX₁.loc_action (σ i), independent_family_measure.mutually_indep_of_disjoint_supports term_fwmjwm hJ'⟩
    have hdist : ∀ i : Fin N, dist (σ i • u₀) (y.Y (loc_action (σ i) fun ω => X₀ ω ⟨0, hN⟩)) ≤ o := fun i => by
      rw [← y.eqv (σ i) _ hX₁, group_action_isometry_concentration_and_measure_bounds]
      exact hd₀
    obtain ⟨hR, hm, hd, exp_integral_prod⟩ := independent_sum_concentration_and_mgf_factorization hX hJ' term_fwmjwm (u := fun i => σ i • u₀)
      (fun i => IsRat.g w.f_prime_additive h_u0_le_u (σ i)) (fun i => disjoint_laplace_transform.step_function_nonvanishing_transfer (hσ i) hw₀) hdist
    refine ⟨_, hX, fun i => σ i • u₀, fun i => IsRat.g w.f_prime_additive h_u0_le_u (σ i), hdist, fun i => ?_, hR, hm, hd, exp_integral_prod⟩
    have h0 : norm_from_origin (σ i • u₀) = norm_from_origin u₀ := by
      have e := group_action_isometry_concentration_and_measure_bounds (w := w) (σ i) u₀ 0
      rw [entropy_decomposition_determinant.probabilistic_independence_bounds.smul_zero_eq_zero_indexed_family_kernel_3] at e
      simpa only [norm_from_origin] using e
    rw [h0, matrix_word_data.y_common_value_witness y _ hX₁]
    simp only [norm_from_origin]
    linarith [dist_triangle u₀ (y.Y fun ω => X₀ ω ⟨0, hN⟩) 0]

end spectral_character_approximation.concentration_and_measure_bounds
