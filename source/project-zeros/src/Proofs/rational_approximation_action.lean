module

public import Proofs.step_count_height_bounds
public import Proofs.pairwise_sum_pythagorean_dist
public import Proofs.step_function_transfer
public import Proofs.renaming_agreement_properties
public import Proofs.independent_family_construction
public import Proofs.product_barycenter_decomposition
public import Proofs.rational_approximation_bounds_4

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.main_sieve_estimate.group_action_rational_approximation

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {β : ℝ} {r : ℕ}

private theorem group_action_isometry_group_action_rational_approximation (g : equiv_relabeling_as_monodromy_matrix) (a b : w.A.M.F) : dist (g • a) (g • b) = dist a b := by
  rw [entropy_decomposition_determinant.admissible_structure_entropy_decomposition_determinant.smul_eq_smul_def, entropy_decomposition_determinant.admissible_structure_entropy_decomposition_determinant.smul_eq_smul_def]
  exact (w.A.toadmissible_structure_entropy_decomposition_determinant.action_isometry_admissible_group_action g).dist_eq a b

private theorem depends_on_reindex_group_action_rational_approximation {Δ : Type} {g : equiv_relabeling_as_monodromy_matrix} {I I' : Finset pair_index_type_entropy_decomposition_determinant} (hg : related_by_perm_on_finset g I I')
    {Z : product_finite_type → Δ} (one_point_weighted_sum_probabilistic_independence_bounds : DependsOn Z (I : Set pair_index_type_entropy_decomposition_determinant)) : DependsOn (loc_action g Z) (I' : Set pair_index_type_entropy_decomposition_determinant) := by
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

private theorem scalar_mul_preserves_vanishing {Γ : Type} {Z : product_finite_type → Γ} {a : w.A.M.F} (h : probabilistic_independence_bounds.stabilizer_of_coloring Z a ∧ a.step_mean = 0) (c : ℝ≥0) :
    probabilistic_independence_bounds.stabilizer_of_coloring Z (c • a) ∧ (c • a).step_mean = 0 := by
  refine ⟨fun g hg => ?_, ?_⟩
  · rw [smul_comm, h.1 g hg]
  · rw [step_function_structure_entropy_decomposition_determinant.scalar_mul_mean_homogeneous, h.2, mul_zero]

private theorem support_subset_under_scaling {I : Finset pair_index_type_entropy_decomposition_determinant} {a : w.A.M.F} (h : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 I a ∧ a.step_mean = 0) (c : ℝ≥0) :
    renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 I (c • a) ∧ (c • a).step_mean = 0 :=
  ⟨(indexed_fixed_set_nonempty_closed I).1.smul c a h.1, by rw [step_function_structure_entropy_decomposition_determinant.scalar_mul_mean_homogeneous, h.2, mul_zero]⟩

private theorem exists_independent_rename {Γ : Type} [Fintype Γ] {y : approximation_data_field_sieve_construction w Γ} {R D o : ℝ} (h : shift_invariance_bounds y R D o) {N : ℕ}
    (hN : 0 < N) (X₀ : product_finite_type → (Fin N → Γ)) (h_x_nonneg : uniform_random_variable X₀) (c : Fin N → ℝ≥0) (hc : ∀ i, c i ≤ 1) :
    ∃ X : product_finite_type → (Fin N → Γ), uniform_random_variable X ∧ ∃ u : Fin N → w.A.M.F, (∀ i, IsRat w.d (u i) R D) ∧
      dist (span_of_finset_pairwise Finset.univ fun i => c i • u i) ((approximation_data_field_sieve_construction.iInf_mem_x fun i => y.smul (c i)).Y X) ≤ Real.sqrt N * o := by
  have hU := (indep_pi_iff (E := fun i ω => X₀ ω i)).1 h_x_nonneg
  have hX₁ : uniform_random_variable fun ω => X₀ ω ⟨0, hN⟩ := hU.1 ⟨0, hN⟩
  obtain ⟨u₀, h_u0_le_u, hd₀⟩ := h _ hX₁
  obtain ⟨I, hI⟩ := h_u0_le_u.fin.exists_index_set
  obtain ⟨I₂, hI₂⟩ := hX₁.1
  obtain ⟨σ, J, hσ, -, left_kernel_of_one_minus_eps⟩ := kernel_distance_bounds.existence_of_disjoint_families (I ∪ I₂) ∅
  have hw₀ := hI (I ∪ I₂) Finset.subset_union_left
  have one_point_weighted_sum_probabilistic_independence_bounds : DependsOn (fun ω => X₀ ω ⟨0, hN⟩) ((I ∪ I₂ : Finset pair_index_type_entropy_decomposition_determinant) : Set pair_index_type_entropy_decomposition_determinant) := fun ω ω' h' =>
    hI₂ fun n hn => h' n (by rw [Finset.coe_union]; exact Or.inr hn)
  have term_fwmjwm : ∀ i : Fin N, DependsOn (loc_action (σ i) fun ω => X₀ ω ⟨0, hN⟩) (J i : Set pair_index_type_entropy_decomposition_determinant) :=
    fun i => depends_on_reindex_group_action_rational_approximation (hσ i) one_point_weighted_sum_probabilistic_independence_bounds
  have hJ' : Pairwise fun i j : Fin N => Disjoint (J i) (J j) := fun i j hij => left_kernel_of_one_minus_eps (Fin.val_injective.ne hij)
  have hX : uniform_random_variable fun ω (i : Fin N) => loc_action (σ i) (fun ω => X₀ ω ⟨0, hN⟩) ω :=
    (indep_pi_iff (E := fun (i : Fin N) => loc_action (σ i) fun ω => X₀ ω ⟨0, hN⟩)).2
      ⟨fun i => hX₁.loc_action (σ i), independent_family_measure.mutually_indep_of_disjoint_supports term_fwmjwm hJ'⟩
  have hU' := (indep_pi_iff (E := fun (i : Fin N) => loc_action (σ i) fun ω => X₀ ω ⟨0, hN⟩)).1 hX
  have hdist : ∀ i : Fin N, dist (σ i • u₀) (y.Y (loc_action (σ i) fun ω => X₀ ω ⟨0, hN⟩)) ≤ o := fun i => by
    rw [← y.eqv (σ i) _ hX₁, group_action_isometry_group_action_rational_approximation]
    exact hd₀
  have ho : 0 ≤ o := dist_nonneg.trans hd₀
  refine ⟨_, hX, fun i => σ i • u₀, fun i => IsRat.g w.f_prime_additive h_u0_le_u (σ i), ?_⟩
  have hx : ∀ i : Fin N, renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 (J i) (c i • σ i • u₀) ∧ (c i • σ i • u₀).step_mean = 0 := fun i =>
    support_subset_under_scaling ⟨step_in_sub_implies_predicate fun a => finite_strict_complete_distance.cover_membership_implies_cover_op
      (concentration_and_measure_bounds.disjoint_laplace_transform.step_function_nonvanishing_transfer (hσ i) hw₀ a), (IsRat.g w.f_prime_additive h_u0_le_u (σ i)).mean⟩ (c i)
  have hx' : ∀ i : Fin N, renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 (J i) (c i • y.Y (loc_action (σ i) fun ω => X₀ ω ⟨0, hN⟩)) ∧
      (c i • y.Y (loc_action (σ i) fun ω => X₀ ω ⟨0, hN⟩)).step_mean = 0 := fun i =>
    support_subset_under_scaling ⟨stabilizer_of_coloring.indep_implies_determined (fun g hg => y.fix _ (hU'.1 i) g hg) (term_fwmjwm i), y.mean _ (hU'.1 i)⟩ (c i)
  have hb := concentration_and_measure_bounds.disjoint_laplace_transform.dist_pairwise_sum_pythagorean hJ' hx hx'
  change dist (span_of_finset_pairwise Finset.univ fun i => c i • σ i • u₀)
    (span_of_finset_pairwise Finset.univ fun i => c i • y.Y (loc_action (σ i) fun ω => X₀ ω ⟨0, hN⟩)) ≤ _
  have hsum : ∑ i, dist (c i • σ i • u₀) (c i • y.Y (loc_action (σ i) fun ω => X₀ ω ⟨0, hN⟩)) ^ 2 ≤
      N * o ^ 2 := by
    calc _ ≤ ∑ _i : Fin N, o ^ 2 := Finset.sum_le_sum fun i _ => by
          rw [normed_smul_metric_space.dist_smul_nnreal]
          have h1 : (c i : ℝ) ≤ 1 := hc i
          have h2 := hdist i
          have h3 : 0 ≤ dist (σ i • u₀) (y.Y (loc_action (σ i) fun ω => X₀ ω ⟨0, hN⟩)) := dist_nonneg
          have h4 : (c i : ℝ) * dist (σ i • u₀) (y.Y (loc_action (σ i) fun ω => X₀ ω ⟨0, hN⟩)) ≤ o :=
            le_trans (mul_le_of_le_one_left h3 h1) h2
          exact pow_le_pow_left₀ (mul_nonneg (c i).2 h3) h4 2
      _ = N * o ^ 2 := by simp
  calc _ ≤ |dist (span_of_finset_pairwise Finset.univ fun i => c i • σ i • u₀)
        (span_of_finset_pairwise Finset.univ fun i => c i • y.Y (loc_action (σ i) fun ω => X₀ ω ⟨0, hN⟩))| := le_abs_self _
    _ ≤ Real.sqrt (N * o ^ 2) := Real.abs_le_sqrt (hb.trans_le hsum)
    _ = Real.sqrt N * o := by rw [Real.sqrt_mul (Nat.cast_nonneg N), Real.sqrt_sq ho]

private theorem box_index_bound (l : Fin (ceiling_step_count β r + 1)) : normalized_level_factor β r l ≤ 1 := by
  unfold normalized_level_factor
  apply div_le_one_of_le₀ _ (by positivity)
  have hl := l.isLt
  exact_mod_cast (show ceiling_step_count β r - (l : ℕ) + r ≤ total_step_count β r by unfold total_step_count; omega)

private theorem sum_zero_is_zero_group_action_rational_approximation {ι : Type} (s : Finset ι) : span_of_finset_pairwise s (fun _ : ι => (0 : w.A.M.F)) = 0 := by
  unfold span_of_finset_pairwise
  induction s.toList with
  | nil => rfl
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons]
    rw [ih]
    exact normed_smul_metric_space.op_zero_right 0

private theorem box_congruence_equiv {q : ℕ} [NeZero q] (y : approximation_data_field_sieve_construction w (canonical_submodule_pair.Box fun _ : Φ × Fin (r + 1) => q))
    (total_bound : product_finite_type → canonical_submodule_pair.Box fun _ : integral_section_main Φ β r => q) (X : product_finite_type → (Fin (ceiling_step_count β r + 1) → canonical_submodule_pair.Box fun _ : Φ × Fin (r + 1) => q))
    (hX : uniform_random_variable X) (g : equiv_relabeling_as_monodromy_matrix) (hg : loc_action g X = fun ω => box_index_equiv q (total_bound ω)) :
    (lift_scaled_box (β := β) y).Y total_bound = g • (approximation_data_field_sieve_construction.iInf_mem_x fun l => y.smul (normalized_level_factor β r l)).Y X := by
  rw [(approximation_data_field_sieve_construction.iInf_mem_x fun l => y.smul (normalized_level_factor β r l)).eqv g X hX, hg]
  rfl

theorem box_rational_point_bound {S S₁ δ : ℝ} (hr : parameter_constraints_predicate_height_bounds S S₁ δ) {q : ℕ} [NeZero q]
    {y : approximation_data_field_sieve_construction w (canonical_submodule_pair.Box fun _ : Φ × Fin (r + 1) => q)} {R D o : ℝ}
    (hR : ((ceiling_step_count β r : ℝ) + 1) * (R + 1) ≤ S₁)
    (hD : ((ceiling_step_count β r : ℝ) + 1) * D + ((ceiling_step_count β r : ℝ) + 1) * S₁ ^ 6 * Real.log S ≤ S) (h : shift_invariance_bounds y R D o) :
    shift_invariance_bounds (lift_scaled_box (β := β) y) (((ceiling_step_count β r : ℝ) + 1) * (R + δ))
      ((∑ l, (normalized_level_factor β r l : ℝ)) * D + ((ceiling_step_count β r : ℝ) + 1) * S₁ ^ 6 * Real.log S)
      (Real.sqrt ((ceiling_step_count β r : ℝ) + 1) * o + δ) := by
  intro total_bound h_span_bound
  have hX' : uniform_random_variable fun ω => box_index_equiv (Φ := Φ) (β := β) (r := r) q (total_bound ω) :=
    composition_preserves_property_predicate_height_bounds (matrix_word_data.equiv_is_valid _) total_bound h_span_bound
  obtain ⟨X, hX, u, hu, hd⟩ := exists_independent_rename h (Nat.succ_pos _) _ hX' (fun l => normalized_level_factor β r l) box_index_bound
  obtain ⟨g, hg⟩ := uniform_random_variable.conj hX hX'
  obtain ⟨ω, hΛ⟩ := hr.leaf_x
  have hS := hr.s_lower_bound_2
  have hS₁ := hr.h_height_lower_bound_2
  have h_s1_le_s := hr.s_one_le_s
  have hS0 : (0 : ℝ) < S := by linarith
  have h_s1_nonneg : (0 : ℝ) < S₁ := by linarith
  have h_delta_nonneg_3 : 0 ≤ δ := le_trans (by positivity) hr.delta_lower_bound
  have nonvanishing_log_representation : 0 ≤ Real.log S := Real.log_nonneg (by linarith)
  have r_nonneg : 0 ≤ R := (hu 0).range.ball_radius_nonneg_probabilistic_independence_bounds_3 (submodule_index_one w.A)
  set n : ℝ := (ceiling_step_count β r : ℝ) + 1 with hn
  have hn1 : 1 ≤ n := by rw [hn]; linarith [(Nat.cast_nonneg (ceiling_step_count β r) : (0 : ℝ) ≤ ceiling_step_count β r)]
  have h_card_le_n : ((Finset.univ : Finset (Fin (ceiling_step_count β r + 1))).card : ℝ) = n := by
    rw [Finset.card_univ, Fintype.card_fin, hn]; push_cast; ring
  have hc1 : ∀ l, (normalized_level_factor β r l : ℝ) ≤ 1 := fun l => by exact_mod_cast box_index_bound l
  have hc0 : ∀ l, (0 : ℝ) ≤ normalized_level_factor β r l := fun l => (normalized_level_factor β r l).2
  have hnR : n * R + 1 ≤ S₁ := by nlinarith
  have hRS : R ≤ S := by nlinarith
  have h_last_hyp_2 : D ≤ S := by
    have reduction_coordinate_height_dichotomy : 0 ≤ n * S₁ ^ 6 * Real.log S := by positivity
    rcases le_or_gt 0 D with hD0 | hD0
    · nlinarith
    · linarith
  have hcard : ((Finset.univ : Finset (Fin (ceiling_step_count β r + 1))).card : ℝ) ≤ S := by
    rw [h_card_le_n]; nlinarith
  have h_delta_le_s : 1 / S ≤ δ := le_trans (one_div_le_one_div_of_le h_s1_nonneg h_s1_le_s) hr.delta_lower_bound
  have h_lambda_nonneg_2 : S ^ 70 ≤ ω.Λ := le_trans (pow_le_pow_right₀ (by linarith) (by norm_num)) hΛ
  obtain ⟨v, boolean_component_weight, h_forall_k_j, -⟩ := rat_approx_finite_set w.f_prime_additive ω hS h_delta_le_s hr.delta_le_one_3 Finset.univ hcard
    (u := fun l => normalized_level_factor β r l • u l) (R := fun l => (normalized_level_factor β r l : ℝ) * R)
    (B := fun l => (normalized_level_factor β r l : ℝ) * D) (fun l _ => IsRat.smul w.f_prime_additive (hu l) _)
    (fun l _ => le_trans (mul_le_of_le_one_left r_nonneg (hc1 l)) hRS)
    (fun l _ => by
      rcases le_or_gt 0 D with hD0 | hD0
      · exact le_trans (mul_le_of_le_one_left hD0 (hc1 l)) h_last_hyp_2
      · exact le_trans (mul_nonpos_of_nonneg_of_nonpos (hc0 l) hD0.le) hS0.le) h_lambda_nonneg_2
  have h_sum_eq_6 : ∑ l, (normalized_level_factor β r l : ℝ) * R ≤ n * R := by
    calc ∑ l, (normalized_level_factor β r l : ℝ) * R ≤ ∑ _l : Fin (ceiling_step_count β r + 1), R :=
          Finset.sum_le_sum fun l _ => mul_le_of_le_one_left r_nonneg (hc1 l)
      _ = n * R := by rw [Finset.sum_const, nsmul_eq_mul, h_card_le_n]
  have sum_nonneg_6 : 0 ≤ ∑ l, (normalized_level_factor β r l : ℝ) * R :=
    Finset.sum_nonneg fun l _ => mul_nonneg (hc0 l) r_nonneg
  have h5 : (2 * 10 ^ 5 : ℝ) ≤ S₁ ^ 5 :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hS₁ 5)
  have h_approx_bound_24 : 2 * 10 ^ 5 * (∑ l, (normalized_level_factor β r l : ℝ) * R + 1) ≤ S₁ ^ 6 := by
    calc 2 * 10 ^ 5 * (∑ l, (normalized_level_factor β r l : ℝ) * R + 1) ≤ S₁ ^ 5 * S₁ :=
          mul_le_mul h5 (by linarith) (by positivity) (by positivity)
      _ = S₁ ^ 6 := by ring
  refine ⟨g • v, (IsRat.g w.f_prime_additive boolean_component_weight g).mono ?_ ?_, ?_⟩
  · nlinarith
  · rw [h_card_le_n, Finset.sum_mul]
    have := mul_le_mul_of_nonneg_left h_approx_bound_24 (mul_nonneg (by linarith : (0 : ℝ) ≤ n) nonvanishing_log_representation)
    nlinarith
  · rw [box_congruence_equiv y total_bound X hX g hg, group_action_isometry_group_action_rational_approximation]
    have hN : Real.sqrt ((ceiling_step_count β r + 1 : ℕ) : ℝ) = Real.sqrt n := by rw [hn]; push_cast; ring_nf
    rw [hN] at hd
    calc _ ≤ dist v (span_of_finset_pairwise Finset.univ fun l => normalized_level_factor β r l • u l) +
          dist (span_of_finset_pairwise Finset.univ fun l => normalized_level_factor β r l • u l)
            ((approximation_data_field_sieve_construction.iInf_mem_x fun l => y.smul (normalized_level_factor β r l)).Y X) := dist_triangle _ _ _
      _ ≤ δ + Real.sqrt n * o := add_le_add h_forall_k_j hd
      _ = Real.sqrt n * o + δ := by ring

theorem box_complexity_bound {q : ℕ} [NeZero q] (y : approximation_data_field_sieve_construction w (canonical_submodule_pair.Box fun _ : Φ × Fin (r + 1) => q)) :
    y_common_value (lift_scaled_box (β := β) y) ≤ Real.sqrt ((ceiling_step_count β r : ℝ) + 1) * y_common_value y := by
  have hy0 : 0 ≤ y_common_value y := by
    unfold y_common_value
    split_ifs
    · exact dist_nonneg
    · exact le_rfl
  by_cases hex : ∃ X : product_finite_type → canonical_submodule_pair.Box (fun _ : integral_section_main Φ β r => q), uniform_random_variable X
  · obtain ⟨total_bound, h_span_bound⟩ := hex
    have hX' : uniform_random_variable fun ω => box_index_equiv (Φ := Φ) (β := β) (r := r) q (total_bound ω) :=
      composition_preserves_property_predicate_height_bounds (matrix_word_data.equiv_is_valid _) total_bound h_span_bound
    have hU := (indep_pi_iff (E := fun l ω => box_index_equiv (Φ := Φ) (β := β) (r := r) q (total_bound ω) l)).1 hX'
    have hx : ∀ l : Fin (ceiling_step_count β r + 1),
        probabilistic_independence_bounds.stabilizer_of_coloring (fun ω => box_index_equiv (Φ := Φ) (β := β) (r := r) q (total_bound ω) l)
          (normalized_level_factor β r l • y.Y fun ω => box_index_equiv (Φ := Φ) (β := β) (r := r) q (total_bound ω) l) ∧
        (normalized_level_factor β r l • y.Y fun ω => box_index_equiv (Φ := Φ) (β := β) (r := r) q (total_bound ω) l).step_mean = 0 :=
      fun l => scalar_mul_preserves_vanishing ⟨y.fix _ (hU.1 l), y.mean _ (hU.1 l)⟩ _
    have hx0 : ∀ l : Fin (ceiling_step_count β r + 1),
        probabilistic_independence_bounds.stabilizer_of_coloring (fun ω => box_index_equiv (Φ := Φ) (β := β) (r := r) q (total_bound ω) l) (0 : w.A.M.F) ∧
        (0 : w.A.M.F).step_mean = 0 := fun l => ⟨fun g _ => smul_zero_eq_zero_indexed_family_kernel_3 g, step_function_structure_entropy_decomposition_determinant.F_map_mean_zero⟩
    have hb := (product_dist_and_barycenter w.A hU.2 hx hx0).1
    rw [sum_zero_is_zero_group_action_rational_approximation] at hb
    rw [y_common_value_witness _ total_bound h_span_bound]
    change norm_from_origin (span_of_finset_pairwise Finset.univ fun l => normalized_level_factor β r l • y.Y fun ω => box_index_equiv (Φ := Φ) (β := β) (r := r) q (total_bound ω) l) ≤ _
    have log_height_bound : ∀ l : Fin (ceiling_step_count β r + 1),
        dist (normalized_level_factor β r l • y.Y fun ω => box_index_equiv (Φ := Φ) (β := β) (r := r) q (total_bound ω) l) 0 ^ 2 ≤ y_common_value y ^ 2 := by
      intro l
      have e1 : dist (normalized_level_factor β r l • y.Y fun ω => box_index_equiv (Φ := Φ) (β := β) (r := r) q (total_bound ω) l) 0 =
          (normalized_level_factor β r l : ℝ) * y_common_value y := by
        rw [y_common_value_witness y _ (hU.1 l), ← normed_smul_metric_space.norm_smul_nnreal]
        rfl
      rw [e1]
      have h1 : (normalized_level_factor β r l : ℝ) ≤ 1 := by exact_mod_cast box_index_bound l
      have h2 : (normalized_level_factor β r l : ℝ) * y_common_value y ≤ y_common_value y := mul_le_of_le_one_left hy0 h1
      exact pow_le_pow_left₀ (mul_nonneg (normalized_level_factor β r l).2 hy0) h2 2
    have hsum : ∑ l : Fin (ceiling_step_count β r + 1),
        dist (normalized_level_factor β r l • y.Y fun ω => box_index_equiv (Φ := Φ) (β := β) (r := r) q (total_bound ω) l) 0 ^ 2 ≤
        ((ceiling_step_count β r : ℝ) + 1) * y_common_value y ^ 2 := by
      calc _ ≤ ∑ _l : Fin (ceiling_step_count β r + 1), y_common_value y ^ 2 := Finset.sum_le_sum fun l _ => log_height_bound l
        _ = ((ceiling_step_count β r : ℝ) + 1) * y_common_value y ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
    have quadratic_form_real_part_nonnegativity : (0 : ℝ) ≤ (ceiling_step_count β r : ℝ) + 1 := by positivity
    calc norm_from_origin (span_of_finset_pairwise Finset.univ fun l => normalized_level_factor β r l • y.Y fun ω => box_index_equiv (Φ := Φ) (β := β) (r := r) q (total_bound ω) l)
        ≤ |dist (span_of_finset_pairwise Finset.univ fun l => normalized_level_factor β r l • y.Y fun ω =>
            box_index_equiv (Φ := Φ) (β := β) (r := r) q (total_bound ω) l) 0| := le_abs_self _
      _ ≤ Real.sqrt (((ceiling_step_count β r : ℝ) + 1) * y_common_value y ^ 2) := Real.abs_le_sqrt (hb.trans_le hsum)
      _ = Real.sqrt ((ceiling_step_count β r : ℝ) + 1) * y_common_value y := by rw [Real.sqrt_mul quadratic_form_real_part_nonnegativity, Real.sqrt_sq hy0]
  · have h0 : y_common_value (lift_scaled_box (β := β) y) = 0 := by
      unfold y_common_value
      simp [hex]
    rw [h0]
    positivity

end spectral_character_approximation.main_sieve_estimate.group_action_rational_approximation
