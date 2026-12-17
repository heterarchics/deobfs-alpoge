module
public import Proofs.weighted_sum_construction_3
public import Proofs.equidistribution_cone_inclusion
import Proofs.cone_scalar_mul_evaluation
import Proofs.cone_approximation_bounds_3
import Proofs.cone_decomposition_validity
import Proofs.cone_construction_properties
import Proofs.binomial_triangular_matrix
import Proofs.det_truncation_invariance
import Proofs.independent_rename_partition
import Proofs.convex_set_binary_op

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.normalization_structure.cone_construction_equidistribution
open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space katet_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.Filter spectral_character_approximation.normalization_structure

section Local

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : zeta_measure_structure D) {n : ℕ}

private theorem measurable_bounded_implies {f : ℝ → ℕ} (hfm : Measurable f) (bilinear_form_neg_left : ∀ μ, f μ ≤ n) : additive_combinatorics_sieve.decreasing_truncated_sequence_prop n (truncation_cone_approximation.of_submodule f) := by
  refine ⟨fun j => ?_, ⟨1, fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · unfold truncation_cone_approximation.of_submodule
    exact Measurable.ite (measurableSet_lt measurable_const hfm) measurable_const measurable_const
  · unfold truncation_cone_approximation.of_submodule
    split_ifs <;> simp
  · unfold truncation_cone_approximation.of_submodule
    split_ifs with h₁ h₂ <;> simp <;> omega
  · funext μ
    have := bilinear_form_neg_left μ
    simp only [truncation_cone_approximation.of_submodule, Pi.zero_apply]
    rw [ite_eq_right_iff]
    intro h
    exact absurd h (by omega)

private theorem scaled_function {f : ℝ → ℕ} (hfm : Measurable f) (bilinear_form_neg_left : ∀ μ, f μ ≤ n) {q : ℕ} (c : Fin (q + 1) → ℕ)
    (t : ℝ≥0) : all_satisfy_predicate n (t • truncation_cone_approximation.scaled_indicator_tuple c f) := fun i => by
  have : (t • truncation_cone_approximation.scaled_indicator_tuple c f) i = (t * (c i : ℝ≥0)) • truncation_cone_approximation.of_submodule f := by
    funext j μ
    simp [truncation_cone_approximation.scaled_indicator_tuple, nsmul_eq_mul, mul_assoc]
  rw [this]
  exact scalar_mul_preserves_bound (measurable_bounded_implies hfm bilinear_form_neg_left) _

private theorem scalar_action_commutes {q : ℕ} {a : mono_data q} (ha : all_satisfy_predicate n a) (g : equiv_relabeling_as_monodromy_matrix) {E : product_finite_type → Fin (q + 1) → ZMod (p ^ n)}
    (hE : uniform_random_variable E) (u : option_int_type) : g • cone_family_by_option_int S n a E u = cone_family_by_option_int S n a (loc_action g E) u := by
  cases u with
  | none => exact (additive_combinatorics_sieve.Cone.transform_preserves_validity S (fun i => ha _)).eqv g E hE
  | some w => exact (additive_combinatorics_sieve.Cone.transform_preserves_validity S ha).eqv g _ (finsupp_weight_graded_submodule.elementary_map_preserves_property hE _)

private theorem eqv_of_cone_construction_equidistribution_2 {ϖ : ℝ≥0} {f : ℝ → ℕ} (hfm : Measurable f) (bilinear_form_neg_left : ∀ μ, f μ ≤ n) (m k : ℕ) :
    Eqv (truncation_cone_approximation.weighted_average_moment_function S n ϖ m k f) := by
  intro g E hE
  have hT₁ := scaled_function hfm bilinear_form_neg_left (fun i : Fin (m + 1) => 3 * (m - (i : ℕ))) ϖ
  have hT₃ := scaled_function hfm bilinear_form_neg_left (fun i : Fin (m + 1) => 4 * (m - (i : ℕ) + k)) ϖ
  unfold truncation_cone_approximation.weighted_average_moment_function
  rw [smul_comm g ϖ⁻¹, sum_map_equivariance]
  refine congrArg (fun z => ϖ⁻¹ • fibonacci_map_zmod_p p (truncation_cone_approximation.three_point_finset p) z (option_int_type.mk_word p (some 0))) (funext fun v => ?_)
  unfold truncation_cone_approximation.three_branch_moment_function
  split_ifs
  · exact scalar_action_commutes S hT₃ g hE _
  · exact scalar_action_commutes S hT₁ g hE _
  · exact scalar_action_commutes S hT₁ g hE _

end Local

theorem measure_bounded_by_n (g : Parameters) {f : ℕ → ℕ} {n : ℕ} (bilinear_form_neg_left : ∀ i, f i ≤ n) (μ : ℝ) : weighted_sum_over_partition g f μ ≤ n := by
  have hdisj : ∀ i j : ℕ, ∀ μ, μ ∈ g.pairing_map i → μ ∈ g.pairing_map j → i = j := by
    intro i j μ hi hj
    by_contra kernel_nonzero_2
    rcases Nat.lt_or_gt_of_ne kernel_nonzero_2 with h | h
    · have h1 : g.β * Real.exp ((i + 1 : ℕ) * g.η) ≤ g.β * Real.exp (j * g.η) := by
        gcongr
        · exact g.beta_pos_x.le
        · exact g.h_eta_pos_4.le
        · exact_mod_cast h
      have := hi.2
      have := hj.1
      push_cast at h1
      linarith
    · have h1 : g.β * Real.exp ((j + 1 : ℕ) * g.η) ≤ g.β * Real.exp (i * g.η) := by
        gcongr
        · exact g.beta_pos_x.le
        · exact g.h_eta_pos_4.le
        · exact_mod_cast h
      have := hj.2
      have := hi.1
      push_cast at h1
      linarith
  unfold weighted_sum_over_partition
  by_cases hex : ∃ i ∈ Finset.range g.K, μ ∈ g.pairing_map i
  · obtain ⟨i, h_dim_extension, hμ⟩ := hex
    rw [Finset.sum_eq_single_of_mem i h_dim_extension fun j _ hji => if_neg fun log_height_bound_2 => hji (hdisj j i μ log_height_bound_2 hμ)]
    rw [if_pos hμ]
    exact bilinear_form_neg_left i
  · push_neg at hex
    rw [Finset.sum_eq_zero fun i hi => if_neg (hex i hi)]
    exact Nat.zero_le _

theorem measurable_cone_construction_equidistribution (g : Parameters) (f : ℕ → ℕ) : Measurable (weighted_sum_over_partition g f) := by
  unfold weighted_sum_over_partition
  refine Finset.measurable_sum _ fun i _ => ?_
  exact Measurable.ite measurableSet_Ioc measurable_const measurable_const

theorem eqv_of_cone_construction_equidistribution_3 {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} (n : ℕ) (ϖ : ℝ≥0) (m k : ℕ) (g : Parameters) {f : ℕ → ℕ} (bilinear_form_neg_left : ∀ i, f i ≤ n)
    (P : Nat.Primes) : Eqv (build_W_prime_M_F_from_E (w := w) n ϖ m k g f P) := by
  intro γ E hE
  by_cases h : 7 ≤ (P : ℕ)
  · simp only [build_W_prime_M_F_from_E, dif_pos h]
    exact eqv_of_cone_construction_equidistribution_2 (w.sys P h) (measurable_cone_construction_equidistribution g f) (measure_bounded_by_n g bilinear_form_neg_left) m k γ _ (equidistribution_preserved_under_inclusion hE)
  · simp only [build_W_prime_M_F_from_E, dif_neg h]
    exact smul_zero_eq_zero_indexed_family_kernel_3 γ

theorem eqv_cone_construction {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} (n m : ℕ) (hmn : m ≤ n) (g : Parameters) (i₀ kl uniform_zero_bound : ℕ) (P : Nat.Primes) :
    Eqv (fun E : product_finite_type → Unit × Fin (m + 1) → ZMod ((P : ℕ) ^ n) => if h : 7 ≤ (P : ℕ) then
      additive_combinatorics_sieve.Cone.cone_module_from_family (w.sys P h) n (fun i => (5 * m : ℝ≥0) • pairing_pattern_structure.weighted_sum_indicator_sieve_approximation_main_theorems g (κ := 1) i₀ kl uniform_zero_bound ((0 : Fin 1), i))
        (fun o i => E o ((), i)) else (0 : (w.core P).W'.M.F)) := by
  intro γ E hE
  by_cases h : 7 ≤ (P : ℕ)
  · simp only [dif_pos h]
    exact (additive_combinatorics_sieve.Cone.transform_preserves_validity (w.sys P h) fun i => scalar_mul_preserves_bound (cone_bound_from_g g hmn i₀ kl uniform_zero_bound _) _).eqv γ _
      (equidistribution_preserved_under_inclusion hE)
  · simp only [dif_neg h]
    exact smul_zero_eq_zero_indexed_family_kernel_3 γ

end spectral_character_approximation.normalization_structure.cone_construction_equidistribution
