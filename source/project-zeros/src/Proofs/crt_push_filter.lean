module

public import Proofs.zmod_crt_lift
import Proofs.approximation_transfer_2
import Proofs.tower_map_additivity
import Proofs.crt_convex_body_product
import Proofs.product_metric_decomp
import Proofs.convolution_measurable_entropy
import Proofs.vojta_zmod_two_decomposition
import Proofs.convex_cone_partial_sums
import Proofs.kernel_equivariance_local
import Proofs.approximation_independence
import Proofs.convex_finsum_properties
import Proofs.equidistribution_independence
import Proofs.projection_renaming_subgroup
import Proofs.independent_rename_partition
import Proofs.normed_cone_structure
import Proofs.lattice_eval_orthogonal

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.Filter.crt_lift_and_zmod_family

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

namespace crt_pushforward_filter

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve}

theorem mfs_homogeneity {Γ : Type} (X : product_finite_type → Γ) (K : ℝ≥0) (z : w.A.M.F) :
    preserves_truncation X (K • z) = K • preserves_truncation X z := by
  have hc := fixed_set_of_cocycle_nonempty_closed (X := w.A.M.F) X
  have hp := projection_properties_probabilistic_independence_bounds_3 hc.1 hc.2 z
  refine renaming_stabilizer_and_projections.projection_uniqueness hc.1 hc.2 (hc.1.smul K _ hp.1) (fun y hy => ?_) ?_
  · rw [inner_smul_left_nnreal, inner_smul_left_nnreal]
    exact mul_le_mul_of_nonneg_left (hp.2.2.1 y hy) K.2
  · rw [norm_smul_nnreal, smul_invariant_dist, show preserves_truncation X z = katet_metric_space.proj {y | stabilizer_of_coloring X y} z from rfl, hp.2.1]
    apply le_of_eq
    ring

theorem push_eq_on_agreeing_fibers {Γ Φ : Type} [Fintype Γ] [Fintype Φ] {y y' : approximation_data_field_sieve_construction w (Γ × Φ)} (X : product_finite_type → Γ)
    (h : ∀ U : product_finite_type → Φ, uniform_random_variable (shifted_pair X U) → y.Y (shifted_pair X U) = y'.Y (shifted_pair X U)) :
    (matrix_word_data.push y).Y X = (matrix_word_data.push y').Y X := by
  show matrix_word_data.pushforward_map_predicate_height_bounds y X = matrix_word_data.pushforward_map_predicate_height_bounds y' X
  unfold matrix_word_data.pushforward_map_predicate_height_bounds
  split_ifs with h1
  · rw [h _ h1.choose_spec]
  · rfl

theorem fiber_extension_exists {Γ Φ : Type} [Fintype Γ] [Fintype Φ] [Nonempty Φ] {X : product_finite_type → Γ}
    (hX : uniform_random_variable X) : ∃ U : product_finite_type → Φ, uniform_random_variable (shifted_pair X U) := by
  obtain ⟨U, hU, hi⟩ := exists_independent_rename Φ hX.1
  exact ⟨U, indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨hX, hU, hi.symm⟩⟩

theorem chinese_remainder_fst {n j : ℕ} (hnj : n ≤ j) (p : ZMod (2 ^ n) × ZMod (2 ^ (j - n))) :
    (((min_add_x n j p).val : ℕ) : ZMod (2 ^ n)) = p.1 := by
  rw [crt_combine_val hnj, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero, ZMod.natCast_zmod_val]

theorem chinese_remainder_snd {n j : ℕ} (hnj : n ≤ j) (p : ZMod (2 ^ n) × ZMod (2 ^ (j - n))) :
    (min_add_x n j p).val / 2 ^ n = p.2.val := by
  have hP : 0 < 2 ^ n := by positivity
  rw [crt_combine_val hnj, Nat.add_mul_div_left _ _ hP, Nat.div_eq_of_lt (ZMod.val_lt p.1), zero_add]

def crt_push_filter {n j : ℕ} (hnj : n ≤ j) (θ ρ : ℝ≥0) (F : approximation_data_field_sieve_construction w (ZMod (2 ^ j))) :
    approximation_data_field_sieve_construction w (ZMod (2 ^ n) × ZMod (2 ^ (j - n))) :=
  matrix_word_data.perturbed_element_construction ρ Prod.snd
    (matrix_word_data.preimage_2 _ (matrix_word_data.equiv_is_valid (Equiv.ofBijective _ (crt_encode_bijective hnj))) (approximation_data_field_sieve_construction.smul θ F))

theorem crt_push_bound_single {sc : sieve_parameter_context} {j : ℕ} (hj : sc.n ≤ j) (F : approximation_data_field_sieve_construction w (ZMod (2 ^ j))) (θ : ℝ≥0) {E : ℝ}
    (htop : ∀ B : product_finite_type → ZMod (2 ^ j), uniform_random_variable B →
      dist (preserves_truncation (fun o => ((B o).val : ZMod (2 ^ sc.n)))
          (F.Y B ⊞₂ (sc.T ^ 2).toNNReal • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => (B o).val / 2 ^ sc.n))
        (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => ((B o).val : ZMod (2 ^ sc.n))) ^ 2 ≤ E) :
    matrix_word_data.corner_distance_structure (matrix_word_data.push (crt_push_filter hj θ (θ * (sc.T ^ 2).toNNReal) F)) (approximation_data_field_sieve_construction.scaled_cycle θ) (θ * Real.sqrt E) := by
  intro A hA
  have hex := fiber_extension_exists (Φ := ZMod (2 ^ (j - sc.n))) hA
  have hU : uniform_random_variable (shifted_pair A hex.choose) := hex.choose_spec
  have h_push_eq : (matrix_word_data.push (crt_push_filter hj θ (θ * (sc.T ^ 2).toNNReal) F)).Y A =
      preserves_truncation A ((crt_push_filter hj θ (θ * (sc.T ^ 2).toNNReal) F).Y (shifted_pair A hex.choose)) := by
    show matrix_word_data.pushforward_map_predicate_height_bounds _ A = _
    rw [matrix_word_data.pushforward_map_predicate_height_bounds, dif_pos hex]
  have hB : uniform_random_variable fun o => min_add_x sc.n j (A o, hex.choose o) :=
    matrix_word_data.composition_preserves_property_predicate_height_bounds (matrix_word_data.equiv_is_valid (Equiv.ofBijective _ (crt_encode_bijective hj))) _ hU
  have ideal_restriction_norm_bound : (fun o => ((min_add_x sc.n j (A o, hex.choose o)).val : ZMod (2 ^ sc.n))) = A :=
    funext fun o => chinese_remainder_fst hj (A o, hex.choose o)
  have h_pow_bound_20 : kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o => (min_add_x sc.n j (A o, hex.choose o)).val / 2 ^ sc.n) =
      kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant hex.choose := by
    have e : (fun o => (min_add_x sc.n j (A o, hex.choose o)).val / 2 ^ sc.n) = fun o => (hex.choose o).val :=
      funext fun o => chinese_remainder_snd hj (A o, hex.choose o)
    rw [e]
    exact W_eq_of_mutual_equiv (fun _ _ h => congrArg ZMod.val h) (fun _ _ h => ZMod.val_injective _ h)
  have h1 := htop _ hB
  rw [ideal_restriction_norm_bound, h_pow_bound_20] at h1
  have hY : (crt_push_filter hj θ (θ * (sc.T ^ 2).toNNReal) F).Y (shifted_pair A hex.choose) =
      θ • (F.Y (fun o => min_add_x sc.n j (A o, hex.choose o)) ⊞₂
        (sc.T ^ 2).toNNReal • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant hex.choose) := by
    rw [smul_dist_add, ← mul_smul]
    rfl
  rw [h_push_eq, hY, mfs_homogeneity]
  show dist (θ • _) (θ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant A) ≤ _
  rw [normed_smul_metric_space.dist_smul_eq_mul_dist_v2]
  gcongr
  exact (le_abs_self _).trans (Real.abs_le_sqrt h1)

def crt_push_filter_multilevel {sc : sieve_parameter_context} {κ m : ℕ} {k : Fin (m + 1) → ℕ} (hk : ∀ i, sc.n ≤ k i) (θ ρ : ℝ≥0)
    (F : ∀ i, approximation_data_field_sieve_construction w (ZMod (2 ^ k i))) :
    ∀ α : is_norm_on_R2 κ m, approximation_data_field_sieve_construction w (ZMod (2 ^ sc.n) × ZMod (2 ^ (k α.2 - sc.n))) :=
  fun α => crt_push_filter (hk α.2) θ ρ (F α.2)

theorem sqrt_sum_const_sq {σ : Type} [Fintype σ] (θ : ℝ≥0) (E : ℝ) :
    Real.sqrt (∑ _α : σ, ((θ : ℝ) * Real.sqrt E) ^ 2) = θ * Real.sqrt (Fintype.card σ * E) := by
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  by_cases hE : 0 ≤ E
  · rw [mul_pow, Real.sq_sqrt hE, ← mul_assoc, mul_comm (Fintype.card σ : ℝ), mul_assoc,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (NNReal.coe_nonneg θ)]
  · push_neg at hE
    have h2 : (Fintype.card σ : ℝ) * E ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hE.le
    rw [Real.sqrt_eq_zero'.2 hE.le, Real.sqrt_eq_zero'.2 h2]
    simp

end crt_pushforward_filter

theorem multilevel_crt_bound {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {κ m : ℕ} {k : Fin (m + 1) → ℕ} (hk : ∀ i, sc.n ≤ k i)
    {a : ℕ → ℝ → ℝ≥0} (J : ∀ i, w.field_sieve_data sc (2 ^ k i) a) (θ : ℝ≥0) {E : ℝ}
    (htop : ∀ i, ∀ B : product_finite_type → ZMod (2 ^ k i), uniform_random_variable B →
      dist (preserves_truncation (fun o => ((B o).val : ZMod (2 ^ sc.n)))
          ((J i).Y B ⊞₂ (sc.T ^ 2).toNNReal • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => (B o).val / 2 ^ sc.n))
        (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => ((B o).val : ZMod (2 ^ sc.n))) ^ 2 ≤ E) :
    matrix_word_data.corner_distance_structure
      (matrix_word_data.push (matrix_word_data.add
        (matrix_word_data.preimage_2 (prod_equiv_pi_zmod (κ := κ) hk) (matrix_word_data.equiv_is_valid (prod_equiv_pi_zmod (κ := κ) hk))
          (approximation_data_field_sieve_construction.smul θ (approximation_data_field_sieve_construction.iInf_mem_x fun α : is_norm_on_R2 κ m => (J α.2).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)))
        (matrix_word_data.perturbed_element_construction (θ * (sc.T ^ 2).toNNReal) Prod.snd matrix_word_data.zero_2)))
      (approximation_data_field_sieve_construction.scaled_cycle θ) (θ * Real.sqrt (Fintype.card (is_norm_on_R2 κ m) * E)) := by
  have hN := matrix_word_data.corner_distance_structure.iInf_mem_x (F := fun α => matrix_word_data.push (crt_pushforward_filter.crt_push_filter_multilevel (κ := κ) hk θ (θ * (sc.T ^ 2).toNNReal)
      (fun i => (J i).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) α))
    (F' := fun _ : is_norm_on_R2 κ m => approximation_data_field_sieve_construction.scaled_cycle (w := w) (Γ := ZMod (2 ^ sc.n)) θ)
    fun α => crt_pushforward_filter.crt_push_bound_single (hk α.2) _ θ (htop α.2)
  rw [crt_pushforward_filter.sqrt_sum_const_sq] at hN
  intro X hX
  obtain ⟨proper_analytic_action_4, h_not_in_ideal_3⟩ := (indep_pi_iff (E := fun α o => X o α)).1 hX
  have hR : (approximation_data_field_sieve_construction.scaled_cycle (w := w) θ).Y X =
      (approximation_data_field_sieve_construction.iInf_mem_x fun _ : is_norm_on_R2 κ m => approximation_data_field_sieve_construction.scaled_cycle (w := w) (Γ := ZMod (2 ^ sc.n)) θ).Y X := by
    show θ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant X = span_of_finset_pairwise Finset.univ fun α => θ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => X o α
    rw [← probabilistic_independence_bounds.scalar_mul_sum_commutes, additive_combinatorics_sieve.product_of_local_spaces w.A h_not_in_ideal_3 fun α => (proper_analytic_action_4 α).1]
  rw [crt_pushforward_filter.push_eq_on_agreeing_fibers (y' := matrix_word_data.preimage_2 matrix_word_data.pi_prod_distrib (matrix_word_data.equiv_is_valid matrix_word_data.pi_prod_distrib)
      (approximation_data_field_sieve_construction.iInf_mem_x (crt_pushforward_filter.crt_push_filter_multilevel (κ := κ) hk θ (θ * (sc.T ^ 2).toNNReal) fun i => (J i).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction))) X ?_,
    matrix_word_data.push_product_commutes _ X hX, hR]
  · exact hN X hX
  intro U hU
  have hV : uniform_random_variable fun o => matrix_word_data.pi_prod_distrib (shifted_pair X U o) :=
    matrix_word_data.composition_preserves_property_predicate_height_bounds (matrix_word_data.equiv_is_valid matrix_word_data.pi_prod_distrib) _ hU
  have map_cast_mul : uniform_random_variable U := (indep_pair_iff_probabilistic_independence_bounds_3.1 hU).2.1
  obtain ⟨-, h_indep_subset⟩ := (indep_pi_iff (E := fun α o => U o α)).1 map_cast_mul
  have hP := product_sum_tower_bounds.pushforward_additivity
    (fun α : is_norm_on_R2 κ m => matrix_word_data.preimage_2 _ (matrix_word_data.equiv_is_valid (Equiv.ofBijective _ (crt_encode_bijective (hk α.2))))
      (approximation_data_field_sieve_construction.smul θ (J α.2).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction))
    (fun _ => Prod.snd) (θ * (sc.T ^ 2).toNNReal) _ hV h_indep_subset
  refine Eq.trans ?_ hP.symm
  change (θ • approximation_data_field_sieve_construction.max_of_equivariance_maps _ _) ⊞₂ ((0 : w.A.M.F) ⊞₂ (θ * (sc.T ^ 2).toNNReal) • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant _) = _
  rw [midpoint_zero_left]
  unfold approximation_data_field_sieve_construction.max_of_equivariance_maps
  rw [probabilistic_independence_bounds.scalar_mul_sum_commutes]
  rfl

end spectral_character_approximation.Filter.crt_lift_and_zmod_family
