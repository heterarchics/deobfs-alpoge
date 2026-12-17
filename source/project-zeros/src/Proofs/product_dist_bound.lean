module
public import Proofs.product_metric_decomp
public import Proofs.crt_zmod_decomposition
public import Proofs.cone_tendsto_product_dist
public import Proofs.zmod_lift_independence
public import Proofs.coboundary_entropy

@[expose] public section

open scoped NNReal BigOperators
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.normed_smul_metric_space

variable (w : main_construction_data_additive_combinatorics_sieve)

theorem product_dist_bound_additive_combinatorics_sieve {σ : Type} [Fintype σ] [DecidableEq σ] {N : ℕ} {rho_image_in_ball_2 : ℕ} [NeZero rho_image_in_ball_2] (bounding_function_computation_height_and_lattice_definitions : σ → ℕ)
    [∀ α, NeZero (bounding_function_computation_height_and_lattice_definitions α)] (log_height_division_bound : ∀ α, bounding_function_computation_height_and_lattice_definitions α ∣ rho_image_in_ball_2) (Ω : σ → ℕ)
    (interval_submap : ∀ α, (product_finite_type → ZMod (bounding_function_computation_height_and_lattice_definitions α)) → w.A.M.F) (h_sigma_map S : σ → (product_finite_type → ZMod rho_image_in_ball_2) → w.A.M.F)
    (y_in_z_set : ∀ α X, uniform_random_variable X → stabilizer_of_coloring X (interval_submap α X) ∧ (interval_submap α X).step_mean = 0)
    (h_y_b : ∀ α X, uniform_random_variable X → stabilizer_of_coloring X (h_sigma_map α X) ∧ (h_sigma_map α X).step_mean = 0)
    (hS : ∀ α X, uniform_random_variable X → stabilizer_of_coloring X (S α X) ∧ (S α X).step_mean = 0) (r : ℝ≥0) {ρ : ℝ}
    (bound_holds : ∀ α (X : product_finite_type → ZMod rho_image_in_ball_2), uniform_random_variable X →
      dist ((interval_submap α (zmod_modular_reduction (bounding_function_computation_height_and_lattice_definitions α) X) ⊞₂ r • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun ω => (X ω).val / Ω α)) ⊞₂
          (h_sigma_map α X ⊞₂ r • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun ω => (X ω).val / Ω α)))
        (S α X ⊞₂ (2 * r) • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun ω => (X ω).val / Ω α)) ≤ ρ)
    (L : σ × Fin N → product_finite_type → ZMod rho_image_in_ball_2) (hL : uniform_random_variable fun ω k => L k ω) :
    dist ((span_of_finset_pairwise Finset.univ (fun k : σ × Fin N => interval_submap k.1 (zmod_modular_reduction (bounding_function_computation_height_and_lattice_definitions k.1) (L k))) ⊞₂
          r • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun ω (k : σ × Fin N) => (L k ω).val / Ω k.1)) ⊞₂
        (span_of_finset_pairwise Finset.univ (fun k : σ × Fin N => h_sigma_map k.1 (L k)) ⊞₂
          r • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun ω (k : σ × Fin N) => (L k ω).val / Ω k.1)))
      (span_of_finset_pairwise Finset.univ (fun k : σ × Fin N => S k.1 (L k)) ⊞₂
          (2 * r) • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun ω (k : σ × Fin N) => (L k ω).val / Ω k.1)) ≤
      ρ * Real.sqrt (Fintype.card σ * N) := by
  classical
  obtain ⟨h_lo, h_one_le_pow_13⟩ := indep_pi_iff.1 hL
  haveI boolean_component_weight : ∀ k : σ × Fin N, NeZero (rho_image_in_ball_2 / bounding_function_computation_height_and_lattice_definitions k.1) := fun k =>
    ⟨(Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne rho_image_in_ball_2)) (log_height_division_bound k.1))
      (Nat.pos_of_ne_zero (NeZero.ne (bounding_function_computation_height_and_lattice_definitions k.1)))).ne'⟩
  have h_shift_degree_eq := (indep_pi_iff.1 (independence_crt_family (fun k : σ × Fin N => bounding_function_computation_height_and_lattice_definitions k.1) (fun k => rho_image_in_ball_2 / bounding_function_computation_height_and_lattice_definitions k.1)
    (fun k => Nat.mul_div_cancel' (log_height_division_bound k.1)) L hL)).1
  have h_place_condition : ∀ k : σ × Fin N, uniform_random_variable (zmod_modular_reduction (bounding_function_computation_height_and_lattice_definitions k.1) (L k)) := fun k =>
    independent_family_measure.indep_fst (h_shift_degree_eq k)
  have loc_instance_2 : ∀ k : σ × Fin N, Loc (fun ω => (L k ω).val / Ω k.1) := fun k => (h_one_le_pow_13.1 k).comp (fun x : ZMod rho_image_in_ball_2 => x.val / Ω k.1)
  have h_shifted_pair_meas : ∀ k : σ × Fin N, measurable_wrt (fun ω => (L k ω).val / Ω k.1) (L k) := fun k ω ω' h => by
    simp only [h]
  have lin_indep_row : mutually_independent fun k : σ × Fin N => fun ω => (L k ω).val / Ω k.1 := mutually_independent.equidistribution_transfer_additive_combinatorics_sieve h_one_le_pow_13 h_shifted_pair_meas
  have h_height_bound_17 : kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun ω (k : σ × Fin N) => (L k ω).val / Ω k.1) =
      span_of_finset_pairwise Finset.univ (fun k : σ × Fin N => kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun ω => (L k ω).val / Ω k.1)) :=
    (product_of_local_spaces w.A lin_indep_row loc_instance_2).symm
  have hcf : ∀ k : σ × Fin N, measurable_wrt (zmod_modular_reduction (bounding_function_computation_height_and_lattice_definitions k.1) (L k)) (L k) := fun k ω ω' h => by
    simp only [zmod_modular_reduction, h]
  have ha : ∀ k : σ × Fin N, stabilizer_of_coloring (L k) (interval_submap k.1 (zmod_modular_reduction (bounding_function_computation_height_and_lattice_definitions k.1) (L k))) ∧
      (interval_submap k.1 (zmod_modular_reduction (bounding_function_computation_height_and_lattice_definitions k.1) (L k))).step_mean = 0 := fun k =>
    ⟨((y_in_z_set k.1 _ (h_place_condition k)).1).mono (hcf k), (y_in_z_set k.1 _ (h_place_condition k)).2⟩
  have hb : ∀ k : σ × Fin N, stabilizer_of_coloring (L k) (h_sigma_map k.1 (L k)) ∧ (h_sigma_map k.1 (L k)).step_mean = 0 := fun k => h_y_b k.1 _ (h_lo k)
  have hs : ∀ k : σ × Fin N, stabilizer_of_coloring (L k) (S k.1 (L k)) ∧ (S k.1 (L k)).step_mean = 0 := fun k => hS k.1 _ (h_lo k)
  have hf : ∀ k : σ × Fin N, stabilizer_of_coloring (L k) (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun ω => (L k ω).val / Ω k.1)) ∧
      (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun ω => (L k ω).val / Ω k.1)).step_mean = 0 := fun k =>
    ⟨(W_Z_satisfies_predicate (W := w.A.toadmissible_structure_entropy_decomposition_determinant) (loc_instance_2 k)).mono (h_shifted_pair_meas k), localized_coboundary_vanishes _ (loc_instance_2 k)⟩
  rw [h_height_bound_17, product_metric_sum_decomposition w.A h_one_le_pow_13 _ _ _ ha hb hf r, product_metric_double_perturbation w.A h_one_le_pow_13 _ _ hs hf r]
  have hcone : ∀ k : σ × Fin N, convex_cone_with_addition (zero_valued_set w.A (L k)) := fun k => admissible_set_property w.A (L k)
  have hx : ∀ k : σ × Fin N, ((interval_submap k.1 (zmod_modular_reduction (bounding_function_computation_height_and_lattice_definitions k.1) (L k)) ⊞₂
      r • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun ω => (L k ω).val / Ω k.1)) ⊞₂
      (h_sigma_map k.1 (L k) ⊞₂ r • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun ω => (L k ω).val / Ω k.1))) ∈ zero_valued_set w.A (L k) := fun k =>
    (hcone k).box _ ((hcone k).box _ (ha k) _ ((hcone k).smul r _ (hf k)))
      _ ((hcone k).box _ (hb k) _ ((hcone k).smul r _ (hf k)))
  have hx' : ∀ k : σ × Fin N, (S k.1 (L k) ⊞₂ (2 * r) • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun ω => (L k ω).val / Ω k.1)) ∈
      zero_valued_set w.A (L k) := fun k => (hcone k).box _ (hs k) _ ((hcone k).smul _ _ (hf k))
  have hsq := product_distance_squared w.A h_one_le_pow_13 _ _ hx hx'
  have hk : ∀ k : σ × Fin N, dist ((interval_submap k.1 (zmod_modular_reduction (bounding_function_computation_height_and_lattice_definitions k.1) (L k)) ⊞₂
      r • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun ω => (L k ω).val / Ω k.1)) ⊞₂
      (h_sigma_map k.1 (L k) ⊞₂ r • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun ω => (L k ω).val / Ω k.1)))
      (S k.1 (L k) ⊞₂ (2 * r) • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun ω => (L k ω).val / Ω k.1)) ≤ ρ := fun k =>
    bound_holds k.1 (L k) (h_lo k)
  have hcard : (Fintype.card (σ × Fin N) : ℝ) = Fintype.card σ * N := by
    simp [Fintype.card_prod, Fintype.card_fin]
  rw [← hcard]
  rcases isEmpty_or_nonempty (σ × Fin N) with he | kernel_nonzero_2
  · have : dist (span_of_finset_pairwise Finset.univ fun k : σ × Fin N => ((interval_submap k.1 (zmod_modular_reduction (bounding_function_computation_height_and_lattice_definitions k.1) (L k)) ⊞₂
        r • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun ω => (L k ω).val / Ω k.1)) ⊞₂
        (h_sigma_map k.1 (L k) ⊞₂ r • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun ω => (L k ω).val / Ω k.1))))
        (span_of_finset_pairwise Finset.univ fun k : σ × Fin N =>
          S k.1 (L k) ⊞₂ (2 * r) • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun ω => (L k ω).val / Ω k.1)) ^ 2 = 0 := by
      rw [hsq]; simp
    have h0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
    rw [h0]; simp
  · obtain ⟨k₀⟩ := kernel_nonzero_2
    have hρ : 0 ≤ ρ := le_trans dist_nonneg (hk k₀)
    have hle : ∑ k : σ × Fin N, dist ((interval_submap k.1 (zmod_modular_reduction (bounding_function_computation_height_and_lattice_definitions k.1) (L k)) ⊞₂
        r • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun ω => (L k ω).val / Ω k.1)) ⊞₂
        (h_sigma_map k.1 (L k) ⊞₂ r • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun ω => (L k ω).val / Ω k.1)))
        (S k.1 (L k) ⊞₂ (2 * r) • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun ω => (L k ω).val / Ω k.1)) ^ 2 ≤
        Fintype.card (σ × Fin N) * ρ ^ 2 := by
      calc _ ≤ ∑ _k : σ × Fin N, ρ ^ 2 := Finset.sum_le_sum fun k _ => pow_le_pow_left₀ dist_nonneg (hk k) 2
        _ = _ := by simp
    rw [← hsq] at hle
    rw [mul_comm ρ]
    calc _ = Real.sqrt (dist _ _ ^ 2) := (Real.sqrt_sq dist_nonneg).symm
      _ ≤ Real.sqrt (Fintype.card (σ × Fin N) * ρ ^ 2) := Real.sqrt_le_sqrt hle
      _ = Real.sqrt (Fintype.card (σ × Fin N)) * ρ := by
        rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hρ]

end additive_combinatorics_sieve
