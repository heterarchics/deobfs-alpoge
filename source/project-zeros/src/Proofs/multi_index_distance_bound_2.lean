module
public import Proofs.jacobian_transfer_bounds
public import Proofs.product_metric_space_dist
public import Proofs.zmod_lift_independence
public import Proofs.admissible_set_approximation

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve.Field additive_combinatorics_sieve

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : main_construction_data_additive_combinatorics_sieve L)

theorem main_construction_data_additive_combinatorics_sieve.product_dist_bound_additive_combinatorics_sieve (sc sc₁ : sieve_parameter_context) (g : Parameters) (σ : L ≃ₐ[ℚ] L) {κ : Type} [Fintype κ] [DecidableEq κ]
    {Lp : ℕ} (amf_construction : κ → flat_sequence g Lp) (iA exponential_map_definition : κ → ℕ) {m0 v₁ q : ℕ} {M v' bounding_function_computation_height_and_lattice_definitions : κ → ℕ} [NeZero m0]
    [∀ k, NeZero (M k)] [NeZero v₁] [∀ k, NeZero (v' k)] [∀ k, NeZero (bounding_function_computation_height_and_lattice_definitions k)] [NeZero q]
    (hA : ∀ k, bounding_function_computation_height_and_lattice_definitions k = m0 * M k * v₁) (hq : ∀ k, q = bounding_function_computation_height_and_lattice_definitions k * v' k)
    (approx_condition : ∀ k, w.field_sieve_data sc₁ 1 (bounding_function_computation_height_and_lattice_definitions k) (g.interval_indicator_sum (iA k) (exponential_map_definition k))) (JB : ∀ k, w.field_sieve_data sc σ q ((amf_construction k).truncated_indicator_sum (iA k)))
    (J : ∀ k, w.valuation_lifting sc (M k) (fun τ' => (combine_valuations σ (g.interval_indicator_function (iA k) (exponential_map_definition k)) ((amf_construction k).truncated_function_extension (iA k)) τ').iterative_join))
    {ρ : ℝ}
    (bound_holds : ∀ k (Y : product_finite_type → vec_mod_q w.D q), uniform_random_variable Y →
      dist (((approx_condition k).Y (fun o => reduce_mod_n (bounding_function_computation_height_and_lattice_definitions k) (Y o)) ⊞₂ ((JB k).Y Y ⊞₂ kernel_quotient_path_construction w.W (fun o => quotient_mod_v (bounding_function_computation_height_and_lattice_definitions k) (v' k) (Y o)))) ⊞₂
          kernel_quotient_path_construction w.W (fun o => split_with_pre_reduce m0 (M k) v₁ (bounding_function_computation_height_and_lattice_definitions k) (Y o)))
        (w.product_over_galois_family (J k) (fun o => middle_component_mod_M m0 (M k) (Y o)) ⊞₂ kernel_quotient_path_construction w.W (fun o => split_high_low m0 (M k) (v₁ * v' k) (Y o))) ≤ ρ)
    (X : κ → product_finite_type → vec_mod_q w.D q) (hX : uniform_random_variable fun o k => X k o) :
    dist ((w.multi_sieve_apply approx_condition (fun k o => reduce_mod_n (bounding_function_computation_height_and_lattice_definitions k) (X k o)) ⊞₂
          (w.multi_sieve_apply JB X ⊞₂ kernel_quotient_path_construction w.W (fun o k => quotient_mod_v (bounding_function_computation_height_and_lattice_definitions k) (v' k) (X k o)))) ⊞₂
        kernel_quotient_path_construction w.W (fun o k => split_with_pre_reduce m0 (M k) v₁ (bounding_function_computation_height_and_lattice_definitions k) (X k o)))
      (w.product_over_indexed_galois_families J (fun k o => middle_component_mod_M m0 (M k) (X k o)) ⊞₂ kernel_quotient_path_construction w.W (fun o k => split_high_low m0 (M k) (v₁ * v' k) (X k o))) ≤
      ρ * Real.sqrt (Fintype.card κ) := by
  classical
  obtain ⟨h_det_unit, h_not_in_ideal_3⟩ := indep_pi_iff.1 hX
  have hcone : ∀ k, convex_cone_with_addition (zero_valued_set w.tomasking_structure (X k)) := fun k => admissible_set_property w.tomasking_structure (X k)
  have ideal_restriction_norm_bound : ∀ k, uniform_random_variable (fun o => reduce_mod_n (bounding_function_computation_height_and_lattice_definitions k) (X k o)) := fun k =>
    independent_family_measure.indep_fst (preserves_property_under_reduce_split (hA k) (hq k) (h_det_unit k))
  have hmid : ∀ k, uniform_random_variable (fun o => middle_component_mod_M m0 (M k) (X k o)) := fun k =>
    independent_family_measure.indep_fst (preserves_property_under_three_way_split (hA k) (hq k) (h_det_unit k))
  have bilinear_form_add_left_pointwise_product_bilinear_shift : ∀ k, (approx_condition k).Y (fun o => reduce_mod_n (bounding_function_computation_height_and_lattice_definitions k) (X k o)) ∈ zero_valued_set w.tomasking_structure (X k) := fun k =>
    ⟨((approx_condition k).fix _ (ideal_restriction_norm_bound k)).mono (fun o o' h => congrArg (reduce_mod_n (bounding_function_computation_height_and_lattice_definitions k)) h), (approx_condition k).apply_satisfies _ (ideal_restriction_norm_bound k)⟩
  have hfb : ∀ k, (JB k).Y (X k) ∈ zero_valued_set w.tomasking_structure (X k) := fun k =>
    ⟨(JB k).fix _ (h_det_unit k), (JB k).apply_satisfies _ (h_det_unit k)⟩
  have h_kernel_bound_2 : ∀ k {Δ : Type} (f : vec_mod_q w.D q → Δ), kernel_quotient_path_construction w.W (fun o => f (X k o)) ∈ zero_valued_set w.tomasking_structure (X k) :=
    fun k Δ f => ⟨(W_Z_satisfies_predicate (W := w.W) ((h_not_in_ideal_3.1 k).comp f)).mono (fun o o' h => congrArg f h),
      loc_implies_of_construction (W := w.W) ((h_not_in_ideal_3.1 k).comp f)⟩
  have hfm : ∀ k, w.product_over_galois_family (J k) (fun o => middle_component_mod_M m0 (M k) (X k o)) ∈ zero_valued_set w.tomasking_structure (X k) := fun k =>
    (hcone k).span_of_finset_pairwise (s := Finset.univ) (u := fun τ' => (J k τ').Y (fun o => middle_component_mod_M m0 (M k) (X k o)))
      (fun τ' _ => ⟨((J k τ').fix _ (hmid k)).mono (fun o o' h => congrArg (middle_component_mod_M m0 (M k)) h), (J k τ').apply_satisfies _ (hmid k)⟩)
  have hind : ∀ {Δ : κ → Type} (f : ∀ k, vec_mod_q w.D q → Δ k), mutually_independent (fun k o => f k (X k o)) := fun f =>
    _root_.additive_combinatorics_sieve.mutually_independent.equidistribution_transfer_additive_combinatorics_sieve h_not_in_ideal_3 (fun k o o' h => congrArg (f k) h)
  have height_product_bound_height_invariance_and_dependence : ∀ {Δ : κ → Type} (f : ∀ k, vec_mod_q w.D q → Δ k),
      kernel_quotient_path_construction w.W (fun o k => f k (X k o)) = span_of_finset_pairwise Finset.univ (fun k => kernel_quotient_path_construction w.W (fun o => f k (X k o))) := fun f =>
    (product_of_local_spaces w.tomasking_structure (V := fun k o => f k (X k o)) (hind f) (fun k => (h_not_in_ideal_3.1 k).comp (f k))).symm
  rw [height_product_bound_height_invariance_and_dependence (fun k x => quotient_mod_v (bounding_function_computation_height_and_lattice_definitions k) (v' k) x), height_product_bound_height_invariance_and_dependence (fun k x => split_with_pre_reduce m0 (M k) v₁ (bounding_function_computation_height_and_lattice_definitions k) x),
    height_product_bound_height_invariance_and_dependence (fun k x => split_high_low m0 (M k) (v₁ * v' k) x)]
  unfold main_construction_data_additive_combinatorics_sieve.multi_sieve_apply main_construction_data_additive_combinatorics_sieve.product_over_indexed_galois_families
  have hT := fun k => h_kernel_bound_2 k (quotient_mod_v (bounding_function_computation_height_and_lattice_definitions k) (v' k))
  have hC := fun k => h_kernel_bound_2 k (split_with_pre_reduce m0 (M k) v₁ (bounding_function_computation_height_and_lattice_definitions k))
  have hR := fun k => h_kernel_bound_2 k (split_high_low m0 (M k) (v₁ * v' k))
  have h_busemann_retraction_2 := fun k => (hcone k).box _ (hfb k) _ (hT k)
  have box_bound := fun k => (hcone k).box _ (bilinear_form_add_left_pointwise_product_bilinear_shift k) _ (h_busemann_retraction_2 k)
  rw [product_add_distributes w.tomasking_structure h_not_in_ideal_3 _ _ hfb hT, product_add_distributes w.tomasking_structure h_not_in_ideal_3 _ _ bilinear_form_add_left_pointwise_product_bilinear_shift h_busemann_retraction_2,
    product_add_distributes w.tomasking_structure h_not_in_ideal_3 _ _ box_bound hC, product_add_distributes w.tomasking_structure h_not_in_ideal_3 _ _ hfm hR]
  have hsq := product_distance_squared w.tomasking_structure h_not_in_ideal_3 _ _ (fun k => (hcone k).box _ (box_bound k) _ (hC k))
    (fun k => (hcone k).box _ (hfm k) _ (hR k))
  have hk := fun k => bound_holds k (X k) (h_det_unit k)
  rcases isEmpty_or_nonempty κ with he | kernel_nonzero_2
  · have h0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (hsq.trans (by simp))
    rw [h0]; simp
  · obtain ⟨k₀⟩ := kernel_nonzero_2
    have hρ : 0 ≤ ρ := le_trans dist_nonneg (hk k₀)
    have hle := hsq.le.trans (Finset.sum_le_sum fun k _ => pow_le_pow_left₀ dist_nonneg (hk k) 2)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hle
    rw [mul_comm ρ]
    calc _ = Real.sqrt (dist _ _ ^ 2) := (Real.sqrt_sq dist_nonneg).symm
      _ ≤ Real.sqrt (Fintype.card κ * ρ ^ 2) := Real.sqrt_le_sqrt hle
      _ = Real.sqrt (Fintype.card κ) * ρ := by
        rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hρ]

end additive_combinatorics_sieve.Field.field_galois_approximation
