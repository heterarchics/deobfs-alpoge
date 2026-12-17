module

public import Proofs.mass_distribution_entropy
import Proofs.gaussian_quadrature_decomposition
import Proofs.measure_cone_additivity
import Proofs.doubly_stochastic_compactness_2
import Proofs.finset_update_setoid_complement

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space
set_option warn.classDefReducibility false
set_option linter.unusedSectionVars false
universe u

variable {N : Type} [class_with_size_at_least_two N] [DecidableEq N]

theorem normed_smul_metric_space.midpoint_characterization_entropy_decomposition_determinant_3 {X : Type*} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X] {w x y : X}
    (h₁ : dist w ((2 : ℝ≥0) • x) = dist x y) (h₂ : dist w ((2 : ℝ≥0) • y) = dist x y) :
    w = x ⊞₂ y := by
  have cn := katet_metric_space.midpoint_distance_upper_bound_convex_geometry_busemann ((2 : ℝ≥0) • x) ((2 : ℝ≥0) • y) w
  rw [h₁, h₂, normed_smul_metric_space.dist_smul_nnreal] at cn
  have hw : w = katet_metric_space.mid ((2 : ℝ≥0) • x) ((2 : ℝ≥0) • y) :=
    dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1
      (le_antisymm (by push_cast at cn; nlinarith [cn]) (sq_nonneg _)))
  rw [hw, midpoint_eq_half_midpoint_sum, ← smul_dist_add, smul_smul]
  norm_num
theorem intersection_formula.std_consequences {K : Type} [Field K] {M : finite_strict_complete_distance.{u} K} (hm : M.top_val = 1)
    {Q : path_x N → Prop} (hQ : closed_property Q) {F : path_x N → M.F} (h : intersection_formula Q F) :
    F path_x.zero_2 = 0 ∧ (∀ x, Q x → (F x).step_mean = 0 ∧ norm_from_origin (F x) = x.norm ∧
      (∀ b, finite_strict_complete_distance.is_pow_of_succ ((F x).step b) = gaussian_tail_probability_entropy_decomposition_determinant x.norm b) ∧
      ∀ ξ : ℝ≥0, ξ ≠ 0 → F (x.scaling ξ) = ξ • F x) ∧
    ∀ I x x', Q x → Q x' → path_x.comparable_admissible_path_inner_product I x x' →
      inner_product_form (F x) (F x') = path_x.pairing_formula_via_coefficients I x x' ∧ dist (F x) (F x') = path_x.distance_x I x x' ∧
      ∀ ϑ, integrated_step_function F (zeta_measure_structure.shifted_pair x x' ϑ) = ϑ + gaussian_truncated_expectation (path_x.distance_x I x x') ϑ := by
  refine ⟨gaussian_map_distance_preservation.B_F_zero_is_zero h hQ.zero, fun x hx => ?_, fun I x x' hx hx' hc =>
    ⟨gaussian_map_distance_preservation.invariant_x h hx hx' hc, gaussian_map_distance_preservation.dist_low_eq_up h hx hx' hc,
      gaussian_map_distance_preservation.decomposition_gaussian_map_distance_preservation h hm hx hx' hc⟩⟩
  obtain ⟨I, hI⟩ := hQ.plus hx
  exact ⟨gaussian_map_distance_preservation.eq_integral_step h hx hI, gaussian_map_distance_preservation.eq_norm_x h hx hI, gaussian_map_distance_preservation.step_norm_identity h hx hI,
    fun ξ hξ => gaussian_map_distance_preservation.F_map_scaling h hQ hx hξ⟩
private theorem lift_preserves_validity {I : Finset N} {x : path_x N} (hx : x.filtration_data_field_galois_approximation) (h : x.is_valid_path I) {ϱ : ℝ}
    (h_kernel_cond : 0 ≤ ϱ) :
    (x.lift ϱ I).filtration_data_field_galois_approximation := by
  refine ⟨⟨I, h.lift h_kernel_cond⟩, fun t ht => ?_⟩
  simp only [path_x.lift, ht, ite_true, path_x.for_large_Z_power, hx.2 (t - ϱ) (by linarith), bot_sup_eq]
  exact step_function_integral.inf_eq_bot_2
theorem mass_distribution_structure_entropy_decomposition_determinant_3.lift_map_decomposition_entropy_decomposition_determinant_3 (m : mass_distribution_structure_entropy_decomposition_determinant_3 N) {I : Finset N} {x : path_x N} (hx : x.filtration_data_field_galois_approximation) (h : x.is_valid_path I)
    (ϱ : ℝ≥0) :
    m.F (x.lift ϱ I) = (ϱ • m.F (path_x.F (rescaled_eta I))) ⊞₂ m.F x := by
  have yz := (h.lift_properties le_rfl le_rfl).2.1
  have weight_value_nonzero_at := (h.lift_properties ϱ.2 le_rfl).1
  rw [h.lift_zero_x] at yz weight_value_nonzero_at
  exact gaussian_map_distance_preservation.F_additive_decomposition_gaussian_map_distance_preservation_3 m.normal (lift_preserves_validity hx h ϱ.2) hx (path_x.map_F_has_property le_rfl) weight_value_nonzero_at
    (h.lift_properties ϱ.2 le_rfl).2.1 yz fun u hu => path_x.lift_linearity h hu ϱ.2
theorem mass_distribution_structure_entropy_decomposition_determinant_3.rep (m : mass_distribution_structure_entropy_decomposition_determinant_3 N) : homogeneous_eval_membership_relation path_x.filtration_data_field_galois_approximation (integrated_step_function m.F) m.M m.F :=
  ⟨m.mass, (intersection_formula.std_consequences m.mass is_entropy_decomposition_determinant_2 m.normal).1, fun _ _ => rfl⟩
private theorem mass_distribution_structure_entropy_decomposition_determinant_3.map_invariant_under_permutation (m : mass_distribution_structure_entropy_decomposition_determinant_3 N) {ρ κ : Type} [Fintype ρ] [Fintype κ]
    (s : zeta_measure_structure N ρ κ) (g : Equiv.Perm (coordinate_function_space N)) (hs : ∀ i, (s.x i).filtration_data_field_galois_approximation) (hg : is_renaming_perm g) :
    integrated_step_function m.F (s.map_tuples (path_x.move g)) = integrated_step_function m.F s := by
  simp only [eval_eq_integral_decomposition, integrated_counting_function, counting_function_with_offset, zeta_measure_structure.map_tuples, m.move _ _ _ g hs hg]
private theorem mass_distribution_structure_entropy_decomposition_determinant_3.map_invariant_under_disjoint_addition (m : mass_distribution_structure_entropy_decomposition_determinant_3 N) {ρ κ : Type} [Fintype ρ] [DecidableEq ρ]
    [Fintype κ] (s : zeta_measure_structure N ρ κ) (I I' : Finset N) (x' : path_x N) (hs : s.is_basis_x path_x.filtration_data_field_galois_approximation)
    (on : s.is_pull_family I) (hx' : x'.filtration_data_field_galois_approximation) (h_valid_index : x'.is_valid_path I') (hd : Disjoint I I') :
    integrated_step_function m.F (s.map_tuples fun x => x.add x') = integrated_step_function m.F s := by
  have box := gaussian_map_distance_preservation.measure_additivity_with_cone_element m.mass hs.2 (m.prod.indep_2 hd) (matroid_structure_entropy_decomposition_determinant_4.sublattice_image_under_map _)
    (matroid_structure_entropy_decomposition_determinant_4.sublattice_image_under_map _) (fun i a => matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.gen ⟨s.x i, a, hs.1 i, on i, rfl⟩)
    (fun a => matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.gen ⟨x', a, hx', h_valid_index, rfl⟩) s.β
  simp only [eval_eq_integral_decomposition, zeta_measure_structure.map_tuples,
    fun i => m.add I I' (s.x i) x' (hs.1 i) hx' (on i) h_valid_index hd]
  rw [box, ((intersection_formula.std_consequences m.mass is_entropy_decomposition_determinant_2 m.normal).2.1 x' hx').1, mul_zero, add_zero]
private theorem mass_distribution_structure_entropy_decomposition_determinant_3.f_prime_additive (m : mass_distribution_structure_entropy_decomposition_determinant_3 N) : entropy_admissibility path_x.filtration_data_field_galois_approximation (integrated_step_function m.F) := by
  refine ⟨eval_additive_on_disjoint m.mass _ m.F, fun x β hx => ?_, eval_monotone_under_refinement m.mass _ m.F,
    eval_bound_under_merge m.mass _ m.F, fun s g hs => m.map_invariant_under_permutation s g hs.1, m.map_invariant_under_disjoint_addition,
    eval_shift_by_constant m.mass _ m.F⟩
  simp only [eval_eq_integral_decomposition, zeta_measure_structure.pi_conjugates_u, identity_matrix_entropy_decomposition_determinant m.mass, zero_add,
    fun j => ((intersection_formula.std_consequences m.mass is_entropy_decomposition_determinant_2 m.normal).2.1 (x j) (hx j)).1]
theorem mass_distribution_structure_entropy_decomposition_determinant_3.J_delta_satisfy_property (m : mass_distribution_structure_entropy_decomposition_determinant_3 N) : entropy_axioms_full path_x.filtration_data_field_galois_approximation (integrated_step_function m.F) m.Δ := by
  have facts := intersection_formula.std_consequences m.mass is_entropy_decomposition_determinant_2 m.normal
  refine ⟨m.f_prime_additive, m.limit_of_primewise_limit, fun s i q hq _ _ => eval_invariant_under_column_op m.mass m.F s i q hq,
    fun s ξ hξ hs => ?_, fun s hs => (convex_on_univ m.mass hs.2 fun i => m.F (s.x i)).congr
      fun β _ => (eval_eq_integral_decomposition m.F (s.replace_coefficients_basis_system_property_preservation β)).symm,
    fun I x x' ϑ hx hx' hc => (facts.2.2 I x x' hx hx' hc).2.2 ϑ⟩
  lift ξ to ℝ≥0 using hξ.le
  have e : ∀ i, m.F ((s.x i).scaling ξ) = ξ • m.F (s.x i) := fun i =>
    (facts.2.1 (s.x i) (hs.1 i)).2.2.2 ξ (NNReal.coe_pos.1 hξ).ne'
  simp only [eval_eq_integral_decomposition, zeta_measure_structure.scaling, e]
  exact weighted_sum_homogeneous m.mass hs.2 ξ _ _
theorem limit_preserves_subgradient_bound_entropy_decomposition_determinant_3 {I : Type*} (l : Filter I) [l.NeBot] {ρ κ : Type} [Fintype ρ] [Fintype κ]
    (v : Matrix ρ κ ℤ) (β₀ : κ → ℝ) (J : I → (κ → ℝ) → ℝ) (J' : (κ → ℝ) → ℝ) (d : I → ℝ) (d' : ℝ)
    (left_kernel_of_one_minus_eps : ∀ β, Tendsto (fun i => J i β) l (𝓝 (J' β))) (hd : Tendsto d l (𝓝 d'))
    (h : ∀ᶠ i in l, ∀ ε > 0, ∃ sh w, (∀ β, J i β₀ + ∑ k, sh k * (β k - β₀ k) ≤ J i β) ∧
      doubly_stochastic_support v sh w ∧
      d i ≤ entropy_like_sum v w + ε) :
    ∃ sh w, (∀ β, J' β₀ + ∑ k, sh k * (β k - β₀ k) ≤ J' β) ∧ doubly_stochastic_support v sh w ∧ d' ≤ entropy_like_sum v w := by
  refine gaussian_map_distance_preservation.limit_subgradient_existence (l := l ×ˢ 𝓝[>] 0)
    (fun β => (left_kernel_of_one_minus_eps β).comp tendsto_fst) (hd.comp tendsto_fst)
    (tendsto_snd.mono_right nhdsWithin_le_nhds) ?_
  exact (h.prod_mk self_mem_nhdsWithin).mono fun p hp => hp.1 p.2 hp.2
theorem cost_function_bounded_above {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) :
    ∃ C : ℝ, ∀ sh w, doubly_stochastic_support v sh w → entropy_like_sum v w ≤ C := by
  obtain ⟨C, hC⟩ :=
    gaussian_map_distance_preservation.set_is_compact.bddAbove_image (gaussian_map_distance_preservation.function_continuity v).continuousOn
  exact ⟨C, fun sh w h => hC ⟨w, gaussian_map_distance_preservation.membership_in_compact_set h, rfl⟩⟩
theorem entropy_bound_log_two {sh : Bool → ℝ} {w : Matrix Unit Bool ℝ} (h : doubly_stochastic_support (fun _ _ => 1) sh w) :
    entropy_like_sum (fun (_ : Unit) (_ : Bool) => 1) w ≤ Real.log 2 := by
  have height_bound_bilinear := h.row ()
  simp [entropy_like_sum] at height_bound_bilinear ⊢
  rw [eq_sub_of_add_eq' height_bound_bilinear, ← Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  exact Real.binEntropy_le_log_two
theorem entropy_admissibility.sum_beta_bounded_by_f {Q : path_x N → Prop} {f : functional_on_states_type N} (h : entropy_admissibility Q f) {ρ κ : Type}
    [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : zeta_measure_structure N ρ κ) (c : ρ → κ) (hs : s.is_basis_x Q)
    (hc : ∀ j j', s.v j' (c j) = if j' = j then 1 else 0) : ∑ j, s.β (c j) ≤ f s := by
  classical
  have hx : ∀ j, Q (s.x (c j)) := fun j => hs.1 (c j)
  have le := h.mono s (zeta_measure_structure.pi_conjugates_u (fun j => s.x (c j)) fun j => s.β (c j)) 1 1
    (Matrix.of fun i j => if i = c j then 1 else 0) hs ⟨hx, fun j => ⟨j, fun _ => Matrix.one_apply⟩⟩
    (Matrix.one_mul 1) (Matrix.one_mul 1) ?_ fun i j hq => ?_
  · rwa [h.diag _ _ hx] at le
  · ext j' j
    simp [zeta_measure_structure.pi_conjugates_u, Matrix.mul_apply, Matrix.one_apply, hc]
  · obtain rfl : i = c j := by by_contra kernel_nonzero_2; exact hq (by simp [kernel_nonzero_2])
    exact ⟨rfl, le_rfl⟩
end entropy_decomposition_determinant
