module
public import Proofs.approximation_orthogonality
public import Proofs.modular_assignment_setup
import Proofs.cone_evaluation_decomposition
import Proofs.probabilistic_independence_bounds_6
import Proofs.entropy_dependence_restriction
import Proofs.independent_family_props
import Proofs.coordinate_dependence_reindex
import Proofs.event_probability_bounds
import Proofs.renaming_agreement_properties
import Proofs.projection_renaming_subgroup
import Proofs.uniform_random_variable_equiv
import Proofs.independence_factorization
import Proofs.normed_cone_structure
import Proofs.convex_geometry_busemann

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W}

def diophantine_approximation_condition_additive_combinatorics_sieve (S : zeta_measure_structure D) (n : ℕ) (I₀ : Finset pair_index_type_entropy_decomposition_determinant) (E : Fin 2 → saturation_set → ZMod (p ^ n)) (η ϱ : ℝ) : Prop :=
  ∀ a c : ℕ → ℝ → ℝ≥0, decreasing_truncated_sequence_prop n a → decreasing_truncated_sequence_prop n c → (∀ i μ, (a i μ : ℝ) ≤ ϱ) → (∀ i μ, (c i μ : ℝ) ≤ ϱ) →
    ∀ v : ℤ, approximation_within_eta I₀ η (mollifier_function_construction S n a (fun o => E 0 o + (v : ZMod (p ^ n)) * E 1 o) ⊞₂ mollifier_function_construction S n c (E 1))

theorem closed_ball_is_proper_additive_combinatorics_sieve_3 {X : Type*} [MetricSpace X] [katet_metric_space X] (x : X) {r : ℝ} (hr : 0 ≤ r) :
    katet_metric_space.closed_convex_nonempty (Metric.closedBall x r) := by
  refine ⟨Metric.isClosed_closedBall, ?_, ⟨x, Metric.mem_closedBall_self hr⟩⟩
  intro y hy z hz t ht
  rw [Metric.mem_closedBall] at hy hz ⊢
  have h := katet_metric_space.convex_combination_distance_bound_convex_geometry_busemann_2 y z x ht
  have hy2 : dist x y ^ 2 ≤ r ^ 2 := by
    rw [dist_comm]; exact pow_le_pow_left₀ dist_nonneg hy 2
  have hz2 : dist x z ^ 2 ≤ r ^ 2 := by
    rw [dist_comm]; exact pow_le_pow_left₀ dist_nonneg hz 2
  have height_of_finite_family_nonneg : 0 ≤ t := ht.1
  have main_hypothesis_bundle_instance : 0 ≤ 1 - t := sub_nonneg.2 ht.2
  have hm : 0 ≤ t * (1 - t) * dist y z ^ 2 := mul_nonneg (mul_nonneg height_of_finite_family_nonneg main_hypothesis_bundle_instance) (sq_nonneg _)
  have hsq : dist x (katet_metric_space.to_transfer_data y z t) ^ 2 ≤ r ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hy2 main_hypothesis_bundle_instance, mul_le_mul_of_nonneg_left hz2 height_of_finite_family_nonneg]
  rw [dist_comm]
  exact (pow_le_pow_iff_left₀ dist_nonneg hr two_ne_zero).1 hsq

theorem entropy_bound_for_sparse_function {n : ℕ} {p_adic_valuation_bound_spectral_decomposition_core : saturation_set → ZMod (p ^ n)} (hD : Loc p_adic_valuation_bound_spectral_decomposition_core) {τ : ℝ} (hτ : τ ≤ 1 / 8)
    (hq : probability_x (fun o => p_adic_valuation_bound_spectral_decomposition_core o ≠ 0) ≤ 4 * τ) :
    H p_adic_valuation_bound_spectral_decomposition_core ≤ Real.binEntropy (4 * τ) + 4 * τ * (n * Real.log p) := by
  have h := entropy_bound_by_cardinality hD (0 : ZMod (p ^ n))
  have zero_character_bounded_denominator : 0 ≤ probability_x (fun o => p_adic_valuation_bound_spectral_decomposition_core o ≠ 0) := modular_update_probability.density_nonneg_equidistribution_zeta_properties_3 _
  have hcard : Real.log (Fintype.card (ZMod (p ^ n)) : ℝ) = n * Real.log p := by
    rw [ZMod.card, Nat.cast_pow, Real.log_pow]
  have hmono : Real.binEntropy (probability_x fun o => p_adic_valuation_bound_spectral_decomposition_core o ≠ 0) ≤ Real.binEntropy (4 * τ) :=
    Real.binEntropy_strictMonoOn.monotoneOn ⟨zero_character_bounded_denominator, by norm_num; linarith⟩ ⟨by linarith, by norm_num; linarith⟩ hq
  have nonvanishing_log_representation : 0 ≤ (n : ℝ) * Real.log p :=
    mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast (Fact.out : p.Prime).one_lt.le))
  rw [hcard] at h
  nlinarith [mul_le_mul_of_nonneg_right hq nonvanishing_log_representation]

theorem main_entropy_dependence_bound (S : zeta_measure_structure D) {n : ℕ} {I₀ : Finset pair_index_type_entropy_decomposition_determinant} {V : Fin 2 → saturation_set → ℤ}
    (hV : ∀ i, DependsOn (V i) (I₀ : Set pair_index_type_entropy_decomposition_determinant)) {E : Fin 2 → saturation_set → ZMod (p ^ n)} {τ : ℝ} (hE : valid_modular_assignment τ E V)
    (hτ : τ ≤ 1 / 8) {ϱ : ℝ} (h_kernel_cond : 0 ≤ ϱ) :
    diophantine_approximation_condition_additive_combinatorics_sieve S n I₀ E (8 * ϱ * Real.sqrt (Real.binEntropy (4 * τ) + 4 * τ * (n * Real.log p))) ϱ := by
  unfold diophantine_approximation_condition_additive_combinatorics_sieve
  intro a c ha hc hab hcb v
  have h_map_eq_2 : (fun o α => E α o) = fun o α => ![E 0, E 1] α o := by
    funext o α; fin_cases α <;> rfl
  have hP : proper_analytic_action_data (pair_height_add (E 0) (E 1)) := equidistributed_pair_iff.1 (h_map_eq_2 ▸ hE.1)
  set L : saturation_set → ZMod (p ^ n) := fun o => E 0 o + (v : ZMod (p ^ n)) * E 1 o with hessian_def
  have hL : proper_analytic_action_data L := (hP.add_shift fun y => (v : ZMod (p ^ n)) * y).prod_fst_x
  have fourier_parity : proper_analytic_action_data (E 1) := hP.snd
  set B := Real.binEntropy (4 * τ) + 4 * τ * (n * Real.log p)
  have le_2 : ((ϱ.toNNReal : ℝ≥0) : ℝ) = ϱ := Real.coe_toNNReal _ h_kernel_cond
  have g_nonzero_tau : 0 ≤ τ := le_trans (modular_update_probability.density_nonneg_equidistribution_zeta_properties_3 _) (hE.2 0)
  have valuation_bound_6 : ∀ α, Loc (E α) := fun α => Loc.comp hE.1.1 (fun e : Fin 2 → ZMod (p ^ n) => e α)
  have homogeneous_component_preserved_under_move : ∀ g : equiv_relabeling_as_monodromy_matrix, loc_action g (coordinate_projection_probabilistic_independence_bounds I₀) = coordinate_projection_probabilistic_independence_bounds I₀ → ∀ α,
      probability_x (fun o => E α o ≠ loc_action g (E α) o) ≤ 2 * τ := by
    intro g hg α
    have h_v_extra : loc_action g (V α) = V α := kernel_distance_bounds.rename_invariant_implies_equal (kernel_distance_bounds.depends_on_implies_membership (hV α)) hg
    have hV' : ∀ o, V α (g.1.symm o) = V α o := fun o => congrFun h_v_extra o
    have hloc : Loc (fun o => E α o ≠ real_span_lie (p ^ n) (V α) o) :=
      modular_update_probability.loc_pair_fst_snd (valuation_bound_6 α) ⟨I₀, hV α⟩ (fun x y => x ≠ (y : ZMod (p ^ n)))
    have hC : probability_x (fun o => loc_action g (E α) o ≠ real_span_lie (p ^ n) (V α) o) =
        probability_x (fun o => E α o ≠ real_span_lie (p ^ n) (V α) o) := by
      rw [← prob_action_invariant g hloc]
      congr 1
      funext o
      simp only [loc_action, Function.comp_apply, real_span_lie, hV']
    calc probability_x (fun o => E α o ≠ loc_action g (E α) o)
        ≤ probability_x (fun o => E α o ≠ real_span_lie (p ^ n) (V α) o) + probability_x (fun o => loc_action g (E α) o ≠ real_span_lie (p ^ n) (V α) o) :=
          modular_update_probability.measure_subadditivity_union fun o h1 h2 h3 => h3 ((not_not.1 h1).trans (not_not.1 h2).symm)
      _ ≤ 2 * τ := by rw [hC]; linarith [hE.2 α]
  have infimum_related_value : ∀ {b : ℕ → ℝ → ℝ≥0}, decreasing_truncated_sequence_prop n b → (∀ i μ, (b i μ : ℝ) ≤ ϱ) →
      ∀ {F F' : saturation_set → ZMod (p ^ n)}, proper_analytic_action_data F → proper_analytic_action_data F' → probability_x (fun o => F o - F' o ≠ 0) ≤ 4 * τ →
      dist (mollifier_function_construction S n b F) (mollifier_function_construction S n b F') ≤ 4 * ϱ * √B := by
    intro b hb h_intro_var_38 F F' hF hF' hq
    have hle : Le (mollifier_function_construction S n b) fun E => ϱ.toNNReal • gamma_condition W E :=
      Cone.cone_bounded_by_scalar_cone_evaluation_decomposition_3 S hb fun μ _ => by
        rw [← NNReal.coe_le_coe, le_2]; exact h_intro_var_38 0 μ
    have h := cell_lifting_data (Cone.cone_construction_is_cone S hb).eqv (iff_not_succ.1 hle) hF hF'
    have hloc : Loc (fun o => F o - F' o) := modular_update_probability.loc_pair_fst_snd hF.1 hF'.1 (fun x y => x - y)
    have hH : √(H fun o => F o - F' o) ≤ √B := Real.sqrt_le_sqrt (entropy_bound_for_sparse_function hloc hτ hq)
    rw [le_2] at h
    have := mul_le_mul_of_nonneg_left hH (by linarith : (0 : ℝ) ≤ 4 * ϱ)
    linarith
  have v_le_bound_expr : ∀ g : equiv_relabeling_as_monodromy_matrix, loc_action g (coordinate_projection_probabilistic_independence_bounds I₀) = coordinate_projection_probabilistic_independence_bounds I₀ →
      dist (mollifier_function_construction S n a L ⊞₂ mollifier_function_construction S n c (E 1)) (g • (mollifier_function_construction S n a L ⊞₂ mollifier_function_construction S n c (E 1))) ≤
        8 * ϱ * √B := by
    intro g hg
    have h0 := homogeneous_component_preserved_under_move g hg 0
    have h1 := homogeneous_component_preserved_under_move g hg 1
    rw [smul_add_distributive, (Cone.cone_construction_is_cone S ha).eqv g L hL, (Cone.cone_construction_is_cone S hc).eqv g (E 1) fourier_parity]
    have h_q_ne_zero : probability_x (fun o => L o - loc_action g L o ≠ 0) ≤ 4 * τ := by
      calc probability_x (fun o => L o - loc_action g L o ≠ 0)
          ≤ probability_x (fun o => E 0 o ≠ loc_action g (E 0) o) + probability_x (fun o => E 1 o ≠ loc_action g (E 1) o) :=
            modular_update_probability.measure_subadditivity_union fun o k_nonneg h_coeff_eq_15 h => h (by
              have e0 := not_not.1 k_nonneg
              have e1 := not_not.1 h_coeff_eq_15
              simp only [hessian_def, loc_action, Function.comp_apply] at e0 e1 ⊢
              rw [← e0, ← e1, sub_self])
        _ ≤ 4 * τ := by linarith
    have integral_valued_implies_bounded_denominator : probability_x (fun o => E 1 o - loc_action g (E 1) o ≠ 0) ≤ 4 * τ := by
      have e : probability_x (fun o => E 1 o - loc_action g (E 1) o ≠ 0) = probability_x (fun o => E 1 o ≠ loc_action g (E 1) o) := by
        congr 1; funext o; simp only [ne_eq, sub_eq_zero]
      rw [e]; linarith
    calc dist (mollifier_function_construction S n a L ⊞₂ mollifier_function_construction S n c (E 1))
          (mollifier_function_construction S n a (loc_action g L) ⊞₂ mollifier_function_construction S n c (loc_action g (E 1)))
        ≤ dist (mollifier_function_construction S n a L) (mollifier_function_construction S n a (loc_action g L)) +
            dist (mollifier_function_construction S n c (E 1)) (mollifier_function_construction S n c (loc_action g (E 1))) := shift_preserves_distance_orthogonal_shift_algebra _ _ _ _
      _ ≤ 4 * ϱ * √B + 4 * ϱ * √B :=
          add_le_add (infimum_related_value ha hab hL (hL.loc_action g) h_q_ne_zero) (infimum_related_value hc hcb fourier_parity (fourier_parity.loc_action g) integral_valued_implies_bounded_denominator)
      _ = 8 * ϱ * √B := by ring
  have h_cc_nonzero : 0 ≤ 8 * ϱ * √B := mul_nonneg (by linarith) (Real.sqrt_nonneg _)
  obtain ⟨J, left_kernel_of_one_minus_eps⟩ := hE.1.1
  have hJ' : DependsOn (fun o α => E α o) ((I₀ ∪ J : Finset pair_index_type_entropy_decomposition_determinant) : Set pair_index_type_entropy_decomposition_determinant) :=
    left_kernel_of_one_minus_eps.mono (Finset.coe_subset.2 Finset.subset_union_right)
  have tower_degree_lower_bound : DependsOn L ((I₀ ∪ J : Finset pair_index_type_entropy_decomposition_determinant) : Set pair_index_type_entropy_decomposition_determinant) := fun x y hxy => by
    have h := congrArg (fun e : Fin 2 → ZMod (p ^ n) => e 0 + (v : ZMod (p ^ n)) * e 1) (hJ' hxy)
    simpa [hessian_def] using h
  have h_depends_on_11 : DependsOn (E 1) ((I₀ ∪ J : Finset pair_index_type_entropy_decomposition_determinant) : Set pair_index_type_entropy_decomposition_determinant) := fun x y hxy =>
    congrFun (hJ' hxy) 1
  have h_moller_2 : DependsOn (coordinate_projection_probabilistic_independence_bounds I₀) ((I₀ ∪ J : Finset pair_index_type_entropy_decomposition_determinant) : Set pair_index_type_entropy_decomposition_determinant) :=
    (kernel_distance_bounds.depends_on_projection I₀).mono (Finset.coe_subset.2 Finset.subset_union_left)
  have w_mem : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 (I₀ ∪ J) (mollifier_function_construction S n a L ⊞₂ mollifier_function_construction S n c (E 1)) :=
    (indexed_fixed_set_nonempty_closed (X := W.M.F) (I₀ ∪ J)).1.box _ (((Cone.cone_construction_is_cone S ha).eqv.span_implies hL).indep_implies_determined tower_degree_lower_bound) _
      (((Cone.cone_construction_is_cone S hc).eqv.span_implies fourier_parity).indep_implies_determined h_depends_on_11)
  have hmem := renaming_stabilizer_and_projections.canonical_representative_in_set (I₀ := ∅) (Finset.disjoint_empty_right _) h_moller_2 w_mem
    (closed_ball_is_proper_additive_combinatorics_sieve_3 _ h_cc_nonzero) (fun g _ hg _ _ => by
      rw [Metric.mem_closedBall, dist_comm]; exact v_le_bound_expr g hg)
  rw [Metric.mem_closedBall] at hmem
  show dist _ _ ≤ _
  rw [dist_comm]
  exact hmem

end additive_combinatorics_sieve
