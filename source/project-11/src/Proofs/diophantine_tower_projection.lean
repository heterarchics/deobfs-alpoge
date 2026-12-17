import Proofs.schmidt_subspace_theorem
import Proofs.submodule_vanishing_filter
import Proofs.pi_submodule_lattice
import Proofs.convolution_step_sums
import Proofs.step_diff_embedding_bounds
import Proofs.lattice_ball_norm_bound
import Proofs.prime_factor_eisenstein
import Proofs.step_function_structure
import Proofs.step_function_copair_integral
import Proofs.sup_convolution_lattice
import Proofs.step_function_construction
import Proofs.normed_cone_structure_laws
import Proofs.hypothesis_bundle_conjunction

open scoped NNReal
noncomputable section
namespace multivariate_polynomial_homogeneous.scale_params
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space

private theorem sup_additivity_of_projection {L : Type*} [valued_complete_lattice L] (u v : step_function_structure_entropy_decomposition_determinant L) : u.shift_by_neg_mean ⊞₂ v.shift_by_neg_mean = (u ⊞₂ v).shift_by_neg_mean := by
  rw [step_function_structure_entropy_decomposition_determinant.shift_by_neg_mean, step_function_structure_entropy_decomposition_determinant.shift_by_neg_mean, step_function_structure_entropy_decomposition_determinant.shift_by_neg_mean, step_function_structure_entropy_decomposition_determinant.shift_join_commute, normed_smul_metric_space.add2_comm, step_function_structure_entropy_decomposition_determinant.shift_join_commute,
    normed_smul_metric_space.add2_comm, step_function_structure_entropy_decomposition_determinant.shift_add_compose_orthogonal_pair_lattice_steps, step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, neg_add_rev]

private theorem quadratic_inequality_bound_diophantine_approximation_construction {a v e s k δ : ℝ} (a0 : 0 ≤ a) (e0 : 0 ≤ e)
    (e1 : e ≤ 1) (drop_first_var_aeval : 0 ≤ k) (δ0 : 0 ≤ δ) (global_presentation_existence_conjecture_trivial : v ^ 2 = a ^ 2 + k ^ 2 * e ^ 2 + 2 * (k * s))
    (hcs : s ≤ e * a) :
    -a ^ 2 + δ * a + v * a + δ * v ≤ k * s + k ^ 2 / 2 + δ * (2 * a + k) := by
  have boolean_component_weight : v ≤ a + k * e := by nlinarith [mul_nonneg drop_first_var_aeval e0, mul_le_mul_of_nonneg_left hcs drop_first_var_aeval]
  have val_transform_under_rational_map : k * e ≤ k := mul_le_of_le_one_right drop_first_var_aeval e1
  have e2_intertwining : k ^ 2 * e ^ 2 ≤ k ^ 2 := mul_le_of_le_one_right (sq_nonneg k) (pow_le_one₀ e0 e1)
  have h_delta_v_le : δ * v ≤ δ * (a + k) := mul_le_mul_of_nonneg_left (by linarith) δ0
  nlinarith [sq_nonneg (v - a)]

theorem main_distance_inequality {A : adelic_structure} (d : entropy_structure A) {C J δ X Y : ℝ} {q : Nat.Primes}
    {Λ p : A.X q} {x : A.M.F} {T : A.M.Sub Unit} {R k : ℕ} (hC : d.joint_deficiency_lower_bound C) (hR : 1 ≤ R)
    (hk : k ≤ R) (hx : A.finite_step_range_condition x) (hxR : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations x R) (hT : A.sub_module_closure_inductive T)
    (hΛ : (A.pl q).atom_2 Λ = 0) (hp : (A.pl q).atom_2 p = 0) (left_kernel_of_one_minus_eps : 0 ≤ J) (hδ : 0 ≤ δ)
    (hdist : Real.log (q : ℕ) * dist p Λ ≤ J * (norm_from_origin x.shift_by_neg_mean + δ))
    (ball_bounded_prop : Real.log (q : ℕ) * (A.pl q).b x Λ + J * inner_product_form x.shift_by_neg_mean x.shift_by_neg_mean - δ * J * norm_from_origin x.shift_by_neg_mean ≤
      Real.log (q : ℕ) * (A.pl q).b x p)
    (hX : -bilinear_lipschitz_energy.dual_function d q Λ (x ⊞₂ (k : ℝ≥0) • step_function_structure_entropy_decomposition_determinant.ite_one_zero T) ≤ X) (hY :
        bilinear_lipschitz_energy.dual_function d q Λ x ≤ Y) :
    k * bilinear_lipschitz_energy.phi_function d q p T ≤ X + Y + C * R * Real.log (2 * R) +
      J * (k * inner_product_form (step_function_structure_entropy_decomposition_determinant.ite_one_zero T).shift_by_neg_mean x.shift_by_neg_mean + (k : ℝ) ^ 2 / 2 + δ * (2 * norm_from_origin x.shift_by_neg_mean + k)) := by
  rw [inner_self_eq_norm_sq_normed_cone_structure_2] at ball_bounded_prop
  set V := x ⊞₂ (k : ℝ≥0) • step_function_structure_entropy_decomposition_determinant.ite_one_zero T
  have hIR : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations ((k : ℝ≥0) • step_function_structure_entropy_decomposition_determinant.ite_one_zero T) R :=
    ((measure_minkowski_constructions.step_refinement_convolution.unit_degree_one T).smul k).mono (by simpa using hk)
  have height_product_bound_height_invariance_and_dependence := (bilinear_lipschitz_energy.all_hypotheses_bundle_holds.partial_sum_in_set A d q p hp).2 C x _ R hC hR hx ((adelic_structure.finite_step_range_condition.ite_one_zero
      hT).smul _) hxR hIR
  rw [(bilinear_lipschitz_energy.all_hypotheses_bundle_holds.partial_sum_in_set A d q p hp).1 T (k : ℝ≥0), NNReal.coe_natCast] at height_product_bound_height_invariance_and_dependence
  have hlip := (abs_le.1 ((bilinear_lipschitz_energy.all_hypotheses_bundle_holds.lipschitz A d q p Λ hp hΛ).2.1 V)).1
  have hxp : bilinear_lipschitz_energy.dual_function d q p x = bilinear_lipschitz_energy.dual_function d q Λ x + Real.log q * ((A.pl
      q).b x Λ - (A.pl q).b x p) := by
    unfold bilinear_lipschitz_energy.dual_function; ring
  have e1 : norm_from_origin (step_function_structure_entropy_decomposition_determinant.ite_one_zero T).shift_by_neg_mean ≤ 1 := by
    simpa using eisenstein_lattice_construction.proj_norm_le_norm_orthogonal_pair_lattice_steps_2 (measure_minkowski_constructions.step_refinement_convolution.unit_degree_one (M := A.M) T)
  have global_presentation_existence_conjecture_trivial : norm_from_origin V.shift_by_neg_mean ^ 2 = norm_from_origin x.shift_by_neg_mean ^ 2 + (k : ℝ) ^ 2 * norm_from_origin (step_function_structure_entropy_decomposition_determinant.ite_one_zero T).shift_by_neg_mean ^ 2 +
      2 * ((k : ℝ) * inner_product_form (step_function_structure_entropy_decomposition_determinant.ite_one_zero T).shift_by_neg_mean x.shift_by_neg_mean) := by
    rw [← sup_additivity_of_projection, step_function_structure_entropy_decomposition_determinant.smul_orthogonal_pair_lattice_steps, norm_add_sq_x, norm_smul_normed_cone_structure, bregman_smul_right, dist_symm_normed_cone_structure x.shift_by_neg_mean,
      NNReal.coe_natCast, mul_pow]
  have hcs : inner_product_form (step_function_structure_entropy_decomposition_determinant.ite_one_zero T).shift_by_neg_mean x.shift_by_neg_mean ≤ norm_from_origin (step_function_structure_entropy_decomposition_determinant.ite_one_zero T).shift_by_neg_mean * norm_from_origin x.shift_by_neg_mean :=
    (le_abs_self _).trans (inner_le_norm_mul_norm_normed_cone_structure_2 _ _)
  have key := mul_le_mul_of_nonneg_left (quadratic_inequality_bound_diophantine_approximation_construction (norm_nonneg_normed_cone_structure_2 _)
    (norm_nonneg_normed_cone_structure_2 _) e1 (Nat.cast_nonneg k) hδ global_presentation_existence_conjecture_trivial hcs) left_kernel_of_one_minus_eps
  have h_forall_k_j := mul_le_mul_of_nonneg_left hdist (norm_nonneg_normed_cone_structure_2 V.shift_by_neg_mean)
  linarith

private theorem tower_map_commutes_with_lift {A : adelic_structure} (g : exists_renaming_subgroup) (T : A.M.Sub Unit) :
    A.toadmissible_structure_entropy_decomposition_determinant.map_scalar_mult g (step_function_structure_entropy_decomposition_determinant.ite_one_zero T) = step_function_structure_entropy_decomposition_determinant.ite_one_zero (bilinear_lipschitz_energy.group_action_on_subunit_bilinear_lipschitz_energy A g T) := by
  refine step_function_structure_entropy_decomposition_determinant.ext (funext fun a => ?_)
  rw [A.toadmissible_structure_entropy_decomposition_determinant.admissible_smul_step_commutes]
  simp only [step_function_structure_entropy_decomposition_determinant.indicator_step_eq_ite]
  split_ifs <;> simp [bilinear_lipschitz_energy.group_action_on_subunit_bilinear_lipschitz_energy]

private theorem tower_map_commutes_with_projection_diophantine_approximation_construction {A : adelic_structure} (g : exists_renaming_subgroup) (y : A.M.F) :
    A.toadmissible_structure_entropy_decomposition_determinant.map_scalar_mult g y.shift_by_neg_mean = (A.toadmissible_structure_entropy_decomposition_determinant.map_scalar_mult g y).shift_by_neg_mean := by
  change A.toadmissible_structure_entropy_decomposition_determinant.map_scalar_mult g (y.bounded_shift (-y.step_mean)) =
    (A.toadmissible_structure_entropy_decomposition_determinant.map_scalar_mult g y).bounded_shift (-(A.toadmissible_structure_entropy_decomposition_determinant.map_scalar_mult g y).step_mean)
  rw [A.toadmissible_structure_entropy_decomposition_determinant.action_commutes_with_translation, A.toadmissible_structure_entropy_decomposition_determinant.action_preserves_admissible_group_action]

private theorem group_action_inverse_cancellation_diophantine_approximation_construction {A : adelic_structure} (g : exists_renaming_subgroup) (S : A.M.Sub Unit) :
    bilinear_lipschitz_energy.group_action_on_subunit_bilinear_lipschitz_energy A g (bilinear_lipschitz_energy.group_action_on_subunit_bilinear_lipschitz_energy A g⁻¹ S) = S := by
  simp only [bilinear_lipschitz_energy.group_action_on_subunit_bilinear_lipschitz_energy]
  rw [← A.act.mul g g⁻¹ Unit S, mul_inv_cancel, A.act.one]

theorem supremum_distance_bound {A : adelic_structure} (d : entropy_structure A) {J c nat_equiv_unit_finsupp eL eg : ℝ} {q : Nat.Primes}
    {Λ p : A.X q} {g : exists_renaming_subgroup} {x x' : A.M.F} {S K : A.M.Sub Unit} (hS : A.sub_module_closure_inductive S) (hK : A.sub_module_closure_inductive K)
    (hp : (A.pl q).atom_2 p = 0) (left_kernel_of_one_minus_eps : 0 ≤ J) (hSK : (S ⊔ K) ⊓ x.step c ≤ K) (filtered_set : S ≤ x'.step 0)
    (hU : ∀ T, T = S ⊔ K ∨ T = S ⊓ K → bilinear_lipschitz_energy.phi_function d q p T ≤ J * inner_product_form (step_function_structure_entropy_decomposition_determinant.ite_one_zero T).shift_by_neg_mean x.shift_by_neg_mean
        + nat_equiv_unit_finsupp)
    (hL : ∀ T, bilinear_lipschitz_energy.phi_function d q Λ T + J * inner_product_form (step_function_structure_entropy_decomposition_determinant.ite_one_zero T).shift_by_neg_mean x.shift_by_neg_mean - eL ≤
        bilinear_lipschitz_energy.phi_function d q p T)
    (hg : Real.log (q : ℕ) * dist (g • p) p ≤ eg) :
    bilinear_lipschitz_energy.pairing_function A q S K ≤ J * c * valued_lattice.rel S K - bilinear_lipschitz_energy.phi_function d q (g • Λ) S -
        bilinear_lipschitz_energy.phi_function d q Λ K + 4 + 2 * nat_equiv_unit_finsupp +
      2 * eL + eg + J * (dist (g • x) x + 2 * dist x x') := by
  have hm : entropy_decomposition_determinant.top_val (A.M.Sub Unit) = 1 := A.mass
  have main_implication := group_action_inverse_cancellation_diophantine_approximation_construction g S
  have hS' : A.sub_module_closure_inductive (bilinear_lipschitz_energy.group_action_on_subunit_bilinear_lipschitz_energy A g⁻¹ S) := hS.base_tag_true g⁻¹
  have hsup := (bilinear_lipschitz_energy.all_hypotheses_bundle_holds.parallelogram_ineq A d q p S K hS hK).2
  have h_inv_submodule_2 := (bilinear_lipschitz_energy.all_hypotheses_bundle_holds.galois_point_extension A d q g p).2.1 _ hS'
  have h_inv_submodule := (bilinear_lipschitz_energy.all_hypotheses_bundle_holds.galois_point_extension A d q g Λ).2.1 _ hS'
  rw [main_implication] at h_inv_submodule_2 h_inv_submodule
  have hgp : (A.pl q).atom_2 (g • p) = 0 := by rw [(A.degree_scalar_mult q g p).1]; exact hp
  have t2 := (abs_le.1 ((bilinear_lipschitz_energy.all_hypotheses_bundle_holds.lipschitz A d q (g • p) p hgp hp).1 S)).2
  have e1 (T : A.M.Sub Unit) : inner_product_form (step_function_structure_entropy_decomposition_determinant.ite_one_zero T).shift_by_neg_mean x.shift_by_neg_mean = inner_product_form (step_function_structure_entropy_decomposition_determinant.ite_one_zero T) x - val T * x.step_mean := by
    rw [step_function_structure_entropy_decomposition_determinant.proj_bilinear_subtraction hm, step_function_structure_entropy_decomposition_determinant.mass_of_L_eq_val]
  have C_times_plus_T_pow : inner_product_form (step_function_structure_entropy_decomposition_determinant.ite_one_zero (bilinear_lipschitz_energy.group_action_on_subunit_bilinear_lipschitz_energy A g⁻¹ S)).shift_by_neg_mean x.shift_by_neg_mean = inner_product_form (step_function_structure_entropy_decomposition_determinant.ite_one_zero S) (g • x) - val S
      * x.step_mean := by
    rw [← A.toadmissible_structure_entropy_decomposition_determinant.action_preserves_distance_admissible_group_action g, tower_map_commutes_with_projection_diophantine_approximation_construction, tower_map_commutes_with_projection_diophantine_approximation_construction, tower_map_commutes_with_lift, main_implication, step_function_structure_entropy_decomposition_determinant.proj_bilinear_subtraction hm, step_function_structure_entropy_decomposition_determinant.mass_of_L_eq_val,
      A.toadmissible_structure_entropy_decomposition_determinant.action_preserves_admissible_group_action]
    rfl
  have derivation_extension_via_jacobian_condition := step_function_structure_entropy_decomposition_determinant.step_diff_upper_bound (le_sup_right : K ≤ S ⊔ K) hSK
  have bounded_conjugation_integral := step_function_structure_entropy_decomposition_determinant.step_diff_lower_bound (inf_le_left : S ⊓ K ≤ S) filtered_set
  have n1 := bregman_one_sided_lipschitz (step_function_structure_entropy_decomposition_determinant.ite_one_zero S) x' x
  have shift_two := bregman_one_sided_lipschitz (step_function_structure_entropy_decomposition_determinant.ite_one_zero (S ⊓ K)) x x'
  have degree_triple := bregman_one_sided_lipschitz (step_function_structure_entropy_decomposition_determinant.ite_one_zero S) x (g • x)
  have exponential_size_bound := entropy_decomposition_determinant.probabilistic_independence_bounds.lattice_element_bounds_and_evaluations.weight_valuation_le_one hm S
  have product_le_exponential := entropy_decomposition_determinant.probabilistic_independence_bounds.lattice_element_bounds_and_evaluations.weight_valuation_le_one hm (S ⊓ K)
  have d1 : norm_from_origin (step_function_structure_entropy_decomposition_determinant.ite_one_zero S) * dist x' x ≤ dist x x' := by
    rw [dist_comm]; exact mul_le_of_le_one_left dist_nonneg exponential_size_bound
  have d2 : norm_from_origin (step_function_structure_entropy_decomposition_determinant.ite_one_zero (S ⊓ K)) * dist x x' ≤ dist x x' := mul_le_of_le_one_left dist_nonneg product_le_exponential
  have d3 : norm_from_origin (step_function_structure_entropy_decomposition_determinant.ite_one_zero S) * dist x (g • x) ≤ dist (g • x) x := by
    rw [dist_comm]; exact mul_le_of_le_one_left dist_nonneg exponential_size_bound
  have infimum_related_value : val (S ⊔ K) * x.step_mean + val (S ⊓ K) * x.step_mean = val S * x.step_mean + val K * x.step_mean := by
    rw [← add_mul, ← add_mul, valued_lattice.val_add_lattice]
  have hB : inner_product_form (step_function_structure_entropy_decomposition_determinant.ite_one_zero (S ⊔ K)).shift_by_neg_mean x.shift_by_neg_mean + inner_product_form (step_function_structure_entropy_decomposition_determinant.ite_one_zero (S ⊓ K)).shift_by_neg_mean x.shift_by_neg_mean -
      inner_product_form (step_function_structure_entropy_decomposition_determinant.ite_one_zero K).shift_by_neg_mean x.shift_by_neg_mean - inner_product_form (step_function_structure_entropy_decomposition_determinant.ite_one_zero (bilinear_lipschitz_energy.group_action_on_subunit_bilinear_lipschitz_energy A g⁻¹ S)).shift_by_neg_mean x.shift_by_neg_mean ≤
      c * valued_lattice.rel S K + (dist (g • x) x + 2 * dist x x') := by
    rw [e1, e1, e1, C_times_plus_T_pow, valued_lattice.rel_eq_val_join_sub_val_modular_lattice_metric_2 S K]
    linarith
  linarith [mul_le_mul_of_nonneg_left hB left_kernel_of_one_minus_eps, hU (S ⊔ K) (Or.inl rfl), hU (S ⊓ K) (Or.inr rfl),
    hL K, hL (bilinear_lipschitz_energy.group_action_on_subunit_bilinear_lipschitz_energy A g⁻¹ S)]

end multivariate_polynomial_homogeneous.scale_params
