module
public import Proofs.unipotent_lattice_error
public import Proofs.step_function_subunit
public import Proofs.step_function_matrix_poly
import Proofs.valuation_matrix_companion
import Proofs.truncation_submodule_bound
import Proofs.matrix_image_galois_connection
import Proofs.submodule_map_properties
import Proofs.resultant_ring_map
import Proofs.lattice_truncation
import Proofs.rank_filtration_monotone
import Proofs.submodule_relation_lattice
import Proofs.submodule_lattice_operations_2
import Proofs.shift_monotone_convexity
import Proofs.padic_relative_measure
import Proofs.step_function_measure_bounds

@[expose] public section

noncomputable section
open scoped ENNReal NNReal
namespace additive_combinatorics_sieve.Field
open entropy_decomposition_determinant normed_smul_metric_space matrix_step_filtration_foundations Polynomial

namespace field_bridge_data
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : finite_strict_complete_distance.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} (B : field_bridge_data 𝔽 O M P 𝔓)

theorem step_range_finite_field_valuation_submodule {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} {z : M.F} {R : ℕ} (hz : is_step_function_matrix_step_filtration_foundations z R) :
    (Set.range z.step).Finite := by
  classical
  refine ((Finset.Icc (-(R : ℤ)) (R + 1)).image fun i : ℤ => z.step (i : ℝ)).finite_toSet.subset ?_
  rintro _ ⟨a, rfl⟩
  simp only [Finset.coe_image, Finset.coe_Icc, Set.mem_image, Set.mem_Icc]
  rw [hz.1 a]
  by_cases h1 : ⌈a⌉ ≤ -(R : ℤ)
  · refine ⟨-(R : ℤ), ⟨le_rfl, by omega⟩, ?_⟩
    have hle : ((⌈a⌉ : ℤ) : ℝ) ≤ ((-(R : ℤ) : ℤ) : ℝ) := by exact_mod_cast h1
    have e1 : z.step (((-(R : ℤ)) : ℤ) : ℝ) = ⊤ := by simpa using hz.2.1
    rw [e1]
    exact (top_le_iff.1 (e1 ▸ z.anti hle)).symm
  by_cases h2 : (R : ℤ) + 1 ≤ ⌈a⌉
  · refine ⟨(R : ℤ) + 1, ⟨by omega, le_rfl⟩, ?_⟩
    have hle : (((R : ℤ) + 1 : ℤ) : ℝ) ≤ ((⌈a⌉ : ℤ) : ℝ) := by exact_mod_cast h2
    have e1 : z.step ((((R : ℤ) + 1 : ℤ)) : ℝ) = ⊥ := by simpa using hz.2.2
    rw [e1]
    exact (le_bot_iff.1 (e1 ▸ z.anti hle)).symm
  · exact ⟨⌈a⌉, ⟨by omega, by omega⟩, rfl⟩

theorem basis_shift_inequality {𝔟 : integral_element_structure M} (h : 𝔟.bdd_above_condition) {s u : O} (transcendence_basis_implies_intermediate_field_generation : s ≠ u) (hP : s - u ∈ 𝔓)
    {z : M.F} {R : ℕ} (hz : is_step_function_matrix_step_filtration_foundations z R) :
    (B.val (s - u) : ℝ) * (𝔟.local_energy_density (toF (modified_weights u)) z R - z.step_mean * 𝔟.rank_in_subset - B.infimum_def 𝔟 s (2 * R)) ≤
      B.T.limit_under_at_top_def (B.conjugate_tau (𝔟.box_sum_over_finite_set (algebraMap O 𝔽 s, 1))) (B.valuation_subring_from_prime_ideal_valuation_galois_descent.nonunit_iff_valuation_lt_one ((B.val (s - u) : ℝ≥0) • z)).pt.1 := by
  classical
  set T := B.T with hT
  set n := 2 * R with hn
  set w : ℕ := B.val (s - u) with h_w_def_2
  set prime_power_norm : ℝ≥0 := (w : ℝ≥0) with ext_implies_cohomological_dimension_growth_bound
  have valuation_ring_eq : s - u ≠ 0 := sub_ne_zero.2 transcendence_basis_implies_intermediate_field_generation
  have hw1 : 1 ≤ w := by
    have h := (B.val_residue_exists (s - u) valuation_ring_eq 1).1 (by rw [pow_one]; exact hP)
    exact h
  set I := B.conjugate_tau (𝔟.box_sum_over_finite_set (algebraMap O 𝔽 s, 1)) with hI
  have hp : (algebraMap O 𝔽 s, (1 : 𝔽)) ≠ 0 := by simp [Prod.ext_iff]
  have hpure := B.approx_dual_basis (𝔟.box_sum_over_finite_set (algebraMap O 𝔽 s, 1))
  have hrk : T.rank_in_subset I = 𝔟.rank_in_subset := by rw [hpure.2, integral_element_structure.norm_of_eq_step_size 𝔟 hp]
  have intro_var : I ≤ T.o.pow Unit := hpure.1.2.1
  have hg : (toF (modified_weights u) : Matrix (Fin 2) (Fin 2) 𝔽).det ≠ 0 := by
    simp [modified_weights, Matrix.det_fin_two]
  set w_multiplier : M.Sub (Fin n) := 𝔟.cons_vector (toF (modified_weights u)) n with h_truncation_submodule
  have hN : w_multiplier.map (matrix_step_filtration_foundations.poly_coeff_matrix_matrix_step_filtration_foundations (Polynomial.X : 𝔽[X]) n n) ≤ w_multiplier := integral_element_structure.iterated_derivation_levitz_rule 𝔟 hg Polynomial.X n
  have log_cubed_eq_2 : finite_strict_complete_distance.theta_log_map w_multiplier = n * 𝔟.rank_in_subset := integral_element_structure.degree_of_group_action 𝔟 hg n
  have hfin : (Set.range z.step).Finite := step_range_finite_field_valuation_submodule hz
  let U : ℕ → M.Sub Unit := fun i => z.step ((R : ℝ) - (i : ℝ))
  have mono : Monotone U := by
    intro i j hij
    have : (i : ℝ) ≤ j := by exact_mod_cast hij
    exact z.anti (by linarith)
  have top : U n = ⊤ := by
    have hc : (R : ℝ) - ((2 * R : ℕ) : ℝ) = -(R : ℝ) := by push_cast; ring
    simp only [U, hn, hc]
    exact hz.2.1
  have hqr : ((prime_power_norm : ℝ≥0) : ℝ) = (w : ℝ) := by simp [ext_implies_cohomological_dimension_growth_bound]
  set N := T.nat_poly_bound_growth_bound_predicates ((R : ℝ) * (prime_power_norm : ℝ)) (B.valuation_subring_from_prime_ideal_valuation_galois_descent.step_function_map (prime_power_norm • z)).pt.1 with card_def_2
  have hnq : ∀ i : ℕ, T.nat_poly_bound_growth_bound_predicates ((i * w : ℕ) : ℝ) (B.conjugate_tau (U i)) ≤ N := by
    intro i
    have h' := padic_matrix_height_bounds.step_range_finite_bound B.valuation_subring_from_prime_ideal_valuation_galois_descent hfin prime_power_norm (R : ℝ) (i : ℝ)
    have e : ((i * w : ℕ) : ℝ) = (i : ℝ) * (prime_power_norm : ℝ) := by rw [hqr]; push_cast; ring
    rw [e]
    exact h'
  set Y := T.nat_poly_bound_growth_bound_predicates ((n * w : ℕ) : ℝ) (T.o.pow Unit) with h_y_def_4
  have trace_zero_2 : Y ≤ N := by
    have h' := hnq n
    rwa [top, B.matrix_sub_top_eq_pow] at h'
  have reduction_coordinate_height_dichotomy := B.shift_invariant_height_bound valuation_ring_eq mono top hnq hN
  set normalized_rational_function := B.graph_is_open (matrix_step_filtration_foundations.row_vector_from_pair (s - u, 1) n) (B.conjugate_tau w_multiplier) with h_nonvanishing_result
  have key : ∀ e : ℕ, T.rel I N ≤ (w : ENNReal) *
      T.rel I (B.graph_is_open (matrix_step_filtration_foundations.row_vector_from_pair (s, 1) e) (B.conjugate_tau (𝔟.b e)) ⊔ T.nat_poly_bound_growth_bound_predicates (2 * R) I) + T.rel normalized_rational_function N := by
    intro e
    set F' : Matrix (Fin e) (Fin e) O := matrix_step_filtration_foundations.left_J_negation !![1, u; 0, 1] e with hF'
    set G' : M.Sub (Fin e) := (𝔟.b e).map (toF F') with hG'
    have tof_companion_eq : toF F' = matrix_step_filtration_foundations.left_J_negation ((!![1, u; 0, 1] : Matrix (Fin 2) (Fin 2) O).map (algebraMap O 𝔽)) e :=
      matrix_step_filtration_foundations.matrix_fn_commutes_with_map (algebraMap O 𝔽) _ e
    have H_product_rule : ((!![1, u; 0, 1] : Matrix (Fin 2) (Fin 2) O).map (algebraMap O 𝔽)) *
        (toF (modified_weights u) : Matrix (Fin 2) (Fin 2) 𝔽) = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [modified_weights, Matrix.mul_apply, Fin.sum_univ_two]
    have h_rk_apply : G'.map (matrix_step_filtration_foundations.left_J_negation (toF (modified_weights u)) e) = 𝔟.b e := by
      rw [hG', tof_companion_eq, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp, ← matrix_step_filtration_foundations.mul_anti, H_product_rule, matrix_step_filtration_foundations.matrix_fn_identity, matroid_structure_entropy_decomposition_determinant_4.Sub.map_one_eq_self]
    have left_kernel_of_one_minus_eps : G'.map (matrix_step_filtration_foundations.trunc 𝔽 n e) ≤ w_multiplier := by
      have h_dim_bound_6 : G' ≤ (𝔟.b e).preimage_2 (matrix_step_filtration_foundations.left_J_negation (toF (modified_weights u)) e) := by
        rw [← matroid_structure_entropy_decomposition_determinant_4.Sub.map_le_iff_le_comap_2, h_rk_apply]
      exact le_trans (matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_mono _ h_dim_bound_6) (le_iSup (fun e' =>
        ((𝔟.b e').preimage_2 (matrix_step_filtration_foundations.left_J_negation (toF (modified_weights u)) e')).map (matrix_step_filtration_foundations.trunc 𝔽 n e')) e)
    have homogeneous_form_eval_diophantine_approximation_main_2 : matrix_step_filtration_foundations.row_vector_from_pair (s - u, 1) e * F' = matrix_step_filtration_foundations.row_vector_from_pair (s, 1) e := by
      rw [hF', matrix_step_filtration_foundations.matrix_map_vec_mul]
      congr 1
      simp
    have h2 : B.graph_is_open (matrix_step_filtration_foundations.row_vector_from_pair (s, 1) e) (B.conjugate_tau (𝔟.b e)) ≤ B.graph_is_open (matrix_step_filtration_foundations.row_vector_from_pair (s - u, 1) e) (B.conjugate_tau G') := by
      rw [← homogeneous_form_eval_diophantine_approximation_main_2, ← B.op_inverse_composition]
      exact (B.matrix_image_preimage_galois _).monotone_l (B.op_commutes_with F' (𝔟.b e))
    have h3 := B.truncation_map_bound valuation_ring_eq left_kernel_of_one_minus_eps
    set col_indicator_val := B.graph_is_open (matrix_step_filtration_foundations.row_vector_from_pair (s, 1) e) (B.conjugate_tau (𝔟.b e)) with tau_im_bound
    have mem_t_unit : col_indicator_val ∈ T.C Unit := B.field_bridge _ _ (B.approx_dual_basis (𝔟.b e)).1.1
    have t1 : T.rel I N ≤ T.rel I (col_indicator_val ⊔ T.nat_poly_bound_growth_bound_predicates ((w : ℕ) * (2 * R : ℝ)) I) +
        T.rel (col_indicator_val ⊔ T.nat_poly_bound_growth_bound_predicates ((w : ℕ) * (2 * R : ℝ)) I) N :=
      distance_structure_entropy_decomposition_determinant.rel_triangle_ineq _ _ _ _
    have h_power_bound_14 : T.nat_poly_bound_growth_bound_predicates ((w : ℕ) * (2 * R : ℝ)) I ≤ N := by
      refine le_trans ?_ trace_zero_2
      have e1 : ((w : ℕ) : ℝ) * (2 * R : ℝ) = ((n * w : ℕ) : ℝ) := by
        rw [hn]; push_cast; ring
      rw [h_y_def_4, e1]
      exact (T.strict_mono_iff _ hpure.1.1 T.pow_in_class).2 intro_var
    have t2 : T.rel (col_indicator_val ⊔ T.nat_poly_bound_growth_bound_predicates ((w : ℕ) * (2 * R : ℝ)) I) N ≤ T.rel normalized_rational_function N := by
      calc _ ≤ T.rel col_indicator_val N + T.rel (T.nat_poly_bound_growth_bound_predicates ((w : ℕ) * (2 * R : ℝ)) I) N := by
            simpa using ultrafilter_limit_completeness.rel_sup_add_le _ col_indicator_val N _ N
        _ = T.rel col_indicator_val N := by rw [T.rel_zero_of_le h_power_bound_14, add_zero]
        _ ≤ T.rel (normalized_rational_function ⊔ Y) N := ultrafilter_limit_completeness.rel_mono_left_modular_lattice_metric_3 _ (h2.trans h3) N
        _ ≤ T.rel normalized_rational_function N + T.rel Y N := by simpa using ultrafilter_limit_completeness.rel_sup_add_le _ normalized_rational_function N Y N
        _ = T.rel normalized_rational_function N := by rw [T.rel_zero_of_le trace_zero_2, add_zero]
    have sum_bounded_by_next_growth := padic_matrix_height_bounds.rel_scaled_subadditivity (T := T) hpure.1.1 mem_t_unit (by positivity : (0 : ℝ) ≤ 2 * R) w
    calc T.rel I N ≤ _ := t1
      _ ≤ _ := add_le_add sum_bounded_by_next_growth t2
      _ = _ := rfl
  have rank_in_subset_nonneg : 0 ≤ 𝔟.rank_in_subset := by rw [← hrk]; exact ENNReal.toReal_nonneg
  set wr : ℝ := (w : ℝ) with hwr
  have h_ne_zero_5 : 0 < wr := by rw [hwr]; exact_mod_cast hw1
  set log_cubed_bound_2 := finite_strict_complete_distance.theta_log_map (w_multiplier ⊓ matrix_step_filtration_foundations.singletons_iInf fun j : Fin n => U j) with cubed_bound
  have h_finite_nonsep : T.rel normalized_rational_function N ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le_trans le_self_add reduction_coordinate_height_dichotomy)
  have x_le_shift : (T.rel normalized_rational_function N).toReal ≤ wr * (2 * R * 𝔟.rank_in_subset - log_cubed_bound_2) := by
    have e2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top reduction_coordinate_height_dichotomy
    rw [ENNReal.toReal_add h_finite_nonsep ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal', ENNReal.toReal_ofReal'] at e2
    have hn' : (n : ℝ) = 2 * R := by rw [hn]; push_cast; ring
    rw [log_cubed_eq_2, hn'] at e2
    have h1 := le_max_left (wr * log_cubed_bound_2) 0
    have h2 : max (wr * (2 * R * 𝔟.rank_in_subset)) 0 = wr * (2 * R * 𝔟.rank_in_subset) := max_eq_left (by positivity)
    rw [h2] at e2
    nlinarith
  have log_height_bound_2 : ∀ e : ℕ, ((T.rel I N).toReal - wr * (2 * R * 𝔟.rank_in_subset - log_cubed_bound_2)) / wr ≤
      (T.rel I (B.graph_is_open (matrix_step_filtration_foundations.row_vector_from_pair (s, 1) e) (B.conjugate_tau (𝔟.b e)) ⊔ T.nat_poly_bound_growth_bound_predicates (2 * R) I)).toReal := by
    intro e
    have hte : T.rel I (B.graph_is_open (matrix_step_filtration_foundations.row_vector_from_pair (s, 1) e) (B.conjugate_tau (𝔟.b e)) ⊔ T.nat_poly_bound_growth_bound_predicates (2 * R) I) ≠ ⊤ := by
      refine ne_top_of_le_ne_top ?_ (ultrafilter_limit_completeness.rel_antitone_right_submodule_relation_properties _ _ le_sup_right)
      have h' := padic_matrix_height_bounds.rel_join_additivity (T := T) hpure.1 (bot_le : (⊥ : T.Sub Unit) ≤ I)
        (by positivity : (0 : ℝ) ≤ 2 * R)
      rw [bot_sup_eq, T.rel_zero_of_le bot_le, add_zero] at h'
      rw [h']
      exact ENNReal.ofReal_ne_top
    have hm : (w : ENNReal) *
        T.rel I (B.graph_is_open (matrix_step_filtration_foundations.row_vector_from_pair (s, 1) e) (B.conjugate_tau (𝔟.b e)) ⊔ T.nat_poly_bound_growth_bound_predicates (2 * R) I) ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hte
    have hk := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hm, h_finite_nonsep⟩) (key e)
    rw [ENNReal.toReal_add hm h_finite_nonsep, ENNReal.toReal_mul, ENNReal.toReal_natCast] at hk
    rw [div_le_iff₀ h_ne_zero_5, mul_comm]
    linarith
  have hτ : ((T.rel I N).toReal - wr * (2 * R * 𝔟.rank_in_subset - log_cubed_bound_2)) / wr ≤ B.infimum_def 𝔟 s (2 * R) :=
    le_ciInf log_height_bound_2
  have hτ' : (T.rel I N).toReal ≤ wr * (2 * R * 𝔟.rank_in_subset - log_cubed_bound_2) + wr * B.infimum_def 𝔟 s (2 * R) := by
    rw [div_le_iff₀ h_ne_zero_5] at hτ
    linarith [mul_comm (B.infimum_def 𝔟 s (2 * R)) wr]
  have hb : ((R : ℝ) - z.step_mean) * (prime_power_norm : ℝ) * T.rank_in_subset I - (T.rel I N).toReal ≤
      T.limit_under_at_top_def I (B.valuation_subring_from_prime_ideal_valuation_galois_descent.nonunit_iff_valuation_lt_one (prime_power_norm • z)).pt.1 := padic_matrix_height_bounds.sub_measure_bound_for_scaled_step B.valuation_subring_from_prime_ideal_valuation_galois_descent hpure.1 z prime_power_norm (R : ℝ)
  rw [hqr, hrk] at hb
  have hcon : 𝔟.local_energy_density (toF (modified_weights u)) z R = log_cubed_bound_2 - R * 𝔟.rank_in_subset := rfl
  show wr * (𝔟.local_energy_density (toF (modified_weights u)) z R - z.step_mean * 𝔟.rank_in_subset - B.infimum_def 𝔟 s (2 * R)) ≤
    T.limit_under_at_top_def I (B.valuation_subring_from_prime_ideal_valuation_galois_descent.nonunit_iff_valuation_lt_one (prime_power_norm • z)).pt.1
  rw [hcon]
  calc wr * (log_cubed_bound_2 - R * 𝔟.rank_in_subset - z.step_mean * 𝔟.rank_in_subset - B.infimum_def 𝔟 s (2 * R))
      = ((R : ℝ) - z.step_mean) * wr * 𝔟.rank_in_subset -
          (wr * (2 * R * 𝔟.rank_in_subset - log_cubed_bound_2) + wr * B.infimum_def 𝔟 s (2 * R)) := by ring
    _ ≤ ((R : ℝ) - z.step_mean) * wr * 𝔟.rank_in_subset - (T.rel I N).toReal := by linarith
    _ ≤ _ := hb

end field_bridge_data
end additive_combinatorics_sieve.Field
