module

public import Proofs.matrix_truncation_gauss_sum
public import Proofs.bregman_convexity_bound
import Proofs.submodule_relation_lattice
import Proofs.filtration_step_pairings
import Proofs.step_function_integral_3
import Proofs.shift_monotone_convexity
import Proofs.lattice_step_functions
import Proofs.projection_orth_decomp
import Proofs.joint_measure_shifts
import Proofs.lattice_eval_orthogonal
import Proofs.permutation_matrix_submodule_eval

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open scoped NNReal
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant normed_smul_metric_space matrix_step_filtration_foundations

variable {A : matroid_structure_entropy_decomposition_determinant_3} (P : Nat.Primes)

def infimum_def (𝔟 : integral_element_structure A.M) (s : ℤ) (E : ℝ) : ℝ :=
  ⨅ e : ℕ, ((A.pl P).T.rel (A.conjugate_tau P (𝔟.box_sum_over_finite_set ((s : ℚ), 1)))
    ((A.conjugate_tau P (𝔟.b e)).map (padic_matrix_height_bounds.ev s e) ⊔ (A.pl P).T.nat_poly_bound_growth_bound_predicates E (A.conjugate_tau P (𝔟.box_sum_over_finite_set ((s : ℚ), 1))))).toReal

theorem infimum_nonneg (𝔟 : integral_element_structure A.M) (s : ℤ) (E : ℝ) : 0 ≤ infimum_def P 𝔟 s E :=
  Real.iInf_nonneg fun _ => ENNReal.toReal_nonneg

theorem infimum_upper_bound (𝔟 : integral_element_structure A.M) (s : ℤ) {E : ℝ} (hE : 0 ≤ E) : infimum_def P 𝔟 s E ≤ E * 𝔟.rank_in_subset := by
  set T := (A.pl P).T
  set I := A.conjugate_tau P (𝔟.box_sum_over_finite_set ((s : ℚ), 1))
  have hp : ((s : ℚ), (1 : ℚ)) ≠ 0 := by simp [Prod.ext_iff]
  have hpure := A.approx_dual_basis P (𝔟.box_sum_over_finite_set ((s : ℚ), 1))
  have hrk : T.rank_in_subset I = 𝔟.rank_in_subset := by rw [hpure.2, integral_element_structure.norm_of_eq_step_size 𝔟 hp]
  have h_ball_bound_2 : T.rel I (T.nat_poly_bound_growth_bound_predicates E I) = ENNReal.ofReal (E * 𝔟.rank_in_subset) := by
    have h := padic_matrix_height_bounds.rel_join_additivity (T := T) hpure.1 (bot_le : (⊥ : T.Sub Unit) ≤ I) hE
    rw [bot_sup_eq, T.rel_zero_of_le bot_le, add_zero, hrk] at h
    exact h
  have hbdd : BddBelow (Set.range fun e : ℕ => (T.rel I
      ((A.conjugate_tau P (𝔟.b e)).map (padic_matrix_height_bounds.ev s e) ⊔ T.nat_poly_bound_growth_bound_predicates E I)).toReal) :=
    ⟨0, by rintro _ ⟨e, rfl⟩; exact ENNReal.toReal_nonneg⟩
  refine (ciInf_le hbdd 0).trans ?_
  have hle : T.rel I ((A.conjugate_tau P (𝔟.b 0)).map (padic_matrix_height_bounds.ev s 0) ⊔ T.nat_poly_bound_growth_bound_predicates E I) ≤ T.rel I (T.nat_poly_bound_growth_bound_predicates E I) :=
    ultrafilter_limit_completeness.rel_antitone_right_submodule_relation_properties _ _ le_sup_right
  have hnn : 0 ≤ E * 𝔟.rank_in_subset := mul_nonneg hE (by rw [← hrk]; exact ENNReal.toReal_nonneg)
  calc _ ≤ (T.rel I (T.nat_poly_bound_growth_bound_predicates E I)).toReal := ENNReal.toReal_mono (by rw [h_ball_bound_2]; exact ENNReal.ofReal_ne_top) hle
    _ = E * 𝔟.rank_in_subset := by rw [h_ball_bound_2, ENNReal.toReal_ofReal hnn]

theorem infimum_trivial_top (s : ℤ) (E : ℝ) : infimum_def P (integral_element_structure.const (⊤ : A.M.Sub Unit)) s E = 0 := by
  classical
  refine le_antisymm ?_ (infimum_nonneg P _ s E)
  have hbdd : BddBelow (Set.range fun e : ℕ =>
      ((A.pl P).T.rel (A.conjugate_tau P ((integral_element_structure.const (⊤ : A.M.Sub Unit)).box_sum_over_finite_set ((s : ℚ), 1)))
        ((A.conjugate_tau P ((integral_element_structure.const (⊤ : A.M.Sub Unit)).b e)).map (padic_matrix_height_bounds.ev s e) ⊔
          (A.pl P).T.nat_poly_bound_growth_bound_predicates E (A.conjugate_tau P ((integral_element_structure.const (⊤ : A.M.Sub Unit)).box_sum_over_finite_set ((s : ℚ), 1))))).toReal) :=
    ⟨0, by rintro _ ⟨e, rfl⟩; exact ENNReal.toReal_nonneg⟩
  refine (ciInf_le hbdd 1).trans (le_of_eq ?_)
  set t : Matrix Unit (Fin 1) ℤ := padic_matrix_height_bounds.ev s 1 with ht
  set r : Matrix (Fin 1) Unit ℤ := Matrix.of fun _ _ => 1 with hr
  have monic_root_height_bound : r * t = 1 := by
    ext i j
    fin_cases i; fin_cases j
    rw [Matrix.mul_apply]
    simp [hr, ht, padic_matrix_height_bounds.ev_eq_pow]
  have pred_trace : matrix_map_int_to_ring ℚ t * matrix_map_int_to_ring ℚ r = 1 := by
    ext i j
    obtain ⟨⟩ := i; obtain ⟨⟩ := j
    rw [Matrix.mul_apply]
    simp [hr, ht, padic_matrix_height_bounds.ev_eq_pow, matrix_map_int_to_ring]
  have h_zero_locus_prop : (⊤ : A.M.Sub Unit) ≤ matroid_structure_entropy_decomposition_determinant_3.g_S_bound t ⊤ := by
    calc (⊤ : A.M.Sub Unit) = matroid_structure_entropy_decomposition_determinant_4.Sub.map (matrix_map_int_to_ring ℚ t * matrix_map_int_to_ring ℚ r) ⊤ := by rw [pred_trace, matroid_structure_entropy_decomposition_determinant_4.Sub.map_one_eq_self]
      _ = matroid_structure_entropy_decomposition_determinant_4.Sub.map (matrix_map_int_to_ring ℚ t) (matroid_structure_entropy_decomposition_determinant_4.Sub.map (matrix_map_int_to_ring ℚ r) ⊤) := by rw [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp]
      _ ≤ matroid_structure_entropy_decomposition_determinant_3.g_S_bound t ⊤ := matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_mono _ le_top
  have hsplit := matroid_structure_entropy_decomposition_determinant_3.map_of_inverse (A := A) (ℓ := P) monic_root_height_bound (⊤ : A.M.Sub (Fin 1))
  rw [integral_element_structure.const_eq_set, integral_element_structure.const_top_eval, ← hsplit]
  have hle : A.conjugate_tau P (⊤ : A.M.Sub Unit) ≤ A.conjugate_tau P (matroid_structure_entropy_decomposition_determinant_3.g_S_bound t ⊤) := (A.conjugate_tau P).monotone h_zero_locus_prop
  rw [(A.pl P).T.rel_zero_of_le (le_sup_of_le_left hle)]
  simp

theorem infimum_trivial_bot (s : ℤ) (E : ℝ) : infimum_def P (integral_element_structure.const (⊥ : A.M.Sub Unit)) s E = 0 := by
  unfold infimum_def
  simp only [integral_element_structure.const_eq_set, matroid_structure_entropy_decomposition_determinant_3.lattice_map_bot_is_bot]
  simp [(A.pl P).T.rel_zero_of_le bot_le]

theorem step_range_finite_additive_combinatorics_sieve {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} {z : M.F} {R : ℕ} (hz : is_step_function_matrix_step_filtration_foundations z R) :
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

theorem basis_shift_inequality {𝔟 : integral_element_structure A.M} (h : 𝔟.bdd_above_condition) {s u : ℤ} (transcendence_basis_implies_intermediate_field_generation : s ≠ u) (hP : ((P : ℕ) : ℤ) ∣ s - u)
    {z : A.M.F} {R : ℕ} (hz : is_step_function_matrix_step_filtration_foundations z R) :
    (padicValInt P (s - u) : ℝ) * (𝔟.local_energy_density (foldr_update u) z R - z.step_mean * 𝔟.rank_in_subset - infimum_def P 𝔟 s (2 * R)) ≤
      A.prime_eval_at_point P (𝔟.box_sum_over_finite_set ((s : ℚ), 1)) ((A.pl P).nonunit_iff_valuation_lt_one ((padicValInt P (s - u) : ℝ≥0) • z)) := by
  classical
  set T := (A.pl P).T with hT
  set n := 2 * R with hn
  set prime_power_norm : ℝ≥0 := (padicValInt P (s - u) : ℝ≥0) with ext_implies_cohomological_dimension_growth_bound
  have valuation_ring_eq : s - u ≠ 0 := sub_ne_zero.2 transcendence_basis_implies_intermediate_field_generation
  have hw1 : 1 ≤ padicValInt P (s - u) := by
    have hd : (P : ℕ) ∣ (s - u).natAbs := Int.natCast_dvd.1 hP
    exact one_le_padicValNat_of_dvd (Int.natAbs_ne_zero.2 valuation_ring_eq) hd
  set I := A.conjugate_tau P (𝔟.box_sum_over_finite_set ((s : ℚ), 1)) with hI
  have hp : ((s : ℚ), (1 : ℚ)) ≠ 0 := by simp [Prod.ext_iff]
  have hpure := A.approx_dual_basis P (𝔟.box_sum_over_finite_set ((s : ℚ), 1))
  have hrk : T.rank_in_subset I = 𝔟.rank_in_subset := by rw [hpure.2, integral_element_structure.norm_of_eq_step_size 𝔟 hp]
  have intro_var : I ≤ T.o.pow Unit := hpure.1.2.1
  have hg : (foldr_update u).det ≠ 0 := by simp [foldr_update, Matrix.det_fin_two]
  set w_multiplier : A.M.Sub (Fin n) := 𝔟.cons_vector (foldr_update u) n with h_truncation_submodule
  have hN : matroid_structure_entropy_decomposition_determinant_3.g_S_bound (padic_matrix_height_bounds.shift n) w_multiplier ≤ w_multiplier := by
    rw [matroid_structure_entropy_decomposition_determinant_3.g_S_bound, padic_matrix_height_bounds.shift_eq_X]
    exact integral_element_structure.iterated_derivation_levitz_rule 𝔟 hg Polynomial.X n
  have log_cubed_eq_2 : finite_strict_complete_distance.theta_log_map w_multiplier = n * 𝔟.rank_in_subset := integral_element_structure.degree_of_group_action 𝔟 hg n
  have hfin : (Set.range z.step).Finite := step_range_finite_additive_combinatorics_sieve hz
  let U : ℕ → A.M.Sub Unit := fun i => z.step ((R : ℝ) - (i : ℝ))
  have mono : Monotone U := by
    intro i j hij
    have : (i : ℝ) ≤ j := by exact_mod_cast hij
    exact z.anti (by linarith)
  have top : U n = ⊤ := by
    have hc : (R : ℝ) - ((2 * R : ℕ) : ℝ) = -(R : ℝ) := by push_cast; ring
    simp only [U, hn, hc]
    exact hz.2.1
  have hqr : ((prime_power_norm : ℝ≥0) : ℝ) = (padicValInt P (s - u) : ℝ) := by simp [ext_implies_cohomological_dimension_growth_bound]
  have hnq : ∀ i : ℕ, T.nat_poly_bound_growth_bound_predicates ((i : ℝ) * (padicValInt P (s - u) : ℝ)) (A.conjugate_tau P (U i)) ≤
      T.nat_poly_bound_growth_bound_predicates ((R : ℝ) * (prime_power_norm : ℝ)) ((A.pl P).step_function_map (prime_power_norm • z)).pt.1 := by
    intro i
    have h' := padic_matrix_height_bounds.step_range_finite_bound (A.pl P) hfin prime_power_norm (R : ℝ) (i : ℝ)
    rw [A.uniform_avg_eq, ← hqr]
    exact h'
  set N := T.nat_poly_bound_growth_bound_predicates ((R : ℝ) * (prime_power_norm : ℝ)) ((A.pl P).step_function_map (prime_power_norm • z)).pt.1 with card_def_2
  set Y := T.nat_poly_bound_growth_bound_predicates ((n : ℝ) * (padicValInt P (s - u) : ℝ)) (T.o.pow Unit) with h_y_def_4
  have trace_zero_2 : Y ≤ N := by
    have h' := hnq n
    rwa [top, matroid_structure_entropy_decomposition_determinant_3.matrix_sub_top_eq_pow] at h'
  have reduction_coordinate_height_dichotomy := padic_matrix_height_bounds.shift_invariant_height_bound P valuation_ring_eq mono top hnq hN
  set normalized_rational_function := matroid_structure_entropy_decomposition_determinant_4.Sub.map (padic_matrix_height_bounds.ev (s - u) n) (A.conjugate_tau P w_multiplier) with h_nonvanishing_result
  have key : ∀ e : ℕ, T.rel I N ≤ (padicValInt P (s - u) : ENNReal) *
      T.rel I ((A.conjugate_tau P (𝔟.b e)).map (padic_matrix_height_bounds.ev s e) ⊔ T.nat_poly_bound_growth_bound_predicates (2 * R) I) + T.rel normalized_rational_function N := by
    intro e
    set F' : Matrix (Fin e) (Fin e) ℤ := matrix_step_filtration_foundations.left_J_negation !![1, u; 0, 1] e with hF'
    set G' : A.M.Sub (Fin e) := matroid_structure_entropy_decomposition_determinant_3.g_S_bound F' (𝔟.b e) with hG'
    have tof_companion_eq : matrix_map_int_to_ring ℚ F' = matrix_step_filtration_foundations.left_J_negation !![1, (u : ℚ); 0, 1] e := by
      have hm : (!![1, u; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℚ) = !![1, (u : ℚ); 0, 1] := by
        ext i j; fin_cases i <;> fin_cases j <;> simp
      rw [← hm, ← matrix_step_filtration_foundations.matrix_fn_commutes_with_map]
      rfl
    have H_product_rule : (!![1, (u : ℚ); 0, 1] : Matrix (Fin 2) (Fin 2) ℚ) * foldr_update u = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [foldr_update]
    have h_rk_apply : matroid_structure_entropy_decomposition_determinant_4.Sub.map (matrix_step_filtration_foundations.left_J_negation (foldr_update u) e) G' = 𝔟.b e := by
      rw [hG', matroid_structure_entropy_decomposition_determinant_3.g_S_bound, tof_companion_eq, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp, ← matrix_step_filtration_foundations.mul_anti, H_product_rule, matrix_step_filtration_foundations.matrix_fn_identity, matroid_structure_entropy_decomposition_determinant_4.Sub.map_one_eq_self]
    have left_kernel_of_one_minus_eps : matroid_structure_entropy_decomposition_determinant_3.g_S_bound (matrix_step_filtration_foundations.trunc ℤ n e) G' ≤ w_multiplier := by
      have h_dim_bound_6 : G' ≤ matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (matrix_step_filtration_foundations.left_J_negation (foldr_update u) e) (𝔟.b e) := by
        rw [← matroid_structure_entropy_decomposition_determinant_4.Sub.map_le_iff_le_comap_2, h_rk_apply]
      rw [matroid_structure_entropy_decomposition_determinant_3.g_S_bound, padic_matrix_height_bounds.map_trunc_commutes]
      exact le_trans (matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_mono _ h_dim_bound_6) (le_iSup (fun e' =>
        matroid_structure_entropy_decomposition_determinant_4.Sub.map (matrix_step_filtration_foundations.trunc ℚ n e') (matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (matrix_step_filtration_foundations.left_J_negation (foldr_update u) e') (𝔟.b e'))) e)
    have homogeneous_form_eval_diophantine_approximation_main_2 : padic_matrix_height_bounds.ev (s - u) e * F' = padic_matrix_height_bounds.ev s e := by
      rw [hF']
      erw [matrix_step_filtration_foundations.matrix_map_vec_mul]
      congr 1
      simp
    have h2 : matroid_structure_entropy_decomposition_determinant_4.Sub.map (padic_matrix_height_bounds.ev s e) (A.conjugate_tau P (𝔟.b e)) ≤ matroid_structure_entropy_decomposition_determinant_4.Sub.map (padic_matrix_height_bounds.ev (s - u) e) (A.conjugate_tau P G') := by
      rw [← homogeneous_form_eval_diophantine_approximation_main_2, ← matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp]
      exact matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_mono _ (A.op_commutes_with P F' (𝔟.b e))
    have h3 := padic_matrix_height_bounds.truncation_map_bound P valuation_ring_eq left_kernel_of_one_minus_eps
    set col_indicator_val := matroid_structure_entropy_decomposition_determinant_4.Sub.map (padic_matrix_height_bounds.ev s e) (A.conjugate_tau P (𝔟.b e)) with tau_im_bound
    have mem_t_unit : col_indicator_val ∈ T.C Unit := T.map_preserves _ _ (A.approx_dual_basis P (𝔟.b e)).1.1
    have t1 : T.rel I N ≤ T.rel I (col_indicator_val ⊔ T.nat_poly_bound_growth_bound_predicates ((padicValInt P (s - u) : ℕ) * (2 * R : ℝ)) I) +
        T.rel (col_indicator_val ⊔ T.nat_poly_bound_growth_bound_predicates ((padicValInt P (s - u) : ℕ) * (2 * R : ℝ)) I) N :=
      distance_structure_entropy_decomposition_determinant.rel_triangle_ineq _ _ _ _
    have h_power_bound_14 : T.nat_poly_bound_growth_bound_predicates ((padicValInt P (s - u) : ℕ) * (2 * R : ℝ)) I ≤ N := by
      refine le_trans ?_ trace_zero_2
      have e1 : ((padicValInt P (s - u) : ℕ) : ℝ) * (2 * R : ℝ) = (n : ℝ) * (padicValInt P (s - u) : ℝ) := by
        simp [hn]; ring
      rw [h_y_def_4, e1]
      exact (T.strict_mono_iff _ hpure.1.1 T.pow_in_class).2 intro_var
    have t2 : T.rel (col_indicator_val ⊔ T.nat_poly_bound_growth_bound_predicates ((padicValInt P (s - u) : ℕ) * (2 * R : ℝ)) I) N ≤ T.rel normalized_rational_function N := by
      calc _ ≤ T.rel col_indicator_val N + T.rel (T.nat_poly_bound_growth_bound_predicates ((padicValInt P (s - u) : ℕ) * (2 * R : ℝ)) I) N := by
            simpa using ultrafilter_limit_completeness.rel_sup_add_le _ col_indicator_val N _ N
        _ = T.rel col_indicator_val N := by rw [T.rel_zero_of_le h_power_bound_14, add_zero]
        _ ≤ T.rel (normalized_rational_function ⊔ Y) N := ultrafilter_limit_completeness.rel_mono_left_modular_lattice_metric_3 _ (h2.trans h3) N
        _ ≤ T.rel normalized_rational_function N + T.rel Y N := by simpa using ultrafilter_limit_completeness.rel_sup_add_le _ normalized_rational_function N Y N
        _ = T.rel normalized_rational_function N := by rw [T.rel_zero_of_le trace_zero_2, add_zero]
    have sum_bounded_by_next_growth := padic_matrix_height_bounds.rel_scaled_subadditivity (T := T) hpure.1.1 mem_t_unit (by positivity : (0 : ℝ) ≤ 2 * R)
      (padicValInt P (s - u))
    calc T.rel I N ≤ _ := t1
      _ ≤ _ := add_le_add sum_bounded_by_next_growth t2
      _ = _ := rfl
  have rank_in_subset_nonneg : 0 ≤ 𝔟.rank_in_subset := by rw [← hrk]; exact ENNReal.toReal_nonneg
  set w : ℝ := (padicValInt P (s - u) : ℝ) with hw
  have h_ne_zero_5 : 0 < w := by rw [hw]; exact_mod_cast hw1
  set log_cubed_bound_2 := finite_strict_complete_distance.theta_log_map (w_multiplier ⊓ matrix_step_filtration_foundations.singletons_iInf fun j : Fin n => U j) with cubed_bound
  have h_finite_nonsep : T.rel normalized_rational_function N ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le_trans le_self_add reduction_coordinate_height_dichotomy)
  have x_le_shift : (T.rel normalized_rational_function N).toReal ≤ w * (2 * R * 𝔟.rank_in_subset - log_cubed_bound_2) := by
    have e2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top reduction_coordinate_height_dichotomy
    rw [ENNReal.toReal_add h_finite_nonsep ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal', ENNReal.toReal_ofReal'] at e2
    have hn' : (n : ℝ) = 2 * R := by rw [hn]; push_cast; ring
    rw [log_cubed_eq_2, hn'] at e2
    have h1 := le_max_left (w * log_cubed_bound_2) 0
    have h2 : max (w * (2 * R * 𝔟.rank_in_subset)) 0 = w * (2 * R * 𝔟.rank_in_subset) := max_eq_left (by positivity)
    rw [h2] at e2
    nlinarith
  have log_height_bound_2 : ∀ e : ℕ, ((T.rel I N).toReal - w * (2 * R * 𝔟.rank_in_subset - log_cubed_bound_2)) / w ≤
      (T.rel I ((A.conjugate_tau P (𝔟.b e)).map (padic_matrix_height_bounds.ev s e) ⊔ T.nat_poly_bound_growth_bound_predicates (2 * R) I)).toReal := by
    intro e
    have hte : T.rel I ((A.conjugate_tau P (𝔟.b e)).map (padic_matrix_height_bounds.ev s e) ⊔ T.nat_poly_bound_growth_bound_predicates (2 * R) I) ≠ ⊤ := by
      refine ne_top_of_le_ne_top ?_ (ultrafilter_limit_completeness.rel_antitone_right_submodule_relation_properties _ _ le_sup_right)
      have h' := padic_matrix_height_bounds.rel_join_additivity (T := T) hpure.1 (bot_le : (⊥ : T.Sub Unit) ≤ I)
        (by positivity : (0 : ℝ) ≤ 2 * R)
      rw [bot_sup_eq, T.rel_zero_of_le bot_le, add_zero] at h'
      rw [h']
      exact ENNReal.ofReal_ne_top
    have hm : (padicValInt P (s - u) : ENNReal) *
        T.rel I ((A.conjugate_tau P (𝔟.b e)).map (padic_matrix_height_bounds.ev s e) ⊔ T.nat_poly_bound_growth_bound_predicates (2 * R) I) ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hte
    have hk := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hm, h_finite_nonsep⟩) (key e)
    rw [ENNReal.toReal_add hm h_finite_nonsep, ENNReal.toReal_mul, ENNReal.toReal_natCast] at hk
    rw [div_le_iff₀ h_ne_zero_5, mul_comm]
    linarith
  have hτ : ((T.rel I N).toReal - w * (2 * R * 𝔟.rank_in_subset - log_cubed_bound_2)) / w ≤ infimum_def P 𝔟 s (2 * R) :=
    le_ciInf log_height_bound_2
  have hτ' : (T.rel I N).toReal ≤ w * (2 * R * 𝔟.rank_in_subset - log_cubed_bound_2) + w * infimum_def P 𝔟 s (2 * R) := by
    rw [div_le_iff₀ h_ne_zero_5] at hτ
    linarith [mul_comm (infimum_def P 𝔟 s (2 * R)) w]
  have hb : ((R : ℝ) - z.step_mean) * (prime_power_norm : ℝ) * T.rank_in_subset I - (T.rel I N).toReal ≤
      T.limit_under_at_top_def I ((A.pl P).nonunit_iff_valuation_lt_one (prime_power_norm • z)).pt.1 := padic_matrix_height_bounds.sub_measure_bound_for_scaled_step (A.pl P) hpure.1 z prime_power_norm (R : ℝ)
  rw [hqr, hrk] at hb
  have hcon : 𝔟.local_energy_density (foldr_update u) z R = log_cubed_bound_2 - R * 𝔟.rank_in_subset := rfl
  show w * (𝔟.local_energy_density (foldr_update u) z R - z.step_mean * 𝔟.rank_in_subset - infimum_def P 𝔟 s (2 * R)) ≤
    T.limit_under_at_top_def I ((A.pl P).nonunit_iff_valuation_lt_one (prime_power_norm • z)).pt.1
  rw [hcon]
  calc w * (log_cubed_bound_2 - R * 𝔟.rank_in_subset - z.step_mean * 𝔟.rank_in_subset - infimum_def P 𝔟 s (2 * R))
      = ((R : ℝ) - z.step_mean) * w * 𝔟.rank_in_subset -
          (w * (2 * R * 𝔟.rank_in_subset - log_cubed_bound_2) + w * infimum_def P 𝔟 s (2 * R)) := by ring
    _ ≤ ((R : ℝ) - z.step_mean) * w * 𝔟.rank_in_subset - (T.rel I N).toReal := by linarith
    _ ≤ _ := hb

theorem b_step_integrable (c : step_function_structure_matrix_step_filtration_foundations A.M) (s : ℤ) (E : ℝ) :
    MeasureTheory.Integrable fun a => infimum_def P (c.step a) s E := by
  have h := matrix_step_filtration_foundations.filtration_step_bounds_pairings.integrable_step_composition_step_composition_integrability_3 c (fun 𝔟 => infimum_def P 𝔟 s E) (infimum_trivial_bot P s E)
    (infimum_trivial_top P s E)
  simpa using h

theorem sieve_step_inequality (c : step_function_structure_matrix_step_filtration_foundations A.M) {s u : ℤ} (transcendence_basis_implies_intermediate_field_generation : s ≠ u) (hP : ((P : ℕ) : ℤ) ∣ s - u)
    {z : A.M.F} {R : ℕ} (hz : is_step_function_matrix_step_filtration_foundations z R) :
    c.local_energy_density (foldr_update u) z R - z.step_mean * (c.box_sum_over_finite_set ((s : ℚ), 1)).step_mean - ∫ a, infimum_def P (c.step a) s (2 * R) ≤
      (A.pl P).b (c.box_sum_over_finite_set ((s : ℚ), 1)) ((A.pl P).nonunit_iff_valuation_lt_one z) := by
  classical
  set p : ℚ × ℚ := ((s : ℚ), 1) with poly_map_exists
  have hp : p ≠ 0 := by simp [poly_map_exists, Prod.ext_iff]
  have valuation_ring_eq : s - u ≠ 0 := sub_ne_zero.2 transcendence_basis_implies_intermediate_field_generation
  have hw1 : 1 ≤ padicValInt P (s - u) := by
    have hd : (P : ℕ) ∣ (s - u).natAbs := Int.natCast_dvd.1 hP
    exact one_le_padicValNat_of_dvd (Int.natAbs_ne_zero.2 valuation_ring_eq) hd
  set prime_power_norm : ℝ≥0 := (padicValInt P (s - u) : ℝ≥0) with ext_implies_cohomological_dimension_growth_bound
  set w : ℝ := (padicValInt P (s - u) : ℝ) with hw
  have h_ne_zero_5 : 0 < w := by rw [hw]; exact_mod_cast hw1
  have hqr : ((prime_power_norm : ℝ≥0) : ℝ) = w := by simp [ext_implies_cohomological_dimension_growth_bound, hw]
  have hm : lift_sum_formula (A.M.Sub Unit) = 1 := entropy_decomposition_determinant.probabilistic_independence_bounds.submodule_index_one A
  set y := c.box_sum_over_finite_set p with hy
  have reduce_polynomial_identity_to_S : ∀ a, y.step a = (c.step a).box_sum_over_finite_set p := fun a => step_function_props.step_eval_eq _ a
  have h_y_exists : (Set.range y.step).Finite := by
    have hsub : Set.range y.step ⊆ (fun 𝔟 : integral_element_structure A.M => 𝔟.box_sum_over_finite_set p) '' Set.range c.step := by
      rintro _ ⟨a, rfl⟩
      exact ⟨c.step a, ⟨a, rfl⟩, (reduce_polynomial_identity_to_S a).symm⟩
    exact (c.fin.image _).subset hsub
  set n0 := (A.pl P).nonunit_iff_valuation_lt_one (prime_power_norm • z) with quadratic_form_real_part_nonnegativity
  have h_lub_value_zero : (A.pl P).atom_2 n0 = 0 := ((A.pl P).g_lipschitz_and_bilinear_bound (prime_power_norm • z) 0).2.1
  have hg : (foldr_update u).det ≠ 0 := by simp [foldr_update, Matrix.det_fin_two]
  set f : integral_element_structure A.M → ℝ := fun 𝔟 =>
    𝔟.local_energy_density (foldr_update u) z R - z.step_mean * 𝔟.rank_in_subset - infimum_def P 𝔟 s (2 * R) with hf
  have hI1 : MeasureTheory.Integrable fun a =>
      (c.step a).local_energy_density (foldr_update u) z R - if a < 0 then z.step_mean else 0 :=
    matrix_step_filtration_foundations.filtration_step_bounds_pairings.integrable_step_composition_step_composition_integrability_3 c (fun 𝔟 => 𝔟.local_energy_density (foldr_update u) z R)
      (by simp only [matrix_step_filtration_foundations.filtration_step_bounds_pairings.const_step_matrix_action hg hz, step_function_structure_entropy_decomposition_determinant.step_bot_eq_zero, zero_cone_shift_subtraction_properties])
      (by simp only [matrix_step_filtration_foundations.filtration_step_bounds_pairings.const_step_matrix_action hg hz, step_function_structure_entropy_decomposition_determinant.eval_top_equals_norm])
  have hI2 := step_function_structure_entropy_decomposition_determinant.step_function_integrable_orthogonal_pair_lattice_steps_3 y
  have I_cubed_eq_neg_I := b_step_integrable P c s (2 * R)
  have hfeq : (fun a => f (c.step a)) = fun a =>
      ((c.step a).local_energy_density (foldr_update u) z R - if a < 0 then z.step_mean else 0) -
        z.step_mean * (valued_lattice.val (y.step a) - if a < 0 then lift_sum_formula (A.M.Sub Unit) else 0) -
          infimum_def P (c.step a) s (2 * R) := by
    funext a
    rw [reduce_polynomial_identity_to_S a, finite_strict_complete_distance.val_unfold, integral_element_structure.norm_of_eq_step_size _ hp, hm]
    simp only [hf]
    split_ifs <;> ring
  have left_kernel_of_one_minus_eps : MeasureTheory.Integrable fun a =>
      ((c.step a).local_energy_density (foldr_update u) z R - if a < 0 then z.step_mean else 0) -
        z.step_mean * (valued_lattice.val (y.step a) - if a < 0 then lift_sum_formula (A.M.Sub Unit) else 0) :=
    hI1.sub (hI2.const_mul _)
  have h_integral_step : ∫ a, f (c.step a) =
      c.local_energy_density (foldr_update u) z R - z.step_mean * y.step_mean - ∫ a, infimum_def P (c.step a) s (2 * R) := by
    rw [hfeq, MeasureTheory.integral_sub left_kernel_of_one_minus_eps I_cubed_eq_neg_I,
      MeasureTheory.integral_sub hI1 (hI2.const_mul _), MeasureTheory.integral_const_mul,
      ← step_function_structure_entropy_decomposition_determinant.as_integral_orthogonal_pair_lattice_steps]
    rfl
  have hfint : MeasureTheory.Integrable fun a => f (c.step a) := by
    rw [hfeq]
    exact left_kernel_of_one_minus_eps.sub I_cubed_eq_neg_I
  have hgint : MeasureTheory.Integrable fun a => A.prime_eval_at_point P ((c.step a).box_sum_over_finite_set p) n0 := by
    have h' := matrix_step_filtration_foundations.filtration_step_bounds_pairings.integrable_step_composition_step_composition_integrability_3 c (fun 𝔟 => A.prime_eval_at_point P (𝔟.box_sum_over_finite_set p) n0)
      (by simp only [integral_element_structure.const_eq_set]; exact matroid_structure_entropy_decomposition_determinant_3.b_trivial_submodule_zero P n0)
      (by simp only [integral_element_structure.const_eq_set]; exact matroid_structure_entropy_decomposition_determinant_3.valuation_annihilator_element_zero P h_lub_value_zero)
    simp only [ite_self, sub_zero] at h'
    exact h'
  have existence_special_eigenvector : ∀ a, w * f (c.step a) ≤ A.prime_eval_at_point P ((c.step a).box_sum_over_finite_set p) n0 :=
    fun a => basis_shift_inequality P (c.deg a) transcendence_basis_implies_intermediate_field_generation hP hz
  have hmono : ∫ a, w * f (c.step a) ≤ ∫ a, A.prime_eval_at_point P ((c.step a).box_sum_over_finite_set p) n0 :=
    MeasureTheory.integral_mono (hfint.const_mul w) hgint existence_special_eigenvector
  rw [MeasureTheory.integral_const_mul, h_integral_step] at hmono
  have hby : (A.pl P).b y n0 = ∫ a, A.prime_eval_at_point P ((c.step a).box_sum_over_finite_set p) n0 := by
    rw [matroid_structure_entropy_decomposition_determinant_3.eval_integral_formula P h_y_exists h_lub_value_zero]
    simp_rw [reduce_polynomial_identity_to_S]
  rw [← hby] at hmono
  have h_shift_equiv_2 : ∀ n, (A.pl P).b y n = (A.pl P).b y.is_rat_of n := fun n => by
    have h' := (A.pl P).b_scales_linearly 1 (-y.step_mean) y n
    rw [one_smul, NNReal.coe_one, one_mul] at h'
    exact h'.symm
  have norm_sq_eq_4 : ∀ (x : A.M.F) (t : ℝ≥0), (A.pl P).nonunit_iff_valuation_lt_one (t • x) = (A.pl P).nonunit_iff_valuation_lt_one (t • x.is_rat_of) := by
    intro x t
    show (A.pl P).step_function_map (t • x).is_rat_of = (A.pl P).step_function_map (t • x.is_rat_of).is_rat_of
    rw [step_function_structure_entropy_decomposition_determinant.norm_smul_orthogonal_pair_lattice_steps, step_function_structure_entropy_decomposition_determinant.norm_smul_orthogonal_pair_lattice_steps, step_function_structure_entropy_decomposition_determinant.valuation_idempotent hm]
  have hy0 : y.is_rat_of.step_mean = 0 := step_function_structure_entropy_decomposition_determinant.step_function_component_is_zero hm y
  have hx0 : (prime_power_norm • z.is_rat_of).step_mean = 0 := by rw [step_function_structure_entropy_decomposition_determinant.rho_uniform_decomposition, step_function_structure_entropy_decomposition_determinant.step_function_component_is_zero hm, mul_zero]
  have integral_valued_implies_bounded_denominator : (1 : ℝ≥0) ≤ prime_power_norm := by rw [ext_implies_cohomological_dimension_growth_bound]; exact_mod_cast hw1
  have h_q_inv_le_j : prime_power_norm⁻¹ ≤ 1 := inv_le_one_of_one_le₀ integral_valued_implies_bounded_denominator
  have eval2_homogeneous_scaling_compatible_embedding_lifting := convex_scalar_mul_bound (A.pl P) hy0 hx0 h_q_inv_le_j
  have zero_character_bounded_denominator : prime_power_norm ≠ 0 := ne_of_gt (lt_of_lt_of_le one_pos integral_valued_implies_bounded_denominator)
  have h_eq_q : prime_power_norm⁻¹ • prime_power_norm • z.is_rat_of = z.is_rat_of := by rw [smul_smul, inv_mul_cancel₀ zero_character_bounded_denominator, one_smul]
  rw [h_eq_q] at eval2_homogeneous_scaling_compatible_embedding_lifting
  have e1 : (A.pl P).b y n0 = (A.pl P).b y.is_rat_of ((A.pl P).nonunit_iff_valuation_lt_one (prime_power_norm • z.is_rat_of)) := by
    rw [h_shift_equiv_2, quadratic_form_real_part_nonnegativity, norm_sq_eq_4]
  have e2 : (A.pl P).b y ((A.pl P).nonunit_iff_valuation_lt_one z) = (A.pl P).b y.is_rat_of ((A.pl P).nonunit_iff_valuation_lt_one z.is_rat_of) := by
    rw [h_shift_equiv_2]
    have h' := norm_sq_eq_4 z 1
    rw [one_smul, one_smul] at h'
    rw [h']
  rw [e2]
  have h_inv_norm_eq : ((prime_power_norm⁻¹ : ℝ≥0) : ℝ) = 1 / w := by rw [NNReal.coe_inv, hqr, one_div]
  rw [h_inv_norm_eq, ← e1] at eval2_homogeneous_scaling_compatible_embedding_lifting
  calc _ = 1 / w * (w * (c.local_energy_density (foldr_update u) z R - z.step_mean * y.step_mean -
          ∫ a, infimum_def P (c.step a) s (2 * R))) := by field_simp
    _ ≤ 1 / w * (A.pl P).b y n0 := by gcongr
    _ ≤ _ := eval2_homogeneous_scaling_compatible_embedding_lifting

end additive_combinatorics_sieve
