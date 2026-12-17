module
public import Proofs.vojta_integral_functional
public import Proofs.trunc_matrix_coeff_bound
public import Proofs.submodule_reduction
public import Proofs.step_projection_volume
public import Proofs.step_filtration_foundations
public import Proofs.step_function_integration_2
public import Proofs.joint_measure_shifts

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace additive_combinatorics_sieve.Field
open entropy_decomposition_determinant normed_smul_metric_space katet_metric_space probabilistic_independence_bounds

namespace rank_monotonicity_and_evaluation_bounds
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : masking_structure L)

theorem pair_map_commutes_with_op {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (x : A × A) (e : ℕ) :
    (matrix_step_filtration_foundations.row_vector_from_pair x e).map φ = matrix_step_filtration_foundations.row_vector_from_pair (φ x.1, φ x.2) e := by
  ext i j
  simp [matrix_step_filtration_foundations.row_vector_from_pair, map_mul, map_pow]

theorem rank_submatrix_monotonicity {K : Type} [CommRing K] {M : finite_strict_complete_distance.{0} K} {ι κ : Type} [Fintype ι] [Fintype κ]
    (t : Matrix κ ι K) {A B : M.Sub ι} (hAB : A ≤ B) :
    finite_strict_complete_distance.theta_log_map (B.map t) - finite_strict_complete_distance.theta_log_map (A.map t) ≤ finite_strict_complete_distance.theta_log_map B - finite_strict_complete_distance.theta_log_map A := by
  have hA := finite_strict_complete_distance.rank_map_decomposition t A
  have hB := finite_strict_complete_distance.rank_map_decomposition t B
  have hK : finite_strict_complete_distance.theta_log_map (A ⊓ matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 t ⊥) ≤ finite_strict_complete_distance.theta_log_map (B ⊓ matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 t ⊥) :=
    finite_strict_complete_distance.val_strictMono_x.monotone (inf_le_inf_right _ hAB)
  linarith

theorem evaluation_lifts_to_integral_points {k : ℕ} (E : h.matrix_family_structure k) (p : transcendental_witness L) (E' : matrix_step_filtration_foundations.matrix_step_function_data_structure (h.A.res p.1.P).M k)
    (hE : E.matrix_family_local_compat p E') (q : 𝓞 L × 𝓞 L) (hq : E'.bounded_prime_predicate (p.1.ι q.1, p.1.ι q.2)) :
    E.bounded_prime_predicate ((q.1 : L), (q.2 : L)) := by
  obtain ⟨h0, boolean_component_weight⟩ := hq
  refine ⟨fun h' => h0 ?_, fun v cons_le_sum_pairs => boolean_component_weight v ?_⟩
  · have h1 : (q.1 : L) = 0 := congrArg Prod.fst h'
    have h2 : (q.2 : L) = 0 := congrArg Prod.snd h'
    have h_coeff_eq_15 : q.1 = 0 := by exact_mod_cast h1
    have h2' : q.2 = 0 := by exact_mod_cast h2
    simp [h_coeff_eq_15, h2']
  · have hc : (((E.parameterized_level_map v 0 0 * q.1 + E.parameterized_level_map v 0 1 * q.2 : 𝓞 L)) : L) = 0 := by
      have := cons_le_sum_pairs
      simp only [matrix_step_filtration_foundations.matrix_step_function_data_structure.linear_combination_of_evaluations, E.cast v, toF, Matrix.map_apply] at this
      push_cast
      exact this
    have hz : E.parameterized_level_map v 0 0 * q.1 + E.parameterized_level_map v 0 1 * q.2 = 0 := by exact_mod_cast hc
    have := congrArg p.1.ι hz
    simp only [matrix_step_filtration_foundations.matrix_step_function_data_structure.linear_combination_of_evaluations, hE.1 v, Matrix.map_apply]
    simpa [map_add, map_mul] using this

theorem rel_map_triangle_inequality {k : ℕ} (E : h.matrix_family_structure k) (p : transcendental_witness L) (E' : matrix_step_filtration_foundations.matrix_step_function_data_structure (h.A.res p.1.P).M k)
    (hE : E.matrix_family_local_compat p E') (q : 𝓞 L × 𝓞 L) (n : ℕ) :
    valued_lattice.rel ((E'.atom_collection n).map (matrix_step_filtration_foundations.row_vector_from_pair (p.1.ι q.1, p.1.ι q.2) n))
        ((h.res p).red ((E.atom_collection n).map (matrix_step_filtration_foundations.row_vector_from_pair ((q.1 : L), (q.2 : L)) n))) ≤
      finite_strict_complete_distance.theta_log_map (E'.atom_collection n) - finite_strict_complete_distance.theta_log_map (E.atom_collection n) := by
  have is_homogeneous_2 : (h.res p).red (matrix_submodule_construction.lam E.z E.R) = matrix_submodule_construction.lam E'.z E.R := by
    simp only [matrix_submodule_construction.lam, reduction_data_field_valuation_galois.red_commutes_with_supr]
    congr 1
    funext i
    rw [hE.2.1]
    simp only [masking_structure.field_map, reduction_data_field_valuation_galois.field_map, step_function_structure_entropy_decomposition_determinant.map_step_eq_apply]
  have hΓ := evaluation_via_mapped_construction (algebraMap (𝓞 L) L) E.tomatrix_step_function_data_structure E.parameterized_level_map (fun v => E.cast v) E.one n
  have h_step_infimum_3 := evaluation_via_mapped_construction p.1.ι E' E.parameterized_level_map hE.1 E.one n
  rw [hE.2.2] at h_step_infimum_3
  have h_main_bound_2 : (h.res p).red (E.atom_collection n) ≤ E'.atom_collection n := by
    rw [hΓ, h_step_infimum_3, ← is_homogeneous_2]
    exact reduction_data_field_valuation_galois.red_commut_with_map (h.res p) _ _
  have homogeneous_form_eval_diophantine_approximation_main_2 : toF (matrix_step_filtration_foundations.row_vector_from_pair q n) = matrix_step_filtration_foundations.row_vector_from_pair ((q.1 : L), (q.2 : L)) n := pair_map_commutes_with_op _ q n
  have eval_diophantine_fn : (matrix_step_filtration_foundations.row_vector_from_pair q n).map p.1.ι = matrix_step_filtration_foundations.row_vector_from_pair (p.1.ι q.1, p.1.ι q.2) n := pair_map_commutes_with_op _ q n
  have hJX : ((h.res p).red (E.atom_collection n)).map (matrix_step_filtration_foundations.row_vector_from_pair (p.1.ι q.1, p.1.ι q.2) n) ≤
      (h.res p).red ((E.atom_collection n).map (matrix_step_filtration_foundations.row_vector_from_pair ((q.1 : L), (q.2 : L)) n)) := by
    rw [← homogeneous_form_eval_diophantine_approximation_main_2, ← eval_diophantine_fn]
    exact (h.res p).image_map_matrix_compatibility _ _
  have hJY : ((h.res p).red (E.atom_collection n)).map (matrix_step_filtration_foundations.row_vector_from_pair (p.1.ι q.1, p.1.ι q.2) n) ≤
      (E'.atom_collection n).map (matrix_step_filtration_foundations.row_vector_from_pair (p.1.ι q.1, p.1.ι q.2) n) := matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_mono _ h_main_bound_2
  have hlen := rank_submatrix_monotonicity (matrix_step_filtration_foundations.row_vector_from_pair (p.1.ι q.1, p.1.ι q.2) n) h_main_bound_2
  rw [(h.res p).preserves_lattice_configuration_box_element] at hlen
  have hmono := finite_strict_complete_distance.val_strictMono_x.monotone (le_inf hJY hJX)
  simp only [valued_lattice.rel, finite_strict_complete_distance.val_unfold]
  linarith

theorem distance_squared_bound_by_rank_sum {k : ℕ} (E : h.matrix_family_structure k) (p : transcendental_witness L) (E' : matrix_step_filtration_foundations.matrix_step_function_data_structure (h.A.res p.1.P).M k)
    (hE : E.matrix_family_local_compat p E') (q : 𝓞 L × 𝓞 L) (hq : E'.bounded_prime_predicate (p.1.ι q.1, p.1.ι q.2)) :
    dist (h.field_map p (E.box_sum_over_finite_set ((q.1 : L), (q.2 : L)))) (E'.box_sum_over_finite_set (p.1.ι q.1, p.1.ι q.2)) ^ 2 ≤
      4 * E.is_real_vector * ∑ e ∈ Finset.Icc 1 (2 * E.is_real_vector), (finite_strict_complete_distance.theta_log_map (E'.atom_collection e) - finite_strict_complete_distance.theta_log_map (E.atom_collection e)) := by
  have hoff := evaluation_lifts_to_integral_points h E p E' hE q hq
  have h_matrix_eq : E'.is_real_vector = E.is_real_vector := by
    unfold matrix_step_filtration_foundations.matrix_step_function_data_structure.is_real_vector
    rw [hE.2.2]
  have hidx : ∀ a, E'.property_R_monotone_with_params a = E.property_R_monotone_with_params a := fun a => by
    unfold matrix_step_filtration_foundations.matrix_step_function_data_structure.property_R_monotone_with_params
    rw [h_matrix_eq]
  have hXs : ∀ a, (h.field_map p (E.box_sum_over_finite_set ((q.1 : L), (q.2 : L)))).step a =
      (h.res p).red ((E.atom_collection (E.property_R_monotone_with_params a)).map (matrix_step_filtration_foundations.row_vector_from_pair ((q.1 : L), (q.2 : L)) (E.property_R_monotone_with_params a))) := fun a => by
    simp only [masking_structure.field_map, reduction_data_field_valuation_galois.field_map, step_function_structure_entropy_decomposition_determinant.map_step_eq_apply]
    rw [E.step_map_divisor_eval hoff a]
  have h_im_symm : ∀ a, (E'.box_sum_over_finite_set (p.1.ι q.1, p.1.ι q.2)).step a =
      (E'.atom_collection (E.property_R_monotone_with_params a)).map (matrix_step_filtration_foundations.row_vector_from_pair (p.1.ι q.1, p.1.ι q.2) (E.property_R_monotone_with_params a)) := fun a => by
    rw [E'.step_map_divisor_eval hq a, hidx a]
  have h_w_le_lift : step_function_structure_entropy_decomposition_determinant.bounded_support_step (E.box_sum_over_finite_set ((q.1 : L), (q.2 : L))) E.is_real_vector := by
    rw [← E.step_id_on_valid hoff]
    exact matrix_step_filtration_foundations.bounded_implies_integral_scaling_and_lax_approximation (E.bound_at_infinity hoff.1)
  have hWY : step_function_structure_entropy_decomposition_determinant.bounded_support_step (E'.box_sum_over_finite_set (p.1.ι q.1, p.1.ι q.2)) E.is_real_vector := by
    rw [← h_matrix_eq, ← E'.step_id_on_valid hq]
    exact matrix_step_filtration_foundations.bounded_implies_integral_scaling_and_lax_approximation (E'.bound_at_infinity hq.1)
  have step_eq_2 : ∀ a, (h.field_map p (E.box_sum_over_finite_set ((q.1 : L), (q.2 : L)))).step a =
      (h.res p).red ((E.box_sum_over_finite_set ((q.1 : L), (q.2 : L))).step a) := fun a => by
    simp only [masking_structure.field_map, reduction_data_field_valuation_galois.field_map, step_function_structure_entropy_decomposition_determinant.map_step_eq_apply]
  have w_subset_x : step_function_structure_entropy_decomposition_determinant.bounded_support_step (h.field_map p (E.box_sum_over_finite_set ((q.1 : L), (q.2 : L)))) E.is_real_vector := by
    refine ⟨fun a ha => ?_, fun a ha => ?_⟩
    · rw [step_eq_2, h_w_le_lift.low a ha, reduction_data_field_valuation_galois.red_top_is_top_scaled_section_coefficient_bounds_3]
    · rw [step_eq_2, h_w_le_lift.high a ha, reduction_data_field_valuation_galois.red_bot_is_bot_scaled_section_coefficient_bounds_3]
  have h_sieve_weight_2 : (E'.box_sum_over_finite_set (p.1.ι q.1, p.1.ι q.2)).step_mean = (h.field_map p (E.box_sum_over_finite_set ((q.1 : L), (q.2 : L)))).step_mean := by
    rw [← E'.step_id_on_valid hq, E'.equals_sum hq.1]
    simp only [masking_structure.field_map, reduction_data_field_valuation_galois.field_map, step_function_structure_entropy_decomposition_determinant.map_preserves_mean]
    rw [← E.step_id_on_valid hoff, E.equals_sum hoff.1]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [hE.2.1 v]
    simp only [masking_structure.field_map, reduction_data_field_valuation_galois.field_map, step_function_structure_entropy_decomposition_determinant.map_preserves_mean]
  set G : ℕ → ℝ := fun n => valued_lattice.rel ((E'.atom_collection n).map (matrix_step_filtration_foundations.row_vector_from_pair (p.1.ι q.1, p.1.ι q.2) n))
    ((h.res p).red ((E.atom_collection n).map (matrix_step_filtration_foundations.row_vector_from_pair ((q.1 : L), (q.2 : L)) n))) with h_zero_2
  have hG : ∀ a, valued_lattice.rel ((E'.box_sum_over_finite_set (p.1.ι q.1, p.1.ι q.2)).step a)
      ((h.field_map p (E.box_sum_over_finite_set ((q.1 : L), (q.2 : L)))).step a) = G (E.property_R_monotone_with_params a) := fun a => by
    rw [hXs, h_im_symm]
  have hint : ∫ a, valued_lattice.rel ((E'.box_sum_over_finite_set (p.1.ι q.1, p.1.ι q.2)).step a)
      ((h.field_map p (E.box_sum_over_finite_set ((q.1 : L), (q.2 : L)))).step a) =
      1 * ∑ i ∈ Finset.Ioc (-(E.is_real_vector : ℤ)) E.is_real_vector, G (E.property_R_monotone_with_params ((i : ℝ) * 1)) := by
    rw [integral_of_step_function_via_riemann_sum one_pos (r := E.is_real_vector)]
    · simp only [hG]
    · intro a
      rw [hG, hG]
      congr 1
      unfold matrix_step_filtration_foundations.matrix_step_function_data_structure.property_R_monotone_with_params
      simp [Int.ceil_intCast]
    · intro a ha
      have ha' : a ≤ -(E.is_real_vector : ℝ) := by linarith
      rw [hWY.low a ha', w_subset_x.low a ha']
      simp [valued_lattice.rel]
    · intro a ha
      have ha' : a > (E.is_real_vector : ℝ) := by linarith
      rw [hWY.high a ha']
      simp [valued_lattice.rel]
  have top_index_formula : ∀ i : ℤ, E.property_R_monotone_with_params ((i : ℝ) * 1) = ((E.is_real_vector : ℤ) - i + 1).toNat := fun i => by
    unfold matrix_step_filtration_foundations.matrix_step_function_data_structure.property_R_monotone_with_params
    simp [Int.ceil_intCast]
  have hsum : ∑ i ∈ Finset.Ioc (-(E.is_real_vector : ℤ)) E.is_real_vector, G (E.property_R_monotone_with_params ((i : ℝ) * 1)) ≤
      ∑ e ∈ Finset.Icc 1 (2 * E.is_real_vector), (finite_strict_complete_distance.theta_log_map (E'.atom_collection e) - finite_strict_complete_distance.theta_log_map (E.atom_collection e)) := by
    calc ∑ i ∈ Finset.Ioc (-(E.is_real_vector : ℤ)) E.is_real_vector, G (E.property_R_monotone_with_params ((i : ℝ) * 1))
        ≤ ∑ i ∈ Finset.Ioc (-(E.is_real_vector : ℤ)) E.is_real_vector, (finite_strict_complete_distance.theta_log_map (E'.atom_collection ((E.is_real_vector : ℤ) - i + 1).toNat) -
            finite_strict_complete_distance.theta_log_map (E.atom_collection ((E.is_real_vector : ℤ) - i + 1).toNat)) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [top_index_formula]
          exact rel_map_triangle_inequality h E p E' hE q _
      _ = ∑ e ∈ Finset.Icc 1 (2 * E.is_real_vector), (finite_strict_complete_distance.theta_log_map (E'.atom_collection e) - finite_strict_complete_distance.theta_log_map (E.atom_collection e)) := by
          refine Finset.sum_nbij' (fun i => ((E.is_real_vector : ℤ) - i + 1).toNat) (fun e => (E.is_real_vector : ℤ) + 1 - e)
            ?_ ?_ ?_ ?_ ?_
          · intro i hi
            simp only [Finset.mem_Ioc, Finset.mem_Icc, Finset.mem_coe] at hi ⊢
            omega
          · intro e he
            simp only [Finset.mem_Ioc, Finset.mem_Icc, Finset.mem_coe] at he ⊢
            omega
          · intro i hi
            simp only [Finset.mem_Ioc, Finset.mem_coe] at hi
            omega
          · intro e he
            simp only [Finset.mem_Icc, Finset.mem_coe] at he
            omega
          · intro i _
            rfl
  have h_rank_sum_ne_zero : (0 : ℝ) ≤ E.is_real_vector := Nat.cast_nonneg _
  rw [dist_comm]
  calc dist (E'.box_sum_over_finite_set (p.1.ι q.1, p.1.ι q.2)) (h.field_map p (E.box_sum_over_finite_set ((q.1 : L), (q.2 : L)))) ^ 2
      ≤ 2 * E.is_real_vector * ∫ x, |x.1 - x.2| ∂step_function_structure_entropy_decomposition_determinant.joint_step_measure (E'.box_sum_over_finite_set (p.1.ι q.1, p.1.ι q.2))
          (h.field_map p (E.box_sum_over_finite_set ((q.1 : L), (q.2 : L)))) := (step_function_structure_entropy_decomposition_determinant.distance_bound_by_relative_integral hWY w_subset_x).1
    _ = 2 * E.is_real_vector * (2 * (1 * ∑ i ∈ Finset.Ioc (-(E.is_real_vector : ℤ)) E.is_real_vector, G (E.property_R_monotone_with_params ((i : ℝ) * 1)))) := by
      rw [step_function_structure_entropy_decomposition_determinant.integral_abs_difference_equals_twice_relative_integral h_sieve_weight_2, hint]
    _ ≤ 2 * E.is_real_vector * (2 * (1 * ∑ e ∈ Finset.Icc 1 (2 * E.is_real_vector), (finite_strict_complete_distance.theta_log_map (E'.atom_collection e) - finite_strict_complete_distance.theta_log_map (E.atom_collection e)))) := by
      gcongr
    _ = 4 * E.is_real_vector * ∑ e ∈ Finset.Icc 1 (2 * E.is_real_vector), (finite_strict_complete_distance.theta_log_map (E'.atom_collection e) - finite_strict_complete_distance.theta_log_map (E.atom_collection e)) := by ring

end rank_monotonicity_and_evaluation_bounds

end additive_combinatorics_sieve.Field
