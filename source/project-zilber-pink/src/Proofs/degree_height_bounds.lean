module
public import Proofs.diophantine_approximation_majorant
public import Proofs.sieve_depth_approximation
public import Proofs.telescoped_step_bound
public import Proofs.padic_log_valuation_bounds
public import Proofs.matrix_map_submodule_elimination
public import Proofs.degree_sieve_bound
public import Proofs.exponential_sum_evaluation
public import Proofs.step_projection_volume
public import Proofs.lattice_discriminant_bounds
public import Proofs.nonneg_coeff_p_adic_bound
public import Proofs.step_sequence_approximation

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

namespace degree_height_bounds
open matroid_structure_entropy_decomposition_determinant_3 matrix_step_filtration_foundations

variable {A : matroid_structure_entropy_decomposition_determinant_3} (d : entropy_structure A) {k : ℕ} (E : matroid_structure_entropy_decomposition_determinant_3.bounded_matrix_family A k)

theorem ht_of_coprime_pair {Q : ℕ} (hQ : 1 ≤ Q) : ht ((Q : ℤ), (1 : ℤ)) = Real.log Q := by
  simp [ht, Int.natAbs_natCast, Nat.max_eq_left hQ]

theorem triangle_inequality_gsm {p : ℤ × ℤ} (hc : IsCoprime p.1 p.2) (hp : E.bounded_prime_predicate (imag_det_def p)) {j : ℕ} (hj : j < 2 * E.is_real_vector)
    (s : Finset Nat.Primes) :
    d.deg (E.atom_collection (j + 1)) - d.deg (E.atom_collection j) + finite_strict_complete_distance.theta_log_map (E.atom_collection j) * ht p -
        j * ht p * finite_strict_complete_distance.theta_log_map ((E.box_sum_over_finite_set (imag_det_def p)).step (E.is_real_vector - j)) +
        ∑ ℓ ∈ s, Real.log ℓ * A.local_relative_measure ℓ (row_vector_from_pair p (j + 1)) (E.atom_collection (j + 1)) -
        2 * entropy_bound_m (2 * j + 1) - 3 * entropy_bound_m (4 * E.is_real_vector + 1) ≤
      d.deg ((E.box_sum_over_finite_set (imag_det_def p)).step (E.is_real_vector - j)) := by
  have hw : ∀ e, A.sub_module_closure_inductive (E.atom_collection e) := fun e => matroid_structure_entropy_decomposition_determinant_3.field_element_membership E.tomatrix_step_function_data_structure E.fin e
  have h1 := d.degree_lower_bound_partial_sum (ν := geometric_data.triv A) (row_vector_from_pair p (j + 1)) (hw (j + 1)) s
    (by simp [geometric_data.triv])
  have h2 := euclidean_step_telescoping_bounds.height_drop_after_step d (geometric_data.triv A) hc (hw j)
  have h3 := euclidean_step_telescoping_bounds.per_step_bound_trivial d E hc hp hj
  rw [euclidean_step_telescoping_bounds.step_recurrence_succ E hp j, euclidean_step_telescoping_bounds.step_equals E hp j] at h1
  simp only [entropy_structure.trivial_degree_equals_deg] at h1 h2
  linarith

theorem norm_step_equals {p : ℤ × ℤ} (hp : E.bounded_prime_predicate (imag_det_def p)) (j : ℕ) :
    finite_strict_complete_distance.theta_log_map ((E.box_sum_over_finite_set (imag_det_def p)).step (E.is_real_vector - j)) = E.t_pow_r_eq (j + 1) := by
  rw [← euclidean_step_telescoping_bounds.step_equals E hp j]
  have h0 : imag_det_def p ≠ 0 := hp.1
  have := (E.tomatrix_step_function_data_structure.make_bound_element (j + 1)).norm_of_eq_step_size h0
  rw [E.tomatrix_step_function_data_structure.eq_map_step_submodule_rank_defects (j + 1) hp, E.tomatrix_step_function_data_structure.eq_step_submodule_rank_defects] at this
  simpa [matroid_structure_entropy_decomposition_determinant_3.g_S_bound, euclidean_step_telescoping_bounds.int_to_field_companion_map] using this

theorem degree_recurrence (j : ℕ) : finite_strict_complete_distance.theta_log_map (E.atom_collection (j + 1)) = finite_strict_complete_distance.theta_log_map (E.atom_collection j) + E.t_pow_r_eq (j + 1) := by
  simp [matrix_step_filtration_foundations.matrix_step_function_data_structure.t_pow_r_eq]

theorem norm_lower_bound_step_norm_house (e : ℕ) : e * E.t_pow_r_eq e - (E.tomatrix_step_function_data_structure.make_bound_element e).digit_weighted_with_piecewise_gamma ≤ finite_strict_complete_distance.theta_log_map (E.tomatrix_step_function_data_structure.full_convolution_bound e e) := by
  have hm := (E.tomatrix_step_function_data_structure.make_bound_element e).monotone_e_step_size_minus_norm_b
  have ht := (E.tomatrix_step_function_data_structure.unnamed_step_submodule_rank_defects e).limit_converges_to_c
  have := hm.ge_of_tendsto ht e
  rw [E.tomatrix_step_function_data_structure.eq_step_submodule_rank_defects] at this
  have hb : (E.tomatrix_step_function_data_structure.make_bound_element e).b e = E.tomatrix_step_function_data_structure.full_convolution_bound e e := rfl
  rw [hb] at this
  linarith

theorem d_of_step_decomposition {p : ℤ × ℤ} (hc : IsCoprime p.1 p.2) (hp : E.bounded_prime_predicate (imag_det_def p)) :
    d.D (E.box_sum_over_finite_set (imag_det_def p)) = ∑ j ∈ Finset.range (2 * E.is_real_vector), -d.deg ((E.box_sum_over_finite_set (imag_det_def p)).step (E.is_real_vector - j)) := by
  have := sieve_approximation_bounds.degree_as_sum_of_steps_sieve_approximation_bounds_3 d E hc
  rwa [E.tomatrix_step_function_data_structure.step_id_on_valid hp] at this

theorem energy_lower_bound_via_quadratic_form {p : ℚ × ℚ} (hp : p ≠ 0) :
    E.prime_power_vanishing.digit_weighted_with_piecewise_gamma ≤ ∑ v, fin_sum_inclusion (E.z v) (E.prime_power_vanishing.box_sum_over_finite_set (-(E.g v 0 1), E.g v 0 0)) - p_adic_norm_formula (E.prime_power_vanishing.box_sum_over_finite_set p) ^ 2 := by
  have h1 := E.tomatrix_step_function_data_structure.norm_of_d_eq_total_norm
  have h2 := E.prime_power_vanishing.self_discriminant_is_square hp
  have h3 : ∀ v, E.prime_power_vanishing.local_energy_density (E.g v) (E.z v) (E.R v) ≤ fin_sum_inclusion (E.z v) (E.prime_power_vanishing.box_sum_over_finite_set (-(E.g v 0 1), E.g v 0 0)) :=
    fun v => (matrix_step_filtration_foundations.height_limit_upper_lower_bounds (E.det v) E.prime_power_vanishing (E.z v) (E.R v) (E.int v)).2
  simp only [matrix_step_filtration_foundations.matrix_step_function_data_structure.filtered_ring_structure_witt_verschiebung_filtration] at h1
  have := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => h3 v
  linarith

theorem degree_lower_bound_with_log_term (hR : 1 ≤ E.is_real_vector) :
    ∑ v, -d.D (E.z v) - 90 * E.is_real_vector ^ 2 * Real.log (2 * E.H * E.is_real_vector) ≤ d.deg (E.atom_collection (2 * E.is_real_vector)) := by
  have := matrix_submodule_construction.degree_lower_bound_bounded_e E d hR (e := 2 * E.is_real_vector) (by omega) ∅
  simpa using this

theorem degree_at_zero_is_zero_degree_height_bounds : d.deg (E.atom_collection 0) = 0 := by
  have : E.atom_collection 0 = ⊥ := Subtype.ext (Subsingleton.elim _ _)
  rw [this, ← entropy_structure.trivial_degree_equals_deg d, entropy_structure.degree_bot_is_zero]

theorem u_eval_at_Q_one (hg : ∀ v, E.parameterized_level_map v = !![1, ((v : ℕ) : ℤ); 0, 1]) (Q : ℕ) (v : Fin k) :
    E.u v ((Q : ℤ), (1 : ℤ)) = (Q : ℤ) + (v : ℕ) := by
  simp [matroid_structure_entropy_decomposition_determinant_3.bounded_matrix_family.u, hg v]

theorem log_Q_times_weighted_degree_bound (d : entropy_structure A) (hg : ∀ v, E.parameterized_level_map v = !![1, ((v : ℕ) : ℤ); 0, 1]) {Q : ℕ} (hQ : 1 ≤ Q) {e : ℕ} (he₁ : 1 ≤ e)
    (he : e ≤ 2 * E.is_real_vector) :
    ∃ s : Finset Nat.Primes, Real.log Q * (finite_strict_complete_distance.theta_log_map (E.full_convolution_bound e e) - finite_strict_complete_distance.theta_log_map (E.atom_collection e)) ≤
      ∑ ℓ ∈ s, Real.log ℓ * A.local_relative_measure ℓ (row_vector_from_pair ((Q : ℤ), (1 : ℤ)) e) (E.atom_collection e) := by
  have hc : IsCoprime ((Q : ℤ), (1 : ℤ)).1 ((Q : ℤ), (1 : ℤ)).2 := isCoprime_one_right
  have hp : E.bounded_prime_predicate (imag_det_def ((Q : ℤ), (1 : ℤ))) := symmetry_extension.existence_special_elstructure E hg hQ
  obtain ⟨c, hc0, hcs, hτ⟩ := existence_nonneg_coefficients_bounded_p_adic E hc hp he₁ he
  set s : Finset Nat.Primes := Finset.univ.biUnion fun v =>
    (euclidean_step_telescoping_bounds.primes_dividing_int_finite (euclidean_step_telescoping_bounds.euclidean_value_nonzero E hp v)).toFinset with hs
  refine ⟨s, ?_⟩
  have hw : A.sub_module_closure_inductive (E.atom_collection e) := matroid_structure_entropy_decomposition_determinant_3.field_element_membership E.tomatrix_step_function_data_structure E.fin e
  have hfin : ∀ ℓ : Nat.Primes, A.local_relation_at_prime ℓ (row_vector_from_pair ((Q : ℤ), (1 : ℤ)) e) (E.atom_collection e) ≠ ⊤ :=
    fun ℓ => matroid_structure_entropy_decomposition_determinant_3.bilinear_pairing_finite ℓ (d.summable _ _ hw)
  have h1 : ∀ ℓ : Nat.Primes, ∑ v, (padicValInt ℓ (E.u v ((Q : ℤ), (1 : ℤ))) : ℝ) * c v ≤
      A.local_relative_measure ℓ (row_vector_from_pair ((Q : ℤ), (1 : ℤ)) e) (E.atom_collection e) := fun ℓ => by
    rw [matroid_structure_entropy_decomposition_determinant_3.eq_measure_toReal]
    exact (ENNReal.ofReal_le_iff_le_toReal (hfin ℓ)).1 (hτ ℓ)
  have nonvanishing_log_representation : ∀ ℓ : Nat.Primes, 0 ≤ Real.log ℓ := fun ℓ =>
    Real.log_nonneg (by exact_mod_cast ℓ.2.one_lt.le)
  have h2 : ∀ v, Real.log Q ≤ ∑ ℓ ∈ s, (padicValInt ℓ (E.u v ((Q : ℤ), (1 : ℤ))) : ℝ) * Real.log ℓ := by
    intro v
    rw [euclidean_step_telescoping_bounds.padic_log_sum_eq_log_abs (s := s) (u := E.u v ((Q : ℤ), (1 : ℤ))) (fun ℓ hℓ => by
      rw [hs, Finset.mem_biUnion]
      exact ⟨v, Finset.mem_univ _, (Set.Finite.mem_toFinset _).2 hℓ⟩)]
    rw [u_eval_at_Q_one E hg Q v]
    apply Real.log_le_log (by exact_mod_cast hQ)
    push_cast
    rw [abs_of_nonneg (by positivity)]
    linarith [(Nat.cast_nonneg (v : ℕ) : (0 : ℝ) ≤ (v : ℕ))]
  calc Real.log Q * (finite_strict_complete_distance.theta_log_map (E.full_convolution_bound e e) - finite_strict_complete_distance.theta_log_map (E.atom_collection e)) = ∑ v, c v * Real.log Q := by
        rw [← hcs, Finset.mul_sum]
        exact Finset.sum_congr rfl fun v _ => mul_comm _ _
    _ ≤ ∑ v, c v * ∑ ℓ ∈ s, (padicValInt ℓ (E.u v ((Q : ℤ), (1 : ℤ))) : ℝ) * Real.log ℓ :=
        Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (h2 v) (hc0 v)
    _ = ∑ ℓ ∈ s, Real.log ℓ * ∑ v, (padicValInt ℓ (E.u v ((Q : ℤ), (1 : ℤ))) : ℝ) * c v := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ℓ _ => Finset.sum_congr rfl fun v _ => by ring
    _ ≤ ∑ ℓ ∈ s, Real.log ℓ * A.local_relative_measure ℓ (row_vector_from_pair ((Q : ℤ), (1 : ℤ)) e) (E.atom_collection e) :=
        Finset.sum_le_sum fun ℓ _ => mul_le_mul_of_nonneg_left (h1 ℓ) (nonvanishing_log_representation ℓ)

theorem entropy_bound_m_is_monotone {m m' : ℕ} (hm : 1 ≤ m) (h : m ≤ m') : entropy_bound_m m ≤ entropy_bound_m m' := by
  unfold entropy_bound_m
  have hm0 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hmm : (m : ℝ) ≤ m' := by exact_mod_cast h
  have hl : Real.log (2 * m) ≤ Real.log (2 * m') := Real.log_le_log (by positivity) (by linarith)
  have h_last_bound_4 : 0 ≤ Real.log (2 * m) := Real.log_nonneg (by linarith)
  exact mul_le_mul hmm hl h_last_bound_4 (by linarith)

theorem degree_increment_lower_bound (hg : ∀ v, E.parameterized_level_map v = !![1, ((v : ℕ) : ℤ); 0, 1]) {Q : ℕ} (hQ : 1 ≤ Q) {j : ℕ}
    (hj : j < 2 * E.is_real_vector) :
    d.deg (E.atom_collection (j + 1)) - d.deg (E.atom_collection j) - Real.log Q * (E.tomatrix_step_function_data_structure.make_bound_element (j + 1)).digit_weighted_with_piecewise_gamma -
        5 * entropy_bound_m (4 * E.is_real_vector + 1) ≤ d.deg ((E.box_sum_over_finite_set (imag_det_def ((Q : ℤ), (1 : ℤ)))).step (E.is_real_vector - j)) := by
  have hc : IsCoprime ((Q : ℤ), (1 : ℤ)).1 ((Q : ℤ), (1 : ℤ)).2 := isCoprime_one_right
  have hp : E.bounded_prime_predicate (imag_det_def ((Q : ℤ), (1 : ℤ))) := symmetry_extension.existence_special_elstructure E hg hQ
  obtain ⟨s, hs⟩ := log_Q_times_weighted_degree_bound E d hg hQ (e := j + 1) (by omega) (by omega)
  have h := triangle_inequality_gsm d E hc hp hj s
  rw [norm_step_equals E hp j, ht_of_coprime_pair hQ] at h
  have h3 := norm_lower_bound_step_norm_house E (j + 1)
  have h4 := degree_recurrence E j
  have hm : entropy_bound_m (2 * j + 1) ≤ entropy_bound_m (4 * E.is_real_vector + 1) := entropy_bound_m_is_monotone (by omega) (by omega)
  have hL : 0 ≤ Real.log Q := Real.log_nonneg (by exact_mod_cast hQ)
  have h5 := mul_le_mul_of_nonneg_left h3 hL
  push_cast at h5 h
  nlinarith

theorem floor_function_on_interval {j : ℕ} {a : ℝ} (ha : a ∈ Set.Ioc ((E.is_real_vector : ℝ) - j - 1) (E.is_real_vector - j)) :
    E.tomatrix_step_function_data_structure.property_R_monotone_with_params a = j + 1 := by
  have hc : ⌈a⌉ = (E.is_real_vector : ℤ) - j := by
    rw [Int.ceil_eq_iff]
    push_cast
    constructor <;> linarith [ha.1, ha.2]
  simp only [matrix_step_filtration_foundations.matrix_step_function_data_structure.property_R_monotone_with_params, hc]
  omega

theorem sum_weights_bounded : ∑ j ∈ Finset.range (2 * E.is_real_vector), (E.tomatrix_step_function_data_structure.make_bound_element (j + 1)).digit_weighted_with_piecewise_gamma ≤ E.prime_power_vanishing.digit_weighted_with_piecewise_gamma := by
  set f : ℝ → ℝ := fun a => (E.prime_power_vanishing.step a).digit_weighted_with_piecewise_gamma with hf
  have rational_in_zmultiples_implies_zero : ∀ a, 0 ≤ f a := fun a => matrix_step_filtration_foundations.integral_element_structure.digit_extraction_is_nonnegative _
  have hint : Integrable f := matrix_step_filtration_foundations.step_approximation_integrability.integrable_cocycle E.prime_power_vanishing
  set s : ℕ → Set ℝ := fun j => Set.Ioc ((E.is_real_vector : ℝ) - j - 1) (E.is_real_vector - j) with hs
  have hdisj : Set.Pairwise (↑(Finset.range (2 * E.is_real_vector)) : Set ℕ) (Function.onFun Disjoint s) := by
    intro i _ j _ hij
    rw [Function.onFun, Set.disjoint_left]
    intro x hx hy
    simp only [hs, Set.mem_Ioc] at hx hy
    rcases Nat.lt_or_gt_of_ne hij with h | h
    · have : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
      linarith
    · have : (j : ℝ) + 1 ≤ i := by exact_mod_cast h
      linarith
  have complex_sign_to_zmod2 : ∀ j, ∫ a in s j, f a = (E.tomatrix_step_function_data_structure.make_bound_element (j + 1)).digit_weighted_with_piecewise_gamma := by
    intro j
    rw [setIntegral_congr_fun measurableSet_Ioc (g := fun _ => (E.tomatrix_step_function_data_structure.make_bound_element (j + 1)).digit_weighted_with_piecewise_gamma)
      (fun a ha => by simp only [hf]; rw [show E.prime_power_vanishing.step a = E.tomatrix_step_function_data_structure.make_bound_element (E.tomatrix_step_function_data_structure.property_R_monotone_with_params a) from rfl,
        floor_function_on_interval E ha])]
    simp [setIntegral_const, Real.volume_real_Ioc]
  calc ∑ j ∈ Finset.range (2 * E.is_real_vector), (E.tomatrix_step_function_data_structure.make_bound_element (j + 1)).digit_weighted_with_piecewise_gamma
      = ∑ j ∈ Finset.range (2 * E.is_real_vector), ∫ a in s j, f a := Finset.sum_congr rfl fun j _ => (complex_sign_to_zmod2 j).symm
    _ = ∫ a in ⋃ j ∈ Finset.range (2 * E.is_real_vector), s j, f a :=
        (integral_biUnion_finset _ (fun _ _ => measurableSet_Ioc) hdisj fun _ _ => hint.integrableOn).symm
    _ ≤ ∫ a, f a := setIntegral_le_integral hint (Filter.Eventually.of_forall rational_in_zmultiples_implies_zero)
    _ = E.prime_power_vanishing.digit_weighted_with_piecewise_gamma := rfl

end degree_height_bounds

theorem main_degree_upper_bound {A : matroid_structure_entropy_decomposition_determinant_3} {d : entropy_structure A} (hA : d.good_curve_structure 2000) {k : ℕ} (E : matroid_structure_entropy_decomposition_determinant_3.bounded_matrix_family A k)
    {R Q : ℕ} (hk : 1 ≤ k) (hR1 : 1 ≤ R) (hQ : 1 ≤ Q) (hR : ∀ v, E.R v = R) (hH : E.H = k)
    (hg : ∀ v, E.parameterized_level_map v = !![1, ((v : ℕ) : ℤ); 0, 1]) :
    d.D (E.box_sum_over_finite_set (imag_det_def (Q, 1))) ≤ ∑ v, d.D (E.z v) +
      Real.log Q * (∑ v, fin_sum_inclusion (E.z v) (E.prime_power_vanishing.box_sum_over_finite_set (imag_det_def (-((v : ℕ) : ℤ), 1))) -
        p_adic_norm_formula (E.box_sum_over_finite_set (imag_det_def (Q, 1))) ^ 2) +
      2000 * (k : ℝ) ^ 3 * (R : ℝ) ^ 2 * Real.log (4 * (k : ℝ) ^ 2 * R) := by
  classical
  set p : ℤ × ℤ := ((Q : ℤ), (1 : ℤ)) with poly_map_exists
  have hc : IsCoprime p.1 p.2 := isCoprime_one_right
  have hp : E.bounded_prime_predicate (imag_det_def p) := symmetry_extension.existence_special_elstructure E hg hQ
  have h_matrix_eq : E.is_real_vector = k * R := by
    simp [matrix_step_filtration_foundations.matrix_step_function_data_structure.is_real_vector, hR, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  have h_uniform_finrank : 1 ≤ E.is_real_vector := by rw [h_matrix_eq]; exact Nat.one_le_iff_ne_zero.2 (by positivity)
  have hL : 0 ≤ Real.log Q := Real.log_nonneg (by exact_mod_cast hQ)
  have hD := degree_height_bounds.d_of_step_decomposition d E hc hp
  have hsum : ∑ j ∈ Finset.range (2 * E.is_real_vector), -d.deg ((E.box_sum_over_finite_set (imag_det_def p)).step (E.is_real_vector - j)) ≤
      ∑ j ∈ Finset.range (2 * E.is_real_vector), (-(d.deg (E.atom_collection (j + 1)) - d.deg (E.atom_collection j)) +
        Real.log Q * (E.tomatrix_step_function_data_structure.make_bound_element (j + 1)).digit_weighted_with_piecewise_gamma + 5 * entropy_bound_m (4 * E.is_real_vector + 1)) :=
    Finset.sum_le_sum fun j hj => by
      have := degree_height_bounds.degree_increment_lower_bound d E hg hQ (Finset.mem_range.1 hj)
      linarith
  have h_telescope_result : ∑ j ∈ Finset.range (2 * E.is_real_vector), (d.deg (E.atom_collection (j + 1)) - d.deg (E.atom_collection j)) =
      d.deg (E.atom_collection (2 * E.is_real_vector)) - d.deg (E.atom_collection 0) := Finset.sum_range_sub (fun j => d.deg (E.atom_collection j)) _
  have hrhs : ∑ j ∈ Finset.range (2 * E.is_real_vector), (-(d.deg (E.atom_collection (j + 1)) - d.deg (E.atom_collection j)) +
        Real.log Q * (E.tomatrix_step_function_data_structure.make_bound_element (j + 1)).digit_weighted_with_piecewise_gamma + 5 * entropy_bound_m (4 * E.is_real_vector + 1)) =
      -(d.deg (E.atom_collection (2 * E.is_real_vector)) - d.deg (E.atom_collection 0)) +
        Real.log Q * ∑ j ∈ Finset.range (2 * E.is_real_vector), (E.tomatrix_step_function_data_structure.make_bound_element (j + 1)).digit_weighted_with_piecewise_gamma +
        ((2 * E.is_real_vector : ℕ) : ℝ) * (5 * entropy_bound_m (4 * E.is_real_vector + 1)) := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_neg_distrib, h_telescope_result, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [hrhs, ← hD] at hsum
  have hΓ := degree_height_bounds.degree_lower_bound_with_log_term d E h_uniform_finrank
  rw [Finset.sum_neg_distrib] at hΓ
  have h_conj_product := degree_height_bounds.degree_at_zero_is_zero_degree_height_bounds d E
  have eigenvalue_equation_for_P_e := degree_height_bounds.sum_weights_bounded E
  have h_scaled_bound_11 := degree_height_bounds.energy_lower_bound_via_quadratic_form E (p := imag_det_def p) hp.1
  rw [E.tomatrix_step_function_data_structure.step_id_on_valid hp] at h_scaled_bound_11
  have extended_node_to_base : ∀ v, (-(E.g v 0 1), E.g v 0 0) = imag_det_def (-((v : ℕ) : ℤ), 1) := fun v => by
    simp [E.cast v, hg v, matrix_map_int_to_ring, imag_det_def]
  simp only [extended_node_to_base] at h_scaled_bound_11
  have h_mem_11 := euclidean_step_telescoping_bounds.real_inequality_bound_log_real_inequality_bounds E.is_real_vector
  have from_membership : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have composed_bound_ge_one : (1 : ℝ) ≤ R := by exact_mod_cast hR1
  have h_rank_sum_2 : (E.is_real_vector : ℝ) = k * R := by exact_mod_cast h_matrix_eq
  have h_h_bound : (E.H : ℝ) = k := by exact_mod_cast hH
  have h_log_four : 0 ≤ Real.log (4 * (k : ℝ) ^ 2 * R) := Real.log_nonneg (by nlinarith)
  have height_log_bound_2 : Real.log (2 * E.H * E.is_real_vector) ≤ Real.log (4 * (k : ℝ) ^ 2 * R) := by
    rw [h_h_bound, h_rank_sum_2]; exact Real.log_le_log (by positivity) (by nlinarith)
  have log_b_nonneg : Real.log (2 * E.is_real_vector) ≤ Real.log (4 * (k : ℝ) ^ 2 * R) := by
    rw [h_rank_sum_2]; exact Real.log_le_log (by positivity) (by nlinarith)
  have hcast : ((2 * E.is_real_vector : ℕ) : ℝ) = 2 * (E.is_real_vector : ℝ) := by push_cast; ring
  rw [hcast] at h_mem_11 hsum
  have k_at_least_three : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 3 := by nlinarith
  have hsq : (E.is_real_vector : ℝ) ^ 2 = (k : ℝ) ^ 2 * (R : ℝ) ^ 2 := by rw [h_rank_sum_2]; ring
  have hA : 90 * (E.is_real_vector : ℝ) ^ 2 * Real.log (2 * E.H * E.is_real_vector) ≤
      90 * ((k : ℝ) ^ 2 * (R : ℝ) ^ 2) * Real.log (4 * (k : ℝ) ^ 2 * R) := by
    rw [← hsq]; exact mul_le_mul_of_nonneg_left height_log_bound_2 (by positivity)
  have hB : 200 * (E.is_real_vector : ℝ) ^ 2 * Real.log (2 * E.is_real_vector) ≤
      200 * ((k : ℝ) ^ 2 * (R : ℝ) ^ 2) * Real.log (4 * (k : ℝ) ^ 2 * R) := by
    rw [← hsq]; exact mul_le_mul_of_nonneg_left log_b_nonneg (by positivity)
  have hC : 290 * ((k : ℝ) ^ 2 * (R : ℝ) ^ 2) * Real.log (4 * (k : ℝ) ^ 2 * R) ≤
      2000 * (k : ℝ) ^ 3 * (R : ℝ) ^ 2 * Real.log (4 * (k : ℝ) ^ 2 * R) := by
    have : 290 * ((k : ℝ) ^ 2 * (R : ℝ) ^ 2) ≤ 2000 * (k : ℝ) ^ 3 * (R : ℝ) ^ 2 := by
      have valuation_compat : 0 ≤ (R : ℝ) ^ 2 := by positivity
      nlinarith
    exact mul_le_mul_of_nonneg_right this h_log_four
  have h_mul_le_11 := mul_le_mul_of_nonneg_left (eigenvalue_equation_for_P_e.trans h_scaled_bound_11) hL
  rw [h_conj_product] at hsum
  linarith

end additive_combinatorics_sieve
