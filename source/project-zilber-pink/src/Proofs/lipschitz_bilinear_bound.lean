module

public import Proofs.matroid_field_bridge
public import Proofs.bilinear_form_valuation_bound
public import Proofs.reduction_map_commutes
public import Proofs.reduction_map_monotonicity
public import Proofs.lattice_step_functions
public import Proofs.projection_orth_decomp
public import Proofs.sup_convolution_approximation
public import Proofs.normed_cone_structure

@[expose] public section

noncomputable section
open scoped NNReal
namespace additive_combinatorics_sieve.Field.field_bridge_data
open entropy_decomposition_determinant normed_smul_metric_space
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : finite_strict_complete_distance.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : field_bridge_data 𝔽 O M P 𝔓} {ι : O →+* algebraic_closure_zmod P} {R : finite_strict_complete_distance.{0} (algebraic_closure_zmod P)}

theorem lipshitz_bound_on_zeros {𝔏 : Type} [valued_complete_lattice 𝔏] (v : theory_with_continuous_lub 𝔏) (y : step_function_structure_entropy_decomposition_determinant 𝔏) {n n' : v.T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.X}
    (hn : v.atom_2 n = 0) (hn' : v.atom_2 n' = 0) : v.b y n ≤ v.b y n' + p_adic_norm_formula y.is_rat_of * dist n n' := by
  have corollary_Q : ∀ m, v.b 0 m = 0 := by
    intro m
    have h := v.bilinear_form_bounded_by_norm_times_distance 0 m
    rw [step_function_structure_entropy_decomposition_determinant.norm_zero_orthogonal_pair_lattice_steps] at h
    have h0 : p_adic_norm_formula (0 : step_function_structure_entropy_decomposition_determinant 𝔏) = 0 := by simp [p_adic_norm_formula]
    rw [h0, zero_mul] at h
    exact abs_nonpos_iff.mp h
  have h := ((v.g_lipschitz_and_bilinear_bound y 0).2.2.2.2) n n' hn hn'
  rw [corollary_Q, corollary_Q, sub_zero, sub_zero, step_function_structure_entropy_decomposition_determinant.norm_zero_orthogonal_pair_lattice_steps] at h
  have h' : dist y.is_rat_of 0 = p_adic_norm_formula y.is_rat_of := rfl
  rw [h'] at h
  linarith [(abs_le.mp h).2]

theorem map_nonexpansive (Z : reduction_data_field_valuation_galois B ι R) (y y' : M.F) :
    dist (Z.field_map y).is_rat_of (Z.field_map y').is_rat_of ≤ dist y y' := by
  rw [← Z.lift_proj_commutes, ← Z.lift_proj_commutes]
  exact (Z.dist_nonexpanding_under _ _).trans (step_function_structure_entropy_decomposition_determinant.proj_dist_le_dist B.valuation_subring_from_prime_ideal_valuation_galois_descent.sub_unit_trivial y y')

theorem map_preserves_lipschitz (Z : reduction_data_field_valuation_galois B ι R) (y : M.F) : p_adic_norm_formula (Z.field_map y).is_rat_of = p_adic_norm_formula y.is_rat_of := by
  rw [← Z.lift_proj_commutes]
  exact (Z.map_preserves_lattice_configuration_box_element_3 _).2

theorem scaled_bilinear_bound_field_valuation_submodule (Z : reduction_data_field_valuation_galois B ι R) (y z : M.F) (hz : (Set.range z.step).Finite) (s : ℝ≥0) :
    B.valuation_subring_from_prime_ideal_valuation_galois_descent.b y (B.valuation_subring_from_prime_ideal_valuation_galois_descent.nonunit_iff_valuation_lt_one (s • z)) ≤ s * fin_sum_inclusion (Z.field_map y).is_rat_of (Z.field_map z).is_rat_of + 2 * p_adic_norm_formula y.is_rat_of := by
  set v := B.valuation_subring_from_prime_ideal_valuation_galois_descent with boolean_component_weight
  have hm : lift_sum_formula (M.Sub Unit) = 1 := v.sub_unit_trivial
  set w : M.F := s • z with hw
  set z' : M.F := w.quantize_step 1 0 one_pos with hz'
  have index_map_property : (Set.range w.step).Finite := step_function_structure_entropy_decomposition_determinant.finite_range_preserved_under_smul hz s
  have h_range_finite : (Set.range z'.step).Finite := by
    refine index_map_property.subset ?_
    rintro _ ⟨a, rfl⟩
    exact ⟨_, (step_function_structure_entropy_decomposition_determinant.ceil_shift_step_eq 1 0 one_pos w a).symm⟩
  have h_z_exists_5 : ∀ a : ℝ, z'.step a = z'.step ((⌈a⌉ : ℤ) : ℝ) := by
    intro a
    simp [hz', step_function_structure_entropy_decomposition_determinant.ceil_shift_step_eq]
  have hd : dist w z' ≤ 1 := by
    have h1 := step_function_structure_entropy_decomposition_determinant.approx_point_within_delta (θ := 0) one_pos w
    rwa [hm, Real.sqrt_one, one_mul] at h1
  have norm_sq_eq_4 : dist (v.nonunit_iff_valuation_lt_one w) (v.nonunit_iff_valuation_lt_one z') ≤ 1 :=
    ((v.g_lipschitz_and_bilinear_bound w z').1).trans ((step_function_structure_entropy_decomposition_determinant.proj_dist_le_dist hm w z').trans hd)
  have h1 := lipshitz_bound_on_zeros v y (v.g_lipschitz_and_bilinear_bound w w).2.1 (v.g_lipschitz_and_bilinear_bound z' z').2.1
  have hy0 : 0 ≤ p_adic_norm_formula y.is_rat_of := dist_nonneg
  have h_coeff_eq_15 : v.b y (v.nonunit_iff_valuation_lt_one w) ≤ v.b y (v.nonunit_iff_valuation_lt_one z') + p_adic_norm_formula y.is_rat_of := by nlinarith
  have h2 : v.b y (v.nonunit_iff_valuation_lt_one z') ≤ fin_sum_inclusion (Z.field_map y).is_rat_of (Z.field_map z').is_rat_of := bilinear_form_bound_symmetric Z y h_range_finite h_z_exists_5
  have h3 := inner_lipschitz_in_second_arg (Z.field_map y).is_rat_of (Z.field_map z').is_rat_of (Z.field_map w).is_rat_of
  have hdr : dist (Z.field_map z').is_rat_of (Z.field_map w).is_rat_of ≤ 1 := by
    refine (map_nonexpansive Z z' w).trans ?_
    rw [dist_comm]
    exact hd
  have theta_series_eq : (Z.field_map w).is_rat_of = s • (Z.field_map z).is_rat_of := by
    rw [hw, Z.proj_smul_x, step_function_structure_entropy_decomposition_determinant.norm_smul_orthogonal_pair_lattice_steps]
  rw [theta_series_eq, inner_smul_right_normed_cone_structure, map_preserves_lipschitz] at h3
  rw [theta_series_eq] at hdr
  have h5 := mul_le_of_le_one_right hy0 hdr
  linarith

theorem pl_b_scaled_bound (Z : reduction_data_field_valuation_galois B ι R) (y z : M.F) (s : ℝ≥0) :
    B.valuation_subring_from_prime_ideal_valuation_galois_descent.b y (B.valuation_subring_from_prime_ideal_valuation_galois_descent.nonunit_iff_valuation_lt_one (s • z)) ≤ s * fin_sum_inclusion (Z.field_map y).is_rat_of (Z.field_map z).is_rat_of + 2 * p_adic_norm_formula y.is_rat_of := by
  set v := B.valuation_subring_from_prime_ideal_valuation_galois_descent with boolean_component_weight
  have hm : lift_sum_formula (M.Sub Unit) = 1 := v.sub_unit_trivial
  have hy0 : 0 ≤ p_adic_norm_formula y.is_rat_of := dist_nonneg
  have hs0 : (0 : ℝ) ≤ s := s.2
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set K : ℝ := 2 * s * p_adic_norm_formula y.is_rat_of + 1 with hK
  have hK0 : 0 < K := by positivity
  obtain ⟨z₀, hz₀, hfin⟩ := Metric.dense_iff.mp step_function_structure_entropy_decomposition_determinant.finite_range_step_dense_orthogonal_pair_lattice_steps_3 z (ε / K) (div_pos hε hK0)
  have hd : dist z z₀ < ε / K := by rw [dist_comm]; exact hz₀
  have moller_character_formula : 0 ≤ dist z z₀ := dist_nonneg
  have h0 := scaled_bilinear_bound_field_valuation_submodule Z y z₀ hfin s
  have norm_sq_eq_4 : dist (v.nonunit_iff_valuation_lt_one (s • z)) (v.nonunit_iff_valuation_lt_one (s • z₀)) ≤ s * dist z z₀ :=
    ((v.g_lipschitz_and_bilinear_bound _ _).1).trans ((step_function_structure_entropy_decomposition_determinant.proj_dist_le_dist hm _ _).trans (le_of_eq (normed_smul_metric_space.dist_smul_eq_mul_dist_v2 s z z₀)))
  have h1 := lipshitz_bound_on_zeros v y (v.g_lipschitz_and_bilinear_bound (s • z) (s • z)).2.1 (v.g_lipschitz_and_bilinear_bound (s • z₀) (s • z₀)).2.1
  have h_coeff_eq_15 : v.b y (v.nonunit_iff_valuation_lt_one (s • z)) ≤ v.b y (v.nonunit_iff_valuation_lt_one (s • z₀)) + p_adic_norm_formula y.is_rat_of * (s * dist z z₀) :=
    by linarith [mul_le_mul_of_nonneg_left norm_sq_eq_4 hy0]
  have h3 := inner_lipschitz_in_second_arg (Z.field_map y).is_rat_of (Z.field_map z₀).is_rat_of (Z.field_map z).is_rat_of
  have hdr : dist (Z.field_map z₀).is_rat_of (Z.field_map z).is_rat_of ≤ dist z z₀ := by
    refine (map_nonexpansive Z z₀ z).trans (le_of_eq (dist_comm _ _))
  rw [map_preserves_lipschitz] at h3
  have h5 : fin_sum_inclusion (Z.field_map y).is_rat_of (Z.field_map z₀).is_rat_of ≤ fin_sum_inclusion (Z.field_map y).is_rat_of (Z.field_map z).is_rat_of + p_adic_norm_formula y.is_rat_of * dist z z₀ := by
    have := mul_le_mul_of_nonneg_left hdr hy0
    linarith
  have reduction_coordinate_height_dichotomy : (s : ℝ) * fin_sum_inclusion (Z.field_map y).is_rat_of (Z.field_map z₀).is_rat_of ≤
      s * fin_sum_inclusion (Z.field_map y).is_rat_of (Z.field_map z).is_rat_of + s * (p_adic_norm_formula y.is_rat_of * dist z z₀) := by
    rw [← mul_add]; exact mul_le_mul_of_nonneg_left h5 hs0
  have h7 : 2 * s * p_adic_norm_formula y.is_rat_of * dist z z₀ ≤ ε := by
    have z_sub_x_ne_zero : 2 * s * p_adic_norm_formula y.is_rat_of * dist z z₀ ≤ K * dist z z₀ :=
      mul_le_mul_of_nonneg_right (by rw [hK]; linarith) moller_character_formula
    have h_sub_ne_zero : K * dist z z₀ ≤ ε := by
      have := mul_le_mul_of_nonneg_left hd.le hK0.le
      rwa [mul_div_cancel₀ _ hK0.ne'] at this
    linarith
  nlinarith [h0, h_coeff_eq_15, reduction_coordinate_height_dichotomy, h7]

end additive_combinatorics_sieve.Field.field_bridge_data
