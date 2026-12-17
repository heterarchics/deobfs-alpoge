module

public import Proofs.sieve_truncated_sequence
public import Proofs.submodule_coloring_predicate
public import Proofs.lattice_step_functions
public import Proofs.projection_orth_decomp
public import Proofs.sup_convolution_approximation
public import Proofs.normed_cone_structure

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open scoped NNReal
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant normed_smul_metric_space

theorem norm_commutes_with_projection {A : matroid_structure_entropy_decomposition_determinant_3} (P : Nat.Primes) (y : A.M.F) : (A.field_map P y).is_rat_of = A.field_map P y.is_rat_of := by
  simp only [step_function_structure_entropy_decomposition_determinant.is_rat_of, matroid_structure_entropy_decomposition_determinant_3.map_preserves_lattice_configuration_box_element_3, matroid_structure_entropy_decomposition_determinant_3.proj_translation]

theorem bounded_function_lipschitz_bound {𝔏 : Type} [valued_complete_lattice 𝔏] (v : theory_with_continuous_lub 𝔏) (y : step_function_structure_entropy_decomposition_determinant 𝔏) {n n' : v.T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.X}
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

theorem scaled_element_norm_bound_additive_combinatorics_sieve {A : matroid_structure_entropy_decomposition_determinant_3} (h : step_function_bound_prop A) (P : Nat.Primes) (y z : A.M.F)
    (hz : (Set.range z.step).Finite) (s : ℝ≥0) :
    (A.pl P).b y ((A.pl P).nonunit_iff_valuation_lt_one (s • z)) ≤
      s * fin_sum_inclusion (A.field_map P y).is_rat_of (A.field_map P z).is_rat_of + 2 * p_adic_norm_formula y.is_rat_of := by
  set v := A.pl P with boolean_component_weight
  have hm : lift_sum_formula (A.M.Sub Unit) = 1 := v.sub_unit_trivial
  set w : A.M.F := s • z with hw
  set z' : A.M.F := w.quantize_step 1 0 one_pos with hz'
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
  have h1 := bounded_function_lipschitz_bound v y (v.g_lipschitz_and_bilinear_bound w w).2.1 (v.g_lipschitz_and_bilinear_bound z' z').2.1
  have hy0 : 0 ≤ p_adic_norm_formula y.is_rat_of := dist_nonneg
  have h_coeff_eq_15 : v.b y (v.nonunit_iff_valuation_lt_one w) ≤ v.b y (v.nonunit_iff_valuation_lt_one z') + p_adic_norm_formula y.is_rat_of := by nlinarith
  have h2 : v.b y (v.nonunit_iff_valuation_lt_one z') ≤ fin_sum_inclusion (A.field_map P y).is_rat_of (A.field_map P z').is_rat_of := h P y z' h_range_finite h_z_exists_5
  have h3 := inner_lipschitz_in_second_arg (A.field_map P y).is_rat_of (A.field_map P z').is_rat_of (A.field_map P w).is_rat_of
  have hdr : dist (A.field_map P z').is_rat_of (A.field_map P w).is_rat_of ≤ 1 := by
    rw [norm_commutes_with_projection, norm_commutes_with_projection]
    have h4 := (matroid_structure_entropy_decomposition_determinant_3.map_is_lipschitz_one_lattice_configuration_box_element P).dist_le_mul z'.is_rat_of w.is_rat_of
    simp only [NNReal.coe_one, one_mul] at h4
    refine h4.trans ((step_function_structure_entropy_decomposition_determinant.proj_dist_le_dist hm z' w).trans ?_)
    rw [dist_comm]
    exact hd
  have hnr : p_adic_norm_formula (A.field_map P y).is_rat_of = p_adic_norm_formula y.is_rat_of := by
    rw [norm_commutes_with_projection, matroid_structure_entropy_decomposition_determinant_3.map_preserves_lattice_configuration_box_element_4]
  have theta_series_eq : (A.field_map P w).is_rat_of = s • (A.field_map P z).is_rat_of := by
    rw [hw, matroid_structure_entropy_decomposition_determinant_3.proj_smul_x, step_function_structure_entropy_decomposition_determinant.norm_smul_orthogonal_pair_lattice_steps]
  rw [theta_series_eq, inner_smul_right_normed_cone_structure, hnr] at h3
  rw [theta_series_eq] at hdr
  have h5 := mul_le_of_le_one_right hy0 hdr
  linarith

end additive_combinatorics_sieve
