module

public import Proofs.z_function_integrability
public import Proofs.trunc_adjugate_symplectic
public import Proofs.reduction_map_monotonicity
public import Proofs.reduction_map_congruence
public import Proofs.lattice_truncation
public import Proofs.resultant_ring_map
public import Proofs.filtration_step_pairings
public import Proofs.antitone_valuation_integral
public import Proofs.submodule_relation_props

@[expose] public section

noncomputable section
namespace additive_combinatorics_sieve.Field
open entropy_decomposition_determinant normed_smul_metric_space matrix_step_filtration_foundations

theorem rank_submodular_identity {K : Type} [CommRing K] {M : finite_strict_complete_distance.{0} K} {ι κ : Type} [Fintype ι] [Fintype κ]
    (t : Matrix κ ι K) (A : M.Sub ι) (L : M.Sub κ) :
    finite_strict_complete_distance.theta_log_map (A ⊓ L.preimage_2 t) = finite_strict_complete_distance.theta_log_map A - finite_strict_complete_distance.theta_log_map (A.map t) + finite_strict_complete_distance.theta_log_map (A.map t ⊓ L) := by
  have h1 := finite_strict_complete_distance.rank_map_decomposition t (A ⊓ L.preimage_2 t)
  have h2 := finite_strict_complete_distance.rank_map_decomposition t A
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_inf_comap_eq] at h1
  have h3 : A ⊓ L.preimage_2 t ⊓ matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 t ⊥ = A ⊓ matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 t ⊥ := by
    rw [inf_assoc, inf_eq_right.2 (matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_mono t bot_le)]
  rw [h3] at h1
  linarith

theorem basis_map_bound_by_height {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} (𝔟 : integral_element_structure M) {g : Matrix (Fin 2) (Fin 2) K}
    (hg : g.det ≠ 0) (q e : ℕ) : (𝔟.b e).map (trunc_times_inverse g q e) ≤ 𝔟.cons_vector g q := by
  have hF : IsUnit (left_J_negation g e).det := isUnit_iff_ne_zero.2 (matrix_map_det_nonzero hg e)
  have h1 : (left_J_negation g e)⁻¹ * left_J_negation g e = 1 := Matrix.nonsing_inv_mul _ hF
  have h2 : left_J_negation g e * (left_J_negation g e)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hF
  unfold trunc_times_inverse
  rw [← matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_eq_comap_of_inverse_submodule_lattice_operations_3 h1 h2]
  exact le_iSup (fun e => ((𝔟.b e).preimage_2 (left_J_negation g e)).map (trunc K q e)) e

theorem det_one_matrix_maps_to_invertible {O 𝔽 : Type} [CommRing O] [Field 𝔽] [Algebra O 𝔽] {g : Matrix (Fin 2) (Fin 2) O} (hg : g.det = 1) : (toF (𝔽 := 𝔽) g).det ≠ 0 := by
  have h := (algebraMap O 𝔽).map_det g
  rw [hg, map_one] at h
  rw [show toF (𝔽 := 𝔽) g = (algebraMap O 𝔽).mapMatrix g from rfl, ← h]
  exact one_ne_zero

namespace reduction_data_field_valuation_galois
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : finite_strict_complete_distance.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : field_bridge_data 𝔽 O M P 𝔓} {ι : O →+* algebraic_closure_zmod P} {R : finite_strict_complete_distance.{0} (algebraic_closure_zmod P)}
  (Z : reduction_data_field_valuation_galois B ι R)

theorem red_inf_map_le_map_inf_red {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O) (A : M.Sub κ)
    (L : M.Sub κ') : Z.red (A ⊓ L.preimage_2 (toF t)) ≤ Z.red A ⊓ (Z.red L).preimage_2 (t.map ι) := by
  refine le_inf (Z.red.mono inf_le_left) ((matroid_structure_entropy_decomposition_determinant_4.Sub.map_comap_galois_connection _).le_iff_le.1 ?_)
  refine (Z.image_map_matrix_compatibility t _).trans (Z.red.mono ?_)
  exact (matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_mono _ inf_le_right).trans ((matroid_structure_entropy_decomposition_determinant_4.Sub.map_comap_galois_connection _).l_u_le L)

theorem basis_height_bound_det_one {𝔟 : integral_element_structure M} (h : 𝔟.bdd_above_condition) {g : Matrix (Fin 2) (Fin 2) O} (hg : g.det = 1)
    {x : OnePoint (algebraic_closure_zmod P)} (hgx : g.map ι = one_point_matrix_matrix_step_filtration_foundations x) {z : M.F} {n : ℕ} (hz : is_step_function_matrix_step_filtration_foundations z n) {q : ℕ}
    (hq : 2 * n ≤ q) :
    𝔟.local_energy_density (toF g) z n ≤ (Z.restrict_basis 𝔟).local_energy_density (one_point_matrix_matrix_step_filtration_foundations x) (Z.field_map z) n + Z.prime_exponent_existence 𝔟 x q := by
  have h_g_bound_2 := det_one_matrix_maps_to_invertible (𝔽 := 𝔽) hg
  obtain ⟨-, hrk, -, -⟩ := Z.restrict_basis_properties h
  have hL : Z.red (reverse_window_sequence z n) = reverse_window_sequence (Z.field_map z) n := (Z.red_commutes_with_transform z n).symm
  have key : ∀ e, finite_strict_complete_distance.theta_log_map (𝔟.cons_vector (toF g) (2 * n) ⊓ reverse_window_sequence z n) ≤
      finite_strict_complete_distance.theta_log_map (𝔟.cons_vector (toF g) (2 * n)) +
        finite_strict_complete_distance.theta_log_map (M := R) ((Z.restrict_basis 𝔟).cons_vector (one_point_matrix_matrix_step_filtration_foundations x) (2 * n) ⊓ reverse_window_sequence (Z.field_map z) n) -
        finite_strict_complete_distance.theta_log_map (M := R) ((Z.basis_to_module_map 𝔟 e).map (trunc_times_inverse (one_point_matrix_matrix_step_filtration_foundations x) (2 * n) e)) := by
    intro e
    set t : Matrix (Fin (2 * n)) (Fin e) O := trunc O (2 * n) e * left_J_negation g.adjugate e with ht
    have hj : trunc_times_inverse (toF (𝔽 := 𝔽) g) (2 * n) e = toF t := toF_trunc_adjugate_identity hg (2 * n) e
    have h_j_eq_comp : trunc_times_inverse (one_point_matrix_matrix_step_filtration_foundations x) (2 * n) e = t.map ι := by
      rw [← hgx]; exact map_trunc_adjugate_identity ι hg (2 * n) e
    have e1 := rank_submodular_identity (toF (𝔽 := 𝔽) t) (𝔟.b e) (reverse_window_sequence z n)
    have e2 : finite_strict_complete_distance.theta_log_map (𝔟.b e ⊓ (reverse_window_sequence z n).preimage_2 (toF t)) ≤
        finite_strict_complete_distance.theta_log_map (M := R) (Z.red (𝔟.b e) ⊓ (reverse_window_sequence (Z.field_map z) n).preimage_2 (t.map ι)) := by
      rw [← Z.preserves_lattice_configuration_box_element (𝔟.b e ⊓ (reverse_window_sequence z n).preimage_2 (toF t)), ← hL]
      exact finite_strict_complete_distance.rank_monotone_in_naturals (Z.red_inf_map_le_map_inf_red t _ _)
    have g_inverse_lipschitz := rank_submodular_identity (t.map ι) (Z.red (𝔟.b e)) (reverse_window_sequence (Z.field_map z) n)
    have hsub : (Z.red (𝔟.b e)).map (t.map ι) ≤ (Z.restrict_basis 𝔟).cons_vector (one_point_matrix_matrix_step_filtration_foundations x) (2 * n) := by
      rw [← h_j_eq_comp]
      exact (le_iSup (fun e => (Z.basis_to_module_map 𝔟 e).map (trunc_times_inverse (one_point_matrix_matrix_step_filtration_foundations x) (2 * n) e)) e).trans
        (Z.z_bound_by_sup h x (2 * n))
    have eventually_property_c_at_top : finite_strict_complete_distance.theta_log_map (M := R) ((Z.red (𝔟.b e)).map (t.map ι) ⊓ reverse_window_sequence (Z.field_map z) n) ≤
        finite_strict_complete_distance.theta_log_map (M := R) ((Z.restrict_basis 𝔟).cons_vector (one_point_matrix_matrix_step_filtration_foundations x) (2 * n) ⊓ reverse_window_sequence (Z.field_map z) n) :=
      finite_strict_complete_distance.rank_monotone_in_naturals (inf_le_inf_right _ hsub)
    have bounded_height_and_index_main_implication := Z.preserves_lattice_configuration_box_element (𝔟.b e)
    have hX : (𝔟.b e).map (toF t) ≤ 𝔟.cons_vector (toF g) (2 * n) := by
      rw [← hj]; exact basis_map_bound_by_height 𝔟 h_g_bound_2 (2 * n) e
    have hm := finite_strict_complete_distance.rank_modular_law_matroid_filtration_valuation ((𝔟.b e).map (toF t)) (𝔟.cons_vector (toF g) (2 * n) ⊓ reverse_window_sequence z n)
    have h7 : (𝔟.b e).map (toF t) ⊓ (𝔟.cons_vector (toF g) (2 * n) ⊓ reverse_window_sequence z n) =
        (𝔟.b e).map (toF t) ⊓ reverse_window_sequence z n := by
      rw [← inf_assoc, inf_eq_left.2 hX]
    have z_sub_x_ne_zero : finite_strict_complete_distance.theta_log_map ((𝔟.b e).map (toF t) ⊔ (𝔟.cons_vector (toF g) (2 * n) ⊓ reverse_window_sequence z n)) ≤
        finite_strict_complete_distance.theta_log_map (𝔟.cons_vector (toF g) (2 * n)) := finite_strict_complete_distance.rank_monotone_in_naturals (sup_le hX inf_le_left)
    rw [h7] at hm
    show _ ≤ _ - finite_strict_complete_distance.theta_log_map (M := R) ((Z.red (𝔟.b e)).map (trunc_times_inverse (one_point_matrix_matrix_step_filtration_foundations x) (2 * n) e))
    rw [h_j_eq_comp]
    linarith
  have hlim := (Z.tendsto_z_map 𝔟 x (2 * n)).const_sub
    (finite_strict_complete_distance.theta_log_map (𝔟.cons_vector (toF g) (2 * n)) +
      finite_strict_complete_distance.theta_log_map (M := R) ((Z.restrict_basis 𝔟).cons_vector (one_point_matrix_matrix_step_filtration_foundations x) (2 * n) ⊓ reverse_window_sequence (Z.field_map z) n))
  have left_kernel_of_one_minus_eps := ge_of_tendsto' hlim key
  have winding_number_lattice := integral_element_structure.degree_of_group_action 𝔟 h_g_bound_2 (2 * n)
  have hom : Z.prime_exponent_existence 𝔟 x (2 * n) ≤ Z.prime_exponent_existence 𝔟 x q := Z.monotone_scaled_section_coefficient_bounds h x hq
  unfold integral_element_structure.local_energy_density
  unfold prime_exponent_existence at hom
  rw [hrk]
  unfold prime_exponent_existence
  push_cast at winding_number_lattice hom ⊢
  linarith

theorem cone_height_bound_det_one (c : step_function_structure_matrix_step_filtration_foundations M) {g : Matrix (Fin 2) (Fin 2) O} (hg : g.det = 1)
    {x : OnePoint (algebraic_closure_zmod P)} (hgx : g.map ι = one_point_matrix_matrix_step_filtration_foundations x) {z : M.F} {n : ℕ} (hz : is_step_function_matrix_step_filtration_foundations z n) {q : ℕ}
    (hq : 2 * n ≤ q) :
    c.local_energy_density (toF g) z n ≤ (Z.field_construction_from_M c).local_energy_density (one_point_matrix_matrix_step_filtration_foundations x) (Z.field_map z) n + Z.integrated c x q := by
  have h_g_bound_2 := det_one_matrix_maps_to_invertible (𝔽 := 𝔽) hg
  have hdx : (one_point_matrix_matrix_step_filtration_foundations x).det ≠ 0 := by rw [one_point_matrix_det_one_matrix_step_filtration_foundations_3]; exact one_ne_zero
  have hz' := Z.preserves_congruence hz
  have hF : MeasureTheory.Integrable fun a =>
      (c.step a).local_energy_density (toF g) z n - if a < 0 then z.step_mean else 0 :=
    filtration_step_bounds_pairings.integrable_step_composition_step_composition_integrability_3 c (fun 𝔟 => 𝔟.local_energy_density (toF g) z n)
      (by rw [filtration_step_bounds_pairings.const_step_matrix_action h_g_bound_2 hz, step_integral_minimizer.bottom_valuation_zero])
      (by rw [filtration_step_bounds_pairings.const_step_matrix_action h_g_bound_2 hz, step_function_structure_entropy_decomposition_determinant.eval_top_equals_norm])
  have hG : MeasureTheory.Integrable fun a =>
      ((Z.field_construction_from_M c).step a).local_energy_density (one_point_matrix_matrix_step_filtration_foundations x) (Z.field_map z) n - if a < 0 then (Z.field_map z).step_mean else 0 :=
    filtration_step_bounds_pairings.integrable_step_composition_step_composition_integrability_3 (Z.field_construction_from_M c) (fun 𝔟 => 𝔟.local_energy_density (one_point_matrix_matrix_step_filtration_foundations x) (Z.field_map z) n)
      (by rw [filtration_step_bounds_pairings.const_step_matrix_action hdx hz', step_integral_minimizer.bottom_valuation_zero])
      (by rw [filtration_step_bounds_pairings.const_step_matrix_action hdx hz', step_function_structure_entropy_decomposition_determinant.eval_top_equals_norm])
  have hO := Z.integrated_integrable c x q
  have hm : (Z.field_map z).step_mean = z.step_mean := (Z.map_preserves_lattice_configuration_box_element_3 z).1
  have existence_special_eigenvector : ∀ a, ((c.step a).local_energy_density (toF g) z n - if a < 0 then z.step_mean else 0) ≤
      (((Z.field_construction_from_M c).step a).local_energy_density (one_point_matrix_matrix_step_filtration_foundations x) (Z.field_map z) n - if a < 0 then (Z.field_map z).step_mean else 0) +
        Z.prime_exponent_existence (c.step a) x q := by
    intro a
    have hs := Z.basis_height_bound_det_one (c.deg a) hg hgx hz hq
    have hst : (Z.field_construction_from_M c).step a = Z.restrict_basis (c.step a) := rfl
    rw [hst, hm]
    split_ifs <;> linarith
  calc c.local_energy_density (toF g) z n = ∫ a, ((c.step a).local_energy_density (toF g) z n - if a < 0 then z.step_mean else 0) := rfl
    _ ≤ ∫ a, ((((Z.field_construction_from_M c).step a).local_energy_density (one_point_matrix_matrix_step_filtration_foundations x) (Z.field_map z) n -
          if a < 0 then (Z.field_map z).step_mean else 0) + Z.prime_exponent_existence (c.step a) x q) :=
        MeasureTheory.integral_mono hF (hG.add hO) existence_special_eigenvector
    _ = (Z.field_construction_from_M c).local_energy_density (one_point_matrix_matrix_step_filtration_foundations x) (Z.field_map z) n + Z.integrated c x q := by
        rw [MeasureTheory.integral_add hG hO]; rfl

end reduction_data_field_valuation_galois

end additive_combinatorics_sieve.Field
