import Proofs.orbit_decomposition_hypotheses
import Proofs.automorphic_transfer_hypotheses_3
import Proofs.matrix_entry_bounds_3
import Proofs.monotone_in_bound
import Proofs.denominator_approximation
import Proofs.diophantine_approx_bounds_2

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace diophantine_approximation_bounds_7.H.orbit_covering_iteration
open Matrix almost_complex_lattice_automorphic almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.transfer_structure_congruence.bounded_approximation_properties fast_growing_bounds_algebraic fast_growing_bounds_algebraic.K
open matrix_quadratic_form_bounds (valid_params_probabilistic_independence_bounds)
variable {D H : data_bundle_almost_complex_lattice_automorphic} {U : nat_le_mul_class D.n} {R R' : ℕ}

theorem sd_bounded_by_dim (h : bounded_integral_element_bounded_integrality D R) (l : R ≤ R') : bounded_integral_element_bounded_integrality D R' :=
  ⟨h.1.trans l, ⟨h.2.1.1.trans l, fun i k m => (h.2.1.2 i k m).trans (Nat.cast_le.2 l)⟩, fun i => tower_exp_and_integral_bounds.denominator_monotone (h.2.2 i) l⟩
theorem equivariant_map_transfer_with_isomorphism {φ : Matrix (Fin D.n) (Fin H.n) ℚ} {z : vec_2 D.n ℝ} {W : Set (vec_2 D.n ℝ)} (trace_zero_sl2_subalgebra : D.Sub U) (w : W ⊆ D.X)
    (lie : ∀ x, φ * ad H.L ℚ x = ad D.L ℚ (φ *ᵥ x) * φ) (t_is_divisible_by_p : LinearMap.range φ.mulVecLin = D.shift_deriv U) (hz : z ∈ real_span_lie (U ⊓ D.exists_commute U))
    (im : (fun x => map_to_real_x φ *ᵥ x + z) '' H.X = W) : ad D.L ℝ z * map_to_real_x φ = 0 ∧ ∀ (H' : data_bundle_almost_complex_lattice_automorphic) β β', H'.Hom H β → H.Hom H' β' → β * β' = 1 →
      fast_growing_bounds_algebraic.compatible_embedding_structure H' D (φ * β) z ∧ (fun x => map_to_real_x (φ * β) *ᵥ x + z) '' H'.X = W := by
  have c : ad D.L ℝ z * map_to_real_x φ = 0 := Matrix.ext_of_mulVec_single fun i => by
    have m : map_to_real_x φ *ᵥ Pi.single i 1 ∈ real_span_lie ((⊤ : nat_le_mul_class H.n).map φ.mulVecLin) := (span_map_eq_map_span φ).ge ⟨_, mem_real_span_top, rfl⟩
    rw [Submodule.map_top, t_is_divisible_by_p] at m
    rw [← mulVec_mulVec, ad_antisymmetric_simultaneous_diagonalization_lie, zero_mulVec, mem_span_iff_ad_zero.1 (real_span_inf.le hz).2 _ (bounded_lattice_approximation.integral_form_monotone (Submodule.span_le.2 (by
      rintro _ ⟨x, a, x', b, rfl⟩; exact trace_zero_sl2_subalgebra x a x' b)) m), neg_zero]
  have le : D.minimal_sub_object z ≤ U ⊓ D.exists_commute U := sInf_le ⟨fun x a x' b => by rw [mem_iff_ad_zero.1 b.2 x a.1]; exact zero_mem _, hz⟩
  refine ⟨c, fun H' β β' h h' e => ?_⟩
  have i : (fun x => map_to_real_x (φ * β) *ᵥ x + z) '' H'.X = W := by
    rw [← im]
    refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨x, m, rfl⟩
      exact ⟨map_to_real_x β *ᵥ x, h.2 x m, by simp only [rat_det_mul, mulVec_mulVec]⟩
    · rintro _ ⟨x, m, rfl⟩
      exact ⟨map_to_real_x β' *ᵥ x, h'.2 x m, by simp only [mulVec_mulVec, ← rat_det_mul, Matrix.mul_assoc, e, Matrix.mul_one]⟩
  refine ⟨⟨fun x => ?_, ⟨by rw [rat_det_mul, ← Matrix.mul_assoc, c, Matrix.zero_mul], Submodule.span_eq_bot.2 ?_⟩,
    fun x m => w (i.le ⟨x, m, rfl⟩)⟩, i⟩
  · rw [Matrix.mul_assoc, h.1, ← Matrix.mul_assoc, lie, mulVec_mulVec, Matrix.mul_assoc]
  · rintro _ ⟨x, a, x', b, rfl⟩
    exact mem_iff_ad_zero.1 (le b).2 x (le a).1

variable {F : ℕ → ℕ} {S : zeta_measure_structure} (g : fast_growing_structure F)
include g
theorem g_S_bound (nm : uniform_filtration_lift_structure F S) {α z} (sh : bounded_integral_element_bounded_integrality H R) (sd : bounded_integral_element_bounded_integrality D R) (a : neighborhood_structure R α) (b : coordinate_integrality ℝ R z) (m : fast_growing_bounds_algebraic.compatible_embedding_structure H D α z) :
    complex_invariance (F^[9] R) fun p => ∃ x ∈ (fun x => map_to_real_x α *ᵥ x + z) '' H.X, valid_params_probabilistic_independence_bounds ((S.C D).θ 3 x) p := by
  have l : OpSubgroupStructure 3 R := ⟨by decide, dvd_rfl, le_trans (by decide) sd.1⟩
  have : sc_reaches_class (sc_from_growth g sd.1) ((S.C H).r 3) 1 := ⟨(nm.nm H 3 R sh l).r⟩
  have : sc_reaches_class (sc_from_growth g sd.1) ((S.C D).r 3) 1 := ⟨(nm.nm D 3 R sd l).r⟩
  have : sc_reaches_class (sc_from_growth g sd.1) (F R) 1 := ⟨le_rfl⟩
  have := bounded_equivalence_extension.sc_from_growth holds_free_lattice_evaluation.K_satisfies_bounded_equivalence_instance g sd.1
  have d := nm.to_onnf_abbrev H D α z 3 3 R sh sd l l a b m
  have e (p) : (∃ x ∈ (fun x => map_to_real_x α *ᵥ x + z) '' H.X, valid_params_probabilistic_independence_bounds ((S.C D).θ 3 x) p) ↔
      ∃ q, pair_in_scaled_fiber_product H.X ((S.C H).θ 3) (fun y => (S.C D).θ 3 (map_to_real_x α *ᵥ y + z)) (q, p) :=
    ⟨by rintro ⟨_, ⟨x, m, rfl⟩, t, n, rfl⟩; exact ⟨_, x, m, 1, t, one_ne_zero, n, rfl⟩,
      fun ⟨_, x, m, _, t, _, n, e⟩ => ⟨_, ⟨x, m, rfl⟩, t, n, congrArg Prod.snd e⟩⟩
  simp only [e]
  generalize pair_in_scaled_fiber_product H.X ((S.C H).θ 3) (fun y => (S.C D).θ 3 (map_to_real_x α *ᵥ y + z)) = G at d
  exact ((class_bounded_equivalence.ex (S := fun _ p q => G (q, p)) (h := (class_bounded_equivalence.of_exists_and_bound (s := sc_from_growth g sd.1) d).comp _ (fun p : _ × _ => (p.2, p.1)) _)).up
    (j := 9) (by decide)).h
theorem scaled_y0 (relation_monotone_zero_level : diophantine_approximation_and_covering.uniform_property F) (sd : bounded_integral_element_bounded_integrality D R) {y n v} (a : D.good_sequence_properties U y) (p : D.projection_structure_step_filtration_projection U n v) (hn : n ≤ R) (boolean_component_weight : ∀ i j, |v i j| ≤ R) :
    ∃ y', D.good_sequence_properties U y' ∧ coordinate_integrality ℝ (F^[10] R) y' := by
  have : diophantine_approx_class (sc_from_growth g sd.1) D 0 := ⟨sd⟩
  have : sc_reaches_class (sc_from_growth g sd.1) n 0 := ⟨hn⟩
  have : sc_reaches_class (sc_from_growth g sd.1) (F R) 1 := ⟨le_rfl⟩
  have hh (i j) : sc_reaches_class (sc_from_growth g sd.1) (v i j).natAbs 0 := .implies_X (boolean_component_weight i j)
  have : class_bounded_equivalence theta_series_sum_theta_series_lie_algebra (sc_from_growth g sd.1) (fun _ (p : vec_2 D.n ℝ × Unit) => p.1 ∈ D.X) 3 :=
    ((class_bounded_equivalence.of_exists_and_bound (s := sc_from_growth g sd.1) (relation_monotone_zero_level D R (F R) sd le_rfl).2.1).comp _ (fun p : _ × Unit => p.1) _).up (by decide)
  obtain ⟨y', ⟨m, e⟩, b⟩ := (diophantine_approximation_and_covering.cardinality_bound_real ((sc_from_growth g sd.1).f_preserves_bound 9) (count_in_set (sc_from_growth g sd.1) _ 9)
    (S := fun x => x ∈ D.X ∧ v.map (Int.cast : ℤ → ℝ) *ᵥ x = (n : ℝ) • x) (predicate_approximation_truncation (sc_from_growth g sd.1) 9) ⟨a.1, two_pow_le_ack_three p (strong_implies_weak_condition a) a.2.2⟩).1
  exact ⟨y', ⟨m, a.2.1, ((real_span_lie U).smul_mem_iff (zeta_eval_pair p).ne').1 (e ▸ poly_q_is p y')⟩, fun i => tower_exp_and_integral_bounds.denominator_monotone (b i)
    ((infl_bound_via_A g (n := 1) (by decide) _).trans ((sc_from_growth g sd.1).bounded_succ_instance 9).ge)⟩
theorem index_type_constructor (block_extract_lower_right : orbit_decomposition_property_main_hypothesis_properties) (nm : uniform_filtration_lift_structure F S) (sub : basis_existence_decomposition.integral_basis_change F) (relation_monotone_zero_level : diophantine_approximation_and_covering.uniform_property F) (sd : bounded_integral_element_bounded_integrality D R) {y n v} (a : D.good_sequence_properties U y) (p : D.projection_structure_step_filtration_projection U n v)
    (hn : n ≤ R) (boolean_component_weight : ∀ i j, |v i j| ≤ R) : complex_invariance (F^[29] R) fun z => ∃ x ∈ D.shifted_set U y, valid_params_probabilistic_independence_bounds ((S.C D).θ 3 x) z := by
  obtain ⟨y', a', b⟩ := scaled_y0 g relation_monotone_zero_level sd a p hn boolean_component_weight
  rw [show D.shifted_set U y = D.shifted_set U y' from Set.ext fun x => and_congr_right fun _ =>
    ((real_span_lie U).sub_mem_iff_left a.2.2).trans ((real_span_lie U).sub_mem_iff_left a'.2.2).symm]
  obtain ⟨H, φ, rk, lie, t_is_divisible_by_p, z, im⟩ := block_extract_lower_right D U y' a'
  obtain ⟨c, k⟩ := equivariant_map_transfer_with_isomorphism (W := D.shifted_set U y') a.2.1 (fun _ => And.left) lie t_is_divisible_by_p z im
  have at_5 : basis_existence_decomposition.bounded_sum_inductive R U := computable_pred_nat_le_computable_function_closure_5 p (strong_implies_weak_condition a) fun i => Submodule.subset_span ⟨(p.2 _).1, fun j => by
    rw [cast_vec_int_to_rat, show (v *ᵥ Pi.single i 1) j = v j i by simp]
    exact tower_exp_and_integral_bounds.alpha_k_is_integer (boolean_component_weight j i) (le_trans (by decide) sd.1)⟩
  have u {i j} (l : i ≤ j) : F^[i] R ≤ F^[j] R := (sc_from_growth g sd.1).up l
  have s1 := sd_bounded_by_dim sd (u (Nat.zero_le 10))
  obtain ⟨H', β, β', φ', i_two_ge_one, inv_gamma_mul_eq_one, e1, -, y0_in_domain_X, sh, submatrix_2, e, -⟩ := sub D H (F^[10] R) φ y' ⟨s1.1, s1.2.1⟩ rk lie
    (t_is_divisible_by_p ▸ basis_existence_decomposition.bounded_sum_inductive.mono (u (i := 2) (by decide)) (basis_existence_decomposition.matrix_eigenvalue_lattice.D_U_is_FF_orthogonality_diophantine_approximation_3 g ⟨sd.1, sd.2.1⟩ at_5)) (fun i => b (i, ())) c
  rw [← Function.iterate_succ_apply' F] at sh submatrix_2
  obtain ⟨m, w⟩ := k H' β β' i_two_ge_one.2.2 inv_gamma_mul_eq_one.2.2 e1
  have q : neighborhood_structure (F^[11] R) (φ * β) := e ▸ fun i j => P.algebraic_element_preserved_forward (Int.castRingHom ℚ) (submatrix_2 i j)
  rw [show map_to_real_x φ *ᵥ H.y₀ = map_to_real_x (φ * β) *ᵥ H'.y₀ by rw [rat_det_mul, ← mulVec_mulVec, ← y0_in_domain_X]; rfl] at m w
  generalize φ * β = α at m w q
  have : diophantine_approx_class (sc_from_growth g sd.1) H' 11 := ⟨sh⟩
  have : algebraic_element ℝ (sc_from_growth g sd.1) y' 10 := ⟨b⟩
  have := algebraic_element.e_is_idempotent (s := sc_from_growth g sd.1) (j := 11) q
  rw [← w, show 29 = 9 + 20 from rfl, Function.iterate_add_apply]
  exact g_S_bound g nm (sd_bounded_by_dim sh (u (by decide))) (sd_bounded_by_dim sd (u (Nat.zero_le _))) (fun i j => tower_exp_and_integral_bounds.denominator_monotone (q i j) (u (by decide)))
    (K.cons_bit (sc_from_growth g sd.1) 20) m
theorem main_result_at_iterate_33 (lv : almost_complex_lattice_automorphic.F.theta_abelian_variety_heights) (le_H_plus_one_times_pi : almost_complex_lattice_automorphic.F.gram_matrix_determinant) (action_preserves_subspace_and_rank : almost_complex_lattice_automorphic.F.axiom_equivariance) (block_extract_lower_right : orbit_decomposition_property_main_hypothesis_properties) (nm : uniform_filtration_lift_structure F S) (re : fast_growing_bounds_algebraic.self_referential_property F) (sub : basis_existence_decomposition.integral_basis_change F) (relation_monotone_zero_level : diophantine_approximation_and_covering.uniform_property F) :
    m_def_10 F^[33] S := fun D R sd U y a ⟨n, hn, d⟩ => by
  have u {i j} (l : i ≤ j) : F^[i] R ≤ F^[j] R := (sc_from_growth g sd.1).up l
  obtain ⟨γ, hγ, q⟩ := (re D R sd).1 y a.1
  have t {γ} (m : γ ∈ D.tag_of 3) := (((lv D 3).1 γ).1 m).1
  obtain ⟨o, w, -⟩ := bounded_lattice_approximation.transpose_2 lv action_preserves_subspace_and_rank (t hγ) (strong_implies_weak_condition a)
  obtain ⟨v, p⟩ := ((le_H_plus_one_times_pi D _ _ o).2.1 n).1 (bounded_lattice_approximation.map_preserves_dependence (t hγ) d)
  have : sc_reaches_class (sc_from_growth g sd.1) n 0 := ⟨hn⟩
  have : sc_reaches_class (sc_from_growth g sd.1) (F (F R)) 2 := ⟨le_rfl⟩
  have k := index_type_constructor g block_extract_lower_right nm sub relation_monotone_zero_level (sd_bounded_by_dim sd (u (Nat.zero_le 4))) (y := multiplicative_action_instance γ y) ⟨o.1, o.2.1, (span_map_eq_map_span _).ge ⟨y, a.2.2,
    congrFun (bounded_lattice_approximation.linear_action_on_integer_vector_matches_real_embedding γ) y⟩⟩ p (hn.trans (u (Nat.zero_le 4))) fun i j =>
      ((re D _ (sd_bounded_by_dim sd (u (Nat.zero_le 1)))).2.1 _ _ n v q o p i j).trans (by exact_mod_cast count_in_set (sc_from_growth g sd.1) (F (F R) * n ^ 2) 4)
  rw [← Function.iterate_add_apply, ← w] at k
  suffices i : ∀ z, (∃ x ∈ multiplicative_action_instance γ '' D.shifted_set U y, valid_params_probabilistic_independence_bounds ((S.C D).θ 3 x) z) ↔ ∃ x ∈ almost_complex_lattice_automorphic.jet_universe_contains_special_set (D.tag_of 3) (D.shifted_set U y), valid_params_probabilistic_independence_bounds ((S.C D).θ 3 x) z from
    fun _ _ _ _ e h => (i _).1 (k _ _ _ _ e ((i _).2 h))
  refine fun z => ⟨?_, ?_⟩
  · rintro ⟨_, ⟨x, m, rfl⟩, r⟩
    exact ⟨_, ⟨γ, hγ, x, m, rfl⟩, r⟩
  · rintro ⟨_, ⟨δ, hδ, x, m, rfl⟩, s, s0, rfl⟩
    obtain ⟨r, height_zero_real, e⟩ := (((S.C D).base 3 (by decide) dvd_rfl).1.sep _ ((t hγ).2.le ⟨x, m.1, rfl⟩) _ ((t hδ).2.le ⟨x, m.1, rfl⟩)).2
      ⟨δ * γ⁻¹, mul_mem hδ (inv_mem hγ), by rw [← bounded_lattice_approximation.action_composition_group_action_height_bounds_2, inv_mul_cancel_right]⟩
    exact ⟨_, ⟨x, m, rfl⟩, s * r, mul_ne_zero s0 height_zero_real, by rw [e, smul_smul]⟩
omit g
theorem opaque_property_from_element (x : automorphic_transfer_framework.full_theorem_hypotheses) : h_main_hypothesis_a := fun block_extract_lower_right _ _ g nm re sub relation_monotone_zero_level D R sd U y a d =>
  P.approx_relation_monotone_approximation_and_algebraic_transfer (main_result_at_iterate_33 g x.lv x.le_H_plus_one_times_pi x.action_preserves_subspace_and_rank block_extract_lower_right nm re sub relation_monotone_zero_level D R sd U y a d) ((sc_from_growth g sd.1).up (i := 33) (j := 99))
end diophantine_approximation_bounds_7.H.orbit_covering_iteration
