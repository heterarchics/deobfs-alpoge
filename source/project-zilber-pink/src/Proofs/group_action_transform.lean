import Proofs.inverse_branch_analyticity
import Proofs.rational_span_characterization
import Proofs.approximation_covering

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices.Y
open Matrix Complex Filter Topology Metric
open almost_complex_lattice_automorphic.N (is_good_transform is_fixed_point_condition structural_axioms)
open almost_complex_lattice_automorphic.N.matrix_regularity_and_sqrt (unit_product)
open almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices.P (zero_mem_V gamma_decomposition_galois_analytic_approximation)
open almost_complex_lattice_automorphic.L (gl_int_to_matrix_R gl_int_to_matrix_R_inv gl_int_to_matrix_R_mul ad_conjugation_by_int)
variable {D : data_bundle_almost_complex_lattice_automorphic} {γ : gl_int D.n}

theorem witt_matrix_action_mul (γ δ : gl_int D.n) (x : vec_2 D.n ℝ) : multiplicative_action_instance γ (multiplicative_action_instance δ x) = multiplicative_action_instance (γ * δ) x :=
  (mulVec_mulVec _ _ _).trans (congrArg (· *ᵥ x) (gl_int_to_matrix_R_mul γ δ).symm)
theorem action_identity_analytic_inverse_branch (x : vec_2 D.n ℝ) : multiplicative_action_instance 1 x = x := (congrArg (· *ᵥ x) L.gl_int_to_matrix_R_one).trans (one_mulVec x)
theorem action_preserves_set_analytic_inverse_branch (h : preserves_structure D.L D.y₀ γ) {x : vec_2 D.n ℝ} (hx : x ∈ D.X) : multiplicative_action_instance γ x ∈ D.X := h.2.subset ⟨x, hx, rfl⟩
theorem quadratic_form_action_equivariance (h : preserves_structure D.L D.y₀ γ) (Z : vec_2 D.n ℂ) : D.e2 (integer_cast_bound_at_level D γ *ᵥ Z) * integer_cast_bound_at_level D γ = integer_cast_bound_at_level D γ * D.e2 Z := by
  have e : ad D.L ℂ (integer_cast_bound_at_level D γ *ᵥ Z) * integer_cast_bound_at_level D γ = integer_cast_bound_at_level D γ * ad D.L ℂ Z := ((gamma_decomposition_galois_analytic_approximation h).1.2 Z).symm
  rw [data_bundle_almost_complex_lattice_automorphic.e2, data_bundle_almost_complex_lattice_automorphic.e2, add_mul, add_mul, mul_add, mul_add, smul_mul_assoc, mul_smul_comm, sq, sq, mul_assoc, e, ← mul_assoc,
    e, one_mul, mul_one, mul_assoc]
theorem mulvec_sum_distrib (R : Type) [CommRing R] (γ : gl_int D.n) {m : ℕ} (N : Fin m → vec_2 D.n ℤ) (z : Fin m → R) :
    (∑ j, z j • fun i => ((γ.1 *ᵥ N j) i : R)) = gl_int_to_matrix_R R γ *ᵥ ∑ j, z j • fun i => (N j i : R) := by
  rw [mulVec_sum]
  exact Finset.sum_congr rfl fun j _ => by
    rw [mulVec_smul]; congr 1; exact funext fun i => RingHom.map_mulVec (Int.castRingHom R) γ.1 (N j) i
theorem transformed_positivity_and_relation (property_N : structural_axioms) (h : preserves_structure D.L D.y₀ γ) (a : D.cone_data_approximation_admissibility) (z : Fin a.m → ℂ) {x y : vec_2 D.n ℝ} (hx : x ∈ D.X)
    (t : D.structure_morphism_data (a.cone_vector z) x y) : is_good_transform D (D.e2 (integer_cast_bound_at_level D γ *ᵥ a.cone_vector z)) ∧ D.structure_morphism_data (integer_cast_bound_at_level D γ *ᵥ a.cone_vector z) (multiplicative_action_instance γ x) (multiplicative_action_instance γ y) := by
  have a1 : is_good_transform D (D.e2 (integer_cast_bound_at_level D γ *ᵥ a.cone_vector z)) := by
    rw [← mul_nonsing_inv_cancel_right (integer_cast_bound_at_level D γ) (D.e2 _) (gamma_decomposition_galois_analytic_approximation h).1.1, quadratic_form_action_equivariance h]
    exact unit_product (unit_product (gamma_decomposition_galois_analytic_approximation h).1 (e2_is_unit property_N a z)) (N.matrix_regularity_and_sqrt.stability_inverse (gamma_decomposition_galois_analytic_approximation h).1 (mul_nonsing_inv _ (gamma_decomposition_galois_analytic_approximation h).1.1))
  exact ⟨a1, (hom_composition_action property_N hx (gamma_decomposition_galois_analytic_approximation h).1 ((gamma_decomposition_galois_analytic_approximation h).2.2 x hx) a1).2
    (quadratic_form_action_equivariance h _ ▸ (hom_composition_action property_N hx (e2_is_unit property_N a z) t (gamma_decomposition_galois_analytic_approximation h).1).1 ((gamma_decomposition_galois_analytic_approximation h).2.2 y t.1))⟩
theorem preimage_existence_under_transform (property_N : structural_axioms) (h : preserves_structure D.L D.y₀ γ) (a : D.cone_data_approximation_admissibility) {z : Fin a.m → ℂ} (hz : ∀ j, 0 ≤ (z j).im)
    {x y : vec_2 D.n ℝ} (hx : x ∈ D.X) (t : D.structure_morphism_data (integer_cast_bound_at_level D γ *ᵥ a.cone_vector z) (multiplicative_action_instance γ x) y) : ∃ y', D.structure_morphism_data (a.cone_vector z) x y' ∧ y = multiplicative_action_instance γ y' :=
  (a.pos z hz x hx).imp fun _ t' => ⟨t', (trace_via_single_entries property_N (action_preserves_set_analytic_inverse_branch h hx) (transformed_positivity_and_relation property_N h a z hx t').1 t).symm.trans
    (trace_via_single_entries property_N (action_preserves_set_analytic_inverse_branch h hx) (transformed_positivity_and_relation property_N h a z hx t').1 (transformed_positivity_and_relation property_N h a z hx t').2)⟩
def transformed_data_structure (property_N : structural_axioms) (h : preserves_structure D.L D.y₀ γ) (a : D.cone_data_approximation_admissibility) : D.cone_data_approximation_admissibility where
  m := a.m
  N j := γ.1 *ᵥ a.N j
  K := multiplicative_action_instance γ '' a.K
  annihilator_is_zero := ⟨a.annihilator_is_zero.1.image (continuous_const.matrix_mulVec continuous_id), Set.image_subset_iff.2 fun _ m => action_preserves_set_analytic_inverse_branch h (a.annihilator_is_zero.2 m)⟩
  ind := a.ind.map' γ.1.mulVecLin (LinearMap.ker_eq_bot.2 (mulVec_injective_of_isUnit γ.isUnit))
  mapped_G_satisfies_condition i j k := ⟨by rw [mulVec_mulVec, ← h.1, ← mulVec_mulVec, (a.mapped_G_satisfies_condition i j k).1, mulVec_zero], γ.isUnit.mul_right_cancel (by
    rw [mul_assoc, ← h.1, ← mul_assoc, mul_assoc _ _ γ.1, ← h.1, ← mul_assoc, ← h.1, mul_assoc γ.1, mul_assoc γ.1,
      (a.mapped_G_satisfies_condition i j k).2, mul_zero, zero_mul])⟩
  pos z hz x hx := by
    obtain ⟨x', m, rfl⟩ := h.2.superset hx
    obtain ⟨y, t⟩ := a.pos z hz x' m
    exact ⟨_, by rw [mulvec_sum_distrib]; exact (transformed_positivity_and_relation property_N h a z m t).2⟩
  extract_witness_from_existential_bounded_field_degree_framework := by
    obtain ⟨B, hB⟩ := a.extract_witness_from_existential_bounded_field_degree_framework
    refine ⟨‖LinearMap.toContinuousLinearMap (gl_int_to_matrix_R ℝ γ).mulVecLin‖ * B, ?_⟩
    rintro t ht _ ⟨x, hx, rfl⟩ y tr
    rw [mulvec_sum_distrib] at tr ⊢
    obtain ⟨y, t', rfl⟩ := preimage_existence_under_transform property_N h a (z := fun j => I * t j) (fun j => by simpa using ht j) (a.annihilator_is_zero.2 hx) tr
    exact (congrArg _ (mulVec_add _ _ _).symm).trans_le (((LinearMap.toContinuousLinearMap (gl_int_to_matrix_R ℝ γ).mulVecLin).le_opNorm
      _).trans (mul_le_mul_of_nonneg_left (hB t ht x hx y t') (norm_nonneg _)))
theorem transformed_identity_analytic_inverse_branch (property_N : structural_axioms) (h : preserves_structure D.L D.y₀ γ) (a : D.cone_data_approximation_admissibility) (z : Fin a.m → ℂ) :
    (transformed_data_structure property_N h a).cone_vector z = integer_cast_bound_at_level D γ *ᵥ a.cone_vector z := mulvec_sum_distrib ℂ γ a.N z
theorem transformed_property (property_N : structural_axioms) (cn : image_density_property) (h_algebra_closure_prop : algebra_closure_property) (h : preserves_structure D.L D.y₀ γ) (h' : preserves_structure D.L D.y₀ γ⁻¹) {a : D.cone_data_approximation_admissibility} {k f}
    (l : main_arithmetic_geometry_results a k f) : main_arithmetic_geometry_results (transformed_data_structure property_N h a) k (fiber_set_bounded_dependence_structure D γ⁻¹ k f) := by
  obtain ⟨ε, ε0, l⟩ := l
  obtain ⟨-, C, c, hC⟩ := (h_algebra_closure_prop D).2.1 (integer_cast_bound_at_level D γ⁻¹)
  obtain ⟨R, hR⟩ := (transformed_data_structure property_N h a).annihilator_is_zero.1.isBounded.exists_norm_le
  refine ⟨ε / ((|C| + 1) * (1 + |R|) ^ c) ^ k, by positivity, ?_⟩
  rintro _ ⟨x, hx, rfl⟩ z y hz t
  have b : ‖D.twisted_determinant (integer_cast_bound_at_level D γ⁻¹) (multiplicative_action_instance γ x)‖ ≤ (|C| + 1) * (1 + |R|) ^ c := (hC _ (action_preserves_set_analytic_inverse_branch h (a.annihilator_is_zero.2 hx))).trans (by
    gcongr
    exacts [(le_abs_self C).trans (le_add_of_nonneg_right zero_le_one), (hR _ ⟨x, hx, rfl⟩).trans (le_abs_self R)])
  have c1 := ((cn D).1 _ (e2_is_unit property_N _ z) _ (action_preserves_set_analytic_inverse_branch h (a.annihilator_is_zero.2 hx)) y t).2.1 (integer_cast_bound_at_level D γ⁻¹)
  have c2 := ((cn D).1 _ (gamma_decomposition_galois_analytic_approximation h').1 _ (action_preserves_set_analytic_inverse_branch h (a.annihilator_is_zero.2 hx)) _ ((gamma_decomposition_galois_analytic_approximation h').2.2 _ (action_preserves_set_analytic_inverse_branch h (a.annihilator_is_zero.2 hx)))).2.1
    (D.e2 (a.cone_vector z))
  have n0 := norm_pos_iff.2 ((cn D).1 _ (gamma_decomposition_galois_analytic_approximation h').1 _ t.1 _ ((gamma_decomposition_galois_analytic_approximation h').2.2 _ t.1)).1
  rw [transformed_identity_analytic_inverse_branch property_N h a z] at t c1 ⊢
  obtain ⟨y, t', rfl⟩ := preimage_existence_under_transform property_N h a hz (a.annihilator_is_zero.2 hx) t
  rw [← quadratic_form_action_equivariance h', mulVec_mulVec, show integer_cast_bound_at_level D γ⁻¹ * integer_cast_bound_at_level D γ = 1 from (gl_int_to_matrix_R_inv γ).2, one_mulVec, c2, witt_matrix_action_mul, inv_mul_cancel,
    action_identity_analytic_inverse_branch] at c1
  rw [fiber_set_bounded_dependence_structure, witt_matrix_action_mul, inv_mul_cancel, action_identity_analytic_inverse_branch, norm_div, norm_pow, le_div_iff₀ (pow_pos n0 k), mul_assoc, ← mul_pow,
    ← norm_mul, mul_comm (D.twisted_determinant _ _), ← c1, norm_mul, mul_pow ‖_‖, div_mul_eq_mul_div, div_le_iff₀ (by positivity), ← mul_assoc]
  exact mul_le_mul (l x hx z y hz t') (pow_le_pow_left₀ (norm_nonneg _) b k) (pow_nonneg (norm_nonneg _) k)
    (norm_nonneg _)

def finite_cover_property_analytic_inverse_branch : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) (M : ℕ) U y, 0 < M → D.compatible_tau_lie U y → ∃ 𝒞 : Set D.cone_data_approximation_admissibility, 𝒞.Finite ∧
  (∀ x ∈ D.shifted_set U y, ∃ γ ∈ D.tag_of M, ∃ a ∈ 𝒞, multiplicative_action_instance γ x ∈ a.set) ∧
  ∀ a ∈ 𝒞, a.K ⊆ D.shifted_set U y ∧ (∀ j, cast_vec_int_to_rat (a.N j) ∈ U) ∧ ∃ k f, 0 < k ∧ D.symplectic_change_of_basis M k f ∧ main_arithmetic_geometry_results a k f
theorem finite_cover_property_holds (red : self_referential_property) (property_N : structural_axioms) (lv : F.theta_abelian_variety_heights) (action_preserves_subspace_and_rank : F.axiom_equivariance) (twist_map : F.axiom_finite_level_set) (cn : image_density_property) (h_algebra_closure_prop : algebra_closure_property) (bp : existence_of_spanning_family_with_growth_bound) : finite_cover_property_analytic_inverse_branch := by
  intro D M U y M0 h
  obtain ⟨c, PP, c0, red⟩ := red D
  have ia := fun γ : D.tag_of 3 => (((lv D 3).1 γ.1).1 γ.2).1
  have ib := fun γ (g : γ ∈ D.tag_of 3) => (((lv D 3).1 γ⁻¹).1 (inv_mem g)).1
  have q : ∀ γ : gl_int D.n, (map_to_real_x (int_vec_to_rat γ)).mulVec = multiplicative_action_instance γ := fun γ => by
    rw [show map_to_real_x (int_vec_to_rat γ) = gl_int_to_matrix_R ℝ γ by ext; simp [map_to_real_x, int_vec_to_rat]]; rfl
  have iterated_power_tower_bounded_height_finiteness := fun γ : D.tag_of 3 => action_preserves_subspace_and_rank D D _ U y ((lv D 3).2 _ (ia γ)) h
  choose 𝒞 f1 f2 l_fixes_vector_c using fun p : gl_int D.n × D.tag_of 3 => bp D M p.1 c _ _ M0 c0 (iterated_power_tower_bounded_height_finiteness p.2).1
  have : NeZero M := ⟨M0.ne'⟩
  obtain ⟨T, T1, iterated_tower_bounds, irreducible_triple_structure⟩ := Set.Finite.exists_subset_finite_image_eq
    (s := {p : gl_int D.n × D.tag_of 3 | p.1 ∈ PP ∧ (multiplicative_action_instance p.2.1 '' D.shifted_set U y ∩ {x | D.approximable_by_witness p.1 c x}).Nonempty})
    (f := fun p => (p.1, multiplicative_action_instance p.2.1 '' D.shifted_set U y, gl_int_to_matrix_R (ZMod M) p.2.1)) ((PP.finite_toSet.prod ((PP.finite_toSet.biUnion
      fun P _ => twist_map D P c U y c0 h).prod Set.finite_univ)).subset (Set.image_subset_iff.2 fun p m =>
        ⟨m.1, Set.mem_biUnion m.1 ⟨⟨_, ia p.2, rfl⟩, m.2⟩, trivial⟩)) subset_rfl
  refine ⟨⋃ p ∈ T, transformed_data_structure property_N (ib _ p.2.2) '' 𝒞 p, iterated_tower_bounds.biUnion fun p _ => (f1 p).image _, fun x hx => ?_, fun a m => ?_⟩
  · obtain ⟨γ, g, P, hP, r⟩ := red x hx.1
    obtain ⟨p, hp, e⟩ := irreducible_triple_structure.ge ⟨(P, ⟨γ, g⟩), ⟨hP, _, ⟨x, hx, rfl⟩, r⟩, rfl⟩
    obtain ⟨rfl, e1, e2⟩ : p.1 = P ∧ multiplicative_action_instance p.2.1 '' D.shifted_set U y = multiplicative_action_instance γ '' D.shifted_set U y ∧ gl_int_to_matrix_R (ZMod M) p.2.1 = gl_int_to_matrix_R (ZMod M) γ := by
      simpa only [Prod.mk.injEq] using e
    obtain ⟨a, ha, t, t0, x', m, tr⟩ := f2 p (multiplicative_action_instance γ x) (by rw [← (iterated_power_tower_bounded_height_finiteness p.2).2.1, q, e1]; exact ⟨x, hx, rfl⟩) r
    refine ⟨p.2.1⁻¹ * γ, ((lv D M).1 _).2 ⟨ia ⟨_, mul_mem (inv_mem p.2.2) g⟩, fun i j =>
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 ?_⟩, _,
      Set.mem_biUnion hp ⟨a, ha, rfl⟩, t, t0, _, ⟨x', m, rfl⟩, ?_⟩
    · have := gl_int_to_matrix_R_mul (R := ZMod M) p.2.1⁻¹ γ
      rw [← e2, (gl_int_to_matrix_R_inv _).2, ← L.gl_int_to_matrix_R_one] at this
      rw [Matrix.sub_apply, Int.cast_sub]; exact sub_eq_zero.2 (congrFun (congrFun this i) j)
    · rw [← witt_matrix_action_mul]
      exact (congrArg (D.structure_morphism_data · _ _) (transformed_identity_analytic_inverse_branch property_N (ib _ p.2.2) a _)).mpr (transformed_positivity_and_relation property_N (ib _ p.2.2) a _ (a.annihilator_is_zero.2 m) tr).2
  · obtain ⟨p, -, a, ha, rfl⟩ := Set.mem_iUnion₂.1 m
    obtain ⟨bound_iterated, k_leq_R_bound, k, f, kappa_injective, hf, l⟩ := l_fixes_vector_c p a ha
    refine ⟨?_, fun j => ?_, k, _, kappa_injective, ((h_algebra_closure_prop D).2.2 _ k f (ib _ (inv_mem p.2.2))).2.1 M hf,
      transformed_property property_N cn h_algebra_closure_prop _ (ib _ (inv_mem p.2.2)) l⟩
    · rintro _ ⟨x, hx, rfl⟩
      obtain ⟨x', hx', rfl⟩ := (iterated_power_tower_bounded_height_finiteness p.2).2.1.ge (bound_iterated hx)
      rwa [q, witt_matrix_action_mul, inv_mul_cancel, action_identity_analytic_inverse_branch]
    · obtain ⟨x, hx, e⟩ := k_leq_R_bound j
      have : cast_vec_int_to_rat ((transformed_data_structure property_N (ib _ p.2.2) a).N j) = gl_int_to_matrix_R ℚ p.2.1⁻¹ *ᵥ cast_vec_int_to_rat (a.N j) :=
        funext fun i => RingHom.map_mulVec (Int.castRingHom ℚ) _ (a.N j) i
      rwa [this, ← e, show (int_vec_to_rat p.2.1).mulVecLin x = gl_int_to_matrix_R ℚ p.2.1 *ᵥ x from rfl, mulVec_mulVec, (gl_int_to_matrix_R_inv _).2, one_mulVec]
theorem finite_cover_implies_main (h : finite_cover_property_analytic_inverse_branch) : graded_finite_generation.covering_condition_graded_module_integrality := fun D M M0 _ => by
  obtain ⟨𝒞, a, b, c⟩ := h D M ⊤ D.y₀ M0 ⟨zero_mem_V, fun _ _ _ _ => trivial, fun _ _ => L.mem_real_span_top⟩
  exact ⟨𝒞, a, fun y hy => b y ⟨hy, L.mem_real_span_top⟩, fun x hx => (c x hx).2.2⟩

end almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices.Y
