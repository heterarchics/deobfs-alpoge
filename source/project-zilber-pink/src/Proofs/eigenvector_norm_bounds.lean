import Proofs.commutator_height_bound
import Proofs.rational_approximation_embedding

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.diophantine_approximation_and_covering.matrix_action_eigenvalue_bounds
open almost_complex_lattice_automorphic Matrix Complex Filter Topology Metric almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.Z.ultraproduct_germs_and_hyperfilter
open almost_complex_lattice_automorphic.N (is_good_transform is_fixed_point_condition)
open matrix_entrywise_analytic_complex_structure_analytic_matrices (uniformly_expressible_family inner_product_of_Z_up)
variable {D : data_bundle_almost_complex_lattice_automorphic} (cn : matrix_entrywise_analytic_complex_structure_analytic_matrices.image_density_property) (a : D.cone_data_approximation_admissibility)

theorem is_rat_of {T : sq_matrix D.n ℝ} {ε : ℝ} (ε0 : 0 ≤ ε) (matrix_right_inverse : ∀ j, T *ᵥ (fun i => (a.N j i : ℝ)) = ε • fun i => (a.N j i : ℝ)) : ∃ B : ℝ,
    ∀ x ∈ a.K, ∀ t : Fin a.m → ℝ, (∀ j, 0 ≤ t j) → ∀ y, D.structure_morphism_data (a.cone_vector fun j => I * t j) x y → ‖T *ᵥ y‖ ≤ B + ε * ‖y‖ := by
  obtain ⟨B, hB⟩ := a.extract_witness_from_existential_bounded_field_degree_framework
  obtain ⟨U, hU⟩ : ∃ U : vec_2 D.n ℝ →L[ℝ] vec_2 D.n ℝ, ∀ v, U v = T *ᵥ v := ⟨LinearMap.toContinuousLinearMap T.mulVecLin, fun _ => rfl⟩
  refine ⟨‖U‖ * B + ε * B, fun x hx t t0 y ht => ?_⟩
  have b := hB t t0 x hx y ht
  have matrix_left_inverse : U (∑ j, (t j / 2) • fun i => (a.N j i : ℝ)) = ε • ∑ j, (t j / 2) • fun i => (a.N j i : ℝ) := by
    rw [map_sum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul, hU, matrix_right_inverse, smul_comm]
  generalize (∑ j, (t j / 2) • fun i => (a.N j i : ℝ)) = S at b matrix_left_inverse
  have e1 : T *ᵥ y = U (y + S) - ε • S := by rw [map_add, matrix_left_inverse, add_sub_cancel_right, hU]
  have e2 := norm_sub_le (y + S) y
  rw [add_sub_cancel_left] at e2
  have bounded_height_and_index_main_implication := norm_sub_le (U (y + S)) (ε • S)
  rw [norm_smul, Real.norm_of_nonneg ε0] at bounded_height_and_index_main_implication
  rw [e1]
  linarith [U.le_opNorm_of_le b, mul_le_mul_of_nonneg_left (e2.trans (add_le_add b le_rfl)) ε0]
theorem top {π : Fin 5 → sq_matrix D.n ℚ} (p1 : ∀ j, π 4 *ᵥ cast_vec_int_to_rat (a.N j) = cast_vec_int_to_rat (a.N j)) (two_pow_le_ack_three : ∀ i j, π i * π j = if i = j then π i else 0) (s : ℚ) (j) :
    map_to_real_x (∑ i : Fin 5, s ^ (2 - (i.val : ℤ)) • π i) *ᵥ (fun i => (a.N j i : ℝ)) = ((s : ℝ) * s)⁻¹ • fun i => (a.N j i : ℝ) := by
  have k : (∑ i : Fin 5, s ^ (2 - (i.val : ℤ)) • π i) * π 4 = (s * s)⁻¹ • π 4 := by
    rw [Finset.sum_mul, Finset.sum_eq_single 4 (fun b _ hb => by rw [smul_mul_assoc, two_pow_le_ack_three, if_neg hb, smul_zero])
      (fun h => absurd (Finset.mem_univ _) h), smul_mul_assoc, two_pow_le_ack_three, if_pos rfl,
      show (2 - ((4 : Fin 5).val : ℤ)) = -2 from rfl, _root_.zpow_neg, _root_.zpow_two]
  rw [show (fun i => (a.N j i : ℝ)) = int_to_rat_coe (cast_vec_int_to_rat (a.N j)) from funext fun i => (Rat.cast_intCast _).symm, coe_matrix_vecMul_commute, ← p1 j, mulVec_mulVec, k,
    smul_mulVec]
  exact funext fun i => by simp [int_to_rat_coe]

theorem coprimality_of_Z_up (ν : Fin a.m → ℚ) {α : sq_matrix D.n ℚ} (e : α = 1 + ad D.L ℚ (∑ j, ν j • fun i => (a.N j i : ℚ)) +
    (2 : ℚ)⁻¹ • ad D.L ℚ (∑ j, ν j • fun i => (a.N j i : ℚ)) ^ 2) :
    D.matroid_isomorphism D α ∧ ∀ z x y, D.structure_morphism_data (a.cone_vector z) x y → D.structure_morphism_data (a.cone_vector fun j => z j + ν j) x (map_to_real_x α *ᵥ y) := by
  have val_in_ring_of_int : ∀ x : vec_2 D.n ℚ, (Rat.castHom ℂ).mapMatrix (ad D.L ℚ x) = ad D.L ℂ fun i => x i := fun x => by
    ext i j; simp [ad, Matrix.sum_apply]
  have e1 : (Rat.castHom ℂ).mapMatrix α = D.e2 (a.cone_vector fun j => ν j) := by
    rw [e, map_add, map_add, map_one, data_bundle_almost_complex_lattice_automorphic.e2, show (a.cone_vector fun j => ν j) = fun i => (((∑ j, ν j • fun i => (a.N j i : ℚ)) i : ℚ) : ℂ) from
      funext fun i => by simp [data_bundle_almost_complex_lattice_automorphic.cone_data_approximation_admissibility.cone_vector, Finset.sum_apply], ← val_in_ring_of_int, ← map_pow]
    congr 1
    ext i j; simp
  have e2 : (map_to_real_x α).map ofReal = D.e2 (a.cone_vector fun j => ν j) := .trans (Matrix.ext fun i j => ofReal_ratCast _) e1
  have property_N := matrix_entrywise_analytic_complex_structure_analytic_matrices.Y.e2_is_unit eventual_algebraicity_holds a fun j => ν j
  have extended_sum_with_sigma : ∀ y ∈ D.X, map_to_real_x α *ᵥ y ∈ D.X := fun y hy => by
    obtain ⟨y', h⟩ := a.pos (fun j => ν j) (fun j => by simp) y hy
    exact matrix_entrywise_analytic_complex_structure_analytic_matrices.Y.real_inverse_unique (g := map_to_real_x α) (by rw [e2]; exact h) ▸ h.1
  refine ⟨⟨(rank_of_isUnit α ((isUnit_iff_isUnit_det α).2 (Ne.isUnit fun z => property_N.1.ne_zero ?_))).trans (Fintype.card_fin _), rfl,
    fun x => Matrix.map_injective (Rat.castHom ℂ).injective ?_, extended_sum_with_sigma⟩, fun z x y h => ⟨extended_sum_with_sigma y h.1, ?_⟩⟩
  · rw [← e1, ← RingHom.map_det, z, map_zero]
  · show (Rat.castHom ℂ).mapMatrix _ = (Rat.castHom ℂ).mapMatrix _
    rw [map_mul, map_mul, val_in_ring_of_int, val_in_ring_of_int, e1, property_N.2, ← e1]
    exact congrArg (ad D.L ℂ · * _) (funext fun i => ((Rat.castHom ℂ).map_mulVec α x i).symm)
  have c : D.e2 (a.cone_vector fun j => ν j) * D.embed_right_real y = D.embed_right_real (map_to_real_x α *ᵥ y) * D.e2 (a.cone_vector fun j => ν j) := by
    rw [data_bundle_almost_complex_lattice_automorphic.embed_right_real, data_bundle_almost_complex_lattice_automorphic.embed_right_real, ← matrix_entrywise_analytic_complex_structure_analytic_matrices.Y.map_ofReal_mul_vec_commutes, e2]; exact property_N.2 _
  rw [show (fun j => z j + ν j) = (fun j => (ν j : ℂ)) + z from add_comm z _, (eventual_algebraicity_holds D).2.1, ← matrix_entrywise_analytic_complex_structure_analytic_matrices.Y.map_ofReal_mul_vec_commutes, e2, ← mulVec_mulVec,
    ← mulVec_sub, mulVec_mulVec, show D.filter_add_step (map_to_real_x α *ᵥ y) * D.e2 (a.cone_vector fun j => ν j) = D.e2 (a.cone_vector fun j => ν j) * D.filter_add_step y by
      rw [data_bundle_almost_complex_lattice_automorphic.filter_add_step, data_bundle_almost_complex_lattice_automorphic.filter_add_step, neg_mul, mul_neg, smul_mul_assoc, mul_smul_comm, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, sq, sq,
        ← mul_assoc, c, mul_assoc, mul_assoc, c], ← mulVec_mulVec, h.2]

include cn
theorem coordinate_growth_bound : ∃ K : ℝ, 1 ≤ K ∧ ∀ x ∈ D.X, ∀ t : Fin a.m → ℝ, (∀ j, 0 ≤ t j) → ∀ y, D.structure_morphism_data (a.cone_vector fun j => I * t j) x y →
    ∀ h, uniformly_expressible_family D h → (∀ j, ∃ i, 1 ≤ |(h *ᵥ fun i => (a.N j i : ℝ)) i|) → ∀ j, t j ≤ K * (1 + ‖h *ᵥ y‖) := by
  obtain ⟨C, c', h1, h2⟩ := (cn D).2.2.2.2
  obtain ⟨E, mu_prime_at_base, hE⟩ := norm_bound_for_cubic_nilpotent (D := D)
  have tuple_x : ∀ y ∈ D.X, ‖D.co D.y₀ y‖ ≤ C := fun y hy => (h1 y hy).2.2.2.2
  have C0 : 0 ≤ C := (norm_nonneg _).trans (tuple_x _ matrix_entrywise_analytic_complex_structure_analytic_matrices.P.zero_mem_V)
  have K0 : 0 ≤ D.n * C * (E * C) := by positivity
  refine ⟨1 + D.n * C * (E * C), le_add_of_nonneg_right K0, fun x hx t t0 y ht h basis_matrices hi j => ?_⟩
  rcases (t0 j).eq_or_lt with z | z
  · rw [← z]; positivity
  obtain ⟨g, g', submonoid_element_is_nonsingular, ra', e, hg⟩ := exists_inverse_pair_acting_on_y0 ht.1
  have e' := mul_eq_one_comm.1 e
  have h3 : ad D.L ℝ (g' *ᵥ fun i => (a.N j i : ℝ)) ^ 3 = 0 := by
    rw [parabolic_automorphism_structure.ad_linear_expansion ra'.1.2 e']
    exact existence_of_gamma_and_u_for_zeta3 e (by rw [matrix_entrywise_analytic_complex_structure_analytic_matrices.Y.ad_int_cast_ring_hom_map, ← map_pow, pow_three', (a.mapped_G_satisfies_condition j j j).2, map_zero])
  have norm_bound_4 : ad D.L ℂ (unit_conjugate (g' *ᵥ fun i => (a.N j i : ℝ))) ^ 3 = 0 := by
    rw [ad_complex_lifts_real]; exact (map_pow ofRealHom.mapMatrix _ 3).symm.trans (by rw [h3, map_zero])
  have b := (hE _ h3).trans (mul_le_mul_of_nonneg_left
    (seminorm_growth_bound tuple_x norm_bound_4 z (p_adic_norm_bound a t0 hx submonoid_element_is_nonsingular ra' e' (by rw [hg]; exact ht) j)) mu_prime_at_base.le)
  obtain ⟨i, hi⟩ := hi j
  have r := fun i j => (h2 _ (positive_component_mul basis_matrices submonoid_element_is_nonsingular) i j).1
  rw [← mulVec_mulVec, hg] at r
  have k := matrix_vector_entry_bound r (g' *ᵥ fun i => (a.N j i : ℝ)) i
  rw [mulVec_mulVec, mul_assoc _ g, e, mul_one] at k
  have matrix_left_inverse := (hi.trans k).trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left b (by positivity)) D.n.cast_nonneg)
  rw [show D.n * (C * (1 + ‖h *ᵥ y‖) * (E * (C / t j))) = D.n * C * (E * C) * (1 + ‖h *ᵥ y‖) / t j by ring, one_le_div₀ z] at matrix_left_inverse
  linarith [norm_nonneg (h *ᵥ y)]

theorem transpose_2 {c : ℝ} (h : ∀ x ∈ a.K, ∀ z : Fin a.m → ℂ, (∀ j, -1 ≤ c * (z j).im) → ∃ y, D.structure_morphism_data (a.cone_vector z) x y) (t : ℝ) : ∀ᶠ u : ℝ in atTop,
    ∀ x ∈ a.K, ∀ z : Fin a.m → ℂ, (∀ j, -1 ≤ c * (z j).im) → ‖z‖ ≤ t → ∀ y, D.structure_morphism_data (a.cone_vector z) x y →
      ‖y‖ ≤ u ∧ ‖D.twisted_determinant (D.e2 (a.cone_vector z)) x‖ ≤ u ∧ 1 ≤ u * ‖D.twisted_determinant (D.e2 (a.cone_vector z)) x‖ := by
  obtain ⟨C, c', h1, -⟩ := (cn D).2.2.2.2
  have C0 : 0 ≤ C := (norm_nonneg _).trans (h1 _ matrix_entrywise_analytic_complex_structure_analytic_matrices.P.zero_mem_V).2.2.2.2
  have cast_vec_int_to_rat : Continuous fun z => D.e2 (a.cone_vector z) := matrix_entrywise_analytic_complex_structure_analytic_matrices.P.e2_continuity.comp (by unfold data_bundle_almost_complex_lattice_automorphic.cone_data_approximation_admissibility.cone_vector; fun_prop)
  have Q : IsCompact (a.K ×ˢ (closedBall 0 t ∩ ⋂ j, {z : Fin a.m → ℂ | -1 ≤ c * (z j).im})) := a.annihilator_is_zero.1.prod
    ((isCompact_closedBall 0 t).inter_right (isClosed_iInter fun j => isClosed_le continuous_const (by fun_prop)))
  have hQ : ∀ p ∈ a.K ×ˢ (closedBall 0 t ∩ ⋂ j, {z : Fin a.m → ℂ | -1 ≤ c * (z j).im}), p.1 ∈ D.X ∧ ∃ y, D.structure_morphism_data (a.cone_vector p.2) p.1 y :=
    fun p m => ⟨a.annihilator_is_zero.2 m.1, h _ m.1 _ (Set.mem_iInter.1 m.2.2)⟩
  have matrix_conjugate : ∀ G : vec_2 D.n ℂ × (Fin a.m → ℂ) → sq_matrix D.n ℂ, Continuous G →
      ContinuousOn (fun p : vec_2 D.n ℝ × _ => ‖D.twisted_determinant (G (D.co D.y₀ p.1, p.2)) p.1‖) _ := fun G g =>
    ((((continuous_const.matrix_mul g).matrix_mul (matrix_entrywise_analytic_complex_structure_analytic_matrices.P.e2_continuity.comp continuous_fst)).matrix_mul continuous_const).add
      continuous_const).matrix_det.norm.comp_continuousOn
        ((((arc_relation_property_instance D).1 _ matrix_entrywise_analytic_complex_structure_analytic_matrices.P.zero_mem_V).1.comp continuousOn_fst fun p m => (hQ p m).1).prodMk continuousOn_snd)
  have c1 := matrix_conjugate (fun p => D.e2 (a.cone_vector p.2)) (cast_vec_int_to_rat.comp continuous_snd)
  have c2 := matrix_conjugate (fun p => D.e2 (-star p.1) * (D.e2 (a.cone_vector (-p.2))).map star * D.e2 (a.cone_vector p.2))
    (((matrix_entrywise_analytic_complex_structure_analytic_matrices.P.e2_continuity.comp continuous_fst.star.neg).matrix_mul ((cast_vec_int_to_rat.comp continuous_snd.neg).matrix_map continuous_star)).matrix_mul
      (cast_vec_int_to_rat.comp continuous_snd))
  have k : ∀ x ∈ D.X, ∀ z y, D.structure_morphism_data (a.cone_vector z) x y → 0 < ‖D.twisted_determinant (D.e2 (a.cone_vector z)) x‖ ∧ inner_product_of_Z_up D y * ‖D.twisted_determinant (D.e2 (a.cone_vector z)) x‖ ^ 2 =
      ‖D.twisted_determinant (D.e2 (-star (D.co D.y₀ x)) * (D.e2 (a.cone_vector (-z))).map star * D.e2 (a.cone_vector z)) x‖ := fun x hx z y q => by
    obtain ⟨u, -, v⟩ := (cn D).1 _ (matrix_entrywise_analytic_complex_structure_analytic_matrices.Y.e2_is_unit eventual_algebraicity_holds a z) x hx y q
    have i : (D.e2 (a.cone_vector (-z))).map star * (D.e2 (a.cone_vector z)).map star = 1 := (Matrix.map_mul (f := starRingEnd ℂ)).symm.trans (by
      rw [← (eventual_algebraicity_holds D).2.1 a (-z) z, neg_add_cancel, show a.cone_vector 0 = 0 by simp [data_bundle_almost_complex_lattice_automorphic.cone_data_approximation_admissibility.cone_vector], matrix_entrywise_analytic_complex_structure_analytic_matrices.Y.e2_at_zero_is_one]
      exact Matrix.map_one _ (map_zero _) (map_one _))
    rw [inv_eq_left_inv i] at v
    exact ⟨norm_pos_iff.2 u, v⟩
  obtain ⟨U, hU⟩ := Q.bddAbove_image (((continuousOn_const (c := C)).mul (c1.pow 2)).div c2 (fun p m => (hQ p m).2.elim fun y q =>
    ((mul_pos (h1 y q.1).1 (pow_pos (k _ (hQ p m).1 _ _ q).1 2)).trans_eq (k _ (hQ p m).1 _ _ q).2).ne') |>.add c1 |>.add
      (c1.inv₀ fun p m => (hQ p m).2.elim fun y q => (k _ (hQ p m).1 _ _ q).1.ne'))
  filter_upwards [eventually_ge_atTop U] with u l x hx z integer_matrix_one total_scale y q
  have b : C * _ ^ 2 / _ + _ + _⁻¹ ≤ u := (hU ⟨(x, z), ⟨hx, mem_closedBall_zero_iff.2 total_scale, Set.mem_iInter.2 integer_matrix_one⟩, rfl⟩).trans l
  obtain ⟨matrix_right_inverse, matrix_left_inverse⟩ := k x (a.annihilator_is_zero.2 hx) z y q
  obtain ⟨g1, -, g2, -⟩ := h1 y q.1
  beta_reduce at b
  rw [← matrix_left_inverse, mul_div_mul_right _ _ (pow_pos matrix_right_inverse 2).ne'] at b
  have := (le_div_iff₀ g1).2 g2
  have i := inv_pos.2 matrix_right_inverse
  exact ⟨by linarith, by linarith [norm_nonneg y], (div_le_iff₀ matrix_right_inverse).1 (by rw [one_div]; linarith [norm_nonneg y])⟩

end fast_growing_bounds_algebraic.diophantine_approximation_and_covering.matrix_action_eigenvalue_bounds
