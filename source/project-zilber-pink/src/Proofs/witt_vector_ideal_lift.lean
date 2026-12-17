import Proofs.weight_gap_divisibility
import Proofs.padic_prop_statement
import Proofs.adic_completeness_fixed_point

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.pade_approximation_main.matrix_determinant_diophantine_approximation
open Matrix filtration_structure_module_map_teichmuller_2 filtration_structure_module_map_teichmuller_2.filtration_structure_filtration_weight_decomposition
open almost_complex_lattice_automorphic.weight_decomposition_data (padic_data_structure lift_condition_for_members lift_ideal_map flat_mul_right lift_ring_homomorphism_compat span_t_le_R_one prime_span_self_condition derivative_transition_matrix frame_structure_pade_approximation_main eq_zero_of_mem_all_powers)
open frobenius_lift_framework (graded_structure)
open Ideal (span mem_span_singleton mem_span_singleton_self)
variable {n l m m' p N k : ℕ} {H : graded_structure n l} {μ : Fin l → ℤ} {Λ Λ' : algebraic_group_decomposition.lie_algebra_basis_structure l} {R R' A B W : Type} [CommRing R] [CommRing R']
  [CommRing A] [CommRing B] [CommRing W] {a : matrix_inverse_data n m R} {b : matrix_inverse_data n m' R'} {x x' : R →+* A} {φ : A →+* A} {g g' G G' Y Γ : sq_matrix n A}
  {Z Z' : vec_2 n A}
open MvPowerSeries

variable (p m A) in
abbrev iterated_bound_prop : Ideal (diophantine_approximation_data_diophantine_homogeneous_fraction_bounds m A) := span (insert (p : diophantine_approximation_data_diophantine_homogeneous_fraction_bounds m A) (Set.range X))
theorem p_in_ideal_witt_vector_factorization : (p : diophantine_approximation_data_diophantine_homogeneous_fraction_bounds m A) ∈ iterated_bound_prop m p A := Ideal.subset_span (.inl rfl)
theorem Xi_in_ideal (i) : X i ∈ iterated_bound_prop m p A := Ideal.subset_span (.inr ⟨i, rfl⟩)
theorem ring_hom_maps_ideal_into (f : diophantine_approximation_data_diophantine_homogeneous_fraction_bounds m A →+* B) {I : Ideal B} (h : (p : B) ∈ I) (h' : ∀ i, f (X i) ∈ I) {u} (e : u ∈ iterated_bound_prop m p A) : f u ∈ I :=
  (Ideal.span_le.2 (Set.insert_subset (show f p ∈ I by rwa [map_natCast]) (Set.range_subset_iff.2 h')) : _ ≤ I.comap f) e
theorem three_term_max_bound (ok : a.base_change_data p H μ Λ) (P : p_adic_complete_regular p A) (c : IsAdicComplete (iterated_bound_prop m p A) (diophantine_approximation_data_diophantine_homogeneous_fraction_bounds m A)) (x : R →+* A) : ∃ θ : R →+* diophantine_approximation_data_diophantine_homogeneous_fraction_bounds m A,
    cell_lifting_data (iterated_bound_prop m p A) (C.comp x) θ ∧ constantCoeff.comp θ = x ∧ ∀ i, θ (a.t i) = C (x (a.t i)) + X i := by
  have := P.2
  obtain ⟨θ, ⟨h, t⟩, -⟩ := ok.etale_and_subring _ _ c p_in_ideal_witt_vector_factorization (C.comp x) (fun i => C (x (a.t i)) + X i) fun i => by simpa using Xi_in_ideal i
  exact ⟨θ, h, frame_structure_pade_approximation_main.ext ok.etale_and_subring (mem_span_singleton_self (p : A)) (fun f => by
    simpa using ring_hom_maps_ideal_into constantCoeff (mem_span_singleton_self (p : A)) (by simp) (h f)) fun i => by simp [t], t⟩

theorem holds_cone_pullback_descent (leaf_2 : loc_global_hypotheses) (embed_to_r_vector : power_series_ring_properties) (eval_theta : p_adic_implicit_function_existence) (frobenius_lift_existence_and_uniqueness : lie_algebra_approximation_condition) : padic_prop_statement := fun s => by
  obtain ⟨c1, c0, K⟩ := main_structure_holds s.hH.1
  obtain ⟨c2, -, eval_theta⟩ := eval_theta _ _ s.H s.hH.1
  obtain ⟨abs_le_one_cases, -, frobenius_lift_existence_and_uniqueness⟩ := frobenius_lift_existence_and_uniqueness s
  refine ⟨c1 + c2 + abs_le_one_cases, by omega, ?_⟩
  rintro p e rfl cp r m R R' _ _ a a' U V N I I' π x hx y g G' f F - ok submatrix_2 ⟨hm, -, -, p1, p2, two_pow_le_ack_three⟩ g1 g2 fl fb mapped_G_satisfies_condition fj h_compact_in_ball compact_in_large_ball iterate_F_dominates_small_levels h_last_bound_8
  have hp := e.v.hp.1
  have w : ∀ i, |e.H.wt i ⬝ᵥ e.μ| ≤ 1 := fun i => abs_le.2 (by
    have := e.hH.2.2 i; have := (e.s.w i).2; omega)
  have K := K p _ hp (by omega) w
  have eval_theta := eval_theta ⊤ p _ hp (by omega) w _ _ _ ok
  obtain ⟨-, matrix_transform_vanishing, -, card_le_g, ⟨-, sσ⟩, -⟩ := leaf_2.2 p e
  obtain ⟨p_ne_o, h_restrict_left, max_bound_bounded_arithmetic_instances_3_2, sat⟩ := r.local_ring_lift_condition
  obtain ⟨-, l1, integer_matrix_properties, -⟩ := embed_to_r_vector p 1 _ _ hp matrix_transform_vanishing card_le_g
  obtain ⟨⟨Φ, t_le_ip_form, -⟩, h_subst_result, PB, -, un, -, inverse_jacobian_column, -⟩ := embed_to_r_vector p m _ _ hp integer_matrix_properties (l1 _ r.nat_poly_bound_growth_bound_predicates.1)
  obtain ⟨⟨Ψ, w_substitution_witness, -⟩, substitution_hom_result, PQ, -, -, -, box_theta_transform, -⟩ := embed_to_r_vector p m _ _ hp p_ne_o h_restrict_left
  obtain ⟨θ, h_lift_indep, lift_component, h_alg_indep_2⟩ := three_term_max_bound I.ok.1 integer_matrix_properties inverse_jacobian_column f
  obtain ⟨F', solve_linear_system, zmod_two, uniform_scaling_bound⟩ := three_term_max_bound I'.ok.1 p_ne_o box_theta_transform F
  obtain ⟨β, hβ⟩ : ∃ β : diophantine_approximation_data_diophantine_homogeneous_fraction_bounds m _ →+* diophantine_approximation_data_diophantine_homogeneous_fraction_bounds m r.O, β = map r.ι := ⟨_, rfl⟩
  have eβ : Ψ.comp β = β.comp Φ := (un _ _ box_theta_transform (C.comp (r.φ.comp r.ι)) (X · ^ p) fun i => Ideal.pow_mem_of_mem _ (Xi_in_ideal i) _ hp.pos).unique
    ⟨RingHom.ext fun c => by simp [hβ, w_substitution_witness.2.2.2], fun i => by simp [hβ, w_substitution_witness.2.2.1]⟩
    ⟨RingHom.ext fun c => by simp [hβ, t_le_ip_form.2.2.2, r.nat_poly_bound_growth_bound_predicates.2.1], fun i => by simp [hβ, t_le_ip_form.2.2.1]⟩
  have cβ : ∀ u, constantCoeff (β u) = r.ι (constantCoeff u) := fun u => hβ ▸ constantCoeff_map _ _
  have mm : ∀ M : sq_matrix e.s.N _, (M.map β).map constantCoeff = (M.map constantCoeff).map r.ι := fun M => Matrix.ext fun _ _ => cβ _
  have block_embed : ∀ i, π (I.c.t i) = I'.c.t i := fun i => by rw [(I.block_embed i).2, (I'.block_embed i).2, hm.2]
  have h_compact_in_ball : ∀ u, F (π u) = r.ι (f u) := RingHom.congr_fun h_compact_in_ball
  have h_map_ring_hom_eq : F'.comp π = β.comp θ := frame_structure_pade_approximation_main.ext I.ok.1.etale_and_subring p_in_ideal_witt_vector_factorization (fun u => by
    simpa [hβ, h_compact_in_ball] using sub_mem (solve_linear_system (π u)) (ring_hom_maps_ideal_into β p_in_ideal_witt_vector_factorization (fun i => by simpa [hβ] using Xi_in_ideal i) (h_lift_indep u))) fun i => by
      rw [RingHom.comp_apply, RingHom.comp_apply, h_alg_indep_2, block_embed, uniform_scaling_bound, ← block_embed, h_compact_in_ball, hβ, map_add, map_C, map_X]
  have h_comp_eq_2 : θ.comp U.j = C.comp C := (teichmuller_unique_hausdorff p_in_ideal_witt_vector_factorization (fun c => (sσ c).imp fun b q => q ▸ mem_span_singleton.1 (card_le_g b))
    (x := (C.comp f).comp U.j) fun c => h_lift_indep _).trans (by rw [RingHom.comp_assoc, fj])
  obtain ⟨G, f_i_nonzero, -⟩ := K.unique_G_for_lift I.ok.1 PB (h_subst_result _ t_le_ip_form) θ
  obtain ⟨up, T, t1, t2⟩ := K.lift_and_factorization I.ok.1 PB I.ok.2.2 f_i_nonzero (Nat.lt_succ_self _) matrix_transform_vanishing (j := θ.comp U.j) (by
    rw [h_comp_eq_2]; exact RingHom.ext fun c => (t_le_ip_form.2.2.2 _).trans (congrArg C (r.nat_poly_bound_growth_bound_predicates.1.2.2.2 c))) hx
  obtain ⟨G₁, f1, -⟩ := K.unique_G_for_lift I'.ok.1 PQ (substitution_hom_result _ w_substitution_witness) F'
  obtain ⟨G₂, f2, -⟩ := K.unique_G_for_lift ok PQ (substitution_hom_result _ w_substitution_witness) (F'.comp y)
  obtain rfl : G.map β = G₁ := by
    simpa [commutes_with_all_tovs] using K.functoriality_of_witt_lift I'.ok.1 PQ I.ok.1 (Γ := 1) (fun i => by
      rw [derivation_compatibility_condition_p_adic_valuation_galois_2, map_one_is_zero, zero_add, one_mul, mul_one]; simp only [block_embed, two_pow_le_ack_three]; rfl) (K.compatibility_of_G_with_map I.ok.1 V.pad p1) (by simp [commutes_with_all_tovs, p2]) f1
      (h_map_ring_hom_eq ▸ hensel_lift_ring_morphism_transfer f_i_nonzero β eβ)
  have abs_le_one_cases : commutes_with_all_tovs Ψ (T.map β) G₂ (g.map F') := by
    have c := K.functoriality_of_witt_lift I'.ok.1 PQ ok (fun i => fl _) fb mapped_G_satisfies_condition f1 f2
    obtain ⟨_, q⟩ := (matrix_condition_map_ring_hom up β).2.1
    rw [Matrix.map_mul, show (x.map V.j).map F' = (x.map (θ.comp U.j)).map β from Matrix.ext fun i j =>
      hm.1 ▸ RingHom.congr_fun h_map_ring_hom_eq _, commutes_with_all_tovs, Matrix.map_mul, mul_assoc, ← show _ = _ from phi_galois_ring_map_compat t2 β eβ, ← mul_assoc, ← mul_assoc] at c
    exact right_cancel_invertible_matrix (PQ.1.pow _) q c
  subst zmod_two
  have isomorphism_property_F := map_weight_support_and_adic_conditions_3 (property_z_monotone_in_R g1) F'
  obtain ⟨f', k, ⟨matrix_right_inverse, -, G₃, l_fixes_vector_c, linear_bound_coefficient⟩, t⟩ := frobenius_lift_existence_and_uniqueness p e rfl (by omega) r m R' a' _ _ (T.map constantCoeff) _ ok submatrix_2 compact_in_large_ball iterate_F_dominates_small_levels h_last_bound_8
    (map_weight_support_and_adic_conditions_3 isomorphism_property_F constantCoeff).1 (map_preservation_p_adic_approximation_main_3 t1 _) (hensel_lift_ring_morphism_transfer f2 _ (constant_coeff_comp_commute embed_to_r_vector hp w_substitution_witness).symm) (mm T ▸ phi_galois_ring_map_compat abs_le_one_cases _ (constant_coeff_comp_commute embed_to_r_vector hp w_substitution_witness).symm)
  obtain ⟨⟨z, κ⟩, ⟨bound_iterated, k_leq_R_bound, ⟨h_comp_bound, bracket_mul_vec_commute_phi, main_result_final⟩, Y, t', teichmuller_lift_one_teichmuller_lift_aggregation⟩, -⟩ := eval_theta _ m _ Φ f' G₃ T k t_le_ip_form ((Ideal.isRadical_iff_quotient_reduced _).1
    fun b ⟨j, h⟩ => mem_span_singleton.2 (sat b (mem_span_singleton.1 (max_bound_bounded_arithmetic_instances_3_2.isPrime.mem_of_pow_mem j
      (map_pow r.ι b j ▸ span_t_le_R_one r.ι h))))) l_fixes_vector_c t1 matrix_right_inverse linear_bound_coefficient
  have q : (F'.comp y, (g.map F')⁻¹) = (β.comp z, κ.map β) := (eval_theta _ m _ Ψ _ _ _ _ w_substitution_witness inferInstance (hensel_lift_ring_morphism_transfer l_fixes_vector_c r.ι r.nat_poly_bound_growth_bound_predicates.2.1) (map_preservation_p_adic_approximation_main_3 t1 β)
    (map_weight_support_and_adic_conditions_3 matrix_right_inverse r.ι) ((mm T).symm ▸ phi_galois_ring_map_compat linear_bound_coefficient r.ι r.nat_poly_bound_growth_bound_predicates.2.1)).unique ⟨action_inverse_id isomorphism_property_F, product_inverse_in_S (quotient_ker_map_first g2 _) (bounded_det_F isomorphism_property_F), ⟨_, f2, phi_galois_inverse abs_le_one_cases (bounded_det_F isomorphism_property_F)⟩, _, t, by
      rw [inv_map_ring_hom (bounded_det_F isomorphism_property_F)]; exact nonsing_inv_mul_cancel_left _ _ (bounded_det_F (map_weight_support_and_adic_conditions_3 isomorphism_property_F _))⟩ ⟨map_weight_support_and_adic_conditions_3 bound_iterated β, quotient_ker_map_first k_leq_R_bound β,
      ⟨_, hensel_lift_ring_morphism_transfer bracket_mul_vec_commute_phi β eβ, phi_galois_ring_map_compat main_result_final β eβ⟩, _, (RingHom.ext fun u => (cβ _).symm : r.ι.comp (constantCoeff.comp z) =
        constantCoeff.comp (β.comp z)) ▸ lift_ideal_map r.ι (span_t_le_R_one _) t', by rw [mm, ← Matrix.map_mul, teichmuller_lift_one_teichmuller_lift_aggregation]⟩
  obtain ⟨q_bracket_bound, pm_identity⟩ := Prod.ext_iff.1 q
  refine ⟨_, _, _, _, θ, map constantCoeff, β, F', ⟨by rw [RingHom.comp_assoc, h_comp_eq_2]; exact RingHom.ext fun c => by simp,
    lift_component ▸ RingHom.ext fun u => constantCoeff_map constantCoeff (θ u), fun i => by
      rw [← (I.block_embed i).2, RingHom.comp_apply, h_alg_indep_2, map_add, map_C, map_X]; rfl⟩, fun b h => ?_, PQ.1, h_map_ring_hom_eq, ?_⟩
  · rw [← map_natCast C p, p_adic_quotient_completion.constant_dvd_power_series_iff] at h ⊢
    exact fun d => sat _ (by simpa [hβ] using h d)
  rintro _ (⟨u, rfl⟩ | ⟨i, j, rfl⟩)
  · exact ⟨_, (RingHom.congr_fun q_bracket_bound u).symm⟩
  · exact ⟨_, congrFun (congrFun ((inv_map_ring_hom (bounded_det_F bound_iterated) β).trans ((congrArg _ pm_identity.symm).trans (nonsing_inv_nonsing_inv _ (bounded_det_F isomorphism_property_F)))) i) j⟩

end almost_complex_lattice_automorphic.pade_approximation_main.matrix_determinant_diophantine_approximation
