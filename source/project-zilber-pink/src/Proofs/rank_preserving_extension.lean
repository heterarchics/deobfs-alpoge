import Proofs.valuation_power_prime
import Proofs.linear_map_injectivity
import Proofs.orbit_membership_transcendence
import Proofs.matrix_modular_equivalence

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.transfer_structure_congruence.def_family_of_subgroups
open Matrix automorphic_forms_lie_algebra.B Module
open matrix_quadratic_form_bounds (matrix_over triplet_structure fin_g_coproduct multiplicative_submultiplicative anti_commutes_with_J symm_implies cast_to_complex omega_is_good toR approx_mod_integer)
open matroid_structure_entropy_decomposition_determinant_4 in
theorem valuation_comap_le (l_fixes_vector_c : uniform_scaling_bound) (le_H_plus_one_times_pi : F.gram_matrix_determinant) (m0 : galois_analytic_division_framework) (k : K) (matrix_entry_bound_conjTranspose : pair_zmod_function_space) (direct_sum_submodule_correspondence_instance : direct_sum_submodule_correspondence) {D D' : data_bundle_almost_complex_lattice_automorphic} {T : transfer_structure_transfer_structure_congruence D} {T' : transfer_structure_transfer_structure_congruence D'} {σ U α y u y₁ v}
    (pa : Pair T T') (r : respects_quadratic_scaling D D' U α y y₁) (m : T.is_Galois_equivariant_pair σ y y u) (m' : T'.is_Galois_equivariant_pair σ y₁ y₁ v) : matrix_congruence_compatibility u v U α α := by
  obtain ⟨E, e, P, h, i, co⟩ := pa
  obtain ⟨g1, -, eta2_over_eta3_cubed⟩ := direct_sum_submodule_correspondence_instance D D' E e h
  obtain ⟨G, g⟩ := g1 U α
  obtain ⟨u', w, -⟩ := (m0 D T σ y y u m).1
  obtain ⟨v', w', -⟩ := (m0 D' T' σ y₁ y₁ v m').1
  have mp := (i σ _ _ fun N => reindex_family_via_equiv_structure_transfer_via_reindexing e (u N) (v N)).2 ⟨y, y, u, y₁, y₁, v, m, m', rfl, rfl, fun _ _ => congruent_mod_N_refl⟩
  have c := p_adic_density_averaging.stability_under_galois l_fixes_vector_c le_H_plus_one_times_pi m0 k matrix_entry_bound_conjTranspose co mp (((eta2_over_eta3_cubed U α G g).2.2 y y₁).2 r)
  rw [equiv_iff_span_map (P.wf _ _ _ _ mp).2.2.2.1, pair_limit_commutes] at c
  refine (equiv_on_submodule_iff w.c w'.c).2 fun z a => And.right (a := ad_mul_vec_swap_right u *ᵥ z ∈ sum_x_coords U) ?_
  rw [← orbit_membership_characterization_equivalence_block_matrix_properties g, ← block_matrix_mul_vec_equivalence_block_matrix_properties]
  exact c _ ((orbit_membership_characterization_equivalence_block_matrix_properties g).2 ⟨a, rfl⟩)

theorem bounded_growth_property_transfer (l_fixes_vector_c : uniform_scaling_bound) (le_H_plus_one_times_pi : F.gram_matrix_determinant) (m0 : galois_analytic_division_framework) (k : K) (matrix_entry_bound_conjTranspose : pair_zmod_function_space) (direct_sum_submodule_correspondence_instance : direct_sum_submodule_correspondence) (sp : valid_pair_exists_for_all_g) (submatrix_2 : field_automorphism_transfer) (embed_to_r_vector : integer_matrix_properties) : integer_matrix_properties.opaque_prop_composite_with_structural_conditions := by
  rintro S D g U ρ σ y u τ v ⟨r1, r2, minimum_exponential_sum_implies_zero_derivative, fin24_to_fin4_integer_table, r, etale_lifting_2, invariant_poly_extension⟩ m m' c
  obtain ⟨E, _, π, s⟩ := sp g
  obtain ⟨b, rfl, h⟩ := good_config_implies_basis s
  obtain ⟨T, t, ex⟩ := submatrix_2 g E _ π s
  obtain ⟨w, complement_wrt_subalgebra_sup, a⟩ := ex σ τ τ v m' c
  obtain ⟨l, hl⟩ := (threshold_count ℚ b).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 h.coord_injective)
  obtain ⟨α, e⟩ : ∃ α : Matrix (Fin E.n) (Fin D.n) ℚ, ∀ x ∈ U, threshold_count ℚ b (α *ᵥ x) = ρ x := ⟨LinearMap.toMatrix' (l ∘ₗ ρ), fun x p => by
    obtain ⟨z, q⟩ := h.coord_surjective_onto_special (fin24_to_fin4_integer_table x p).1
    rw [← toLin'_apply, toLin'_toMatrix', LinearMap.comp_apply, ← q]
    exact congrArg _ (LinearMap.congr_fun hl z)⟩
  have e' : ∀ z ∈ real_span_lie U, threshold_count ℝ b (map_to_real_x α *ᵥ z) = r z := fun z => linear_map_agree_on_spanning (f := threshold_count ℝ b ∘ₗ (map_to_real_x α).mulVecLin) fun x p => by
    rw [etale_lifting_2, ← e x p, coord_rat_to_real, rat_coe_mulVec_commute]; rfl
  obtain ⟨d, A₀, B₀, d0, eA, eB, q⟩ := valuation_comap_le l_fixes_vector_c le_H_plus_one_times_pi m0 k matrix_entry_bound_conjTranspose direct_sum_submodule_correspondence_instance (α := α) (embed_to_r_vector g E _ π s T t D _)
    ⟨r1, h.bij.1 r2, fun x p => ⟨fun x' p' => h.coord_injective (by rw [h.commutator_x, e x p, e x' p', e _ (r1.1.2.1 x p x' p'), (fin24_to_fin4_integer_table x p).2 x' p']),
      h.coord_injective (smul_right_injective _ (two_ne_zero (α := ℝ)) (by
        have o : int_to_rat_coe x ∈ real_span_lie U := Submodule.subset_span ⟨x, p, rfl⟩
        change (2 : ℝ) • _ = (2 : ℝ) • _
        rw [e' _ (r1.1.2.2 x p), ← invariant_poly_extension _ o, h.commutator_x, rat_coe_mulVec_commute, e' _ o, h.cast_to_complex τ r2, smul_sub, smul_mul_assoc, mul_smul_comm]))⟩⟩ m complement_wrt_subalgebra_sup
  obtain ⟨u', wf, -⟩ := (m0 D (transfer_from_class (S.C D)) σ y y u m).1
  refine ⟨d, d0, fun N o x x' A B p p' z hA hB => ?_⟩
  · refine matrix_quadratic_form_bounds.poly_q.mod_equiv_trans (a N o (A₀ *ᵥ x) A _ (by rw [hA, scaled_matrix_int_vec_identity eA, map_smul, e _ p]) (coord_int_to_rat _))
      (matrix_quadratic_form_bounds.poly_q.matrix_congruence_mul_transitivity ?_ (matrix_quadratic_form_bounds.poly_q.mod_equiv_refl _ _))
    obtain rfl : B = threshold_count ℤ b (B₀ *ᵥ x') := intEmbed_injective (by rw [hB, coord_int_to_rat, scaled_matrix_int_vec_identity eB, map_smul, e _ p'])
    have j : ∀ i, (N : ℤ) ∣ (w N *ᵥ A₀ *ᵥ x - B₀ *ᵥ x') i := fun i => by
      rw [show w N *ᵥ A₀ *ᵥ x - B₀ *ᵥ x' = (w N * A₀ - B₀ * u N) *ᵥ x + B₀ *ᵥ ((u N - u (d * N)) *ᵥ x + (u (d * N) *ᵥ x - x')) by
        simp only [sub_mulVec, ← mulVec_mulVec, mulVec_add, mulVec_sub]; abel]
      refine dvd_add (q N o x p i) (Finset.dvd_sum (s := Finset.univ) (f := fun j => B₀ i j * _) fun j _ => Dvd.dvd.mul_left ?_ _)
      exact dvd_add (Finset.dvd_sum (s := Finset.univ) (f := fun l => (u N - u (d * N)) j l * x l) fun l _ =>
        ((wf.galois_equivariant_pair_implies_approx_sequence N _ (Nat.mul_pos d0 o) (Dvd.intro_left _ rfl)).1 j l).mul_right _)
        ((Int.natCast_dvd_natCast.2 (Dvd.intro_left _ rfl)).trans (z j))
    intro i i'
    rw [← map_sub, rank_equals_kR, Matrix.sum_apply]
    exact Finset.dvd_sum fun l _ => (j l).mul_right _

end almost_complex_lattice_automorphic.transfer_structure_congruence.def_family_of_subgroups
