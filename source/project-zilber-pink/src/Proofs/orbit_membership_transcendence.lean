import Proofs.coproduct_map_properties
import Proofs.bounded_lattice_approximation_2

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace almost_complex_lattice_automorphic.transfer_structure_congruence.matroid_structure_entropy_decomposition_determinant_4
open Matrix Module almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.data_bundle_almost_complex_lattice_automorphic
variable {D D' E : data_bundle_almost_complex_lattice_automorphic} {e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n} {α : algebraic_structure_data_centralizer_adjoin_approximation D'.n D.n ℚ} {U : nat_le_mul_class D.n}

theorem orbit_membership_characterization_equivalence_block_matrix_properties {G : nat_le_mul_class E.n} (g : fast_growing_structure e U α G) {x : vec_2 D.n local_data_structure_p_adic_valuation_galois_2} {x' : vec_2 D'.n local_data_structure_p_adic_valuation_galois_2} :
    probability_x e x x' ∈ sum_x_coords G ↔ x ∈ sum_x_coords U ∧ x' = mod_p_map α *ᵥ x := by
  have k : ∀ φ : local_data_structure_p_adic_valuation_galois_2 →ₗ[ℚ] ℚ, φ ∘ probability_x e x x' ∈ G ↔ φ ∘ x ∈ U ∧ φ ∘ x' = φ ∘ (mod_p_map α *ᵥ x) := fun φ => by
    rw [coprod_map_comp, g, linear_map_commutes_with_matrix]
    exact ⟨fun ⟨_, a, b⟩ => by rw [(coprod_map_injective.1 b).1, (coprod_map_injective.1 b).2]; exact ⟨a, rfl⟩, fun ⟨a, b⟩ => ⟨_, a, by rw [b]⟩⟩
  exact ⟨fun h => ⟨fun φ => ((k φ).1 (h φ)).1, inst_mem_setOf fun φ => ((k φ).1 (h φ)).2⟩, fun h φ => (k φ).2 ⟨h.1 φ, by rw [h.2]⟩⟩

theorem section_agrees_on_neighborhood (m0 : galois_analytic_division_framework) (matrix_entry_bound_conjTranspose : pair_zmod_function_space) (hx : compatibility_of_orbit_translations) (direct_sum_submodule_correspondence_instance : direct_sum_submodule_correspondence) : tensor_compatibility_under_direct_sum := by
  rintro D D' T T' σ U α y y' u y₁ tensor_compat_var v ⟨E, e, P, h, i, co⟩ r m m'
  obtain ⟨g1, g2, eta2_over_eta3_cubed⟩ := direct_sum_submodule_correspondence_instance D D' E e h
  obtain ⟨G, g⟩ := g1 U α
  obtain ⟨u', w, -⟩ := (m0 D T σ y y' u m).1
  obtain ⟨v', w', -⟩ := (m0 D' T' σ y₁ tensor_compat_var v m').1
  have mp := (i σ _ _ fun N => reindex_family_via_equiv_structure_transfer_via_reindexing e (u N) (v N)).2 ⟨y, y', u, y₁, tensor_compat_var, v, m, m', rfl, rfl, fun _ _ => congruent_mod_N_refl⟩
  obtain ⟨G', t, c, f, -, k⟩ := matrix_entry_bound_conjTranspose E P σ _ _ _ G co mp (((eta2_over_eta3_cubed U α G g).2.2 y y₁).2 r)
  rw [equiv_iff_span_map (P.wf _ _ _ _ mp).2.2.2.1, pair_limit_commutes] at c
  have c' := (conjugate_sandwich_eq_id (g' := reindex_family_via_equiv_structure_transfer_via_reindexing e (ad_mul_vec_swap_right u') (ad_mul_vec_swap_right v')) (by rw [block_matrix_mul_equivalence_block_matrix_properties, w.i, w'.i, block_matrix_one]) c f.le).1
  obtain ⟨U', β, g'⟩ := g2 G' fun x a => by
    have := c' _ (dual_submodule_rational_iff.2 a)
    rw [show semiconj_map (probability_x e 0 x) = probability_x e (semiconj_map 0) (semiconj_map x) from coprod_map_comp (algebraMap ℚ local_data_structure_p_adic_valuation_galois_2), block_matrix_mul_vec_equivalence_block_matrix_properties, map_zero, mulVec_zero, orbit_membership_characterization_equivalence_block_matrix_properties g,
      mulVec_zero] at this
    exact embedding_rat_injective (by rw [← w'.inv_apply_2 (semiconj_map x), this.2, mulVec_zero, map_zero])
  have s : ∀ z ∈ sum_x_coords U, ad_mul_vec_swap_right u *ᵥ z ∈ sum_x_coords U' ∧ ad_mul_vec_swap_right v *ᵥ mod_p_map α *ᵥ z = mod_p_map β *ᵥ ad_mul_vec_swap_right u *ᵥ z := fun z a => by
    rw [← orbit_membership_characterization_equivalence_block_matrix_properties g', ← block_matrix_mul_vec_equivalence_block_matrix_properties]; exact c _ ((orbit_membership_characterization_equivalence_block_matrix_properties g).2 ⟨a, rfl⟩)
  refine ⟨U', β, ((eta2_over_eta3_cubed U' β G' g').2.2 _ _).1 t, (equiv_iff_span_map w.c).2 fun z a => (s z a).1,
    (eta2_over_eta3_cubed U' β G' g').1.symm.trans (f.trans (eta2_over_eta3_cubed U α G g).1), (equiv_on_submodule_iff w.c w'.c).2 fun z a => (s z a).2, fun N p x a => ?_⟩
  obtain ⟨z₀, b₀, w₁, n, q₀⟩ := k (probability_x e x (y₁ + map_to_real_x α *ᵥ (x - y))) ⟨(h.2.1 _ _).2 ⟨a.1, hx D D' U α y y₁ r x a⟩, by
    rw [degree_six_exceptional_bound, add_sub_cancel_left]; exact ((eta2_over_eta3_cubed U α G g).2.1 _ _).2 ⟨a.2, rfl⟩⟩
  obtain ⟨γ, l, o, q⟩ := q₀ N p
  obtain ⟨z, b, rfl⟩ := o.symm.subset b₀
  obtain ⟨x', x₁, rfl⟩ := coprod_map_surjective e z
  have n' := ((m0 E P σ _ _ _ n).2.2.1 _ (inv_mem l)).1
  have q' := approx_cong_mul (congruent_mod_N_refl (A := γ⁻¹.1)) q
  rw [← mul_assoc, γ.inv_mul, one_mul] at q'
  rw [← bounded_lattice_approximation.action_composition_group_action_height_bounds_2, inv_mul_cancel, bounded_lattice_approximation.gl_rep_one] at n'
  have b' := b.2
  rw [degree_six_exceptional_bound, (eta2_over_eta3_cubed U' β G' g').2.1] at b'
  refine ⟨x', ⟨((h.2.1 _ _).1 b.1).1, b'.1⟩, ?_⟩
  rw [← b'.2, add_sub_cancel]
  exact pair_decompose_equivalence_block_matrix_properties (w := fun N => reindex_family_via_equiv_structure_transfer_via_reindexing e (u N) (v N)) i p congruent_mod_N_refl ⟨_, n', q'⟩

end almost_complex_lattice_automorphic.transfer_structure_congruence.matroid_structure_entropy_decomposition_determinant_4
