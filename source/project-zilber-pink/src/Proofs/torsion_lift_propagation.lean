import Proofs.filtered_ring_approximation_2
import Proofs.admissible_ring_torsion
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.descent_approximation_framework.filtered_ring_approximation
open Matrix almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices.P almost_complex_lattice_automorphic.descent_approximation_framework.transfer_data_structure_weight_decomposition_proximity matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds MvPolynomial
open W (commutant_of_lie_element over_morphism_component_properties integrality_conditions_main irreducibility_and_nonzero theta_functoriality denominators_bounded_by root_system_parameters section_data multiplicative_submultiplicative symplectic_structure p_adic_norm_formula height_growth_structure derivation_as_end Int is_good_basis nonvanishing_up_to_scalar bounded_integral_element_conjecture_hypothesis_coercions)
open matrix_entrywise_analytic_complex_structure_analytic_matrices (integer_cast_bound_at_level inner_product_of_Z_up image_density_property)
variable {D : data_bundle_almost_complex_lattice_automorphic} {κ κ' : Type} {β β' : ℝ}

theorem property_monotone_in_beta {x : κ → ℂ} {x' : κ' → ℂ} (h : nonvanishing_up_to_scalar β x) (l : β ≤ β') (n : x' ≠ 0) (e : ∀ i, ∃ j, x' i = x j) : nonvanishing_up_to_scalar β' x' :=
  ⟨n, h.2.imp fun _ a => ⟨a.1, fun i => (e i).elim fun j q => q ▸ almost_complex_lattice_automorphic.W.matrix_determinant_and_nullspace.mono (a.2 j) l⟩⟩
theorem compatible_structure_canonical_family {M : ℕ} (p : 0 < M) (d : 3 ∣ M) : filtration_pair D (D.tag_of M) (M ^ D.n ^ 2) := by
  haveI : NeZero M := ⟨p.ne'⟩
  have l : D.tag_of M ≤ D.tag_of 3 := Subgroup.closure_mono fun _ h => ⟨h.1, fun i j => (Int.natCast_dvd_natCast.2 d).trans (h.2 i j)⟩
  have e : D.tag_of M ⊓ D.tag_of 3 = (GeneralLinearGroup.map (Int.castRingHom (ZMod M))).ker ⊓ D.tag_of 3 := Subgroup.ext fun γ =>
    and_congr_left fun i => ((field_property_instance D M).1 γ).trans ((and_iff_right (gamma_in_level3_implies_L_property i)).trans (transfer_structure_congruence.congruent_mod_N_iff_map_zmod.trans (by
      rw [Matrix.map_one _ (map_zero _) (map_one _)]; exact ⟨fun h => Units.ext h, fun h => congrArg Units.val h⟩)))
  rw [filtration_pair, ← Subgroup.inf_relIndex_right, e, Subgroup.inf_relIndex_right, Subgroup.relIndex_ker]
  refine ⟨l, Nat.card_pos, (Nat.card_le_card_of_injective (β := Fin D.n → Fin D.n → ZMod M) (fun g => g.1.1)
    fun _ _ h => Subtype.ext (Units.ext h)).trans_eq ?_⟩
  simp [← pow_mul, pow_two]
theorem zmod_to_lattice_vector : medium_hypothesis_chain_1 := fun main_existence_from_ten_hypotheses axiom_of_nonvanishing_instance D₀ y₀ t₀ C n => by
  obtain ⟨c₁, ⟨w₀, η⟩, ⟨w_is_grade_zero, eta_pos⟩, h1⟩ := main_existence_from_ten_hypotheses D₀ y₀ t₀ C n
  obtain ⟨_, _, _, _, _, _, C'⟩ := C
  obtain ⟨c₂, _, -, h2⟩ := axiom_of_nonvanishing_instance η eta_pos D₀ y₀ t₀ C'.cut n
  obtain ⟨a₁, p1⟩ : rho_structure fun W => W + (W + W ^ n ^ 2) ^ c₂ := by pb
  obtain ⟨a₂, p2⟩ : rho_structure fun W => (W ^ a₁ + (W + W ^ a₁ + (W ^ a₁) ^ c₂) ^ c₁ + 2) ^ c₂ := by pb
  beta_reduce at p1 p2
  refine ⟨a₁ + a₂, w₀, w_is_grade_zero, fun D ι X t s hn b E M w B m0 ad_J_is_idempotent_cubed ⟨k, hk⟩ => ?_⟩
  have matrix_right_inverse : k ≤ w := hk ▸ Nat.le_mul_of_pos_left k w_is_grade_zero
  have q : ∀ W, X + M + w + 2 ≤ W → W + (X + M ^ D.n ^ 2 + w + 2) ^ c₂ ≤ W ^ a₁ := fun W l => le_trans (by
    have : M ^ D.n ^ 2 ≤ W ^ n ^ 2 := by gcongr <;> omega
    exact Nat.add_le_add_left (Nat.pow_le_pow_left (by omega) _) _) (p1 W (by omega))
  obtain ⟨W, hW⟩ : ∃ W, W = X + M + w + B + 2 := ⟨_, rfl⟩
  have q_bracket_bound := q W (by omega)
  obtain ⟨F, hF⟩ := h1 D ι X t s hn b E M k (W ^ a₁) ((W ^ a₁) ^ c₂) m0 ad_J_is_idempotent_cubed
  obtain ⟨r, z, w', v, integer_matrix_one, total_scale, power_p_minus_one_in_closure, four_vector_interleave, convexity_bound⟩ := h2 D ι X t s hn b E _ _ _ w _ F (compatible_structure_canonical_family m0 ad_J_is_idempotent_cubed) (by omega) (by positivity) (hk ▸ hF)
  refine ⟨r, z, w', v, integer_matrix_one, ⟨fun i => equivariant_function_characterization_filtered_ring_approximation.1 (total_scale.1 i), fun f h => total_scale.2 f (equivariant_function_characterization_filtered_ring_approximation.2 h)⟩, power_p_minus_one_in_closure.trans ((Nat.le_add_left _ _).trans
    ((q _ le_rfl).trans (Nat.pow_le_pow_right (by omega) (by omega)))), four_vector_interleave, fun l y u e x v0 z0 =>
      property_monotone_in_beta (convexity_bound l y (l_component_monotone u (by omega)) e (approximation_level_monotone x (by omega)) v0) ?_ z0 fun i => ⟨some i, rfl⟩⟩
  have : (W ^ a₁ + (X + M + k + W ^ a₁ + (W ^ a₁) ^ c₂ + 2) ^ c₁ + 2) ^ c₂ ≤ (X + M + w + B + 2) ^ (a₁ + a₂) :=
    hW ▸ le_trans (by gcongr (_ + ?_ ^ _ + _) ^ _; omega) ((p2 W (by omega)).trans (Nat.pow_le_pow_right (by omega) (by omega)))
  exact mod_cast this

end almost_complex_lattice_automorphic.descent_approximation_framework.filtered_ring_approximation
