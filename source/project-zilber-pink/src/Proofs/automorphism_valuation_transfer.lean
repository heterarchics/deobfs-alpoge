import Proofs.transcendence_main_hypotheses
import Proofs.scalar_mul_congruence
import Proofs.bounded_lattice_approximation_2
import Proofs.valuation_comap_transfer

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.H.E
open Matrix Complex MvPolynomial almost_complex_lattice_automorphic.data_bundle_almost_complex_lattice_automorphic Filter Topology
open matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds (over_element_in_subring integral_closure_with_rationals kernel_sub val eval_ring_hom_transcendence_valuation_bounds_3 lattice_reindexing_linear_maps integer_matrix_properties presentation_data_descent_data_frobenius_lifting good_element_structure_valuation_integral_closure_convergence truncation_cone_approximation)
open matrix_quadratic_form_bounds.number_theoretic_transfer (size_bound_class int_to_complex_polynomial zero_t matrix_to_complex rename_polynomial_with_factor analytic_function_algebraic_dependence exponential_growth_rate integrated fraction_ring_embedding lift_zmod_equidistribution_approximation filter_add_step fin_succ_equiv_apply)
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (bounded_coefficient_condition_bounded_growth_radical)
open matrix_quadratic_form_bounds.F (proportional_entries_from)
open almost_complex_lattice_automorphic.group_action_analytic_solution (main_structure_unitary_approximation_setup full_point approximation_structure_probabilistic_independence_bounds good_set_conditions fiber_action_on_point extend_action multiplicative_submultiplicative upper_triangle_function)
variable {D : data_bundle_almost_complex_lattice_automorphic} {C : D.galois_descent_data_approximation_admissibility} {m n m₀ l Y Y' : ℕ} {ζ : ℂ} {I : index_data_structure C m} {x : vec_2 D.n ℝ} {c₀ : Fin (C.r 3)} {g : main_structure_unitary_approximation_setup}
  {Λ : AuxiliaryDataStructure C ζ m₀ l Y'} {R : e7_structure D g}

theorem base_three_property_automorphism_valuation_transfer (C : D.galois_descent_data_approximation_admissibility) : D.Base 3 (C.θ 3) (C.𝒯 3) := (C.base 3 three_pos dvd_rfl).1
theorem action_preserves_set_analytic_inverse_branch (γ : D.tag_of 3) (h : x ∈ D.X) : multiplicative_action_instance γ.1 x ∈ D.X := bounded_lattice_approximation.action_preserves_parabolic (((L.field_property_instance D 3).1 _).1 γ.2).1 h
theorem action_preserves_theta_and (γ : D.tag_of 3) (h : x ∈ D.X) (h0 : C.θ 3 x c₀ ≠ 0) :
    C.θ 3 (multiplicative_action_instance γ.1 x) c₀ ≠ 0 ∧ proportional_entries_from (C.θ 3) c₀ (multiplicative_action_instance γ.1 x) = proportional_entries_from (C.θ 3) c₀ x := by
  obtain ⟨s, s0, e⟩ := ((base_three_property_automorphism_valuation_transfer C).sep x h _ (action_preserves_set_analytic_inverse_branch γ h)).2 ⟨γ, γ.2, rfl⟩
  exact ⟨e ▸ mul_ne_zero s0 h0, funext fun c => by rw [proportional_entries_from, e]; exact mul_div_mul_left _ _ s0⟩
theorem inverse_smul {y : vec_2 D.n ℝ} (h : x ∈ D.X) (h' : y ∈ D.X) (h0 : C.θ 3 x c₀ ≠ 0) (h1 : C.θ 3 y c₀ ≠ 0)
    (e : proportional_entries_from (C.θ 3) c₀ x = proportional_entries_from (C.θ 3) c₀ y) : ∃ γ : D.tag_of 3, y = multiplicative_action_instance γ.1 x :=
  let ⟨γ, a, b⟩ := ((base_three_property_automorphism_valuation_transfer C).sep x h y h').1 ⟨_, div_ne_zero h1 h0, funext fun c =>
    ((div_eq_iff h1).1 (congrFun e c).symm).trans (by rw [proportional_entries_from, Pi.smul_apply, smul_eq_mul]; ring)⟩
  ⟨⟨γ, a⟩, b⟩
theorem U_transformation_under_action (γ : D.tag_of 3) (h : x ∈ D.X) (h0 : C.θ 3 x c₀ ≠ 0) : Λ.U c₀ (multiplicative_action_instance γ.1 x) = Λ.iterated_power_tower_bounded_height_finiteness (Λ.ι γ)⁻¹ (Λ.U c₀ x) :=
  funext fun a => (div_eq_div_iff (pow_ne_zero _ (action_preserves_theta_and γ h h0).1) (pow_ne_zero _ h0)).2 (by
    simpa using Λ.co_exp_ad_eq_xi γ x h a.1 ((Λ.ι γ)⁻¹.1 a.2) c₀)

theorem index_to_variable {E F : Type} [Field E] [Field F] (ι : E →+* F) (O : ValuationSubring F) :
    (∀ z, (O.comap ι).valuation z < 1 ↔ O.valuation (ι z) < 1) ∧ ∀ U : Bool → Λ.A → E,
      (∀ g, projection_pair_data Λ U (O.comap ι) g ↔ projection_pair_data Λ (fun j => ι ∘ U j) O g) ∧
      ∀ v v' (ξ : Fin m → E) t, matroid_structure_entropy_decomposition_determinant_4 Λ v v' ξ U (O.comap ι) t ↔ matroid_structure_entropy_decomposition_determinant_4 Λ v v' (ι ∘ ξ) (fun j => ι ∘ U j) O t := by
  have matrix_right_inverse : ∀ z, (O.comap ι).valuation z < 1 ↔ O.valuation (ι z) < 1 := fun z => (Valuation.isEquiv_of_val_le_one
    (v' := O.valuation.comap ι) fun x => ((O.comap ι).valuation_le_one_iff x).trans
      (O.valuation_le_one_iff (ι x)).symm).lt_one_iff_lt_one
  have matrix_left_inverse : ∀ (U : Bool → Λ.A → E) g, projection_pair_data Λ U (O.comap ι) g ↔ projection_pair_data Λ (fun j => ι ∘ U j) O g := fun U g =>
    forall_congr' fun a => (matrix_right_inverse _).trans (by rw [map_sub]; rfl)
  refine ⟨matrix_right_inverse, fun U => ⟨matrix_left_inverse U, fun v v' ξ t => ?_⟩⟩
  have unit_shift_lemma : ∀ (W : Λ.A → E) (P : MvPolynomial _ ℤ), aeval (Sum.elim (ι ∘ ξ) (ι ∘ W)) P = ι (aeval (Sum.elim ξ W) P) :=
    fun W P => by rw [← Sum.comp_elim]; exact (comp_aeval_apply _ ι.toIntAlgHom P).symm
  cases t
  · refine forall_congr' fun g => imp_congr_left (forall₂_congr fun P Q => ?_)
    rw [show Λ.iterated_power_tower_bounded_height_finiteness g (ι ∘ U false) = ι ∘ Λ.iterated_power_tower_bounded_height_finiteness g (U false) from rfl]
    simp only [unit_shift_lemma, matrix_right_inverse, ← map_div₀, ← map_sub, map_eq_zero, ValuationSubring.mem_comap]
  exact exists_congr fun g => and_congr_left' (matrix_left_inverse U g)

variable {L : Type} [Field L] [CharZero L] {T : Fin (n + 1) → L} {ξ : Fin m → L} {J : MvPolynomial (Fin (n + 1)) ℤ}
  {S : Set (spectral_decomposition_core g n m)} {Γ : Subgroup (multiplicative_submultiplicative g)} (h : auxiliary_structure_for_height_bound I ζ T ξ Y J R S Γ) {p : spectral_decomposition_core g n m}
include h
theorem main_conclusion_under_bound {Z : ℕ} (l : Y ≤ Z) : auxiliary_structure_for_height_bound I ζ T ξ Z J R S Γ :=
  have e : (Y : ℝ) ≤ Z := Nat.cast_le.2 l
  { h with
    nd := ⟨h.nd.1, ⟨h.nd.2.1.1.trans e, h.nd.2.1.2.trans (Real.exp_le_exp.2 e)⟩, h.nd.2.2.trans l⟩
    block_to_move_alt := ⟨h.block_to_move_alt.1, h.block_to_move_alt.2.1, fun w => (h.block_to_move_alt.2.2.1 w).imp fun _ => And.imp_left (·.trans e), h.block_to_move_alt.2.2.2⟩ }
theorem projection_in_X_automorphism_valuation_transfer (a : p ∈ S) : p.2.1 ∈ g.X := (h.block_to_move_alt.1.mem p a).2 1 Γ.one_mem
theorem U_transformation_for_S_elements (a : p ∈ S) (γ : multiplicative_submultiplicative g) (j : Bool) :
    Λ.U I.c₀ (R.pt j (extend_action γ p.2.1)) = Λ.iterated_power_tower_bounded_height_finiteness (Λ.ι (R.ρ j γ))⁻¹ (Λ.U I.c₀ (R.pt j p.2.1)) := by
  rw [(R.mem j _ (projection_in_X_automorphism_valuation_transfer h a)).2]
  exact U_transformation_under_action _ ((h.special_mu_set p a).1.2 j).1 ((h.special_mu_set p a).1.2 j).2.1

end almost_complex_lattice_automorphic.H.E
