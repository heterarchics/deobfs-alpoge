import Proofs.etale_adic_lifting_3
import Proofs.bounded_field_degree_2
import Proofs.tower_positive_condition_4
import Proofs.tower_positive_condition
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [fast_growing_bounds_algebraic.bounded_field_degree_framework.sc_extended_class]
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.pade_approximation_main.is_symplectic_form
open Matrix filtration_structure_module_map_teichmuller_2 filtration_structure_module_map_teichmuller_2.K filtration_structure_module_map_teichmuller_2.A filtration_structure_module_map_teichmuller_2.filtration_structure_filtration_weight_decomposition data_bundle_almost_complex_lattice_automorphic MvPolynomial
open Lie (is_good_transform)
open matrix_degree_bounded (multiplier_structure transpose_2 le_pow_base_bound)
open Ideal (mem_span_singleton)
open Ideal.Quotient (mk)
section
variable {p m : ℕ} {R O W : Type} [CommRing R] [CommRing O] [CommRing W] {U : presentation_data_pade_approximation_main p W m}
variable (w : growth_condition_siegel_parabolic_covering p W)
include w
end
variable {p : ℕ} {D : data_bundle_almost_complex_lattice_automorphic} {𝒞 : D.galois_descent_data_approximation_admissibility} [Fact p.Prime] {e : p_adic_data_structure D 𝒞 p} {N M : ℕ} {O : Type} [CommRing O] {a a' : partition_data e (3 * M)}
  {κ : sq_matrix D.n (contraction_like_map p)}
def maximality_lift_property : Prop := tower_positive_condition (term_lkhxgh := (fast_growing_bounds_algebraic.Y.tower_10_pow_100 8)) (Sₜ := fast_growing_bounds_algebraic.Y.bound_predicate.top) fun {_ _ p _} e _ => uniform_over_coprime e fun {L} a => ∀ a' ∈ e.𝒜 L, ∀ N κ (O : Type) [CommRing O] (j : e.W →+* O) x x' Γ, p_adic_complete_regular p O →
  (project_onto_lie_g p O).IsMaximal → pairing_with_nu_definition e N a a' κ j x x' Γ → e7_structure e a' j x'
theorem level_8_condition_holds (w : loc_global_hypotheses) (term_soudpy : etale_standard_property) (cl : auxiliary_condition_c) (quarter_min : theta_functoriality) (twisted_eval_hom : p_henselian_ring_conditions) (nb : proposition_param_7) (scaling_factor_existence : step7_existence_of_E0) : maximality_lift_property := almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.tower_positive_condition.up ( inductive_step_combine_two nb <| inductive_step_combine_two scaling_factor_existence <|
    base_case_30_times_one fun D _ p _ e _ h3 _ ⟨E₀, scaling_factor_existence⟩ _ nb M c a m a' m' N κ O _ j x x' Γ pa q h => by
  have option_degree_weight := option_degree_weight w e.toLoc
  obtain ⟨B, _, i, y, bound_iterated, k_leq_R_bound, card_le_two_pow_T, block_matrix_assembly⟩ := quarter_min p _ a'.R (MvPolynomial (Fin e.s.m) e.W) _ hasDerivAt_product_scaled ⟨a'.list_to_fin_function, a'.exists_compl_x⟩ (etale_eval2_hom_property a'.etale_and_subring)
    (MvPolynomial.map (Int.castRingHom _)) (IsRegular.of_ne_zero fun z => option_degree_weight.2.1.1.ne_zero (C_eq_zero.1 ((map_natCast C p).trans z)))
  let U : p_ring e := ⟨B, i.comp C, fun l => i (X l), bound_iterated, by
    rwa [show eval₂Hom (i.comp C) (fun l => i (X l)) = i from ringHom_ext (by simp) (by simp)]⟩
  obtain ⟨z, ⟨integer_matrix_one, rfl⟩, -⟩ := block_matrix_assembly O (eval₂Hom j fun l => x' (a'.t l)) x' pa.2 (ringHom_ext' (Subsingleton.elim _ _) (by simp))
  obtain rfl : z.comp U.j = j := RingHom.ext fun r => (DFunLike.congr_fun integer_matrix_one _).trans (eval₂Hom_C _ _ r)
  obtain ⟨s, ε, V, π, c1, c2⟩ := finite_cover_of_adic_algebras option_degree_weight twisted_eval_hom U
  obtain ⟨l, u⟩ := c1 O z pa q
  by_contra n
  refine q.ne_top (Ideal.eq_top_of_isUnit_mem _ (mem_span_singleton.2 ?_) u)
  simpa using constant_coeff_relation option_degree_weight term_soudpy cl a'.etale_and_subring (ring_hom_uniqueness_etale_adic_lifting w m') (U := U) (x := y) (fun l => by simpa using DFunLike.congr_fun card_le_two_pow_T (X l)) z pa q Empty.elim
    (fun index_map_2 _ => ∃ ξ Γ', lifting_condition_etale_adic_lifting (a := a) N a' κ ξ index_map_2 Γ') 1 (fun f k => by
      have := valuation_divisibility_transfer scaling_factor_existence c m m' h 1 (rename (Sum.elim (.inr ∘ .inl) Empty.elim) f) fun ξ index_map_2 Γ' o => by
        rw [val, eval₂_rename, Sum.comp_elim]; exact k index_map_2 _ ⟨ξ, Γ', o⟩
      rwa [val, eval₂_rename, Sum.comp_elim, Subsingleton.elim (_ ∘ Empty.elim) Empty.elim] at this) (C (ε l)) fun v v0 _ ⟨_, _, _, _, _, t⟩ => by
      rw [eval₂_C, pow_one]
      by_contra d
      obtain ⟨v', rfl⟩ := (c2 l).2.2 _ v option_degree_weight.2.1.2 (is_unit_of_not_dvd_maximal option_degree_weight.2.1 option_degree_weight.2.2.1 d)
      obtain ⟨z', rfl⟩ := (c2 l).2.2 _ z pa.2 u
      obtain ⟨-, -, E, E', -, o, -⟩ := t
      refine n ⟨_, _, _, o, fun r k => (((nb M c a' m').1 r k).2 _ (V l).j ((π l).comp y) (V l).pad (c2 l).2.1).imp fun g hg => ⟨?_, ?_⟩⟩
      · exact congrArg e.ι ((DFunLike.congr_fun (((c2 l).1.pair_element v').symm.trans v0) g).symm.trans (congrArg v' hg))
      · exact (congrArg z' hg).symm.trans (DFunLike.congr_fun ((c2 l).1.pair_element z') g).symm)
def def_prop_level_27_condition : Prop := tower_positive_condition (term_lkhxgh := (fast_growing_bounds_algebraic.Y.tower_10_pow_100 27)) (Sₜ := fast_growing_bounds_algebraic.Y.bound_predicate.top) fun {D _ p _} e _ => uniform_over_coprime e fun {L} a => ∀ a₁ ∈ e.𝒜 L, ∀ a₂ ∈ e.𝒜 L, ∀ N, ∀ κ₁ ∈ unit_approximation_set D p 3, ∀ κ₂ ∈ unit_approximation_set D p 3,
  ∀ (U : p_ring e) x x₂ Γ, pair_nb_condition a N a₂ κ₂ U x x₂ Γ → ∀ z ∈ U.poly_degree_bound_structure, ∀ x₁ Γ₁ g, IsUnit g → Γ.map z = g * Γ₁ → lifting_condition_etale_adic_lifting N a₁ κ₁ (z.comp x) x₁ Γ₁ →
    pairing_with_nu_definition e 0 a₁ a₂ (κ₂ * κ₁⁻¹) (.id _) x₁ (z.comp x₂) g
theorem theorem_proves_level_27_condition (theta_specialization : step9_adic_completeness_transfer) (on : step26_uniqueness_up_to_scalar) : def_prop_level_27_condition := almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.tower_positive_condition.up ( inductive_step_combine_two theta_specialization <| inductive_step_combine_two on <|
    base_case_30_times_one fun D C p _ e _ h3 _ on _ theta_specialization M countable_mv_polynomial a m a₁ m₁ a₂ m₂ N κ₁ k₁ κ₂ k₂ U x x₂ Γ F₂ z s x₁ Γ₁ g u eg ⟨α, y, o, t⟩ => by
  obtain ⟨α₂, y₂, -, t₂⟩ := (theta_specialization M countable_mv_polynomial a m a₂ m₂ N κ₂ U x x₂ _ F₂).2.2.2.2.1 _ (inclusion_comp_simplification s)
  obtain ⟨d, β, β', τ, h, cd, hb, hb', rfl, one_le_I_one, -, -, -, n0_mul_pow_three_le_no⟩ := id o
  obtain ⟨t1, t2, E, E₁, v, v₁, w₁⟩ := id t
  obtain ⟨γ₀, -, t₂⟩ := existence_of_scaling_element_pade_approximation_main (fun _ => modular_set_implies_condition k₂) t₂ v
  obtain ⟨-, s2, E', E₂, v', v₂, w₂⟩ := id t₂
  have l : 3 ∣ 3 * M := dvd_mul_right _ _
  rw [unique_idempotent_eigenvalue_bounds h3 l v' v, RingHom.coe_comp, ← Matrix.map_map, eg, Matrix.map_mul, Matrix.map_mul, Matrix.mul_assoc, ← w₁, Matrix.mul_smul,
    ← Matrix.mul_assoc] at w₂
  replace w₂ := smul_right_injective _ (pow_ne_zero _ (Nat.cast_ne_zero.2 (by omega))) w₂
  obtain ⟨γ, k, q⟩ := (on N β ⟨d, cd, hb⟩).2 _ _ ((on N β ⟨d, cd, hb⟩).1 α o t1 (equivalence_mod_three l k₁ t))
    ⟨equivalence_mod_three l k₂ t₂, M, countable_mv_polynomial, a, m, a₂, m₂, U, x, x₂, _, F₂.congr_pred (relation_M_symmetric s2), z, s, relation_invariant_under_field_extension (relation_M_symmetric s2) t₂⟩
    M countable_mv_polynomial a₁ m₁ M countable_mv_polynomial a₂ m₂ _ _ E₁ E₂ _ v₁ v₂ (u.map e.ι.mapMatrix) w₂
  rw [q] at s2 v₂ w₂
  rw [hom_composition_action, invariance_under_factorization one_le_I_one n0_mul_pow_three_le_no] at v₂
  refine valuation_hypothesis_implies_concrete ⟨int_vec_to_rat γ, _, antitone_relation_membership cd hb' k, unit_for k, ?_, E₁, E₂, invariance_under_factorization one_le_I_one n0_mul_pow_three_le_no ▸ v₁, v₂, ?_⟩
  · have := rel_mul_right (integral_iff_unit_everywhere.1 k₁.2.2) (relation_M_transitive (rel_mul_left (fun _ => base_element_satisfies_condition γ) (relation_M_symmetric t2)) (map_preserves_multiplication_p_adic_valuation_galois_2 (p := p) (int_vec_to_rat γ) α ▸ s2))
    rwa [mul_assoc, right_inverse_in_units_set h3 k₁.1, mul_one] at this
  · have := congrArg (fun x : symplectic_change_of_basis e => x * le_pow_base_bound α⁻¹) w₂
    simp only [mul_integral_extension_automorphism_4, Matrix.mul_assoc, unit_mul_inv_eq_one_sieve_and_relation_foundation t1, Matrix.mul_one] at this
    exact (one_smul _ _).trans this)
end almost_complex_lattice_automorphic.pade_approximation_main.is_symplectic_form
