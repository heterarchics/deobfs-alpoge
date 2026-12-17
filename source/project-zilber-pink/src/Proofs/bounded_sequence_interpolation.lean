import Proofs.homogeneous_eval_nonvanishing
import Proofs.ackermann_function_growth
import Proofs.homogeneous_ideal_approximation
import Proofs.ackermann_growth_bounds
import Proofs.approximation_relation_properties_2
import Proofs.torsion_lift_propagation

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.irreducible_triple_structure.nonvanishing_interpolation_bounds
open almost_complex_lattice_automorphic Matrix MvPolynomial fast_growing_bounds_algebraic.K
open matrix_quadratic_form_bounds (valid_params_probabilistic_independence_bounds)
open descent_approximation_framework.filtered_ring_approximation (equivariant_function_characterization_filtered_ring_approximation compatible_structure_canonical_family)
attribute [local irreducible] A
variable {F : ℕ → ℕ} {R a j : ℕ} {σ τ : Type}

theorem bound_A_by_F (g : fast_growing_structure F) (h : a ≤ A j R) (l : j ≤ 9 := by decide) : a ≤ F R := (gl_scaling_invariance.up h l).trans (g.le R)
theorem basis_eval_nonzero {α : Type} [derivation_basis_structure ℂ α] (l : 1 ≤ R) (i) : complex_invariance R fun x : α => derivation_basis_structure.e (K := ℂ) x i ≠ 0 := fun w x w' x' e h z =>
  h (P.rel (T := base_scale_factor) (P.co (P.approx_poly_identity l) i) (P.ring_hom_agreement_on_vanishing_elements (b := (0 : ℂ)) fun _ => tower_exp_and_integral_bounds.zero_bounded_tower_exp_and_integral_bounds l) w' x' w x (P.equiv_symm_derivation_property_equivalence e) z)
theorem product_of_bounded_sequences (B : growth_param_conditions R) {x : σ → ℂ} {y : τ → ℂ} (h : contraction_like_map R x) (h' : contraction_like_map R y) : contraction_like_map (A 1 R) fun i : σ × τ => x i.1 * y i.2 := by
  obtain ⟨x0, s, s0, h⟩ := h
  obtain ⟨y0_in_domain_X, t, t0, h'⟩ := h'
  obtain ⟨i, hi⟩ := Function.ne_iff.1 x0
  obtain ⟨k, hk⟩ := Function.ne_iff.1 y0_in_domain_X
  exact ⟨fun e => mul_ne_zero hi hk (congrFun e (i, k)), _, mul_ne_zero s0 t0, fun i => by
    rw [mul_mul_mul_comm]; exact elem_pred_monotone (tower_exp_and_integral_bounds.set_closed_under_mul_representation_galois_scaled_hom (h _) (h' _) (P.iterate_R_ge_two B)) (tower_exp_and_integral_bounds.iterated_map_bound_bounded_k B)⟩
theorem bounded_linear_combination_nonvanishing_interpolation_bounds {n m : ℕ} (B : growth_param_conditions R) (l : n ≤ R) {α : Matrix (Fin m) (Fin n) ℚ} {y z} (a : neighborhood_structure R α) (h : coordinate_integrality ℝ R y) (h' : coordinate_integrality ℝ R z) :
    coordinate_integrality ℝ (A 1 (A 1 (A 1 R))) (map_to_real_x α *ᵥ y + z) := fun i => by
  have u : vanishing_ideal_cone_geometry (A 1 (A 1 R)) (∑ k, (α i.1 k : ℝ) * y k) := elem_pred_monotone (tower_exp_and_integral_bounds.bounded_finsum ((Finset.card_fin n).le.trans (gl_scaling_invariance.base_three_property_automorphism_valuation_transfer l)) fun k _ =>
    elem_pred_monotone (tower_exp_and_integral_bounds.set_closed_under_mul_representation_galois_scaled_hom (P.algebraic_element_preserved_forward (Rat.castHom ℝ) (a i.1 k)) (h (k, ())) (P.iterate_R_ge_two B)) (tower_exp_and_integral_bounds.iterated_map_bound_bounded_k B)) (tower_exp_and_integral_bounds.iterated_map_bound_bounded_k (gl_scaling_invariance.tower_one_lower_bound B))
  have v : vanishing_ideal_cone_geometry (A 1 (A 1 R)) (z i.1) := elem_pred_monotone (h' i) (gl_scaling_invariance.base_three_property_automorphism_valuation_transfer (gl_scaling_invariance.base_three_property_automorphism_valuation_transfer le_rfl))
  exact elem_pred_monotone (tower_exp_and_integral_bounds.bounded_add_tower_exp_and_integral_bounds u v (P.iterate_R_ge_two (gl_scaling_invariance.tower_one_lower_bound (gl_scaling_invariance.tower_one_lower_bound B)))) (tower_exp_and_integral_bounds.iterated_map_bound_bounded_k (gl_scaling_invariance.tower_one_lower_bound (gl_scaling_invariance.tower_one_lower_bound B)))
section
variable [Fintype σ] [Fintype τ]
theorem rank_K_K_reaches_class_zero : to_lex_ordering ℂ (σ → ℂ) = Fintype.card σ := by
  unfold to_lex_ordering
  exact (Fintype.card_congr (β := σ × Unit) (Equiv.refl _)).trans (by simp)
theorem dimension_product_bound : to_lex_ordering ℂ ((σ → ℂ) × (τ → ℂ)) = Fintype.card σ + Fintype.card τ := by
  unfold to_lex_ordering
  exact (Fintype.card_congr (β := σ × Unit ⊕ τ × Unit) (Equiv.refl _)).trans (by simp)
theorem product_of_multilinear_properties (B : growth_param_conditions R) (l : Fintype.card σ + Fintype.card τ ≤ R) (l' : Fintype.card (σ × τ) ≤ R) {C : (σ → ℂ) → Prop}
    {Z : (σ × τ → ℂ) → Prop} (c : complex_invariance R C) (z : complex_invariance R Z) :
    complex_invariance (A 1 (A 1 R)) fun p : (σ → ℂ) × (τ → ℂ) => C p.1 ∧ (∃ i, p.2 i ≠ 0) ∧ Z fun i => p.1 i.1 * p.2 i.2 := by
  have n := dimension_product_bound.le.trans l
  have q_bracket_bound : hermitian_complex_structure ℂ R fun p : (σ → ℂ) × (τ → ℂ) => p.1 := fun i => P.approx_poly_identity (K := ℂ) (α := (σ → ℂ) × (τ → ℂ)) (P.iterate_R_ge_two B) (Sum.inl i)
  have pm_identity : hermitian_complex_structure ℂ (A 1 R) fun (p : (σ → ℂ) × (τ → ℂ)) (i : σ × τ) => p.1 i.1 * p.2 i.2 := fun i => by
    refine ⟨X (Sum.inl (i.1.1, ())) * X (Sum.inr (i.1.2, ())), tower_exp_and_integral_bounds.mv_poly_height_bound_mono (tower_exp_and_integral_bounds.mv_poly_height_bound_mul n (tower_exp_and_integral_bounds.variable_satisfies (P.iterate_R_ge_two B) _) (tower_exp_and_integral_bounds.variable_satisfies (P.iterate_R_ge_two B) _)
      (P.iterate_R_ge_two B)) (tower_exp_and_integral_bounds.iterated_map_bound_bounded_k B), fun p => ?_⟩
    rw [ev, map_mul, eval_X, eval_X]
    rfl
  have d1 := rho_fixes_matrix_kappa (P.approx_relation_comp n (rank_K_K_reaches_class_zero.le.trans ((Nat.le_add_right _ _).trans l)) (P.iterate_R_ge_two B) q_bracket_bound c) (gl_scaling_invariance.base_three_property_automorphism_valuation_transfer (j := 1) (tower_exp_and_integral_bounds.iterated_map_bound_bounded_k B))
  have d2 := rho_fixes_matrix_kappa (P.approx_relation_comp (gl_scaling_invariance.base_three_property_automorphism_valuation_transfer n) (gl_scaling_invariance.base_three_property_automorphism_valuation_transfer (rank_K_K_reaches_class_zero.le.trans l')) (P.iterate_R_ge_two (gl_scaling_invariance.tower_one_lower_bound B)) pm_identity (rho_fixes_matrix_kappa z (gl_scaling_invariance.base_three_property_automorphism_valuation_transfer le_rfl))) (tower_exp_and_integral_bounds.iterated_map_bound_bounded_k (gl_scaling_invariance.tower_one_lower_bound B))
  exact fun w p w' p' e h => ⟨d1 w p w' p' e h.1, h.2.1.imp fun i => basis_eval_nonzero (α := (σ → ℂ) × (τ → ℂ)) (P.iterate_R_ge_two (gl_scaling_invariance.tower_one_lower_bound (gl_scaling_invariance.tower_one_lower_bound B)))
    (Sum.inr (i, ()) : σ × Unit ⊕ τ × Unit) w p w' p' e,
    d2 w p w' p' e h.2.2⟩
end

theorem span_membership_set (approx_of_leq_R : main_approximation_statement_approximation_hypotheses_valuation_definitions) (int_to_real_matrix_map : matrix_vanishing_implication) (F : ℕ → ℕ) (g : fast_growing_structure F) : image_density_property F := fun D R Q B hB M w r θ l s bs v => by
  obtain ⟨⟨𝒯, b, one⟩, w_is_grade_zero, f_i_nonzero, -, full⟩ := bs
  have e_base_sequence : growth_param_conditions B := le_trans Q.sd.1 hB
  have n1 : D.n ≤ B := Q.sd.2.1.1.trans hB
  have L := subgroup_index_bound_monotone_in_ring (compatible_structure_canonical_family (D := D) l.1 l.2.1) (bound_A_by_F g (gl_scaling_invariance.nat_poly_bound_growth_bound_predicates (j := 1) e_base_sequence (gl_scaling_invariance.base_three_property_automorphism_valuation_transfer l.2.2) (gl_scaling_invariance.nat_poly_bound_growth_bound_predicates (j := 0) e_base_sequence (gl_scaling_invariance.base_three_property_automorphism_valuation_transfer n1) (gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements e_base_sequence (by decide)))))
  have u := eval_le_constant_bound g
  have double_submodule_via_product : B ≤ F (F B) := (u _).trans (u _)
  have h_snd_bound : F (F (F B)) ≤ F (F (F (F (F B)))) := (u _).trans (u _)
  have etale_lifting : growth_param_conditions (F (F B)) := le_trans e_base_sequence double_submodule_via_product
  have e1 : W.derivation_as_end D ≤ F (F B) := (Nat.div_le_self _ _).trans ((rank_le_width _).trans (n1.trans double_submodule_via_product))
  have e2 : w ≤ F (F B) := le_trans (by omega) double_submodule_via_product
  have D4_vec_mul_injective : F (F B) * (w + 1) ^ W.derivation_as_end D * (W.derivation_as_end D + 1) ^ W.derivation_as_end D ≤ A (3 + 1) (F (F B)) :=
    gl_scaling_invariance.filter_mul_step etale_lifting (gl_scaling_invariance.filter_mul_step (j := 2) etale_lifting (gl_scaling_invariance.base_three_property_automorphism_valuation_transfer le_rfl) (gl_scaling_invariance.nat_poly_bound_growth_bound_predicates (j := 1) etale_lifting (gl_scaling_invariance.ad (j := 0) etale_lifting (gl_scaling_invariance.base_three_property_automorphism_valuation_transfer e2) (gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements etale_lifting (by decide))) (gl_scaling_invariance.base_three_property_automorphism_valuation_transfer e1)))
      (gl_scaling_invariance.nat_poly_bound_growth_bound_predicates (j := 2) etale_lifting (gl_scaling_invariance.ad (j := 1) etale_lifting (gl_scaling_invariance.base_three_property_automorphism_valuation_transfer e1) (gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements etale_lifting (by decide))) (gl_scaling_invariance.base_three_property_automorphism_valuation_transfer e1))
  have Z := rho_fixes_matrix_kappa (int_to_real_matrix_map D (D.tag_of M) w (Fin r) θ (F (F B)) _ (F (F (F (F (F B))))) {y | main_structure_valuation_subgroup_factorization D (F (F (F (F B)))) y} (fun y h => h.1.1)
    (le_trans etale_lifting ((u _).trans h_snd_bound)) ((Fintype.card_fin r).le.trans (le_trans (by omega) (double_submodule_via_product.trans ((u _).trans h_snd_bound))))
    ((bound_A_by_F g D4_vec_mul_injective).trans h_snd_bound) le_rfl (fun i => equivariant_function_characterization_filtered_ring_approximation.2 (f_i_nonzero i)) (fun k n f => Q.dim (F B) (hB.le.trans (u _)) _ k n f L)
    (approx_of_leq_R D M w (Fin r) θ l.1 l.2.1 w_is_grade_zero ⟨f_i_nonzero, fun k f h => by
      obtain ⟨P, p, e⟩ := full k f h
      exact (hb p).imp fun C c y m => e y m ▸ c _⟩).2.1
    (fun y h => v _ (double_submodule_via_product.trans ((u _).trans (u _))) y h) fun j hj f sf h => Q.bounded_vanishing_extends (F (F (F B))) (hB.le.trans (double_submodule_via_product.trans (u _))) _ _
      (bound_A_by_F g (gl_scaling_invariance.filter_mul_step etale_lifting (gl_scaling_invariance.base_three_property_automorphism_valuation_transfer e2) (hj.trans D4_vec_mul_injective))) f (subgroup_index_bound_monotone_in_ring L ((u _).trans (u _))) sf h) ((bound_A_by_F g le_rfl).trans (iterate_monotone_in_steps g (j := 6) (k := 9) (by decide) B))
  rintro _ p _ p' e ⟨y, m, c, c0, rfl⟩
  obtain ⟨T, a, z⟩ := b.model.Z_F_family y m
  obtain ⟨t, rfl⟩ := Finset.card_eq_one.1 (one T a)
  rw [Finset.prod_singleton] at z
  have n : p' t ≠ 0 := basis_eval_nonzero (α := Fin r → ℂ) ((P.iterate_R_ge_two e_base_sequence).trans (iterate_monotone_in_steps g (j := 0) (k := 9) (by decide) B)) ((t, ()) : Fin r × Unit) _ _ _ _ e (mul_ne_zero c0 z)
  exact b.model.image p' (fun h => n (congrFun h t)) ⟨_, a, by rwa [Finset.prod_singleton]⟩
    (Z _ _ _ _ e fun j P q h => (theta_series_lie_algebra.hom_preserves_smul q _ _).trans (mul_eq_zero_of_right _ (h y m)))

theorem auxiliary_field_extension_bound_nonvanishing_interpolation_bounds (lv : almost_complex_lattice_automorphic.F.theta_abelian_variety_heights) (ho : good_tuple_structure_polynomial_representation_and_determinant_solvers.automorphic_function_algebra) (nu : good_tuple_structure_polynomial_representation_and_determinant_solvers.ackermann_growth_bounds_3) (cl : list_extension_existence) (F : ℕ → ℕ) (g : fast_growing_structure F) : combined_image_density_conclusion F :=
  fun ld cn D D' α z M' R sd h_mem l' sα sz mp M w w' r r' θ θ' Q l s bs bs' v v' => by
  obtain ⟨Γ, q, k, upper_bound_val, q0, mod_p_ring_hom, G⟩ := ld D D' α z M' R sd h_mem l' sα sz mp
  have C := cn D R Q R le_rfl M w r θ l (by omega) bs v
  obtain ⟨⟨𝒯, b, -⟩, w_is_grade_zero, f_i_nonzero, -, full⟩ := bs
  obtain ⟨⟨hl_bound, b', -⟩, -, h_f_zero_outside, -, -⟩ := bs'
  have iterated_schwartz_lemma_alg_closed := compatible_structure_canonical_family (D := D) l.1 l.2.1
  have proper_subgroup_existence : Γ.relIndex (D.tag_of M) ≠ 0 := fun e => upper_bound_val.2.1.ne' (Subgroup.relIndex_eq_zero_of_le_right iterated_schwartz_lemma_alg_closed.1 e)
  have m1 := (Subgroup.relIndex_le_of_le_right iterated_schwartz_lemma_alg_closed.1 upper_bound_val.2.1.ne').trans upper_bound_val.2.2
  have u := eval_le_constant_bound g
  have constant_times_variable := u R
  have triple_product_of_t_minus_one_is_zero : R ≤ F (F (F R)) := constant_times_variable.trans ((u _).trans (u _))
  have h_inv_pow6_lower : F (F (F R)) ≤ F (F (F (F (F (F R))))) := (u _).trans ((u _).trans (u _))
  have h_nonneg_product_40 : R ≤ F^[9] R := iterate_monotone_in_steps g (j := 0) (by decide) R
  have B : growth_param_conditions (F R) := le_trans sd.1 constant_times_variable
  have sign_form : ∀ {a j}, a ≤ F R → a ≤ A j (F R) := gl_scaling_invariance.base_three_property_automorphism_valuation_transfer
  have L : matrix_determinant_diophantine_approximation.filtration_pair D (Γ ⊓ D.tag_of M) (F (F R)) := ⟨inf_le_left.trans upper_bound_val.1, Nat.pos_of_ne_zero (Subgroup.relIndex_inf_ne_zero upper_bound_val.2.1.ne' iterated_schwartz_lemma_alg_closed.2.1.ne'),
    Subgroup.relIndex_inf_le.trans (bound_A_by_F g (gl_scaling_invariance.filter_mul_step (j := 2) B (sign_form upper_bound_val.2.2) (iterated_schwartz_lemma_alg_closed.2.2.trans (gl_scaling_invariance.nat_poly_bound_growth_bound_predicates (j := 1) B (sign_form (l.2.2.trans constant_times_variable))
      (gl_scaling_invariance.nat_poly_bound_growth_bound_predicates (j := 0) B (sign_form (sd.2.1.1.trans constant_times_variable)) (gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements B (by decide)))))))⟩
  obtain ⟨d, hd, D4_vec_mul_injective⟩ : ∃ d, 1 + (k * w' * Γ.relIndex (D.tag_of M) + w * (Γ.relIndex (D.tag_of M) * q)) ≤ d ∧ d ≤ A (3 + 1) (F R) :=
    ⟨_, le_rfl, gl_scaling_invariance.ad B (gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements B (by decide)) (gl_scaling_invariance.ad (j := 2) B (gl_scaling_invariance.filter_mul_step (j := 1) B (gl_scaling_invariance.filter_mul_step (j := 0) B (sign_form (by omega)) (sign_form (by omega))) (sign_form m1))
      (gl_scaling_invariance.filter_mul_step (j := 1) B (sign_form (by omega)) (gl_scaling_invariance.filter_mul_step (j := 0) B (sign_form m1) (sign_form (by omega)))))⟩
  have rr : Fintype.card (Fin r × Fin r') ≤ F R := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    exact bound_A_by_F g (gl_scaling_invariance.filter_mul_step (j := 0) sd.1 (gl_scaling_invariance.base_three_property_automorphism_valuation_transfer (by omega)) (gl_scaling_invariance.base_three_property_automorphism_valuation_transfer (by omega)))
  have Z := rho_fixes_matrix_kappa (cl _ (Fin r × Fin r') {y | main_structure_valuation_subgroup_factorization D (F (F (F R))) y} (fun y i => θ y i.1 * θ' (map_to_real_x α *ᵥ y + z) i.2) d
    (F (F (F (F (F (F R)))))) (le_trans sd.1 (triple_product_of_t_minus_one_is_zero.trans h_inv_pow6_lower)) (rr.trans ((u _).trans ((u _).trans h_inv_pow6_lower))) ((bound_A_by_F g D4_vec_mul_injective).trans ((u _).trans h_inv_pow6_lower))
    fun y h => (product_of_bounded_sequences (le_trans sd.1 (triple_product_of_t_minus_one_is_zero.trans ((u _).trans (u _)))) ((v _ triple_product_of_t_minus_one_is_zero y h).mono (u _)) (v' _ (triple_product_of_t_minus_one_is_zero.trans (u _)) _
      ⟨⟨mp.mem y h.1.1, commutant_map_algebraMap mp.lie mp.exists_commute h.1.2⟩, coordinate_integrality_monotone_in_ring (bounded_linear_combination_nonvanishing_interpolation_bounds (le_trans sd.1 triple_product_of_t_minus_one_is_zero) (sd.2.1.1.trans triple_product_of_t_minus_one_is_zero) (degree_bound_structure_monotone_in_ring sα triple_product_of_t_minus_one_is_zero) h.2 (coordinate_integrality_monotone_in_ring sz triple_product_of_t_minus_one_is_zero))
        (bound_A_by_F g (j := 1 + (1 + 1)) (by rw [gl_scaling_invariance.A_composition_law_bounded_growth_height_transcendence, gl_scaling_invariance.A_composition_law_bounded_growth_height_transcendence]))⟩)).mono (bound_A_by_F g le_rfl))
    ((bound_A_by_F g le_rfl).trans (iterate_monotone_in_steps g (j := 7) (k := 9) (by decide) R))
  have E := rho_fixes_matrix_kappa (product_of_multilinear_properties (le_trans sd.1 h_nonneg_product_40) (by rw [Fintype.card_fin, Fintype.card_fin]; omega)
    (rr.trans (iterate_monotone_in_steps g (j := 1) (by decide) R)) C Z)
    ((bound_A_by_F g gl_scaling_invariance.A_composition_law_bounded_growth_height_transcendence.le).trans ((Function.iterate_succ_apply' F 9 R).ge.trans (iterate_monotone_in_steps g (k := 99) (by decide) R)))
  rintro _ p _ ⟨p₁, p₂⟩ e ⟨y, m, c, c', c0, c1, rfl⟩
  obtain ⟨⟨x, hx, t, t0, rfl : p₁ = _⟩, n, h⟩ := E _ _ _ _ e ⟨⟨y, m, c, c0, rfl⟩,
    Function.ne_iff.1 (smul_ne_zero c1 (b'.model.ne _ (mp.mem y m))), fun j hj P hP h => by
      obtain ⟨G, -, g1, g2⟩ := G {y} (by simpa using m)
      have s := bivariate_homogeneous_eval_in_submodule (S := submodule_from_subgroup_and_condition (Γ ⊓ D.tag_of M) (w * (j * q) + k * (w' * j))) (a := θ) (b := fun y => θ' (map_to_real_x α *ᵥ y + z))
        (g := fun x => G x ^ (w' * j)) (fun P₁ P₂ h₁ h₂ =>
          have a := homogeneous_mv_poly_bound f_i_nonzero h₁ rfl
          have a' := equivariant_function_characterization_filtered_ring_approximation.1 (g2 (w' * j) _ (homogeneous_mv_poly_bound h_f_zero_outside h₂ (by ring)))
          ⟨mul_mem (s := good_tuple_structure_polynomial_representation_and_determinant_solvers.product_height D) a.1 a'.1, fun γ u y v => (congrArg₂ (· * ·) (a.2 γ u.2 y v) (a'.2 γ u.1 y v)).trans
            ((mul_mul_mul_comm _ _ _ _).trans (congrArg (· * _) (pow_add _ _ _).symm))⟩) (hP.pow q)
      have commutator_prop_imp := hj.trans D4_vec_mul_injective
      have := Q.bounded_vanishing_extends (F (F R)) (constant_times_variable.trans (u _)) _ _ (bound_A_by_F g (gl_scaling_invariance.ad (j := 6) B (gl_scaling_invariance.filter_mul_step (j := 5) B (sign_form (by omega)) (gl_scaling_invariance.filter_mul_step B commutator_prop_imp (sign_form (by omega))))
        (gl_scaling_invariance.filter_mul_step (j := 5) B (sign_form (by omega)) (gl_scaling_invariance.filter_mul_step B (sign_form (by omega)) commutator_prop_imp)))) _ L (equivariant_function_characterization_filtered_ring_approximation.2 s)
        (fun x a => by simp only [map_pow, h x a, zero_pow q0.ne', mul_zero]) y m
      rw [mul_eq_zero, map_pow, or_iff_right (pow_ne_zero _ (g1 y (Finset.mem_singleton_self y)))] at this
      exact (congrArg (eval · P) (funext fun i => mul_mul_mul_comm _ _ _ _)).trans
        ((theta_series_lie_algebra.hom_preserves_smul hP (c * c') _).trans (mul_eq_zero_of_right _ ((pow_eq_zero_iff q0.ne').1 this)))⟩
  obtain ⟨γ, hγ, s', s0, rfl⟩ := conjugate_sandwich_eq_id lv ho nu (t := fun y => θ' (map_to_real_x α *ᵥ y + z)) (k := k * w') proper_subgroup_existence w_is_grade_zero q0
    (fun y m => b'.model.ne _ (mp.mem y m)) full (fun Ξ a => (G Ξ a).elim fun G h => ⟨fun y => G y ^ w', fun y m =>
      pow_ne_zero _ (h.2.1 y m), fun P p => equivariant_function_characterization_filtered_ring_approximation.1 (h.2.2 w' _ (homogeneous_mv_poly_bound h_f_zero_outside p (mul_comm _ _)))⟩) hx
    (smul_ne_zero t0 (b.model.ne x hx)) (u := p₂) (Function.ne_iff.2 n) fun P p a => h _ hd P p fun y m => a y m.1.1
  obtain ⟨ρ, product_triple_homomorphism, h_rho_3⟩ := (b.sep x hx _ (good_tuple_structure_polynomial_representation_and_determinant_solvers.group_action_preserves_subset lv hγ hx)).2 ⟨γ, hγ, rfl⟩
  exact ⟨_, good_tuple_structure_polynomial_representation_and_determinant_solvers.group_action_preserves_subset lv hγ hx, _, s', mul_ne_zero t0 (inv_ne_zero product_triple_homomorphism), s0, by rw [h_rho_3, mul_smul, inv_smul_smul₀ product_triple_homomorphism]⟩
end fast_growing_bounds_algebraic.irreducible_triple_structure.nonvanishing_interpolation_bounds
