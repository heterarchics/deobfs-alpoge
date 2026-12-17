import Proofs.bounded_complex_property
import Proofs.poly_unit_conjugate
import Proofs.bounded_predicate_tower

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.K.dependence_transfer
open MvPolynomial fast_growing_bounds_algebraic.tower_exp_and_integral_bounds

theorem scaling_factor_existence (K : Type) [Field K] : is_pull_family K fun α β _ _ R => ∀ (a : α) (b : β), coordinate_integrality K R a → triangular_group_structure K R a b → coordinate_integrality K (A 1 R) b := by
  intro α β _ _ R g n _ a b h r j
  obtain ⟨P, s, e, t, e'⟩ := r j
  have l : R + 2 ≤ nat_poly_bound_growth_bound_predicates R := (Nat.le_mul_self _).trans (sq_le_pow_three R)
  have q := valuation_bind (σ := Unit) (τ := derivation_basis_structure.ι K α ⊕ Unit) (R := nat_poly_bound_growth_bound_predicates R) (f := Sum.elim (fun i => C (derivation_basis_structure.e (K := K) a i)) X) (T := P)
    (by simp; omega) (by unfold to_lex_ordering at n; simp; omega) (by omega)
    (Sum.forall.2 ⟨fun i => constant_polynomial_valuation (denominator_monotone (h i) (power_ge_self R)), variable_satisfies (by omega)⟩) (mv_poly_height_bound_mono s (power_ge_self R))
  obtain ⟨p, p1, p2, two_pow_le_ack_three⟩ := teichm_ller_lift (bind₁ (Sum.elim (fun i => C (derivation_basis_structure.e (K := K) a i)) X) (P : MvPolynomial (derivation_basis_structure.ι K α ⊕ Unit) K))
  have v : ∀ u : K, p.eval u = ev (a, u) P := fun u => (two_pow_le_ack_three u).trans ((eval₂Hom_bind₁ _ _ _ _).trans
    (congrArg (eval₂Hom _ · P) (funext (Sum.forall.2 ⟨fun i => eval₂Hom_C _ _ _, fun i => eval₂Hom_X' _ _ _⟩))))
  have := root_of_bounded_poly_bounded ((show 2 ≤ nat_poly_bound_growth_bound_predicates R by omega).trans (R_le_iterated_F 28 _)) (fun z => e' (by rw [← v, z, Polynomial.eval_zero])) (p1.trans q.1)
    (fun i => p2 i ▸ q.2 _) ((v _).trans e)
  rw [← Function.iterate_add_apply, ← Function.iterate_succ_apply] at this
  exact denominator_monotone this (iterated_map_bound_bounded_k g)
theorem replace_form {R : ℕ} {z : ℂ} (l : 2 ≤ R) (h : vanishing_ideal_cone_geometry R z) : vanishing_ideal_cone_geometry (nat_poly_bound_growth_bound_predicates^[4] (nat_poly_bound_growth_bound_predicates^[4] R)) z.re :=
  height_of_map_injective Complex.ofRealHom ((real_part_via_conjugate z).symm.subst (motive := vanishing_ideal_cone_geometry _) (set_closed_under_mul_representation_galois_scaled_hom (bounded_add_tower_exp_and_integral_bounds h (algebraic_element_preserved_forward _ h) l)
    (denominator_monotone (property_preserved_under_inverse (alpha_k_is_integer (by simpa using Int.ofNat_le.2 l) (by omega))) (R_le_iterated_F 4 R)) (l.trans (R_le_iterated_F 4 R))))
theorem bounded_field_operations_property_holds : bounded_field_operations := ⟨scaling_factor_existence ℂ, scaling_factor_existence ℝ, fun R z g => by
  have l : 2 ≤ R := by unfold growth_param_conditions at g; omega
  have i : vanishing_ideal_cone_geometry R Complex.I := ideal_elements_square_zero l
  refine ⟨fun h => Fin.forall_fin_two.2 ⟨?_, ?_⟩, fun h => ?_⟩
  · have := replace_form l h
    rw [← Function.iterate_add_apply] at this
    exact denominator_monotone this (iterated_map_bound_bounded_k g)
  · have := replace_form (l.trans (R_le_iterated_F 4 R)) (set_closed_under_mul_representation_galois_scaled_hom h (algebraic_element_preserved_forward (starRingEnd ℂ) i) l)
    rw [← eval_eq_one_and_congruence, ← Function.iterate_add_apply, ← Function.iterate_add_apply] at this
    exact denominator_monotone this (iterated_map_bound_bounded_k g)
  · have := bounded_add_tower_exp_and_integral_bounds (denominator_monotone (algebraic_element_preserved_forward Complex.ofRealHom (h (0 : Fin 2))) (R_le_iterated_F 4 R))
      (set_closed_under_mul_representation_galois_scaled_hom (algebraic_element_preserved_forward Complex.ofRealHom (h (1 : Fin 2))) i l) (l.trans (R_le_iterated_F 4 R))
    rw [← Function.iterate_add_apply] at this
    exact denominator_monotone ((Complex.re_add_im z).subst (motive := vanishing_ideal_cone_geometry _) this) (iterated_map_bound_bounded_k g)⟩

end fast_growing_bounds_algebraic.K.dependence_transfer
