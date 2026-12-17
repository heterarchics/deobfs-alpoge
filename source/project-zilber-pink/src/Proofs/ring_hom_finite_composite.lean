import Proofs.field_extension_height_bounds
set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.bounded_field_degree_framework.algebraic_closure_coefficient_map
open MvPolynomial almost_complex_lattice_automorphic almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2 almost_complex_lattice_automorphic.transfer_data_structure_lie_adjugation_intertwining tower_exp_and_integral_bounds NumberField

variable {σ τ : Type} [Fintype σ] [Fintype τ] {R R' : ℕ}
theorem ring_homomorphism_finite_composite (omega_matrix_def : K.tensor_ranking_instance_1) {B : Type} [CommRing B] {f : σ → B} {υ : τ → B} (b : growth_param_conditions R) (r : Fintype.card σ ≤ R) (z : C.valuation_subring_compatibility_p_adic_valuation_galois_3 R υ)
    (e : ∀ l, C.bounded_by_iterated R υ (f l)) (x : B →+* ℂ) (proper_subgroup_existence : {y : B →+* ℂ | y ∘ f = x ∘ f}.Finite) : triangular_group_structure ℂ (A 2 R) (x ∘ f) (x ∘ υ) := by
  choose P p1 p2 using e
  have k : ∀ x : B →+* ℂ, height_growth_structure P (x ∘ f) (x ∘ υ) := fun x => funext fun l =>
    ((congrArg x (p2 l)).trans (comp_aeval_apply υ x.toIntAlgHom (P l)) : x (f l) = aeval (x ∘ υ) (P l))
  have u : ∀ {a a' b}, height_growth_structure P a b → height_growth_structure P a' b → a = a' := fun h h' => Eq.trans h (Eq.symm h')
  have c : {b : τ → ℂ | (∃ x : B →+* ℂ, b = x ∘ υ) ∧ height_growth_structure P (x ∘ f) b}.Countable := ((proper_subgroup_existence.image fun y : B →+* ℂ => y ∘ υ).subset
    fun b h => h.1.elim fun y e => ⟨y, u (e ▸ k y) h.2, e.symm⟩).countable
  exact ((omega_matrix_def (σ → ℂ) (τ → ℂ) R b (card_bound_implies_dim_bound r) (card_bound_implies_dim_bound z.1) _ (aeval_preserves_definable b z.2.2 p1) () (x ∘ f) (x ∘ υ) ⟨⟨x, rfl⟩, k x⟩).2 c).1

theorem special_mu_set (omega_matrix_def : K.tensor_ranking_instance_1) : hodge_locus_property := fun _ _ _ _ _ g R _ b r _ _ _ z e x => 
  algebraic_degree_monotone_algebraic_closure_and_lie_algebra (R := A 2 R) (R' := A 4 R) (ring_homomorphism_finite_composite omega_matrix_def b ((Fintype.card_fin _).trans_le r) z e x (box_sum_over_finite_set g _)) (tower_exp_and_integral_bounds.tower_index_monotone (k := 2) (l := 4) (by omega) R)
end fast_growing_bounds_algebraic.bounded_field_degree_framework.algebraic_closure_coefficient_map
