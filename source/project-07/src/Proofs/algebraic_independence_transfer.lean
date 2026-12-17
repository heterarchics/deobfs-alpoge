module
public import Proofs.alg_indep_transfer

@[expose] public section

namespace bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.algebraic_independence_transfer_2
open MvPolynomial bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.height_bound_framework_2 bounded_height_framework.V.height_bound_framework_2.recursive_height_bound_chain

private theorem approximation_monotone_in_degree_approximation_ring_operations {g g' : ℕ} {τ K : Type} [CommRing K] {y : τ → K} {x : K} (h : g ≤ g')
    (hx : bounded_dependence_with_constant g y x) : bounded_dependence_with_constant g' y x := by
  unfold bounded_dependence_with_constant has_small_degree_annihilator at hx ⊢
  obtain ⟨H, hH, hb, he⟩ := hx
  exact ⟨H, hH, ⟨hb.1.trans h, hb.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩, he⟩

theorem under_hypotheses_algebraic_independence_transfer_2 (above : pderiv_substitution) (closure : subfield_closure_full) (sizes : main_transcendence_implication_algebraic_independence_transfer_2)
    (indep : algebraic_independence_transfer_algebraic_independence_transfer_2) (sz_and_ratio_bounds : algebraic_generators_property) (deriv : kernel_intermediate_field_2) (h_cubic_diophantine_bound : finite_set_domain_bound_properties)
    (basis : algebraicity_preservation_2) (adjoin_subalgebra : transcendence_data_construction) (h_jacobian : Field.transcendence_data_diophantine_approximation_framework_2.transcendence_basis_criterion_transcendence_criterion_and_jacobian) :
    lift_preserves_height_bound_height_bound_descent_and_lift := by
  intro dual lift etale G G' hL f_is_additive X g τ _ ω S c hX hτ hS h_growth_lower_bound_2
  obtain ⟨h_extra_17, hT, a, ha⟩ := h_growth_lower_bound_2
  have hp : ∀ k, X.y k ∈ X.z.A := by
    rintro (k | i)
    · exact X.mem.1 _
    · exact X.mem.2.2 _
  obtain ⟨K', _, _, x', z', hloc, complex_sign_to_zmod2, hx', heq, hind, htop⟩ :=
    lift X.K ℚ (Fin X.m ⊕ Fin X.s) (S.γ ⊕ τ) X.z X.y (free_variable_finset X S a) (constraint_polynomial_algebraic_independence_transfer_2 X S a) (Sum.elim c ω) hp
      (closure X g hX) (above X τ ω S c a h_extra_17 hT ha)
  have : CharZero K' := charZero_of_injective_algebraMap (algebraMap X.K K').injective
  have hs : X.s ≤ g := by
    have := hX.card_le
    simp only [Fintype.card_sum, Fintype.card_fin] at this
    omega
  obtain ⟨hU, cubic_diophantine_bound_for_helper_fn⟩ := sizes etale G f_is_additive.2.2.2.2.2.2.2.2.2.1 X g τ ω S c a K' x' z' (by omega) hS h_extra_17 hT ha
    complex_sign_to_zmod2 hx' heq
  have fiber_product_construction : ∀ b, 3 * b ≤ G b := fun b => by
    have h1 : (b + 2) ^ 2 ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 := hL.1.2 b
    nlinarith
  have bound_monotone_exponent : ∀ m b, b ≤ G^[m] b := by
    intro m
    induction m with
    | zero => intro b; rfl
    | succ m ih =>
      intro b
      rw [Function.iterate_succ_apply']
      exact (ih b).trans (by have := fiber_product_construction (G^[m] b); omega)
  have hle : G (3 * g) ≤ G' g :=
    calc G (3 * g) ≤ G^[2] g := hL.1.1 (by have := fiber_product_construction g; simpa using this)
      _ ≤ G^[97] (G^[2] g) := bound_monotone_exponent 97 _
      _ = G^[99] g := (Function.iterate_add_apply G 97 2 g).symm
      _ ≤ G' g := hL.2 g
  have z_sub_x_ne_zero : 8 * g ≤ G' g := by have := fiber_product_construction (3 * g); omega
  have hb := basis h_jacobian indep sz_and_ratio_bounds h_cubic_diophantine_bound X g (G' g) τ S a K' x' hX hT (fun k => (ha k).1) heq hind htop
    (fun j => approximation_monotone_in_degree_approximation_ring_operations hle (hU j)) (fun l => approximation_monotone_in_degree_approximation_ring_operations hle (cubic_diophantine_bound_for_helper_fn l))
  exact adjoin_subalgebra dual indep deriv h_cubic_diophantine_bound X g (G' g) τ ω S c a K' x' z' hX hτ hS z_sub_x_ne_zero hT ha hloc complex_sign_to_zmod2 hx' heq hind htop
    (fun l => approximation_monotone_in_degree_approximation_ring_operations hle (cubic_diophantine_bound_for_helper_fn l)) hb

end bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.algebraic_independence_transfer_2
