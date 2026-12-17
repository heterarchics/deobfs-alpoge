import Proofs.valuation_transfer_reindexing
set_option autoImplicit false

namespace transcendence_main_conjectures.valuation_approx_bounds.C
open derivation_approximation_framework derivation_approximation_framework.valuation_transfer_reindexing IntermediateField Set transcendence_bounded_freeness.dual_pair_separation.J reduction_valuation_roth Submodule Filter derivation_approximation_framework.dvr_transcendence_basis_embedding.field_lifting_and_implicit_function
open transcendence_bounded_freeness.char_zero_reduction_valuation (good_ring def_bounded_approximation_arrays_2 GoodValuationFamily)
open special_subvariety_dynamical_conjectures (dual_algebraic_closure_Q)
theorem valuation_derivation_transfer_2 (valuation_extension_property_instance : derivation_approximation_framework.valuation_extension_property_derivation_approximation_framework) (height_function_diameter_properties_from_analyticity : derivation_approximation_framework.height_function_diameter_properties_derivation_approximation_framework) (lim : derivation_approximation_framework.degree_preservation_embedding) (hres : derivation_approximation_framework.residue_field_transfer_property) {L S σ σ' : Type} [Field L] [Field S] [Algebra dual_algebraic_closure_Q L]
    [Algebra dual_algebraic_closure_Q S] [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ'] {O : ValuationSubring L} {φ : O →+* S} {i : σ}
    (ε : {j // j ≠ i} ≃ σ') {u : σ → L} {E : σ → Derivation dual_algebraic_closure_Q L L} {w : σ' → S} {Δ : σ' → Derivation dual_algebraic_closure_Q S S} (value_group_s : Function.Surjective φ)
    (lo : IsLocalHom φ) (cs : ∀ c : dual_algebraic_closure_Q, reduction_structure_residue_map_module_structure φ (algebraMap dual_algebraic_closure_Q L c) (algebraMap dual_algebraic_closure_Q S c)) (f : tangent_space_structure u E) (monomial_weight : transcendence_basis_special_element dual_algebraic_closure_Q O u i) (un : uniform_random_variable O (u i))
    (hw : ∀ j, reduction_structure_residue_map_module_structure φ (u j.1) (w (ε j))) (f' : tangent_space_structure w Δ) {v : σ' → S} {P : MvPolynomial σ' dual_algebraic_closure_Q} {A : S} {n r : ℕ} {g η : L} (z : wronskian_det_derivation_valuation_bounds_6 Δ v ≠ 0)
    (n0 : 0 < n) (fin_n_vector : r % n = 1 % n) {γ : σ' →₀ ℕ} (hγ : γ ∈ P.support) (hg : reduction_structure_residue_map_module_structure φ g ((A * ∏ i, v i) ^ n))
    (hη : reduction_structure_residue_map_module_structure φ (u i * η) ((A * ∏ i, v i) ^ r * MvPolynomial.aeval v P / (∏ i, v i ^ (γ i + 1)) * wronskian_det_derivation_valuation_bounds_6 Δ v)) :
    ∃ m, reduction_structure_residue_map_module_structure φ (u i * m) (A * wronskian_det_derivation_valuation_bounds_6 Δ v) ∧ ∀ U, derivation_on_ideal_derivation_extension_algebraic dual_algebraic_closure_Q U → ∀ β ≠ (0 : L), U.valuation g < U.valuation β ^ n ∨
      U.valuation g ≤ U.valuation β ^ n ∧ cone_small_valuation E U 1 η (U.valuation β ^ r) → cone_small_valuation E U 1 m (U.valuation β) := by
  obtain ⟨W, red⟩ := transcendence_bounded_freeness.char_zero_reduction_valuation.char_zero_algebraic_extension (k := dual_algebraic_closure_Q)
  have := m_theorem f.fg
  have := m_theorem f'.fg
  obtain ⟨M, quadratic_form_expr, kernel_induced_distance, -, l⟩ := lim W red L σ u n r _ _ n0 (fg_span_singleton g) (fg_span_singleton η) E f
  obtain ⟨d, valuation_subring_from_family, -⟩ := valuation_extension_property_instance dual_algebraic_closure_Q L f.fg σ O u i monomial_weight
  have over_spec_of : ∀ a b, a * b ∈ O → ∀ b' ∈ span dual_algebraic_closure_Q {b}, a * b' ∈ O := fun a b m b' q => by
    obtain ⟨c, rfl⟩ := mem_span_singleton.1 q
    rw [mul_smul_comm, Algebra.smul_def]
    exact mul_mem (d.2 c) m
  have h_aeval_in_o : ∀ m ∈ M, u i * m ∈ O := fun m q => valuation_log_sup height_function_diameter_properties_from_analyticity f d monomial_weight un (l O d 0 _ (inv_ne_zero un.1) (.inl ⟨1, by
    rw [map_inv₀]
    exact one_lt_pow₀ ((one_lt_inv₀ ((Valuation.pos_iff _).2 un.1)).2 un.2.1) n0.ne', bound_span ⟨u, valuation_subring_from_family, ((O.valuation_le_one_iff g).2 hg.1).trans_eq
      (by rw [mul_zero, pow_zero, one_mul])⟩ d.2⟩) m q)
  obtain ⟨N, fN, hN⟩ := mapped_sub cs quadratic_form_expr h_aeval_in_o
  have derivation_valuation_product_estimate := hres W red L σ u n r _ _ n0 (fg_span_singleton g) (fg_span_singleton η) S O i φ (w ∘ ε) M monomial_weight un value_group_s lo cs hw quadratic_form_expr
      (fun b q => one_mul b ▸ over_spec_of 1 g (mul_mem (one_mem O) hg.1) b q) (fun b q => by
        obtain ⟨a, p, a', p', rfl⟩ := Submodule.mem_sup.1 q
        rw [mul_add]
        exact add_mem (over_spec_of _ _ hη.1 a p) (h_aeval_in_o a' p')) kernel_induced_distance
  obtain ⟨m, q, e⟩ := (hN _).1 (derivation_membership_criterion_valuation_transfer_reindexing (A := A) (h := v) (U := sub_of_unit φ ((u i * ·) '' M)) (G := span dual_algebraic_closure_Q (sub_of_unit φ (span dual_algebraic_closure_Q {g} : Submodule dual_algebraic_closure_Q L)))
    (H := span dual_algebraic_closure_Q (sub_of_unit φ ((u i * ·) '' (span dual_algebraic_closure_Q {η} : Submodule dual_algebraic_closure_Q L)))) red f' fN
    (fun b ⟨a, ⟨m, q, e⟩, e'⟩ => (hN b).2 ⟨m, q, h_aeval_in_o m q, (congrArg φ (Subtype.ext e)).trans e'⟩)
    (property_under_equivariant_reindexing ε derivation_valuation_product_estimate) z n0 fin_n_vector hγ (subset_span ⟨⟨g, hg.1⟩, mem_span_singleton_self g, hg.2⟩)
    (subset_span ⟨⟨_, hη.1⟩, ⟨η, mem_span_singleton_self η, rfl⟩, hη.2⟩))
  have z0 : ∀ (U : ValuationSubring L) (γ : U.ValueGroup), U.valuation g ≤ γ → cone_small_valuation E U (n * 0) g γ := fun U γ x =>
    ⟨0, fun _ => zero_mem U, by rwa [mul_zero, pow_zero, mul_one]⟩
  exact ⟨m, e, fun U entrywise_differentiability_quadratic_form_factorization β h_beta_3 x => l U entrywise_differentiability_quadratic_form_factorization 0 β h_beta_3 (x.imp (fun x => ⟨_, x, bound_span (z0 U _ le_rfl) entrywise_differentiability_quadratic_form_factorization.2⟩)
    fun x => ⟨bound_span (z0 U _ x.1) entrywise_differentiability_quadratic_form_factorization.2, bound_span x.2 entrywise_differentiability_quadratic_form_factorization.2⟩) m q⟩

end transcendence_main_conjectures.valuation_approx_bounds.C
