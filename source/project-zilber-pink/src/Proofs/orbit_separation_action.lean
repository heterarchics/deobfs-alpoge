import Proofs.automorphic_forms_symplectic

set_option autoImplicit false
namespace automorphic_forms.prop_canonical_bound
open Matrix automorphic_forms.sl2_triple_structure_analytic_structural_axioms Set
open matrix_quadratic_form_bounds hiding ring_like_structure_on_relation is_irreducible_component_irreducible_component_dimension_3 irreducible_chain_indices dim codimension_irreducible_component_dimension_3 is_maximal_irreducible_in finite_witness_set finite_cover_exists_irreducible_component_dimension_3 eval_family_on_support schneider_transcendence_height modular_form_structure smooth_decay_condition
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ} {𝔥 : Lie g} {G : Type} [Group G] {a : G → triplet_structure g → triplet_structure g} {j : G → triplet_structure g → ℂ} {w : ℕ}

theorem good_filter (l1 : inverse_sq_list) (d : theta_structure_torus_fourier_theta_series 𝔥 a j w) {τ : triplet_structure g} (h : τ ∈ h_omega_set 𝔥) : good_sequence_properties 𝔥 τ :=
  ⟨h.1, d.sp, h.2.elim fun Y u => (((l1 g).1 τ h.1).2.2.2.2 Y).1 u.2 ▸ u.1⟩

theorem separation_property_iff {A : Type} {X W : Set A} {𝓕 : Set (A → ℂ)} :
    ring_like_structure_on_relation X 𝓕 W ↔ W ⊆ X ∧ ∀ τ ∈ X, τ ∉ W → ∃ f ∈ 𝓕, f τ ≠ 0 ∧ ∀ σ ∈ W, f σ = 0 :=
  ⟨fun ⟨T, t, e⟩ => ⟨fun _ u => (e.subset u).1, fun τ h n => by_contra fun c => n (e.superset ⟨h, fun f hf =>
    by_contra fun u => c ⟨f, t hf, u, fun σ v => (e.subset v).2 f hf⟩⟩)⟩,
  fun ⟨h1, h2⟩ => ⟨{f ∈ 𝓕 | ∀ σ ∈ W, f σ = 0}, fun _ u => u.1, Set.ext fun τ => ⟨fun u => ⟨h1 u, fun f v => v.2 τ u⟩,
    fun u => by_contra fun n => (h2 τ u.1 n).elim fun f v => v.2.1 (u.2 f ⟨v.1, v.2.2⟩)⟩⟩⟩

theorem map_mul_distrib (d : theta_structure_torus_fourier_theta_series 𝔥 a j w) (δ γ : G) {τ : triplet_structure g} (h : τ ∈ h_omega_set 𝔥) : a (δ * γ) τ = a δ (a γ τ) :=
  (((d.mul τ h).2 γ).2 δ).1
theorem action_closes_on_set (d : theta_structure_torus_fourier_theta_series 𝔥 a j w) (γ : G) {τ : triplet_structure g} (h : τ ∈ h_omega_set 𝔥) : a γ τ ∈ h_omega_set 𝔥 := ((d.mul τ h).2 γ).1
theorem inverse_preserves_normality (d : theta_structure_torus_fourier_theta_series 𝔥 a j w) (γ : G) {τ : triplet_structure g} (h : τ ∈ h_omega_set 𝔥) : a γ⁻¹ (a γ τ) = τ := by
  rw [← map_mul_distrib d _ _ h, inv_mul_cancel, (d.mul τ h).1]
theorem action_inverse_right_group_action_orbit_separation (d : theta_structure_torus_fourier_theta_series 𝔥 a j w) (γ : G) {τ : triplet_structure g} (h : τ ∈ h_omega_set 𝔥) : a γ (a γ⁻¹ τ) = τ := by
  rw [← map_mul_distrib d _ _ h, mul_inv_cancel, (d.mul τ h).1]
theorem orbit_stabilizer_invariance_iff (d : theta_structure_torus_fourier_theta_series 𝔥 a j w) {Γ : Subgroup G} {W : Set (triplet_structure g)} (h : W ⊆ h_omega_set 𝔥) :
    theta_image_set a Γ W = W ↔ ∀ γ ∈ Γ, ∀ τ ∈ W, a γ τ ∈ W :=
  ⟨fun e γ u τ v => e.subset ⟨γ, u, τ, v, rfl⟩, fun e => Subset.antisymm (fun _ ⟨γ, u, τ, v, x⟩ => x ▸ e γ u τ v)
    fun τ v => ⟨1, Γ.one_mem, τ, v, (d.mul τ (h v)).1.symm⟩⟩

theorem tendsto_pow_zero_of_eps (l1 : inverse_sq_list) (lie_algebra_decomp : axiom_dimension_formula) (unit_shift_lemma : F.base_case_prop) : prop_implication_canonical_bound := by
  intro matrix_int_to_zmod construct_lattice_data symplectic_period_domain_finite_index_correspondence p_adic_norm_formula g 𝔥 G _ a j w G₀ M 𝒯 st Γ hΓ W
  classical
  have d := st.exists_decomposition
  refine ⟨fun h => ?_, fun ⟨h, hs⟩ => ?_⟩ <;> obtain ⟨h1, h2⟩ := separation_property_iff.1 h
  · refine ⟨separation_property_iff.2 ⟨h1, fun τ hτ n => ?_⟩, (orbit_stabilizer_invariance_iff d h1).2 fun γ u τ v => by_contra fun n => ?_⟩
    · obtain ⟨f, ⟨k, f1⟩, f2, l_fixes_vector_c⟩ := h2 τ hτ n
      obtain ⟨-, -, c, c', η, -, -, -, -, -, hB⟩ := st.compatible_structure_canonical_family
      obtain ⟨T, t1, t2⟩ := hB.Z_F_family τ hτ.1
      obtain ⟨e, b, e0, r⟩ := construct_lattice_data g 𝔥 G a j w G₀ M 𝒯 st f ⟨k, f1.holo, fun γ u => f1.inv γ (hΓ u), f1.grow_function⟩ T t1
      obtain ⟨fiber_norm_scaling, e1, -⟩ := (lie_algebra_decomp g τ).2.1 𝔥 (good_filter l1 d hτ)
      have c := matrix_int_to_zmod g M 𝒯 st.compatible_structure_canonical_family 𝔥 τ fiber_norm_scaling b _ (e1 ▸ r)
      rw [← e1] at c
      obtain ⟨f', u1, double_submodule_via_product, triple_product_of_t_minus_one_is_zero⟩ := (separation_property_iff.1 c).2 τ hτ fun u => mul_ne_zero t2 (pow_ne_zero e f2) u.2
      exact ⟨f', u1, double_submodule_via_product, fun σ v => triple_product_of_t_minus_one_is_zero σ ⟨h1 v, mul_eq_zero_of_right _ ((pow_eq_zero_iff e0.ne').2 (l_fixes_vector_c σ v))⟩⟩
    · obtain ⟨f, ⟨k, f1⟩, f2, l_fixes_vector_c⟩ := h2 _ (action_closes_on_set d γ (h1 v)) n
      exact f2 ((f1.inv γ u τ (h1 v)).trans (mul_eq_zero_of_right _ (l_fixes_vector_c τ v)))
  refine separation_property_iff.2 ⟨h1, fun τ hτ n => ?_⟩
  obtain ⟨Λ, proper_subgroup_existence, -, hΛ⟩ := symplectic_period_domain_finite_index_correspondence g 𝔥 G a j w G₀ M 𝒯 st
  obtain ⟨s, hq⟩ : ∃ s : Finset Γ, ∀ γ : Γ, ∃ γ' ∈ s, (QuotientGroup.mk γ'.1⁻¹ : G ⧸ Λ) = QuotientGroup.mk γ.1⁻¹ :=
    ⟨(toFinite (univ : Set (G ⧸ Λ))).toFinset.image (Function.invFun fun γ : Γ => (QuotientGroup.mk γ.1⁻¹ : G ⧸ Λ)),
      fun γ => ⟨_, Finset.mem_image_of_mem _ ((Finite.mem_toFinset _).2 (mem_univ _)), Function.invFun_eq
        (f := fun γ : Γ => (QuotientGroup.mk γ.1⁻¹ : G ⧸ Λ)) ⟨γ, rfl⟩⟩⟩
  obtain ⟨h, u1, double_submodule_via_product, triple_product_of_t_minus_one_is_zero⟩ := ((unit_shift_lemma _ _ (h_omega_set 𝔥) (rational_theta_series M)).1 W h).2.2 (s.image fun γ => a γ.1 τ) fun σ v => by
    obtain ⟨γ, -, rfl⟩ := Finset.mem_image.1 v
    exact ⟨action_closes_on_set d _ hτ, fun u => n (inverse_preserves_normality d γ.1 hτ ▸ (orbit_stabilizer_invariance_iff d h1).1 hs _ (Γ.inv_mem γ.2) _ u)⟩
  obtain ⟨f, ⟨k, f1⟩, f2⟩ := hΛ h u1
  obtain ⟨f', v1, v2⟩ := (p_adic_norm_formula g 𝔥 G a j w d Λ f ⟨k, f1⟩).2 proper_subgroup_existence Γ
  refine ⟨f', v1, fun z => ?_, fun σ v => (v2 σ (h1 v)).2 ⟨1, Γ.one_mem, by
    rw [(d.mul σ (h1 v)).1]; exact (f2 σ (h1 v)).2 (double_submodule_via_product σ v)⟩⟩
  obtain ⟨γ, x1, c0_prime_bound⟩ := (v2 τ hτ).1 z
  obtain ⟨γ', one_le_y_x, y2⟩ := hq ⟨γ, x1⟩
  have := f1.inv _ (QuotientGroup.eq.1 y2) _ (action_closes_on_set d γ hτ)
  rw [c0_prime_bound, mul_zero, ← map_mul_distrib d _ _ hτ, inv_inv, inv_mul_cancel_right] at this
  exact triple_product_of_t_minus_one_is_zero _ (Finset.mem_image_of_mem _ one_le_y_x) ((f2 _ (action_closes_on_set d _ hτ)).1 this)

end automorphic_forms.prop_canonical_bound
