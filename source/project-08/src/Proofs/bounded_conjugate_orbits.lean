module

public import Proofs.valuation_ring_integers
public import Proofs.galois_valuation_approx

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds IsDedekindDomain NumberField Module Polynomial

variable {F : Type} [Field F]

private theorem near_identity_galois_element.to_function_integral {K : IntermediateField F (AlgebraicClosure F)}
    {v : AbsoluteValue (AlgebraicClosure F) ℝ} (boolean_component_weight : IsNonarchimedean v)
    {σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F} (hσ : near_identity_galois_element K v σ)
    {x : AlgebraicClosure F} (hx : v x ≤ 1) : v (σ x) ≤ 1 := by
  have h : σ x = (σ x - x) + x := by ring
  rw [h]
  exact (boolean_component_weight _ _).trans (max_le (hσ.2 x hx).le hx)

private theorem near_identity_galois_element.mul {K : IntermediateField F (AlgebraicClosure F)}
    {v : AbsoluteValue (AlgebraicClosure F) ℝ} (boolean_component_weight : IsNonarchimedean v)
    {σ τ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F} (hσ : near_identity_galois_element K v σ)
    (hτ : near_identity_galois_element K v τ) : near_identity_galois_element K v (σ * τ) := by
  refine ⟨K.fixingSubgroup.mul_mem hσ.1 hτ.1, fun x hx => ?_⟩
  have h : (σ * τ) x - x = (σ (τ x) - τ x) + (τ x - x) := by
    rw [AlgEquiv.mul_apply]; ring
  rw [h]
  exact lt_of_le_of_lt (boolean_component_weight _ _) (max_lt (hσ.2 _ (hτ.to_function_integral boolean_component_weight hx)) (hτ.2 x hx))

private theorem conjugate_orbit_finite (K : IntermediateField F (AlgebraicClosure F))
    (v : AbsoluteValue (AlgebraicClosure F) ℝ) (x : AlgebraicClosure F) :
    {y | ∃ σ, near_identity_galois_element K v σ ∧ σ x = y}.Finite := by
  refine ((minpoly F x).rootSet (AlgebraicClosure F)).toFinite.subset ?_
  rintro _ ⟨σ, -, rfl⟩
  rw [mem_rootSet]
  refine ⟨minpoly.ne_zero (Algebra.IsIntegral.isIntegral x), ?_⟩
  rw [aeval_algHom_apply, minpoly.aeval, map_zero]

private theorem conjugate_orbit_product_invariant {K : IntermediateField F (AlgebraicClosure F)}
    {v : AbsoluteValue (AlgebraicClosure F) ℝ} (boolean_component_weight : IsNonarchimedean v)
    (x : AlgebraicClosure F) (s : Finset (AlgebraicClosure F))
    (hs : ∀ y, y ∈ s ↔ ∃ σ, near_identity_galois_element K v σ ∧ σ x = y)
    {σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F} (hσ : near_identity_galois_element K v σ) :
    σ (∏ y ∈ s, y) = ∏ y ∈ s, y := by
  classical
  have hsub : s.image σ ⊆ s := by
    intro z hz
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hz
    obtain ⟨τ, hτ, rfl⟩ := (hs y).1 hy
    exact (hs _).2 ⟨σ * τ, hσ.mul boolean_component_weight hτ, rfl⟩
  have himage : s.image σ = s :=
    Finset.eq_of_subset_of_card_le hsub (Finset.card_image_of_injective s σ.injective).ge
  rw [map_prod]
  conv_rhs => rw [← himage]
  rw [Finset.prod_image fun a _ b _ h => σ.injective h]

private theorem valuation_of_orbit_product_bounded [NumberField F]
    (K : IntermediateField F (AlgebraicClosure F)) (w : HeightOneSpectrum (𝓞 F))
    (v : AbsoluteValue (AlgebraicClosure F) ℝ)
    (D : Set (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)) (hK : FiniteDimensional F K)
    (boolean_component_weight : compatible_absolute_value_data w v D) (x : AlgebraicClosure F) :
    ∃ (s : Finset (AlgebraicClosure F)) (c : F) (e : ℕ),
      (∀ y, y ∈ s ↔ ∃ σ, near_identity_galois_element K v σ ∧ σ x = y) ∧ 1 ≤ e ∧ e ≤ finrank F K ∧
        v (∏ y ∈ s, y) ^ e = v (algebraMap F _ c) := by
  classical
  have hna : IsNonarchimedean v := boolean_component_weight.1
  set s := (conjugate_orbit_finite K v x).toFinset with h_s_def
  have hs : ∀ y, y ∈ s ↔ ∃ σ, near_identity_galois_element K v σ ∧ σ x = y := fun y => by
    rw [h_s_def, Set.Finite.mem_toFinset]; rfl
  set M : IntermediateField F (AlgebraicClosure F) := K ⊔ IntermediateField.adjoin F {x}
  have h_is_integral_4 : IsIntegral F x := Algebra.IsIntegral.isIntegral x
  have : FiniteDimensional F (IntermediateField.adjoin F {x}) :=
    IntermediateField.adjoin.finiteDimensional h_is_integral_4
  have : FiniteDimensional F M := IntermediateField.finiteDimensional_sup _ _
  set N : IntermediateField F (AlgebraicClosure F) :=
    IntermediateField.normalClosure F M (AlgebraicClosure F)
  have n_sum_formula : FiniteDimensional F N := normalClosure.is_finiteDimensional F M _
  have h_normal : Normal F N := normalClosure.normal F M _
  have hMN : M ≤ N := IntermediateField.le_normalClosure M
  have hKN : K ≤ N := le_sup_left.trans hMN
  have h_alpha_coord_eq : x ∈ N := hMN (le_sup_right (a := K) (IntermediateField.mem_adjoin_simple_self F x))
  have h_patch : ∀ σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F, ∀ z ∈ N, σ z ∈ N := by
    intro σ z hz
    exact (IntermediateField.normal_iff_forall_map_le.1 h_normal (σ : _ →ₐ[F] _))
      ((IntermediateField.mem_map N).2 ⟨z, hz, rfl⟩)
  have h_12 : (∏ y ∈ s, y) ∈ N := by
    refine N.prod_mem fun y hy => ?_
    obtain ⟨σ, -, rfl⟩ := (hs y).1 hy
    exact h_patch σ x h_alpha_coord_eq
  obtain ⟨k, h_log_le_sub_one_2, hk⟩ :=
      galois_invariant_absval_attained_in_subfield K N w v D n_sum_formula h_normal hKN boolean_component_weight _ h_12 fun τ h_quaternion_member hτ => by
    obtain ⟨σ, hσ, hστ⟩ := galois_approximation_extension_valuation_height_bounds_5 K N w v D h_normal hKN boolean_component_weight τ h_quaternion_member hτ
    rw [← hστ _ h_12]
    exact conjugate_orbit_product_invariant hna x s hs hσ
  obtain ⟨s', c, hs', hc⟩ := boolean_component_weight.2.2.2.2 k
  have h_intro_var_27 : ∀ y ∈ s', v y = v k := fun y hy => by
    obtain ⟨σ, hσ, rfl⟩ := (hs' y).1 hy
    exact boolean_component_weight.2.2.2.1 σ hσ k
  have H_product_rule : v (∏ y ∈ s', y) = v k ^ s'.card := by
    rw [map_prod, Finset.prod_congr rfl h_intro_var_27, Finset.prod_const]
  have h_k_in_range : k ∈ s' := (hs' k).2 ⟨1, boolean_component_weight.2.1, rfl⟩
  have hroots : s' ⊆ ((minpoly F k).aroots (AlgebraicClosure F)).toFinset := by
    intro y hy
    obtain ⟨σ, -, rfl⟩ := (hs' y).1 hy
    rw [Multiset.mem_toFinset, mem_aroots]
    refine ⟨minpoly.ne_zero (Algebra.IsIntegral.isIntegral k), ?_⟩
    rw [aeval_algHom_apply, minpoly.aeval, map_zero]
  have hcard : s'.card ≤ finrank F K := by
    calc s'.card ≤ ((minpoly F k).aroots (AlgebraicClosure F)).toFinset.card :=
          Finset.card_le_card hroots
      _ ≤ Multiset.card ((minpoly F k).aroots (AlgebraicClosure F)) := Multiset.toFinset_card_le _
      _ ≤ ((minpoly F k).map (algebraMap F (AlgebraicClosure F))).natDegree := card_roots' _
      _ = (minpoly F k).natDegree := natDegree_map _
      _ = (minpoly F (⟨k, h_log_le_sub_one_2⟩ : K)).natDegree := by rw [IntermediateField.minpoly_eq]
      _ ≤ finrank F K := minpoly.natDegree_le _
  refine ⟨s, c, s'.card, hs, Finset.card_pos.2 ⟨k, h_k_in_range⟩, hcard, ?_⟩
  rw [hk, ← H_product_rule, hc]

theorem bounded_conjugates_product_holds : bounded_conjugates_product := by
  intro F _ _ K w v D hK boolean_component_weight x
  exact valuation_of_orbit_product_bounded K w v D hK boolean_component_weight x

end valuation_height_bounds_4
