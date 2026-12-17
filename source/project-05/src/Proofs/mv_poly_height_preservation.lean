module
public import Proofs.relation_polynomial_evaluation

@[expose] public section

noncomputable section
namespace bounded_height_framework.height_bound_implications.algebraic_height_bounds_4
open bounded_height_framework.height_bound_implications.Core MvPolynomial functional_relations_and_evaluation_identities

private theorem mv_polynomial_height_preservation_under_rename {ι : Type} {X b n : ℕ} (hX : 2 ≤ X) (hb : b ≤ n) {P : MvPolynomial ι ℤ}
    (h : choice_admissibility X b P) : choice_admissibility X n (rename (Sum.inr : ι → Empty ⊕ ι) P) := by
  classical
  refine ⟨(totalDegree_rename_le _ _).trans (h.1.trans hb), le_trans (le_of_eq ?_)
    (h.2.trans (Nat.pow_le_pow_right (by omega) hb))⟩
  rw [mv_polynomial_l1_norm_polynomial_l1_norm_height, mv_polynomial_l1_norm_polynomial_l1_norm_height, support_rename_of_injective Sum.inr_injective,
    Finset.sum_image fun _ _ _ _ e => Finsupp.mapDomain_injective Sum.inr_injective e]
  exact Finset.sum_congr rfl fun a _ => by rw [coeff_rename_mapDomain _ Sum.inr_injective]

private theorem poly_mv_height_preservation_under_map {ι : Type} {X b n : ℕ} (hX : 2 ≤ X) (hb : b ≤ n)
    {q : Polynomial (MvPolynomial ι ℤ)} (h : poly_of_mv_poly_bounded_algebraic_height_bounds_5 X b q) :
    poly_of_mv_poly_bounded_algebraic_height_bounds_5 X n (q.map (rename (Sum.inr : ι → Empty ⊕ ι)).toRingHom) :=
  ⟨Polynomial.natDegree_map_le.trans (h.1.trans hb), fun k => by
    rw [Polynomial.coeff_map]
    exact mv_polynomial_height_preservation_under_rename hX hb (h.2 k)⟩

private theorem frame_evaluation_properties {s d X b : ℕ} {K : intermediate_field_algebraic_height_bounds_5 s} {𝒟 : dual_basis_derivations_algebraic_height_bounds_5 K} {ζ : K} {x : Fin d → K}
    {S : Finset (Frame d s)} (𝒯 : tree_structure_algebraic_height_bounds_5 𝒟 (eval_at_zeta_x ζ x) X b S) (h0 : ∀ φ, 𝒯.tree_eval φ ≠ 0) {A : Type}
    [CommRing A] {Γ : Subring (K × A)} (hΓ : trivial_second_component Γ) {T : Fin s → A} {v : frame_index_type_algebraic_height_bounds_5 d s S → A}
    (hT : ∀ i, (variable_in_intermediate_field K i, T i) ∈ Γ) (boolean_component_weight : ∀ φ, (𝒯.tree_eval φ, v φ) ∈ Γ) :
    (∀ φ, v φ * v (!φ.1, φ.2) = 1) ∧ (∀ i, v (tree_index 𝒯.root i) = T i) ∧ v (tree_triple_index 𝒯.root 2) = ∏ i, T i ∧
    ∀ β ≠ 𝒯.root, ∀ y : Option (Fin s) → A, y none = v (tree_index (𝒯.par β) (𝒯.pos β)) →
      (∀ i, y (some i) = v (tree_index β i)) → aeval y (𝒯.P β) = 0 ∧
      v (tree_triple_index β 0) * aeval y (pderiv none (𝒯.P β)) = 1 ∧
      v (tree_triple_index β 1) * aeval y (pderiv (some (𝒯.pos β)) (𝒯.P β)) = 1 ∧
      v (tree_triple_index β 2) * v (tree_index (𝒯.par β) (𝒯.pos β)) * v (tree_triple_index β 1) =
        -(v (tree_triple_index (𝒯.par β) 2) * v (tree_index β (𝒯.pos β)) * v (tree_triple_index β 0)) := by
  have eq : ∀ {a a' : K} {c c' : A}, (a, c) ∈ Γ → (a', c') ∈ Γ → a = a' → c = c' :=
    fun h h' e => relation_functionality hΓ h (e ▸ h')
  have mul : ∀ {a a' : K} {c c' : A}, (a, c) ∈ Γ → (a', c') ∈ Γ → (a * a', c * c') ∈ Γ := fun h h' => Γ.mul_mem h h'
  have one : ((1 : K), (1 : A)) ∈ Γ := Γ.one_mem
  have fr : ∀ (β : S) i, (option_elim_substitution (eval_at_zeta_x ζ x) β.1 i, v (tree_index β i)) ∈ Γ := fun β i => by
    have e : 𝒯.tree_eval (tree_index β i) = option_elim_substitution (eval_at_zeta_x ζ x) β.1 i := by
      unfold tree_index option_elim_substitution
      cases β.1 i <;> rfl
    exact e ▸ boolean_component_weight _
  have lattice_elem_from_scalars : ∀ β : S, ((∏ i, option_elim_substitution (eval_at_zeta_x ζ x) β.1 i) / 𝒟.det (option_elim_substitution (eval_at_zeta_x ζ x) β.1),
    v (tree_triple_index β 2)) ∈ Γ := fun β => boolean_component_weight (tree_triple_index β 2)
  have scaling_factor_existence : option_elim_substitution (eval_at_zeta_x ζ x) 𝒯.root.1 = variable_in_intermediate_field K := by
    rw [𝒯.option_equiv_eval_vanishes]
    rfl
  refine ⟨?_, fun i => eq (fr _ i) (hT i) (congrFun scaling_factor_existence i), ?_, fun β hβ y residual_vector parameter_y_at_least_one => ?_⟩
  · rintro ⟨_ | _, φ⟩
    · exact eq (mul (boolean_component_weight _) (boolean_component_weight _)) one (mul_inv_cancel₀ (h0 (false, φ)))
    · exact eq (mul (boolean_component_weight _) (boolean_component_weight _)) one (inv_mul_cancel₀ (h0 (false, φ)))
  · have h1 := relation_closed_under_polynomial_evaluation hT (∏ i, MvPolynomial.X i)
    simp only [map_prod, aeval_X] at h1
    have h2 : (Matrix.of fun a i => 𝒟.D i (variable_in_intermediate_field K a)) = 1 := Matrix.ext fun a i => by
      rw [Matrix.of_apply, 𝒟.coord, Matrix.one_apply]
      exact if_congr eq_comm rfl rfl
    exact eq (lattice_elem_from_scalars _) h1 (by rw [scaling_factor_existence, dual_basis_derivations_algebraic_height_bounds_5.det, h2, Matrix.det_one, div_one])
  obtain ⟨-, e1, e2, eval_rename_sum_inr_eq_aeval_map, bounded_rational_projection_from_linear_map, bounded_height_and_index_main_implication⟩ := 𝒯.edge β hβ
  have p1 : option_elim_substitution (eval_at_zeta_x ζ x) (𝒯.par β).1 (𝒯.pos β) = variable_in_intermediate_field K (𝒯.pos β) := by
    rw [option_elim_substitution, e1, Function.update_self]
    rfl
  have p2 : ∏ i ∈ Finset.univ.erase (𝒯.pos β), option_elim_substitution (eval_at_zeta_x ζ x) (𝒯.par β).1 i =
      ∏ i ∈ Finset.univ.erase (𝒯.pos β), option_elim_substitution (eval_at_zeta_x ζ x) β.1 i := Finset.prod_congr rfl fun i hi => by
    rw [option_elim_substitution, option_elim_substitution, e1, Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  have arg : ∀ o, (option_elim_evaluation_algebraic_height_bounds_5 (eval_at_zeta_x ζ x) β.1 (𝒯.pos β) o, y o) ∈ Γ := by
    rintro (_ | i)
    · have := fr (𝒯.par β) (𝒯.pos β)
      rwa [p1, ← residual_vector] at this
    · exact parameter_y_at_least_one i ▸ fr β i
  have u0 : (nonzero_or_one_algebraic_height_bounds_5 (aeval (option_elim_evaluation_algebraic_height_bounds_5 (eval_at_zeta_x ζ x) β.1 (𝒯.pos β)) (pderiv none (𝒯.P β)))⁻¹, v (tree_triple_index β 0)) ∈ Γ :=
    boolean_component_weight (tree_triple_index β 0)
  have u1 : (nonzero_or_one_algebraic_height_bounds_5 (aeval (option_elim_evaluation_algebraic_height_bounds_5 (eval_at_zeta_x ζ x) β.1 (𝒯.pos β)) (pderiv (some (𝒯.pos β)) (𝒯.P β)))⁻¹,
    v (tree_triple_index β 1)) ∈ Γ := boolean_component_weight (tree_triple_index β 1)
  rw [nonzero_or_one_algebraic_height_bounds_5, if_neg (inv_ne_zero eval_rename_sum_inr_eq_aeval_map)] at u0
  rw [nonzero_or_one_algebraic_height_bounds_5, if_neg (inv_ne_zero bounded_rational_projection_from_linear_map)] at u1
  refine ⟨hΓ _ (e2 ▸ relation_closed_under_polynomial_evaluation arg _), eq (mul u0 (relation_closed_under_polynomial_evaluation arg _)) one (inv_mul_cancel₀ eval_rename_sum_inr_eq_aeval_map),
    eq (mul u1 (relation_closed_under_polynomial_evaluation arg _)) one (inv_mul_cancel₀ bounded_rational_projection_from_linear_map),
    eq (mul (mul (lattice_elem_from_scalars β) (fr _ _)) u1) (Γ.neg_mem (mul (mul (lattice_elem_from_scalars _) (fr β _)) u0)) ?_⟩
  have d1 := (𝒯.det_ne_zero_2 β).1
  show _ = -(_ : K)
  rw [eq_div_of_mul_eq eval_rename_sum_inr_eq_aeval_map bounded_height_and_index_main_implication, ← Finset.mul_prod_erase _ _ (Finset.mem_univ (𝒯.pos β)),
    ← Finset.mul_prod_erase _ (option_elim_substitution (eval_at_zeta_x ζ x) (𝒯.par β).1) (Finset.mem_univ (𝒯.pos β)), p2]
  field_simp

theorem main_result_14 : existence_of_compatible_module := by
  intro X b₁ b₂ n s d Θ 𝒟 ζ x S 𝒯 R hX h₁ h₂ h0
  refine ⟨{
    dl := rename .inr R.dl
    W := (minpoly (mv_poly_over_int s) Θ).map (rename .inr).toRingHom
    el := fun φ => (R.el φ).map (rename .inr).toRingHom
    mp := fun φ => (minpoly (mv_poly_over_int s) (Polynomial.aeval Θ (R.el φ))).map (rename .inr).toRingHom
    inv := fun φ => (!φ.1, φ.2)
    fr := tree_index
    root := 𝒯.root
    par := 𝒯.par
    rk := fun β => (Finset.univ.filter fun i => β.1 i ≠ none).card
    pos := 𝒯.pos
    P := fun β => rename .inr (𝒯.P β)
    u := fun β => tree_triple_index β 0
    u' := fun β => tree_triple_index β 1
    lattice_elem_from_scalars := fun β => tree_triple_index β 2
    monic := ⟨(minpoly.monic (integralClosure.isIntegral _)).map _,
      fun _ => (minpoly.monic (integralClosure.isIntegral _)).map _⟩
    relfinrank_le_poly_degree := fun β => (Finset.card_le_univ _).trans (Fintype.card_fin s).le
    adjoin_single_finite_dim_le_degree := by simp [𝒯.option_equiv_eval_vanishes]
    step := fun β hβ => ?_ }, ⟨mv_polynomial_height_preservation_under_rename hX h₂ R.small.1, poly_mv_height_preservation_under_map hX h₂ R.small.2.2.1,
      fun φ => ⟨poly_mv_height_preservation_under_map hX h₂ (R.small.2.2.2 φ).1, poly_mv_height_preservation_under_map hX h₂ (R.small.2.2.2 φ).2⟩,
      fun β => mv_polynomial_height_preservation_under_rename hX h₁ (𝒯.det_ne_zero_2 β).2⟩, ?_, rfl, rfl, fun _ => rfl, fun _ => rfl, rfl, rfl⟩
  · obtain ⟨e0, e1, -⟩ := 𝒯.edge β hβ
    refine ⟨Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun i hi => ?_).2 ⟨𝒯.pos β, by simpa using e0, by simp [e1]⟩),
      fun i hi => by rw [tree_index, tree_index, e1, Function.update_of_ne hi]⟩
    rcases eq_or_ne i (𝒯.pos β) with rfl | h
    · simpa using e0
    · simpa [e1, h] using hi
  · intro A _ T ϑ v a1 a2 a3
    simp only [eval_rename_pointwise_identity, eval_rename_map_eq_eval, Polynomial.derivative_map, pderiv_rename Sum.inr_injective] at a1 a2 a3 ⊢
    obtain ⟨c1, c2, -⟩ := R.spec A T ϑ v a1 a2 a3
    obtain ⟨Γ, hΓ, hT, boolean_component_weight⟩ := subring_existence_from_resultant R a1 a2 a3
    obtain ⟨choice_I2_lower_bound, choice_alpha_exponential_bound, choice_lower_bound, choice_K_times_bound_choice_cardinality_bounds_2⟩ := frame_evaluation_properties 𝒯 h0 hΓ hT boolean_component_weight
    exact ⟨c1, fun φ => ⟨choice_I2_lower_bound φ, c2 φ⟩, choice_alpha_exponential_bound, choice_lower_bound, fun β hβ => choice_K_times_bound_choice_cardinality_bounds_2 β hβ _ rfl fun _ => rfl⟩

end bounded_height_framework.height_bound_implications.algebraic_height_bounds_4
