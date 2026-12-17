import Proofs.admissible_action_growth
import Proofs.group_action_lie_algebra_2
import Proofs.modular_form_growth_2

set_option autoImplicit false
namespace automorphic_forms_lie_algebra.translate_preserves_growth
open Matrix automorphic_forms automorphic_forms.sl2_triple_structure_analytic_structural_axioms automorphic_forms.prop_canonical_bound automorphic_forms.Top Set
open matrix_quadratic_form_bounds hiding ring_like_structure_on_relation is_irreducible_component_irreducible_component_dimension_3 irreducible_chain_indices dim codimension_irreducible_component_dimension_3 is_maximal_irreducible_in finite_witness_set finite_cover_exists_irreducible_component_dimension_3 eval_family_on_support schneider_transcendence_height modular_form_structure smooth_decay_condition
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ} {𝔥 : Lie g} {G : Type} [Group G] {a : G → triplet_structure g → triplet_structure g} {j : G → triplet_structure g → ℂ} {ν : triplet_structure g → ℝ}

theorem affine_set (l1 : inverse_sq_list) (D : quaternion_structure 𝔥 a j ν) (γ : G) (𝔨 : Lie g) (le : 𝔨 ≤ 𝔥) : ∃ h_finite_sub ≤ 𝔥, a γ '' h_omega_set 𝔨 = h_omega_set h_finite_sub := by
  obtain ⟨φ, ψ, h1, h3⟩ := D.rat γ
  have h2 : ∀ τ ∈ h_omega_set 𝔥, ∀ Y, is_eigenvalue_condition τ Y → is_eigenvalue_condition (a γ τ) (ψ Y) := fun τ h Y c =>
    (((l1 g).1 _ ((D.mul τ h).2 γ).1.1).2.2.2.2 _).2 (by rw [h3 τ h, (((l1 g).1 τ h.1).2.2.2.2 Y).1 c])
  have mp : ∀ U V : Set (matrix_over g ℚ), U ⊆ 𝔥 → (∀ B, B ∈ V ↔ ∃ A : 𝔥, A.1 ∈ U ∧ (φ A).1 = B) →
      (real_span_of_rational_set U).map ψ = real_span_of_rational_set V := fun U V s h => by
    rw [real_span_of_rational_set, real_span_of_rational_set, Submodule.map_span]; congr 1; ext Y
    constructor
    · rintro ⟨_, ⟨A, hA, rfl⟩, rfl⟩
      exact ⟨_, (h _).2 ⟨⟨A, s hA⟩, hA, rfl⟩, (h1 ⟨A, s hA⟩).symm⟩
    · rintro ⟨B, hB, rfl⟩
      obtain ⟨A, hA, rfl⟩ := (h B).1 hB
      exact ⟨_, ⟨A, hA, rfl⟩, h1 A⟩
  have mono : ∀ 𝔩 : Lie g, 𝔩 ≤ 𝔥 → real_span_of_rational_set (𝔩 : Set (matrix_over g ℚ)) ≤ real_span_of_rational_set 𝔥 := fun 𝔩 h =>
    Submodule.span_mono (Set.image_mono h)
  let h_finite_sub : Lie g := ((𝔨.comap 𝔥.incl).map φ.toLieHom).map 𝔥.incl
  have le' : h_finite_sub ≤ 𝔥 := by rintro _ ⟨A, -, rfl⟩; exact A.2
  have m1 := mp 𝔨 h_finite_sub le fun B => ⟨by rintro ⟨_, ⟨A, hA, rfl⟩, rfl⟩; exact ⟨A, hA, rfl⟩,
    by rintro ⟨A, hA, rfl⟩; exact ⟨_, ⟨A, hA, rfl⟩, rfl⟩⟩
  have double_poly_map := mp 𝔥 𝔥 subset_rfl fun B => ⟨fun h => ⟨φ.symm ⟨B, h⟩, (φ.symm ⟨B, h⟩).2, by simp⟩,
    by rintro ⟨A, -, rfl⟩; exact (φ A).2⟩
  have inj : Function.Injective (ψ.restrict (p := real_span_of_rational_set 𝔥) (q := real_span_of_rational_set 𝔥) fun Y h => double_poly_map.le ⟨Y, h, rfl⟩) :=
    LinearMap.injective_iff_surjective.2 fun Y => by
      obtain ⟨Z, one_point_weighted_sum_probabilistic_independence_bounds, e⟩ := double_poly_map.ge Y.2
      exact ⟨⟨Z, one_point_weighted_sum_probabilistic_independence_bounds⟩, Subtype.ext e⟩
  refine ⟨h_finite_sub, le', Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨τ, ⟨hτ, Y, hY, c⟩, rfl⟩
    have m : τ ∈ h_omega_set 𝔥 := ⟨hτ, Y, mono _ le hY, c⟩
    exact ⟨((D.mul τ m).2 γ).1.1, ψ Y, m1.le ⟨Y, hY, rfl⟩, h2 τ m Y c⟩
  · rintro τ ⟨hτ, Y, hY, c⟩
    obtain ⟨e1, e2⟩ := D.mul τ ⟨hτ, Y, mono _ le' hY, c⟩
    obtain ⟨m, g_inverse_lipschitz⟩ := e2 γ⁻¹
    have e : a γ (a γ⁻¹ τ) = τ := by rw [← (g_inverse_lipschitz γ).1, mul_inv_cancel, e1]
    obtain ⟨Z, one_point_weighted_sum_probabilistic_independence_bounds, rfl⟩ := m1.ge hY
    obtain ⟨Z', hZ', c'⟩ := m.2
    have c2 := h2 _ m Z' c'
    rw [e] at c2
    have u := ((l1 g).1 τ hτ).2.2.2.2
    have : (⟨Z', hZ'⟩ : real_span_of_rational_set (𝔥 : Set (matrix_over g ℚ))) = ⟨Z, mono _ le one_point_weighted_sum_probabilistic_independence_bounds⟩ :=
      inj (Subtype.ext (((u _).1 c2).trans ((u _).1 c).symm))
    obtain rfl : Z' = Z := congrArg Subtype.val this
    exact ⟨_, ⟨m.1, Z', one_point_weighted_sum_probabilistic_independence_bounds, c'⟩, e⟩

theorem translate_preserves_function_space (D : quaternion_structure 𝔥 a j ν) (γ : G) {f : triplet_structure g → ℂ} (h : f ∈ tempered_analytic_functions 𝔥) : (fun τ => f (a γ τ)) ∈ tempered_analytic_functions 𝔥 := by
  obtain ⟨h1, C, n, h2⟩ := h
  obtain ⟨-, ψ, -, h3⟩ := D.rat γ
  obtain ⟨C', h4⟩ := m_def_14.iterate_subset_prev ψ
  refine ⟨DifferentiableOn.comp (f := fun (τ : Fin g → Fin g → ℂ) p q => a γ (Matrix.of τ) p q) h1
    (differentiableOn_pi.2 fun p => differentiableOn_pi.2 fun q => (D.jet_implies γ).2 p q) fun τ hτ => ((D.mul _ hτ).2 γ).1,
    |C| * C' ^ n, n, fun τ hτ => (h2 _ ((D.mul τ hτ).2 γ).1).trans ?_⟩
  have reduction_coordinate_height_dichotomy : 0 ≤ trace_norm_weight (a γ τ) := add_nonneg zero_le_one (m_def_14.trace_transpose_mul_nonneg _)
  have h7 : trace_norm_weight (a γ τ) ≤ C' * trace_norm_weight τ := by rw [trace_norm_weight, h3 τ hτ]; exact h4 _
  rw [mul_assoc, ← mul_pow]
  exact mul_le_mul (le_abs_self C) (pow_le_pow_left₀ reduction_coordinate_height_dichotomy h7 n) (pow_nonneg reduction_coordinate_height_dichotomy n) (abs_nonneg C)

theorem rational_vector_in_submodule (l1 : inverse_sq_list) (choice_q_H_pi_bound : symplectic_action_axiom) (shift_two : F.range_el_three_inr) (q : F.group_action_dimension_transfer_irreducible_component_dimension_3) : iterated_bound_conclusion := by
  intro analytic_implies_invariance_instance implies_delta_to_real_matrix_properties proper_subgroup_existence g 𝔥 G _ a j ν d bounded_of_succ τ hτ
  have am := fun γ x hx => ((d.mul x hx).2 γ).1
  have mu := fun δ γ x hx => (((d.mul x hx).2 γ).2 δ).1
  have i_two_ge_one : ∀ γ, ∀ x ∈ h_omega_set 𝔥, a γ⁻¹ (a γ x) = x := fun γ x h => by rw [← mu _ _ x h, inv_mul_cancel, (d.mul x h).1]
  have inv_gamma_mul_eq_one : ∀ γ, ∀ x ∈ h_omega_set 𝔥, a γ (a γ⁻¹ x) = x := fun γ x h => by rw [← mu _ _ x h, mul_inv_cancel, (d.mul x h).1]
  obtain ⟨d0, constant_coeff_relation⟩ := implies_delta_to_real_matrix_properties g 𝔥 τ ⟨hτ.1, d.sp, hτ.2.elim fun Y u => (((l1 g).1 τ hτ.1).2.2.2.2 Y).1 u.2 ▸ u.1⟩
  obtain ⟨G₁, f1, top_divides_y0, up⟩ : ∃ G₁ : Subgroup G, G₁.FiniteIndex ∧ G₁.Normal ∧
      ∀ γ ∈ G₁, ∃ δ ∈ nonvanishing_on_set_homogeneous_polynomial_nonvanishing 𝔥, ∀ x ∈ h_omega_set 𝔥, a γ x = multiplicative_action_instance δ.1 x :=
    d.up.elim fun G₀ ⟨_, u⟩ => ⟨G₀.normalCore, inferInstance, inferInstance, fun γ h => u γ (G₀.normalCore_le h)⟩
  have inv_apply_2 : ∀ γ (δ : multiplicative_submultiplicative g), (∀ x ∈ h_omega_set 𝔥, a γ x = multiplicative_action_instance δ.1 x) → ∀ x ∈ h_omega_set 𝔥, a γ⁻¹ x = multiplicative_action_instance (δ⁻¹).1 x :=
    fun γ δ h x hx => by rw [← action_inv_right choice_q_H_pi_bound δ (am γ⁻¹ x hx).1, ← h _ (am γ⁻¹ x hx), inv_gamma_mul_eq_one γ x hx]
  have weight_div_mul_left : ∀ γ γ' (δ δ' : multiplicative_submultiplicative g), (∀ x ∈ h_omega_set 𝔥, a γ x = multiplicative_action_instance δ.1 x) → (∀ x ∈ h_omega_set 𝔥, a γ' x = multiplicative_action_instance δ'.1 x) →
      ∀ x ∈ h_omega_set 𝔥, a (γ * γ') x = multiplicative_action_instance (δ * δ').1 x := fun γ γ' δ δ' h h' x hx => by
    rw [mu _ _ x hx, group_action_mul_compat_group_action_lie_algebra choice_q_H_pi_bound _ _ hx.1, h _ (am γ' x hx), h' x hx]
  let Γ : Subgroup (nonvanishing_on_set_homogeneous_polynomial_nonvanishing 𝔥) :=
    { carrier := {δ | ∃ γ ∈ G₁, ∀ x ∈ h_omega_set 𝔥, a γ x = multiplicative_action_instance δ.1.1 x}
      one_mem' := ⟨1, one_mem _, fun x h => (d.mul x h).1.trans (group_action_identity_group_action_lie_algebra_3 choice_q_H_pi_bound x).symm⟩
      mul_mem' := fun ⟨γ, u, v⟩ ⟨γ', u', v'⟩ => ⟨γ * γ', mul_mem u u', weight_div_mul_left _ _ _ _ v v'⟩
      inv_mem' := fun ⟨γ, u, v⟩ => ⟨γ⁻¹, inv_mem u, inv_apply_2 _ _ v⟩ }
  have h_lifted_char_poly : Γ.FiniteIndex := by
    obtain ⟨Λ, h_lambda_nonzero, h⟩ := bounded_of_succ
    choose c hc using fun δ : Λ => h δ δ.2
    have : Finite (Λ ⧸ Γ.subgroupOf Λ) := Finite.of_injective (fun y => (QuotientGroup.mk (c y.out) : G ⧸ G₁)) fun y y' e => by
      rw [← y.out_eq', ← y'.out_eq']
      exact QuotientGroup.eq.2 ⟨_, QuotientGroup.eq.1 e, weight_div_mul_left _ _ _ _ (inv_apply_2 _ _ (hc _)) (hc _)⟩
    have h1 : (Γ ⊓ Λ).index ≠ 0 := by
      rw [← Subgroup.relIndex_mul_index (inf_le_right : Γ ⊓ Λ ≤ Λ), Subgroup.inf_relIndex_right]
      exact mul_ne_zero Subgroup.index_ne_zero_of_finite h_lambda_nonzero.1
    exact ⟨fun e => h1 (Nat.eq_zero_of_zero_dvd (e ▸ Subgroup.index_dvd_of_le inf_le_left))⟩
  have st : ∀ E ⊆ h_omega_set 𝔥, theta_image_set (fun δ : nonvanishing_on_set_homogeneous_polynomial_nonvanishing 𝔥 => multiplicative_action_instance δ.1.1) Γ E = theta_image_set a G₁ E := fun E h => Subset.antisymm
    (fun _ ⟨_, ⟨γ, u, v⟩, x, w, e⟩ => ⟨γ, u, x, w, e.trans (v x (h w)).symm⟩) fun _ ⟨γ, u, x, w, e⟩ =>
      (up γ u).elim fun δ v => ⟨⟨δ, v.1⟩, ⟨γ, u, v.2⟩, x, w, e.trans (v.2 x (h w))⟩
  have at_5 : ∀ E ⊆ h_omega_set 𝔥, theta_image_set a ⊤ (theta_image_set a G₁ E) = theta_image_set a ⊤ E := fun E h =>
    Subset.antisymm (fun _ ⟨γ, _, _, ⟨δ, _, x, u, e⟩, e'⟩ => ⟨γ * δ, trivial, x, u, by rw [mu _ _ x (h u), ← e, e']⟩)
      fun _ ⟨γ, _, x, u, e⟩ => ⟨γ, trivial, x, ⟨1, one_mem _, x, u, (d.mul x (h u)).1.symm⟩, e⟩
  have matrix_conjugate : ∀ γ, ∀ E ⊆ h_omega_set 𝔥, a γ '' theta_image_set a G₁ E = theta_image_set a G₁ (a γ '' E) := fun γ E h => by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨_, ⟨s, s1, x, u, rfl⟩, rfl⟩
      exact ⟨_, top_divides_y0.conj_mem s s1 γ, _, ⟨x, u, rfl⟩, by rw [← mu _ _ x (h u), ← mu _ _ x (h u), inv_mul_cancel_right]⟩
    · rintro _ ⟨s, s1, _, ⟨x, u, rfl⟩, rfl⟩
      exact ⟨_, ⟨_, top_divides_y0.conj_mem' s s1 γ, x, u, rfl⟩, by
        rw [← mu _ _ x (h u), ← mu _ _ x (h u), ← mul_assoc, mul_inv_cancel_left]⟩
  have cl : ∀ W, ring_like_structure_on_relation (h_omega_set 𝔥) (eval_family_on_support 𝔥 (fun δ : nonvanishing_on_set_homogeneous_polynomial_nonvanishing 𝔥 => multiplicative_action_instance δ.1.1) (fun δ τ => (den δ.1.1 τ).det) 1 Γ) W ↔
      ring_like_structure_on_relation (h_omega_set 𝔥) (tempered_analytic_functions 𝔥) W ∧ theta_image_set a G₁ W = W := fun W =>
    (constant_coeff_relation Γ W).trans (and_congr_right fun h => by rw [st W (separation_property_iff.1 h).1])
  obtain ⟨p1, p⟩ := proper_subgroup_existence g 𝔥 _ _ _ 1 d0 Γ h_lifted_char_poly
  obtain ⟨⟨p2, -, pow_four_le_two_pow, two_pow_le_ack_three, h_pow_four_bound⟩, ad_H_is_diagonalizable, -⟩ := p τ hτ
  obtain ⟨q_bracket_bound, pm_identity, ev_negation_identity, four_arg_typed_product, field_extension_rational_function_closure⟩ := q _ G a ⊤ (h_omega_set 𝔥) _ (automorphic_forms_with_growth 𝔥 a j ν ⊤) _ (schneider_transcendence_height 𝔥 a ⊤) p1
    (fun x hx => ⟨(d.mul x hx).1, fun γ _ => ⟨am γ x hx, fun δ _ => mu δ γ x hx⟩⟩)
    (fun W h => by
      obtain ⟨h0, h3⟩ := (cl W).1 h
      obtain ⟨h1, h2⟩ := separation_property_iff.1 h0
      refine ⟨(finite_range fun y : G ⧸ G₁ => a y.out '' W).subset ?_, fun γ _ => (cl _).2 ⟨separation_property_iff.2
        ⟨fun _ ⟨x, u, e⟩ => e ▸ am γ x (h1 u), fun x u n => ?_⟩, by rw [← matrix_conjugate γ W h1, h3]⟩⟩
      · rintro _ ⟨γ, -, rfl⟩
        obtain ⟨s, hs⟩ := QuotientGroup.mk_out_eq_mul G₁ γ
        refine ⟨(γ : G ⧸ G₁), ?_⟩
        simp only [hs]
        exact Subset.antisymm (fun _ ⟨x, u, e⟩ => ⟨_, h3.subset ⟨s, s.2, x, u, rfl⟩, (mu γ s x (h1 u)).symm.trans e⟩)
          fun _ ⟨x, u, e⟩ => ⟨_, h3.subset ⟨_, inv_mem s.2, x, u, rfl⟩,
            (mu _ _ x (h1 u)).symm.trans (by rw [mul_inv_cancel_right, e])⟩
      obtain ⟨f, u1, double_submodule_via_product, triple_product_of_t_minus_one_is_zero⟩ := h2 _ (am γ⁻¹ x u) fun v => n ⟨_, v, inv_gamma_mul_eq_one γ x u⟩
      refine ⟨_, translate_preserves_function_space d γ⁻¹ u1, double_submodule_via_product, ?_⟩
      rintro _ ⟨y, one_le_y_x, rfl⟩
      exact (congrArg f (i_two_ge_one γ y (h1 one_le_y_x))).trans (triple_product_of_t_minus_one_is_zero y one_le_y_x))
    (fun W => (analytic_implies_invariance_instance g 𝔥 G a j ν d ⊤ W).trans (and_congr_left fun e => ⟨fun h => (cl W).2 ⟨h, Subset.antisymm
      (fun _ ⟨γ, _, u⟩ => e.subset ⟨γ, trivial, u⟩) fun x u =>
        ⟨1, one_mem _, x, u, (d.mul x ((separation_property_iff.1 h).1 u)).1.symm⟩⟩, fun h => ((cl W).1 h).1⟩))
    (by
      rintro _ ⟨𝔨, matrix_right_inverse, matrix_left_inverse, rfl⟩ γ -
      obtain ⟨h_finite_sub, bound_iterated, k_leq_R_bound⟩ := affine_set l1 d γ 𝔨 matrix_right_inverse
      exact ⟨h_finite_sub, bound_iterated, k_leq_R_bound ▸ matrix_left_inverse.image _, by rw [st _ (monotonicity_in_bound matrix_right_inverse), st _ (monotonicity_in_bound bound_iterated), matrix_conjugate γ _ (monotonicity_in_bound matrix_right_inverse), k_leq_R_bound]⟩)
    (fun S' => ⟨fun ⟨𝔨, matrix_right_inverse, matrix_left_inverse, e⟩ => ⟨_, ⟨𝔨, matrix_right_inverse, matrix_left_inverse, rfl⟩, by
      rw [st _ (monotonicity_in_bound matrix_right_inverse)]; exact e.trans (at_5 _ (monotonicity_in_bound matrix_right_inverse)).symm⟩, by
      rintro ⟨_, ⟨𝔨, matrix_right_inverse, matrix_left_inverse, rfl⟩, rfl⟩
      exact ⟨𝔨, matrix_right_inverse, matrix_left_inverse, by rw [st _ (monotonicity_in_bound matrix_right_inverse)]; exact at_5 _ (monotonicity_in_bound matrix_right_inverse)⟩⟩) ⟨pow_four_le_two_pow, h_pow_four_bound⟩
  have hu : ∀ W, relation_image_theta_series_lie_algebra (fun p q => ∃ γ, q = a γ p) W = theta_image_set a ⊤ W := fun W => Set.ext fun _ =>
    ⟨fun ⟨x, u, γ, e⟩ => ⟨γ, trivial, x, u, e⟩, fun ⟨γ, _, x, u, e⟩ => ⟨x, u, γ, e⟩⟩
  refine ⟨⟨fun x hx => ?_, fun W h => (hu W).trans ((analytic_implies_invariance_instance g 𝔥 G a j ν d ⊤ W).1 h).2, four_arg_typed_product.1, ?_, four_arg_typed_product.2⟩, field_extension_rational_function_closure ad_H_is_diagonalizable,
    shift_two _ _ _ _ q_bracket_bound four_arg_typed_product (field_extension_rational_function_closure ad_H_is_diagonalizable)⟩
  · have s := singleton_subset_iff.2 hx
    have b := p2 x hx
    rw [show relation_image_theta_series_lie_algebra (fun p q => ∃ γ ∈ Γ, q = multiplicative_action_instance γ.1.1 p) {x} = theta_image_set (fun δ : nonvanishing_on_set_homogeneous_polynomial_nonvanishing 𝔥 => multiplicative_action_instance δ.1.1) Γ {x} from Set.ext fun _ =>
      ⟨fun ⟨x, u, γ, v, e⟩ => ⟨γ, v, x, u, e⟩, fun ⟨γ, v, x, u, e⟩ => ⟨x, u, γ, v, e⟩⟩, st _ s] at b
    rw [hu, ← at_5 _ s]
    exact pm_identity _ b
  · rw [show irreducible_chain_indices _ _ _ = _ from ev_negation_identity]
    exact two_pow_le_ack_three

end automorphic_forms_lie_algebra.translate_preserves_growth
