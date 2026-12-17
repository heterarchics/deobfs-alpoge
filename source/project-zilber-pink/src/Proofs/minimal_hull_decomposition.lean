import Proofs.subgroup_projection_pairing
import Proofs.minimal_variety_hull

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.derivation_basis_structure
open Matrix Set almost_complex_lattice_automorphic.good_tuple_structure_polynomial_representation_and_determinant_solvers almost_complex_lattice_automorphic.transfer_structure_congruence almost_complex_lattice_automorphic.transfer_structure_congruence.subspace_data_structure
open automorphic_forms.complex_factorization (separation_iff_pointwise filter_set_subset_of_base)
variable {D D' E : data_bundle_almost_complex_lattice_automorphic} {Γ : Subgroup (gl_int D.n)} {𝓕 : Set (vec_2 D.n ℝ → ℂ)} (v : p_adic_data_structure) (zp : main_subgroup_property)
include v

include zp in
theorem reflexive_relation_implies_property (h : OpSubgroupStructure D Γ 𝓕) : dimension_decrease_covering D.L D.y₀ Γ ∧ finite_exceptional_set_property D.L D.y₀ Γ := by
  have k : ∀ V S, matrix_quadratic_form_bounds.F.is_irreducible_component_irreducible_component_dimension_3 D.X 𝓕 V → IsLeast {S | schneider_transcendence_height D.L D.y₀ Γ S ∧ V ⊆ S} S → ∃ W, matrix_quadratic_form_bounds.F.ring_like_structure_on_relation D.X 𝓕 W ∧
      ¬ V ⊆ W ∧ ∀ T, schneider_transcendence_height D.L D.y₀ Γ T → matrix_quadratic_form_bounds.F.dim D.X 𝓕 V + matrix_quadratic_form_bounds.F.dim D.X 𝓕 T < matrix_quadratic_form_bounds.F.dim D.X 𝓕 S → V ∩ T ⊆ W :=
    fun V S w s => (h.identity_lift_in_equivalence_class v zp w).imp fun W a => ⟨a.1, a.2.1, fun T t d p u => by_contra fun z => by
      have b := a.2.2 p u.1 z
      have := h.sd_bounded_by_dim v t u.2
      rw [codim_relative_least_subspace v.n1 h.n s] at b
      omega⟩
  have c : ∀ V S, matrix_quadratic_form_bounds.F.is_irreducible_component_irreducible_component_dimension_3 D.X 𝓕 V → matrix_quadratic_form_bounds.F.dim D.X 𝓕 V = 1 → IsLeast {S | schneider_transcendence_height D.L D.y₀ Γ S ∧ V ⊆ S} S →
      ∃ F : Set (vec_2 D.n ℝ), F.Finite ∧ ∀ T, schneider_transcendence_height D.L D.y₀ Γ T → T ⊆ S → matrix_quadratic_form_bounds.F.dim D.X 𝓕 T + 2 ≤ matrix_quadratic_form_bounds.F.dim D.X 𝓕 S →
        ∀ J ∈ V ∩ T, ∃ γ ∈ Γ, multiplicative_action_instance γ J ∈ F := fun V S w d s => by
    obtain ⟨W, a, b, c⟩ := k V S w s
    obtain ⟨i, cp, -, -, st⟩ := v.n1 _ _ _ h.n
    obtain ⟨f, u⟩ := cp _ (i V W w.1 a)
    refine ⟨_, f.image fun Y => Classical.epsilon (· ∈ Y), fun T t _ l J j => ?_⟩
    obtain ⟨Y, y, m⟩ := u.le ⟨j.1, c T t (by omega) j⟩
    have := (st Y y.1.1).2 V w ⟨y.1.2.trans inter_subset_left, fun z => b (z.trans (y.1.2.trans inter_subset_right))⟩
    obtain ⟨γ, g, _, rfl, z⟩ := (equal_dim_implies_equal_subspace v.n1 h.n (h.scaled_y0 (filter_set_subset_of_base w.1 j.1)).1 y.1.1
      (h.action_preserves_subset_orbit_closure_properties y.1.1.1 (singleton_subset_iff.2 m)) (by omega)).ge (Classical.epsilon_spec (p := (· ∈ Y)) y.1.1.2.1)
    exact ⟨γ, g, Y, y, z⟩
  unfold dimension_decrease_covering finite_exceptional_set_property dim irreducible_chain_indices is_irreducible_component_irreducible_component_dimension_3
  rw [h.e]
  exact ⟨fun V S w s => (k V S w s).imp fun _ a => ⟨a.1, a.2.1, fun T t _ => a.2.2 T t⟩, c⟩

section
variable {e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n} {x : vec_2 D.n ℝ} (h : is_product_embedding e) {Γ' : Subgroup (gl_int D'.n)} {Δ : Subgroup (gl_int E.n)}
  {𝓕' : Set (vec_2 D'.n ℝ → ℂ)} {𝓖 : Set (vec_2 E.n ℝ → ℂ)} (g : subgroup_pairing_condition e Γ Γ' Δ) (a : OpSubgroupStructure D Γ 𝓕) (a' : OpSubgroupStructure D' Γ' 𝓕') (b : OpSubgroupStructure E Δ 𝓖)
  {V : Set (vec_2 D'.n ℝ)} (u : x ∈ D.X) (w : matrix_quadratic_form_bounds.F.is_irreducible_component_irreducible_component_dimension_3 D'.X 𝓕' V)
include h g a a' b u w
theorem tangent_space_properties : matrix_quadratic_form_bounds.F.is_irreducible_component_irreducible_component_dimension_3 E.X 𝓖 (pair_set_bounded_dependence_structure e (jet_universe_contains_special_set Γ {x}) V) ∧ matrix_quadratic_form_bounds.F.dim E.X 𝓖 (pair_set_bounded_dependence_structure e (jet_universe_contains_special_set Γ {x}) V) ≤ matrix_quadratic_form_bounds.F.dim D'.X 𝓕' V ∧
    ∀ W, matrix_quadratic_form_bounds.F.ring_like_structure_on_relation E.X 𝓖 W → V ⊆ fiber_set_bounded_dependence_structure e x W → pair_set_bounded_dependence_structure e (jet_universe_contains_special_set Γ {x}) V ⊆ W := by
  have mv : ∀ W, matrix_quadratic_form_bounds.F.ring_like_structure_on_relation E.X 𝓖 W → ∀ γ ∈ Γ, ∀ s t, vec_concat e s t ∈ W → vec_concat e (multiplicative_action_instance γ s) t ∈ W := fun W c γ m s t k => by
    have := b.action_preserves_membership c ((g _).2 ⟨γ, m, 1, one_mem _, rfl⟩) k
    rwa [action_pair_decompose, gl_rep_one] at this
  have le : ∀ Y W, matrix_quadratic_form_bounds.F.ring_like_structure_on_relation E.X 𝓖 W → Y ⊆ fiber_set_bounded_dependence_structure e x W → pair_set_bounded_dependence_structure e (jet_universe_contains_special_set Γ {x}) Y ⊆ W := by
    rintro Y W c l _ ⟨_, ⟨γ, m, _, rfl, rfl⟩, y, t, rfl⟩
    exact mv W c γ m _ y (l t)
  have ge : ∀ W, matrix_quadratic_form_bounds.F.ring_like_structure_on_relation E.X 𝓖 W → W ⊆ pair_set_bounded_dependence_structure e (jet_universe_contains_special_set Γ {x}) V → W ⊆ pair_set_bounded_dependence_structure e (jet_universe_contains_special_set Γ {x}) (fiber_set_bounded_dependence_structure e x W) := fun W c l z t => by
    obtain ⟨_, ⟨γ, m, s, rfl, rfl⟩, y, -, rfl⟩ := l t
    have := mv W c _ (inv_mem m) _ y t
    rw [action_inv_right] at this
    exact mem_pair_set_iff.2 ⟨⟨γ, m, _, rfl, rfl⟩, this⟩
  have o : x ∈ jet_universe_contains_special_set Γ {x} := subset_of_saturation _ _ rfl
  have cl := fun Y => filter_product_combination h v g a a' b (V := Y) (a.scaled_y0 u).1.1
  have s : matrix_quadratic_form_bounds.F.is_irreducible_component_irreducible_component_dimension_3 E.X 𝓖 (pair_set_bounded_dependence_structure e (jet_universe_contains_special_set Γ {x}) V) := ⟨cl V w.1, w.2.1.elim fun y t => ⟨_, mem_pair_set_iff.2 ⟨o, t⟩⟩,
    fun A B p q l => (w.2.2 _ _ (filter_transfer_to_component h v g a' b p u) (filter_transfer_to_component h v g a' b q u) fun y t => l (mem_pair_set_iff.2 ⟨o, t⟩)).imp
      (le V A p) (le V B q)⟩
  obtain ⟨c, c1, c2⟩ := ((v.n1 _ _ _ b.n).2.2.2.2 _ s).1.1
  refine ⟨s, ((v.n1 _ _ _ a'.n).2.2.2.2 _ w).1.2 ⟨fun i => fiber_set_bounded_dependence_structure e x (c i), fun i j l => lt_of_le_not_ge (fun _ t => (c1 l).le t)
    fun t => (c1 l).not_ge ((ge _ (c2 j).1.1 (c2 j).2).trans (le _ _ (c2 i).1.1 t)), fun i => ⟨⟨filter_transfer_to_component h v g a' b (c2 i).1.1 u,
      (c2 i).1.2.1.elim fun _ t => let ⟨_, _, y, t, _⟩ := ge _ (c2 i).1.1 (c2 i).2 t; ⟨y, t⟩, fun A B p q l => ?_⟩,
      fun y t => (mem_pair_set_iff.1 ((c2 i).2 t)).2⟩⟩, le V⟩
  exact ((c2 i).1.2.2 _ _ (cl A p) (cl B q) fun z t => let ⟨s, m, y, t, k⟩ := ge _ (c2 i).1.1 (c2 i).2 t
    (l t).imp (fun t => ⟨s, m, y, t, k⟩) fun t => ⟨s, m, y, t, k⟩).imp (fun l y t => (mem_pair_set_iff.1 (l t)).2) fun l y t => (mem_pair_set_iff.1 (l t)).2
include zp
theorem span_powers_eq_adjoin (d : ∀ W, matrix_quadratic_form_bounds.F.ring_like_structure_on_relation D'.X 𝓕' W → {y | E.sd (vec_concat e x y) ≤ D.sd x} ∩ V ⊆ W → V ⊆ W) :
    ∃ U y, D'.compatible_tau_lie U y ∧ V = jet_universe_contains_special_set Γ' (D'.shifted_set U y) := by
  obtain ⟨s, s1, s2⟩ := tangent_space_properties v h g a a' b u w
  obtain ⟨Z, integer_matrix_one, total_scale, power_p_minus_one_in_closure⟩ := b.identity_lift_in_equivalence_class v zp s
  obtain ⟨y, ⟨one_le_y_x, y2⟩, h_zero_set_cover⟩ := not_subset.1 fun l => total_scale (s2 Z integer_matrix_one (d _ (filter_transfer_to_component h v g a' b integer_matrix_one u) l))
  obtain ⟨T, t⟩ := (b.snd v).2 _ s
  have o : ∀ y ∈ V, vec_concat e x y ∈ pair_set_bounded_dependence_structure e (jet_universe_contains_special_set Γ {x}) V := fun y m => mem_pair_set_iff.2 ⟨subset_of_saturation _ _ rfl, m⟩
  have k := power_p_minus_one_in_closure _ (o y y2) h_zero_set_cover
  rw [codim_relative_least_subspace v.n1 b.n t] at k
  obtain ⟨G, m, rfl, l⟩ := mem_open_map_mul h v g a' b t.1.1 w (fun y m => t.1.2 (o y m)) y2
  rw [(b.p_lifts_to_ring _ _ (L.strong_implies_weak_condition m)).2, discrete_spectrum_product_decomposition h m] at k
  have : D.sd x ≤ _ := dimension_monotone_in_submodule (point_stabilizer_le_submodule (first_component_preserves_property h m))
  have one_le_y_x : E.sd (vec_concat e x y) ≤ D.sd x := one_le_y_x
  obtain ⟨f1, f2⟩ := a'.p_lifts_to_ring _ _ (second_component_preserves_property h m).1
  exact ⟨_, y, (second_component_preserves_property h m).1, equal_dim_implies_equal_subspace v.n1 a'.n w f1 l (by omega)⟩
end

omit v in
theorem subset_of_in {n m : ℕ} (L : structure_alt_jac n) (L' : structure_alt_jac m) (P) : image_set_under_morphism L L' P ⊆ algebraic_hull_set L L' P := by
  rintro _ ⟨U, φ, ⟨a, b⟩, c, rfl⟩
  refine ⟨U.map (LinearMap.id.prod φ.mulVecLin), ?_, ?_, fun t ⟨s, _, k⟩ => ?_⟩
  · rintro _ ⟨s, u, rfl⟩ _ ⟨t, w, rfl⟩
    exact ⟨_, a s u t w, Prod.ext rfl (c s u t w)⟩
  · refine (almost_complex_lattice_automorphic.L.real_span_le_iff (W := (Submodule.span ℝ _).comap (LinearMap.id.prod (map_to_real_x φ).mulVecLin))).2
      (fun s u => Submodule.subset_span ?_) b
    exact ⟨_, ⟨s, u, rfl⟩, Prod.ext rfl (almost_complex_lattice_automorphic.L.coe_matrix_vecMul_commute φ s)⟩
  · obtain rfl : s = 0 := congrArg Prod.fst k
    obtain rfl : t = 0 := (congrArg Prod.snd k).symm.trans (mulVec_zero φ)
    exact (congrArg _ (funext fun _ => Rat.cast_zero)).trans (mulVec_zero _)
omit v in
theorem sd_bound_under_equiv {e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n} (h : is_product_embedding e) {x y} (u : x ∈ D.X) (w : y ∈ D'.X) (a : y ∈ algebraic_hull_set D'.L D.L x) :
    E.sd (vec_concat e x y) ≤ D.sd x := by
  obtain ⟨G, a, b, c⟩ := a
  refine (spectral_distortion_product_bound h (G := G.map (matrix_sum_linear_map ℚ e)) ⟨(product_domain_iff h x y).2 ⟨u, w⟩, ?_, (Submodule.span_le (p := (real_span_lie _).comap (matrix_sum_linear_map ℝ e))).2 ?_ b⟩).trans
    (add_le_of_nonpos_right ((dimension_monotone_in_submodule inf_le_left).trans ?_))
  · rintro _ ⟨p, s, rfl⟩ _ ⟨q, t, rfl⟩
    exact ⟨_, a p s q t, (product_adjoint_mul_compat h _ _ _ _).symm⟩
  · rintro _ ⟨p, s, rfl⟩
    exact (congrArg (· ∈ real_span_lie _) (block_diag_rat_cast p.1 p.2)).mp (L.coe_mem_real_span ⟨p, s, rfl⟩)
  · suffices k : real_span_lie (proj_second_component e (G.map (matrix_sum_linear_map ℚ e))) ⊓ D'.pp y = ⊥ from le_of_eq (by rw [data_bundle_almost_complex_lattice_automorphic.product_height, k, finrank_bot]; rfl)
    refine eq_bot_iff.2 fun t s => ?_
    have : ad D'.L ℝ y *ᵥ t = 0 := L.ad_real_span_closure (W := ⊥) (U := proj_second_component e (G.map (matrix_sum_linear_map ℚ e))) (fun r ⟨p, i, j⟩ => c r (by
      obtain ⟨delta_x_expansion_sum, delta_eq_difference⟩ : p.1 = 0 ∧ p.2 = r := (sum_embedding_injective _ _ _ _).1 j
      rw [← delta_x_expansion_sum, ← delta_eq_difference]
      exact i)) t s.1
    exact neg_eq_zero.1 ((L.ad_y_squared_neg_one w s.2).symm.trans (by rw [this, mulVec_zero]))
include zp in
theorem domain_implies_target (h : OpSubgroupStructure D Γ 𝓕) : minimal_hull_implication D.L D.y₀ Γ := fun m L' P p V w => by
  suffices k : is_minimal_variety D.L D.y₀ Γ (algebraic_hull_set D.L L' P) V → structured_set_def D.L D.y₀ Γ V from
    ⟨fun d => k fun W c l => d W c ((inter_subset_inter_left _ (subset_of_in _ _ P)).trans l), k⟩
  obtain ⟨E, e, perm_cond_apply⟩ := prime_span_is_prime ⟨m, L', P, p⟩ D
  have a := arithmetic_condition_from_level_orbit_closure_and_subspace_codimension v.lv ((v.fintype_index ⟨m, L', P, p⟩).1 3 three_pos)
  obtain ⟨Δ, g, b⟩ := product_extension_exists perm_cond_apply v a h.ar
  unfold is_irreducible_component_irreducible_component_dimension_3 at w
  unfold is_minimal_variety structured_set_def
  rw [h.e] at w ⊢
  rw [y0_map_eq_fun_comp]
  exact fun d => span_powers_eq_adjoin v zp perm_cond_apply g (compatible_structure_canonical_family v a) h (compatible_structure_canonical_family v b) (lift_to_extended_index _) w fun W c l => d W c fun y t =>
    l ⟨sd_bound_under_equiv perm_cond_apply (lift_to_extended_index _) (filter_set_subset_of_base w.1 t.2) t.1, t.2⟩

end almost_complex_lattice_automorphic.derivation_basis_structure
