import Proofs.bounded_degree_family_2
import Proofs.submodule_congruence_approx
import Proofs.height_bound_tower_transfer
import Proofs.derivation_wronskian_filtration

set_option autoImplicit false
noncomputable section
namespace transcendence_main_conjectures.weierstrass_approx_rank.V
open reduction_valuation_roth Submodule Set Filter derivation_approximation_framework derivation_approximation_framework.submodule_power_finite_generation
open Fintype (card)
open transcendence_main_conjectures.V (over_of_apply ValuationDivisibilityCondition)
open transcendence_bounded_freeness.dual_pair_separation (p_basis_structure approximation_transfer_3 reduction_mod_W CompatibleResidueMapClass map_stab existence_of_constant_main)
open transcendence_bounded_freeness.char_zero_reduction_valuation (good_ring def_bounded_approximation_arrays_2 GoodValuationFamily full_closure_structure_instance reduction_preserves_trace_and_discriminant_foundations_2)
open transcendence_bounded_freeness.char_zero_reduction_valuation.residue_ring_homomorphism (reduction_map_mem_iff_exists_preimage)
open transcendence_bounded_freeness.char_zero_reduction_valuation.valuation_bound_submodule (eventually_prime_reduction_valuation_finite_generation)
open special_subvariety_dynamical_conjectures (dual_algebraic_closure_Q)
def opaque_weierstrass_existence_condition {Ω R τ κ : Type} [Field Ω] [Field R] [Algebra dual_algebraic_closure_Q Ω] [Algebra Ω R] [Algebra dual_algebraic_closure_Q R] [Fintype τ] [Fintype κ] [DecidableEq τ] [DecidableEq κ]
    (W : def_bounded_approximation_arrays_2 dual_algebraic_closure_Q) (t : τ → Ω) (y : κ → R) (z : Option κ → R) (s a N n : ℕ) (V : Submodule Ω R) (K : ℕ → Submodule Ω R) (F₀ : ℕ → Set R) (p : ℕ) (G : Set R) : Prop :=
  ∃ (_ : CompatibleResidueMapClass (W Ω p) (W R p)) (C : _) (j : ℕ) (i : Fin (n + 1)) (F : Submodule (transcendence_bounded_freeness.dual_pair_separation.residue_field_of_W (W Ω p)) (transcendence_bounded_freeness.dual_pair_separation.residue_field_of_W (W R p))), p_basis_structure p (reduction_mod_W (W R p) ∘ Sum.elim (algebraMap Ω R ∘ t) y) C ∧
    p = s * j + (s * (N + i) + 1) ∧ F ≤ map_stab (W Ω p) (W R p) V ∧ derivation_approximation_framework.surjective_pair_condition p (reduction_mod_W _ ∘ y) C (span _ (reduction_mod_W (W R p) '' F₀ p) ^ (a * j) * map_stab _ _ (K i)) F ∧
      (∃ h ≠ 0, ∀ x ∈ insert 1 (range (reduction_mod_W (W R p) ∘ z)), h * x ∈ F) ∧ G = derivation_approximation_framework.submodule_filter_set W V p F
theorem transcendence_basis_family_property_weierstrass_approximation_rank_bound (divisibility_spanning_from_triviality : transcendence_main_conjectures.V.divisibility_spanning_property) (verification_result_combined : transcendence_main_conjectures.V.ideal_family_existence) (lifted_char_poly_eval : derivation_approximation_framework.implies_full_data) (coepp_transfer : derivation_approximation_framework.multivariate_polynomial_vanishing_condition) (pow : derivation_approximation_framework.steinberg_definition) (tag_of : derivation_approximation_framework.uniform_bounded_property) (main_result_assembly_valuation_subring_algebra_extension_invariance : derivation_approximation_framework.limit_system_def) (cert : derivation_approximation_framework.uniform_approximation_bound_derivation_approximation_framework) (init : derivation_approximation_framework.factorization_with_degree_bound) (product_submodule_span_main : derivation_approximation_framework.product_submodule_span_condition)
    (lim : derivation_approximation_framework.degree_preservation_embedding) : transcendence_main_conjectures.V.transcendence_basis_family_property_bounded_degree_family_properties := by
  intro Ω R τ κ _ _ _ _ _ _ _ _ _ _ t y D tangent_struct tb successor_x property_transfer_to_module gt W hW z l le_E_j g degree_bound_s poly_size_bound hg
  have := char_zero_extension dual_algebraic_closure_Q Ω
  have cubic_polynomial_derivation_existence_localization := field_extension_finitely_generated.trans tangent_struct successor_x.fg
  have := m_theorem tangent_struct
  have := m_theorem cubic_polynomial_derivation_existence_localization
  obtain ⟨D₀, f₀, -⟩ := (lifted_char_poly_eval dual_algebraic_closure_Q Ω tangent_struct τ t tb).1
  obtain ⟨D₁, f₁, -⟩ := (lifted_char_poly_eval dual_algebraic_closure_Q R cubic_polynomial_derivation_existence_localization _ _ (transcendence_basis_glue tb successor_x.tb)).1
  obtain ⟨D₃, f₃, -⟩ := (lifted_char_poly_eval dual_algebraic_closure_Q R cubic_polynomial_derivation_existence_localization _ _ poly_size_bound).1
  have rel := (coepp_transfer dual_algebraic_closure_Q Ω R (τ ⊕ κ) κ _ D₁ D Function.Embedding.inr f₁ successor_x (Sum.forall.2 ⟨fun i _ => ⟨t i, rfl⟩, fun i h => absurd ⟨i, rfl⟩ h⟩)).2
  have relative_trdeg_of_embeddings : range (over_of_apply t) = range t := (Fintype.equivFin τ).symm.surjective.range_comp t
  have al : Algebra.IsAlgebraic (IntermediateField.adjoin dual_algebraic_closure_Q (range (over_of_apply t))) Ω := relative_trdeg_of_embeddings ▸ tb.isAlgebraic_field
  obtain ⟨e, h⟩ := divisibility_spanning_from_triviality Ω R successor_x.fg κ y D successor_x (Option κ) z l le_E_j g degree_bound_s gt hg
  obtain ⟨M, x, θ, N₀, half_dim_intersection, variable_radius_two⟩ := h (e + 1)
  have left_kernel_of_one_minus_eps := pair_finset (card κ) e l
  generalize (card κ + 2) ^ 2 * (l + 1) = a at left_kernel_of_one_minus_eps ⊢
  generalize e + l * (e + 1) = e' at left_kernel_of_one_minus_eps half_dim_intersection
  obtain ⟨s, hs, F₀, ⟨monomial_basis_function, log2_color_count⟩, hF⟩ : ∃ s, s = e' * (card κ + 2) + 1 ∧ ∃ F, ValuationDivisibilityCondition W t y D s s F ∧ ∀ p, ∀ g ∈ span Ω {θ ^ (card κ + 2)} * span_of_images Ω x, g ∈ W R p → g ∈ F p :=
    ⟨_, rfl, verification_result_combined Ω R τ κ t y D tangent_struct tb successor_x property_transfer_to_module gt W hW M x θ e' N₀ half_dim_intersection⟩
  rw [← hs] at left_kernel_of_one_minus_eps
  have s1 : 1 < s := hs ▸ Nat.succ_lt_succ (Nat.mul_pos half_dim_intersection.pos (Nat.succ_pos _))
  have s0 := zero_lt_one.trans s1
  have a0 : 0 < a := Nat.pos_of_mul_pos_left ((Nat.mul_pos (Nat.succ_pos _) s0).trans_le left_kernel_of_one_minus_eps)
  have fU := (main_result_assembly_valuation_subring_algebra_extension_invariance Ω R successor_x.fg κ y D successor_x s).1
  have perm_invariant_family_pointwise := (main_result_assembly_valuation_subring_algebra_extension_invariance Ω R successor_x.fg κ y D successor_x (a + 1)).1
  obtain ⟨n, hn⟩ : ∃ n, Module.finrank Ω (cubic_rational_function_identity D (a + 1)) < n := ⟨_, Nat.lt_add_one _⟩
  obtain ⟨l', K, ch, hK⟩ := existence_filtered_submodule_chain successor_x half_dim_intersection (fun a => (D₁ (.inl a)).restrictScalars ℤ) (fun a c => ⟨_, ((f₀.pair_def f₁ c).1 a).symm⟩) (fU.pow a) (Nat.mul_pos s0 a0) n (a + 1)
  have wt : ∀ i, e' * (s * a * l') + (i * (s * a) + (a + 1)) = (s * (e' * l' + i) + 1) * a + 1 := fun i => by ring
  have exponential_growth_bound_height_bound_thue_siegel : ∀ i : Fin (n + 1), (K i).FG := fun i => (fg_of_derivation_expression _ x θ _ _).of_le (hK i i.is_le).2.2
  have cl : ∀ i : Fin (n + 1), approximable_set_matroid_filtration_valuation W t y s (s * (e' * l' + i)) a (cubic_rational_function_identity D s) (K i) (cubic_rational_function_identity D (a + 1)) := fun i => finite_vanishing_set_exists lim hW f₀ f₁ rel s0 fU (exponential_growth_bound_height_bound_thue_siegel i) le_rfl fun g q => by
    rw [← wt]
    exact membership_valuation_iff.2 ((cert Ω R successor_x.fg κ y D successor_x M x θ e' N₀ half_dim_intersection).2 _ _ (hK i i.is_le).2.1 g ((hK i i.is_le).2.2 q))
  choose def_index_map witt_frobenius_correction_poly abs_norm_prod_eq_one unit_inverse_in_group extend_scalars_submodule_theta_series_lie_algebra _ hK' using fun i : Fin (n + 1) => init dual_algebraic_closure_Q Ω R τ κ t y D tangent_struct tb successor_x property_transfer_to_module gt M x θ e' N₀ half_dim_intersection _ _ (hK i i.is_le).2.1 _ (hK i i.is_le).2.2
  have ev := main_approximation_theorem_valuation_power_span_bounds hW f₀ f₁ f₃ fU perm_invariant_family_pointwise hn (fun i l => (hK i l).1) ch (pow_ne_zero (card κ + 2) half_dim_intersection.ne) s0 left_kernel_of_one_minus_eps cl
  generalize e' * l' = N at wt cl ev
  have key : ∀ p, ∃ G : Set R, (∀ g ∈ G, g ∈ cubic_rational_function_identity D (a + 1) ∧ g ∈ W R p) ∧ ((∃ G, opaque_weierstrass_existence_condition W t y z s a N n (cubic_rational_function_identity D (a + 1)) K F₀ p G) → opaque_weierstrass_existence_condition W t y z s a N n (cubic_rational_function_identity D (a + 1)) K F₀ p G) := fun p => by
    by_cases q : ∃ G, opaque_weierstrass_existence_condition W t y z s a N n (cubic_rational_function_identity D (a + 1)) K F₀ p G
    · obtain ⟨G, q⟩ := q
      refine ⟨G, ?_, fun _ => q⟩
      obtain ⟨_, C, j, i, F, -, -, -, -, -, rfl⟩ := q
      exact fun g a => ⟨a.1, a.2.1⟩
    · exact ⟨∅, fun g a => a.elim, fun a => (q a).elim⟩
  choose G hG tg using key
  have ex : ∀ᶠ p in approximation_transfer_3, p % s = 1 → opaque_weierstrass_existence_condition W t y z s a N n (cubic_rational_function_identity D (a + 1)) K F₀ p (G p) := by
    unfold search_witness at ev
    filter_upwards [ev, (full_closure_structure_instance W hW Ω R).1, (full_closure_structure_instance W hW dual_algebraic_closure_Q R).1, (reduction_preserves_trace_and_discriminant_foundations_2 W hW R R).2 _ _ D₁ (derivation_wronskian_property_transfer f₁), eventually_prime_reduction_valuation_finite_generation] with p u ⟨⟨_⟩, _⟩ ⟨⟨_⟩, _, _⟩ c pp q
    obtain ⟨E, f, -⟩ := c
    obtain ⟨C, hC⟩ := existence_of_constant_main p (transcendence_bounded_freeness.dual_pair_separation.residue_field_of_W (W dual_algebraic_closure_Q p)) _ _ _ E pp f
    have e1 : p = s * (p / s) + 1 := q ▸ (Nat.div_add_mod p s).symm
    obtain ⟨i, j, u0, F, u1, primrec_snd_unpair, witt_vector_generator_root_height_bounds_3_2⟩ := u C _ hC e1 (span _ (reduction_mod_W (W R p) '' F₀ p)) (span_mono (image_mono fun g m => (monomial_basis_function p g m).1)) fun b m => by
      obtain ⟨g, g1, g2, rfl⟩ := reduction_map_mem_iff_exists_preimage.1 m
      exact subset_span ⟨g, hF p g (((mul_comm _ _).trans_le (mul_le_mul' le_rfl variable_radius_two)) g1) g2, rfl⟩
    exact tg p ⟨_, _, C, j, i, F, hC, u0, u1, primrec_snd_unpair, witt_vector_generator_root_height_bounds_3_2, rfl⟩
  refine ⟨s, s1, G, ⟨hG, fun I _ _ L _ _ _ _ ι power_2 => ?_⟩, ex.mono fun p q pm => ?_⟩
  swap
  · obtain ⟨_, C, j, i, F, -, -, l, -, ⟨u, u0, hu⟩, e⟩ := q pm
    have linear_form_in_pi_rho : ∀ x ∈ F, ∃ g ∈ G p, reduction_mod_W (W R p) g = x := fun x hx => by
      obtain ⟨g, g1, g2, rfl⟩ := reduction_map_mem_iff_exists_preimage.1 (l hx)
      exact ⟨g, e.ge ⟨g1, g2, hx⟩, rfl⟩
    obtain ⟨g, g1, g2⟩ := linear_form_in_pi_rho _ (hu 1 (.inl rfl))
    rw [mul_one] at g2
    subst g2
    exact ⟨g, g1, u0, fun i => linear_form_in_pi_rho _ (hu _ (.inr ⟨i, rfl⟩))⟩
  obtain ⟨fL, -, -, power_convex_result, -⟩ := pow.2 Ω R successor_x.fg property_transfer_to_module L I ι power_2
  replace fL := field_extension_finitely_generated.trans tangent_struct fL
  have := m_theorem fL
  obtain ⟨⟨D₂, f₂, un⟩, -⟩ := lifted_char_poly_eval dual_algebraic_closure_Q L fL _ (Z t y ι) (transcendence_basis_glue tb (power_convex_result κ y successor_x.tb))
  obtain ⟨M₀, quadratic_form_expr, hM, snoc_extend⟩ := log2_color_count I L ι power_2
  have : ∀ i : Fin (n + 1), ∃ (U : Submodule dual_algebraic_closure_Q L) (c : ℕ), U.FG ∧ span Ω (U : Set L) = pm ι (K i) ∧ ∀ g ∈ U, good_function_structure_probabilistic_independence_bounds dual_algebraic_closure_Q t y ι ((s * (N + i) + 1) * a + 1) c (over_of_apply t) g := fun i => by
    obtain ⟨c, q⟩ := hK' i I
    obtain ⟨U, c', u1, primrec_snd_unpair, witt_vector_generator_root_height_bounds_3_2⟩ := transcendence_main_conjectures.delta_integrality_discriminant.V.support_constraint tag_of (over_of_apply t) al (q L ι power_2)
    rw [wt] at witt_vector_generator_root_height_bounds_3_2
    exact ⟨U, c', u1, by rw [primrec_snd_unpair, span_product_of_algebra_maps, extend_scalars_submodule_theta_series_lie_algebra], witt_vector_generator_root_height_bounds_3_2⟩
  choose 𝒦 c large_exponent_constant degree_formula_local_embedding_approximation unit_shift_lemma using this
  choose M' a1 a2 a3 using fun i => one_2 product_submodule_span_main lim hW f₀ f₁ f₂ un fU (exponential_growth_bound_height_bound_thue_siegel i) perm_invariant_family_pointwise quadratic_form_expr (large_exponent_constant i) s0 relative_trdeg_of_embeddings.ge (cl i) (degree_formula_local_embedding_approximation i) (unit_shift_lemma i) hM
  refine ⟨⨆ i, M' i, fg_iSup _ a1, fun g hg => ?_, ?_⟩
  · have : ⨆ i, M' i ≤ pred_submodule_extension dual_algebraic_closure_Q (a + 1) t y ι ((card τ + 1) * (a + 1)) (over_of_apply t) ⊓ (pm ι (cubic_rational_function_identity D (a + 1))).restrictScalars dual_algebraic_closure_Q :=
      iSup_le fun i g x => ⟨pred_extension_iff.2 (a2 i g x).1, (a2 i g x).2⟩
    exact ⟨pred_extension_iff.1 (this hg).1, (this hg).2⟩
  · unfold search_witness at a3
    filter_upwards [eventually_all.2 a3, ex, snoc_extend] with p u q snoc_extend pm _ T hT
    obtain ⟨_, C, j, i, F, c1, c2, matrix_divisibility_implies_subspace_preservation, four_element_fin_vector, -, e⟩ := q pm
    rw [e] at hT
    exact (u i C j c1 c2 (F₀ p) (fun g m => (monomial_basis_function p g m).2) F matrix_divisibility_implies_subspace_preservation four_element_fin_vector (snoc_extend pm) T hT).trans (span_mono fun a u => ⟨u.1, u.2.imp fun _ v => ⟨mem_iSup_of_mem _ v.1, v.2⟩⟩)
end transcendence_main_conjectures.weierstrass_approx_rank.V
