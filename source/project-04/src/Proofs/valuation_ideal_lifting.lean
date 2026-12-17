import Proofs.valuation_submodule_constructions
import Proofs.submodule_power_bounds_2
import Proofs.reduction_map_determinant_transfer
import Proofs.valuation_subring_properties
set_option autoImplicit false

namespace transcendence_main_conjectures.valuation_ideal_approx.C
open IntermediateField Set Submodule Filter derivation_approximation_framework
open derivation_approximation_framework.dvr_transcendence_basis_embedding.field_lifting_and_implicit_function (reduction_structure_residue_map_module_structure valuation_log_sup mapped_sub bound_span)
open derivation_approximation_framework.reduction_mod_ideal_transfer (m_theorem derivation_wronskian_property_transfer nz reduction_maps_element_into_image colon_mono_residue_map_module_structure)
open transcendence_bounded_freeness.dual_pair_separation (approximation_transfer_3 reduction_mod_W map_stab CompatibleResidueMapClass)
open transcendence_bounded_freeness.char_zero_reduction_valuation (good_ring def_bounded_approximation_arrays_2 GoodValuationFamily full_closure_structure_instance reduction_preserves_trace_and_discriminant_foundations_2)
open transcendence_bounded_freeness.char_zero_reduction_valuation.residue_ring_homomorphism (residue_of_not_mem indicator_of_zero_is_zero norm_one_residue_norm_map indicator_multiplicative_on_set indicator_subtractive_on_set reduction_map_mem_iff_exists_preimage)
open Fintype (card)
open special_subvariety_dynamical_conjectures (dual_algebraic_closure_Q)

theorem valuation_ideal_product_le_product_of_products {K K' : Type} [Field K] [Field K'] [Algebra K K'] (W : ValuationSubring K) (W' : ValuationSubring K') [CompatibleResidueMapClass W W'] (U U' : Submodule K K') :
    map_stab W W' U * map_stab W W' U' ≤ map_stab W W' (U * U') := mul_le.2 fun _ a _ b => by
  obtain ⟨g, m, w, rfl⟩ := reduction_map_mem_iff_exists_preimage.1 a
  obtain ⟨g', m', w', rfl⟩ := reduction_map_mem_iff_exists_preimage.1 b
  rw [← indicator_multiplicative_on_set w w']
  exact reduction_maps_element_into_image (Submodule.mul_mem_mul m m')
theorem map_submodule_product_eventually {K K' : Type} [Field K] [Field K'] [Algebra K K'] (W : ValuationSubring K) (W' : ValuationSubring K') [CompatibleResidueMapClass W W'] (U : Submodule K K') (n : ℕ) :
    map_stab W W' U ^ n ≤ map_stab W W' (U ^ n) := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero, Submodule.one_le, ← norm_one_residue_norm_map (W := W')]
    exact reduction_maps_element_into_image (Submodule.one_le.1 le_rfl)
  | succ n q =>
    rw [pow_succ, pow_succ]
    exact (mul_le_mul' q le_rfl).trans (valuation_ideal_product_le_product_of_products W W' _ _)
theorem eventually_lifting_element_from_finitely_generated_module {W : def_bounded_approximation_arrays_2 dual_algebraic_closure_Q} (red : GoodValuationFamily W) {S : Type} [Field S] [Algebra dual_algebraic_closure_Q S] [good_ring dual_algebraic_closure_Q S] {N : Submodule dual_algebraic_closure_Q S} (fN : N.FG) (T : Finset S) :
    ∀ᶠ p in approximation_transfer_3, ∀ c ≠ 0, c ∈ reduction_mod_W (W S p) '' N → (∀ y ∈ T, reduction_mod_W (W S p) y * c ∈ reduction_mod_W (W S p) '' N) → ∃ h ∈ N, (∀ y ∈ T, y * h ∈ N) ∧ reduction_mod_W (W S p) h = c := by
  classical
  have : good_ring dual_algebraic_closure_Q dual_algebraic_closure_Q := m_theorem (fg_top_iff.2 inferInstance)
  obtain ⟨P, hP⟩ := alg_closed_preservation N
  induction T using Finset.induction_on with
  | empty => exact .of_forall fun p c _ ⟨h, m, e⟩ _ => ⟨h, m, fun _ n => (Finset.notMem_empty _ n).elim, e⟩
  | insert y T _ ih =>
    obtain ⟨U, fU, hU⟩ := sub_2 fN T
    filter_upwards [ih, transcendence_bounded_freeness.char_zero_reduction_valuation.residue_ring_homomorphism.linear_map_preserves_reduction red fU (P ∘ₗ LinearMap.mulLeft dual_algebraic_closure_Q y), transcendence_bounded_freeness.char_zero_reduction_valuation.residue_ring_homomorphism.linear_map_preserves_reduction red ((fN.map (LinearMap.mulLeft dual_algebraic_closure_Q y)).sup fN) P, red.mem S y] with p a b d my c c0 m k
    obtain ⟨h, h1, h2, rfl⟩ := a c c0 m fun y' q => k y' (Finset.mem_insert_of_mem q)
    have w : h ∈ W S p := by_contra fun n => c0 (residue_of_not_mem n)
    obtain ⟨n, n1, shift_two, degree_triple⟩ : ∃ n ∈ N, n ∈ W S p ∧ reduction_mod_W (W S p) n = reduction_mod_W (W S p) y * reduction_mod_W (W S p) h := by
      obtain ⟨n, n1, degree_triple⟩ := k y (Finset.mem_insert_self _ _)
      by_cases o : n ∈ W S p
      · exact ⟨n, n1, o, degree_triple⟩
      · exact ⟨0, zero_mem _, zero_mem _, indicator_of_zero_is_zero.trans ((residue_of_not_mem o).symm.trans degree_triple)⟩
    have z := (d (y * h - n) (sub_mem (mem_sup_left ⟨h, h1, rfl⟩) (mem_sup_right n1)) (sub_mem (mul_mem my w) shift_two)).2 (by rw [indicator_subtractive_on_set (mul_mem my w) shift_two, indicator_multiplicative_on_set my w, degree_triple, sub_self])
    rw [map_sub, (hP n).2 n1, sub_zero] at z
    obtain ⟨h', u, z', e⟩ := (b h ((hU h).2 ⟨h1, h2⟩) w).1.2 z
    exact ⟨h', ((hU _).1 u).1, (Finset.forall_mem_insert _ _ _).2 ⟨(hP _).1 z', ((hU _).1 u).2⟩, e⟩

theorem existence_nonzero_element_in_module_with_derivations {W : def_bounded_approximation_arrays_2 dual_algebraic_closure_Q} (red : GoodValuationFamily W) {S σ ι τ : Type} [Field S] [Algebra dual_algebraic_closure_Q S] [good_ring dual_algebraic_closure_Q S] [Fintype σ] [DecidableEq σ] [Fintype ι] [DecidableEq ι] [Fintype τ] [DecidableEq τ]
    {w : σ → S} {Δ : σ → Derivation dual_algebraic_closure_Q S S} (f : tangent_space_structure w Δ) {t : ι → S} {z : τ → S} {Δ' : ι ⊕ τ → Derivation dual_algebraic_closure_Q S S} (f' : tangent_space_structure (Sum.elim t z) Δ') {s : ℕ} (s0 : 0 < s)
    {G H N : Submodule dual_algebraic_closure_Q S} {U : Set S} (fN : N.FG) (u : U ⊆ N) (kernel_induced_distance : transcendence_bounded_freeness.char_zero_reduction_valuation.good_function_structure_probabilistic_independence_bounds W w s G {s + 1} (fun _ => H) U) {q y : S} (q0 : q ≠ 0) (y_is_nonzero : y ≠ 0) (my : y ∈ H)
    (le : span dual_algebraic_closure_Q {q} * (span dual_algebraic_closure_Q (insert 1 (range t)) ^ (card ι * (2 * s)) * span dual_algebraic_closure_Q (insert 1 (range z)) ^ ((card τ + 2) * s)) ≤ G) : ∃ h ≠ 0, h ∈ N ∧ ∀ j, z j * h ∈ N := by
  classical
  have : good_ring dual_algebraic_closure_Q dual_algebraic_closure_Q := m_theorem (fg_top_iff.2 inferInstance)
  have e0 : ∃ᶠ p in approximation_transfer_3, p.Prime ∧ p ≡ 1 [MOD s] := frequently_inf_principal.2 ((Nat.frequently_atTop_modEq_one s0.ne').mono fun _ a => ⟨a.1, a⟩)
  have e1 : ∀ᶠ p in approximation_transfer_3, (card τ + 2) * (s + 1) ≤ p := mem_inf_of_left (eventually_ge_atTop _)
  obtain ⟨p, ⟨pp, p1⟩, l, ⟨⟨o⟩, _, _⟩, q_bracket_bound, pm_identity, ev_negation_identity, n1, shift_two, four_arg_typed_product⟩ := (e0.and_eventually (e1.and ((full_closure_structure_instance W red dual_algebraic_closure_Q S).1.and (((reduction_preserves_trace_and_discriminant_foundations_2 W red S S).2 σ w Δ (derivation_wronskian_property_transfer f)).and
    (((reduction_preserves_trace_and_discriminant_foundations_2 W red S S).2 _ _ Δ' (derivation_wronskian_property_transfer f')).and (Eventually.and kernel_induced_distance ((nz red q0).and ((nz red y_is_nonzero).and (eventually_lifting_element_from_finitely_generated_module red fN (Finset.univ.image z)))))))))).exists
  have l' : s + 1 ≤ p := (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans l
  obtain ⟨j, hj⟩ := (Nat.modEq_iff_dvd' l').1 (Nat.ModEq.trans (Nat.add_mod_left s 1) p1.symm)
  replace hj : p = s * j + (s + 1) := by omega
  obtain ⟨D, r, -⟩ := q_bracket_bound
  obtain ⟨D', r', -⟩ := pm_identity
  obtain ⟨C, c⟩ := transcendence_bounded_freeness.dual_pair_separation.existence_of_constant_main _ _ _ σ _ D pp r
  obtain ⟨C', c'⟩ := transcendence_bounded_freeness.dual_pair_separation.existence_of_constant_main _ _ _ _ _ D' pp r'
  have one_le_I1 : ∀ A : Set S, 1 ∈ map_stab (W dual_algebraic_closure_Q p) (W S p) (span dual_algebraic_closure_Q (insert 1 A)) := fun A => by
    rw [← norm_one_residue_norm_map (W := W S p)]
    exact reduction_maps_element_into_image (subset_span (mem_insert _ _))
  obtain ⟨a, a0, a1, a2⟩ := eval_shift_hom C (reduction_mod_W (W S p) ∘ Sum.elim t z) c'.gen c.lin ((c.mon fun _ => ⟨p - 1, Nat.sub_lt pp.pos one_pos⟩).trans (if_pos fun _ => Nat.sub_add_cancel pp.one_le))
    (one_le_I1 (range t)) (fun i => reduction_maps_element_into_image (subset_span (.inr ⟨i, rfl⟩))) (one_le_I1 (range z)) (fun i => reduction_maps_element_into_image (subset_span (.inr ⟨i, rfl⟩))) n1 shift_two (reduction_maps_element_into_image (mem_span_singleton_self q)) (reduction_maps_element_into_image my)
    (((mul_le_mul' le_rfl ((mul_le_mul' (map_submodule_product_eventually _ _ _ _) (map_submodule_product_eventually _ _ _ _)).trans (valuation_ideal_product_le_product_of_products _ _ _ _))).trans (valuation_ideal_product_le_product_of_products _ _ _ _)).trans (colon_mono_residue_map_module_structure _ _ le)) hj l (ev_negation_identity C c j _ (Finset.mem_singleton_self _) hj)
  obtain ⟨h, h1, h2, rfl⟩ := four_arg_typed_product a a0 (image_mono u a1) fun y m => by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 m
    exact image_mono u (a2 i)
  exact ⟨h, fun e => a0 (e ▸ indicator_of_zero_is_zero), h1, fun j => h2 _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))⟩

theorem local_hom_preserves_valuation (lifted_char_poly_eval : derivation_approximation_framework.implies_full_data) (valuation_extension_property_instance : derivation_approximation_framework.valuation_extension_property_derivation_approximation_framework) (height_function_diameter_properties_from_analyticity : derivation_approximation_framework.height_function_diameter_properties_derivation_approximation_framework) (lim : derivation_approximation_framework.degree_preservation_embedding) (hres : derivation_approximation_framework.residue_field_transfer_property) : main_approximation_statement_valuation_ideal_approximation := by
  intro L S σ ι τ _ _ _ _ _ _ _ _ O φ i u E w t z s G η q y value_group_s lo cs f monomial_weight un hw fin2_to_int_embedding s0 constraint_function isomorphism_property_O q0 y_is_nonzero hη hG
  classical
  obtain ⟨W, red⟩ := transcendence_bounded_freeness.char_zero_reduction_valuation.char_zero_algebraic_extension (k := dual_algebraic_closure_Q)
  obtain ⟨d, valuation_subring_from_family, -, -, -, k⟩ := valuation_extension_property_instance dual_algebraic_closure_Q L f.fg σ O u i monomial_weight
  obtain ⟨element_of_S_j, place_log_bound⟩ := k S φ w value_group_s lo cs hw
  have := m_theorem f.fg
  have := m_theorem element_of_S_j
  obtain ⟨Δ, f₁, -⟩ := (lifted_char_poly_eval dual_algebraic_closure_Q S element_of_S_j _ w place_log_bound).1
  obtain ⟨Δ', f₂, -⟩ := (lifted_char_poly_eval dual_algebraic_closure_Q S element_of_S_j _ _ fin2_to_int_embedding).1
  obtain ⟨M, quadratic_form_expr, kernel_induced_distance, -, l⟩ := lim W red L σ u s (s + 1) _ _ s0 constraint_function (fg_span_singleton η) E f
  have h_aeval_in_o : ∀ m ∈ M, u i * m ∈ O := fun m q => valuation_log_sup height_function_diameter_properties_from_analyticity f d monomial_weight un (l O d 0 _ (inv_ne_zero un.1) (.inl ⟨1, by
    rw [map_inv₀]
    exact one_lt_pow₀ ((one_lt_inv₀ ((Valuation.pos_iff _).2 un.1)).2 un.2.1) s0.ne', fun g a => pred_zero_iff.2 ((O.valuation_le_one_iff g).2 (isomorphism_property_O g a))⟩) m q)
  obtain ⟨N, fN, hN⟩ := mapped_sub cs quadratic_form_expr h_aeval_in_o
  have derivation_valuation_product_estimate := hres W red L σ u s (s + 1) _ _ s0 constraint_function (fg_span_singleton η) S O i φ w M monomial_weight un value_group_s lo cs hw quadratic_form_expr isomorphism_property_O (fun b q => by
    obtain ⟨a, p, a', p', rfl⟩ := Submodule.mem_sup.1 q
    obtain ⟨c, rfl⟩ := mem_span_singleton.1 p
    rw [mul_add, mul_smul_comm, Algebra.smul_def]
    exact add_mem (mul_mem (d.2 c) hη.1) (h_aeval_in_o a' p')) kernel_induced_distance
  obtain ⟨h, h0, h1, h2⟩ := existence_nonzero_element_in_module_with_derivations red f₁ f₂ s0 fN (U := sub_of_unit φ ((u i * ·) '' M)) (fun b ⟨a, ⟨m, q, e⟩, e'⟩ => (hN b).2 ⟨m, q, h_aeval_in_o m q, (congrArg φ (Subtype.ext e)).trans e'⟩) derivation_valuation_product_estimate q0 y_is_nonzero
    (subset_span ⟨⟨_, hη.1⟩, ⟨η, mem_span_singleton_self η, rfl⟩, hη.2⟩) (mul_le.2 fun a p x m => by
      obtain ⟨c, rfl⟩ := mem_span_singleton.1 p
      obtain ⟨g, b, e⟩ := hG x m
      rw [smul_mul_assoc]
      exact smul_mem _ c (subset_span ⟨⟨g, e.1⟩, b, e.2⟩))
  refine ⟨h, h0, fun p mp => ?_⟩
  obtain ⟨m, a, e⟩ := (hN (h * p)).1 (by
    rcases mp with rfl | ⟨j, rfl⟩
    · rwa [mul_one]
    · rw [mul_comm]
      exact h2 j)
  exact ⟨m, e, fun U entrywise_differentiability_quadratic_form_factorization n β h_beta_3 x y => l U entrywise_differentiability_quadratic_form_factorization n β h_beta_3 (.inr ⟨x, bound_span y entrywise_differentiability_quadratic_form_factorization.2⟩) m a⟩

theorem extend_derivation_to_tensor (lifted_char_poly_eval : derivation_approximation_framework.implies_full_data) (valuation_extension_property_instance : derivation_approximation_framework.valuation_extension_property_derivation_approximation_framework) (height_function_diameter_properties_from_analyticity : derivation_approximation_framework.height_function_diameter_properties_derivation_approximation_framework) (rel : derivation_approximation_framework.multivariate_polynomial_vanishing_condition) (differential_ideal_condition_holds_algebraic_independence_transfer_4 : derivation_approximation_framework.def_differential_ideal_condition) (lim : derivation_approximation_framework.degree_preservation_embedding) (hres : derivation_approximation_framework.residue_field_transfer_property) (C_implies_main_result : transcendence_main_conjectures.C.witt_vector_axioms) : transcendence_main_conjectures.C.complex_finite_type_ranking := by
  intro k _ _ L S σ τ _ _ _ _ _ _ _ _ O φ u i E ε v Δ value_group_s lo cs f monomial_weight un fatou_component f' μ z g c a w m m0 monotone_in_g_independence_valuation mu_is_nonzero μ1 fin2_to_int_embedding degree_bound_s c0 hw hc
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap dual_algebraic_closure_Q k).injective
  have e : ∀ x b, b ∈ transcendence_main_conjectures.C.reduction_mod_W φ (u i) E μ x ↔ bounded_degree_condition_witness_weighted_valuation φ (u i) E μ x b := fun x b =>
    ⟨fun ⟨a, ⟨g, p, q⟩, r⟩ => ⟨g, (((C_implies_main_result k L f.fg σ u E f).1 μ x).1 g).1 p, (show u i ^ x * g = a from q).symm ▸ a.2, (congrArg φ (Subtype.ext q)).trans r⟩,
      fun ⟨g, p, q⟩ => ⟨⟨_, q.1⟩, ⟨g, (((C_implies_main_result k L f.fg σ u E f).1 μ x).1 g).2 p, rfl⟩, q.2⟩⟩
  simp only [e] at hw hc ⊢
  exact approximation_iteration_step lifted_char_poly_eval rel differential_ideal_condition_holds_algebraic_independence_transfer_4 (local_hom_preserves_valuation lifted_char_poly_eval valuation_extension_property_instance height_function_diameter_properties_from_analyticity lim hres) ε value_group_s lo cs f un fatou_component f'.tb m0 monotone_in_g_independence_valuation mu_is_nonzero μ1 fin2_to_int_embedding degree_bound_s c0 hw hc
end transcendence_main_conjectures.valuation_ideal_approx.C
