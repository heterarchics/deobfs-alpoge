import Proofs.inductive_fiber_predicates
import Proofs.cocycle_proportionality_valuation

set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
namespace automorphic_transfer_framework.function_class_existence
open almost_complex_lattice_automorphic augmented_filter_structure Matrix
open matrix_quadratic_form_bounds (valid_params_probabilistic_independence_bounds triplet_structure)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M : ℕ} {B : augmented_filter_structure g} {V W : Set (B.P r)} {l l' : B.L r} {p q : B.P r}
theorem _root_.diophantine_height_bound.lower_bound_implies_property {infinite_place_coefficient_data : ℕ} (lb : diophantine_height_bound.good_structure_bundle infinite_place_coefficient_data) (a : main_hypotheses_bundle_automorphic_transfer_framework_3) (x : full_theorem_hypotheses) : diophantine_height_bound.main_implication_chain_automorphic_transfer_framework infinite_place_coefficient_data := by
  intro matrix_conjugate t gamma_existence_2 l1 _ _ fx _ _ al sum_x_coords cm S mk g
  refine good_triples_height.holds_for_all_matrices.mono (good_triples_height.holds_for_all_matrices.tower_le_prod (lb.good g) (good_triples_height.holds_for_all_matrices.tower_le_prod (al g) (mk g))) ?_
  rintro M M0 ⟨⟨c, 𝒯, hg⟩, al, mk⟩ r 𝔲 𝒟 ad_J_is_idempotent_cubed B
  obtain ⟨mul_e2_eq_self, az⟩ := (S.C B.D).base M M0 ad_J_is_idempotent_cubed
  replace al := al r 𝔲 𝒟 ad_J_is_idempotent_cubed B _ _ _ mul_e2_eq_self
  obtain ⟨ζ₁, integer_matrix_one, mk⟩ := mk r 𝔲 𝒟 ad_J_is_idempotent_cubed B
  obtain ⟨h_q, z0, f_i_nonzero⟩ := algebraic_fixed_point (theta_series_lie_algebra.iff_is_algebraic.1 (theta_series_lie_algebra.reciprocal_even_square_is_algebraic M0)) az
  obtain ⟨ζ, z, f⟩ := algebraic_fixed_point z0 integer_matrix_one
  have b := a.b.ps_val_galois g r M c 𝒯 hg
  obtain ⟨L1, L2⟩ := l1 g r B
  replace L1 := L1 𝔲 𝒟.symm
  have no : ∀ {l : B.L r} {p}, good_sequence_properties l p → compatible_tau_lie l p := fun h => ((L2 _ _).1 h).1
  have h_approx_bound_25 : ∀ {l : B.L r} {p}, good_sequence_properties l p → shifted_set l p ⊆ B.X r := fun h => ((L2 _ _).2 (no h)).2.1
  have set_def : ∀ {l : B.L r} {p}, good_sequence_properties l p → augmented_filter_structure.jet_universe_contains_special_set M (shifted_set l p) ⊆ B.X r := fun h _ u =>
    let ⟨_, k, _⟩ := exists_dominating_lie_element a t l1 ad_J_is_idempotent_cubed h u
    h_approx_bound_25 k.1 ((L2 _ _).2 (no k.1)).1
  refine ⟨ζ, z, ?_, ?_, fun p hp => ⟨⟨⟨_, p, (L1 p hp).1, le_sup_right, rfl⟩, element_in_closure ((L2 _ _).2 (no (L1 p hp).1)).1⟩, ?_⟩,
    fun σ s p hp => ?_, fun N => ?_⟩
  · obtain ⟨𝔭, hp, h⟩ := (a.l.orbit_stabilizer_axioms_2 g r).2.1
    obtain ⟨τ, hτ⟩ := (a.G.f.complexification_tensor_lift g).2.2.2
    have m : (_, B.D.y₀) ∈ B.X r := ⟨((a.l.orbit_decomposition_axioms_2 g r).2.1 τ hτ 0 0 isSymm_zero).1, mem_connectedComponentIn B.D.mem⟩
    have A : ∀ p ∈ B.X r, good_sequence_properties (𝔭, ⊤) p := fun p u => ⟨(h p.1 u.1).1, maps_into_E_X u, fun _ _ _ _ => trivial, L.mem_real_span_top⟩
    exact ⟨_, _, A _ m, fun Y u => (hp Y).2 ((L1 _ m).2.1.1.2.1 Y u),
      Set.Subset.antisymm (fun p u => element_in_closure ((((L2 _ _).1 (A _ m)).2 p).2 (A p u))) (set_def (A _ m))⟩
  · rintro _ ⟨l, q, h, u, rfl⟩
    obtain ⟨N, hN⟩ := exists_uniform_degree 𝒟
    have cc : ∀ k, ContinuousOn (fun T => theta_series_lie_algebra.co M T k) (theta_series_lie_algebra.extended_siegel_domain g r) := fun k T v =>
      (((a.b.hB1 g r).1 T v).2.2.1 _).continuousAt.continuousWithinAt
    refine ⟨(al l q (no h) u).1, ratio_field_extension a.G.f.valuation_bounds_3 (fun i => ContinuousOn.mul (continuousOn_finset_prod _ fun k _ =>
      ((cc k).comp continuousOn_fst fun p v => (set_def h v).1).pow _)
      (((x.frame_topology_imply_algebra_automorphic_forms_approximation_3 B.D).2.1 _ (mul_e2_eq_self.jet_implies i.2).1).1.comp continuousOn_snd fun p v => (set_def h v).2))
      (fun p v => product_nonzero_if_factors_nonzero (𝒟.spectrum_ncard (set_def h v).1) (mul_e2_eq_self.model.ne _ (set_def h v).2)) fun p v => ?_⟩
    obtain ⟨l', k, -⟩ := exists_dominating_lie_element a t l1 ad_J_is_idempotent_cubed h v
    refine closure_mono (fun w m => ?_) (sum_x_coords g r B M c 𝒯 hg l' p k.1)
    refine ⟨k.2 m.1, fun i j => ?_⟩
    obtain ⟨o, ho⟩ := (b.off w.1 m.1.1.1).2 none
    exact (pairwise_product_ratio_factors (x := 𝒟.θ w.1) (x' := (S.C B.D).θ M w.2) j i).symm ▸
      mul_mem (ratio_of_monomial_evals_in_subfield hN (Function.ne_iff.2 ⟨_, ho⟩) m.2.1 _ _) (cm _ _ M _ M0 ad_J_is_idempotent_cubed m.2.2 _ _)
  · rintro _ ⟨⟨l, q, h, u, rfl⟩, m⟩
    obtain ⟨l', k, k'⟩ := exists_dominating_lie_element a t l1 ad_J_is_idempotent_cubed h m
    exact hull_idempotent_subset a (h_approx_bound_25 h) ((lie_ideal_kernel_subset (l := combined_lie_algebra 𝔲 p) ⟨sup_le (k.1.1.point_stabilizer_le_submodule a.l) (k' 𝔲 u), sInf_le k.1.2.2⟩ p).trans k.2)
  · obtain ⟨s1, s2⟩ := f_i_nonzero σ (f σ s).1
    obtain ⟨T, u, m, c1⟩ := a.b.galois_equivariance g r M M0 hg.p_adic_main_theorem σ s1 p.1 hp.1
    obtain ⟨e1, e2⟩ := (S.C B.D).ex M σ M0 ad_J_is_idempotent_cubed s2
    obtain ⟨q, v, m', c2⟩ := e1 p.2 hp.2
    have c0 := relation_composition_proportionality_valuation_and_cocycle_theory 𝒟 (p := p) (p' := (T, q)) c1 (e2 _ _ _ m' c2)
    obtain ⟨w, n⟩ := (mk σ (f σ s).2 p hp).2 _ c0
    have matrix_right_inverse := (L1 p hp).2.2.2
    have matrix_left_inverse := (L1 _ c0.2.1).2.2.2
    rw [(a.b.sigma_invariance g r σ _ _ u 𝔲 m 𝒟.symm).1, (a.G.conj g σ _ _ _ m.pure).1, (matrix_conjugate S B.E σ _ _ w n).1, ← matrix_right_inverse] at matrix_left_inverse
    exact ⟨_, c0, Nat.add_right_cancel ((al _ _ (no (L1 _ c0.2.1).1) le_sup_right).2.trans ((Nat.add_right_cancel matrix_left_inverse).trans
      (al _ p (no (L1 p hp).1) le_sup_right).2.symm))⟩
  · obtain ⟨c', F, c0, main_upper_bound_expression, gamma_existence_2⟩ := gamma_existence_2 g r B
    choose 𝒩 h_n h_up_result using fun p : gl_int B.E.n × B.D.cone_data_approximation_admissibility => (fx g r B).2 p.1 p.2 c' N c0
    obtain ⟨s, hs⟩ := b.fin
    have proper_subgroup_existence := ((x.idx B.D).1 M M0).2
    refine ((s.finite_toSet.prod ((Set.finite_range fun k : _ ⧸ (B.D.tag_of M).subgroupOf (B.D.tag_of 1) => k.out.1).prod
      (main_upper_bound_expression.biUnion fun p _ => h_n p))).image fun k => augmented_filter_structure.jet_universe_contains_special_set M (map_submodule_by_linear k.1⁻¹ k.2.1⁻¹ '' {z | good_sequence_properties k.2.2 z})).subset ?_
    rintro _ ⟨-, l, q, h, sz, rfl⟩
    obtain ⟨γ, g1, δ, g2, k, matrix_right_inverse, matrix_left_inverse⟩ := gamma_existence_2 q (h_approx_bound_25 h ((L2 _ _).2 (no h)).1)
    obtain ⟨η, -, -, -, t2⟩ := (t g r B).1 γ g1 δ g2
    obtain ⟨l', -, -, sum_bounded_by_next_growth, opaque_implication_3⟩ := t2 l
    obtain ⟨-, implies_four_properties, implies_conjunction_of_properties, -⟩ := opaque_implication_3 q (no h)
    obtain ⟨γ', eta2_over_eta3_cubed, analytic_zeta_polynomial_dependence_result, integer_null_vector_existence_result⟩ := (hs γ g1).2
    have existence_bound_lie_auxiliary := QuotientGroup.eq.1 (QuotientGroup.out_eq' (s := (B.D.tag_of M).subgroupOf (B.D.tag_of 1))
      (QuotientGroup.mk ⟨δ, transfer_structure_congruence.set_antitone_in_M (one_dvd 3) g2⟩))
    refine ⟨(γ', _, l'), ⟨eta2_over_eta3_cubed, ⟨QuotientGroup.mk ⟨δ, transfer_structure_congruence.set_antitone_in_M (one_dvd 3) g2⟩, rfl⟩, Set.mem_biUnion matrix_right_inverse ((h_up_result k l' _ matrix_left_inverse (sum_bounded_by_next_growth N sz)).1 (implies_four_properties h))⟩,
      .trans (congrArg _ ?_) (orbit_closure_translation_invariant a (h_approx_bound_25 h) integer_null_vector_existence_result existence_bound_lie_auxiliary)⟩
    rw [show {z | good_sequence_properties l' z} = map_submodule_by_linear γ δ '' shifted_set l q from implies_conjunction_of_properties ▸ Set.ext fun z => (((L2 _ _).1 (implies_four_properties h)).2 z).symm, Set.image_image]
    exact Set.image_congr fun z u => transitivity_of a g1 (theta_series_lie_algebra.units_inv a.l analytic_zeta_polynomial_dependence_result) _ _ (h_approx_bound_25 h u)
end automorphic_transfer_framework.function_class_existence
end
