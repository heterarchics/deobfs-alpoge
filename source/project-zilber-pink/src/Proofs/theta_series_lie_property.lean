import Proofs.matrix_cover_decomp
import Proofs.valuation_preservation_lie
import Proofs.symmetric_alg_coefficients
import Proofs.witt_vector_boundedness
import Proofs.analytic_path_lie_extension
import Proofs.analytic_perturbation_properties
import Proofs.theta_alpha_integrality

section
set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra.C
open Matrix Complex matrix_quadratic_form_bounds Filter Topology MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
variable {M : ℕ} {𝔲 : Sub r}
variable (G : composite_prop_bundle) (l : symplectic_orbit_axioms_bundle)
include G l
open good_triples_height (holds_for_all_matrices holds_for_all_groups)

theorem main_property_symmetric_algebra_coefficients {infinite_place_coefficient_data : ℕ} (bound_iterated : germ_valuation_axioms) (good : existence_of_cover infinite_place_coefficient_data) (graded_alg_hom_iterated : measurable_bounded_measurable_bounded_integrability) (matrix_conjugate : invariant_preservation_under_sigma) (gc : galois_equivariance_prop) (bounded_search_existence : refinement_existence) (cl : prop_canonical_bound) (weighted_matrix_sum : transcendence_rank_stratification_properties) : spectral_and_dimension_conditions infinite_place_coefficient_data := by
  refine fun g => holds_for_all_matrices.mono (good g) fun M _ ⟨c, 𝒯, hg⟩ r 𝔲 D => ?_
  have b := graded_alg_hom_iterated g r M c 𝒯 hg
  obtain ⟨d0, q, -⟩ := weighted_matrix_sum g r M c 𝒯 hg 𝔲 D
  obtain ⟨q_bracket_bound, pm_identity, ev_negation_identity⟩ := q F.algebraic_closure_Q_in_C
  have key : ∀ 𝔥 T, good_sequence_properties 𝔥 T → pair_well_formed g 𝔲 ≤ 𝔥 → F.is_irreducible_component_irreducible_component_dimension_3 (extended_siegel_domain g r) D.theta_specialization (jet_universe_contains_special_set (star_preserves_lie_bracket g r M) (shifted_set 𝔥 T)) ∧
      F.dim (extended_siegel_domain g r) D.theta_specialization (jet_universe_contains_special_set (star_preserves_lie_bracket g r M) (shifted_set 𝔥 T)) + Module.finrank ℚ 𝔲 = product_height 𝔥 T := fun 𝔥 T a u => by
    obtain ⟨x, hx, e, s⟩ := (cl g r M c 𝒯 hg 𝔥 T a).2.1
    have e1 : jet_universe_contains_special_set (star_preserves_lie_bracket g r M) (shifted_set 𝔥 T) = F.unit_avoidance_subset (extended_siegel_domain g r) (co M) F.algebraic_closure_Q_in_C x := by
      refine Set.Subset.antisymm ?_ fun y hy => ?_
      · rintro _ ⟨γ, hγ, y, hy, rfl⟩
        exact ⟨group_action_preserves_subset G l (bounded_element_satisfies_condition l hγ) hy.1, fun f m z =>
          (relation_at_zero m (((b.mem γ).1 hγ).2 y hy.1)).2 ((s hy).2 f m z)⟩
      · obtain ⟨z, hz, p⟩ := vanishing_via_local_zeros cl hg a (b.off y hy.1) fun n P h o z => hy.2 _ ⟨n, P, h, o, rfl⟩ (z x hx)
        obtain ⟨γ, hγ, e⟩ := b.sep z hz.1 y hy.1 p
        exact ⟨γ, hγ, z, hz, e⟩
    have st : ∀ y ∈ jet_universe_contains_special_set (star_preserves_lie_bracket g r M) (shifted_set 𝔥 T), shifted_set (pair_well_formed g 𝔲) y ⊆ jet_universe_contains_special_set (star_preserves_lie_bracket g r M) (shifted_set 𝔥 T) := fun y hy =>
      let ⟨_, h, h'⟩ := exists_dominating_lie_element G l a hy
      (lie_ideal_kernel_subset (h' 𝔲 u) y).trans h.2
    have e2 : jet_universe_contains_special_set (star_preserves_lie_bracket g r M) (shifted_set 𝔥 T) = D.unit_avoidance_subset F.algebraic_closure_Q_in_C x := Set.Subset.antisymm
      (fun y hy => ⟨(e1.le hy).1, fun f m => (e1.le hy).2 f (q_bracket_bound m)⟩)
      (trunc_sub_x ((pm_identity _).2 ⟨e1 ▸ fiber_is_in_equivalence_class _ _ _ _, st⟩) (element_in_closure _ hx))
    rw [← e, (ev_negation_identity x hx.1).2.2.2 (e1 ▸ st x (element_in_closure _ hx)), e2, (ev_negation_identity x hx.1).2.2.1 inferInstance]
    exact ⟨((G.f.lie_adjoint_bilinear_forms _ _ _ _ _ D.model).2 d0 _ inferInstance x hx.1).1, rfl⟩
  have property_N := fun T h => ((l.orbit_stabilizer_axioms_2 g r).2.2 T h).2.2.2.2.2 𝔲 D.symm
  refine ⟨⟨?_, ?_, fun p hp => ⟨⟨⟨_, p, (property_N p hp).1, le_sup_right, rfl⟩, element_in_closure _ (y_in _ hp)⟩, ?_⟩,
    fun σ hσ p hp => ?_, fun N => ?_⟩, fun 𝔥 T a u => (key 𝔥 T a u).2⟩
  · obtain ⟨𝔭, T, a, e, h⟩ := lie_subalgebra_existence_symmetric_algebra_coefficients G l (g := g) (r := r)
    refine ⟨𝔭, T, a, fun A m => h A ((property_N T a.1).2.1.2.1 A m), ?_⟩
    rw [e]
    refine Set.Subset.antisymm (fun _ => element_in_closure _) ?_
    rintro _ ⟨γ, hγ, y, hy, rfl⟩
    exact group_action_preserves_subset G l (bounded_element_satisfies_condition l hγ) hy
  · rintro _ ⟨𝔥, T, a, u, rfl⟩
    exact ⟨(key 𝔥 T a u).1, field_containment_from_closure_property G bound_iterated hg b bounded_search_existence D fun y hy => (exists_dominating_lie_element G l a hy).imp fun _ h => h.1⟩
  · rintro _ ⟨⟨𝔥, T, a, u, rfl⟩, m⟩
    obtain ⟨witness_lie, h, h'⟩ := exists_dominating_lie_element G l a m
    exact hull_idempotent_subset G l (fun _ h => h.1) ((lie_ideal_kernel_subset (sup_le (h.1.point_stabilizer_le_submodule l) (h' 𝔲 u)) p).trans h.2)
  · obtain ⟨p', u, mk, co⟩ := gc g r M hg.compatible_structure_canonical_family.1 hg.p_adic_main_theorem σ hσ p hp
    exact ⟨p', valuation_preservation_under_automorphism D co, Nat.add_right_cancel ((key _ p' (property_N p' mk.tgt).1 le_sup_right).2.trans
      ((matrix_conjugate g r σ p p' u 𝔲 mk D.symm).1.trans (key _ p (property_N p hp).1 le_sup_right).2.symm))⟩
  · obtain ⟨𝒩, f, h_up_result⟩ := (l.approx_eigen_valuation g r).2.1 c N hg.red.1
    obtain ⟨s, hs⟩ := b.fin
    refine ((s.finite_toSet.image2 (fun (γ : multiplicative_submultiplicative (g + r)) 𝔥 => jet_universe_contains_special_set (star_preserves_lie_bracket g r M) (multiplicative_action_instance γ⁻¹.1 '' {x | good_sequence_properties 𝔥 x})) f)).subset ?_
    rintro _ ⟨-, 𝔥, T, a, z, rfl⟩
    obtain ⟨γ, hγ, red⟩ := (l.orbit_decomposition_axioms_2 g r).2.2.2.2.2.2 c hg.red.2 T a.1
    obtain ⟨witness_lie, matrix_conjugate⟩ := exists_equivariant_conjugate G γ 𝔥
    obtain ⟨t1, -, t⟩ := approx_trace_zero G l hγ matrix_conjugate
    obtain ⟨δ, hδ, i, m⟩ := (hs γ hγ).2
    have a' := (t T a.1).2.1 a
    refine ⟨δ, hδ, witness_lie, (h_up_result _ _ red (t1 N z)).1 a', ?_⟩
    dsimp only
    rw [show {x | good_sequence_properties witness_lie x} = multiplicative_action_instance γ.1 '' shifted_set 𝔥 T from (t T a.1).2.2.1 ▸ Set.ext fun x => a'.kernel_membership_iff_stability.symm, Set.image_image,
      Set.image_congr fun x (h : x ∈ shifted_set 𝔥 T) => (action_composition_group_action_height_bounds_2 G l hγ (units_inv l i) h.1).symm]
    refine Set.Subset.antisymm (hull_idempotent_subset G l (fun _ h => h.1) ?_) (hull_idempotent_subset G l ?_ fun y hy =>
      ⟨_, inv_mem m, _, ⟨y, hy, rfl⟩, (action_inv_right G l (bounded_element_satisfies_condition l m) hy.1).symm⟩) <;> rintro _ ⟨y, hy, rfl⟩
    exacts [⟨_, m, y, hy, rfl⟩, group_action_preserves_subset G l (bounded_element_satisfies_condition l m) hy.1]

end theta_series_lie_algebra.C
end
end

section
set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra.C
open Matrix Complex matrix_quadratic_form_bounds Filter Topology MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
variable {M : ℕ} {𝔲 : Sub r}
variable (G : composite_prop_bundle) (l : symplectic_orbit_axioms_bundle)
include G l
open good_triples_height (holds_for_all_matrices holds_for_all_groups)

theorem successor_property {infinite_place_coefficient_data : ℕ} (bound_iterated : germ_valuation_axioms) (good : existence_of_cover infinite_place_coefficient_data) (graded_alg_hom_iterated : measurable_bounded_measurable_bounded_integrability) (gc : galois_equivariance_prop) (cl : prop_canonical_bound) : condition_multivariate_polynomial_vanishing (infinite_place_coefficient_data + 1) := by
  refine fun g => holds_for_all_matrices.mono (holds_for_all_matrices.tower_le_prod (good g).up (good (g + g)).doubling) ?_
  rintro M - ⟨⟨c, 𝒯, hg⟩, c₂, b_element, hg₂⟩ r 𝔮 𝔟 h_lie_subalgebra theta_series_sub a a' sl ha hw ha'
  have b := graded_alg_hom_iterated g r M c 𝒯 hg
  obtain ⟨𝔥, h_intro_96⟩ := (l.pair_product_compat g r g r).2.2.2 𝔮 𝔟 h_lie_subalgebra ha.2.1 sl.le.1 sl.le.2.1 sl.le.2.2.1
  have a₂ := (h_intro_96 _).2 ⟨a, a', rfl, ha, ha', hw⟩
  obtain ⟨π₁, π₂, hπ, trace_zero_sl2_subalgebra⟩ := (bound_iterated g r).2 g r M
  let 𝒜 : Set (MvPolynomial (coefficient_sum_type g r M × coefficient_sum_type g r M) ℂ) := {P | (Over F.algebraic_closure_Q_in_C P ∧ ∃ n, P.IsHomogeneous n) ∧
    ∀ x y, good_sequence_properties 𝔮 x → good_sequence_properties h_lie_subalgebra y → y ∈ shifted_set 𝔟 x → eval (fun k => co M x k.1 * co M y k.2) P = 0}
  have pp : ∀ P ∈ 𝒜, ∀ {x x' y y' : coefficient_sum_type g r M → ℂ}, valid_params_probabilistic_independence_bounds x x' → valid_params_probabilistic_independence_bounds y y' → eval (fun k => x k.1 * y k.2) P = 0 →
      eval (fun k => x' k.1 * y' k.2) P = 0 := by
    rintro P ⟨⟨-, n, hP⟩, -⟩ x _ y _ ⟨s, -, rfl⟩ ⟨t, -, rfl⟩ e
    rw [← mul_eq_zero_of_right ((s * t) ^ n) e, ← hom_preserves_smul hP]
    congr 2
    exact funext fun k => mul_mul_mul_comm _ _ _ _
  have key : ∀ p ∈ extended_siegel_domain g r, ∀ p' ∈ extended_siegel_domain g r, (∀ P ∈ 𝒜, eval (fun k => co M p k.1 * co M p' k.2) P = 0) →
      ∃ γ ∈ star_preserves_lie_bracket g r M, ∃ γ' ∈ star_preserves_lie_bracket g r M, good_sequence_properties 𝔮 (multiplicative_action_instance γ.1 p) ∧ good_sequence_properties h_lie_subalgebra (multiplicative_action_instance γ'.1 p') ∧
        multiplicative_action_instance γ'.1 p' ∈ shifted_set 𝔟 (multiplicative_action_instance γ.1 p) := fun p hp p' hp' h => by
    obtain ⟨z, hz, s, s0, e⟩ := vanishing_via_local_zeros cl hg₂ a₂ ((graded_alg_hom_iterated _ _ M c₂ b_element hg₂).off _ (((l.pair_product_compat g r g r).1 p p').1.2 ⟨hp, hp'⟩))
      fun n P hP o z => by
        rw [funext (hπ p hp p' hp')]
        refine (eval_rename (fun k => (π₁ k, π₂ k)) (fun k => co M p k.1 * co M p' k.2) P).symm.trans
          (h _ ⟨⟨over_preserved_by_rename o _, n, hP.rename_isHomogeneous⟩,
          fun x y a1 a2 a3 => (eval_rename _ _ P).trans ?_⟩)
        have := z _ (a₂.kernel_membership_iff_stability.2 ((h_intro_96 _).2 ⟨x, y, rfl, a1, a2, a3⟩))
        rwa [funext (hπ x a1.1 y a2.1)] at this
    obtain ⟨x, y, rfl, a1, a2, a3⟩ := (h_intro_96 z).1 (a₂.kernel_membership_iff_stability.1 hz)
    have e1 : ∀ k k', k.1 = none ∨ k'.1 = none → co M p k * co M p' k' = s * (co M x k * co M y k') := fun k k' h => by
      obtain ⟨i, rfl, rfl⟩ := trace_zero_sl2_subalgebra k k' h
      rw [← hπ p hp p' hp', ← hπ x a1.1 y a2.1, e]; rfl
    obtain ⟨u, hu⟩ := (b.off p hp).2 none
    obtain ⟨u', hu'⟩ := (b.off p' hp').2 none
    have n0 := right_ne_zero_of_mul ((e1 (none, u) (none, u') (.inl rfl)).symm.trans_ne (mul_ne_zero hu hu'))
    obtain ⟨γ, hγ, e2⟩ := b.sep p hp x a1.1 (frac_ring_poly_relation_is_symmetric ⟨_, div_ne_zero (mul_ne_zero s0 (right_ne_zero_of_mul n0)) hu',
      funext fun k => by rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hu', e1 k (none, u') (.inr rfl)]; ring⟩)
    obtain ⟨γ', hγ', g_inverse_lipschitz⟩ := b.sep p' hp' y a2.1 (frac_ring_poly_relation_is_symmetric ⟨_, div_ne_zero (mul_ne_zero s0 (left_ne_zero_of_mul n0)) hu,
      funext fun k => by
        rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hu, mul_comm, e1 (none, u) k (.inl rfl)]; ring⟩)
    exact ⟨γ, hγ, γ', hγ', e2 ▸ a1, g_inverse_lipschitz ▸ a2, e2 ▸ g_inverse_lipschitz ▸ a3⟩
  constructor
  · intro 𝔲 D D₁ u c₀ i
    refine (G.f.galois_irred_dim _ (countable_field_generated_by_ratios _ _)).2.1 _ ((Set.countable_iUnion (ι := multiplicative_submultiplicative (g + r)) (t := fun δ =>
      (fun y => D₁.θ y i / D₁.θ y c₀) '' {y | good_sequence_properties 𝔮 (multiplicative_action_instance δ.1 a) ∧ y ∈ shifted_set 𝔟 (multiplicative_action_instance δ.1 a) ∧ good_sequence_properties h_lie_subalgebra y})
      fun δ => Set.Subsingleton.countable ?_).mono ?_)
    · rintro _ ⟨y, hy, rfl⟩ _ ⟨y', hy', rfl⟩
      exact proportional_ratios ((D₁.sep y' hy'.2.2.1 y hy.2.2.1).2 (element_in_closure _
        ((l.rank_exchange g r 𝔮 𝔟 h_lie_subalgebra 𝔲 theta_series_sub _ y' sl u hy'.1 hy'.2.1 hy'.2.2).2.2.le ⟨hy.2.1, hy'.2.2.kernel_membership_iff_stability.2 hy.2.2⟩))) _ _
    rintro _ ⟨σ, fx, rfl⟩
    have scale_integer_matrix : ∀ t ∈ F.algebraic_closure_Q_in_C, σ t = t := fun t h => fx t ((le_sup_left : F.algebraic_closure_Q_in_C ≤ _) h)
    obtain ⟨p, -, -, c1⟩ := gc g r M hg.compatible_structure_canonical_family.1 hg.p_adic_main_theorem σ (scale_integer_matrix _ (reciprocal_even_square_is_algebraic hg.compatible_structure_canonical_family.1)) a ha.1
    obtain ⟨p', -, -, c2⟩ := gc g r M hg.compatible_structure_canonical_family.1 hg.p_adic_main_theorem σ (scale_integer_matrix _ (reciprocal_even_square_is_algebraic hg.compatible_structure_canonical_family.1)) a' ha'.1
    obtain ⟨γ, hγ, γ', hγ', a1, a2, a3⟩ := key p c1.2.1 p' c2.2.1 fun P m => pp P m c1.2.2 c2.2.2 (by
      have := congrArg σ (m.2 a a' ha ha' hw)
      simp only [eval_eq, map_sum, map_mul, map_prod, map_pow, map_zero, scale_integer_matrix _ (m.1.1 _)] at this ⊢
      exact this)
    obtain ⟨δ, hδ, x, hx, e⟩ := (D.sep a ha.1 _ a1.1).1 (relation_trans_bounded_dependence_structure (relation_trans_bounded_dependence_structure (ring_iso_preserves_ratios (D.spectrum_ncard ha.1) fx)
      (valuation_preservation_under_automorphism D c1).2.2) (D.theta_equivariance G l hγ c1.2.1))
    have i_two_ge_one := bounded_element_satisfies_condition l hδ
    have w := lie_ideal_kernel_subset u _ (((approx_trace_zero G l i_two_ge_one ((l.h_symplectic_axioms g r _ ((l.symplectic_embedding_axioms_2 g r).2.2.1 δ i_two_ge_one).1).2.1 𝔲)).2.2 a ha.1).2.2.1.le
      ⟨x, hx, e.symm⟩)
    refine Set.mem_iUnion.2 ⟨δ, _, ⟨⟨group_action_preserves_subset G l i_two_ge_one ha.1, ha.2.1, ?_⟩, ⟨a3.1, ?_⟩, a2⟩, ?_⟩
    · simpa using sub_mem a1.2.2 (orthogonal_antitone sl.le.1 w.2)
    · simpa using add_mem a3.2 w.2
    · rw [map_div₀]
      exact proportional_ratios (relation_trans_bounded_dependence_structure (valuation_preservation_under_automorphism D₁ c2).2.2 (D₁.theta_equivariance G l hγ' c2.2.1)) _ _
  · obtain ⟨𝒬, s, e⟩ := (Submodule.fg_span_iff_fg_span_finset_subset 𝒜).1
      (IsNoetherian.noetherian (Ideal.span 𝒜))
    refine ⟨𝒬, fun P h => (s h).1, fun p hp p' hp' => ⟨fun h => key p hp p' hp' fun P m =>
      (Ideal.span_le (I := RingHom.ker (eval _))).2 h (e.le (Submodule.subset_span m)), ?_⟩⟩
    rintro ⟨γ, hγ, γ', hγ', a1, a2, a3⟩ P h
    exact pp P (s h) (frac_ring_poly_relation_is_symmetric (((b.mem γ).1 hγ).2 p hp)) (frac_ring_poly_relation_is_symmetric (((b.mem γ').1 hγ').2 p' hp')) ((s h).2 _ _ a1 a2 a3)

end theta_series_lie_algebra.C
end
end

section
set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra.C
open Matrix Complex matrix_quadratic_form_bounds Filter Topology MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
variable {M : ℕ}
open Finsupp (degree mapDomain linearCombination)
open good_triples_height (holds_for_all_matrices holds_for_all_groups)

theorem property_symmetric_algebra_coefficients {infinite_place_coefficient_data : ℕ} (G : composite_prop_bundle) (l : symplectic_orbit_axioms_bundle) (bound_iterated : germ_valuation_axioms) (good : existence_of_cover infinite_place_coefficient_data) (graded_alg_hom_iterated : measurable_bounded_measurable_bounded_integrability) (cl : prop_canonical_bound) : existence_of_symmetric_decomposition_theta_series_lie_algebra infinite_place_coefficient_data := by
  refine fun g => holds_for_all_matrices.mono (good g) fun M _ ⟨c₁, 𝒯, hg⟩ r 𝔲 witt_trunc_lift => ?_
  classical
  have b := graded_alg_hom_iterated g r M c₁ 𝒯 hg
  obtain ⟨𝔭, T₀, a₀, e₀, -⟩ := lie_subalgebra_existence_symmetric_algebra_coefficients G l (g := g) (r := r)
  have im := (cl g r M c₁ 𝒯 hg 𝔭 T₀ a₀).2.2.2
  rw [e₀] at im
  let φ : (optional_ordered_pair r → ℤ) →ₗ[ℤ] (exists_renaming_subgroup 𝔲 → ℚ) := Fintype.linearCombination ℤ fun o v => v.1 o
  have hφ : ∀ a, a ∈ (LinearMap.ker φ).toAddSubgroup ↔ ∀ v ∈ exists_renaming_subgroup 𝔲, ∑ o, (a o : ℚ) * v o = 0 := fun a => by
    simp only [φ, Submodule.mem_toAddSubgroup, LinearMap.mem_ker, Fintype.linearCombination_apply, funext_iff,
      Finset.sum_apply, Pi.smul_apply, zsmul_eq_mul, Pi.zero_apply, Subtype.forall, Pi.mul_apply, Pi.intCast_apply]
  obtain ⟨t, ht⟩ := (Submodule.fg_iff_addSubgroup_fg _).1 (IsNoetherian.noetherian (LinearMap.ker φ))
  rw [← ht] at hφ
  obtain ⟨K, hK⟩ : ∃ K : ℕ, ∀ a ∈ t, ∀ o, (a o).natAbs ≤ K :=
    ⟨t.sup fun a => Finset.univ.sup fun o => (a o).natAbs, fun a h o =>
      (Finset.le_sup (f := fun o => (a o).natAbs) (Finset.mem_univ o)).trans
        (Finset.le_sup (f := fun a => Finset.univ.sup fun o => (a o).natAbs) h)⟩
  let A : Set (coefficient_sum_type g r M →₀ ℕ) := {β | ∀ v ∈ exists_renaming_subgroup 𝔲, wt v β = ∑ o, ((K + 1 : ℕ) : ℚ) * v o}
  have dA : ∀ β ∈ A, degree β = Fintype.card (optional_ordered_pair r) * (K + 1) := fun β h => by
    have := h 1 (.inl rfl)
    simp only [wt_one_eq_degree, Pi.one_apply, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
    exact_mod_cast this
  have triangular_action_conditions : 0 < Fintype.card (optional_ordered_pair r) * (K + 1) := Nat.mul_pos Fintype.card_pos K.succ_pos
  generalize Fintype.card (optional_ordered_pair r) * (K + 1) = N at dA triangular_action_conditions
  have := ((Finsupp.finite_of_degree_le N).subset fun β h => (dA β h).le).to_subtype
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin A
  obtain ⟨α, hα, fintype_index⟩ : ∃ α : Fin n → coefficient_sum_type g r M →₀ ℕ, (∀ i, α i ∈ A) ∧ ∀ β ∈ A, ∃ i, α i = β :=
    ⟨fun i => e.symm i, fun i => (e.symm i).2, fun β h => ⟨e ⟨β, h⟩, by simp⟩⟩
  have dg := fun i => dA _ (hα i)
  have hom : ∀ i i', equivalent_quadratic_forms 𝔲 (α i) (α i') := fun i i' => equiv_iff_separating_set.2 fun v h => (hα i v h).trans (hα i' v h).symm
  have up : ∀ o : optional_ordered_pair r, Function.update (fun _ => K + 1) o K + Pi.single o 1 = fun _ => K + 1 := fun o =>
    funext fun o' => by by_cases h : o' = o <;> simp [h]
  choose i₀ h₀ using fun c => fintype_index (p_is_unit c fun _ => K + 1) fun v _ => by rw [wt_apply, finsupp_pi_inverse]
  choose ι hι using fun c (k : coefficient_sum_type g r M) => fintype_index (p_is_unit c (Function.update (fun _ => K + 1) k.1 K) + Finsupp.single k 1)
    fun v _ => by rw [wt_apply, map_add, finsupp_pi_inverse, finsupp_to_pi_single, up]
  choose fin_sum_inclusion hp using fun c i => fintype_index (p_is_unit c (extract_witness_from_existential_bounded_field_degree_framework (α i))) fun v h => by rw [← hα i v h, wt_apply, finsupp_pi_inverse, wt_apply]
  have jacobi_identity_triple : ∀ c β, β + degree β • α (i₀ c) = p_is_unit c (extract_witness_from_existential_bounded_field_degree_framework β) + linearCombination ℕ α (mapDomain (ι c) β) := fun c β => by
    induction β using Finsupp.induction_linear with
    | zero => simp
    | add a b h h' =>
      rw [Finsupp.mapDomain_add, map_add, map_add, map_add, map_add, add_nsmul, add_add_add_comm, h, h',
        add_add_add_comm]
    | single k m =>
      rw [Finsupp.mapDomain_single, Finsupp.linearCombination_single, hι, h₀, Finsupp.degree_single, finsupp_to_pi_single, pi_to_finsupp_single]
      conv_lhs => rw [← up k.1]
      simp only [map_add, pi_to_finsupp_single, smul_add, Finsupp.smul_single, smul_eq_mul, mul_one]
      abel
  have lam : ∀ c, ∀ a ∈ AddSubgroup.closure (t : Set (optional_ordered_pair r → ℤ)), ∃ (m : ℕ) (d : optional_ordered_pair r → ℕ) (z : Fin n →₀ ℕ),
      (∀ o, (d o : ℤ) = m * (K + 1) + a o) ∧ p_is_unit c d = linearCombination ℕ α z := fun c a h => by
    have one : ∀ a ∈ AddSubgroup.closure (t : Set (optional_ordered_pair r → ℤ)), (∀ o, (a o).natAbs ≤ K) → ∃ (m : ℕ) (d : optional_ordered_pair r → ℕ)
        (z : Fin n →₀ ℕ), (∀ o, (d o : ℤ) = m * (K + 1) + a o) ∧ p_is_unit c d = linearCombination ℕ α z := fun a h h' => by
      have e : ∀ o, ((K + 1 + a o).toNat : ℤ) = K + 1 + a o := fun o => by have := h' o; omega
      obtain ⟨i, hi⟩ := fintype_index (p_is_unit c fun o => (K + 1 + a o).toNat) fun v boolean_component_weight => by
        rw [wt_apply, finsupp_pi_inverse, ← add_zero (∑ o, ((K + 1 : ℕ) : ℚ) * v o), ← (hφ a).1 h v boolean_component_weight, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun o _ => by rw [← Int.cast_natCast, e]; push_cast; ring
      exact ⟨1, fun o => (K + 1 + a o).toNat, Finsupp.single i 1, fun o => by rw [e]; simp, by simp [hi]⟩
    refine AddSubgroup.closure_induction'' (fun a h => ?_) (fun a h => ?_) ?_ (fun a a' _ _ h h' => ?_) h
    · exact one a (AddSubgroup.subset_closure h) (hK a h)
    · exact one _ (neg_mem (AddSubgroup.subset_closure h)) fun o => by simpa using hK a h o
    · exact ⟨0, 0, 0, by simp, by simp⟩
    · obtain ⟨m, d, z, h1, h2⟩ := h
      obtain ⟨m', d', z', h_coeff_eq_15, h2'⟩ := h'
      exact ⟨m + m', d + d', z + z', fun o => by
        rw [Pi.add_apply, Pi.add_apply, Nat.cast_add, h1, h_coeff_eq_15]; push_cast; ring, by rw [map_add, map_add, h2, h2']⟩
  have p_mul_v_basis_j_nonzero : ∀ {x : coefficient_sum_type g r M → ℂ} {c}, (∀ o, x (o, c o) ≠ 0) → ∀ d, monomial_to_poly x (p_is_unit c d) ≠ 0 := fun h d => by
    rw [multiset_prod_eval_eq_prod_pow]; exact Finset.prod_ne_zero_iff.2 fun o _ => pow_ne_zero _ (h o)
  have gen : ∀ T ∈ extended_siegel_domain g r, ∀ s : Finset (coefficient_sum_type g r M →₀ ℕ), (∀ β ∈ s, ∀ β' ∈ s, equivalent_quadratic_forms 𝔲 β β') →
      ∃ (γ : coefficient_sum_type g r M →₀ ℕ) (e : ℕ), (∀ k ∈ γ.support, co M T k ≠ 0) ∧
        ∀ β ∈ s, ∃ j : Fin e → Fin n, β + γ = ∑ l, α (j l) := fun T hT s hs => by
    choose c hc using (b.off T hT).2
    rcases s.eq_empty_or_nonempty with rfl | ⟨β₀, hβ₀⟩
    · exact ⟨0, 0, by simp, by simp⟩
    obtain ⟨n₀, d₀, hd⟩ : ∃ (n₀ : ℕ) (d₀ : optional_ordered_pair r → ℕ), ∀ o, extract_witness_from_existential_bounded_field_degree_framework β₀ o + d₀ o = n₀ * (K + 1) :=
      ⟨Finset.univ.sup (extract_witness_from_existential_bounded_field_degree_framework β₀), fun o => _ - extract_witness_from_existential_bounded_field_degree_framework β₀ o, fun o => Nat.add_sub_cancel'
        ((Finset.le_sup (Finset.mem_univ o)).trans (Nat.le_mul_of_pos_right _ K.succ_pos))⟩
    have : ∀ β ∈ s, ∀ᶠ m : ℕ in atTop, ∃ z, β + (p_is_unit c d₀ + m • α (i₀ c)) = linearCombination ℕ α z := fun β hβ => by
      obtain ⟨m, d, z, h1, h2⟩ := lam c (fun o => (extract_witness_from_existential_bounded_field_degree_framework β o : ℤ) - extract_witness_from_existential_bounded_field_degree_framework β₀ o) ((hφ _).2 fun v boolean_component_weight => by
        have := equiv_iff_separating_set.1 (hs β hβ β₀ hβ₀) v boolean_component_weight
        rw [wt_apply, wt_apply, ← sub_eq_zero, ← Finset.sum_sub_distrib] at this
        simpa only [Int.cast_sub, Int.cast_natCast, sub_mul] using this)
      refine (eventually_ge_atTop (degree β + m)).mono fun m' h => ?_
      obtain ⟨m'', rfl⟩ := Nat.exists_eq_add_of_le h
      refine ⟨mapDomain (ι c) β + z + Finsupp.single (i₀ c) (n₀ + m''), ?_⟩
      have : p_is_unit c (extract_witness_from_existential_bounded_field_degree_framework β) + p_is_unit c d₀ + m • α (i₀ c) = p_is_unit c d + n₀ • α (i₀ c) := by
        rw [h₀, ← map_nsmul, ← map_nsmul, ← map_add, ← map_add, ← map_add]
        refine congrArg _ (funext fun o => ?_)
        have := hd o
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        zify at this ⊢
        linear_combination this - h1 o
      rw [map_add, map_add, Finsupp.linearCombination_single, ← h2, add_nsmul, add_nsmul, add_nsmul]
      calc _ = β + degree β • α (i₀ c) + p_is_unit c d₀ + m • α (i₀ c) + m'' • α (i₀ c) := by abel
        _ = p_is_unit c (extract_witness_from_existential_bounded_field_degree_framework β) + p_is_unit c d₀ + m • α (i₀ c) + linearCombination ℕ α (mapDomain (ι c) β) + m'' • α (i₀ c) := by
          rw [jacobi_identity_triple]; abel
        _ = _ := by rw [this]; abel
    obtain ⟨m, hm⟩ := ((eventually_all_finset s).2 this).exists
    obtain ⟨z₀, e₀⟩ := hm β₀ hβ₀
    refine ⟨p_is_unit c d₀ + m • α (i₀ c), degree z₀, monomial_eval_ne_zero_iff.1 (by
      rw [S_multiplicative, monomial_eval_nsmul, h₀]; exact mul_ne_zero (p_mul_v_basis_j_nonzero hc _) (pow_ne_zero _ (p_mul_v_basis_j_nonzero hc _))), fun β hβ => ?_⟩
    obtain ⟨z, e⟩ := hm β hβ
    rw [e]
    refine rep z _ (Nat.eq_of_mul_eq_mul_right triangular_action_conditions ?_)
    rw [← degree_linear_combination_eq_degree_mul_N dg, ← degree_linear_combination_eq_degree_mul_N dg, ← e, ← e₀, map_add, map_add _ β₀, (hs β hβ β₀ hβ₀).1]
  refine ⟨⟨n, α, Finset.univ.filter fun V => ∃ U ∈ 𝒯, ∃ c : optional_ordered_pair r → separating_model_data g M, ∀ i, (∀ x : coefficient_sum_type g r M → ℂ,
    (∀ u ∈ U, x (none, u) ≠ 0) → (∀ o, x (o, c o) ≠ 0) → monomial_to_poly x (α i) ≠ 0) → i ∈ V, witt_trunc_lift,
    ⟨fun T hT e => ?_, fun T hT => ?_, fun y _ ⟨V, hV, construction_exists⟩ hy => ?_⟩, fun T hT T' hT' => ⟨fun ⟨ρ, product_triple_homomorphism, hρ⟩ => ?_, ?_⟩,
    fun π i => fintype_index _ fun v h => ?_, hom, gen⟩⟩
  · choose c hc using (b.off T hT).2
    exact p_mul_v_basis_j_nonzero hc (fun _ => K + 1) (by rw [← h₀]; exact congrFun e (i₀ c))
  · obtain ⟨⟨U, hU, h⟩, h'⟩ := b.off T hT
    choose c hc using h'
    exact ⟨Finset.univ.filter fun i => monomial_to_poly (co M T) (α i) ≠ 0, Finset.mem_filter.2 ⟨Finset.mem_univ _, U, hU, c,
      fun i a => Finset.mem_filter.2 ⟨Finset.mem_univ _, a _ (Finset.prod_ne_zero_iff.1 h) hc⟩⟩,
      Finset.prod_ne_zero_iff.2 fun i h => (Finset.mem_filter.1 h).2⟩
  · obtain ⟨U, hU, c, hc⟩ := (Finset.mem_filter.1 hV).2
    replace hc := fun i h => Finset.prod_ne_zero_iff.1 construction_exists i (hc i h)
    have sign_type_int_pair : ∀ z z', linearCombination ℕ α z = linearCombination ℕ α z' → monomial_to_poly y z = monomial_to_poly y z' := fun z z' e => by
      have := hy (degree z) (monomial z 1 - monomial z' 1) ((isHomogeneous_monomial _ rfl).sub (isHomogeneous_monomial _
        (Nat.eq_of_mul_eq_mul_right triangular_action_conditions (by rw [← degree_linear_combination_eq_degree_mul_N dg, ← degree_linear_combination_eq_degree_mul_N dg, e])))) fun T _ => by
          rw [map_sub, eval_monomial_symmetric_algebra_coefficients, eval_monomial_symmetric_algebra_coefficients, coeff_linear_combination_symmetric_algebra_coefficients, coeff_linear_combination_symmetric_algebra_coefficients, e, sub_self]
      rwa [map_sub, eval_monomial_symmetric_algebra_coefficients, eval_monomial_symmetric_algebra_coefficients, one_mul, one_mul, sub_eq_zero] at this
    obtain ⟨w, hw, embed_torsion⟩ := rational_independence_exponentiation (Set.range fun o i => (extract_witness_from_existential_bounded_field_degree_framework (α i) o : ℚ)) (fun i => y (fin_sum_inclusion c i))
      (fun i => hc _ fun x _ h => hp c i ▸ p_mul_v_basis_j_nonzero h _) fun p q h => by
        have := sign_type_int_pair (∑ i, Finsupp.single (fin_sum_inclusion c i) (p i)) (∑ i, Finsupp.single (fin_sum_inclusion c i) (q i)) (by
          simp only [map_sum, Finsupp.linearCombination_single, hp, ← map_nsmul (p_is_unit c)]
          rw [← map_sum, ← map_sum]
          refine congrArg _ (funext fun o => ?_)
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          exact_mod_cast h (fun i => (extract_witness_from_existential_bounded_field_degree_framework (α i) o : ℚ)) ⟨o, rfl⟩)
        simpa only [monomial_eval_finset_sum, monomial_eval_single] using this
    rw [← Set.range_comp, Submodule.mem_span_range_iff_exists_fun] at hw
    obtain ⟨τ, rfl⟩ := hw
    have y0_in_domain_X : y (i₀ c) ≠ 0 := hc _ fun x _ h => h₀ c ▸ p_mul_v_basis_j_nonzero h _
    have one_le_y_x : ∀ k, (∀ x : coefficient_sum_type g r M → ℂ, (∀ u ∈ U, x (none, u) ≠ 0) → (∀ o, x (o, c o) ≠ 0) → x k ≠ 0) →
        ex (τ k.1) * y (ι c k) ≠ 0 := fun k h => mul_ne_zero (complex_exp_ne_zero_torus_fourier_theta_series _) (hc _ fun x a a' => by
      rw [hι, S_multiplicative, monomial_eval_single, pow_one]; exact mul_ne_zero (p_mul_v_basis_j_nonzero a' _) (h x a a'))
    obtain ⟨T, hT, par⟩ := im (fun k => ex (τ k.1) * y (ι c k)) ⟨⟨U, hU, Finset.prod_ne_zero_iff.2 fun u h =>
      one_le_y_x _ fun x a _ => a u h⟩, fun o => ⟨c o, one_le_y_x _ fun x _ a => a o⟩⟩ fun m P hP h => by
        have := hy _ (X (i₀ c) * bind₁ (fun k => C (ex (τ k.1)) * X (ι c k)) P) ((isHomogeneous_X _ _).mul
          (hP.aeval _ fun k => isHomogeneous_C_mul_X _ _)) fun T hT => by
            rw [map_mul, eval_X, eval_bind_eval]
            refine mul_eq_zero.2 (or_iff_not_imp_left.2 fun n0 => ?_)
            have : ∀ o, co M T (o, c o) ≠ 0 := fun o z => n0 (by
              change monomial_to_poly _ _ = 0
              rw [h₀, multiset_prod_eval_eq_prod_pow]
              exact Finset.prod_eq_zero (Finset.mem_univ o) (by rw [z, zero_pow K.succ_ne_zero]))
            obtain ⟨T', hT', s, e⟩ := scaling (M := M) l bound_iterated hT fun o => mul_ne_zero (complex_exp_ne_zero_torus_fourier_theta_series (τ o))
              (p_mul_v_basis_j_nonzero this (Function.update (fun _ => K + 1) o K))
            rw [← mul_eq_zero_of_right (s ^ m) (h T' hT'), ← hom_preserves_smul hP, ← e]
            congr 2
            funext k
            rw [map_mul, eval_C, eval_X, mul_assoc]
            exact congrArg _ (by change monomial_to_poly _ _ = _; rw [hι, S_multiplicative, monomial_eval_single, pow_one])
        rw [map_mul, eval_X, eval_bind_eval] at this
        simpa only [map_mul, eval_C, eval_X] using (mul_eq_zero.1 this).resolve_left y0_in_domain_X
    refine ⟨T, hT, relation_trans_bounded_dependence_structure (weighted_degree_preservation dg par) (frac_ring_poly_relation_is_symmetric ⟨y (i₀ c) ^ N, pow_ne_zero _ y0_in_domain_X, funext fun i => ?_⟩)⟩
    have := sign_type_int_pair (Finsupp.single i 1 + Finsupp.single (i₀ c) N) (Finsupp.single (fin_sum_inclusion c i) 1 + mapDomain (ι c) (α i)) (by
      simp only [map_add, Finsupp.linearCombination_single, one_smul, hp, ← jacobi_identity_triple, dg])
    simp only [S_multiplicative, monomial_eval_single, pow_one, monomial_eval_map_domain] at this
    rw [Pi.smul_apply, smul_eq_mul, mul_comm, this, embed_torsion]
    refine (monomial_eval_mul_symmetric_algebra_coefficients _ _ _).trans ?_
    rw [exp_wt_commutes, wt_apply]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Function.comp, Rat.cast_natCast, mul_comm (τ _)]
  · have cr : ∀ β β', equivalent_quadratic_forms 𝔲 β β' → monomial_to_poly (co M T') β * monomial_to_poly (co M T) β' = monomial_to_poly (co M T') β' * monomial_to_poly (co M T) β := fun β β' h => by
      obtain ⟨γ, e, j, j', n0, k⟩ := pair_representation_set (gen T' hT') h
      have s : ∀ j : Fin e → Fin n, ∏ i, monomial_two_var α (co M T') (j i) = ρ ^ e * ∏ i, monomial_two_var α (co M T) (j i) := fun j => by
        simp [hρ, Finset.prod_mul_distrib]
      refine mul_right_cancel₀ n0 ?_
      rw [mul_right_comm, (k _).1, mul_right_comm _ (monomial_to_poly (co M T) β), (k _).2, s, s, ← (k _).1, ← (k _).2]
      ring
    choose c hc using (b.off T hT).2
    have e1 : ∀ k, co M T' k = co M T' (k.1, c k.1) / co M T (k.1, c k.1) * co M T k := fun k => by
      rw [div_mul_eq_mul_div, eq_div_iff (hc _)]
      simpa using cr (Finsupp.single k 1) (Finsupp.single (k.1, c k.1) 1) (same_support_implies_equiv (by simp))
    obtain ⟨w, hw, embed_torsion⟩ := rational_independence_exponentiation (exists_renaming_subgroup 𝔲) (fun o => co M T' (o, c o) / co M T (o, c o))
      (fun o => let ⟨u, h⟩ := (b.off T' hT').2 o; left_ne_zero_of_mul ((e1 (o, u)).symm.trans_ne h)) fun p q h => by
        simp only [div_pow, Finset.prod_div_distrib, ← multiset_prod_eval_eq_prod_pow]
        rw [div_eq_div_iff (p_mul_v_basis_j_nonzero hc _) (p_mul_v_basis_j_nonzero hc _)]
        exact cr _ _ (equiv_iff_separating_set.2 fun v boolean_component_weight => by rw [wt_apply, wt_apply, finsupp_pi_inverse, finsupp_pi_inverse, h v boolean_component_weight])
    obtain ⟨a, S, m, e2⟩ := span_decomposition_characterization hw
    obtain ⟨m', g_inverse_lipschitz⟩ := shift_by_symmetric_scales_coefficient l bound_iterated hT (symm_from_span_membership witt_trunc_lift m)
    obtain ⟨γ, hγ, e⟩ := b.sep _ m' T' hT' ⟨ex a, complex_exp_ne_zero_torus_fourier_theta_series a, funext fun k => by
      rw [e1, Pi.smul_apply, g_inverse_lipschitz, embed_torsion, e2, exp_addition_formula, smul_eq_mul, mul_assoc]⟩
    exact ⟨γ, hγ, _, (orbit_under_symmetric_subspace l witt_trunc_lift hT).ge ⟨S, m, rfl⟩, e⟩
  · rintro ⟨γ, hγ, T₁, h, rfl⟩
    refine relation_trans_bounded_dependence_structure ?_ (weighted_degree_preservation dg (((b.mem γ).1 hγ).2 T₁ h.1))
    obtain ⟨S, m, rfl⟩ := (orbit_under_symmetric_subspace l witt_trunc_lift hT).le h
    choose c hc using (b.off T hT).2
    exact ⟨_, complex_exp_ne_zero_torus_fourier_theta_series (linear_map_from_multiset (α (i₀ c)) S), funext fun i =>
      (weight_function_shift_multiplicative l bound_iterated hT (symm_from_span_membership witt_trunc_lift m) (α i)).trans (by rw [linear_map_invariant_under_equivalence (hom i (i₀ c)) m]; rfl)⟩
  · rw [← hα i v h]
    induction α i using Finsupp.induction_linear with
    | zero => simp
    | add a b h h' => rw [Finsupp.mapDomain_add, map_add, map_add, h, h']
    | single k e => simp

end theta_series_lie_algebra.C
end
end

section
set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra
open Matrix Complex matrix_quadratic_form_bounds Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MvPolynomial
open N
open good_triples_height (holds_for_all_matrices holds_for_all_groups)

theorem property_theta_series_lie_algebra_3 {infinite_place_coefficient_data : ℕ} (G : composite_prop_bundle) (l : symplectic_orbit_axioms_bundle) (b : frobenius_lift_theta_axioms_bundle) (go : existence_of_cover infinite_place_coefficient_data) (al : spectral_and_dimension_conditions infinite_place_coefficient_data) :
    condition_group_action_invariance infinite_place_coefficient_data := fun g => holds_for_all_matrices.mono (holds_for_all_matrices.tower_le_prod (go g) (al g))
    fun M _ ⟨⟨c, 𝒯, hg⟩, ha⟩ r 𝔲 D V hV p hp => by
  have hs := (ha r 𝔲 D).1
  have cl := fun p hp => (hs.sub _ (hs.least p hp).1.1).1.1
  have s1 : ∀ p ∈ extended_siegel_domain g r, ∀ p' ∈ extended_siegel_domain g r, valid_params_probabilistic_independence_bounds (D.θ p) (D.θ p') → D.closure_transfer_across_spans p' ⊆ D.closure_transfer_across_spans p := fun p hp p' hp' e =>
    (hs.least p' hp').2 ⟨(hs.least p hp).1.1, F_equivalence_transfer (cl p hp) (hs.least p hp).1.2 hp' e⟩
  obtain ⟨_, nm⟩ := (b.ps_val_galois g r M c 𝒯 hg).fin
  have sp : ∀ γ, fixes_low_vectors γ → ∀ p ∈ extended_siegel_domain g r, D.closure_transfer_across_spans (multiplicative_action_instance γ.1 p) = multiplicative_action_instance γ.1 '' D.closure_transfer_across_spans p := fun γ hγ p hp => by
    rw [cell_lifting_data.closure_transfer_across_spans, ← ((approx_trace_zero G l hγ (subalgebra_action_compatibility G l hγ 𝔲 hp)).2.2 p hp).2.2.1]
    refine Set.ext fun _ => ⟨?_, ?_⟩
    · rintro ⟨δ, h1, _, ⟨T, h2, rfl⟩, rfl⟩
      have h3 := (nm _ (units_inv l hγ)).1 δ h1
      refine ⟨_, ⟨_, h3, T, h2, rfl⟩, ?_⟩
      rw [← action_composition_group_action_height_bounds_2 G l (bounded_element_satisfies_condition l h3) hγ h2.1, ← action_composition_group_action_height_bounds_2 G l hγ (bounded_element_satisfies_condition l h1) h2.1]
      congr 2
      group
    · rintro ⟨_, ⟨δ, h1, T, h2, rfl⟩, rfl⟩
      have h3 := (nm _ hγ).1 δ h1
      refine ⟨_, h3, _, ⟨T, h2, rfl⟩, ?_⟩
      rw [← action_composition_group_action_height_bounds_2 G l (bounded_element_satisfies_condition l h1) hγ h2.1, ← action_composition_group_action_height_bounds_2 G l hγ (bounded_element_satisfies_condition l h3) h2.1, inv_mul_cancel_right]
  refine ⟨fun p' hp' e => (and_iff_left_of_imp fun e' ⟨W, a1, a2, a3, a_le_t_minus_invR_times_J_with_Q, ackermann_bound_by_A⟩ => ⟨W, a1, F_equivalence_transfer a1.1 a2 hp (frac_ring_poly_relation_is_symmetric e),
    a3, a_le_t_minus_invR_times_J_with_Q, e' ▸ ackermann_bound_by_A⟩).2 ((s1 p hp p' hp' e).antisymm (s1 p' hp' p hp (frac_ring_poly_relation_is_symmetric e))), fun γ hγ =>
      ⟨(measure_preserving_image_and_measure G b hg D hγ hV).1, sp γ hγ p hp, fun ⟨W, a1, a2, a3, a_le_t_minus_invR_times_J_with_Q, ackermann_bound_by_A⟩ => ?_⟩⟩
  have hi := units_inv l hγ
  obtain ⟨-, bound_iterated, k_leq_R_bound⟩ := measure_preserving_image_and_measure G b hg D hi a1.1
  refine ⟨_, bound_iterated a1, ⟨_, a2, action_inv_right G l hγ hp⟩, Set.image_subset_iff.2 fun T hT => (a3 hT).elim fun T' h => ?_,
    a_le_t_minus_invR_times_J_with_Q.trans k_leq_R_bound.ge, Set.forall_mem_image.2 fun T hT => ?_⟩
  · rw [Set.mem_preimage, ← h.2, action_inv_right G l hγ (subset_X hV h.1)]
    exact h.1
  · have h := subset_X a1.1 hT
    have := ackermann_bound_by_A T hT
    rw [sp γ hγ p hp] at this
    rw [sp _ hi T h]
    exact ((measure_preserving_image_and_measure G b hg D hi (cl T h)).2.2.trans_le this).trans_eq
      (congrArg₂ _ (measure_preserving_image_and_measure G b hg D hγ (cl p hp)).2.2 k_leq_R_bound.symm)

end theta_series_lie_algebra
end
end

section
set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra
open Matrix Complex matrix_quadratic_form_bounds Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MvPolynomial
open N
open good_triples_height (holds_for_all_matrices holds_for_all_groups)

theorem main_construction_step_theta_series_lie_algebra {infinite_place_coefficient_data : ℕ} (G : composite_prop_bundle) (l : symplectic_orbit_axioms_bundle) (k : transcendence_rank_axioms_bundle) (b : frobenius_lift_theta_axioms_bundle) (a : lie_ideal_chart_cover_axioms_bundle) (go : existence_of_cover infinite_place_coefficient_data)
    (al : spectral_and_dimension_conditions infinite_place_coefficient_data) (am : condition_analytic_nonvanishing_bound infinite_place_coefficient_data) : condition_derivative_vanishing_criterion infinite_place_coefficient_data := fun g =>
    holds_for_all_matrices.mono (holds_for_all_matrices.tower_le_prod (holds_for_all_matrices.tower_le_prod (go g) (al g)) (am g))
    fun M _ ⟨⟨⟨c, 𝒯, hg⟩, ha⟩, as⟩ r 𝔲 D V Z T₁ hV hT₁ hO one_point_weighted_sum_probabilistic_independence_bounds hn hr => by
  obtain ⟨c₀, hc⟩ := ((b.ps_val_galois g r M c 𝒯 hg).off _ hO.1).2 none
  obtain ⟨i₀, hi⟩ := Function.ne_iff.1 (D.spectrum_ncard hO.1)
  have c1 := co_preserves_analyticity b hT₁ M
  obtain ⟨T, hT, e0, h1, h2, h3, h4⟩ := modification_preserving_properties l hT₁ (P := fun p => (co M p (none, c₀) ≠ 0 ∧ monomial_two_var D.α (co M p) i₀ ≠ 0) ∧
    (∀ i, monomial_two_var Z.β (co M p) i ≠ 0 ∧ monomial_two_var Z.β' (co M p) i ≠ 0) ∧ p ∈ V ∩ Z.Z) (((unit_eigenvalue_nonzero c1 hc).and (unit_eigenvalue_nonzero (monomial_preserves_analyticity c1 D.α) hi)).and
      ((eventually_all.2 fun i => (unit_eigenvalue_nonzero (monomial_preserves_analyticity c1 Z.β) (hO.2 i).1).and (unit_eigenvalue_nonzero (monomial_preserves_analyticity c1 Z.β') (hO.2 i).2)).and
        (eventually_of_mem (ball_mem_nhds _ one_pos) one_point_weighted_sum_probabilistic_independence_bounds))) hn
  obtain ⟨𝔩, a1, a2, a3⟩ := as r T (none, c₀) hT h2 fun t h => (h1 t h).1.1
  rw [e0] at hr ⊢
  have c2 := co_preserves_analyticity b hT M
  have abs_le_one_cases : smooth_decay_condition fun t => D.θ (T t) := monomial_preserves_analyticity c2 D.α
  obtain ⟨W, w_of_EE_identity, w_of_WEx_identity, W_cubed_zero, W_Ex_zero_if_EE_eigen⟩ := existence_of_minimal_neighborhood G (θ := D.θ) D.model abs_le_one_cases fun t h => ⟨hT.2 t h, (h1 t h).1.2⟩
  have main_result_step_three : smooth_decay_condition fun t => F.proportional_entries_from D.θ i₀ (T t) := fun i => (abs_le_one_cases i).fun_div (abs_le_one_cases i₀) fun t h => (h1 t h).1.2
  have linear_bound_coefficient : smooth_decay_condition fun t => F.proportional_entries_from (co M) (none, c₀) (T t) := fun i => (c2 i).fun_div (c2 _) fun t h => (h1 t h).1.1
  have h_val_eq_max := (G.f.trans_degree_bound _ _ _ _ _ main_result_step_three linear_bound_coefficient W_Ex_zero_if_EE_eigen).2 fun j => algebraic_dependence_polynomial_lie_extension_analytic k main_result_step_three (f := fun t => F.proportional_entries_from (co M) (none, c₀) (T t) j)
    (fun _ => linear_bound_coefficient j) fun t ht => is_algebraic_of_adjoin_range_div (x := D.θ (T t)) (h1 t ht).1.2
      (((b.local_analytic_stratification g r M c 𝒯 hg 𝔲 D).2 Z _ ⟨hT.2 t ht, (h1 t ht).2.1⟩).2.2.1 (h1 t ht).2.2.2 _ j)
  have ackermann_bound_by_A := a3 (0 + product_height 𝔩 (T 0)) _ (rank_bound_from_vanishing G (w := fun _ => Empty.elim) (·.elim) hT.1 (fun j => (j 0).elim)
    fun Δ h => perturbation_in_lie_normalizer l h a1 a2) h_val_eq_max
  have a_le_t_minus_invR_times_J_with_Q := a3 _ _ (h3 _ (hr 𝔩 a1 (h4 _ _ a1 a2))) h_val_eq_max
  obtain ⟨𝔥, n1, shift_two, degree_triple, square_cubic_bound⟩ := subalgebra_dimension_inequality l D.symm a1
  have triple_product_cubic_bound := (ha r 𝔲 D).2 _ _ n1 shift_two
  have product_bound_cubic_analytic_iteration_bounds := cell_lifting_data.degree_plus_finrank_identity_for_torus l (ha r 𝔲 D) a1.1
  have main_hypotheses_chain_one_2 : D.is_toric_image_set _ := ⟨_, _, n1, shift_two, rfl⟩
  refine ⟨W, w_of_EE_identity, w_of_WEx_identity, W_cubed_zero V hV fun t h => (h1 t h).2.2.1, by omega, fun τ hτ => (D.degree_monotone_in_subset G (((ha r 𝔲 D).1.least τ
    (subset_X w_of_EE_identity.1 hτ)).2 ⟨main_hypotheses_chain_one_2, W_cubed_zero _ ((ha r 𝔲 D).1.sub _ main_hypotheses_chain_one_2).1.1 (fun t h => element_in_closure _ (lie_ideal_kernel_subset degree_triple _ (a2 t h))) hτ⟩)).trans ?_⟩
  simp only [cell_lifting_data.good_dim, cell_lifting_data.theta_specialization] at triple_product_cubic_bound product_bound_cubic_analytic_iteration_bounds ⊢
  omega

end theta_series_lie_algebra
end
end

section
set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra
open Matrix Complex matrix_quadratic_form_bounds Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MvPolynomial
open N
open good_triples_height (holds_for_all_matrices holds_for_all_groups)

theorem property_transfer_theta_series_lie_algebra {infinite_place_coefficient_data : ℕ} (G : composite_prop_bundle) (l : symplectic_orbit_axioms_bundle) (b : frobenius_lift_theta_axioms_bundle) (go : existence_of_cover infinite_place_coefficient_data) (ju : condition_derivative_vanishing_criterion infinite_place_coefficient_data)
    (cons_vector_def : condition_group_action_invariance infinite_place_coefficient_data) : condition_constant_order_vanishing infinite_place_coefficient_data := fun g =>
    holds_for_all_matrices.mono (holds_for_all_matrices.tower_le_prod (holds_for_all_matrices.tower_le_prod (go g) (ju g)) (cons_vector_def g))
    fun M _ ⟨⟨⟨c, 𝒯, hg⟩, ju⟩, cons_vector_def⟩ r 𝔲 D V T₁ hV hT₁ h1 h2 ⟨t₀, t1, t2⟩ => by
  have z0 := mem_ball_self (x := (0 : ℂ)) one_pos
  have hp := hT₁.2 0 z0
  obtain ⟨⟨_, -, s1⟩, s2⟩ := b.local_analytic_stratification g r M c 𝒯 hg 𝔲 D
  obtain ⟨Z, -, one_point_weighted_sum_probabilistic_independence_bounds⟩ := s1 _ hp
  obtain ⟨cancellation_mod_three, -, -, S, existence_bound_nat_param, iterated_ack_right_bound⟩ := s2 Z _ one_point_weighted_sum_probabilistic_independence_bounds
  obtain ⟨T, hT, e0, r1, -, r2, minimum_exponential_sum_implies_zero_derivative⟩ := modification_preserving_properties l hT₁ (P := fun p => p ∈ V ∧ (AnalyticAt ℂ S fun i j => p i j) ∧
    Matrix.of (S p) ∈ extend_scalars_submodule_theta_series_lie_algebra ℂ 𝔲 ∧ p + corner_pair g (Matrix.of (S p)) ∈ Z.Z) ((eventually_of_mem (ball_mem_nhds _ one_pos) h1).and
      (local_analytic_and_property_near_point hT₁ existence_bound_nat_param iterated_ack_right_bound)) ⟨t₀, t1, fun e => t2 (by rw [e]; exact y_in _ hp)⟩
  rw [e0] at hp cancellation_mod_three t2 ⊢
  have m := fun T h => ((l.orbit_stabilizer_axioms_2 g r).2.2 T h).2.2.2.2.2 𝔲 D.symm
  obtain ⟨U, S_maps_basis_into_U⟩ : ∃ U : ℂ → triplet_structure (g + r), ∀ t, U t = T t + corner_pair g (Matrix.of (S (T t))) := ⟨_, fun _ => rfl⟩
  have a1 : ∀ t ∈ ball (0 : ℂ) 1, U t ∈ shifted_set (pair_well_formed g 𝔲) (T t) := fun t h => (m _ (hT.2 t h)).2.2.2.ge ⟨_, (r1 t h).2.2.1, S_maps_basis_into_U t⟩
  have a3 := analytic_perturbation_preserves_property hT (fun t h => (r1 t h).2.1) S_maps_basis_into_U
  have a_le_t_minus_invR_times_J_with_Q := a1 0 z0
  have w := fun T T' h h' => ((l.orbit_topology g r _ T (m T h).2.1).2.1 T' h').2.1
  have hV' := ((((b.transc_rank_props g r M c 𝒯 hg 𝔲 D).2.1 ⊤).2.1 V).1 hV).2
  refine ((cons_vector_def r 𝔲 D V hV _ hp).1 _ a_le_t_minus_invR_times_J_with_Q.1 ((D.sep _ hp _ a_le_t_minus_invR_times_J_with_Q.1).2 (element_in_closure _ a_le_t_minus_invR_times_J_with_Q))).2 (ju r 𝔲 D V Z U hV
    ⟨a3, fun t h => (a1 t h).1⟩ (cancellation_mod_three a_le_t_minus_invR_times_J_with_Q) (fun t h => ⟨hV' _ (r1 t h).1 (a1 t h), by rw [S_maps_basis_into_U]; exact (r1 t h).2.2.2⟩) ?_
      fun 𝔩 bound_iterated k_leq_R_bound => rank_bound_from_vanishing G hT.1 a3 (r2 _ h2) (U := idempotent_trace_decomposition (𝔩 ⊓ combined_lie_algebra 𝔲 (U 0)) (U 0)) fun Δ h => ?_)
  · by_contra! h
    refine t2 (minimum_exponential_sum_implies_zero_derivative _ _ (m _ hp).2.1 (fun t ht => ?_) t₀ t1)
    rw [← w _ _ hp a_le_t_minus_invR_times_J_with_Q, ← h t ht, w _ _ (hT.2 t ht) (a1 t ht)]
    exact y_in _ (hT.2 t ht)
  rw [((l.orbit_topology g r _ _ bound_iterated).2.2.2.1 _ ((m _ a_le_t_minus_invR_times_J_with_Q.1).1.top_divides_y0 l)).2.2.1]
  exact ⟨perturbation_in_lie_normalizer l h bound_iterated k_leq_R_bound, centralizer_monotone le_sup_right _ (subalgebra_dimension_bound l D.symm a_le_t_minus_invR_times_J_with_Q.1 (difference_in_submodule h fun t ht =>
    ⟨_, (r1 t ht).2.2.1, by rw [S_maps_basis_into_U, add_sub_cancel_left]; rfl⟩))⟩

end theta_series_lie_algebra
end
end

section
set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra.height_bounds_and_theta_series_approximation.K
open Matrix matrix_quadratic_form_bounds
variable {g r M : ℕ}
open good_triples_height (holds_for_all_matrices holds_for_all_groups)

theorem base_case_property_valuation_height_approximation (infinite_place_coefficient_data : ℕ) : condition_valuation_and_root_space_property infinite_place_coefficient_data := by
  refine fun g M _ r 𝔲 D => ⟨fun T hT k e _ hk h0 h1 => ?_, fun i i' _ => equiv_iff_separating_set.1 (D.hom i i')⟩
  classical
  let p : coefficient_sum_type g r M →₀ ℕ := Finsupp.equivFunOnFinite.symm fun j => (e j).toNat
  let n : coefficient_sum_type g r M →₀ ℕ := Finsupp.equivFunOnFinite.symm fun j => (-e j).toNat
  have d : ∀ j, (p j : ℤ) - n j = e j := fun j => Int.toNat_sub_toNat_neg _
  have l : equivalent_quadratic_forms 𝔲 p n := equiv_iff_separating_set.2 ⟨by
    simp only [← d, Finset.sum_sub_distrib, sub_eq_zero] at h0
    exact_mod_cast h0, fun S hS => by simpa only [← d, Int.cast_sub, Int.cast_natCast] using h1 S hS⟩
  obtain ⟨γ, m, h2, h3⟩ := D.gen T hT {p, n} (by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro _ (rfl | rfl) _ (rfl | rfl)
    exacts [⟨rfl, fun _ _ => rfl⟩, l, ⟨l.1.symm, fun S hS => (l.2 S hS).symm⟩, ⟨rfl, fun _ _ => rfl⟩])
  obtain ⟨a, ha⟩ := h3 p (by simp)
  obtain ⟨b, hb⟩ := h3 n (by simp)
  have monomial_to_poly : ∀ (β : coefficient_sum_type g r M →₀ ℕ) (a : Fin m → Fin D.n), β + γ = ∑ l, D.α (a l) →
      (∏ j, theta_series_lie_algebra.co M T j ^ β j) * ∏ j, theta_series_lie_algebra.co M T j ^ γ j = ∏ l, D.θ T (a l) := fun β a h => by
    simp only [cell_lifting_data.θ, monomial_two_var, fun β : coefficient_sum_type g r M →₀ ℕ => Finsupp.prod_fintype β (fun k e => theta_series_lie_algebra.co M T k ^ e) fun _ => pow_zero _]
    rw [Finset.prod_comm, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [← pow_add, Finset.prod_pow_eq_pow_sum, ← Finsupp.add_apply, h, Finsupp.coe_finsetSum, Finset.sum_apply]
  have g_at_base : ∏ j, theta_series_lie_algebra.co M T j ^ γ j ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => by
    by_cases h : j ∈ γ.support
    · exact pow_ne_zero _ (h2 j h)
    · rw [Finsupp.notMem_support_iff.1 h, pow_zero]; exact one_ne_zero
  have z : ∀ (x : ℂ) (e : ℤ), x ^ e = x ^ e.toNat / x ^ (-e).toNat := fun x e => by
    obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg e <;> simp
  rw [Finset.prod_congr rfl fun j _ => z _ (e j), Finset.prod_div_distrib, ← mul_div_mul_right _ _ g_at_base]
  refine (congrArg₂ (· / ·) (monomial_to_poly p a ha) (monomial_to_poly n b hb)).symm ▸ ?_
  beta_reduce
  rw [← Finset.prod_div_distrib]
  exact prod_mem fun l _ => hk (a l, b l)

end theta_series_lie_algebra.height_bounds_and_theta_series_approximation.K
end
end

