import Proofs.valuation_submodule_constructions
import Proofs.relation_valuation_ring
set_option autoImplicit false

noncomputable section
namespace transcendence_main_conjectures.relation_valuation_construction.C
open IntermediateField Set Module Submodule transcendence_main_conjectures.C
open derivation_approximation_framework (tangent_space_structure field_extension_finitely_generated cone_small_valuation uniform_derivation_bound derivation_on_ideal_derivation_extension_algebraic transcendence_basis_special_element uniform_random_variable quotients_generate_top ht span_of_images project_2)
open special_subvariety_dynamical_conjectures (dual_algebraic_closure_Q)
theorem combined_construction (filtration_existence_under_valuation_hypotheses : filtration_existence_under_map) (scalar_tower_composition : module_membership_property) (valuation_main_construction_from_hypotheses : valuation_subring_implication_valuation_submodule_constructions) (valuation_to_finite_sequence_result : valuation_to_finite_sequence) (derivation_valuation_transfer_from_hypotheses : derivation_valuation_transfer_valuation_submodule_constructions) (lifted_char_poly_eval : derivation_approximation_framework.implies_full_data) (coepp_transfer : derivation_approximation_framework.multivariate_polynomial_vanishing_condition) {k L S M S' σ τ : Type} [Field k] [Algebra dual_algebraic_closure_Q k]
    [Field L] [Field S] [Field M] [Field S'] [Algebra k L] [Algebra L M] [Algebra k M] [IsScalarTower k L M] [Algebra k S] [Algebra S S'] [Algebra k S']
    [IsScalarTower k S S'] [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ] {O : ValuationSubring L} {φ : O →+* S} {O' : ValuationSubring M}
    {φ' : O' →+* S'} {X : M} {X' : S'} (c : ∀ c, rel φ (algebraMap k L c) (algebraMap k S c))
    (up : ∀ f r, rel φ f r → rel φ' (algebraMap L M f) (algebraMap S S' r)) (x : rel φ' X X') (value_group_s : Function.Surjective φ') (l : IsLocalHom φ')
    (t : Transcendental L X) (a : adjoin L {X} = ⊤) (t' : Transcendental S X') (a' : adjoin S {X'} = ⊤) {u : σ → L} {i : σ}
    {E : σ → Derivation k L L} (ε : {j // j ≠ i} ≃ τ) {v : τ → S} {Δ : τ → Derivation k S S} (f : tangent_space_structure (k := k) u E) (f' : tangent_space_structure (k := k) v Δ)
    (p : uniform_random_variable O' (algebraMap L M (u i))) (h : ∀ j, rel φ (u j.1) (v (ε j))) {R : ℕ → Submodule k L} (hR : ∀ a, ∀ g ∈ R a, u i ^ a * g ∈ O)
    (cn : ∀ (y : M) D, adjoin L {y} = ⊤ → tangent_space_structure (k := k) (Option.elim · y (algebraMap L M ∘ u)) D → ∃ 𝒱 I, (∀ U ∈ insert I 𝒱, C_valuation_submodule_constructions_5 D (y ^ 2)⁻¹ U) ∧
      uniform_random_variable I y⁻¹ ∧ ∀ c f, f ∈ span k {f | ∃ a ≤ c, ∃ g ∈ R a, f = algebraMap L M g * y ^ a} ↔ Le 𝒱 I y c f)
    {ι κ : Type} [Finite ι] [Finite κ] {b : ι → S} {g : κ → S} {w m : ℕ} (kronecker_delta_index : 0 < w) (m0 : 0 < m) (fg : field_extension_finitely_generated dual_algebraic_closure_Q k) (index_three : b ≠ 0)
    (hb : ∀ j, b j ∈ project_2 φ ((u i ^ w * ·) '' R w) ∧ uniform_derivation_bound Δ w (b j)) (g1 : quotients_generate_top k (range b))
    (hc : ∃ c ≠ 0, c ∈ project_2 φ ((u i ^ (w + 1) * ·) '' R (w + 1))) (hg : ∀ j, g j ∈ C_valuation_submodule_constructions_2 Δ (reduction_maps_element_into_image Δ w b) m) :
    ∃ c ≠ 0, ∃ a, ∀ J, ∀ p ∈ span_of_images k g ^ J, c * p ∈ project_2 φ ((u i ^ (a + m * J) * ·) '' R (a + m * J)) := by
  classical
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap dual_algebraic_closure_Q k).injective
  let _ : Algebra dual_algebraic_closure_Q M := ((algebraMap k M).comp (algebraMap dual_algebraic_closure_Q k)).toAlgebra
  let _ : Algebra dual_algebraic_closure_Q S' := ((algebraMap k S').comp (algebraMap dual_algebraic_closure_Q k)).toAlgebra
  have : IsScalarTower dual_algebraic_closure_Q k M := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower dual_algebraic_closure_Q k S' := .of_algebraMap_eq fun _ => rfl
  obtain ⟨s, hs⟩ := zero_set_of_polynomials fg
  obtain ⟨D, D', u', E', Δ', ε', d, d', e', δ', monomial_weight, hu, r, good_subring_from_det_bound⟩ := property_transfer_to_module c up x lifted_char_poly_eval coepp_transfer fg hs l t a t' a' ε f f' p h
  obtain ⟨𝒱, I, n1, shift_two, degree_triple⟩ := cn _ D (bound_scaling t a ((map_ne_zero _).1 p.1)).2 d
  have schwarz_form_and_metric_smoothness : X' ≠ 0 := fun e => t' (e ▸ isAlgebraic_zero)
  have valuation_subring_integral := inv_ne_zero (pow_ne_zero 2 schwarz_form_and_metric_smoothness)
  have o : 1 ≤ I.valuation (algebraMap L M (u i) * X) := by
    have := shift_two.2.1.le
    rwa [map_inv₀, inv_le_one₀ ((Valuation.pos_iff _).2 fun e => shift_two.1 (by rw [e, inv_zero]))] at this
  have lv : ∀ a, ∀ r ∈ project_2 φ ((u i ^ a * ·) '' R a), ∃ f, Le 𝒱 I (algebraMap L M (u i) * X) a f ∧ rel φ' f (algebraMap S S' r * X' ^ a) := fun a r q => by
    obtain ⟨_, ⟨g, q, rfl⟩, q'⟩ := mem_valuation_subring_iff_rel.1 q
    exact ⟨_, (degree_triple a _).1 (subset_span ⟨a, le_rfl, g, q, rfl⟩), rel_mul_pow_lift up x q'⟩
  have pair_eliminate : ∀ a, ∀ U ∈ insert I 𝒱, algebraMap k M a ∈ U := fun a U q => (n1 U q).1.2 a
  obtain ⟨c₀, c0, hc⟩ := hc
  obtain ⟨N, y, mk_valuation_data_entropy_decomposition_determinant⟩ := valuation_to_finite_sequence_result k S' d'.fg _ _ D' d' ι κ _ _ _ m (valuation_main_construction_from_hypotheses k S' d'.fg _ _ D' d' ι κ _ _ _ m m0 valuation_subring_integral
    ((derivation_valuation_transfer_from_hypotheses k S S' τ v Δ X' D' f' a' d' w kronecker_delta_index).2 ι κ b g m m0 index_three (fun j => (hb j).2) hg))
  have eval_sum_poly : ∀ c r, (∃ f, Le 𝒱 I (algebraMap L M (u i) * X) c f ∧ rel φ' f r) →
      r ∈ Subfield.closure {r | ∃ c f, Le 𝒱 I (algebraMap L M (u i) * X) c f ∧ rel φ' f r} := fun c r h => Subfield.subset_closure (by exact ⟨c, h⟩)
  have monomial_basis_function := gen t' a' index_three g1 c0 (fun a => eval_sum_poly 0 _ ⟨_, ⟨fun U q => pair_eliminate a U (Or.inr q), by
    rw [pow_zero]; exact (I.valuation_le_one_iff _).2 (pair_eliminate a I (Or.inl rfl))⟩, cons_bit c up a⟩) (fun j => eval_sum_poly w _ (lv w _ (hb j).1)) (eval_sum_poly _ _ (lv _ _ hc))
  obtain ⟨e, q, ρ, z, rfl, product_triple_homomorphism, q_bracket_bound, pm_identity⟩ := den (x := y) l o fun j => monomial_basis_function _
  have θ : rel φ' (u' (.inr (some i)) * (algebraMap L M (u i) * ((algebraMap L M (u i) * X) ^ 2)⁻¹)) (X' ^ 2)⁻¹ := by
    have := p.1
    have := x.lift_b_nonzero schwarz_form_and_metric_smoothness
    convert (x.pow 2).inv_2 l (pow_ne_zero 2 schwarz_form_and_metric_smoothness) using 1
    rw [hu]
    field_simp
  obtain ⟨Ψ, ac, ψ⟩ := filtration_existence_under_valuation_hypotheses M S' _ _ O' φ' u' _ E' ε' _ Δ' value_group_s l (fun a => cons_bit c up (algebraMap dual_algebraic_closure_Q k a)) e' monomial_weight (by rw [hu]; exact p) r δ' 𝒱 I _ _ θ.1
    k (Fin N) z (fun U q => good_subring_from_det_bound U _ (n1 U q).1 (n1 U q).2) shift_two (θ.2.trans_ne valuation_subring_integral) (range_subset_iff.2 fun a => mem_valuation_subring_iff_rel.2 ⟨_, pair_eliminate a, cons_bit c up a⟩)
  rw [θ.2] at ac
  obtain ⟨δ, predicate_closed_under_iterate⟩ := scalar_tower_composition k S' S' _ Empty _ _ Empty.elim _ D' Δ' hs d' δ' N (φ' ∘ z) Ψ ι κ _ 1 _ _ m w 0 1 ac valuation_subring_integral mk_valuation_data_entropy_decomposition_determinant (fun j => by
    obtain ⟨f, q, q'⟩ := lv w _ (hb j).1
    refine (ψ w 0).ge (mem_valuation_subring_iff_rel.2 ⟨f, And.intro (fun U n => ?_) ?_, q'⟩)
    · rw [pow_zero]; exact (U.valuation_le_one_iff _).2 (q.1 U n)
    · rw [pow_zero, mul_one]; exact q.2) ⟨by simp, fun γ _ => by simpa using ac.one.1⟩
  have h1 : ∀ U : ValuationSubring M, U.valuation 1 ≤ ht (fun i => (z i : M)) U ^ δ := fun U => by
    rw [map_one]
    exact one_le_pow_of_one_le' (le_max_left _ _) δ
  obtain ⟨Q, large_exponent_constant, -⟩ := binomial_poly_def c up x hR ((degree_triple _ _).2 (pm_identity 0 δ 1 (fun U _ => h1 U) (by rw [pow_zero, one_mul]; exact h1 I)))
  rw [mul_one] at large_exponent_constant
  refine ⟨Q.leadingCoeff, Polynomial.leadingCoeff_ne_zero.2 fun n => pow_ne_zero δ product_triple_homomorphism (((q_bracket_bound.pow δ).rel_unique large_exponent_constant).trans (by rw [n, map_zero])),
    Q.natDegree, fun J π n => ?_⟩
  have degree_formula_local_embedding_approximation := predicate_closed_under_iterate J (algebraMap S S' π * (X' ^ m) ^ J) (by rw [one_mul J]; exact power_2 (X' ^ m) n)
  simp only [one_pow, one_mul] at degree_formula_local_embedding_approximation
  obtain ⟨F, unit_shift_lemma, pair_four_eq_neg⟩ := mem_valuation_subring_iff_rel.1 ((ψ _ δ).le degree_formula_local_embedding_approximation)
  obtain ⟨P, pair_five_eq_inv, bounded_isotropic_set_cardinality⟩ := binomial_poly_def c up x hR ((degree_triple _ _).2 (pm_identity _ δ F unit_shift_lemma.1 unit_shift_lemma.2))
  obtain ⟨G, ackermann_7_realization, ackermann_8_realization⟩ := bounded_isotropic_set_cardinality (Q.natDegree + m * J)
  rw [top t' (p := π) (m := m) (J := J) (pair_five_eq_inv.rel_unique (large_exponent_constant.mul pair_four_eq_neg))]
  exact mem_valuation_subring_iff_rel.2 ⟨_, ⟨G, ackermann_7_realization, rfl⟩, ackermann_8_realization⟩

theorem ext (C_implies : transcendence_main_conjectures.C.valuation_subring_extension_to_rational_function) (valuation_characterization_via_subrings_gauss_valuation_construction_2 : transcendence_main_conjectures.C.valuation_characterization_via_subrings_valuation_submodule_constructions) (filtration_existence_under_valuation_hypotheses : transcendence_main_conjectures.C.filtration_existence_under_map) (scalar_tower_composition : transcendence_main_conjectures.C.module_membership_property) (valuation_main_construction_from_hypotheses : transcendence_main_conjectures.C.valuation_subring_implication_valuation_submodule_constructions) (valuation_to_finite_sequence_result : transcendence_main_conjectures.C.valuation_to_finite_sequence) (derivation_valuation_transfer_from_hypotheses : transcendence_main_conjectures.C.derivation_valuation_transfer_valuation_submodule_constructions)
    (lifted_char_poly_eval : derivation_approximation_framework.implies_full_data) (coepp_transfer : derivation_approximation_framework.multivariate_polynomial_vanishing_condition) (monomial_weight : derivation_approximation_framework.valuation_extension_property_derivation_approximation_framework) : transcendence_main_conjectures.C.nonarchimedean_extension_exists := by
  intro k _ _ L S σ τ _ _ _ _ _ _ _ _ O φ u i E ε v Δ value_group_s l c f d p h f' μ ι κ _ _ b g w kronecker_delta_index m m0 fg z index_three hb g1 hc hg
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap dual_algebraic_closure_Q k).injective
  obtain ⟨O', φ', h_witness_94, l', -, un, x, up⟩ := C_implies L S O φ value_group_s l
  obtain ⟨_, t, a⟩ := ratfunc_instances k L
  obtain ⟨_, t', a'⟩ := ratfunc_instances k S
  exact combined_construction filtration_existence_under_valuation_hypotheses scalar_tower_composition valuation_main_construction_from_hypotheses valuation_to_finite_sequence_result derivation_valuation_transfer_from_hypotheses lifted_char_poly_eval coepp_transfer c (fun f r q => by obtain ⟨h, rfl⟩ := q; exact up ⟨f, h⟩) x h_witness_94 l' t a t' a' ε f f' (un _ p) h (R := C_valuation_submodule_constructions_2 E μ)
    (fun a g q => gt_degree_membership monomial_weight f d p z (fun g n r _ => by exact n O r _ p) q) (fun y D s s' => valuation_characterization_via_subrings_gauss_valuation_construction_2 k L (RatFunc L) σ u E y D f s s' μ) kronecker_delta_index m0 fg index_three hb g1 hc hg
end transcendence_main_conjectures.relation_valuation_construction.C
