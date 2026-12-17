import Proofs.k_data_frame_bundle
import Proofs.transcendence_basis_transfer_3

set_option autoImplicit false
noncomputable section
open IntermediateField Set derivation_approximation_framework MvPolynomial
open special_subvariety_dynamical_conjectures (dual_algebraic_closure_Q)

namespace ideal_saturation_main_theorems.K

theorem submodule_fst_comap.alg_indep_elim {F k E : Type} [Field F] [Field k] [Field E] [Algebra F k] [Algebra k E] [Algebra F E] [IsScalarTower F k E]
    (fg : field_extension_finitely_generated F k) {n : ℕ} {O : ValuationSubring E} {u : Fin n → E} {i : Fin n} (h : transcendence_basis_special_element k O u i) :
    ∃ (n' : ℕ) (u' : Fin n' → E) (i' : Fin n'), transcendence_basis_special_element F O u' i' := by
  classical
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis F k
  have := fg_top_iff.1 fg
  have := finite_of_algebraicIndependent hs.1
  have := Fintype.ofFinite s
  have tb := transcendence_basis_glue hs h.1
  let e := (Fintype.equivFin (s ⊕ Fin n)).symm
  refine ⟨_, _, e.symm (.inr i), tb.comp_equiv e, by simpa using h.2.1, fun P p0 v => ?_⟩
  let f : Fin (Fintype.card (s ⊕ Fin n)) → MvPolynomial (Fin n) k := fun j => (e j).elim (fun a => C a.1) X
  have ev : aeval (Sum.elim (algebraMap k E ∘ Subtype.val) u ∘ e) P = aeval u (bind₁ f (map (algebraMap F k) P)) := by
    rw [aeval_bind₁, aeval_map_algebraMap]
    refine congrArg (fun g => aeval g P) (_root_.funext fun j => ?_)
    simp only [f, Function.comp_apply]
    rcases e j with a | a <;> simp
  rw [ev]
  refine h.2.2 _ (fun z => p0 (algebraicIndependent_iff.1 (tb.comp_equiv e).1 P (by rw [ev, z, map_zero]))) fun m => v ?_
  obtain ⟨j, a, b⟩ := mem_vars_bind₁ _ _ m
  have : e j = .inr i := by
    simp only [f] at b
    revert b
    rcases e j with a | a <;> simp [eq_comm]
  rw [← this, Equiv.symm_apply_apply]
  exact vars_map _ _ a

theorem submodule_fst_comap.transcendence_basis_from_generic {F k : Type} [Field F] [Field k] [Algebra F k] (fg : field_extension_finitely_generated F k) :
    ∃ (d : ℕ) (t : Fin d → k), IsTranscendenceBasis F t := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis F k
  have := fg_top_iff.1 fg
  have := finite_of_algebraicIndependent hs.1
  have := Fintype.ofFinite s
  exact ⟨_, _, hs.comp_equiv (Fintype.equivFin s).symm⟩

theorem long_hypothesis_chain_implies_algebraic_tuple_valuation : k_data_bundle_structure → extension_to_larger_index → derivation_independence_property → nonzero_slope_implies_lattice_existence_derivation_valuation_framework_3 → combinatorial_structure_probabilistic_independence_bounds_2 → noetherian_fiberwise_analysis → valuation_aeval_commutes → iterative_approximation_estimates → algebraic_element_valuation_property → decomposition_data_ball_containment_transcendence →
    nonexistence_under_flatness → main_valuation_theorem_finite_bertini_kolmogorov := by
  intro o weight_sum_equals_fderiv_ratio substitution_hom predicate_pullback_morphism j_sigma_mul_epsilon_sigma co cs re make_tuple inverse_determinant_scalar bound_card_product_function_space k E _ _ _ _ n
  induction n using Nat.strong_induction_on generalizing k with | _ n ih => ?_
  intro q z D y μ G_composition open_ball _ l m x π fg al pi_ne_zero_3 tm
  refine (weight_sum_equals_fderiv_ratio k E n q z D y μ G_composition open_ball l x al).elim id fun ⟨X, bu, h1, d0⟩ => False.elim ?_
  obtain ⟨r, η, c, ε, poly_f, fin_n_vector, torus_section⟩ := predicate_pullback_morphism k E n z D μ X G_composition bu d0 (substitution_hom k E n z D μ X G_composition bu l m x π pi_ne_zero_3 tm (h1 ▸ one_pos))
  obtain ⟨Ω, w, D', kl, tangent_struct, ge, mono_product_construction⟩ := cs k E n r z D η G_composition torus_section.ind torus_section.closed
    (co k E n r z D η G_composition torus_section.ind torus_section.closed (j_sigma_mul_epsilon_sigma k E n z D μ X G_composition bu r n η c ε z torus_section))
  obtain ⟨m', π', p0, tm'⟩ := re k Ω E n r m z D w D' μ _ π G_composition mono_product_construction pi_ne_zero_3 tm
  have := mv_poly_zero_coeff k Ω
  let _ : Algebra dual_algebraic_closure_Q E := ((algebraMap k E).comp (algebraMap dual_algebraic_closure_Q k)).toAlgebra
  have : IsScalarTower dual_algebraic_closure_Q k E := .of_algebraMap_eq' rfl
  let _ : Algebra dual_algebraic_closure_Q Ω := ((algebraMap k Ω).comp (algebraMap dual_algebraic_closure_Q k)).toAlgebra
  have : IsScalarTower dual_algebraic_closure_Q k Ω := .of_algebraMap_eq' rfl
  have : IsScalarTower dual_algebraic_closure_Q Ω E := .of_algebraMap_eq' rfl
  have le : ∀ S : Set E, adjoin k S ≤ (adjoin Ω S).restrictScalars k := fun S => adjoin_le_iff.2 (subset_adjoin Ω S)
  have good_tuple_def : good_tuple_definition Ω y μ := ⟨top_unique fun a _ => le _ (open_ball.1.ge trivial), open_ball.2⟩
  have h_is_algebraic_12 : Algebra.IsAlgebraic (adjoin Ω (range x)) E := ⟨fun a =>
    (al.isAlgebraic a).ringHom_of_comp_eq (IntermediateField.inclusion (le _)).toRingHom (RingHom.id E)
      (IntermediateField.inclusion_injective (le _)) rfl⟩
  have scale_integer_matrix := field_extension_finitely_generated.trans fg tangent_struct
  obtain ⟨s, t, hs⟩ := submodule_fst_comap.transcendence_basis_from_generic scale_integer_matrix
  obtain ⟨M, M0, l', b, γ, hγ, H⟩ := inverse_determinant_scalar Ω E _ r q _ w D' y μ scale_integer_matrix hs mono_product_construction ge good_tuple_def
    (make_tuple Ω E r q w D' y μ mono_product_construction good_tuple_def l x h_is_algebraic_12 (ih r fin_n_vector Ω q w D' y μ mono_product_construction good_tuple_def l m' x π' scale_integer_matrix h_is_algebraic_12 p0 tm'))
  refine bound_card_product_function_space k E n z D μ X G_composition bu r η c ε Ω w D' poly_f torus_section kl mono_product_construction ⟨M, M0, l', b, γ, hγ, fun s => (H s).imp fun G g =>
    ⟨g.1, g.2.1, fun O n u i hd => ?_⟩⟩
  obtain ⟨n', u', i', h⟩ := submodule_fst_comap.alg_indep_elim fg hd
  exact g.2.2 O n' u' i' h

end ideal_saturation_main_theorems.K
