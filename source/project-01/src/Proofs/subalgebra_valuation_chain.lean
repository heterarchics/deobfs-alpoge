import Proofs.k_data_frame_bundle
import Proofs.transcendence_degree_ext

namespace ideal_saturation_main_theorems.K
open Matrix IntermediateField Set derivation_approximation_framework transcendence_bounded_freeness.dual_basis_structure_galois_valuation_descent.J
open special_subvariety_dynamical_conjectures (dual_algebraic_closure_Q)

theorem transcendence_degree_extension_finiteness.mono {k K : Type} [Field k] [Field K] [Algebra k K] {O : ValuationSubring K} {Z Z' : Set K} (h : Z ⊆ Z') {p m : ℕ}
    {τ : Fin p → K} {π : (Fin m → Fin p) → K} (f : integral_condition_over_base k O Z τ π) : integral_condition_over_base k O Z' τ π := by
  obtain ⟨q, z, t, a, b⟩ := f
  exact ⟨q, z, t, fun i => ⟨(a i).1, h (a i).2⟩, b⟩

theorem multi_subalgebra_valuation_integrality_chain : k_data_bundle_structure → algebraic_element_valuation_property → main_valuation_theorem_finite_bertini_kolmogorov → valuation_subring_transcendence_property → exterior_power_derivations → algebraic_independence_valuation_condition → multi_subalgebra_valuation_integrality := by
  intro o make_tuple tb open_ball tuple_x lc K _ _ p m c A _ τ π fg h_intro_66 ind pi_ne_zero_3 fr
  obtain ⟨E, τ, π, q, y, rfl, rfl, bas, top, ty, mv_polynomial_family_pullback_morphism⟩ :=
    transcendence_degree_extension_finiteness.lift_to_extended_index τ π ind (lc dual_algebraic_closure_Q K p m τ π fg ind fun O hO => transcendence_degree_extension_finiteness.mono (subset_univ _) (fr O hO))
  obtain ⟨r, hr⟩ := transcendence_degree_extension_finiteness.finite_transcendence_degree_transcendence_degree_extension_finiteness fg E
  have hp : Algebra.trdeg dual_algebraic_closure_Q E = p := by rw [← bas.cardinalMk_eq_trdeg, Cardinal.mk_fin]
  have fg_extension : field_extension_finitely_generated dual_algebraic_closure_Q E := (congrArg IntermediateField.FG top).mp (fg_adjoin_of_finite (finite_range y))
  obtain ⟨D, F⟩ := (o.main_result_6_2 dual_algebraic_closure_Q E fg_extension (Fin p) τ bas).1.exists
  choose ℬ monomial_power_basis full_witness_property mollified_bound using fun ν => tuple_x dual_algebraic_closure_Q E K fg p r hp hr q τ D y (A ν) F (h_intro_66 ν)
  obtain ⟨μ, orbit_action, tm, abs_val⟩ := open_ball dual_algebraic_closure_Q E K fg p r hp hr m q τ π y (⋃ ν, ℬ ν) bas top ty mv_polynomial_family_pullback_morphism (finite_iUnion monomial_power_basis)
    (fun O hO => by obtain ⟨ν, h⟩ := mem_iUnion.1 hO; exact (full_witness_property ν O h).2)
    (fun O hO => transcendence_degree_extension_finiteness.mono (fun z hz h => by obtain ⟨ν, h⟩ := mem_iUnion.1 h; exact hz ⟨ν, (full_witness_property ν O h).1⟩) (fr O hO))
  have alg := bas.isAlgebraic_field
  obtain ⟨M, M0, g, g_at_base, hg⟩ := make_tuple dual_algebraic_closure_Q E p q τ D y μ F orbit_action p τ alg
    (tb dual_algebraic_closure_Q E p q τ D y μ F orbit_action p m τ π transcendence_degree_extension_finiteness.base_field_fg alg (fun e => pi_ne_zero_3 (by rw [e]; funext I; exact map_zero _)) tm) p τ
  have one : ∀ i, derivation_frame_existence.one_2 (algebraMap E K ∘ τ) i = algebraMap E K (derivation_frame_existence.one_2 τ i) ∧ derivation_frame_existence.one_2 τ i ∈ insert 1 (range τ) ∧ derivation_frame_existence.one_2 τ i ≠ 0 :=
    fun i => Fin.cases ⟨(map_one _).symm, Or.inl rfl, one_ne_zero⟩ (fun j => ⟨rfl, Or.inr ⟨j, rfl⟩, bas.1.ne_zero j⟩) i
  refine ⟨M, algebraMap E K g, M0, (map_ne_zero _).2 g_at_base, fun O hO => ?_, fun ν δ hδ i => ?_⟩
  · obtain ⟨i, hi⟩ := Finite.exists_max fun i => O.valuation (derivation_frame_existence.one_2 (algebraMap E K ∘ τ) i)
    have s0 := mul_ne_zero g_at_base (one i).2.2
    obtain ⟨l, e, h, e_maps_into_O, -, hs⟩ := o.namespace_derivation_extension_result dual_algebraic_closure_Q E fg_extension (Fin p) τ D F M M0 _ s0 (hg _ (one i).2.1).2 (O.comap (algebraMap E K))
      fun a => hO a
    have h0 : ∏ c, h c ≠ 0 := fun z => s0 (by rw [hs, z, div_zero, zero_pow M0.ne', mul_zero])
    refine ⟨algebraMap E K ∘ h, of fun b a => algebraMap E K (D a (h b)) / algebraMap E K (h b), fun b =>
      ⟨(map_ne_zero _).2 (Finset.prod_ne_zero_iff.1 h0 b (Finset.mem_univ b)), fun θ => ?_⟩, fun j => ?_⟩
    · have ch : θ (algebraMap E K (h b)) = ∑ a, θ (algebraMap E K (τ a)) * algebraMap E K (D a (h b)) := parametrized_family_existence F.dual E.val θ (h b)
      simp only [Function.comp_apply, of_apply]
      rw [ch, Finset.sum_div]
      exact Finset.sum_congr rfl fun a _ => by ring
    · have d : (of fun b a => algebraMap E K (D a (h b)) / algebraMap E K (h b)).det = algebraMap E K (wronskian_2x2 D h / ∏ c, h c) :=
        transcendence_degree_extension_finiteness.matrix_det_ring_hom (algebraMap E K) (fun a b => D a (h b)) h
      have e1 : algebraMap E K (∏ j, e j) ∈ O := prod_mem (S := O.comap (algebraMap E K)) fun j _ => e_maps_into_O j
      rw [d, map_mul]
      refine (mul_le_mul_right (hi j) _).trans ?_
      rw [← map_mul, (one i).1, ← map_mul, hs, map_mul, map_mul, map_pow, map_pow]
      exact mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 e1)
  · rw [(one i).1, ← map_mul]
    exact mollified_bound ν μ M _ δ orbit_action (fun O h => abs_val O (mem_iUnion_of_mem ν h)) (hg _ (one i).2.1).1 hδ
end ideal_saturation_main_theorems.K
