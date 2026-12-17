import Proofs.bounded_degree_implications
import Proofs.ultraproduct_transcendence_transfer
import Proofs.galois_descent_height
import Proofs.height_dependence_bounds
set_option autoImplicit false
noncomputable section
namespace transcendence_main_conjectures.height_valuation_bounds.Y
open IntermediateField Set Module transcendence_main_conjectures.valuation_height_bounds_2_2.W transcendence_main_conjectures.height_valuation_bounds.V
open Fintype (card)
theorem Y_from_hypotheses (hT : derivation_approximation_framework.height_property_existence_and_transfer_derivation_approximation_framework) (hC : derivation_approximation_framework.property_closed_under_supremum) (hS : derivation_approximation_framework.height_transfer_through_algebraic_map_derivation_approximation_framework) (hD : derivation_approximation_framework.height_property_simplified_transfer) (degree_bound_from_height_valuation_height_degree_bound : transcendence_main_conjectures.degree_bound_from_height_transcendence_main_conjectures) : transcendence_main_conjectures.Y.prop_intermediate_field_decomposition := by
  refine ⟨_, fun s => build_step_result rfl, ?_⟩
  intro s k Ω R _ _ _ _ _ _ _ _ F L κ μ _ _ _ _ _ _ _ _ _ _ j q t y ω w e z cl al ge fr ht cartan_element_bracket_action ⟨n, hz, hs, lattice_height_bound, top, φ₀, phi_is_nonzero, h0⟩ h_mu_no_fixed hw hP gt nb
  classical
  have := derivation_approximation_framework.char_zero_extension k Ω
  obtain ⟨h1, h2⟩ := height_valuation_characterization.1 h0
  have h2 : H k z s (φ₀ * lattice_height_bound) := h2 0
  have fg : derivation_approximation_framework.field_extension_finitely_generated k R := (congrArg IntermediateField.FG top).mp (fg_adjoin_of_finite ((finite_range z).insert lattice_height_bound))
  have pair_to_vector_embedding : AlgebraicIndependent k (j ∘ z) := hz.1.map' (f := j.restrictScalars k) j.injective
  have rj : ∀ r : adjoin k (range (j ∘ z)), ∃ x, j x = r := fun r => (adjoin_le_iff (T := (j.restrictScalars k).fieldRange)).2 (by rintro _ ⟨i, rfl⟩; exact ⟨z i, rfl⟩) r.2
  have D : ∀ a ∈ insert (algebraMap F L ω) (range w ∪ range (algebraMap Ω L ∘ e)), IsIntegral (adjoin k (range (j ∘ z))) a ∧
      (minpoly (adjoin k (range (j ∘ z))) a).natDegree ≤ s ∧ ∃ φ ≠ (0 : R), H k (j ∘ z) s (j φ) ∧ H k (j ∘ z) s (j φ * a) := fun a m => by
    obtain ⟨P, P0, d, v⟩ := hP a m
    obtain ⟨r, poly_f, p1, p2, two_pow_le_ack_three⟩ := lead pair_to_vector_embedding P0 d v
    obtain ⟨x, e⟩ := rj r
    rw [← e] at p1 p2
    exact ⟨(isAlgebraic_adjoin_iff.2 (not_not.1 fun h => P0 ((pair_to_vector_embedding.option_iff_transcendental a).2 h (v.trans (map_zero _).symm)))).isIntegral, two_pow_le_ack_three, x,
      fun z => poly_f (Subtype.ext (e.symm.trans (by rw [z, map_zero]; rfl))), p1, p2⟩
  obtain ⟨witness_from_mem, dω, φ₁, eval_alg_hom, a1, a2⟩ := D _ (mem_insert _ _)
  obtain ⟨-, hl, he⟩ := hT.1 Ω F L R j (fg.top Ω) ge fr
  obtain ⟨c, A, _, α, transition_matrix_e7_padic_matrix_and_dense_action, hc, bound_A_by_F, value_group_s, le_add_dup⟩ := galois_descent_non_algebraic_element j (fun s => he F L j s fr) ω w hw (Polynomial.map_monic_ne_zero (f := algebraMap _ L) (minpoly.monic witness_from_mem))
    (Polynomial.natDegree_map_le.trans dω) (fun α a => by
      have := congrArg α.toRingHom (minpoly.aeval (adjoin k (range (j ∘ z))) (algebraMap F L ω))
      rw [Polynomial.aeval_def, Polynomial.hom_eval₂, map_zero, show α.toRingHom.comp (algebraMap (adjoin k (range (j ∘ z))) L) = algebraMap _ L from RingHom.ext fun r => by
        obtain ⟨x, e⟩ := rj r
        exact (congrArg α e).symm.trans ((a x).trans e)] at this
      exact (Polynomial.eval_map _ _).trans this) nb
  have next_n_formula : GT.transcendence_basis_derivation_property Ω (adjoin Ω (range c)) := by
    have := derivation_approximation_framework.char_zero_extension Ω F
    have h3 : GT.transcendence_basis_derivation_property F (⨆ a, adjoin F ((α a).toRingHom '' adjoin F (range w)) :) := hC F L _ _ fun a => by
      obtain ⟨σ, hσ⟩ := bound_A_by_F a
      obtain ⟨β, h4, h5⟩ := derivation_approximation_framework.ultraproduct_transcendence_basis_valuation_bound.factor_endomorphism_through_adjoin_image (α a).toRingHom (adjoin F (range w))
      exact derivation_approximation_framework.ultraproduct_transcendence_basis_valuation_bound.twisted_gl_map hS σ β (fun c => Subtype.ext ((h4 _).trans (hσ c))) gt h5
    rw [value_group_s] at h3
    obtain ⟨j', h4⟩ := derivation_approximation_framework.ultraproduct_transcendence_basis_valuation_bound.exists_alg_equiv_preserving_trdeg_ultraproduct_transcendence_basis_valuation_bound j hl (adjoin Ω (range c))
    exact hD Ω F _ _ j' (derivation_approximation_framework.ultraproduct_transcendence_basis_valuation_bound.fg_top_of_fg_intermediate _ (fg_adjoin_of_finite (finite_range c))) h4 h3
  have descend_2 : ∀ c x, H k (j ∘ z) c (j x) → H k z c x := fun c x => (height_invariance_under_field_embedding (j.restrictScalars k)).1
  obtain ⟨φ, p0, p1, p2⟩ := derivation_commutes_automorphism (k := k) (z := z) (c := s * s + s + 1) (x := Sum.elim (Sum.elim (algebraMap Ω R ∘ e) c) fun o : Option _ => o.elim lattice_height_bound z) (by
    rintro ((i | ⟨i, m⟩) | _ | i)
    · obtain ⟨-, -, φ, p, box_power, box_scalar_multiple⟩ := D _ (.inr (.inr ⟨i, rfl⟩))
      exact ⟨φ, p, (descend_2 _ _ box_power).mono (by omega), (descend_2 s _ (by rw [map_mul]; exact (j.commutes (e i)).symm ▸ box_scalar_multiple)).mono (by omega)⟩
    · obtain ⟨-, -, φ, p, box_power, box_scalar_multiple⟩ := D _ (.inr (.inl ⟨i, rfl⟩))
      have l : s * m + s ≤ s * s + s + 1 := by have := Nat.mul_le_mul_left s m.2.le; omega
      refine ⟨φ₁ ^ (m : ℕ) * φ, mul_ne_zero (pow_ne_zero _ eval_alg_hom) p, ((house_pow_le_pow_house (descend_2 _ _ a1) m).mul (descend_2 _ _ box_power)).mono l, (descend_2 _ _ ?_).mono l⟩
      change H k _ _ (j (_ * c (i, m)))
      rw [map_mul, hc, Finset.mul_sum]
      refine (transcendence_flatness_framework k (j ∘ z) _).sum_mem fun a _ => ?_
      have := (height_invariance_under_field_embedding ((α a).restrictScalars k)).2 ((house_pow_le_pow_house a2 m).mul box_scalar_multiple)
      rw [show (α a).restrictScalars k ∘ j ∘ z = j ∘ z from funext fun i => transition_matrix_e7_padic_matrix_and_dense_action a (z i), mul_pow, mul_mul_mul_comm, ← map_pow, ← map_mul j, map_mul] at this
      rw [← transition_matrix_e7_padic_matrix_and_dense_action a]
      exact this
    · exact ⟨φ₀, phi_is_nonzero, h1.mono (by omega), h2.mono (by omega)⟩
    · exact ⟨1, one_ne_zero, fun O _ => (map_one _).trans_le (one_le_pow₀ (derivation_approximation_framework.height_one_le_derivation_approximation_framework z O)), (one_mul (z i)).symm ▸ (coordinate_satisfies_H i).mono (by omega)⟩)
  have cl : card ((μ ⊕ μ × Fin s) ⊕ Option (Fin q ⊕ κ)) * (s * s + s + 1) ≤ (s + s * s + (s + 1)) * (s * s + s + 1) := Nat.mul_le_mul_right _ (by
    have := Nat.mul_le_mul_right s h_mu_no_fixed
    rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_option]; omega)
  have p2 := fun i => (p2 i).mono cl
  obtain ⟨d, u, θ, case_split_complex_function, hu, m, commutator_defect_with_ab⟩ := all_elements (K := adjoin Ω (range c)) ht cartan_element_bracket_action (g := fun i => ⟨c i, subset_adjoin _ _ ⟨i, rfl⟩⟩) (derivation_approximation_framework.ultraproduct_transcendence_basis_valuation_bound.adjoin_intermediate_field_full _ _ (by rw [← range_comp]; rfl))
  let v := (adjoin Ω (range c)).val.restrictScalars k
  have ex : (fun o : Option (Fin q ⊕ Fin d) => o.elim (θ : R) (Sum.elim (algebraMap Ω R ∘ t) fun i => (u i : R))) =
      v ∘ fun o => o.elim θ (Sum.elim (algebraMap Ω _ ∘ t) u) := funext fun o => by rcases o with _ | _ | _ <;> rfl
  have tb := derivation_approximation_framework.transcendence_basis_glue ht hu
  have weighted_matrix_sum : q + d ≤ s := by
    have := (tb.1.map' (f := v) v.injective).cardinalMk_le_trdeg
    rw [← hz.cardinalMk_eq_trdeg, Cardinal.mk_fintype, Cardinal.mk_fintype, Nat.cast_le, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at this
    exact this.trans n
  have := hz.isAlgebraic_field
  have := (adjoin_finite_generates_top (adjoin k (range z)) ((finite_range z).insert lattice_height_bound) top).2
  have t0 : adjoin (adjoin k (range z)) {lattice_height_bound} = ⊤ := restrictScalars_injective k (by rw [adjoin_adjoin_left, union_singleton, top, restrictScalars_top])
  obtain ⟨r, χ, poly_f, scaled_lambda, h5, -⟩ := prime_ideal_divisibility_sequence h1 phi_is_nonzero
  have hb : H k z (s * s + s) (algebraMap _ R r * lattice_height_bound) := by rw [scaled_lambda, mul_assoc]; exact (h5.mono (Nat.mul_le_mul_left s hs)).mul h2
  obtain ⟨P, P0, coefficientwise_derivation_on_polynomial, nonvanishing_product_lambda_action_and_filtration⟩ := algebraic_dependence_bound_height_invariance_and_dependence degree_bound_from_height_valuation_height_degree_bound hz hs (gen poly_f t0) hb n (x := fun o : Option _ => o.elim lattice_height_bound z) (by rw [Option.range_eq]; exact top)
    (l := v ∘ fun o : Option (Fin q ⊕ Fin d) => o.elim θ (Sum.elim (algebraMap Ω _ ∘ t) u)) (by simpa using weighted_matrix_sum)
    (fun h => (tb.1.option_iff_transcendental θ).1 (h.of_comp v) (tb.isAlgebraic.1 θ)) p0 (p1.mono cl) (by
      rintro (_ | i | i)
      · exact (Submodule.span_le (p := (transcendence_flatness_framework k z _).comap ((LinearMap.mulLeft k φ).comp v.toLinearMap))).2 (by
          rintro _ ⟨i | i, rfl⟩
          exacts [p2 (.inl (.inl i)), p2 (.inl (.inr i))]) m
      · exact p2 (.inr (some (.inl i)))
      · obtain ⟨l, e⟩ := case_split_complex_function i
        exact (congrArg (fun x : adjoin Ω (range c) => H k z _ (φ * x)) e).mp (p2 (.inl (.inr l)))) fun o => p2 (.inr o)
  refine ⟨adjoin Ω (range c), d, u, θ, P, Nat.pos_of_ne_zero ?_, next_n_formula, hu, ?_, P0, ex ▸ nonvanishing_product_lambda_action_and_filtration, Nat.add_le_add weighted_matrix_sum coefficientwise_derivation_on_polynomial⟩
  · rintro rfl
    exact le_add_dup fun i => ((hu.isEmpty_iff_isAlgebraic.1 inferInstance).1 ⟨c i, subset_adjoin _ _ ⟨i, rfl⟩⟩).algebraMap
  · rw [ex, range_comp, ← adjoin_map, commutator_defect_with_ab]
    exact Set.ext fun x => ⟨fun ⟨y, _, e⟩ => e ▸ y.2, fun m => ⟨⟨x, m⟩, trivial, rfl⟩⟩
end transcendence_main_conjectures.height_valuation_bounds.Y
