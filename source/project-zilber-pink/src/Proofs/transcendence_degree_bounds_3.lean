import Mathlib
import Proofs.transcendence_degree_derivations
import Proofs.transcendence_degree_bound_4
import Proofs.transcendence_degree_tools
import Proofs.complex_transcendence_extension
import Proofs.derivation_independence_bound

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace transcendence_approximation_main.G

open abc_analytic_foundation ideal_geometry_conjectures MvPolynomial transcendence_degree_and_diophantine_approximation.is_bounded_degree_poly_eval ideal_geometry_conjectures.Z.combined_six_hypotheses_bundle
open roth_type_height_bounds (height_of_evaluation)

theorem sz_and_ratio_bounds {k : IntermediateField ℚ ℂ} (D : Derivation k ℂ ℂ) :
    ∃ (C : IntermediateField ℚ ℂ) (D' : Derivation C ℂ ℂ), ⇑D' = ⇑D ∧ (∀ u, u ∈ C ↔ D u = 0) ∧ IsAlgClosed C ∧
      ∀ u, IsAlgebraic C u → D u = 0 := by
  let C : IntermediateField ℚ ℂ :=
    { carrier := {u | D u = 0}
      mul_mem' := fun {a b} (ha : D a = 0) (hb : D b = 0) => show D (a * b) = 0 by rw [D.leibniz, ha, hb]; simp
      add_mem' := fun {a b} (ha : D a = 0) (hb : D b = 0) => show D (a + b) = 0 by rw [map_add, ha, hb, add_zero]
      algebraMap_mem' := fun r => D.map_algebraMap (⟨_, k.algebraMap_mem r⟩ : k)
      inv_mem' := fun a (ha : D a = 0) => show D a⁻¹ = 0 by rw [D.leibniz_inv, ha, smul_zero] }
  let D' : Derivation C ℂ ℂ := Derivation.mk' ⟨⟨D, D.map_add⟩, fun c u => by
    show D ((c : ℂ) * u) = (c : ℂ) * D u
    rw [D.leibniz, show D c = 0 from c.2]; simp⟩ fun a b => D.leibniz a b
  have ha : ∀ u, IsAlgebraic C u → D u = 0 := fun u hu => by
    have h1 := D'.map_aeval (minpoly C u) u
    rw [minpoly.aeval, map_zero, smul_eq_mul] at h1
    exact (mul_eq_zero.1 h1.symm).resolve_left
      ((minpoly.irreducible hu.isIntegral).separable.aeval_derivative_ne_zero (minpoly.aeval _ _))
  refine ⟨C, D', rfl, fun _ => Iff.rfl, IsAlgClosed.of_exists_root _ fun p _ hp => ?_, ha⟩
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_aeval_eq_zero ℂ p (Polynomial.degree_pos_of_irreducible hp).ne'
  refine ⟨⟨z, ha z ⟨p, hp.ne_zero, hz⟩⟩, (algebraMap C ℂ).injective ?_⟩
  rw [← Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval, map_zero]
  exact hz

theorem derivation_transcendence_bound_transcendence_degree_bounds_4 (rat : cross_domain_galois_bound) {C : IntermediateField ℚ ℂ} (D : Derivation C ℂ ℂ) [IsAlgClosed C] (hC : ∀ u, D u = 0 → u ∈ C)
    {ι : Type} [Fintype ι] [Nonempty ι] (t P Q R : ι → ℂ) (h : ∀ i, D (t i) ≠ 0 ∧ elliptic_curve_derivation_condition D (t i) (P i) (Q i) (R i))
    (hn : ∀ i k, i ≠ k → ∀ N, ¬ j_related_by_hecke N (append_five Q R i) (append_five Q R k)) :
    Fintype.card ι + 1 ≤ height_of_evaluation C t + height_of_evaluation C (append_five Q R) := by
  rcases ideal_geometry_conjectures.transcendental_integrability.derivation_algebraic_independence_bound_holds C ℂ D (fun f hf => ⟨⟨f, hC f hf⟩, rfl⟩) ι t P Q R (fun i => (h i).1) (fun i => (h i).2.1)
    (fun i => (h i).2.2) with h1 | ⟨i, k, hik, h1, h2⟩
  · rw [← roth_type_height_bounds.gaussian_sum_period_domain.transcendence_degree_eq_range, ← roth_type_height_bounds.gaussian_sum_period_domain.transcendence_degree_eq_range] at h1
    exact_mod_cast h1
  obtain ⟨H, H0, bounded_integral_element_conjecture_hypothesis_coercions⟩ := ideal_geometry_conjectures.Z.transcendence_degree_tools.transcendence_degree_one_implies_pairwise_relation _ _ h1
  obtain ⟨G, germ_at_zero, good_rank_condition⟩ := ideal_geometry_conjectures.Z.transcendence_degree_tools.transcendence_degree_one_implies_pairwise_relation _ _ h2
  have e : ∀ f : ι → ℂ, f ∘ ![i, k] = ![f i, f k] := fun f => funext fun j => by fin_cases j <;> rfl
  obtain ⟨N, -, hN⟩ := rat C D (t ∘ ![i, k]) (P ∘ ![i, k]) (Q ∘ ![i, k]) (R ∘ ![i, k]) H G (fun j => h _) H0 germ_at_zero
    (by rwa [e]) (by rw [← e] at good_rank_condition; exact good_rank_condition)
  exact (hn i k hik N hN).elim

theorem j_invariant_derivative_vanishing {k : IntermediateField ℚ ℂ} (D : Derivation k ℂ ℂ) {t P Q R : ℂ} (h : elliptic_curve_derivation_condition D t P Q R) :
    D (1728 * Q ^ 3 / (Q ^ 3 - R ^ 2)) = 0 ↔ D t = 0 := by
  obtain ⟨h0, -, hQ, hR⟩ := h
  have hd := sub_ne_zero.2 h0
  have e := div_mul_cancel₀ (1728 * Q ^ 3) hd
  generalize 1728 * Q ^ 3 / (Q ^ 3 - R ^ 2) = x at e ⊢
  have c : D 1728 = 0 := by exact_mod_cast D.map_natCast 1728
  have e' := congrArg D (show x * (Q * Q * Q - R * R) = 1728 * (Q * Q * Q) by linear_combination e)
  simp only [D.leibniz, map_sub, smul_eq_mul, c, hQ, hR] at e'
  have key : D x * (Q ^ 3 - R ^ 2) = -20736 * Q ^ 2 * R * D t := by linear_combination e' - 12 * P * D t * e
  refine ⟨fun hx => by_contra fun ht => ?_, fun ht => (mul_eq_zero.1 (by rw [key, ht, mul_zero])).resolve_right hd⟩
  rw [hx, zero_mul] at key
  have q0 : Q ≠ 0 := fun q => by
    rw [q, map_zero] at hQ
    have : R = 0 := by have := (mul_eq_zero.1 hQ.symm).resolve_left ht; linear_combination (-1 / 4) * this
    exact h0 (by rw [q, this]; ring)
  have height_zero_real : R ≠ 0 := fun r => by
    rw [r, map_zero] at hR
    exact pow_ne_zero 2 q0 (by have := (mul_eq_zero.1 hR.symm).resolve_left ht; linear_combination (-1 / 6) * this)
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 q0)) height_zero_real) ht key.symm

theorem root_in_algebraic_closure_set {C : IntermediateField ℚ ℂ} {S : Set ℂ} {p : Polynomial ℂ} {u : ℂ} (h0 : p ≠ 0)
    (hc : ∀ d, p.coeff d ∈ algebraic_closure_adjoin C S) (hu : p.eval u = 0) : u ∈ algebraic_closure_adjoin C S := by
  let L := algebraicClosure (IntermediateField.adjoin C S) ℂ
  obtain ⟨q, rfl⟩ := (Polynomial.mem_lifts _).1 ((Polynomial.lifts_iff_coeff_lifts (f := algebraMap L ℂ) p).2
    fun d => ⟨⟨_, mem_algebraicClosure_iff.2 (mem_algebraic_closure_adjoin_iff.1 (hc d))⟩, rfl⟩)
  exact mem_algebraic_closure_adjoin_iff.2 (IsAlgebraic.restrictScalars _ (S := L)
    ⟨q, fun h => h0 (by rw [h, Polynomial.map_zero]), by rwa [Polynomial.eval_map_algebraMap] at hu⟩)

theorem algebraic_independent_basis_extraction {n : ℕ} (k : IntermediateField ℚ ℂ) (x : Fin n → ℂ) (T : Finset (Fin n)) :
    ∃ I ⊆ T, I.card = height_of_evaluation k (fun i : T => x i) ∧ AlgebraicIndependent k (fun i : I => x i) ∧
      ∀ a ∈ T, x a ∈ algebraic_closure_adjoin k (x '' (I : Set (Fin n))) := by
  obtain ⟨I, h1, h2, h3⟩ := R.independent_evaluations_bound (k := k) fun i : T => x i
  have hm : ∀ i : I.map (Function.Embedding.subtype _), ∃ j : I, j.1.1 = i.1 := fun i =>
    (Finset.mem_map.1 i.2).elim fun j e => ⟨⟨j, e.1⟩, e.2⟩
  choose f hf using hm
  refine ⟨I.map (Function.Embedding.subtype _), fun i hi => (Finset.mem_map.1 hi).elim fun j e => e.2 ▸ j.2,
    (Finset.card_map _).trans h1, ?_, fun a ha => monotone_algebraic_closure_adjoin ?_ (mem_algebraic_closure_adjoin_iff.2 (h3 ⟨a, ha⟩))⟩
  · have := h2.comp f fun i i' e => Subtype.ext (by rw [← hf i, ← hf i', e])
    rwa [show (fun i : I => x i.1.1) ∘ f = fun i => x i.1 from funext fun i => congrArg x (hf i)] at this
  · rintro _ ⟨j, rfl⟩
    exact subset_algebraic_closure_adjoin _ ⟨j.1.1, Finset.mem_coe.2 (Finset.mem_map_of_mem _ j.2), rfl⟩

theorem index_type_constructor (rat : cross_domain_galois_bound) {n : ℕ} (matrix_right_inverse : IntermediateField ℚ ℂ) (finsupp_of_tuple : Countable matrix_right_inverse) (hq : algebraicClosure ℚ ℂ ≤ matrix_right_inverse)
    (D : Derivation matrix_right_inverse ℂ ℂ) (t P Q R : Fin n → ℂ) (g : Fin n → Fin 2 → Fin 2 → ℂ) (s c : ℂ) (T main_structure_valuation_subgroup_factorization : Finset (Fin n))
    (a : Fin n → Fin n) (H : Fin n → Fin 2 → Fin 2 → Polynomial (Polynomial ℂ)) (a1 : ∀ i ∈ main_structure_valuation_subgroup_factorization, a i = i)
    (a2 : ∀ i, i ∉ main_structure_valuation_subgroup_factorization → a i ∈ T) (kernel_nonzero : ∃ i, D (t i) ≠ 0) (hR : ∀ i, elliptic_curve_derivation_condition D (t i) (P i) (Q i) (R i)) (c1 : c ∈ matrix_right_inverse)
    (c0 : c ≠ 0) (hH : ∀ i r r' d e, ((H i r r').coeff d).coeff e ∈ matrix_right_inverse)
    (hg : ∀ i r r', (H i r r').map (Polynomial.evalRingHom s) ≠ 0 ∧ (H i r r').evalEval s (g i r r') = 0)
    (hd : ∀ i, g i 0 0 * g i 1 1 - g i 0 1 * g i 1 0 ≠ 0) (hc : ∀ i ∈ main_structure_valuation_subgroup_factorization, g i 1 0 ≠ 0)
    (hm : ∀ i, g i 0 0 * (c * t (a i)) + g i 0 1 - c * t i * (g i 1 0 * (c * t (a i)) + g i 1 1) = 0) :
    ∃ (k : IntermediateField ℚ ℂ) (J T1 I : Finset (Fin n)), matrix_right_inverse ≤ k ∧ transcendence_setup_transcendence_approximation_main k (append_five Q R) J T1 I ∧
      T1.card + ((J \ main_structure_valuation_subgroup_factorization).image a).card ≤ I.card + T.card := by
  classical
  obtain ⟨C, D', def_adjoint_commutator, floor_scaled_decay, ac, hC⟩ := sz_and_ratio_bounds D
  have ceiling_quotient_le_c : matrix_right_inverse ≤ C := fun u hu => (floor_scaled_decay u).2 (D.map_algebraMap (⟨u, hu⟩ : matrix_right_inverse))
  obtain ⟨J, left_kernel_of_one_minus_eps⟩ : ∃ J : Finset (Fin n), ∀ i, i ∈ J ↔ D (t i) = 0 := ⟨Finset.univ.filter fun i => D (t i) = 0, by simp⟩
  have hx : ∀ i, D (append_five Q R i) = 0 ↔ i ∈ J := fun i => (j_invariant_derivative_vanishing D (hR i)).trans (left_kernel_of_one_minus_eps i).symm
  obtain ⟨T1, t1, t2, sum_bounded_by_next_growth⟩ := ideal_geometry_conjectures.Z.transcendence_degree_tools.finite_coprime_reps_dedekind Jᶜ (fun i k => ∃ N, j_related_by_hecke N (append_five Q R i) (append_five Q R k))
    (fun i k ⟨N, h⟩ => ⟨N, abc_analytic_foundation.J.smith_normal_form_main_result_e _ _ _ h⟩) fun i => ⟨1, hecke_j_relation_base_case _⟩
  obtain ⟨i0, kernel_preservation_bounded_height_polynomials_and_eigenform_existence⟩ := kernel_nonzero
  obtain ⟨index_three, corollary_Q, -⟩ := sum_bounded_by_next_growth i0 (Finset.mem_compl.2 (mt (left_kernel_of_one_minus_eps i0).1 kernel_preservation_bounded_height_polynomials_and_eigenform_existence))
  have : Nonempty T1 := ⟨⟨index_three, corollary_Q⟩⟩
  have h1 := derivation_transcendence_bound_transcendence_degree_bounds_4 rat D' (fun u hu => (floor_scaled_decay u).2 (def_adjoint_commutator ▸ hu)) (fun i : T1 => t i) (fun i => P i) (fun i => Q i) (fun i => R i)
    (fun i => by rw [def_adjoint_commutator]; exact ⟨mt (left_kernel_of_one_minus_eps i).2 (Finset.mem_compl.1 (t1 i.2)), hR i⟩)
    fun i k hik N hN => t2 i i.2 k k.2 (fun e => hik (Subtype.ext e)) ⟨N, hN⟩
  change _ ≤ _ + height_of_evaluation C fun i : T1 => append_five Q R i at h1
  generalize append_five Q R = x at *
  let k := IntermediateField.adjoin ℚ ((matrix_right_inverse : Set ℂ) ∪ x '' (J : Set (Fin n)))
  have h_ceiling_quotient_le : matrix_right_inverse ≤ k := fun u hu => IntermediateField.subset_adjoin _ _ (Or.inl hu)
  have bounded_eigenvector_unit_properties : ∀ i ∈ J, x i ∈ k := fun i hi => IntermediateField.subset_adjoin _ _ (Or.inr ⟨i, hi, rfl⟩)
  have W_c1_eq_M1_c : k ≤ C := IntermediateField.adjoin_le_iff.2 (by
    rintro _ (h | ⟨i, hi, rfl⟩)
    exacts [ceiling_quotient_le_c h, (floor_scaled_decay _).2 ((hx i).2 hi)])
  have hmem : ∀ i, i ∈ J ↔ IsAlgebraic k (x i) := fun i => ⟨fun h => isAlgebraic_algebraMap (⟨x i, bounded_eigenvector_unit_properties i h⟩ : k),
    fun h => (hx i).1 (hC _ (is_algebraic_of_subfield k C W_c1_eq_M1_c h))⟩
  obtain ⟨I, i_two_ge_one, inv_gamma_mul_eq_one, iterate_three_eq_compose, iterate_four_eq_compose⟩ := algebraic_independent_basis_extraction k x T1
  have h2 : height_of_evaluation C (fun i : T1 => x i) ≤ I.card := by
    let : Algebra k C := (IntermediateField.inclusion W_c1_eq_M1_c).toAlgebra
    have : IsScalarTower k C ℂ := .of_algebraMap_eq fun _ => rfl
    have := ideal_geometry_conjectures.S.algebraic_independence_transcendence_degree.alg_indep_result_4_transcendence_degree_scalar_tower_le k C ℂ (Set.range fun i : T1 => x i)
    rw [← roth_type_height_bounds.gaussian_sum_period_domain.transcendence_degree_eq_range, ← roth_type_height_bounds.gaussian_sum_period_domain.transcendence_degree_eq_range, ← inv_gamma_mul_eq_one] at this
    exact_mod_cast this
  have hsub : (J \ main_structure_valuation_subgroup_factorization).image a ⊆ T := fun b hb => by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hb
    exact a2 i (Finset.mem_sdiff.1 hi).2
  have h3 : height_of_evaluation C (fun i : T1 => t i) ≤ Fintype.card (Option ↥(T \ (J \ main_structure_valuation_subgroup_factorization).image a)) := by
    let gen : Option ↥(T \ (J \ main_structure_valuation_subgroup_factorization).image a) → ℂ := fun o => o.elim s fun b => t b
    have weight_support_set : ∀ o, gen o ∈ algebraic_closure_adjoin C (Set.range gen) := fun o => subset_algebraic_closure_adjoin _ ⟨o, rfl⟩
    have nat_poly_bound_growth_bound_predicates : ∀ u, u ^ 2 ∈ algebraic_closure_adjoin C (Set.range gen) → u ∈ algebraic_closure_adjoin C (Set.range gen) := fun u => radical_stability_algebraic_closure two_pos
    have prop_canonical_bound : ∀ u ∈ C, u ∈ algebraic_closure_adjoin C (Set.range gen) := fun u hu => (algebraic_closure_adjoin C _).algebraMap_mem ⟨u, hu⟩
    have gg : ∀ i r r', g i r r' ∈ algebraic_closure_adjoin C (Set.range gen) := fun i r r' => root_in_algebraic_closure_set (hg i r r').1 (fun d => by
      rw [Polynomial.coeff_map, Polynomial.coe_evalRingHom, Polynomial.eval_eq_sum_range]
      exact sum_mem fun e _ => mul_mem (prop_canonical_bound _ (ceiling_quotient_le_c (hH i r r' d e))) (pow_mem (weight_support_set none) _))
      ((Polynomial.map_evalRingHom_eval _ _ _).trans (hg i r r').2)
    refine trans_degree_bound_by_spanning _ gen fun i => ?_
    generalize algebraic_closure_adjoin C (Set.range gen) = L at *
    have supported_by_K_only := prop_canonical_bound c (ceiling_quotient_le_c c1)
    have poly_size_bound : ∀ u, c * u ∈ L → u ∈ L := fun u h => division_closure_in_K h supported_by_K_only c0 (mul_comm _ _)
    have hT : ∀ b ∈ T, c * t b ∈ L := fun b hb => by
      by_cases h : b ∈ (J \ main_structure_valuation_subgroup_factorization).image a
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 h
        have z := mul_mem supported_by_K_only (prop_canonical_bound _ ((floor_scaled_decay _).2 ((left_kernel_of_one_minus_eps i).1 (Finset.mem_sdiff.1 hi).1)))
        refine division_closure_in_K (sub_mem (mul_mem z (gg i 1 1)) (gg i 0 1)) (sub_mem (gg i 0 0) (mul_mem z (gg i 1 0)))
          (fun h0 => hd i ?_) (by linear_combination hm i)
        linear_combination (g i 1 1 + g i 1 0 * (c * t (a i))) * h0 - g i 1 0 * hm i
      · exact mul_mem supported_by_K_only (weight_support_set (some ⟨b, Finset.mem_sdiff.2 ⟨hb, h⟩⟩))
    refine poly_size_bound _ ?_
    obtain ⟨i, -⟩ := i
    have m := hm i
    by_cases hi : i ∈ main_structure_valuation_subgroup_factorization
    · rw [a1 i hi] at m
      have w := sub_mem (gg i 1 1) (gg i 0 0)
      have v := add_mem (gg i 1 0) (gg i 1 0)
      have := nat_poly_bound_growth_bound_predicates (c * t i * (g i 1 0 + g i 1 0) + (g i 1 1 - g i 0 0)) (by
        convert add_mem (mul_mem w w) (mul_mem v (add_mem (gg i 0 1) (gg i 0 1))) using 1
        linear_combination (-4 * g i 1 0) * m)
      exact division_closure_in_K (sub_mem this w) v (fun h0 => hc i hi (by linear_combination (1 / 2) * h0)) (by ring)
    · have z := hT _ (a2 i hi)
      refine division_closure_in_K (add_mem (mul_mem (gg i 0 0) z) (gg i 0 1)) (add_mem (mul_mem (gg i 1 0) z) (gg i 1 1))
        (fun h0 => hd i ?_) (by linear_combination -m)
      linear_combination (g i 0 0 - g i 1 0 * (c * t i)) * h0 - g i 1 0 * m
  rw [Fintype.card_option, Fintype.card_coe, Finset.card_sdiff_of_subset hsub] at h3
  rw [Fintype.card_coe] at h1
  have h4 := Finset.card_le_card hsub
  refine ⟨k, J, T1, I, h_ceiling_quotient_le, ⟨transcendence_approximation_main.R.countable_adjoin ((Set.countable_coe_iff.1 finsupp_of_tuple).union (J.finite_toSet.image x).countable),
    hq.trans h_ceiling_quotient_le, hmem, i_two_ge_one, Finset.card_pos.1 (inv_gamma_mul_eq_one ▸ non_algebraic_implies_positive_trans_degree _ (i := ⟨index_three, corollary_Q⟩)
      (mt (hmem index_three).2 (Finset.mem_compl.1 (t1 corollary_Q)))), iterate_three_eq_compose, fun i => ?_, fun i hi => sum_bounded_by_next_growth i (Finset.mem_compl.2 hi)⟩, by omega⟩
  by_cases hi : i ∈ J
  · exact ((hmem i).1 hi).tower_top _
  obtain ⟨b, hb, N, hN⟩ := sum_bounded_by_next_growth i (Finset.mem_compl.2 hi)
  exact mem_algebraic_closure_adjoin_iff.1 (monotone_algebraic_closure_adjoin (Set.singleton_subset_iff.2 (iterate_four_eq_compose b hb)) (mem_algebraic_closure_adjoin_iff.2 (ideal_geometry_conjectures.Z.transcendence_degree_tools.algebraic_over_smaller_adjoin_implies_over_larger k (hq.trans h_ceiling_quotient_le) _ _
    (ideal_geometry_conjectures.Z.complex_endomorphism_extension.hecke_relation_implies_algebraicity_instance N _ _ (abc_analytic_foundation.J.smith_normal_form_main_result_e _ _ _ hN)))))

end transcendence_approximation_main.G
