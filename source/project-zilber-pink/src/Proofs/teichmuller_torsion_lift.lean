import Proofs.witt_vector_point_relation

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.main_theorems_and_valuation_conditions
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space entropy_decomposition_determinant.module_map_teichmuller bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant.probabilistic_independence_bounds (positive_valuation_set localization_at_prime_derivation_existence_localization transfer_structure_congruence single_finsupp_probabilistic_independence_bounds)

namespace point_satisfies_relation
variable {p m : ℕ}

theorem regular_element_torsion_free {a : localization_at_prime_derivation_existence_localization p m} (ha : is_initial_value a) {c : ZMod (p ^ (m + 1))} (h : c • a = 0) : c = 0 := by
  obtain ⟨g, rfl⟩ := ha
  have e : g.1 (c • single_finsupp_probabilistic_independence_bounds 0) = g.1 0 := by rw [map_smul, map_zero]; exact h
  simpa using DFunLike.congr_fun (g.1.injective e) 0

theorem vanishing_coeff_disjointness {a : localization_at_prime_derivation_existence_localization p m} (h0 : a 0 = 0) (j : ℕ) : closure_transfer_across_spans (single_finsupp_probabilistic_independence_bounds 0) ⊓ height_inv_real_le_two a j = ⊥ := by
  refine eq_bot_iff.2 fun x hx => ?_
  obtain ⟨hx₁, hx₂⟩ := Submodule.mem_inf.1 hx
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx₁
  obtain ⟨d, hd⟩ := Submodule.mem_span_singleton.1 hx₂
  have e := DFunLike.congr_fun hd 0
  simp [h0] at e
  simp [← e]

variable [Fact p.Prime]

theorem shifted_scalar_coeff_ideal {a : localization_at_prime_derivation_existence_localization p m} (h0 : a 0 = 0) (ha : is_initial_value a) {j : ℕ} (hj : j ≤ m + 1) :
    closure_transfer_across_spans (single_finsupp_probabilistic_independence_bounds 0 + (p : ZMod (p ^ (m + 1))) ^ (m + 1 - j) • a) ⊓ closure_transfer_across_spans (single_finsupp_probabilistic_independence_bounds 0) = height_inv_real_le_two (single_finsupp_probabilistic_independence_bounds 0) (m + 1 - j) := by
  set b := (p : ZMod (p ^ (m + 1))) ^ (m + 1 - j) • a with hb
  have kill : (p : ZMod (p ^ (m + 1))) ^ j • b = 0 := by
    rw [hb, smul_smul, ← pow_add, Nat.add_sub_cancel' hj, box_submodule_divisibility.prime_pow_exceeds_modulus_is_zero le_rfl, zero_smul]
  rw [height_inv_real_le_two, Nat.sub_sub_self hj]
  refine le_antisymm (fun x hx => ?_) ((Submodule.span_singleton_le_iff_mem _ _).2 ?_)
  · obtain ⟨hx₁, hx₂⟩ := Submodule.mem_inf.1 hx
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx₁
    have hcb : c • b ∈ closure_transfer_across_spans (single_finsupp_probabilistic_independence_bounds 0) ⊓ height_inv_real_le_two a j := by
      refine Submodule.mem_inf.2 ⟨?_, Submodule.smul_mem _ c (Submodule.mem_span_singleton_self _)⟩
      have := Submodule.sub_mem _ hx₂ (Submodule.smul_mem _ c (Submodule.mem_span_singleton_self (single_finsupp_probabilistic_independence_bounds 0 : localization_at_prime_derivation_existence_localization p m)))
      rwa [smul_add, add_sub_cancel_left] at this
    rw [vanishing_coeff_disjointness h0, Submodule.mem_bot, hb, smul_smul] at hcb
    have hc := regular_element_torsion_free ha hcb
    rw [mul_comm, ← box_submodule_divisibility.p_pow_divides_iff_zero, box_submodule_divisibility.pow_dvd_mul_iff_pow_sub_dvd le_rfl, Nat.sub_sub_self hj] at hc
    obtain ⟨d, rfl⟩ := hc
    rw [smul_add, mul_comm _ d, mul_smul, mul_smul, kill, _root_.smul_zero, add_zero]
    exact Submodule.smul_mem _ d (Submodule.mem_span_singleton_self _)
  · refine Submodule.mem_inf.2 ⟨?_, Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)⟩
    have := Submodule.smul_mem (closure_transfer_across_spans (single_finsupp_probabilistic_independence_bounds 0 + b)) ((p : ZMod (p ^ (m + 1))) ^ j) (Submodule.mem_span_singleton_self _)
    rwa [smul_add, kill, add_zero] at this

theorem scalar_mul_teichmuller_compat (a : localization_at_prime_derivation_existence_localization p m) (k : ℕ) :
    (witt_vector_of_poly ((p : ZMod (p ^ (m + 1))) ^ k • a)).SubmoduleRelation (m + 1) ((p : witt_vector_over_Zp p) ^ k • witt_vector_of_poly a) := by
  intro l
  set n := p ^ k * (a l).val with hn
  have cast : ((p : ZMod (p ^ (m + 1))) ^ k • a) l = (n : ZMod (p ^ (m + 1))) := by
    simp [hn]
  have e : (n : witt_vector_over_Zp p) = ((p ^ (m + 1) : ℕ) : witt_vector_over_Zp p) * (n / p ^ (m + 1) : ℕ) + (n % p ^ (m + 1) : ℕ) := by
    rw [← Nat.cast_mul, ← Nat.cast_add, Nat.div_add_mod]
  have e' : (p : witt_vector_over_Zp p) ^ k * ((a l).val : witt_vector_over_Zp p) = n := by simp [hn]
  refine ⟨-((n / p ^ (m + 1) : ℕ) : witt_vector_over_Zp p), ?_⟩
  simp only [witt_vector_of_poly, Finsupp.mapRange_apply, Finsupp.smul_apply, smul_eq_mul, cast, ZMod.val_natCast, e', e]
  push_cast
  ring

variable {Ω : finite_strict_complete_distance.{0} (positive_valuation_set p)} {κ : ℝ} {X : equivariant_zeta_structure m Ω κ}

theorem tor_unit_zeta_identity {b : localization_at_prime_derivation_existence_localization p m} (hb : b 0 = 0) (D : ℕ) :
    X.nat_poly_bound_growth_bound_predicates D (witt_vector_word_truncate D [(b, 1)]) = X.ζ (closure_transfer_across_spans (single_finsupp_probabilistic_independence_bounds 0 + b)) := by
  have h1 : Units.mk0 (1 : positive_valuation_set p) one_ne_zero = 1 := Units.ext rfl
  have hr : inverse_iterate_frobenius (p := p) D 1 = 1 := map_one (iterateFrobeniusEquiv (positive_valuation_set p) p D).symm
  simp only [witt_vector_word_truncate, List.map_cons, List.map_nil, hr, equivariant_zeta_structure.nat_poly_bound_growth_bound_predicates, equivariant_zeta_structure.eqv_scaling, List.prod_cons, List.prod_nil, mul_one]
  rw [equivariant_zeta_structure.indicator_nnreal_module_map_teichmuller, dite_eq_right one_ne_zero, h1, map_one, inv_one, map_one, one_mul, mul_one,
    X.zeta_mul_action _ (Or.inl (Submodule.fg_span_singleton _)), equivariant_torus_zeta_congruence, elementary_row_equiv_apply, Finsupp.single_eq_same, one_smul,
    Finsupp.erase_of_notMem_support (by simpa using hb)]

theorem eq_scaled_up (hL : p_adic_separation_and_convergence) (O : witt_vector_limit_structure X) {a : localization_at_prime_derivation_existence_localization p m} (h0 : a 0 = 0) (k : ℕ) :
    O.pt ((p : witt_vector_over_Zp p) ^ k • witt_vector_of_poly a) = X.ζ (closure_transfer_across_spans (single_finsupp_probabilistic_independence_bounds 0 + (p : ZMod (p ^ (m + 1))) ^ k • a)) := by
  set b := (p : ZMod (p ^ (m + 1))) ^ k • a with homogeneous_poly_eval_bound_galois_valuation_analytic_structure
  have hb : b 0 = 0 := by simp [homogeneous_poly_eval_bound_galois_valuation_analytic_structure, h0]
  have hw : (witt_vector_word_sum [(b, (1 : positive_valuation_set p))]).SubmoduleRelation (m + 1) ((p : witt_vector_over_Zp p) ^ k • witt_vector_of_poly a) := by
    simpa [witt_vector_word_sum] using scalar_mul_teichmuller_compat a k
  have lim := O.word [(b, 1)] _ (by simpa using hb) hw
  have const : cauchy_seq_witt_vector p (fun D => X.nat_poly_bound_growth_bound_predicates D (witt_vector_word_truncate D [(b, 1)])) (X.ζ (closure_transfer_across_spans (single_finsupp_probabilistic_independence_bounds 0 + b))) :=
    ⟨0, .of_forall fun D => by dsimp only; rw [tor_unit_zeta_identity hb]; exact witt_congruence_pair.identity_2 _ (zero_div _).ge⟩
  exact (hL p Ω _).2.1 _ _ lim const

end point_satisfies_relation

open point_satisfies_relation in
theorem main_result_section_2 : point_satisfies_relation := by
  intro hL p _ m Ω κ X O a j h0 ha hj
  set b := (p : ZMod (p ^ (m + 1))) ^ (m + 1 - j) • a with homogeneous_poly_eval_bound_galois_valuation_analytic_structure
  have fg : ∀ v : localization_at_prime_derivation_existence_localization p m, fg_or_eventually (closure_transfer_across_spans v) := fun v => Or.inl (Submodule.fg_span_singleton v)
  have hE : height_inv_real_le_two (single_finsupp_probabilistic_independence_bounds 0 : localization_at_prime_derivation_existence_localization p m) (m + 1 - j) ≤ closure_transfer_across_spans (single_finsupp_probabilistic_independence_bounds 0) :=
    (Submodule.span_singleton_le_iff_mem _ _).2 (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
  have disjoint_spans_preserved := vanishing_coeff_disjointness h0 j
  refine ⟨equivariant_zeta_structure.Over.zeta (X := X) (show condition_at_index 1 0 (height_inv_real_le_two a j) from Or.inl ⟨Submodule.fg_span_singleton _, ?_⟩), ?_⟩
  · exact (Submodule.span_singleton_le_iff_mem _ _).2 (hyp_one_iff_vanishes.2 (by simp [h0]))
  have hLE : height_inv_real_le_two a j ⊓ height_inv_real_le_two (single_finsupp_probabilistic_independence_bounds 0 : localization_at_prime_derivation_existence_localization p m) (m + 1 - j) = ⊥ :=
    eq_bot_iff.2 (disjoint_spans_preserved ▸ le_inf (inf_le_right.trans hE) inf_le_left)
  have hsup : height_inv_real_le_two a j ⊔ height_inv_real_le_two (single_finsupp_probabilistic_independence_bounds 0 : localization_at_prime_derivation_existence_localization p m) (m + 1 - j) ⊔ closure_transfer_across_spans (single_finsupp_probabilistic_independence_bounds 0) = closure_transfer_across_spans (single_finsupp_probabilistic_independence_bounds 0 + b) ⊔ closure_transfer_across_spans (single_finsupp_probabilistic_independence_bounds 0) := by
    rw [sup_assoc, sup_eq_right.2 hE]
    refine le_antisymm (sup_le ((Submodule.span_singleton_le_iff_mem _ _).2 ?_) le_sup_right)
      (sup_le ((Submodule.span_singleton_le_iff_mem _ _).2 ?_) le_sup_right)
    · have := Submodule.sub_mem _ (Submodule.mem_sup_left (Submodule.mem_span_singleton_self (single_finsupp_probabilistic_independence_bounds 0 + b)))
        (Submodule.mem_sup_right (Submodule.mem_span_singleton_self (single_finsupp_probabilistic_independence_bounds 0 : localization_at_prime_derivation_existence_localization p m)) :
          (single_finsupp_probabilistic_independence_bounds 0 : localization_at_prime_derivation_existence_localization p m) ∈ closure_transfer_across_spans (single_finsupp_probabilistic_independence_bounds 0 + b) ⊔ closure_transfer_across_spans (single_finsupp_probabilistic_independence_bounds 0))
      rwa [add_sub_cancel_left] at this
    · exact Submodule.add_mem _ (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
        (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _))
  have hinf : (height_inv_real_le_two a j ⊔ height_inv_real_le_two (single_finsupp_probabilistic_independence_bounds 0 : localization_at_prime_derivation_existence_localization p m) (m + 1 - j)) ⊓ closure_transfer_across_spans (single_finsupp_probabilistic_independence_bounds 0) = height_inv_real_le_two (single_finsupp_probabilistic_independence_bounds 0 : localization_at_prime_derivation_existence_localization p m) (m + 1 - j) := by
    rw [sup_comm, sup_inf_assoc_of_le _ hE, inf_comm, disjoint_spans_preserved, sup_bot_eq]
  rw [X.f_prime_additive.mod (height_inv_real_le_two a j) (height_inv_real_le_two (single_finsupp_probabilistic_independence_bounds 0 : localization_at_prime_derivation_existence_localization p m) (m + 1 - j)) (fg _) (fg _), hLE, X.f_prime_additive.bot, op_zero_right,
    X.f_prime_additive.mod (height_inv_real_le_two a j ⊔ height_inv_real_le_two (single_finsupp_probabilistic_independence_bounds 0 : localization_at_prime_derivation_existence_localization p m) (m + 1 - j)) (closure_transfer_across_spans (single_finsupp_probabilistic_independence_bounds 0 : localization_at_prime_derivation_existence_localization p m)) (.inl ((Submodule.fg_span_singleton _).sup (Submodule.fg_span_singleton _))) (fg _),
    eq_scaled_up hL O h0, X.f_prime_additive.mod (closure_transfer_across_spans (single_finsupp_probabilistic_independence_bounds 0 + b)) (closure_transfer_across_spans (single_finsupp_probabilistic_independence_bounds 0 : localization_at_prime_derivation_existence_localization p m)) (fg _) (fg _), hsup, hinf, shifted_scalar_coeff_ideal h0 ha hj]

end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.main_theorems_and_valuation_conditions
