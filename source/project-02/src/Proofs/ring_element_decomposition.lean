import Proofs.linear_independence_aeval

noncomputable section

open Set Filter Polynomial
open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.discriminant_fiber_algebra
open integral_covering_and_lifting

abbrev main_arithmetic_geometry_results (g : ℕ) (G : Finset ℕ) : Type := {j : Fin (2 * g) // j.1 ∉ G}

variable {R : Type} [CommRing R] {g k : ℕ} {C : step_function_structure_matrix_step_filtration_foundations R g} {φ : R⸨X⸩}

theorem card_of_finite_set_eq_g (hC : C.good_hypotheses) : Fintype.card (main_arithmetic_geometry_results g C.cardinality_delta_norm_bounds) = g := by
  have : (Finset.univ.filter fun j : Fin (2 * g) => j.1 ∈ C.cardinality_delta_norm_bounds).card = C.cardinality_delta_norm_bounds.card :=
    Finset.card_bij (fun j _ => j.1) (fun _ hj => (Finset.mem_filter.1 hj).2) (fun _ _ _ _ => Fin.ext)
      fun i hi => ⟨⟨i, (hC.range i hi).2⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩, rfl⟩
  rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_subtype, this, hC.card]
  omega

theorem config_element_in_ring (C : step_function_structure_matrix_step_filtration_foundations R g) (j : ℕ) : C.f j ∈ C.ring := by
  exact Algebra.subset_adjoin ⟨j, rfl⟩

theorem f_k_weierstrass (hL : conjecture_bundle_reduced_basis_valuation) (hC : C.good_hypotheses) {j : ℕ} (hj : 2 * g ≤ j) : leading_term_at_k j (C.f j) := by
  have hj' : j ∉ C.cardinality_delta_norm_bounds := fun h => by have := (hC.range j h).2; omega
  refine ⟨(hC.valuation_subring_span_decomposition j hj' j hj').trans (ite_eq_left rfl), fun n hn => (hL g R C hC).2.2.1 j n hn (by omega)⟩

theorem decomposition_of_ring_element (hL : conjecture_bundle_reduced_basis_valuation) (hC : C.good_hypotheses) (hk : 0 < k) (hφ : φ ∈ C.ring) (hm : leading_term_at_k k φ)
    {y : R⸨X⸩} (hy : y ∈ C.ring) : ∃ (r : main_arithmetic_geometry_results g C.cardinality_delta_norm_bounds → R) (q : Fin k → R[X]),
      y = ∑ j, r j • C.f j.1 + ∑ a, aeval φ (q a) * C.f (2 * g + a) := by
  obtain ⟨m, hm'⟩ : ∃ m : ℕ, pole_bound_property ((2 * g + m : ℕ) - 1) y :=
    let ⟨m, h⟩ := valuation_exists_nat y
    ⟨m + 1, h.mono (by omega)⟩
  induction m generalizing y with
  | zero =>
    refine ⟨fun j => y.coeff (-(j.1 : ℤ)), 0, ?_⟩
    have h := (hL g R C hC).2.1 y hy (2 * g) (hm'.mono (by omega))
    rw [Finset.sum_range_succ, hm' _ (by omega), zero_smul, add_zero, Finset.sum_range,
      ← Fintype.sum_subtype_add_sum_subtype (fun j : Fin (2 * g) => j.1 ∈ C.cardinality_delta_norm_bounds),
      Finset.sum_eq_zero (fun j _ => by rw [hC.zero _ j.2, smul_zero]), zero_add] at h
    simpa using h
  | succ m ih =>
    let a₀ : Fin k := ⟨m % k, Nat.mod_lt m hk⟩
    have hz : leading_term_at_k (2 * g + m) (φ ^ (m / k) * C.f (2 * g + a₀)) := by
      have := (hm.pow (m / k)).mul (f_k_weierstrass hL hC (Nat.le_add_right (2 * g) a₀))
      rwa [add_left_comm, Nat.div_add_mod'] at this
    have hz' : φ ^ (m / k) * C.f (2 * g + a₀) ∈ C.ring := mul_mem (pow_mem hφ _) (config_element_in_ring C _)
    obtain ⟨r, q, h⟩ := ih (sub_mem hy (scalar_closure_of_R _ hz')) (hz.has_finite_support_reduce (hm'.mono (by omega)))
    refine ⟨r, q + Pi.single a₀ (monomial (m / k) (y.coeff (-(2 * g + m : ℕ)))), ?_⟩
    simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
    rw [← add_assoc, ← h, Fintype.sum_eq_single a₀ fun a ha => by rw [Pi.single_eq_of_ne ha, map_zero, zero_mul],
      Pi.single_eq_same, aeval_monomial, mul_assoc, algebra_map_mul_hahn_series_eq_smul, sub_add_cancel]

theorem decomposition_is_unique (hL : conjecture_bundle_reduced_basis_valuation) (hC : C.good_hypotheses) (hm : leading_term_at_k k φ) {r : main_arithmetic_geometry_results g C.cardinality_delta_norm_bounds → R}
    {q : Fin k → R[X]} (h : ∑ j, r j • C.f j.1 + ∑ a, aeval φ (q a) * C.f (2 * g + a) = 0) : r = 0 ∧ q = 0 := by
  have ideal_restriction_norm_bound : pole_bound_property ((2 * g : ℕ) - 1) (∑ j, r j • C.f j.1) := pole_bound_property.growth_bound_finset_sum fun j _ => pole_bound_property.smul _ fun n hn =>
    (hL g R C hC).2.2.1 _ n (by have := j.1.2; omega) (by omega)
  have hq : q = 0 := by
    ext a e
    refine (shifted_independence fun a => f_k_weierstrass hL hC (Nat.le_add_right _ _)).coeff_zero_below_vanishing_bound
      (m := (2 * g : ℕ) - 1) hm ?_ (by omega)
    rw [eq_neg_of_add_eq_zero_right h, ← zero_sub]
    exact pole_bound_property.zero_2.sub_2 ideal_restriction_norm_bound
  refine ⟨funext fun i => ?_, hq⟩
  have := congrArg (·.coeff (-(i.1 : ℤ))) h
  simp only [hq, Pi.zero_apply, map_zero, zero_mul, Finset.sum_const_zero, add_zero, HahnSeries.coeff_sum,
    HahnSeries.coeff_smul, HahnSeries.coeff_zero] at this
  rwa [Fintype.sum_eq_single i fun j hj => ?_, hC.valuation_subring_span_decomposition _ i.2 _ i.2, ite_eq_left rfl, smul_eq_mul, mul_one] at this
  rw [hC.valuation_subring_span_decomposition _ j.2 _ i.2, ite_eq_right fun e => hj (Subtype.ext (Fin.ext e)).symm, smul_zero]

end bounded_height_framework.height_bound_conjectures_2.discriminant_fiber_algebra
