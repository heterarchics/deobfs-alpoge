module
public import Proofs.uniform_zero_set_degree_bound
import Proofs.transcendental_place_bound_2
import Proofs.encard_union_transcendental
import Proofs.valuation_transcendental_approximation
import Proofs.incomparable_valuations
import Proofs.valuation_incomparability
import Proofs.field_extension_trdeg
import Proofs.resultant_degree_bounds_3
import Proofs.smooth_point_valuation
import Proofs.kahler_differential_bound
import Proofs.bivariate_taylor_divisibility

@[expose] public section

noncomputable section
namespace bounded_height_framework.valuation_transcendence_main.constructible_set_conclusion_bundle
open Module Polynomial valuation_height_bounds_4.heights_valuations_kahler

namespace uniform_bounded_zero_set_bound

variable {k K : Type} [Field k] [Field K] [Algebra k K]

private theorem transcendental_place_bound_intermediate : transcendental_place_bound :=
  field_extension_transcendental_bound_implication field_extension_property_implication_valuation_transcendence_main_3 (implies_transcendental_bound_holds (main_theorem_14 module_inst_valuation_transcendence_main_2 incomparability_of_valuation_rings_result))

theorem inverse_of_nonunit_in_valuation_ring {O : ValuationSubring K} {x : K} (hx : x ∉ O) :
    x⁻¹ ∈ O ∧ O.valuation x⁻¹ < 1 := by
  have h1 : 1 < O.valuation x := lt_of_not_ge fun h => hx ((O.valuation_le_one_iff x).1 h)
  refine ⟨(O.mem_or_inv_mem x).resolve_left hx, ?_⟩
  rw [map_inv₀]
  exact inv_lt_one_of_one_lt₀ h1

theorem valuation_mul_approx_close {O : ValuationSubring K} (hO : O ∈ upper_range_set k K) {x x' : K} {c c' : k}
    (hx : x ∈ O) (hxc : O.valuation (x - algebraMap k K c) < 1)
    (h_continuous_3 : O.valuation (x' - algebraMap k K c') < 1) :
    O.valuation (x * x' - algebraMap k K (c * c')) < 1 := by
  have e : x * x' - algebraMap k K (c * c') =
      x * (x' - algebraMap k K c') + algebraMap k K c' * (x - algebraMap k K c) := by
    rw [map_mul]; ring
  rw [e]
  refine Valuation.map_add_lt _ ?_ ?_
  · rw [map_mul, mul_comm]; exact mul_lt_one_of_lt_of_le h_continuous_3 (O.valuation_le_one ⟨x, hx⟩)
  · rw [map_mul, mul_comm]; exact mul_lt_one_of_lt_of_le hxc (O.valuation_le_one ⟨_, hO.1 c'⟩)

theorem valuation_polynomial_eval_approx {O : ValuationSubring K} (hO : O ∈ upper_range_set k K) {t y : K} (ht : t ∈ O)
    (hy : y ∈ O) {a b : k} (hypotheses_imply_all_satisfying : O.valuation (t - algebraMap k K a) < 1)
    (hyb : O.valuation (y - algebraMap k K b) < 1) (G : k[X][X]) :
    G.eval₂ (aeval t : k[X] →ₐ[k] K).toRingHom y ∈ O ∧
      O.valuation (G.eval₂ (aeval t : k[X] →ₐ[k] K).toRingHom y - algebraMap k K (G.evalEval a b)) < 1 := by
  induction G using Polynomial.induction_on with
  | C q =>
    simp only [eval₂_C, evalEval_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    exact ⟨valuation_linear_independence_2.aeval_in_valuation_subring_valuation_linear_independence_2 hO.1 ht q,
      valuation_linear_independence_2.aeval_approximation_in_valuation hO.1 ht hypotheses_imply_all_satisfying q⟩
  | add p q hp hq =>
    refine ⟨by rw [eval₂_add]; exact O.add_mem _ _ hp.1 hq.1, ?_⟩
    have e : (p + q).eval₂ (aeval t : k[X] →ₐ[k] K).toRingHom y - algebraMap k K ((p + q).evalEval a b) =
        (p.eval₂ (aeval t : k[X] →ₐ[k] K).toRingHom y - algebraMap k K (p.evalEval a b)) +
          (q.eval₂ (aeval t : k[X] →ₐ[k] K).toRingHom y - algebraMap k K (q.evalEval a b)) := by
      rw [eval₂_add, evalEval_add, map_add]; ring
    rw [e]
    exact Valuation.map_add_lt _ hp.2 hq.2
  | monomial m q hq =>
    have e₁ : (C q * X ^ (m + 1) : k[X][X]) = C q * X ^ m * X := by rw [pow_succ, mul_assoc]
    rw [e₁, eval₂_mul, eval₂_X, evalEval_mul, evalEval_X]
    exact ⟨O.mul_mem _ _ hq.1 hy, valuation_mul_approx_close hO hq.1 hq.2 hyb⟩

theorem valuation_zero_implies_eval_zero {O : ValuationSubring K} (hO : O ∈ upper_range_set k K) {G : k[X][X]} {t y : K}
    (bounded_integral_power_and_root : G.eval₂ (aeval t : k[X] →ₐ[k] K).toRingHom y = 0) (ht : t ∈ O) (hy : y ∈ O) {a b : k}
    (hypotheses_imply_all_satisfying : O.valuation (t - algebraMap k K a) < 1) (hyb : O.valuation (y - algebraMap k K b) < 1) :
    G.evalEval a b = 0 := by
  by_contra h
  have h' := (valuation_polynomial_eval_approx hO ht hy hypotheses_imply_all_satisfying hyb G).2
  rw [bounded_integral_power_and_root, zero_sub, Valuation.map_neg, valuation_linear_independence_2.valuation_of_nonzero_is_one hO.1 h] at h'
  exact lt_irrefl _ h'

theorem valuation_leading_coeff_vanishes {O : ValuationSubring K} (hO : O ∈ upper_range_set k K) {G : k[X][X]} {t y : K}
    (bounded_integral_power_and_root : G.eval₂ (aeval t : k[X] →ₐ[k] K).toRingHom y = 0) (ht : t ∈ O) (hy : y ∉ O) {a : k}
    (hypotheses_imply_all_satisfying : O.valuation (t - algebraMap k K a) < 1) : G.leadingCoeff.eval a = 0 := by
  set f := (aeval t : k[X] →ₐ[k] K).toRingHom
  set d := G.natDegree
  obtain ⟨h_xj_in_o, hz⟩ := inverse_of_nonunit_in_valuation_ring hy
  have hy0 : y ≠ 0 := fun h => hy (h ▸ O.zero_mem)
  have hsum : ∑ i ∈ Finset.range (d + 1), f (G.coeff i) * y⁻¹ ^ (d - i) = 0 := by
    have h0 : y⁻¹ ^ d * G.eval₂ f y = 0 := by rw [bounded_integral_power_and_root, mul_zero]
    rw [eval₂_eq_sum_range, Finset.mul_sum] at h0
    rw [← h0]
    refine Finset.sum_congr rfl fun i hi => ?_
    have fiber_product_construction : i ≤ d := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    have e : y⁻¹ ^ d = y⁻¹ ^ (d - i) * y⁻¹ ^ i := by rw [← pow_add, Nat.sub_add_cancel fiber_product_construction]
    calc f (G.coeff i) * y⁻¹ ^ (d - i) = f (G.coeff i) * y⁻¹ ^ (d - i) * (y⁻¹ * y) ^ i := by
          rw [inv_mul_cancel₀ hy0, one_pow, mul_one]
      _ = y⁻¹ ^ d * (f (G.coeff i) * y ^ i) := by rw [e, mul_pow]; ring
  rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one] at hsum
  have ideal_restriction_norm_bound : O.valuation (∑ i ∈ Finset.range d, f (G.coeff i) * y⁻¹ ^ (d - i)) < 1 := by
    refine Finset.sum_induction _ (fun x => O.valuation x < 1) (fun _ _ => Valuation.map_add_lt _)
      (by rw [Valuation.map_zero]; exact zero_lt_one) fun i hi => ?_
    rw [Valuation.map_mul, Valuation.map_pow, mul_comm]
    exact mul_lt_one_of_lt_of_le (pow_lt_one₀ zero_le hz (Nat.sub_ne_zero_of_lt (Finset.mem_range.1 hi)))
      (O.valuation_le_one ⟨_, valuation_linear_independence_2.aeval_in_valuation_subring_valuation_linear_independence_2 hO.1 ht (G.coeff i)⟩)
  have hlead : O.valuation (aeval t G.leadingCoeff) < 1 := by
    have e : aeval t G.leadingCoeff = -∑ i ∈ Finset.range d, f (G.coeff i) * y⁻¹ ^ (d - i) :=
      eq_neg_of_add_eq_zero_right hsum
    rw [e, Valuation.map_neg]
    exact ideal_restriction_norm_bound
  by_contra h
  have h₂ := valuation_linear_independence_2.aeval_approximation_in_valuation hO.1 ht hypotheses_imply_all_satisfying G.leadingCoeff
  have e : algebraMap k K (G.leadingCoeff.eval a) =
      aeval t G.leadingCoeff - (aeval t G.leadingCoeff - algebraMap k K (G.leadingCoeff.eval a)) := by ring
  have h₃ : O.valuation (algebraMap k K (G.leadingCoeff.eval a)) < 1 := by
    rw [e]; exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hlead h₂)
  rw [valuation_linear_independence_2.valuation_of_nonzero_is_one hO.1 h] at h₃
  exact lt_irrefl _ h₃

theorem encard_bound_valuation_ring {G : k[X][X]} {t y : K} {n : ℕ} (hC : transcendental_extension_with_trivial_residues_heights_valuations_kahler k K) (hM : valuation_height_bounds_4.heights_valuations_kahler.entropy_axioms_full G t y)
    (hD : bounded_bivariate_polynomial G n) :
    (upper_range_set k K).encard ≤ n + n * ((Prod.fst '' {p : k × k | G.evalEval p.1 p.2 = 0}).encard + n) := by
  classical
  set S := Prod.fst '' {p : k × k | G.evalEval p.1 p.2 = 0}
  set R := {a : k | G.leadingCoeff.eval a = 0}
  have total_coeff_degree : finrank (IntermediateField.adjoin k {t}) K ≤ n := hM.natDegree_eq ▸ hD.1
  have h_min_spec : G ≠ 0 := fun h => by simp [h] at hM; exact absurd hM.natDegree_pos (lt_irrefl 0)
  have hR : R.encard ≤ n := by
    have hlc : G.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 h_min_spec
    have e : R = ↑G.leadingCoeff.roots.toFinset := by
      ext a; simp [R, mem_roots hlc]
    rw [e, Set.encard_coe_eq_coe_finsetCard]
    exact_mod_cast (Multiset.toFinset_card_le _).trans ((card_roots' _).trans (hD.2 _))
  have pred_trace : Transcendental k t⁻¹ := fun h => hM.transcendental (by simpa using h.inv)
  have hadj : IntermediateField.adjoin k {t⁻¹} = IntermediateField.adjoin k {t} := by
    apply le_antisymm
    · exact IntermediateField.adjoin_simple_le_iff.2 (inv_mem (IntermediateField.mem_adjoin_simple_self k t))
    · refine IntermediateField.adjoin_simple_le_iff.2 ?_
      simpa using inv_mem (IntermediateField.mem_adjoin_simple_self k t⁻¹)
  have hA := transcendental_place_bound_intermediate k K hC t⁻¹ pred_trace {0}
  have hB := transcendental_place_bound_intermediate k K hC t hM.transcendental (S ∪ R)
  rw [hadj] at hA
  calc (upper_range_set k K).encard
      ≤ ({O ∈ upper_range_set k K | ∃ a ∈ ({0} : Set k), t⁻¹ ∈ O ∧ O.valuation (t⁻¹ - algebraMap k K a) < 1} ∪
          {O ∈ upper_range_set k K | ∃ a ∈ S ∪ R, t ∈ O ∧ O.valuation (t - algebraMap k K a) < 1}).encard := by
        refine Set.encard_le_encard fun O hO => ?_
        by_cases ht : t ∈ O
        · right
          obtain ⟨a, ha⟩ := hO.2 t ht
          refine ⟨hO, a, ?_, ht, ha⟩
          by_cases hy : y ∈ O
          · obtain ⟨b, hb⟩ := hO.2 y hy
            exact Or.inl ⟨(a, b), valuation_zero_implies_eval_zero hO hM.root ht hy ha hb, rfl⟩
          · exact Or.inr (valuation_leading_coeff_vanishes hO hM.root ht hy ha)
        · left
          obtain ⟨h₁, h₂⟩ := inverse_of_nonunit_in_valuation_ring ht
          exact ⟨hO, 0, rfl, h₁, by rwa [map_zero, sub_zero]⟩
    _ ≤ _ := Set.encard_union_le _ _
    _ ≤ finrank (IntermediateField.adjoin k {t}) K * ({0} : Set k).encard +
          finrank (IntermediateField.adjoin k {t}) K * (S ∪ R).encard := add_le_add hA hB
    _ ≤ n * 1 + n * (S.encard + n) := by
        rw [Set.encard_singleton]
        have h_deriv_degree_le : (finrank (IntermediateField.adjoin k {t}) K : ℕ∞) ≤ n := by exact_mod_cast total_coeff_degree
        gcongr
        exact (Set.encard_union_le _ _).trans (add_le_add le_rfl hR)
    _ = _ := by rw [mul_one]

end uniform_bounded_zero_set_bound

private theorem uniform_bounded_zero_set_bound_composite (hγ : kahler_differential_main) (hS : bivariate_polynomial_divisibility) : uniform_bounded_zero_set_bound := by
  intro n
  obtain ⟨γ, w_embedding⟩ := hγ n
  refine ⟨n * n + n + n ^ 2 * (2 * n - 1) + γ, fun k K _ _ _ _ G t y hC hM hD => ⟨?_, fun hP => ?_, ?_⟩⟩
  · refine (uniform_bounded_zero_set_bound.encard_bound_valuation_ring hC hM hD).trans ?_
    set e := (Prod.fst '' {p : k × k | G.evalEval p.1 p.2 = 0}).encard
    have h₁ : ((n * n + n : ℕ) : ℕ∞) ≤ ((n * n + n + n ^ 2 * (2 * n - 1) + γ : ℕ) : ℕ∞) :=
      Nat.cast_le.2 (le_add_right (le_add_right le_rfl))
    have h₂ : (n : ℕ∞) ≤ ((n * n + n + n ^ 2 * (2 * n - 1) + γ : ℕ) : ℕ∞) :=
      Nat.cast_le.2 (le_add_right (le_add_right (Nat.le_add_left n (n * n))))
    calc (n : ℕ∞) + n * (e + n) = n * e + ((n * n + n : ℕ) : ℕ∞) := by push_cast; ring
      _ ≤ ((n * n + n + n ^ 2 * (2 * n - 1) + γ : ℕ) : ℕ∞) * e +
          ((n * n + n + n ^ 2 * (2 * n - 1) + γ : ℕ) : ℕ∞) := by gcongr
      _ = _ := by ring
  · calc {p : k × k | G.evalEval p.1 p.2 = 0}.encard
        ≤ ({p : k × k | G.evalEval p.1 p.2 = 0 ∧ (derivative G).evalEval p.1 p.2 ≠ 0} ∪
            {p : k × k | G.evalEval p.1 p.2 = 0 ∧ (derivative G).evalEval p.1 p.2 = 0}).encard := by
          refine Set.encard_le_encard fun p hp => ?_
          by_cases h : (derivative G).evalEval p.1 p.2 = 0
          · exact Or.inr ⟨hp, h⟩
          · exact Or.inl ⟨hp, h⟩
      _ ≤ _ := Set.encard_union_le _ _
      _ ≤ (upper_range_set k K).encard + ((n ^ 2 * (2 * n - 1) : ℕ) : ℕ∞) :=
          add_le_add (main_conjecture_chain_two_height_bound_conjecture_chain_3.smooth_point_count_bound hS hC hM hP)
            (by push_cast; exact namespace_valuation_transcendence_main k K G t y n hM hD hP)
      _ ≤ _ := add_le_add le_rfl (Nat.cast_le.2 (le_add_right (Nat.le_add_left _ _)))
  · exact (w_embedding k K G t y hC hM hD).trans (Nat.le_add_left _ _)

theorem uniform_bounded_zero_set_bound_main : uniform_bounded_zero_set_bound :=
  uniform_bounded_zero_set_bound_composite main_theorem_assembly_valuation_transcendence_main bivariate_taylor_expansion_instance

end bounded_height_framework.valuation_transcendence_main.constructible_set_conclusion_bundle
