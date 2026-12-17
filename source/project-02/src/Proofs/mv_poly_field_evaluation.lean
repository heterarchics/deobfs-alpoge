module
public import Proofs.dual_derivations_valuation
import Proofs.fast_growing_iterate_bounds
import Proofs.poly_coefficient_norms
import Proofs.degree_bound_growth_iterate

@[expose] public section

noncomputable section
namespace bounded_height_framework.height_bound_valuation_framework
open MvPolynomial bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding

namespace intermediate_field_evaluation

theorem singleton_element {τ K : Type} [CommRing K] (y : τ → K) (i : τ) :
    bounded_dependence_with_constant 1 y (y i) := by
  classical
  refine ⟨X (some i) - X none, sub_ne_zero.mpr fun h => Option.some_ne_none i (X_injective h),
    ⟨?_, ?_⟩, ?_⟩
  · exact (totalDegree_sub _ _).trans (max_le (totalDegree_X _).le (totalDegree_X _).le)
  · have hsub : (X (some i) - X none : MvPolynomial (Option τ) ℤ).support ⊆
        {Finsupp.single (some i) 1, Finsupp.single none 1} := by
      refine (support_sub _ _ _).trans ?_
      rw [support_X, support_X]
      intro m hm
      simp only [Finset.mem_union, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl <;> simp
    have hcoeff : ∀ m, ((X (some i) - X none : MvPolynomial (Option τ) ℤ).coeff m).natAbs ≤ 1 := by
      intro m
      rw [coeff_sub, coeff_X, coeff_X]
      split_ifs <;> simp
    calc ∑ m ∈ (X (some i) - X none : MvPolynomial (Option τ) ℤ).support, _
        ≤ ∑ _m ∈ (X (some i) - X none : MvPolynomial (Option τ) ℤ).support, 1 :=
          Finset.sum_le_sum fun m _ => hcoeff m
      _ ≤ 2 ^ 1 := by
          rw [Finset.sum_const, smul_eq_mul, mul_one]
          exact (Finset.card_le_card hsub).trans (Finset.card_le_two)
  · simp

theorem eval₂_mem {σ K : Type} [Field K] [CharZero K] (L : IntermediateField ℚ K)
    (v : σ → K) (frame_derivative_formula : ∀ i, v i ∈ L) (q : MvPolynomial σ ℤ) :
    eval₂Hom (Int.castRingHom K) v q ∈ L := by
  induction q using MvPolynomial.induction_on with
  | C z => simp
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp => rw [map_mul, eval₂Hom_X']; exact mul_mem hp (frame_derivative_formula i)

theorem eval_equiv_empty_sum {K : Type} [Field K] [CharZero K] {n : ℕ} (c : Empty → K) (z : Fin n → K) (y : K)
    (p : Polynomial (MvPolynomial (Empty ⊕ Fin n) ℤ)) :
    eval_poly_at_point_lift_preservation_main_theorems z y (p.map (rename (Equiv.emptySum Empty (Fin n))).toRingHom) = poly_eval_via_split_hom c z y p := by
  have h : (aeval z).toRingHom.comp (rename (Equiv.emptySum Empty (Fin n))).toRingHom = ring_hom_from_pq c z := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [ring_hom_from_pq]
    · rintro (k | i)
      · exact k.elim
      · simp [ring_hom_from_pq]
  rw [eval_poly_at_point_lift_preservation_main_theorems, Polynomial.eval₂_map, h]
  rfl

end intermediate_field_evaluation

theorem inductive_step_main_existence : intermediate_field_evaluation := by
  intro hS dual G G' hL intro_hypothesis_2 hmonic g K _ _ n z h_deformation
  classical
  have hG := hL.1
  obtain ⟨hz, hn, s, hs, w, hw, hgen⟩ := h_deformation
  have hb : IsTranscendenceBasis ℚ z := (hS K n z).1 g ⟨hz, hn, s, hs, w, hw, hgen⟩
  let c : Empty → K := fun k => k.elim
  have hbot : gen c = ⊥ := by
    change IntermediateField.adjoin ℚ (Set.range c) = ⊥
    rw [Set.range_eq_empty, IntermediateField.adjoin_empty]
  have : Algebra.IsIntegral ℚ (gen c) := by rw [hbot]; infer_instance
  have hbasis : IsTranscendenceBasis (gen c) z := (Algebra.IsIntegral.isTranscendenceBasis_iff ℚ (gen c)).1 hb
  obtain ⟨D, h_dual_result_2, h_matrix_identity_2⟩ := dual K (gen c) n z hbasis
  have hmem : ∀ x : K, x ∈ gen w := fun x => hgen ▸ IntermediateField.mem_top
  have hfg : (⊤ : IntermediateField (gen c) K).FG := by
    refine ⟨(Set.finite_range w).toFinset, ?_⟩
    rw [Set.Finite.coe_toFinset, eq_top_iff]
    intro x _
    have h1 : IntermediateField.adjoin ℚ (Set.range w) ≤
        (IntermediateField.adjoin (gen c) (Set.range w)).restrictScalars ℚ :=
      IntermediateField.adjoin_le_iff.mpr (IntermediateField.subset_adjoin (gen c) (Set.range w))
    exact h1 (hmem x)
  let X : transcendence_data_diophantine_approximation_framework_2 :=
    { K := K
      κ := gen c
      fg_condition := ⟨(Set.finite_range c).toFinset, by rw [Set.Finite.coe_toFinset]⟩
      fg := hfg
      s := n
      T := z
      basis := hbasis
      D := D
      vertical := h_dual_result_2
      dual := h_matrix_identity_2 }
  have h_intro_var_40 : Field.field_extension_data (3 * g + 1) X z c w := by
    refine ⟨hz, rfl, ?_, ?_, fun k => k.elim, fun l => height_bound_counting_lift.error_bound_with_log_factor.evaluation_divisibility_monotone (by omega) (hw l),
      fun i => height_bound_counting_lift.error_bound_with_log_factor.evaluation_divisibility_monotone (by omega) (intermediate_field_evaluation.singleton_element z i)⟩
    · change IntermediateField.adjoin ℚ (Set.range (Sum.elim c w)) = ⊤
      rw [Set.Sum.elim_range, Set.range_eq_empty, Set.empty_union]
      exact hgen
    · change Fintype.card (Fin n) + Fintype.card Empty + Fintype.card (Fin s) + n ≤ 3 * g + 1
      simp only [Fintype.card_fin, Fintype.card_empty]
      omega
  obtain ⟨ϑ, W, h_threshold_pos, h_bound_99, h_int_structure, bounded_integral_power_and_root, homogeneous_poly_deriv_at_zero, -, hrep⟩ := hmonic (3 * g + 1) X _ _ _ z c w h_intro_var_40
  have hbound : G (3 * g + 1) ≤ G' g := by
    have h1 : (g + 2) ^ 2 ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : 3 * g + 1 ≤ (g + 2) ^ 2 := by nlinarith
    exact hL.le (i := 2) (show G (3 * g + 1) ≤ G (G g) from hG.1 ((h2.trans h1).trans (hG.2 g))) (by norm_num)
  have htop : (gen fun o : Option (Fin n) => o.elim ϑ z) = ⊤ := by
    set L := gen fun o : Option (Fin n) => o.elim ϑ z
    have z_not_in_lattice : ∀ i, z i ∈ L := fun i => IntermediateField.subset_adjoin ℚ _ ⟨some i, rfl⟩
    have ht_bound_2 : ϑ ∈ L := IntermediateField.subset_adjoin ℚ _ ⟨none, rfl⟩
    have hcz : ∀ k, Sum.elim c z k ∈ L := by
      rintro (k | i)
      · exact k.elim
      · exact z_not_in_lattice i
    have aeval_theta_zero : ∀ p : Polynomial (MvPolynomial (Empty ⊕ Fin n) ℤ), poly_eval_via_split_hom c z ϑ p ∈ L := by
      intro p
      rw [poly_eval_via_split_hom, Polynomial.eval₂_eq_sum_range]
      exact sum_mem fun k _ => mul_mem (intermediate_field_evaluation.eval₂_mem L _ hcz _) (pow_mem ht_bound_2 _)
    rw [eq_top_iff]
    intro x _
    refine IntermediateField.adjoin_le_iff.mpr ?_ (hmem x)
    rintro _ ⟨l, rfl⟩
    obtain ⟨q, p, -, -, zero_character_bounded_denominator, h_approx_4⟩ := hrep (3 * g + 1) le_rfl (w l)
      (height_bound_counting_lift.error_bound_with_log_factor.evaluation_divisibility_monotone (by omega) (hw l))
    have hwl : w l = poly_eval_via_split_hom c z ϑ p / ring_hom_from_pq c z q := eq_div_of_mul_eq zero_character_bounded_denominator (by rw [mul_comm]; exact h_approx_4)
    rw [hwl]
    exact div_mem (aeval_theta_zero p) (intermediate_field_evaluation.eval₂_mem L _ hcz q)
  refine ⟨ϑ, W.map (rename (R := ℤ) (Equiv.emptySum Empty (Fin n))).toRingHom,
    ⟨h_int_structure.map _, ?_, ?_, htop⟩, ⟨?_, fun k => ?_⟩,
    height_bound_counting_lift.error_bound_with_log_factor.evaluation_divisibility_monotone hbound h_threshold_pos⟩
  · rw [intermediate_field_evaluation.eval_equiv_empty_sum c]
    exact bounded_integral_power_and_root
  · rw [Polynomial.derivative_map, intermediate_field_evaluation.eval_equiv_empty_sum c]
    exact homogeneous_poly_deriv_at_zero
  · exact (Polynomial.natDegree_map_le).trans (h_bound_99.1.trans hbound)
  · rw [Polynomial.coeff_map]
    exact height_bound_counting_lift.error_bound_with_log_factor.poly_degree_monotone_algebraic_independence_bounding hbound
      ((bounded_poly_closure_properties_holds _ (Fin n) (G (3 * g + 1)) 0 (W.coeff k) 0).2.2.2.2.2.2.2.2.2.1 (h_bound_99.2 k) _)

end bounded_height_framework.height_bound_valuation_framework
