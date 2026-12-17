module
public import Proofs.growth_function_iterates
import Proofs.valuation_monomial_integrality
import Proofs.degree_monotonicity_conditions
import Proofs.valuation_subring_lift

@[expose] public section

noncomputable section
namespace bounded_height_framework.transcendence_degree_height_bounds
open diophantine_approximation_height_bounds NumberField MvPolynomial bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.height_bound_framework_2 bounded_height_framework.distance_completeness bounded_height_framework.height_bound_valuation_framework Real
open bounded_height_framework.height_bound_counting_lift.error_bound_with_log_factor (property_monotone_degree_transcendence_basis_existence_3_3 field_val_agrees_with_phi valuation_val_mul)

namespace trivial_unit_group_transfer

variable {a : ℕ} {G : ℕ → ℕ}

theorem valuation_subring_existence_from_place_bound {s : ℕ} {N : ℕ+} {E : ℝ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)} {F : Type} [Field F]
    [NumberField F] {z : pointed_stalk_hom P.K F} (hz : good_point_structure_transcendence_degree_height_bounds s N E P T z) (w : FinitePlace F)
    (hw : theory_with_continuous_lub.bound (.inr w) N = 1) : ∃ O : ValuationSubring P.K, (∀ q : ℚ, (q : P.K) ∈ O) ∧
      ∀ x, bounded_dependence_with_constant s (P.x ∘ T) x → (w (z.val x) ≤ 1 → x ∈ O) ∧ (w (z.val x) < 1 → O.valuation x < 1) := by
  let A : Set P.K := {x | bounded_dependence_with_constant s (P.x ∘ T) x ∧ w (z.val x) ≤ 1}
  let B : Set P.K := {x | bounded_dependence_with_constant s (P.x ∘ T) x ∧ w (z.val x) < 1}
  have key : ¬ ∀ O : ValuationSubring P.K, rationals_and_elements_in_valuation_subring O (fun x : A => (x : P.K)) → ∃ b ∈ B, 1 ≤ O.valuation b := by
    intro h
    obtain ⟨b, hb, hb1⟩ := hz.transfer A B (fun x hx => hx.elim (fun h => h.1) (fun h => h.1)) h (.inr w)
      (fun x hx => hx.2)
    rw [hw, one_mul] at hb1
    exact absurd hb.2 (not_lt.mpr hb1)
  push_neg at key
  obtain ⟨O, mult_to_add_valuation, psi_maps_into_b⟩ := key
  exact ⟨O, mult_to_add_valuation.1, fun x hx => ⟨fun h => mult_to_add_valuation.2 ⟨x, hx, h⟩, fun h => psi_maps_into_b x ⟨hx, h⟩⟩⟩

theorem valuation_subring_membership_iff_place_bound (hG : admissible_growth a G) {s h : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)} (hT : pair_transcendence_condition a P T)
    {F : Type} [Field F] [NumberField F] {z : pointed_stalk_hom P.K F} (hz : exponent_bound_membership s (P.x ∘ T) z) (w : FinitePlace F)
    {O : ValuationSubring P.K}
    (hO : ∀ x, bounded_dependence_with_constant s (P.x ∘ T) x → (w (z.val x) ≤ 1 → x ∈ O) ∧ (w (z.val x) < 1 → O.valuation x < 1))
    (hs : G h ≤ s) {x : P.K} (hx : bounded_dependence_with_constant h (P.x ∘ T) x) :
    (x ∈ O ↔ w (z.val x) ≤ 1) ∧ (O.valuation x < 1 ↔ w (z.val x) < 1) := by
  have h_maps_to_set : h ≤ G h := by have := hG.c_plus_8_le_C h; omega
  have hxs : bounded_dependence_with_constant s (P.x ∘ T) x := property_monotone_degree_transcendence_basis_existence_3_3 (h_maps_to_set.trans hs) hx
  have hxi : bounded_dependence_with_constant s (P.x ∘ T) x⁻¹ :=
    property_monotone_degree_transcendence_basis_existence_3_3 hs (hG.height_closed_under_ring_ops ⟨P.K, Fin P.n, P.x ∘ T, hT.1.1⟩ h x x hx hx).2.2.2.1
  have hxA : x ∈ z.A := hz x hxs
  have inv_x_in_z_a : x⁻¹ ∈ z.A := hz _ hxi
  have hinv : x ≠ 0 → w (z.val x⁻¹) = (w (z.val x))⁻¹ := by
    intro h0
    have h1 : z.val x * z.val x⁻¹ = 1 := by rw [← valuation_val_mul z hxA inv_x_in_z_a, mul_inv_cancel₀ h0, valuation_basic_properties.valuation_one_is_one_height_bound_algebraic_independence]
    rw [eq_inv_of_mul_eq_one_right h1, map_inv₀]
  have h_z_nonzero : w (z.val 0) = 0 := by rw [valuation_basic_properties.valuation_zero_is_zero_height_bound_algebraic_independence, map_zero]
  refine ⟨⟨fun h_x_ne_zero => ?_, (hO x hxs).1⟩, ⟨fun boolean_component_weight => ?_, (hO x hxs).2⟩⟩
  · by_contra hgt
    push_neg at hgt
    have h0 : x ≠ 0 := by
      rintro rfl
      rw [h_z_nonzero] at hgt
      exact absurd hgt (by norm_num)
    have hlt : w (z.val x⁻¹) < 1 := by
      rw [hinv h0]
      exact inv_lt_one_of_one_lt₀ hgt
    exact valuation_basic_properties.valuation_unit_contradiction O h0 ((O.valuation_le_one_iff x).mpr h_x_ne_zero) ((hO _ hxi).2 hlt)
  · by_contra independent_on_Z
    push_neg at independent_on_Z
    have h0 : x ≠ 0 := by
      rintro rfl
      rw [h_z_nonzero] at independent_on_Z
      exact absurd independent_on_Z (by norm_num)
    have hle : w (z.val x⁻¹) ≤ 1 := by
      rw [hinv h0]
      exact inv_le_one_of_one_le₀ independent_on_Z
    exact valuation_basic_properties.valuation_unit_contradiction O (inv_ne_zero h0) ((O.valuation_le_one_iff _).mpr ((hO _ hxi).1 hle))
      (by rwa [inv_inv])

theorem valuation_subring_unit_iff_place_unit (hG : admissible_growth a G) {s h : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)} (hT : pair_transcendence_condition a P T)
    {F : Type} [Field F] [NumberField F] {z : pointed_stalk_hom P.K F} (hz : exponent_bound_membership s (P.x ∘ T) z) (w : FinitePlace F)
    {O : ValuationSubring P.K}
    (hO : ∀ x, bounded_dependence_with_constant s (P.x ∘ T) x → (w (z.val x) ≤ 1 → x ∈ O) ∧ (w (z.val x) < 1 → O.valuation x < 1))
    (hs : G h ≤ s) {x : P.K} (hx : bounded_dependence_with_constant h (P.x ∘ T) x) : O.valuation x = 1 ↔ w (z.val x) = 1 := by
  obtain ⟨hm, hl⟩ := valuation_subring_membership_iff_place_bound hG hT hz w hO hs hx
  constructor
  · intro h1
    exact le_antisymm (hm.mp ((O.valuation_le_one_iff x).mp h1.le)) (not_lt.mp fun h => (hl.mpr h).ne h1)
  · intro h1
    exact le_antisymm ((O.valuation_le_one_iff x).mpr (hm.mpr h1.le)) (not_lt.mp fun h => (hl.mp h).ne h1)

theorem descent_or_growth_of_valuation (hG : admissible_growth a G) (h_subset_closure : inductive_step_valuation a G) {s k : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)}
    (hT : pair_transcendence_condition a P T) {e r : ℕ} {t : Fin r → P.K} {b : P.K} (hreg : good_configuration_height_bound_valuation_framework k P T e t b)
    {F : Type} [Field F] [NumberField F] {z : pointed_stalk_hom P.K F} (hz : exponent_bound_membership s (P.x ∘ T) z) (w : FinitePlace F)
    {O : ValuationSubring P.K} (rationals_in_subring : ∀ q : ℚ, (q : P.K) ∈ O)
    (hO : ∀ x, bounded_dependence_with_constant s (P.x ∘ T) x → (w (z.val x) ≤ 1 → x ∈ O) ∧ (w (z.val x) < 1 → O.valuation x < 1))
    (hs : G^[8] k ≤ s) (ht : ∀ j, w (z.val (t j)) ≤ 1) {v : Fin P.n → P.K} (boolean_component_weight : matrix_submodule_retraction k P T v)
    (hv1 : ∀ l, w (z.val (v l)) = 1) :
    1 ≤ w (z.val b) * w (z.val (P.determinant_ratio v)) ^ e ∨ ∃ v', matrix_submodule_retraction (G k) P T v' ∧
      (∀ l, w (z.val (v' l)) = 1) ∧
        exp (theory_with_continuous_lub.local_height_weight (.inr w)) * w (z.val (P.determinant_ratio v)) ≤ w (z.val (P.determinant_ratio v')) := by
  have bound_monotone_exponent : ∀ i, i ≤ 8 → G^[i] k ≤ s := fun i hi => (hG.iterate_monotone_field_jacobian_criterion_main hi le_rfl).trans hs
  have h_approx_cond_2 : ∀ i, i ≤ 7 → G (G^[i] k) ≤ s := fun i hi => by
    rw [← Function.iterate_succ_apply' G i k]
    exact bound_monotone_exponent (i + 1) (by omega)
  have hA : ∀ i, i ≤ 8 → ∀ x, bounded_dependence_with_constant (G^[i] k) (P.x ∘ T) x → x ∈ z.A :=
    fun i hi x hx => hz x (property_monotone_degree_transcendence_basis_existence_3_3 (bound_monotone_exponent i hi) hx)
  have hiff : ∀ i, i ≤ 7 → ∀ x, bounded_dependence_with_constant (G^[i] k) (P.x ∘ T) x →
      (x ∈ O ↔ w (z.val x) ≤ 1) ∧ (O.valuation x < 1 ↔ w (z.val x) < 1) :=
    fun i hi x hx => valuation_subring_membership_iff_place_bound hG hT hz w hO (h_approx_cond_2 i hi) hx
  have hunit : ∀ i, i ≤ 7 → ∀ x, bounded_dependence_with_constant (G^[i] k) (P.x ∘ T) x → (O.valuation x = 1 ↔ w (z.val x) = 1) :=
    fun i hi x hx => valuation_subring_unit_iff_place_unit hG hT hz w hO (h_approx_cond_2 i hi) hx
  have hD : height_bound_implication_chain.pair_orthogonality_condition P T := hreg.2.1
  have hb : bounded_dependence_with_constant k (P.x ∘ T) b := hreg.2.2.2.2.2.1
  have ht' : ∀ j, bounded_dependence_with_constant k (P.x ∘ T) (t j) := hreg.2.2.2.2.1
  have h_nonvanish_2 : rationals_and_elements_in_valuation_subring O t := ⟨rationals_in_subring, fun j => ((hiff 0 (by norm_num) _ (ht' j)).1).mpr (ht j)⟩
  have h_val_psi_iff : ∀ l, O.valuation (v l) = 1 := fun l => (hunit 0 (by norm_num) _ (boolean_component_weight.1 l)).mpr (hv1 l)
  have left_kernel_of_one_minus_eps : bounded_dependence_with_constant (G^[4] k) (P.x ∘ T) (P.determinant_ratio v) := hG.pair_iterate_four_bound hT hD boolean_component_weight.1
  rcases h_subset_closure k P T e r t b O v hT hreg h_nonvanish_2 boolean_component_weight h_val_psi_iff with h_det_norm_lower_bound | ⟨v', hv', h_valuations_separate, hlt⟩
  · left
    have hc : bounded_dependence_with_constant (G^[5] k) (P.x ∘ T) (b * P.determinant_ratio v ^ e) := by
      have hw' : ∀ l, bounded_dependence_with_constant (G^[4] k) (P.x ∘ T) (![b, P.determinant_ratio v] l) := by
        intro l
        fin_cases l
        · exact property_monotone_degree_transcendence_basis_existence_3_3 (hG.iterate_growth_lower_bound_field_lifting_and_implicit_function 4 k) hb
        · exact left_kernel_of_one_minus_eps
      have h_nat_degree_bound_2 : (X 0 * X 1 ^ e : MvPolynomial (Fin 2) ℤ) =
          monomial (Finsupp.single 0 1 + Finsupp.single 1 e) 1 := by
        rw [X_pow_eq_monomial, X, monomial_mul, one_mul]
      have hq : aeval ![b, P.determinant_ratio v] (1 : MvPolynomial (Fin 2) ℤ) * (b * P.determinant_ratio v ^ e) =
          aeval ![b, P.determinant_ratio v] (X 0 * X 1 ^ e : MvPolynomial (Fin 2) ℤ) := by
        simp
      have hcard : Fintype.card (Fin 2) ≤ (a + 2) ^ 2 := by
        rw [Fintype.card_fin]
        exact le_trans (by norm_num) (Nat.pow_le_pow_left (show 2 ≤ a + 2 by omega) 2)
      rw [Function.iterate_succ_apply']
      refine (hG.field P.K P.n (P.x ∘ T) hT.1 hT.2.1).quot _ (Fin 2) _ _ hcard hw'
        ⟨X 0 * X 1 ^ e, 1, valuation_monomial_integrality.monomial_is_integral_resultant_integrality_valuation _ h_nat_degree_bound_2 ?_,
          valuation_monomial_integrality.monomial_is_integral_resultant_integrality_valuation 0 (by rw [← C_1, C_apply]) (by simp), by simp, hq⟩
      refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_X, totalDegree_X_pow]
      have := hG.iterate_g_sum_bound 4 k
      have := hreg.2.2.2.1
      omega
    have h1 : 1 ≤ w (z.val (b * P.determinant_ratio v ^ e)) :=
      not_lt.mp fun h_j_bound_2 => not_lt.mpr h_det_norm_lower_bound (((hiff 5 (by norm_num) _ hc).2).mpr h_j_bound_2)
    have bound_le_t := hA 0 (by norm_num) b hb
    have comap_eq_p := hA 4 (by norm_num) _ left_kernel_of_one_minus_eps
    rwa [valuation_val_mul z bound_le_t (z.A.pow_mem comap_eq_p e), valuation_monomial_integrality.valuation_preserves_power z comap_eq_p, map_mul, map_pow] at h1
  · right
    have hJ' : bounded_dependence_with_constant (G^[5] k) (P.x ∘ T) (P.determinant_ratio v') := by
      rw [Function.iterate_succ_apply]
      exact hG.pair_iterate_four_bound hT hD hv'.1
    have h_j_ne_zero : P.determinant_ratio v' ≠ 0 := hv'.2
    have am := hG.height_closed_under_ring_ops ⟨P.K, Fin P.n, P.x ∘ T, hT.1.1⟩
    set q := P.determinant_ratio v / P.determinant_ratio v' with hq
    have h_bounded_dependence_7 : bounded_dependence_with_constant (G^[7] k) (P.x ∘ T) q := by
      have hinv : bounded_dependence_with_constant (G^[6] k) (P.x ∘ T) (P.determinant_ratio v')⁻¹ := by
        rw [Function.iterate_succ_apply']
        exact (am _ _ _ hJ' hJ').2.2.2.1
      have lattice_approx_bound : bounded_dependence_with_constant (G^[6] k) (P.x ∘ T) (P.determinant_ratio v) :=
        property_monotone_degree_transcendence_basis_existence_3_3 (hG.iterate_monotone_field_jacobian_criterion_main (by norm_num) le_rfl) left_kernel_of_one_minus_eps
      rw [hq, div_eq_mul_inv, Function.iterate_succ_apply']
      exact (am _ _ _ lattice_approx_bound hinv).2.1
    have h_val_pos : O.valuation q < 1 := by
      by_contra independent_on_Z
      push_neg at independent_on_Z
      have h2 : O.valuation (P.determinant_ratio v') ≤ O.valuation q * O.valuation (P.determinant_ratio v') :=
        le_mul_of_one_le_left' independent_on_Z
      rw [← map_mul, hq, div_mul_cancel₀ _ h_j_ne_zero] at h2
      exact not_lt.mpr h2 hlt
    have hwq : w (z.val q) < 1 := ((hiff 7 le_rfl _ h_bounded_dependence_7).2).mp h_val_pos
    have complex_sign_to_zmod2 : z.val (P.determinant_ratio v) = z.val q * z.val (P.determinant_ratio v') := by
      rw [← valuation_val_mul z (hA 7 (by norm_num) _ h_bounded_dependence_7) (hA 5 (by norm_num) _ hJ'), hq, div_mul_cancel₀ _ h_j_ne_zero]
    refine ⟨v', hv', fun l => (hunit 1 (by norm_num) _ (hv'.1 l)).mp (h_valuations_separate l), ?_⟩
    have hN := valuation_monomial_integrality.finite_place_norm_bound_valuation_monomial_integrality w hwq
    have hpos : (0 : ℝ) < (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) := by
      have := NumberField.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal
      exact_mod_cast Nat.zero_lt_one.trans this
    rw [show theory_with_continuous_lub.local_height_weight (Sum.inr w : theory_with_continuous_lub F) = Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) from rfl,
      Real.exp_log hpos, complex_sign_to_zmod2, map_mul, ← mul_assoc]
    exact mul_le_of_le_one_left (apply_nonneg w _) hN

end trivial_unit_group_transfer

open trivial_unit_group_transfer in
theorem trivial_unit_group_transfer_instance : transcendence_degree_height_bounds.trivial_unit_group_transfer := by
  intro a G G' hS h_subset_closure g L s N E P T e r t b u hT hreg hu hs F _ _ z w hz hw ht hu1
  have hG := hS.1
  obtain ⟨O, rationals_in_subring, hO⟩ := valuation_subring_existence_from_place_bound hz w hw
  have key : ∀ j ≤ L, ∃ u', matrix_submodule_retraction (G^[j] g) P T u' ∧ (∀ l, w (z.val (u' l)) = 1) ∧
      (1 ≤ w (z.val b) * w (z.val (P.determinant_ratio u')) ^ e ∨
        exp (j * theory_with_continuous_lub.local_height_weight (.inr w)) * w (z.val (P.determinant_ratio u)) ≤ w (z.val (P.determinant_ratio u'))) := by
    intro j
    induction j with
    | zero => intro _; exact ⟨u, hu, hu1, Or.inr (by simp)⟩
    | succ j ih =>
      intro hj
      obtain ⟨v, boolean_component_weight, hv1, neg_low_s⟩ := ih (by omega)
      have hmono : G^[j] g ≤ G^[j + 1] g := hG.iterate_monotone_field_jacobian_criterion_main (by omega) le_rfl
      rcases neg_low_s with hstop | size_bound_3
      · exact ⟨v, bounded_height_framework.height_bound_valuation_framework.trivial_unit_group_transfer.condition_monotone_in_degree_degree_monotonicity_conditions hmono boolean_component_weight, hv1, Or.inl hstop⟩
      · have h_eval_split_2 : G (G^[j] g) = G^[j + 1] g := (Function.iterate_succ_apply' G j g).symm
        have z_sub_x_ne_zero : G^[8] (G^[j] g) ≤ s := by
          rw [← Function.iterate_add_apply]
          exact (hS.iterate_monotone_in_exponent_height_bounds_transfer (by omega : 8 + j ≤ 99 * L) g).trans hs
        rcases descent_or_growth_of_valuation hG h_subset_closure hT (bounded_height_framework.height_bound_valuation_framework.trivial_unit_group_transfer.condition_monotone_in_degree_variant (hG.iterate_growth_lower_bound_field_lifting_and_implicit_function j g) hreg) hz.lifted_polynomial
          w rationals_in_subring hO z_sub_x_ne_zero ht boolean_component_weight hv1 with hstop | ⟨v', hv', h_valuations_separate, h_stop_condition⟩
        · exact ⟨v, bounded_height_framework.height_bound_valuation_framework.trivial_unit_group_transfer.condition_monotone_in_degree_degree_monotonicity_conditions hmono boolean_component_weight, hv1, Or.inl hstop⟩
        · refine ⟨v', h_eval_split_2 ▸ hv', h_valuations_separate, Or.inr ?_⟩
          calc exp (((j + 1 : ℕ) : ℝ) * theory_with_continuous_lub.local_height_weight (.inr w)) * w (z.val (P.determinant_ratio u))
              = exp (theory_with_continuous_lub.local_height_weight (.inr w)) *
                  (exp ((j : ℝ) * theory_with_continuous_lub.local_height_weight (.inr w)) * w (z.val (P.determinant_ratio u))) := by
                rw [← mul_assoc, ← Real.exp_add]
                congr 2
                push_cast
                ring
            _ ≤ exp (theory_with_continuous_lub.local_height_weight (.inr w)) * w (z.val (P.determinant_ratio v)) :=
                mul_le_mul_of_nonneg_left size_bound_3 (exp_pos _).le
            _ ≤ w (z.val (P.determinant_ratio v')) := h_stop_condition
  obtain ⟨u', hu', h_lt_bound, neg_low_s⟩ := key L le_rfl
  exact ⟨u', bounded_height_framework.height_bound_valuation_framework.trivial_unit_group_transfer.condition_monotone_in_degree_degree_monotonicity_conditions ((hS.iterate_monotone_in_exponent_height_bounds_transfer (by omega : L ≤ 99 * L) g).trans hs) hu',
    h_lt_bound, neg_low_s⟩

end bounded_height_framework.transcendence_degree_height_bounds
