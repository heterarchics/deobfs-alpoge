module
public import Proofs.derivation_extension_bounds
public import Proofs.derivation_log_valuation
public import Proofs.algebraic_closure_entropy
public import Proofs.fast_growing_iterate_bounds
public import Proofs.mv_polynomial_l1_norm

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.height_bound_framework_2.transcendence_height_bounds
open bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.main_implication_framework bounded_height_framework.V.main_implication_framework.field_lifting_and_implicit_function bounded_height_framework.V.derivation_logarithmic_matrix MvPolynomial polynomial_l1_norm_height
open Fintype (card)

namespace approximation_ring_operations

theorem approximation_monotone_in_degree_approximation_ring_operations {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : bounded_dependence_with_constant g y x) : bounded_dependence_with_constant g' y x := by
  obtain ⟨H, hH, hb, he⟩ := hx
  exact ⟨H, hH, integrality_degree_monotone_polynomial_homogenization_lift h hb, he⟩

variable {G : ℕ → ℕ} {E : alg_indep_data_algebraic_independence_bounding} {g : ℕ}

theorem approximation_iterate_monotone (hG : good_function_structure_probabilistic_independence_bounds G) {i j : ℕ} {x : E.K} (hx : bounded_dependence_with_constant (G^[i] g) E.y x) (hij : i ≤ j) :
    bounded_dependence_with_constant (G^[j] g) E.y x :=
  approximation_monotone_in_degree_approximation_ring_operations (hG.iterate_monotone_in_exponent_height_bounds_transfer hij le_rfl) hx

theorem sum_relation_from_log_condition (hA : size_bound_class.inverse_and_integer_relation_preservation G) {i : ℕ} {a b : E.K} (ha : bounded_dependence_with_constant (G^[i] g) E.y a)
    (hb : bounded_dependence_with_constant (G^[i] g) E.y b) : bounded_dependence_with_constant (G^[i + 1] g) E.y (a + b) := by
  rw [Function.iterate_succ_apply']
  exact (hA E _ a b ha hb).1

theorem size_mul (hA : size_bound_class.inverse_and_integer_relation_preservation G) {i : ℕ} {a b : E.K} (ha : bounded_dependence_with_constant (G^[i] g) E.y a)
    (hb : bounded_dependence_with_constant (G^[i] g) E.y b) : bounded_dependence_with_constant (G^[i + 1] g) E.y (a * b) := by
  rw [Function.iterate_succ_apply']
  exact (hA E _ a b ha hb).2.1

theorem size_neg (hA : size_bound_class.inverse_and_integer_relation_preservation G) {i : ℕ} {a : E.K} (ha : bounded_dependence_with_constant (G^[i] g) E.y a) :
    bounded_dependence_with_constant (G^[i + 1] g) E.y (-a) := by
  rw [Function.iterate_succ_apply']
  exact (hA E _ a a ha ha).2.2.1

theorem approximation_closed_under_inverse_approximation_ring_operations (hA : size_bound_class.inverse_and_integer_relation_preservation G) {i : ℕ} {a : E.K} (ha : bounded_dependence_with_constant (G^[i] g) E.y a) :
    bounded_dependence_with_constant (G^[i + 1] g) E.y a⁻¹ := by
  rw [Function.iterate_succ_apply']
  exact (hA E _ a a ha ha).2.2.2.1

theorem approximation_closed_under_subtraction (hG : good_function_structure_probabilistic_independence_bounds G) (hA : size_bound_class.inverse_and_integer_relation_preservation G) {i : ℕ} {a b : E.K} (ha : bounded_dependence_with_constant (G^[i] g) E.y a)
    (hb : bounded_dependence_with_constant (G^[i] g) E.y b) : bounded_dependence_with_constant (G^[i + 2] g) E.y (a - b) := by
  rw [sub_eq_add_neg]
  exact sum_relation_from_log_condition hA (approximation_iterate_monotone hG ha (Nat.le_succ i)) (size_neg hA hb)

theorem approximation_closed_under_division (hG : good_function_structure_probabilistic_independence_bounds G) (hA : size_bound_class.inverse_and_integer_relation_preservation G) {i : ℕ} {a b : E.K} (ha : bounded_dependence_with_constant (G^[i] g) E.y a)
    (hb : bounded_dependence_with_constant (G^[i] g) E.y b) : bounded_dependence_with_constant (G^[i + 2] g) E.y (a / b) := by
  rw [div_eq_mul_inv]
  exact size_mul hA (approximation_iterate_monotone hG ha (Nat.le_succ i)) (approximation_closed_under_inverse_approximation_ring_operations hA hb)

theorem int_pow_as_nat_pow_ratio {K : Type} [Field K] (u : K) (m : ℤ) : u ^ m = u ^ m.toNat / u ^ (-m).toNat := by
  rcases le_or_gt 0 m with hm | hm
  · have h1 : (-m).toNat = 0 := by omega
    rw [h1, pow_zero, div_one, ← zpow_natCast, Int.toNat_of_nonneg hm]
  · have h1 : m.toNat = 0 := by omega
    rw [h1, pow_zero, one_div, ← zpow_natCast, ← zpow_neg, Int.toNat_of_nonneg (by omega), neg_neg]

theorem prod_of_replicated_map {K : Type} [CommMonoid K] (R : Finset K) (e : K → ℕ) (h : K → K) :
    ((R.val.bind fun β => Multiset.replicate (e β) β).map h).prod = ∏ β ∈ R, h β ^ e β := by
  rw [Multiset.map_bind, Multiset.prod_bind, Finset.prod_eq_multiset_prod]
  congr 1
  refine Multiset.map_congr rfl fun β _ => ?_
  rw [Multiset.map_replicate, Multiset.prod_replicate]

theorem card_bind_replicate_le_card_mul_bound {K : Type} (R : Finset K) (e : K → ℕ) (B : ℕ) (he : ∀ β ∈ R, e β ≤ B) :
    Multiset.card (R.val.bind fun β => Multiset.replicate (e β) β) ≤ R.card * B := by
  rw [Multiset.card_bind]
  simp only [Function.comp_def, Multiset.card_replicate]
  rw [← Finset.sum_eq_multiset_sum]
  simpa using Finset.sum_le_card_nsmul R e B he

theorem mem_bind_replicate_imp_mem_finset {K : Type} {R : Finset K} {e : K → ℕ} {β : K}
    (h : β ∈ R.val.bind fun β => Multiset.replicate (e β) β) : β ∈ R := by
  obtain ⟨γ, hγ, hβ⟩ := Multiset.mem_bind.1 h
  rw [Multiset.eq_of_mem_replicate hβ]
  exact hγ

theorem iterate_g_product_div_bound (hG : good_function_structure_probabilistic_independence_bounds G) (h_intro_var_28 : size_bound_class.number_field_p_adic_transfer G) {i : ℕ} (hi : 3 ≤ i) (a : E.K) (w : E.K → E.K)
    (R : Finset E.K) (n : E.K → ℤ) (ha : bounded_dependence_with_constant (G^[i] g) E.y a) (h1 : bounded_dependence_with_constant (G^[i] g) E.y 1)
    (hw : ∀ β ∈ R, bounded_dependence_with_constant (G^[i] g) E.y (w β) ∧ w β ≠ 0) (hR : R.card ≤ G g)
    (hn : ∀ β ∈ R, (n β).natAbs ≤ G g) :
    bounded_dependence_with_constant (G^[i + 1] g) E.y (a * (∏ β ∈ R, w β ^ (n β).toNat) / ∏ β ∈ R, w β ^ (-n β).toNat) := by
  classical
  let W : Option E.K → E.K := fun o => o.elim a fun z => if z ∈ R then w z else 1
  have hW : ∀ l, bounded_dependence_with_constant (G^[i] g) E.y (W l) := by
    rintro (_ | z)
    · exact ha
    · by_cases hz : z ∈ R
      · simpa [W, hz] using (hw z hz).1
      · simpa [W, hz] using h1
  have h_witness_4 : R.card * G g ≤ G^[2] g := hG.entropy_subadditive (i := 1) hR le_rfl
  have H_product_rule : ∀ e : E.K → ℕ, (∀ β ∈ R, e β ≤ G g) →
      main_estimates_and_descent (G^[2] g) (∏ β ∈ R, X (some β) ^ e β : MvPolynomial (Option E.K) ℤ) := by
    intro e he
    refine integrality_degree_monotone_polynomial_homogenization_lift h_witness_4 (g_tightness_prod R _ fun β hβ => integrality_degree_monotone_polynomial_homogenization_lift ?_ (pow_height_mul (X_var (some β)) (e β)))
    simpa using he β hβ
  have hpos : ∀ β ∈ R, (n β).toNat ≤ G g := fun β hβ => by have := hn β hβ; omega
  have hneg : ∀ β ∈ R, (-n β).toNat ≤ G g := fun β hβ => by have := hn β hβ; omega
  have h3 : 1 + G^[2] g ≤ G^[i] g := by
    have h2 : 1 ≤ G^[2] g := by have := hG.sum_le_iterate_bound 2 g; omega
    exact (hG.c_plus_8_le_C h2 le_rfl).trans (hG.iterate_monotone_in_exponent_height_bounds_transfer hi le_rfl)
  have hnum : main_estimates_and_descent (G^[i] g) (X none * ∏ β ∈ R, X (some β) ^ (n β).toNat : MvPolynomial (Option E.K) ℤ) :=
    integrality_degree_monotone_polynomial_homogenization_lift h3 (product_degree_bound_homogenization_degree_bounds_2 (X_var none) (H_product_rule _ hpos))
  have hden : main_estimates_and_descent (G^[i] g) (∏ β ∈ R, X (some β) ^ (-n β).toNat : MvPolynomial (Option E.K) ℤ) :=
    integrality_degree_monotone_polynomial_homogenization_lift ((Nat.le_add_left _ 1).trans h3) (H_product_rule _ hneg)
  have h_denom_witness : ∏ β ∈ R, w β ^ (-n β).toNat ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun β hβ => pow_ne_zero _ (hw β hβ).2
  have noetherian_implies_local_constancy : ∀ (e : E.K → ℕ), aeval W (∏ β ∈ R, X (some β) ^ e β : MvPolynomial (Option E.K) ℤ) =
      ∏ β ∈ R, w β ^ e β := by
    intro e
    rw [map_prod]
    refine Finset.prod_congr rfl fun β hβ => ?_
    simp [W, hβ]
  rw [Function.iterate_succ_apply']
  refine (h_intro_var_28 E (G^[i] g) (Option E.K)).1 W _ hW ⟨_, _, hnum, hden, ?_, ?_⟩
  · rw [noetherian_implies_local_constancy]
    exact h_denom_witness
  · rw [noetherian_implies_local_constancy, map_mul, noetherian_implies_local_constancy, aeval_X]
    simp only [W, Option.elim]
    field_simp

section Valuation
variable {M : Type} [Field M] {O : ValuationSubring M} {x a₀ : M}

theorem valuation_prod_factors_decomposition (s : Multiset M)
    (box_extension_bound : ∀ a ∈ s, O.valuation (x - a₀) ≤ O.valuation (x - a)) :
    ∃ n ≤ Multiset.card s, O.valuation (s.map (x - ·)).prod =
      O.valuation (s.map (replace_element O x a₀ 1)).prod * O.valuation (x - a₀) ^ n := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨0, le_rfl, by simp⟩
  | cons a s ih =>
    obtain ⟨n, hns, hn⟩ := ih fun c hc => box_extension_bound c (Multiset.mem_cons_of_mem hc)
    simp only [Multiset.map_cons, Multiset.prod_cons, map_mul, hn, Multiset.card_cons]
    by_cases h : O.valuation (x - a₀) < O.valuation (a₀ - a)
    · refine ⟨n, hns.trans (Nat.le_succ _), ?_⟩
      rw [replace_element_eq_sub h, valuation_sub_eq_when_strict h]
      ac_rfl
    · refine ⟨n + 1, Nat.succ_le_succ hns, ?_⟩
      rw [replace_element_eq_b h, valuation_sub_eq_when_not_strict (box_extension_bound a (Multiset.mem_cons_self a s)) h, map_one,
        one_mul, pow_succ]
      ac_rfl

end Valuation

theorem eq_one_of_power_eq_power {Γ : Type*} [CommGroupWithZero Γ] {y δ : Γ} {n m B : ℕ} (hδ : δ ≠ 0)
    (hn : n ≤ B) (hm : m ≤ B) (h : y * δ ^ n = δ ^ m)
    (kernel_nonzero : ∀ k : ℕ, 0 < k → k ≤ B → δ ^ k ≠ y ∧ δ ^ k ≠ y⁻¹) : y = 1 := by
  rcases le_or_gt n m with hnm | hnm
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
    rw [pow_add, mul_comm (δ ^ n)] at h
    have hy : y = δ ^ k := mul_right_cancel₀ (pow_ne_zero n hδ) h
    rcases Nat.eq_zero_or_pos k with hk | hk
    · rw [hy, hk, pow_zero]
    · exact absurd hy.symm (kernel_nonzero k hk (by omega)).1
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hnm
    have h' : y * δ ^ (k + 1) * δ ^ m = 1 * δ ^ m := by
      rw [one_mul, mul_assoc, ← pow_add]
      convert h using 3
      omega
    have h1 : y * δ ^ (k + 1) = 1 := mul_right_cancel₀ (pow_ne_zero m hδ) h'
    exact absurd (eq_inv_of_mul_eq_one_right h1) (kernel_nonzero (k + 1) k.succ_pos (by omega)).2

theorem valuation_power_not_in_value_group (hG : good_function_structure_probabilistic_independence_bounds G) (hA : size_bound_class.inverse_and_integer_relation_preservation G) (hRoot : polynomial_root_preservation G) [IsAlgClosed E.K]
    (O : ValuationSubring E.K) (K₀ : IntermediateField ℚ E.K) [IsAlgClosed K₀] (hτ : card E.τ ≤ g)
    (h0 : bounded_dependence_with_constant (G^[1] g) E.y 0) (h1 : bounded_dependence_with_constant (G^[1] g) E.y 1) {f : E.K} (hfK : f ∈ K₀)
    (bilinear_form_sub_left : bounded_dependence_with_constant (G^[4] g) E.y f) {δ : O.ValueGroup}
    (hnone : ∀ z ∈ K₀, bounded_dependence_with_constant (G^[7] g) E.y z → O.valuation z ≠ δ) (k : ℕ) (hk : 0 < k) (h_orthogonal_4 : k ≤ G^[2] g) :
    δ ^ k ≠ O.valuation f ∧ δ ^ k ≠ (O.valuation f)⁻¹ := by
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (⟨f, hfK⟩ : K₀) hk
  have hr' : (r : E.K) ^ k = f := by simpa using congrArg (fun t : K₀ => (t : E.K)) hr
  have bilinear_form_neg_left : bounded_dependence_with_constant (G^[5] g) E.y (-f) := size_neg hA bilinear_form_sub_left
  have hrs : bounded_dependence_with_constant (G^[6] g) E.y (r : E.K) := by
    rw [Function.iterate_succ_apply']
    refine hRoot E (G^[5] g) (Polynomial.X ^ k - Polynomial.C f) r ?_ (Polynomial.X_pow_sub_C_ne_zero hk f) ?_ ?_ ?_
    · exact hτ.trans (hG.iterate_upper_bound_transitivity_iterate_growth_and_height_nonneg 5 g)
    · rw [Polynomial.natDegree_X_pow_sub_C]
      exact h_orthogonal_4.trans (hG.iterate_monotone_in_exponent_height_bounds_transfer (by norm_num) le_rfl)
    · intro j
      rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C]
      split_ifs with hjk hj0 hj0
      · omega
      · simpa using approximation_iterate_monotone hG h1 (by norm_num : 1 ≤ 5)
      · simpa using bilinear_form_neg_left
      · simpa using approximation_iterate_monotone hG h0 (by norm_num : 1 ≤ 5)
    · simp [hr']
  constructor
  · intro heq
    refine hnone r r.2 (approximation_iterate_monotone hG hrs (by norm_num)) ?_
    refine (pow_left_inj₀ zero_le zero_le hk.ne').1 ?_
    rw [← map_pow, hr', heq]
  · intro heq
    refine hnone (r : E.K)⁻¹ (inv_mem r.2) (approximation_closed_under_inverse_approximation_ring_operations hA hrs) ?_
    refine (pow_left_inj₀ zero_le zero_le hk.ne').1 ?_
    rw [← map_pow, inv_pow, hr', map_inv₀, heq]

end approximation_ring_operations

open approximation_ring_operations

theorem lift_preserves_property_main_approximation_derivation_extension : lift_preserves_property_f_approximation_derivation_extension := by
  intro dual G G' hL intro_hypothesis_2 main_result_height_bound_roth_theorem_6 hRoot factor E _ O g γ _ c hc pred_trace strict D hD
  classical
  obtain ⟨hA, h_intro_var_28, -⟩ := intro_hypothesis_2
  have hG : good_function_structure_probabilistic_independence_bounds G := hL.1
  let K₀ : IntermediateField ℚ E.K := algebraic_closure_restrict (gen (c ∘ some))
  have : IsAlgClosed K₀ := algebraic_closure_is_alg_closed_derivation_valuation_extension _
  have hτ : card E.τ ≤ g := hc.1
  have hxs : bounded_dependence_with_constant g E.y (c none) := hc.2.2 none
  have h0 : bounded_dependence_with_constant (G^[1] g) E.y 0 := by
    simpa using (hA E g (c none) (c none) hxs hxs).2.2.2.2.2 0 (by simp)
  have h1 : bounded_dependence_with_constant (G^[1] g) E.y 1 := by
    simpa using (hA E g (c none) (c none) hxs hxs).2.2.2.2.2 1 (by simpa using Nat.one_le_two_pow)
  have hxK : c none ∉ K₀ := fun h => pred_trace (mem_algebraic_closure_iff_is_algebraic_derivation_valuation_extension.1 h)
  obtain ⟨valuation_data_structure_valuation_geometric_conditions, h_disc_ne_zero, valuation_result⟩ := transcendental_derivation_exists dual K₀ fun h => hxK (alg_closed_algebraic_implies_in_field K₀ h)
  have hxa : ∀ a ∈ K₀, c none - a ≠ 0 := fun a ha h => hxK (sub_eq_zero.1 h ▸ ha)
  have hfin : {z | z ∈ K₀ ∧ bounded_dependence_with_constant (G^[1] g) E.y z}.Finite :=
    (main_result_height_bound_roth_theorem_6 E (G g) (hτ.trans (hG.iterate_upper_bound_transitivity_iterate_growth_and_height_nonneg 1 g))).1.subset fun z hz => hz.2
  obtain ⟨a₀, ⟨h_a0_prop, h_sub_2⟩, ha₀⟩ :=
    Set.exists_min_image _ (fun z => O.valuation (c none - z)) hfin ⟨0, zero_mem _, h0⟩
  have h_delta_v_le : O.valuation (c none - a₀) ≠ 0 := (Valuation.ne_zero_iff _).2 (hxa a₀ h_a0_prop)
  obtain ⟨b, h_derivative_bound_4, hbs, corollary_Q, h_val_cond⟩ : ∃ b ∈ K₀, bounded_dependence_with_constant (G^[7] g) E.y b ∧ b ≠ 0 ∧
      (O.valuation b = O.valuation (c none - a₀) ∨
        (b = 1 ∧ ∀ z ∈ K₀, bounded_dependence_with_constant (G^[7] g) E.y z → O.valuation z ≠ O.valuation (c none - a₀))) := by
    by_cases hex : ∃ z ∈ K₀, bounded_dependence_with_constant (G^[7] g) E.y z ∧ O.valuation z = O.valuation (c none - a₀)
    · obtain ⟨z, z_in_closed_ball, hzs, evaluation_degree_bound_weighted_homogeneity_evaluation_integral⟩ := hex
      refine ⟨z, z_in_closed_ball, hzs, fun h => h_delta_v_le ?_, Or.inl evaluation_degree_bound_weighted_homogeneity_evaluation_integral⟩
      rw [← evaluation_degree_bound_weighted_homogeneity_evaluation_integral, h, map_zero]
    · push Not at hex
      exact ⟨1, one_mem _, approximation_iterate_monotone hG h1 (by norm_num), one_ne_zero, Or.inr ⟨rfl, hex⟩⟩
  obtain ⟨D', h_derivation_ext, h_d_le_iterate⟩ : ∃ D' : Derivation ℚ E.K E.K, (∀ z ∈ K₀, D' z = D z) ∧
      D' (c none) = D a₀ + (c none - a₀) * (D b / b) :=
    ⟨D + (D a₀ + (c none - a₀) * (D b / b) - D (c none)) • valuation_data_structure_valuation_geometric_conditions, fun z hz => by simp [h_disc_ne_zero z hz],
      by simp [valuation_result]⟩
  rw [← h_derivation_ext a₀ h_a0_prop, ← h_derivation_ext b h_derivative_bound_4] at h_d_le_iterate
  have d_le_iterate_bound_2 : ∀ z ∈ K₀, bounded_dependence_with_constant (G^[9] g) E.y z → valuation_condition_on_derivation O strict D' z := by
    intro z hz hzs
    unfold valuation_condition_on_derivation
    rw [h_derivation_ext z hz]
    exact hD z (mem_algebraic_closure_iff_is_algebraic_derivation_valuation_extension.1 hz) (approximation_monotone_in_degree_approximation_ring_operations (hL.le le_rfl (by norm_num)) hzs)
  refine ⟨D', fun z hz => h_derivation_ext z (le_algebraic_closure _ hz), fun f hf bilinear_form_sub_left => ?_⟩
  by_cases rational_in_zmultiples_implies_zero : f = 0
  · subst rational_in_zmultiples_implies_zero
    simp [valuation_condition_on_derivation]
  obtain ⟨a, R, n, hfac, factorization_bound, map_4, haK, hRK⟩ := factor E g γ c f hc hf rational_in_zmultiples_implies_zero bilinear_form_sub_left
  have h_mem_algebraic_closure : a ∈ K₀ := mem_algebraic_closure_iff_is_algebraic_derivation_valuation_extension.2 haK
  have beta_in_algebraic_closure : ∀ β ∈ R, β ∈ K₀ := fun β hβ => mem_algebraic_closure_iff_is_algebraic_derivation_valuation_extension.2 (hRK β hβ).1
  have hn : ∀ β ∈ R, (n β).natAbs ≤ G g := fun β hβ => (hRK β hβ).2
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact rational_in_zmultiples_implies_zero (by rw [hfac, zero_mul])
  have bounded_dep : ∀ β ∈ R, bounded_dependence_with_constant (G^[3] g) E.y (a₀ - β) := fun β hβ => approximation_closed_under_subtraction hG hA h_sub_2 (factorization_bound.2 β hβ)
  let P : Multiset E.K := R.val.bind fun β => Multiset.replicate (n β).toNat β
  let Q : Multiset E.K := R.val.bind fun β => Multiset.replicate (-n β).toNat β
  have hPR : ∀ β ∈ P + Q, β ∈ R := fun β hβ => (Multiset.mem_add.1 hβ).elim mem_bind_replicate_imp_mem_finset mem_bind_replicate_imp_mem_finset
  have H_product_rule : ∀ h : E.K → E.K, a * (P.map h).prod / (Q.map h).prod =
      a * (∏ β ∈ R, h β ^ (n β).toNat) / ∏ β ∈ R, h β ^ (-n β).toNat := fun h => by
    rw [prod_of_replicated_map, prod_of_replicated_map]
  have card_bound_10 : Multiset.card P ≤ G^[2] g :=
    (card_bind_replicate_le_card_mul_bound R _ (G g) fun β hβ => by have := hn β hβ; omega).trans (hG.entropy_subadditive (i := 1) factorization_bound.1 le_rfl)
  have h_card_bound_10 : Multiset.card Q ≤ G^[2] g :=
    (card_bind_replicate_le_card_mul_bound R _ (G g) fun β hβ => by have := hn β hβ; omega).trans (hG.entropy_subadditive (i := 1) factorization_bound.1 le_rfl)
  have hf' : f = a * (P.map (c none - ·)).prod / (Q.map (c none - ·)).prod := by
    rw [H_product_rule, hfac, mul_div_assoc, ← Finset.prod_div_distrib]
    congr 1
    exact Finset.prod_congr rfl fun β _ => int_pow_as_nat_pow_ratio _ _
  have box_extension_bound : ∀ β ∈ P + Q, O.valuation (c none - a₀) ≤ O.valuation (c none - β) := fun β hβ =>
    ha₀ β ⟨beta_in_algebraic_closure β (hPR β hβ), factorization_bound.2 β (hPR β hβ)⟩
  have h_remaining_assumption : ∀ β ∈ P, O.valuation (c none - a₀) ≤ O.valuation (c none - β) :=
    fun β hβ => box_extension_bound β (Multiset.mem_add.2 (Or.inl hβ))
  have n_lt_q : ∀ β ∈ Q, O.valuation (c none - a₀) ≤ O.valuation (c none - β) :=
    fun β hβ => box_extension_bound β (Multiset.mem_add.2 (Or.inr hβ))
  have h_replace_in_k : ∀ β ∈ R, replace_element O (c none) a₀ b β ∈ K₀ := by
    intro β hβ
    unfold replace_element
    split_ifs
    · exact sub_mem h_a0_prop (beta_in_algebraic_closure β hβ)
    · exact h_derivative_bound_4
  have h_ratio_mem : a * (P.map (replace_element O (c none) a₀ b)).prod / (Q.map (replace_element O (c none) a₀ b)).prod ∈
      K₀ := by
    rw [H_product_rule]
    exact div_mem (mul_mem h_mem_algebraic_closure (prod_mem fun β hβ => pow_mem (h_replace_in_k β hβ) _))
      (prod_mem fun β hβ => pow_mem (h_replace_in_k β hβ) _)
  have h_span_eq : bounded_dependence_with_constant (G^[8] g) E.y
      (a * (P.map (replace_element O (c none) a₀ b)).prod / (Q.map (replace_element O (c none) a₀ b)).prod) := by
    rw [H_product_rule]
    refine iterate_g_product_div_bound hG h_intro_var_28 (i := 7) (by norm_num) a _ R n (approximation_iterate_monotone (i := 1) hG map_4 (by norm_num))
      (approximation_iterate_monotone hG h1 (by norm_num)) (fun β hβ => ⟨?_, replace_element_ne_zero corollary_Q β⟩) factorization_bound.1 hn
    unfold replace_element
    split_ifs
    · exact approximation_iterate_monotone hG (bounded_dep β hβ) (by norm_num)
    · exact hbs
  rw [hf']
  refine derivation_prod_ratio_transfer strict D' corollary_Q ha0 h_d_le_iterate (fun β hβ => hxa β (beta_in_algebraic_closure β (hPR β hβ))) box_extension_bound
    (fun β hβ => d_le_iterate_bound_2 _ (div_mem (sub_mem h_a0_prop (beta_in_algebraic_closure β (hPR β hβ))) h_derivative_bound_4)
      (approximation_closed_under_division hG hA (approximation_iterate_monotone hG (bounded_dep β (hPR β hβ)) (by norm_num)) hbs)) ?_ ?_
    (d_le_iterate_bound_2 _ h_ratio_mem (approximation_iterate_monotone hG h_span_eq (by norm_num)))
  · intro β hβ heq
    rcases h_val_cond with hvb | ⟨rfl, hnone⟩
    · rw [map_div₀, heq, hvb, div_self h_delta_v_le]
    · exact absurd heq (hnone _ (sub_mem h_a0_prop (beta_in_algebraic_closure β (hPR β hβ)))
        (approximation_iterate_monotone hG (bounded_dep β (hPR β hβ)) (by norm_num)))
  · rcases h_val_cond with hvb | ⟨rfl, hnone⟩
    · have boolean_component_weight : O.valuation (a * (P.map (c none - ·)).prod / (Q.map (c none - ·)).prod) =
          O.valuation (a * (P.map (replace_element O (c none) a₀ b)).prod /
            (Q.map (replace_element O (c none) a₀ b)).prod) := by
        rw [map_div₀, map_mul, map_div₀, map_mul, valuation_prod_eq_under_replace hvb _ h_remaining_assumption, valuation_prod_eq_under_replace hvb _ n_lt_q]
      exact fun h => boolean_component_weight ▸ h
    · intro hv1
      obtain ⟨m₁, hm₁, hn₁⟩ := valuation_prod_factors_decomposition P h_remaining_assumption
      obtain ⟨m₂, hm₂, hn₂⟩ := valuation_prod_factors_decomposition Q n_lt_q
      have subgroup_le : O.valuation (Q.map (replace_element O (c none) a₀ 1)).prod ≠ 0 := by
        refine (Valuation.ne_zero_iff _).2 fun h => ?_
        obtain ⟨β, -, k_nonneg⟩ := Multiset.mem_map.1 (Multiset.prod_eq_zero_iff.1 h)
        exact replace_element_ne_zero one_ne_zero β k_nonneg
      have h_matroid_closure : bounded_dependence_with_constant (G^[4] g) E.y
          (a * (P.map (replace_element O (c none) a₀ 1)).prod / (Q.map (replace_element O (c none) a₀ 1)).prod) := by
        rw [H_product_rule]
        refine iterate_g_product_div_bound hG h_intro_var_28 (i := 3) le_rfl a _ R n (approximation_iterate_monotone (i := 1) hG map_4 (by norm_num))
          (approximation_iterate_monotone hG h1 (by norm_num)) (fun β hβ => ⟨?_, replace_element_ne_zero one_ne_zero β⟩) factorization_bound.1 hn
        unfold replace_element
        split_ifs
        · exact bounded_dep β hβ
        · exact approximation_iterate_monotone hG h1 (by norm_num)
      refine eq_one_of_power_eq_power (B := G^[2] g) h_delta_v_le (hm₁.trans card_bound_10) (hm₂.trans h_card_bound_10) ?_
        fun k hk h_orthogonal_4 => valuation_power_not_in_value_group hG hA hRoot O K₀ hτ h0 h1 h_ratio_mem h_matroid_closure hnone k hk h_orthogonal_4
      rw [map_div₀, map_mul, hn₁, hn₂, div_eq_one_iff_eq (mul_ne_zero subgroup_le (pow_ne_zero _ h_delta_v_le))] at hv1
      rw [map_div₀, map_mul, div_mul_eq_mul_div, div_eq_iff subgroup_le, mul_assoc, hv1, mul_comm]

end bounded_height_framework.V.height_bound_framework_2.transcendence_height_bounds
