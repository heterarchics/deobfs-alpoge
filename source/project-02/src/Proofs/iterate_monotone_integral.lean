module
public import Proofs.iterated_growth_bound
public import Proofs.integral_adjoin_derivation

@[expose] public section

noncomputable section
namespace bounded_height_framework.derivation_valuation_main
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.height_bound_framework_2.transcendence_height_bounds

private theorem grow_gt_id {G : ℕ → ℕ} (h : good_function_structure_probabilistic_independence_bounds G) (b : ℕ) : b < G b :=
  lt_of_lt_of_le (Nat.lt_of_lt_of_le (by omega : b < b + 2) (Nat.le_self_pow (by omega) _)) (h.2 b)

private theorem iterate_monotone_derivation_valuation_main {G : ℕ → ℕ} (h : good_function_structure_probabilistic_independence_bounds G) {i j : ℕ} (hij : i ≤ j) (b : ℕ) :
    G^[i] b ≤ G^[j] b :=
  h.1.monotone_iterate_of_le_map (grow_gt_id h b).le hij

private theorem evaluation_divisibility_monotone {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : bounded_dependence_with_constant g y x) : bounded_dependence_with_constant g' y x := by
  obtain ⟨H, hH, ⟨hd, hc⟩, hx⟩ := hx
  exact ⟨H, hH, ⟨hd.trans h, hc.trans (Nat.pow_le_pow_right two_pos h)⟩, hx⟩

private theorem divisibility_at_zero_divisibility_degree_wronskian_bound {τ K : Type} [CommRing K] (y : τ → K) {g : ℕ} (hg : 1 ≤ g) :
    bounded_dependence_with_constant g y (0 : K) := by
  classical
  refine ⟨X none, X_ne_zero _, ⟨by rw [totalDegree_X]; exact hg, ?_⟩, by simp⟩
  rw [support_X, Finset.sum_singleton, coeff_X]
  simpa using Nat.one_le_two_pow

private theorem integral_preserved_under_subalgebra_containment_intermediate_field_integral_subalgebra {K : Type} [Field K] [CharZero K] {R R' : Subalgebra ℚ K}
    (h : R ≤ R') {x : K} (hx : IsIntegral R x) : IsIntegral R' x :=
  hx.map_of_comp_eq (Subalgebra.inclusion h).toRingHom (RingHom.id K) (by ext; rfl)

private theorem subalgebra_elem_is_integral {K : Type} [Field K] [CharZero K] {R : Subalgebra ℚ K} {x : K}
    (hx : x ∈ R) : IsIntegral R x :=
  isIntegral_algebraMap (x := (⟨x, hx⟩ : R))

section Deriv
variable {K : Type} [Field K] [CharZero K] (D : Derivation ℚ K K)

private theorem log_derivative_product_rule_transcendence_degree_height_bounds {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    D (x * y) / (x * y) = D x / x + D y / y := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

private theorem log_derivative_power_rule {x : K} (hx : x ≠ 0) (n : ℤ) : D (x ^ n) / x ^ n = n * (D x / x) := by
  rw [Derivation.leibniz_zpow, zsmul_eq_mul, smul_eq_mul, zpow_sub_one₀ hx]
  field_simp

private theorem log_derivative_neg_derivation_valuation_main (x : K) : D (-x) / -x = D x / x := by
  rw [map_neg, neg_div_neg_eq]

private theorem derivative_quotient_rule_transcendence_degree_height_bounds {x y : K} (hy : y ≠ 0) : D (x / y) = x / y * (D x / x - D y / y) := by
  by_cases hx : x = 0
  · simp [hx]
  rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp

private theorem log_derivative_inverse {x : K} (hx : x ≠ 0) : D x⁻¹ = -x⁻¹ * (D x / x) := by
  rw [Derivation.leibniz_inv, smul_eq_mul]
  field_simp

end Deriv

theorem lift_preserves_transcendental_extension_main : prop_implies_of_relation := by
  classical
  intro G G' hL f_is_additive main_result_height_bound_roth_theorem_6 factor E _ O g γ ι _ c ξ R hQ weighted_monomial_function pred_trace hR
  obtain ⟨height_closed_under_ring_ops, -⟩ := f_is_additive
  have cone_satisfaction := hL.1
  have hG : ∀ i ≤ 99, G^[i] g ≤ G' g := fun i hi => (iterate_monotone_derivation_valuation_main cone_satisfaction hi g).trans (hL.2 g)
  have hsub : ∀ {a b : E.K} {k : ℕ}, bounded_dependence_with_constant k E.y a → bounded_dependence_with_constant k E.y b →
      bounded_dependence_with_constant (G (G k)) E.y (a - b) := fun {a b k} ha hb => by
    rw [sub_eq_add_neg]
    exact (height_closed_under_ring_ops E (G k) a (-b) (evaluation_divisibility_monotone (grow_gt_id cone_satisfaction k).le ha)
      (height_closed_under_ring_ops E k b b hb hb).2.2.1).1
  set B : Set E.K := {b | bounded_dependence_with_constant (G g) E.y b ∧ IsAlgebraic (gen (c ∘ some)) b}
  have h_b_finite : B.Finite :=
    (main_result_height_bound_roth_theorem_6 E (G g) (weighted_monomial_function.1.trans (grow_gt_id cone_satisfaction g).le)).1.subset fun b hb => hb.1
  have log_nonneg_bound : (0 : E.K) ∈ B :=
    ⟨divisibility_at_zero_divisibility_degree_wronskian_bound _ (Nat.one_le_of_lt (grow_gt_id cone_satisfaction g)), isAlgebraic_zero⟩
  obtain ⟨α, card_le_g_pow, h_alpha_prop⟩ :=
    Set.exists_min_image B (fun b => O.valuation (c none - b)) h_b_finite ⟨0, log_nonneg_bound⟩
  have kernel_nonzero : ∀ b, IsAlgebraic (gen (c ∘ some)) b → c none - b ≠ 0 := fun b hb h =>
    pred_trace (by rw [sub_eq_zero.mp h]; exact hb)
  have hz : c none - α ≠ 0 := kernel_nonzero α card_le_g_pow.2
  set r : E.K → E.K := fun b =>
    if (b - α) / (c none - α) ∈ O then (b - α) / (c none - α) else (c none - α) / (b - α) with h_def_4
  have h_inv_two_real_le_one : ∀ b, r b ∈ O := fun b => by
    simp only [h_def_4]
    split_ifs with h
    · exact h
    · simpa [inv_div] using (O.mem_or_inv_mem ((b - α) / (c none - α))).resolve_left h
  have hunit : ∀ b ∈ B, 1 - r b ≠ 0 ∧ (1 - r b)⁻¹ ∈ O ∧ (c none - b = (c none - α) * (1 - r b) ∨
      (b - α ≠ 0 ∧ c none - b = -(b - α) * (1 - r b))) := by
    intro b hb
    have corollary_Q := kernel_nonzero b hb.2
    simp only [h_def_4]
    split_ifs with h
    · have e : 1 - (b - α) / (c none - α) = (c none - b) / (c none - α) := by
        field_simp
        ring
      rw [e]
      refine ⟨div_ne_zero corollary_Q hz, ?_, Or.inl (mul_div_cancel₀ _ hz).symm⟩
      rw [inv_div, ← O.valuation_le_one_iff, map_div₀]
      exact div_le_one_of_le₀ (h_alpha_prop b hb) zero_le
    · have hde : b - α ≠ 0 := fun h0 => h (by rw [h0, zero_div]; exact O.zero_mem)
      have hw : (c none - α) / (b - α) ∈ O := by
        simpa [inv_div] using (O.mem_or_inv_mem ((b - α) / (c none - α))).resolve_left h
      have hlt : O.valuation ((c none - α) / (b - α)) < 1 := by
        refine lt_of_le_of_ne ((O.valuation_le_one_iff _).2 hw) fun h1 => h ?_
        rw [← O.valuation_le_one_iff, ← inv_div, map_inv₀, h1, inv_one]
      have frame_derivative_formula := Valuation.map_one_sub_of_lt _ hlt
      refine ⟨fun h0 => by rw [h0, map_zero] at frame_derivative_formula; exact zero_ne_one frame_derivative_formula, ?_, Or.inr ⟨hde, ?_⟩⟩
      · rw [← O.valuation_le_one_iff, map_inv₀, frame_derivative_formula, inv_one]
      · field_simp
        ring
  set S : Set E.K :=
    ({s | s ∈ gen c ∧ bounded_dependence_with_constant g E.y s ∧ s ∈ O} ∪ r '' B) ∪ (fun b => (1 - r b)⁻¹) '' B
  have h_finite_9 : S.Finite :=
    (((main_result_height_bound_roth_theorem_6 E g weighted_monomial_function.1).1.subset fun s hs => hs.2.1).union (h_b_finite.image _)).union (h_b_finite.image _)
  have comap_witness : ∀ s ∈ S, s ∈ O := by
    rintro s ((⟨-, -, hs⟩ | ⟨b, -, rfl⟩) | ⟨b, hb, rfl⟩)
    · exact hs
    · exact h_inv_two_real_le_one b
    · exact (hunit b hb).2.1
  obtain ⟨h_witness_107, h_o_exists, -, h_nm⟩ := hR
  refine ⟨α, R ⊔ Algebra.adjoin ℚ S, card_le_g_pow.2,
    evaluation_divisibility_monotone (hG 3 (by norm_num))
      (hsub (evaluation_divisibility_monotone (grow_gt_id cone_satisfaction g).le (weighted_monomial_function.2.2 none)) card_le_g_pow.1),
    h_witness_107.sup (Subalgebra.fg_def.2 ⟨S, h_finite_9, rfl⟩), ?_, ?_, ?_⟩
  · let O' : Subalgebra ℚ E.K :=
      { O.toSubring with algebraMap_mem' := fun q => by simpa using hQ q }
    have hle : R ⊔ Algebra.adjoin ℚ S ≤ O' := sup_le (fun x hx => h_o_exists x hx) (Algebra.adjoin_le comap_witness)
    exact fun x hx => hle hx
  · exact fun s hs log_height_upper_bound_height_bounds_and_monotonicity h_remainder_11 => (le_sup_right : Algebra.adjoin ℚ S ≤ R ⊔ Algebra.adjoin ℚ S)
      (Algebra.subset_adjoin (Or.inl (Or.inl ⟨hs, log_height_upper_bound_height_bounds_and_monotonicity, h_remainder_11⟩)))
  intro D hD
  set R' := R ⊔ Algebra.adjoin ℚ S
  obtain ⟨zeta_first_n_coords, hqz⟩ := hD none
  obtain ⟨obtain_pair_3, second_component_4⟩ := h_nm D fun j => hD (some j)
  have hle : R ≤ R' := le_sup_left
  have hSR : ∀ s ∈ S, s ∈ R' := fun s hs =>
    (le_sup_right : Algebra.adjoin ℚ S ≤ R') (Algebra.subset_adjoin hs)
  have h_val_le_one : ∀ q : ℚ, IsIntegral R' (q : E.K) := fun q =>
    subalgebra_elem_is_integral (by rw [← eq_ratCast (algebraMap ℚ E.K) q]; exact R'.algebraMap_mem q)
  have transcendence_degree_inequalities : IsIntegral R' (D (c none - α) / (c none - α)) := by
    simp only [Option.elim] at hqz
    rw [hqz, Rat.smul_def, mul_div_cancel_right₀ _ hz]
    exact h_val_le_one zeta_first_n_coords
  have derivation_multiplication_rule : ∀ b ∈ B, IsIntegral R' (D (b - α) / (b - α)) := fun b hb =>
    integral_preserved_under_subalgebra_containment_intermediate_field_integral_subalgebra hle (second_component_4 (b - α) (hb.2.isIntegral.sub card_le_g_pow.2.isIntegral).isAlgebraic
      (evaluation_divisibility_monotone (hG 3 (by norm_num)) (hsub hb.1 card_le_g_pow.1)))
  have norm_quotient_ge_one : ∀ b ∈ B, IsIntegral R' (D (r b)) := by
    intro b hb
    have hrR : r b ∈ R' := hSR _ (Or.inl (Or.inr ⟨b, hb, rfl⟩))
    have e : D (r b) = r b * (D (b - α) / (b - α) - D (c none - α) / (c none - α)) ∨
        D (r b) = r b * (D (c none - α) / (c none - α) - D (b - α) / (b - α)) := by
      simp only [h_def_4]
      split_ifs with h
      · exact Or.inl (derivative_quotient_rule_transcendence_degree_height_bounds D hz)
      · exact Or.inr (derivative_quotient_rule_transcendence_degree_height_bounds D fun h0 => h (by rw [h0, zero_div]; exact O.zero_mem))
    rcases e with e | e <;> rw [e]
    · exact (subalgebra_elem_is_integral hrR).mul ((derivation_multiplication_rule b hb).sub transcendence_degree_inequalities)
    · exact (subalgebra_elem_is_integral hrR).mul (transcendence_degree_inequalities.sub (derivation_multiplication_rule b hb))
  have theta_operator_algebra : ∀ b ∈ B, IsIntegral R' (D (1 - r b) / (1 - r b)) := by
    intro b hb
    rw [map_sub, Derivation.map_one_eq_zero, zero_sub, div_eq_mul_inv]
    exact (norm_quotient_ge_one b hb).neg.mul (subalgebra_elem_is_integral (hSR _ (Or.inr ⟨b, hb, rfl⟩)))
  have tree_truncation_data : ∀ b ∈ B, IsIntegral R' (D (c none - b) / (c none - b)) := by
    intro b hb
    obtain ⟨hu0, -, hfac | ⟨hde, hfac⟩⟩ := hunit b hb
    · rw [hfac, log_derivative_product_rule_transcendence_degree_height_bounds D hz hu0]
      exact transcendence_degree_inequalities.add (theta_operator_algebra b hb)
    · rw [hfac, log_derivative_product_rule_transcendence_degree_height_bounds D (neg_ne_zero.mpr hde) hu0, log_derivative_neg_derivation_valuation_main]
      exact (derivation_multiplication_rule b hb).add (theta_operator_algebra b hb)
  have key : ∀ f ∈ gen c, bounded_dependence_with_constant g E.y f → IsIntegral R' (D f / f) := by
    intro f hf bilinear_form_sub_left
    by_cases rational_in_zmultiples_implies_zero : f = 0
    · rw [rational_in_zmultiples_implies_zero, div_zero]
      exact isIntegral_zero
    obtain ⟨a, upper_endpoint_nnreal, n, hfeq, h_card_avoidance, map_6, h_factor_prop, hroots⟩ := factor E g γ c f weighted_monomial_function hf rational_in_zmultiples_implies_zero bilinear_form_sub_left
    have ha0 : a ≠ 0 := by
      rintro rfl
      exact rational_in_zmultiples_implies_zero (by rw [hfeq, zero_mul])
    have H_product_rule : ∀ s ⊆ upper_endpoint_nnreal, (∏ b ∈ s, (c none - b) ^ n b) ≠ 0 ∧
        IsIntegral R' (D (∏ b ∈ s, (c none - b) ^ n b) / ∏ b ∈ s, (c none - b) ^ n b) := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        intro _
        simp only [Finset.prod_empty, Derivation.map_one_eq_zero, div_one]
        exact ⟨one_ne_zero, isIntegral_zero⟩
      | @insert b s hbs ih =>
        intro hs
        have h_bounded_height_3n : b ∈ B := ⟨h_card_avoidance.2 b (hs (Finset.mem_insert_self b s)),
          (hroots b (hs (Finset.mem_insert_self b s))).1⟩
        obtain ⟨hP0, hP⟩ := ih ((Finset.subset_insert b s).trans hs)
        have hx0 : (c none - b) ^ n b ≠ 0 := zpow_ne_zero _ (kernel_nonzero b h_bounded_height_3n.2)
        rw [Finset.prod_insert hbs, log_derivative_product_rule_transcendence_degree_height_bounds D hx0 hP0, log_derivative_power_rule D (kernel_nonzero b h_bounded_height_3n.2)]
        refine ⟨mul_ne_zero hx0 hP0, IsIntegral.add (IsIntegral.mul ?_ (tree_truncation_data b h_bounded_height_3n)) hP⟩
        simpa using h_val_le_one (n b)
    obtain ⟨hP0, hP⟩ := H_product_rule upper_endpoint_nnreal subset_rfl
    rw [hfeq, log_derivative_product_rule_transcendence_degree_height_bounds D ha0 hP0]
    exact (integral_preserved_under_subalgebra_containment_intermediate_field_integral_subalgebra hle (second_component_4 a h_factor_prop (evaluation_divisibility_monotone (hG 1 (by norm_num)) map_6))).add hP
  refine ⟨fun x hx => ?_, key⟩
  have hx' : x ∈ Algebra.adjoin ℚ ((R : Set E.K) ∪ S) := by
    rwa [Algebra.adjoin_union, Algebra.adjoin_eq]
  refine (is_integral_closed_under_adjoin_with_derivation R' D _ ?_ x hx').2
  rintro s (hs | hs)
  · exact ⟨subalgebra_elem_is_integral (hle hs), integral_preserved_under_subalgebra_containment_intermediate_field_integral_subalgebra hle (obtain_pair_3 s hs)⟩
  refine ⟨subalgebra_elem_is_integral (hSR s hs), ?_⟩
  rcases hs with (⟨eval2_homogeneous_scaling_compatible_embedding_lifting, log_height_upper_bound_height_bounds_and_monotonicity, h_remainder_11⟩ | ⟨b, hb, rfl⟩) | ⟨b, hb, rfl⟩
  · by_cases hs0 : s = 0
    · rw [hs0, map_zero]
      exact isIntegral_zero
    have e : D s = s * (D s / s) := by field_simp
    rw [e]
    exact (subalgebra_elem_is_integral (hSR s (Or.inl (Or.inl ⟨eval2_homogeneous_scaling_compatible_embedding_lifting, log_height_upper_bound_height_bounds_and_monotonicity, h_remainder_11⟩)))).mul (key s eval2_homogeneous_scaling_compatible_embedding_lifting log_height_upper_bound_height_bounds_and_monotonicity)
  · exact norm_quotient_ge_one b hb
  · rw [log_derivative_inverse D (hunit b hb).1]
    exact (subalgebra_elem_is_integral (hSR _ (Or.inr ⟨b, hb, rfl⟩))).neg.mul (theta_operator_algebra b hb)

end bounded_height_framework.derivation_valuation_main
