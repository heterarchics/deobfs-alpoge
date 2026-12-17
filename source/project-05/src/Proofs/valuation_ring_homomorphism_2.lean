module
public import Proofs.growth_iteration_valuation
public import Proofs.bounded_poly_finiteness_3
public import Proofs.height_bound_absolute_values
public import Proofs.g_bounded_iterate_growth

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main
namespace growth_iteration_valuation
open NumberField Height Module MvPolynomial bounded_height_framework.V.algebraic_independence_bounding

section approximation_condition_weighted_triple_approximation
variable {τ R : Type} [CommRing R] {y : τ → R}

theorem divisibility_monotone_in_degree_divisibility_degree_wronskian_bound {x : R} {a b : ℕ} (h : a ≤ b) (hx : bounded_dependence_with_constant a y x) : bounded_dependence_with_constant b y x := by
  obtain ⟨H, h0, ⟨hd, hs⟩, he⟩ := hx
  exact ⟨H, h0, ⟨hd.trans h, hs.trans (Nat.pow_le_pow_right (by norm_num) h)⟩, he⟩

theorem divisibility_at_zero_divisibility_degree_wronskian_bound {s : ℕ} (hs : 1 ≤ s) : bounded_dependence_with_constant s y 0 := by
  refine ⟨X none, X_ne_zero _, ⟨?_, ?_⟩, by simp⟩
  · rw [totalDegree_X]; exact hs
  · rw [support_X]; simpa using Nat.one_le_two_pow

end approximation_condition_weighted_triple_approximation

section Values
variable {K F : Type} [Field K] [Field F] (z : bounded_height_framework.V.pointed_stalk_hom K F)

theorem valuation_agrees_with_phi {a : K} (h : a ∈ z.A) : z.val a = z.φ ⟨a, h⟩ := dif_pos h

theorem valuation_zero_maps_zero : z.val 0 = 0 := by rw [valuation_agrees_with_phi z (zero_mem _)]; exact map_zero z.φ

theorem valuation_preserves_one_algebraic_independence_derivations_2 : z.val 1 = 1 := by rw [valuation_agrees_with_phi z (one_mem _)]; exact map_one z.φ

theorem val_additive_on_A_height_and_valuation_bounds {a b : K} (ha : a ∈ z.A) (hb : b ∈ z.A) : z.val (a + b) = z.val a + z.val b := by
  rw [valuation_agrees_with_phi z ha, valuation_agrees_with_phi z hb, valuation_agrees_with_phi z (add_mem ha hb), ← map_add]; rfl

theorem valuation_preserves_multiplication_algebraic_independence_derivations_2 {a b : K} (ha : a ∈ z.A) (hb : b ∈ z.A) : z.val (a * b) = z.val a * z.val b := by
  rw [valuation_agrees_with_phi z ha, valuation_agrees_with_phi z hb, valuation_agrees_with_phi z (mul_mem ha hb), ← map_mul]; rfl

theorem val_inverse_on_A {a : K} (ha : a ∈ z.A) (ha' : a⁻¹ ∈ z.A) : z.val a⁻¹ = (z.val a)⁻¹ := by
  rcases eq_or_ne a 0 with rfl | h0
  · rw [inv_zero, valuation_zero_maps_zero, inv_zero]
  · have h : z.val a * z.val a⁻¹ = 1 := by rw [← valuation_preserves_multiplication_algebraic_independence_derivations_2 z ha ha', mul_inv_cancel₀ h0, valuation_preserves_one_algebraic_independence_derivations_2]
    exact (inv_eq_of_mul_eq_one_right h).symm

end Values

theorem finite_place_one_plus_small_is_one {F : Type} [Field F] [NumberField F] (w : FinitePlace F) {x : F} (hx : w x < 1) :
    w (1 + x) = 1 := by
  apply le_antisymm
  · exact (w.add_le 1 x).trans (by rw [map_one]; exact max_le le_rfl hx.le)
  · by_contra h
    push_neg at h
    have h' := w.add_le (1 + x) (-x)
    rw [add_neg_cancel_right, map_one, map_neg_eq_map] at h'
    exact absurd h' (not_le.2 (max_lt h hx))

section power_lift_condition
variable {K F : Type} [Field K] [Field F] [NumberField F] (z : bounded_height_framework.V.pointed_stalk_hom K F) (w : FinitePlace F)

open Classical in
def normalize_unit_by_inversion (u : K) : K := if w (z.val u) ≤ 1 then u else u⁻¹

open Classical in
def shift_by_one_when_valuation_is_one (v : K) : K := if w (z.val v) = 1 then v else 1 + v

theorem normalize_unit_is_either_u_or_inv (u : K) : normalize_unit_by_inversion z w u = u ∨ normalize_unit_by_inversion z w u = u⁻¹ := by
  unfold normalize_unit_by_inversion; split_ifs <;> simp

theorem shift_function_is_either_v_or_one_plus_v (v : K) : shift_by_one_when_valuation_is_one z w v = v ∨ shift_by_one_when_valuation_is_one z w v = 1 + v := by
  unfold shift_by_one_when_valuation_is_one; split_ifs <;> simp

theorem normalized_unit_has_valuation_at_most_one {u : K} (hu : u ∈ z.A) (hu' : u⁻¹ ∈ z.A) : w (z.val (normalize_unit_by_inversion z w u)) ≤ 1 := by
  unfold normalize_unit_by_inversion
  split_ifs with h
  · exact h
  · rw [val_inverse_on_A z hu hu', map_inv₀]
    exact inv_le_one_of_one_le₀ (not_le.1 h).le

theorem shifted_element_has_valuation_one {v : K} (boolean_component_weight : v ∈ z.A) (h : w (z.val v) ≤ 1) : w (z.val (shift_by_one_when_valuation_is_one z w v)) = 1 := by
  unfold shift_by_one_when_valuation_is_one
  split_ifs with h1
  · exact h1
  · rw [val_additive_on_A_height_and_valuation_bounds z (one_mem _) boolean_component_weight, valuation_preserves_one_algebraic_independence_derivations_2]; exact finite_place_one_plus_small_is_one w (lt_of_le_of_ne h h1)

theorem derivation_of_shift_equals_derivation {k : Type} [Field k] [Algebra k K] (D : Derivation k K K) (v : K) :
    D (shift_by_one_when_valuation_is_one z w v) = D v := by
  unfold shift_by_one_when_valuation_is_one; split_ifs <;> simp

end power_lift_condition

section Data
variable {g : ℕ} {γ k : Type} [Fintype γ] [Field k] [CharZero k] {c : γ → k} {r : ℕ} {ι : Type}
  {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : gluing_data_structure_derivation_height_main ρ} {K : Type} [Field K] [CharZero K] [Algebra k K]
  {o : Fin (r + 1)} {ξ : Fin (r + 1) → K} {Φ : ω.good_basis_structure_derivation_height_main o ξ} {U : Finset γ} {T : Finset (Fin (r + 1))}

theorem phi_monotone_in_g (hΦ : Φ.setup_satisfies_conditions g c U T) {g' : ℕ} (h : g ≤ g') : Φ.setup_satisfies_conditions g' c U T := by
  obtain ⟨h1, h2, h3, h4, h5, reduction_coordinate_height_dichotomy, h7⟩ := hΦ
  refine ⟨h1, h2.trans h, fun a b l => ?_, h4, h5, fun j => divisibility_monotone_in_degree_divisibility_degree_wronskian_bound h (reduction_coordinate_height_dichotomy j),
    fun l => ⟨divisibility_monotone_in_degree_divisibility_degree_wronskian_bound h (h7 l).1, fun i => divisibility_monotone_in_degree_divisibility_degree_wronskian_bound h ((h7 l).2 i)⟩⟩
  obtain ⟨q, hq, hq'⟩ := h3 a b l
  exact ⟨q, ⟨hq.1.trans h, hq.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩, hq'⟩

theorem n_le_g (hΦ : Φ.setup_satisfies_conditions g c U T) : Φ.n ≤ ω.g := by
  obtain ⟨a, ha⟩ := hΦ.2.2.2.1
  have hinj : Function.Injective a := fun i j hij => by
    by_contra kernel_nonzero
    have h1 := ha i i
    have h2 := ha i j
    rw [← hij, if_neg kernel_nonzero] at h2
    rw [h2, if_pos rfl] at h1
    exact zero_ne_one h1
  simpa using Fintype.card_le_of_injective a hinj

theorem phi_card_sum_le_g (hΦ : Φ.setup_satisfies_conditions g c U T) : Fintype.card (U ⊕ T) ≤ g := by
  have h := hΦ.2.1
  have hU := U.card_le_univ
  have hT := T.card_le_univ
  simp only [Fintype.card_sum, Fintype.card_coe, Fintype.card_fin] at *
  omega

theorem adjoin_contains_algebra_map (hc : gen c = ⊤) (a : k) :
    algebraMap k K a ∈ gen (fun j => algebraMap k K (c j)) := by
  have h : algebraMap k K a ∈ (gen c).map (algebraMap k K).toRatAlgHom :=
    (IntermediateField.mem_map _).2 ⟨a, by rw [hc]; trivial, rfl⟩
  rw [gen, IntermediateField.adjoin_map, ← Set.range_comp] at h
  exact h

end Data

end growth_iteration_valuation

open NumberField Height Module MvPolynomial bounded_height_framework.V.algebraic_independence_bounding

open growth_iteration_valuation in
theorem main_theorem_derivation_height_main : growth_iteration_valuation := by
  intro G G' left_kernel_of_one_minus_eps hT hP log_ratio_nonneg u_maximal g γ k _ _ _ c r ι ρ hρ ω K _ _ _ o ξ Φ U T hΦ b hΛ hb ι' _ τ hcard h_tendsto_4 hcodim
    F _ _ z hz V hV
  classical
  have hG : good_function_structure_probabilistic_independence_bounds G := left_kernel_of_one_minus_eps.1
  let E : alg_indep_data_algebraic_independence_bounding := special_inverse_set.phi_to_algebraic_indep_data hΦ
  have h_extra_34 : size_bound_class.inverse_and_integer_relation_preservation G := hT.1.1
  have h_intro_var_38 : size_bound_class.number_field_p_adic_transfer G := hT.1.2.1
  have h_theta_transform : size_bound_class.derivation_preserves_bound G := hT.1.2.2.2.2.2.2.2.1
  have h_height_bound_13 : height_bound_from_witness G := hT.2.2.2.2.2.1
  have h_scaling_factor := phi_card_sum_le_g hΦ
  have hg1 : 1 ≤ g := by have := hΦ.2.1; omega
  have hγ : Fintype.card γ ≤ g := by have := hΦ.2.1; omega
  have hn : Φ.n ≤ g := by have := hΦ.2.1; have := n_le_g hΦ; omega
  have hr : r + 1 ≤ g := by have := hΦ.2.1; omega
  have it : ∀ i, G (G^[i] g) = G^[i + 1] g := fun i => (Function.iterate_succ_apply' G i g).symm
  have iterate_le_approx : ∀ {i}, i ≤ 12 → G^[i] g ≤ G' g := fun hi => iterate_bound_under_domination left_kernel_of_one_minus_eps (by omega) g
  have gen_monotone_in_generators : ∀ i, g ≤ G^[i] g := fun i => (iterate_growth_bound_growing_function_iteration_bounds hG g i).trans' (by omega)
  have mono : ∀ {i j}, i ≤ j → G^[i] g ≤ G^[j] g := fun h => iterate_monotone_teichmuller_lift_construction_3 hG g h
  have hinv : ∀ {s : ℕ} {a : K}, bounded_dependence_with_constant s (vars_avoiding_subgroup c U ξ T) a → bounded_dependence_with_constant (G s) (vars_avoiding_subgroup c U ξ T) a⁻¹ :=
    fun ha => (h_extra_34 E _ _ _ ha ha).2.2.2.1
  have hmul : ∀ {s : ℕ} {a a' : K}, bounded_dependence_with_constant s (vars_avoiding_subgroup c U ξ T) a → bounded_dependence_with_constant s (vars_avoiding_subgroup c U ξ T) a' →
      bounded_dependence_with_constant (G s) (vars_avoiding_subgroup c U ξ T) (a * a') := fun ha ha' => (h_extra_34 E _ _ _ ha ha').2.1
  have bound_add_diophantine_approximation_bounds_7 : ∀ {s : ℕ} {a a' : K}, bounded_dependence_with_constant s (vars_avoiding_subgroup c U ξ T) a → bounded_dependence_with_constant s (vars_avoiding_subgroup c U ξ T) a' →
      bounded_dependence_with_constant (G s) (vars_avoiding_subgroup c U ξ T) (a + a') := fun ha ha' => (h_extra_34 E _ _ _ ha ha').1
  have house_one_le_one_house_function_and_theta_polynomials : ∀ {s : ℕ}, 1 ≤ s → bounded_dependence_with_constant (G s) (vars_avoiding_subgroup c U ξ T) 1 := fun hs => by
    have := (h_extra_34 E _ _ _ (divisibility_at_zero_divisibility_degree_wronskian_bound hs) (divisibility_at_zero_divisibility_degree_wronskian_bound hs)).2.2.2.2.2 1 (by simpa using Nat.one_le_two_pow)
    rw [Int.cast_one] at this
    exact this
  have hderiv : ∀ {s : ℕ}, g ≤ s → ∀ (i : Fin Φ.n) {v : K}, bounded_dependence_with_constant s (vars_avoiding_subgroup c U ξ T) v →
      bounded_dependence_with_constant (G s) (vars_avoiding_subgroup c U ξ T) (Φ.D i v) := by
    intro s hs i v boolean_component_weight
    refine h_theta_transform E s ((Φ.D i).restrictScalars ℚ) v ⟨h_scaling_factor.trans hs, h_scaling_factor.trans hs, ?_⟩ boolean_component_weight
    rintro (⟨j, hj⟩ | ⟨l, hl⟩)
    · show bounded_dependence_with_constant s (vars_avoiding_subgroup c U ξ T) (Φ.D i (algebraMap k K (c j)))
      rw [Derivation.map_algebraMap]; exact divisibility_at_zero_divisibility_degree_wronskian_bound (hg1.trans hs)
    · show bounded_dependence_with_constant s (vars_avoiding_subgroup c U ξ T) (Φ.D i (ξ l))
      exact divisibility_monotone_in_degree_divisibility_degree_wronskian_bound hs ((hΦ.2.2.2.2.2.2 l).2 i)
  have hmem : ∀ {i : ℕ} {a : K}, i ≤ 12 → bounded_dependence_with_constant (G^[i] g) (vars_avoiding_subgroup c U ξ T) a → a ∈ z.A :=
    fun hi ha => (hz _ (divisibility_monotone_in_degree_divisibility_degree_wronskian_bound (iterate_le_approx hi) ha)).1
  let t : ι' → K := fun i => aeval (fun l => ξ l / ξ b) (τ i)
  have hxs : ∀ l, bounded_dependence_with_constant (G^[2] g) (vars_avoiding_subgroup c U ξ T) (ξ l / ξ b) := by
    intro l
    rw [div_eq_mul_inv, ← it 1]
    exact hmul (divisibility_monotone_in_degree_divisibility_degree_wronskian_bound (gen_monotone_in_generators 1) (hΦ.2.2.2.2.2.2 l).1) (hinv (hΦ.2.2.2.2.2.2 b).1)
  have height_one_spectrum_of_maximal : ∀ i, bounded_dependence_with_constant g (vars_avoiding_subgroup c U ξ T) (t i) := h_tendsto_4
  have h_bounded_dependence : ∀ i, bounded_dependence_with_constant (G g) (vars_avoiding_subgroup c U ξ T) (t i)⁻¹ := fun i => hinv (height_one_spectrum_of_maximal i)
  have hqs : ∀ i i0, bounded_dependence_with_constant (G^[2] g) (vars_avoiding_subgroup c U ξ T) (t i / t i0) := fun i i0 => by
    rw [div_eq_mul_inv]; exact hmul (divisibility_monotone_in_degree_divisibility_degree_wronskian_bound (gen_monotone_in_generators 1) (height_one_spectrum_of_maximal i)) (h_bounded_dependence i0)
  have ht : ∀ i, t i ∈ z.A := fun i => hmem (i := 0) (by omega) (height_one_spectrum_of_maximal i)
  have hti : ∀ i, (t i)⁻¹ ∈ z.A := fun i => hmem (i := 1) (by omega) (h_bounded_dependence i)
  obtain ⟨S0, h_finite_set, hS0⟩ := bounded_degree_polynomial_finiteness.finite_set_bounding_special_points hG (vars_avoiding_subgroup c U ξ T) hΦ.2.2.2.2.1 (G g)
    (h_scaling_factor.trans (gt_self_of_growth hG g).le)
  let S' := S0.filter fun u => bounded_dependence_with_constant (G g) (vars_avoiding_subgroup c U ξ T) u
  have h_card_lt_pow : S'.card ≤ G^[4] g := (Finset.card_filter_le _ _).trans h_finite_set
  have hus : ∀ p : S', bounded_dependence_with_constant (G g) (vars_avoiding_subgroup c U ξ T) p.1 := fun p => (Finset.mem_filter.1 p.2).2
  have hps : ∀ w (p : S'), bounded_dependence_with_constant (G^[2] g) (vars_avoiding_subgroup c U ξ T) (normalize_unit_by_inversion z w p.1) := fun w p => by
    rcases normalize_unit_is_either_u_or_inv z w p.1 with h | h <;> rw [h]
    · exact divisibility_monotone_in_degree_divisibility_degree_wronskian_bound (mono (by omega : 1 ≤ 2)) (hus p)
    · exact hinv (hus p)
  have hss : ∀ w (p : S'), bounded_dependence_with_constant (G^[4] g) (vars_avoiding_subgroup c U ξ T) (shift_by_one_when_valuation_is_one z w (normalize_unit_by_inversion z w p.1)) :=
    fun w p => by
    rcases shift_function_is_either_v_or_one_plus_v z w (normalize_unit_by_inversion z w p.1) with h | h <;> rw [h]
    · exact divisibility_monotone_in_degree_divisibility_degree_wronskian_bound (mono (by omega : 2 ≤ 4)) (hps w p)
    · rw [← it 3]
      refine bound_add_diophantine_approximation_bounds_7 ?_ (divisibility_monotone_in_degree_divisibility_degree_wronskian_bound (mono (by omega : 2 ≤ 3)) (hps w p))
      rw [← it 2]; exact house_one_le_one_house_function_and_theta_polynomials (le_trans hg1 (gen_monotone_in_generators 2))
  have hds : ∀ w (p : S') (i : Fin Φ.n), bounded_dependence_with_constant (G^[3] g) (vars_avoiding_subgroup c U ξ T) (Φ.D i (normalize_unit_by_inversion z w p.1)) :=
    fun w p i => by rw [← it 2]; exact hderiv (gen_monotone_in_generators 2) i (hps w p)
  have pm_intertwining_2 : ∀ p : S', p.1 ∈ z.A ∧ p.1⁻¹ ∈ z.A := fun p =>
    ⟨hmem (i := 1) (by omega) (hus p), hmem (i := 2) (by omega) (by rw [← it 1]; exact hinv (hus p))⟩
  have hvm : ∀ w (p : S'), normalize_unit_by_inversion z w p.1 ∈ z.A := fun w p => hmem (i := 2) (by omega) (hps w p)
  have aeval_homogeneous_scaling_span_integrality_transcendence : ∀ w (p : S'), shift_by_one_when_valuation_is_one z w (normalize_unit_by_inversion z w p.1) ∈ z.A ∧
      (shift_by_one_when_valuation_is_one z w (normalize_unit_by_inversion z w p.1))⁻¹ ∈ z.A := fun w p =>
    ⟨hmem (i := 4) (by omega) (hss w p), hmem (i := 5) (by omega) (by rw [← it 4]; exact hinv (hss w p))⟩
  have hdm : ∀ w (p : S') (i : Fin Φ.n), Φ.D i (normalize_unit_by_inversion z w p.1) ∈ z.A :=
    fun w p i => hmem (i := 3) (by omega) (hds w p i)
  obtain ⟨g2, hg2⟩ : ∃ g2, g2 = (g + 1) * G (G^[6] g) := ⟨_, rfl⟩
  have h_iterate_bound_18 : g2 ≤ G^[8] g := by
    rw [hg2]; exact (iterate_bound_sum_product hG ((iterate_growth_bound_growing_function_iteration_bounds hG g 7).trans' (by omega) : g + 1 ≤ G^[7] g) (it 6).le).2
  have iterate_four_le_g2 : G^[4] g ≤ g2 := by
    rw [hg2, it 6]
    exact (mono (by omega : 4 ≤ 7)).trans (Nat.le_mul_of_pos_left _ (by omega))
  let twisted_determinant : Option {β : K × Fin Φ.n // bounded_dependence_with_constant g2 (vars_avoiding_subgroup c U ξ T) β.1 ∧ Φ.D β.2 β.1 ≠ 0} → F :=
    fun β => β.elim 1 fun β => z.val (Φ.D β.1.2 β.1.1 / β.1.1)
  let monic_polynomial_eval : Option {β : K × Fin Φ.n // bounded_dependence_with_constant g2 (vars_avoiding_subgroup c U ξ T) β.1 ∧ Φ.D β.2 β.1 ≠ 0} → Unit → F :=
    fun β _ => β.elim 1 fun β => z.val β.1.1
  let cand : FinitePlace F → S' × Fin Φ.n →
      Option {β : K × Fin Φ.n // bounded_dependence_with_constant g2 (vars_avoiding_subgroup c U ξ T) β.1 ∧ Φ.D β.2 β.1 ≠ 0} := fun w p =>
    if h : bounded_dependence_with_constant g2 (vars_avoiding_subgroup c U ξ T) (shift_by_one_when_valuation_is_one z w (normalize_unit_by_inversion z w p.1.1)) ∧
        Φ.D p.2 (shift_by_one_when_valuation_is_one z w (normalize_unit_by_inversion z w p.1.1)) ≠ 0 then
      some ⟨(shift_by_one_when_valuation_is_one z w (normalize_unit_by_inversion z w p.1.1), p.2), h⟩ else none
  let finset_a : FinitePlace F → Finset _ := fun w => insert none (Finset.univ.image (cand w))
  have card_eq_formula : ∀ w, ∃ β ∈ finset_a w, ∀ β' ∈ finset_a w, w (twisted_determinant β') ≤ w (twisted_determinant β) := fun w =>
    Finset.exists_max_image (finset_a w) (fun β => w (twisted_determinant β)) ⟨none, Finset.mem_insert_self _ _⟩
  choose choose_triple max_bound hbmax using card_eq_formula
  let μ : FinitePlace F → ℝ := fun w => w (twisted_determinant (choose_triple w))
  have hμ1 : ∀ w, 1 ≤ μ w := fun w => by
    have := hbmax w none (Finset.mem_insert_self _ _)
    simpa [twisted_determinant] using this
  have h_d_zero_one : ∀ w (p : S' × Fin Φ.n), w (z.val (Φ.D p.2 (normalize_unit_by_inversion z w p.1.1))) ≤ μ w := by
    intro w p
    by_cases hD0 : Φ.D p.2 (normalize_unit_by_inversion z w p.1.1) = 0
    · rw [hD0, valuation_zero_maps_zero, map_zero]; exact zero_le_one.trans (hμ1 w)
    have h_etale_chart_2 : Φ.D p.2 (shift_by_one_when_valuation_is_one z w (normalize_unit_by_inversion z w p.1.1)) ≠ 0 := by rw [derivation_of_shift_equals_derivation]; exact hD0
    have log_height_upper_bound_height_bounds_and_monotonicity : bounded_dependence_with_constant g2 (vars_avoiding_subgroup c U ξ T) (shift_by_one_when_valuation_is_one z w (normalize_unit_by_inversion z w p.1.1)) :=
      divisibility_monotone_in_degree_divisibility_degree_wronskian_bound iterate_four_le_g2 (hss w p.1)
    have hc : cand w p = some ⟨(shift_by_one_when_valuation_is_one z w (normalize_unit_by_inversion z w p.1.1), p.2), log_height_upper_bound_height_bounds_and_monotonicity, h_etale_chart_2⟩ := dif_pos ⟨log_height_upper_bound_height_bounds_and_monotonicity, h_etale_chart_2⟩
    have hm : cand w p ∈ finset_a w := Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ p))
    have h := hbmax w _ hm
    rw [hc] at h
    refine le_trans (le_of_eq ?_) h
    show w (z.val (Φ.D p.2 (normalize_unit_by_inversion z w p.1.1))) =
      w (z.val (Φ.D p.2 (shift_by_one_when_valuation_is_one z w (normalize_unit_by_inversion z w p.1.1)) / shift_by_one_when_valuation_is_one z w (normalize_unit_by_inversion z w p.1.1)))
    rw [derivation_of_shift_equals_derivation, div_eq_mul_inv, valuation_preserves_multiplication_algebraic_independence_derivations_2 z (hdm w p.1 p.2) (aeval_homogeneous_scaling_span_integrality_transcendence w p.1).2, val_inverse_on_A z (aeval_homogeneous_scaling_span_integrality_transcendence w p.1).1 (aeval_homogeneous_scaling_span_integrality_transcendence w p.1).2,
      map_mul, map_inv₀, shifted_element_has_valuation_one z w (hvm w p.1)
        (normalized_unit_has_valuation_at_most_one z w (pm_intertwining_2 p.1).1 (pm_intertwining_2 p.1).2), inv_one, mul_one]
  have hunit : ∀ w, ∀ β ∈ finset_a w, ∀ i, w (monic_polynomial_eval β i) = 1 := by
    intro w β hβ i
    rcases Finset.mem_insert.1 hβ with rfl | hβ
    · simp [monic_polynomial_eval]
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hβ
    simp only [cand]
    split_ifs
    · exact shifted_element_has_valuation_one z w (hvm w p.1) (normalized_unit_has_valuation_at_most_one z w (pm_intertwining_2 p.1).1 (pm_intertwining_2 p.1).2)
    · simp [monic_polynomial_eval]
  let place_log_bound : FinitePlace F → Option {β : K × Fin Φ.n // bounded_dependence_with_constant g2 (vars_avoiding_subgroup c U ξ T) β.1 ∧ Φ.D β.2 β.1 ≠ 0} :=
    fun w => if w ∈ V then choose_triple w else none
  have hframe : bounded_height_framework.V.height_sum_diophantine_approximation_framework_2_2 twisted_determinant monic_polynomial_eval (fun _ => none) place_log_bound = ∑ w ∈ V, Real.log (μ w) := by
    unfold bounded_height_framework.V.height_sum_diophantine_approximation_framework_2_2
    have h0 : ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (twisted_determinant none)) = 0 := by simp [twisted_determinant]
    rw [h0, zero_add, finsum_eq_sum_of_support_subset _ (s := V) ?_]
    · refine Finset.sum_congr rfl fun w hw => ?_
      simp only [place_log_bound, if_pos hw]
      rw [if_neg, sub_zero]
      push_neg
      exact hunit w (choose_triple w) (max_bound w)
    · intro w hw
      by_contra hwV
      have hV' : w ∉ V := fun h => hwV (Finset.mem_coe.2 h)
      apply hw
      simp [place_log_bound, hV', twisted_determinant, monic_polynomial_eval]
  have basis_decomposition : has_basis_decomposition (G g2) (vars_avoiding_subgroup c U ξ T) z := fun a ha =>
    hz a (divisibility_monotone_in_degree_divisibility_degree_wronskian_bound ((hG.1 h_iterate_bound_18).trans ((it 8).le.trans (iterate_le_approx (by omega)))) ha)
  have h_is_integral_19 : ∑ w ∈ V, Real.log (μ w) ≤
      ω.auxiliary_height_bound_derivation_height_main G g2 (fun j => z.val (algebraMap k K (c j))) fun l => z.val (ξ l) := by
    rw [← hframe]
    exact log_ratio_nonneg g2 γ k c r ι ρ hρ ω K o ξ Φ U T (phi_monotone_in_g hΦ (le_trans (gen_monotone_in_generators 4) iterate_four_le_g2)) F z basis_decomposition
      (fun _ => none) place_log_bound
  let c' : γ → K := fun j => algebraMap k K (c j)
  have hcs : ∀ j, bounded_dependence_with_constant g (vars_avoiding_subgroup c U ξ T) (c' j) := fun j => special_inverse_set.constants_algebraically_independent hΦ j
  have hden : ∀ q : MvPolynomial γ ℤ, bounded_height_number_field_structure (G (G^[6] g)) q → aeval c' q ≠ 0 → z.val (aeval c' q) ≠ 0 := by
    intro q hq zero_character_bounded_denominator
    have hQ : bounded_rational_expression (G (G^[6] g)) c' (aeval c' q) :=
      ⟨q, 1, hq, ⟨by simp, by simp [Nat.one_le_two_pow]⟩, by simp, by simp⟩
    have hqs : bounded_dependence_with_constant (G (G (G^[6] g))) (vars_avoiding_subgroup c U ξ T) (aeval c' q) :=
      (h_intro_var_38 E _ γ).1 c' (aeval c' q) (fun j => divisibility_monotone_in_degree_divisibility_degree_wronskian_bound ((gen_monotone_in_generators 7).trans (it 6).ge) (hcs j)) hQ
    rw [it 6, it 7] at hqs
    exact (hz _ (divisibility_monotone_in_degree_divisibility_degree_wronskian_bound (iterate_le_approx (by omega)) hqs)).2 zero_character_bounded_denominator
  obtain ⟨ν, h_one_le_nu, h_val_bound_20, abs_value_bound⟩ := height_bound_absolute_values.height_bound_with_absolute_values hG h_height_bound_13 (G (G^[6] g)) c' z
    (fun j => hmem (i := 0) (by omega) (hcs j)) hden
  have pos_log_bound : ∀ w ∈ V, -Real.log (⨆ i, w (z.val (t i))) ≤
      Real.log (ν w.1) + (G (G^[6] g) : ℝ) * Real.log (μ w) := by
    intro w hw
    have hR : 0 ≤ Real.log (ν w.1) + (G (G^[6] g) : ℝ) * Real.log (μ w) :=
      add_nonneg (Real.log_nonneg (h_one_le_nu _)) (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (hμ1 w)))
    rcases isEmpty_or_nonempty ι' with hι | hι
    · rw [Real.iSup_of_isEmpty, Real.log_zero, neg_zero]; exact hR
    obtain ⟨i0, kernel_preservation_bounded_height_polynomials_and_eigenform_exi⟩ := Finite.exists_max fun i => w (z.val (t i))
    have hsup : (⨆ i, w (z.val (t i))) = w (z.val (t i0)) :=
      le_antisymm (ciSup_le kernel_preservation_bounded_height_polynomials_and_eigenform_exi) (le_ciSup (f := fun i => w (z.val (t i))) (Finite.bddAbove_range _) i0)
    rw [hsup]
    by_cases h0 : z.val (t i0) = 0
    · rw [h0, map_zero, Real.log_zero, neg_zero]; exact hR
    let linearized_direction_value : Fin (r + 1) ⊕ (ι' ⊕ (S' × Fin Φ.n)) → K :=
      Sum.elim (fun l => ξ l / ξ b) (Sum.elim (fun i => t i / t i0) fun p => Φ.D p.2 (normalize_unit_by_inversion z w p.1.1))
    have h_card_bound_40 : Fintype.card (Fin (r + 1) ⊕ (ι' ⊕ (S' × Fin Φ.n))) ≤ G^[6] g := by
      simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_coe]
      have leading_monomial_dom : G^[4] g + G^[4] g ≤ G^[5] g := (iterate_bound_sum_product hG le_rfl le_rfl).1
      have h_alg_dependence_2 : G^[4] g * G^[4] g ≤ G^[5] g := (iterate_bound_sum_product hG le_rfl le_rfl).2
      have reduction_coordinate_height_dichotomy : G^[4] g + G^[4] g + G^[4] g * G^[4] g ≤ G^[6] g := (iterate_bound_sum_product hG leading_monomial_dom h_alg_dependence_2).1
      have hp : S'.card * Φ.n ≤ G^[4] g * G^[4] g := Nat.mul_le_mul h_card_lt_pow (hn.trans (gen_monotone_in_generators 4))
      have := gen_monotone_in_generators 4
      generalize S'.card * Φ.n = P at *
      generalize G^[4] g * G^[4] g = Q at *
      omega
    have h_gauge_approx_3 : E.good_tuple_structure_truncated_gauge_approximation (G^[6] g) linearized_direction_value := by
      refine ⟨h_scaling_factor.trans (gen_monotone_in_generators 6), h_card_bound_40, ?_⟩
      rintro (l | i | p)
      · exact divisibility_monotone_in_degree_divisibility_degree_wronskian_bound (mono (by omega)) (hxs l)
      · exact divisibility_monotone_in_degree_divisibility_degree_wronskian_bound (mono (by omega)) (hqs i i0)
      · exact divisibility_monotone_in_degree_divisibility_degree_wronskian_bound (mono (by omega)) (hds w p.1 p.2)
    have good_tuple_proof : E.good_tuple_structure_truncated_gauge_approximation (G^[6] g) c' :=
      ⟨h_scaling_factor.trans (gen_monotone_in_generators 6), hγ.trans (gen_monotone_in_generators 6), fun j => divisibility_monotone_in_degree_divisibility_degree_wronskian_bound (gen_monotone_in_generators 6) (hcs j)⟩
    have mv_poly_bounded : ∀ O : ValuationSubring K, (∀ a ∈ gen c', a ∈ O) → (∀ i, linearized_direction_value i ∈ O) → (t i0)⁻¹ ∈ O := by
      intro O c_choice h_key_input
      by_contra hf
      have hk : ∀ a : k, algebraMap k K a ∈ O := fun a => c_choice _ (adjoin_contains_algebra_map hΦ.1 a)
      have hx : ∀ l, ξ l / ξ b ∈ O := fun l => h_key_input (Sum.inl l)
      have height_of_finite_family_nonneg : t i0 ≠ 0 := by
        rintro h; apply hf; rw [h, inv_zero]; exact O.zero_mem
      have cons_le_sum_pairs : O.valuation (t i0) < 1 := by
        have h1 : 1 < O.valuation (t i0)⁻¹ := by
          rw [← not_le, ValuationSubring.valuation_le_one_iff]; exact hf
        rwa [Valuation.one_lt_val_iff _ (inv_ne_zero height_of_finite_family_nonneg), inv_inv] at h1
      have h_k_bound_5 : ∀ i, O.valuation (aeval (fun l => ξ l / ξ b) (τ i)) < 1 := by
        intro i
        have hq : O.valuation (t i / t i0) ≤ 1 := (O.valuation_le_one_iff _).2 (h_key_input (Sum.inr (Sum.inl i)))
        have he : t i = t i / t i0 * t i0 := by field_simp
        show O.valuation (t i) < 1
        rw [he, map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_left' hq) cons_le_sum_pairs
      obtain ⟨u, i, hu, h_u_good, h_unit_val_in_o, hD⟩ :=
        u_maximal g γ k c r ι ρ hρ ω K o ξ Φ U T hΦ b hΛ hb ι' τ hcard h_tendsto_4 hcodim O hk hx h_k_bound_5
      have h_subset_7 : u ∈ S' := Finset.mem_filter.2 ⟨hS0 u hu, hu⟩
      have h_approx_growth : Φ.D i (normalize_unit_by_inversion z w u) ∈ O := h_key_input (Sum.inr (Sum.inr (⟨u, h_subset_7⟩, i)))
      apply hD
      rcases normalize_unit_is_either_u_or_inv z w u with h | h <;> rw [h] at h_approx_growth
      · exact h_approx_growth
      · have hu0 : u ≠ 0 := by rintro rfl; exact hD (by simp)
        have h2 : u ^ 2 * u⁻¹ ^ 2 = 1 := by rw [← mul_pow, mul_inv_cancel₀ hu0, one_pow]
        have he : Φ.D i u = -(u ^ 2) * Φ.D i u⁻¹ := by
          rw [Derivation.leibniz_inv, smul_eq_mul]
          linear_combination (-(Φ.D i u)) * h2
        rw [he]
        exact O.mul_mem _ _ (O.neg_mem _ (O.pow_mem h_u_good 2)) h_approx_growth
    have witness_3 : ∀ j, w (z.val (linearized_direction_value j)) ≤ μ w := by
      rintro (l | i | p)
      · exact (hV w hw l).trans (hμ1 w)
      · show w (z.val (t i / t i0)) ≤ μ w
        refine le_trans ?_ (hμ1 w)
        rw [div_eq_mul_inv, valuation_preserves_multiplication_algebraic_independence_derivations_2 z (ht i) (hti i0), val_inverse_on_A z (ht i0) (hti i0), map_mul, map_inv₀]
        exact mul_inv_le_one_of_le₀ (kernel_preservation_bounded_height_polynomials_and_eigenform_exi i) (apply_nonneg w _)
      · exact h_d_zero_one w p
    have h_basis_decomposition : has_basis_decomposition (G (G^[6] g)) E.y z := fun a ha =>
      hz a (divisibility_monotone_in_degree_divisibility_degree_wronskian_bound ((it 6).le.trans (iterate_le_approx (by omega))) ha)
    have hfin := (hP E (G^[6] g) γ _ c' linearized_direction_value (t i0)⁻¹ good_tuple_proof h_gauge_approx_3
      (divisibility_monotone_in_degree_divisibility_degree_wronskian_bound (mono (by omega : 1 ≤ 6)) (h_bounded_dependence i0)) mv_poly_bounded F z h_basis_decomposition w.1 (μ w) (ν w.1)
      (hμ1 w) (h_one_le_nu _) witness_3 (fun a ha hA => h_val_bound_20 w.1 a ha hA)).2 (fun x y => w.add_le x y)
    have h_frobenius : w (z.val (t i0))⁻¹ ≤ ν w.1 * μ w ^ G (G^[6] g) := by
      rw [← val_inverse_on_A z (ht i0) (hti i0)]; exact hfin
    have hpos : 0 < w (z.val (t i0)) := w.pos_iff.2 h0
    rw [← Real.log_inv, ← map_inv₀]
    calc Real.log (w (z.val (t i0))⁻¹) ≤ Real.log (ν w.1 * μ w ^ G (G^[6] g)) :=
          Real.log_le_log (by rw [map_inv₀]; positivity) h_frobenius
      _ = _ := by
          rw [Real.log_mul (by linarith [h_one_le_nu w.1]) (by have := hμ1 w; positivity), Real.log_pow]
  have hsum : ∑ w ∈ V, -Real.log (⨆ i, w (z.val (t i))) ≤
      ∑ w ∈ V, Real.log (ν w.1) + (G (G^[6] g) : ℝ) * ∑ w ∈ V, Real.log (μ w) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_le_sum pos_log_bound
  have h_log_sum_bound_4 : ∑ w ∈ V, Real.log (ν w.1) ≤ (G^[3] (G (G^[6] g) + Fintype.card γ) : ℝ) *
      (finrank ℚ F + ∑ j, logHeight₁ (z.val (c' j))) := by
    have h := abs_value_bound V
    have : 0 ≤ ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (ν v.1) :=
      Finset.sum_nonneg fun v _ => mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (h_one_le_nu _))
    linarith
  have field_extension_transfer : G (G^[6] g) = G^[7] g := it 6
  have hC : G^[3] (G (G^[6] g) + Fintype.card γ) ≤ G^[11] g := by
    have h : G (G^[6] g) + Fintype.card γ ≤ G^[8] g :=
      (iterate_bound_sum_product hG field_extension_transfer.le (hγ.trans (gen_monotone_in_generators 7))).1
    exact (iterate_monotone_in_argument hG 3 h).trans_eq (Function.iterate_add_apply G 3 8 g).symm
  have h_log_bound_39 : G (G^[6] g) * G g2 + G^[3] (G (G^[6] g) + Fintype.card γ) ≤ G' g := by
    have comm_ge_two : G g2 ≤ G^[9] g := (hG.1 h_iterate_bound_18).trans (it 8).le
    have iterate_g_le_mono : G (G^[6] g) ≤ G^[9] g := field_extension_transfer.le.trans (mono (by omega))
    have H_product_rule := (iterate_bound_sum_product hG iterate_g_le_mono comm_ge_two).2
    exact (iterate_bound_sum_product hG (H_product_rule.trans (mono (by omega))) hC).1.trans (iterate_le_approx (by omega))
  have coeff_natabs_sum : G^[3] (G (G^[6] g) + Fintype.card γ) * finrank ℚ F + G (G^[6] g) * G (g2 + finrank ℚ F) ≤
      G' (g + finrank ℚ F) := by
    have h_g_d_bound : g ≤ g + finrank ℚ F := by omega
    have h_finrank_pos : ∀ i, finrank ℚ F ≤ G^[i] (g + finrank ℚ F) := fun i =>
      (iterate_growth_bound_growing_function_iteration_bounds hG (g + finrank ℚ F) i).trans' (by omega)
    have h_finrank_bound_5 := (iterate_bound_sum_product hG (hC.trans (iterate_monotone_in_argument hG 11 h_g_d_bound)) (h_finrank_pos 11)).2
    have hs := (iterate_bound_sum_product hG (h_iterate_bound_18.trans (iterate_monotone_in_argument hG 8 h_g_d_bound)) (h_finrank_pos 8)).1
    have h_q_2 : G (g2 + finrank ℚ F) ≤ G^[10] (g + finrank ℚ F) :=
      (hG.1 hs).trans (Function.iterate_succ_apply' G 9 _).ge
    have n_le_iterate_g : G (G^[6] g) ≤ G^[10] (g + finrank ℚ F) :=
      field_extension_transfer.le.trans (iterate_monotone_both_args hG (by omega) h_g_d_bound)
    have h_sc_reaches := (iterate_bound_sum_product hG n_le_iterate_g h_q_2).2
    exact (iterate_bound_sum_product hG h_finrank_bound_5 (h_sc_reaches.trans (iterate_monotone_teichmuller_lift_construction_3 hG _ (by omega)))).1.trans
      (iterate_bound_under_domination left_kernel_of_one_minus_eps (by omega) _)
  have hdisc : 1 ≤ 1 + Real.log |(discr F : ℝ)| := by
    have : (1 : ℝ) ≤ |(discr F : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs (discr_ne_zero F)
    linarith [Real.log_nonneg this]
  unfold gluing_data_structure_derivation_height_main.auxiliary_height_bound_derivation_height_main at h_is_integral_19 ⊢
  have hmid := add_le_add h_log_sum_bound_4 (mul_le_mul_of_nonneg_left h_is_integral_19 (Nat.cast_nonneg (α := ℝ) (G (G^[6] g))))
  refine le_trans hsum (le_trans hmid (chain_inequality_real_bound ?_ ?_ ?_ ?_ ?_ ?_ ?_ hdisc ?_ ?_ ?_ ?_ ?_ ?_))
  · positivity
  · positivity
  · positivity
  · positivity
  · exact logHeight_nonneg _
  · unfold gluing_data_structure_derivation_height_main.restricted_log_height_good_points_derivations
    exact finsum_nonneg fun v => finsum_nonneg fun _ => Real.log_natCast_nonneg _
  · exact Finset.sum_nonneg fun j _ => zero_le_logHeight₁ _
  · positivity
  · positivity
  · positivity
  · rw [hg2]; push_cast; nlinarith
  · exact_mod_cast h_log_bound_39
  · exact_mod_cast coeff_natabs_sum

end valuation_height_bounds_4.derivation_height_main
