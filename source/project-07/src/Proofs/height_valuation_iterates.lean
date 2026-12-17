module
public import Proofs.integral_lift_descent_bounds
public import Proofs.approximation_height_transfer

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.heights_valuations_kahler
open NumberField Module Polynomial IntermediateField bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding diophantine_approximation_height_bounds valuation_height_bounds_4.matrix_filtration_data
  approximation_height_valuation

section measure_minkowski_constructions
variable {F : Type} [Field F] [NumberField F]

private theorem ht_nonneg_heights_valuations_kahler_3 (x : F) : 0 ≤ ht x := by
  unfold ht
  exact div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem nonneg_approximation_height_valuation (P : F[X][X]) : 0 ≤ max_coeff_nat_abs P :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ht_nonneg_heights_valuations_kahler_3 _

end measure_minkowski_constructions

private theorem encard_set_difference_bound {α : Type} {T A : Set α} {c d e : ℕ} (hA : A.encard ≤ c)
    (hT : (e : ℕ∞) < T.encard) (hcd : c + d ≤ e) : (d : ℕ∞) < (T \ A).encard := by
  by_contra h'
  have h := not_lt.mp h'
  have h1 : T.encard ≤ (T \ A).encard + A.encard := by
    calc T.encard ≤ (T \ A ∪ A).encard := Set.encard_le_encard fun x hx => by
          by_cases hxA : x ∈ A
          · exact Or.inr hxA
          · exact Or.inl ⟨hx, hxA⟩
      _ ≤ _ := Set.encard_union_le _ _
  have h2 : (d : ℕ∞) + c ≤ e := by rw [add_comm]; exact_mod_cast hcd
  exact absurd hT (not_lt.mpr (h1.trans ((add_le_add h hA).trans h2)))

section Growth
variable {G : ℕ → ℕ}

private theorem iterate_strictly_increasing_iterate_growth_and_height_nonneg (hG : good_function_structure_probabilistic_independence_bounds G) (b : ℕ) : b < G b := by
  have h1 : b + 2 ≤ (b + 2) ^ (b + 2) := Nat.le_self_pow (by omega) _
  have := hG.2 b
  omega

private theorem iterate_growing_fn_monotone_input (hG : good_function_structure_probabilistic_independence_bounds G) (i b : ℕ) : b ≤ G^[i] b := by
  induction i with
  | zero => simp
  | succ i ih => rw [Function.iterate_succ_apply']; exact ih.trans (iterate_strictly_increasing_iterate_growth_and_height_nonneg hG _).le

private theorem iterate_growing_fn_monotone_both (hG : good_function_structure_probabilistic_independence_bounds G) {i j b b' : ℕ} (hij : i ≤ j) (hb : b ≤ b') :
    G^[i] b ≤ G^[j] b' := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  calc G^[i] b ≤ G^[i] b' := (hG.1.iterate i) hb
    _ ≤ G^[d] (G^[i] b') := iterate_growing_fn_monotone_input hG d _
    _ = G^[i + d] b' := by rw [add_comm, Function.iterate_add_apply]

private theorem iterate_growing_fn_exceeds_index (hG : good_function_structure_probabilistic_independence_bounds G) (i b : ℕ) : i ≤ G^[i] b := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact Nat.succ_le_of_lt (ih.trans_lt (iterate_strictly_increasing_iterate_growth_and_height_nonneg hG _))

private theorem pair_lift_up_equals_zeta (hG : good_function_structure_probabilistic_independence_bounds G) {x i j b b' : ℕ} (h : x ≤ G^[i] b) (hij : i ≤ j)
    (hb : b ≤ b') : x ≤ G^[j] b' :=
  h.trans (iterate_growing_fn_monotone_both hG hij hb)

private theorem iterate_growing_fn_super_exponential (hG : good_function_structure_probabilistic_independence_bounds G) (i b : ℕ) :
    (G^[i] b + 2) ^ (G^[i] b + 2) ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']; exact hG.2 _

private theorem sum_bound_iterated_growth (hG : good_function_structure_probabilistic_independence_bounds G) {x y i j b : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[j] b) :
    x + y ≤ G^[max i j + 1] b := by
  have hx' := pair_lift_up_equals_zeta hG hx (le_max_left i j) le_rfl
  have hy' := pair_lift_up_equals_zeta hG hy (le_max_right i j) le_rfl
  have h := iterate_growing_fn_super_exponential hG (max i j) b
  set m := G^[max i j] b
  have : (m + 2) ^ 2 ≤ (m + 2) ^ (m + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  nlinarith

private theorem product_bound_iterated_growth (hG : good_function_structure_probabilistic_independence_bounds G) {x y i j b : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[j] b) :
    x * y ≤ G^[max i j + 1] b := by
  have hx' := pair_lift_up_equals_zeta hG hx (le_max_left i j) le_rfl
  have hy' := pair_lift_up_equals_zeta hG hy (le_max_right i j) le_rfl
  have h := iterate_growing_fn_super_exponential hG (max i j) b
  set m := G^[max i j] b
  have : (m + 2) ^ 2 ≤ (m + 2) ^ (m + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have : x * y ≤ m * m := Nat.mul_le_mul hx' hy'
  nlinarith

private theorem growth_monotone_iterate (hG : good_function_structure_probabilistic_independence_bounds G) {x i b : ℕ} (hx : x ≤ G^[i] b) : G x ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']; exact hG.1 hx

end Growth

section Arith

private theorem condition_monotone_in_parameters {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {t y f : K}
    {g g' : ℕ} {H H' : ℝ} (h : homogeneous_eval_membership_relation F t y g H f) (hg : g ≤ g') (hH : H ≤ H') :
    homogeneous_eval_membership_relation F t y g' H' f := by
  obtain ⟨A, B, hB, hA, h_l1_norm_height, h_remaining_5, h_m_bound, he⟩ := h
  exact ⟨A, B, hB, ⟨hA.1.trans hg, fun i => (hA.2 i).trans hg⟩, h_l1_norm_height.trans hg,
    fun i j => (h_remaining_5 i j).trans hH, fun j => (h_m_bound j).trans hH, he⟩

private theorem sat_mono_in_g {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]
    {𝓑 : witt_polynomial_data F K} {P : F[X][X]} {y : K} {g g' : ℕ} {H : ℝ} (h : basis_structure 𝓑 P y g H) (hg : g ≤ g') :
    basis_structure 𝓑 P y g' H where
  to_multilinear_map := h.to_multilinear_map
  model := h.model
  degree := ⟨h.degree.1.trans hg, fun i => (h.degree.2 i).trans hg⟩
  height_le := h.height_le
  smooth := h.smooth
  integral := h.integral
  integral_inv := h.integral_inv
  card_le := h.card_le.trans hg
  degree_index_bound := fun l => (h.degree_index_bound l).trans hg
  basis := fun l => ⟨condition_monotone_in_parameters (h.basis l).1 hg le_rfl, condition_monotone_in_parameters (h.basis l).2 hg le_rfl⟩
  table := h.table

private theorem monotone_degree_heights_valuations_kahler_3 {τ L : Type} [CommRing L] {w : τ → L} {x : L} {g g' : ℕ}
    (h : bounded_rational_expression g w x) (hg : g ≤ g') : bounded_rational_expression g' w x := by
  obtain ⟨a, b, ha, hb, corollary_Q, he⟩ := h
  have hp : 2 ^ g ≤ 2 ^ g' := Nat.pow_le_pow_right (by norm_num) hg
  exact ⟨a, b, ⟨ha.1.trans hg, ha.2.trans hp⟩, ⟨hb.1.trans hg, hb.2.trans hp⟩, corollary_Q, he⟩

private theorem from_heights_valuations_kahler {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]
    {𝓑 : witt_polynomial_data F K} {y t₀ y₀ : K} {a b H H₁ : ℝ} {O : upper_range_set F K}
    (hT : chain_and_tails_property 𝓑 y t₀ y₀ a H₁ O) (h_approx_bound_10 : ht (valuation_apply_x O t₀) ≤ H) (ha : 1 ≤ a) (hb : 0 ≤ b)
    (hH : 0 ≤ H) (hH₁ : H₁ ≤ b * (1 + H)) (h_h1_nonneg : 0 ≤ H₁) :
    witt_vector_construction 𝓑 y (a * (1 + b + a * (b + 2) + a * (1 + b + a * (b + 2))) * (1 + H)) O := by
  obtain ⟨hD, det_bound_divisibility, -, hmem, hy, h_omega_def_2, hτ, -, -⟩ := hT
  refine ⟨hD, det_bound_divisibility, fun f hf => ⟨hmem f hf, ?_⟩⟩
  set u := 1 + H
  have hu : 1 ≤ u := by linarith
  have nonneg_on_rationals := ht_nonneg_heights_valuations_kahler_3 (valuation_apply_x O 𝓑.t)
  have pderiv_ne_zero := ht_nonneg_heights_valuations_kahler_3 (valuation_apply_x O y)
  have matrix_modular_reduction_p_adic : ht (valuation_apply_x O 𝓑.t) ≤ a * (b + 2) * u := by
    have : 1 + H₁ + ht (valuation_apply_x O t₀) ≤ (b + 2) * u := by nlinarith
    nlinarith
  have valuation_dependent_determinant : ht (valuation_apply_x O y) ≤ a * (1 + b + a * (b + 2)) * u := by
    have : 1 + H₁ + ht (valuation_apply_x O 𝓑.t) ≤ (1 + b + a * (b + 2)) * u := by nlinarith
    nlinarith
  have normalized_projection_continuity : 1 + H₁ + ht (valuation_apply_x O 𝓑.t) + ht (valuation_apply_x O y) ≤
      (1 + b + a * (b + 2) + a * (1 + b + a * (b + 2))) * u := by nlinarith
  have hc1 : 0 ≤ a * (b + 2) := by positivity
  have norm_inv_two_complex_le_one : 0 ≤ a * (1 + b + a * (b + 2)) := by positivity
  rcases hf with rfl | rfl | ⟨l, rfl⟩ | ⟨l, rfl⟩
  · nlinarith
  · nlinarith
  · nlinarith [(h_omega_def_2 l).1]
  · nlinarith [(h_omega_def_2 l).2]

end Arith

private theorem growth_function_bounds_collection {G G' N : ℕ → ℕ} {g k g' b g₂ a γ C₂ c7_nonneg c₆ k₂ K₂ gb h_witness_14 β : ℕ}
    (hG : good_function_structure_probabilistic_independence_bounds G)
    (hL' : ∀ b, G^[99] b ≤ G' b) (hg' : G' (g + k) ≤ g') (hb : b = G g)
    (hg₂ : g₂ = 2 * b + 2 * g_cubed_times_twelve b ^ 2 + 3) (ha : a = G g₂) (hγ : γ = G b)
    (hC₂ : C₂ = a * (1 + b + a * (b + 2) + a * (1 + b + a * (b + 2)))) (h_eq_2 : c7_nonneg = 2 * a * (1 + a))
    (c6_ne_zero_2 : c₆ = γ * a + c7_nonneg * a) (hk₂ : k₂ = 2 * (k + 1) * c₆ * C₂) (hK₂ : K₂ = G (g₂ + k₂))
    (hgb : gb = g₂ + K₂) (h_model_bounded : h_witness_14 = G gb * (1 + K₂ + K₂ * C₂ + 2 * g₂ * C₂))
    (hβ : β = (8 * g₂ ^ 3 + 8) * a) :
    c₆ ≤ G' g ∧ c7_nonneg * (1 + a) * b ≤ G' g ∧ 2 * (k + 1) * c₆ * h_witness_14 ≤ g' ∧
      1 + γ * (1 + K₂) ≤ G' (g + k) ∧
      1 + c7_nonneg * (1 + a + K₂) + c7_nonneg * (1 + a) * b ≤ G' (g + k) ∧ G gb ≤ g' ∧
      β + a + 2 * g₂ * G ((g₂ + 2) ^ 2) + G (gb + N g') ≤ G' (g + k + N g') := by
  subst hb hg₂ ha hγ hC₂ h_eq_2 c6_ne_zero_2 hk₂ hK₂ hgb h_model_bounded hβ
  set b := G g with hb
  set g₂ := 2 * b + 2 * g_cubed_times_twelve b ^ 2 + 3 with hg₂
  set a := G g₂ with ha
  set γ := G b with hγ
  set C₂ := a * (1 + b + a * (b + 2) + a * (1 + b + a * (b + 2))) with hC₂
  set c7_nonneg := 2 * a * (1 + a) with h_eq_2
  set c₆ := γ * a + c7_nonneg * a with c6_ne_zero_2
  set k₂ := 2 * (k + 1) * c₆ * C₂ with hk₂
  set K₂ := G (g₂ + k₂) with hK₂
  set gb := g₂ + K₂ with hgb
  set h_witness_14 := G gb * (1 + K₂ + K₂ * C₂ + 2 * g₂ * C₂) with h_model_bounded
  set β := (8 * g₂ ^ 3 + 8) * a with hβ
  have sum_type_with_bool_pair : b ≤ G^[1] g := le_rfl
  have g_cubed_le_iterate : g_cubed_times_twelve b ≤ G^[13] g := by
    have h2 := product_bound_iterated_growth hG (iterate_growing_fn_exceeds_index hG 12 g) (product_bound_iterated_growth hG (product_bound_iterated_growth hG sum_type_with_bool_pair sum_type_with_bool_pair) sum_type_with_bool_pair)
    calc g_cubed_times_twelve b = 12 * (b * b * b) := by simp only [g_cubed_times_twelve]; ring
      _ ≤ _ := pair_lift_up_equals_zeta hG h2 (by norm_num) le_rfl
  have h_g2_le_iterate : g₂ ≤ G^[17] g := by
    have h2 := sum_bound_iterated_growth hG (sum_bound_iterated_growth hG (product_bound_iterated_growth hG (iterate_growing_fn_exceeds_index hG 2 g) sum_type_with_bool_pair)
      (product_bound_iterated_growth hG (iterate_growing_fn_exceeds_index hG 2 g) (product_bound_iterated_growth hG g_cubed_le_iterate g_cubed_le_iterate))) (iterate_growing_fn_exceeds_index hG 3 g)
    calc g₂ = 2 * b + 2 * (g_cubed_times_twelve b * g_cubed_times_twelve b) + 3 := by rw [hg₂]; ring
      _ ≤ _ := pair_lift_up_equals_zeta hG h2 (by norm_num) le_rfl
  have alternating_form_structure : a ≤ G^[18] g := growth_monotone_iterate hG h_g2_le_iterate
  have h_growth_bound : γ ≤ G^[18] g := pair_lift_up_equals_zeta hG (growth_monotone_iterate hG sum_type_with_bool_pair) (by norm_num) le_rfl
  have c_two_le_g_pow : C₂ ≤ G^[24] g := by
    have h12 := sum_bound_iterated_growth hG (iterate_growing_fn_exceeds_index hG 1 g) sum_type_with_bool_pair
    have hb2 := sum_bound_iterated_growth hG sum_type_with_bool_pair (iterate_growing_fn_exceeds_index hG 2 g)
    have h3 := sum_bound_iterated_growth hG h12 (product_bound_iterated_growth hG alternating_form_structure hb2)
    exact pair_lift_up_equals_zeta hG (product_bound_iterated_growth hG alternating_form_structure (sum_bound_iterated_growth hG h3 (product_bound_iterated_growth hG alternating_form_structure h3))) (by norm_num) le_rfl
  have h_w_le_iterate_g : c7_nonneg ≤ G^[20] g :=
    pair_lift_up_equals_zeta hG (product_bound_iterated_growth hG (product_bound_iterated_growth hG (iterate_growing_fn_exceeds_index hG 2 g) alternating_form_structure) (sum_bound_iterated_growth hG (iterate_growing_fn_exceeds_index hG 1 g) alternating_form_structure))
      (by norm_num) le_rfl
  have h_c6_le_iter : c₆ ≤ G^[22] g :=
    pair_lift_up_equals_zeta hG (sum_bound_iterated_growth hG (product_bound_iterated_growth hG h_growth_bound alternating_form_structure) (product_bound_iterated_growth hG h_w_le_iterate_g alternating_form_structure)) (by norm_num) le_rfl
  have field_extension_approximation : c7_nonneg * (1 + a) * b ≤ G^[22] g :=
    pair_lift_up_equals_zeta hG (product_bound_iterated_growth hG (product_bound_iterated_growth hG h_w_le_iterate_g (sum_bound_iterated_growth hG (iterate_growing_fn_exceeds_index hG 1 g) alternating_form_structure)) sum_type_with_bool_pair) (by norm_num) le_rfl
  have from_membership : k + 1 ≤ G^[2] (g + k) :=
    pair_lift_up_equals_zeta hG (sum_bound_iterated_growth hG ((iterate_growing_fn_monotone_input hG 0 (g + k)).trans' (by omega : k ≤ g + k))
      (iterate_growing_fn_exceeds_index hG 1 (g + k))) (by norm_num) le_rfl
  have h_k2_le_iterate : k₂ ≤ G^[30] (g + k) := by
    have h := product_bound_iterated_growth hG (product_bound_iterated_growth hG (product_bound_iterated_growth hG (iterate_growing_fn_exceeds_index hG 2 (g + k)) from_membership)
      (pair_lift_up_equals_zeta hG h_c6_le_iter le_rfl (by omega))) (pair_lift_up_equals_zeta hG c_two_le_g_pow le_rfl (by omega))
    exact pair_lift_up_equals_zeta hG h (by norm_num) le_rfl
  have h_lower_bound_3 : K₂ ≤ G^[32] (g + k) :=
    pair_lift_up_equals_zeta hG (growth_monotone_iterate hG (sum_bound_iterated_growth hG (pair_lift_up_equals_zeta hG h_g2_le_iterate le_rfl (by omega)) h_k2_le_iterate)) (by norm_num) le_rfl
  have w_growth_bound : gb ≤ G^[33] (g + k) := pair_lift_up_equals_zeta hG (sum_bound_iterated_growth hG (pair_lift_up_equals_zeta hG h_g2_le_iterate le_rfl (by omega)) h_lower_bound_3)
    (by norm_num) le_rfl
  have iterate_bound_4 : h_witness_14 ≤ G^[40] (g + k) := by
    have h_lambda := pair_lift_up_equals_zeta hG c_two_le_g_pow le_rfl (by omega : g ≤ g + k)
    have lift_up_eq_zeta := pair_lift_up_equals_zeta hG h_g2_le_iterate le_rfl (by omega : g ≤ g + k)
    have h := product_bound_iterated_growth hG (growth_monotone_iterate hG w_growth_bound) (sum_bound_iterated_growth hG (sum_bound_iterated_growth hG
      (sum_bound_iterated_growth hG (iterate_growing_fn_exceeds_index hG 1 (g + k)) h_lower_bound_3)
      (product_bound_iterated_growth hG h_lower_bound_3 h_lambda)) (product_bound_iterated_growth hG (product_bound_iterated_growth hG (iterate_growing_fn_exceeds_index hG 2 (g + k)) lift_up_eq_zeta) h_lambda))
    exact pair_lift_up_equals_zeta hG h (by norm_num) le_rfl
  have A1 : c₆ ≤ G' g := (pair_lift_up_equals_zeta hG h_c6_le_iter (by norm_num) le_rfl).trans (hL' g)
  have lift_bound_2 : c7_nonneg * (1 + a) * b ≤ G' g := (pair_lift_up_equals_zeta hG field_extension_approximation (by norm_num) le_rfl).trans (hL' g)
  have A2 : 2 * (k + 1) * c₆ * h_witness_14 ≤ g' := by
    have h := product_bound_iterated_growth hG (product_bound_iterated_growth hG (product_bound_iterated_growth hG (iterate_growing_fn_exceeds_index hG 2 (g + k)) from_membership)
      (pair_lift_up_equals_zeta hG h_c6_le_iter le_rfl (by omega))) iterate_bound_4
    exact ((pair_lift_up_equals_zeta hG h (by norm_num) le_rfl).trans (hL' _)).trans hg'
  have coeff_map_ideal_image : 1 + γ * (1 + K₂) ≤ G' (g + k) := by
    have h := sum_bound_iterated_growth hG (iterate_growing_fn_exceeds_index hG 1 (g + k)) (product_bound_iterated_growth hG (pair_lift_up_equals_zeta hG h_growth_bound le_rfl (by omega))
      (sum_bound_iterated_growth hG (iterate_growing_fn_exceeds_index hG 1 (g + k)) h_lower_bound_3))
    exact (pair_lift_up_equals_zeta hG h (by norm_num) le_rfl).trans (hL' _)
  have h_growth_lower_bound : 1 + c7_nonneg * (1 + a + K₂) + c7_nonneg * (1 + a) * b ≤ G' (g + k) := by
    have hc := pair_lift_up_equals_zeta hG h_w_le_iterate_g le_rfl (by omega : g ≤ g + k)
    have ha' := pair_lift_up_equals_zeta hG alternating_form_structure le_rfl (by omega : g ≤ g + k)
    have h := sum_bound_iterated_growth hG (sum_bound_iterated_growth hG (iterate_growing_fn_exceeds_index hG 1 (g + k)) (product_bound_iterated_growth hG hc
      (sum_bound_iterated_growth hG (sum_bound_iterated_growth hG (iterate_growing_fn_exceeds_index hG 1 (g + k)) ha') h_lower_bound_3))) (pair_lift_up_equals_zeta hG field_extension_approximation le_rfl (by omega))
    exact (pair_lift_up_equals_zeta hG h (by norm_num) le_rfl).trans (hL' _)
  have homogeneous_ideal_membership : G gb ≤ g' := ((pair_lift_up_equals_zeta hG (growth_monotone_iterate hG w_growth_bound) (by norm_num) le_rfl).trans (hL' _)).trans hg'
  have etale_subring_valuation : β + a + 2 * g₂ * G ((g₂ + 2) ^ 2) + G (gb + N g') ≤ G' (g + k + N g') := by
    have hx : g ≤ g + k + N g' := by omega
    have lift_up_eq_zeta := pair_lift_up_equals_zeta hG h_g2_le_iterate le_rfl hx
    have ha' := pair_lift_up_equals_zeta hG alternating_form_structure le_rfl hx
    have hβ' : β ≤ G^[22] (g + k + N g') := by
      have h := product_bound_iterated_growth hG (sum_bound_iterated_growth hG
        (product_bound_iterated_growth hG (iterate_growing_fn_exceeds_index hG 8 _) (product_bound_iterated_growth hG (product_bound_iterated_growth hG lift_up_eq_zeta lift_up_eq_zeta) lift_up_eq_zeta))
        (iterate_growing_fn_exceeds_index hG 8 _)) ha'
      calc β = (8 * (g₂ * g₂ * g₂) + 8) * a := by rw [hβ]; ring
        _ ≤ _ := pair_lift_up_equals_zeta hG h (by norm_num) le_rfl
    have hsq : (g₂ + 2) ^ 2 ≤ G^[20] (g + k + N g') := by
      have h := product_bound_iterated_growth hG (sum_bound_iterated_growth hG lift_up_eq_zeta (iterate_growing_fn_exceeds_index hG 2 _)) (sum_bound_iterated_growth hG lift_up_eq_zeta (iterate_growing_fn_exceeds_index hG 2 _))
      calc (g₂ + 2) ^ 2 = (g₂ + 2) * (g₂ + 2) := sq _
        _ ≤ _ := pair_lift_up_equals_zeta hG h (by norm_num) le_rfl
    have hN : N g' ≤ G^[0] (g + k + N g') := by simp
    have h := sum_bound_iterated_growth hG (sum_bound_iterated_growth hG (sum_bound_iterated_growth hG hβ' ha') (product_bound_iterated_growth hG (product_bound_iterated_growth hG (iterate_growing_fn_exceeds_index hG 2 _) lift_up_eq_zeta)
      (growth_monotone_iterate hG hsq))) (growth_monotone_iterate hG (sum_bound_iterated_growth hG (pair_lift_up_equals_zeta hG w_growth_bound le_rfl (by omega)) hN))
    exact (pair_lift_up_equals_zeta hG h (by norm_num) le_rfl).trans (hL' _)
  exact ⟨A1, lift_bound_2, A2, coeff_map_ideal_image, h_growth_lower_bound, homogeneous_ideal_membership, etale_subring_valuation⟩

private theorem final_inequality_chain_heights_valuations_kahler
    {a γ Gg h_witness_14 c₆ c7_nonneg K₂ k₂ C₂ b g₂ h_nonneg_19 k g' H hgt H₁ H₂ S true_side_finset nonneg_val E h_upper_bound h_bound_33 hP' τ w
    tt indexed_scalar_family : ℝ} (ha : 1 ≤ a) (hγ : 0 ≤ γ) (hK₂ : 0 ≤ K₂) (hC₂ : 0 ≤ C₂) (hb : 0 ≤ b)
    (h_nonneg_2 : 0 ≤ h_nonneg_19) (hk : 0 ≤ k) (hg' : 0 ≤ g') (hp0 : 0 ≤ hgt) (hH : hgt ≤ H)
    (h_nonneg_15 : 0 ≤ nonneg_val) (hS0 : 0 ≤ S)
    (h_k2_eq : k₂ = 2 * (k + 1) * c₆ * C₂) (h_eq_4 : h_witness_14 = h_nonneg_19 * (1 + K₂ + K₂ * C₂ + 2 * g₂ * C₂))
    (eq_3_x : c7_nonneg = 2 * a * (1 + a)) (gamma_a_le_c6 : γ * a ≤ c₆) (scaled_a_bound : c7_nonneg * a ≤ c₆)
    (A1 : c₆ ≤ h_upper_bound) (lift_bound_2 : c7_nonneg * (1 + a) * b ≤ h_upper_bound) (A2 : 2 * (k + 1) * c₆ * h_witness_14 ≤ g')
    (coeff_map_ideal_image : 1 + γ * (1 + K₂) ≤ h_bound_33) (h_growth_lower_bound : 1 + c7_nonneg * (1 + a + K₂) + c7_nonneg * (1 + a) * b ≤ h_bound_33)
    (hE : H / (k + 1) + h_upper_bound * nonneg_val + h_bound_33 ≤ E) (h1_eq_b_times : H₁ = b * (1 + hgt)) (h_height_eq : H₂ = C₂ * (1 + H))
    (hS : S ≤ g₂ * (2 * H₂)) (true_side_finset_eq : true_side_finset = h_nonneg_19 * (1 + K₂ * (1 + H₂) + S) / (g' + 1) + nonneg_val)
    (h_bound_27 : hP' ≤ Gg * (1 + (a * (true_side_finset + H₂ / (k₂ + 1)) + K₂))) (h_gg_le_gamma : Gg ≤ γ)
    (hτ : τ ≤ a * (1 + H₁ + true_side_finset + H₂ / (k₂ + 1)) + K₂) (hw : w ≤ a * (1 + H₁ + τ))
    (h_norm_sq_nonneg : tt ≤ a * (1 + H₁ + τ + w)) (h_eval_pair : indexed_scalar_family ≤ a * (1 + H₁ + τ + w)) :
    hP' ≤ E ∧ tt + indexed_scalar_family ≤ h_upper_bound * hgt + E := by
  have h_alg_indep_apply : 0 ≤ H := hp0.trans hH
  set u := 1 + H with hu
  have hu1 : 1 ≤ u := by linarith
  have hu0 : 0 ≤ u := by linarith
  have h2_nonneg : 0 ≤ H₂ := by rw [h_height_eq]; positivity
  have h_h1_nonneg : 0 ≤ H₁ := by rw [h1_eq_b_times]; positivity
  have h_c6_nonneg : 0 ≤ c₆ := (mul_nonneg hγ (by linarith)).trans gamma_a_le_c6
  have k_pos_2 : 0 < k + 1 := by linarith
  have hX : h_nonneg_19 * (1 + K₂ * (1 + H₂) + S) ≤ h_witness_14 * u := by
    have e1 : K₂ * (1 + H₂) ≤ K₂ * u + K₂ * C₂ * u := by
      have := mul_le_mul_of_nonneg_left hu1 hK₂
      rw [h_height_eq]; linarith
    have eval_rename_sum_inr_eq_aeval_map : 1 + K₂ * (1 + H₂) + S ≤ (1 + K₂ + K₂ * C₂ + 2 * g₂ * C₂) * u := by
      rw [h_height_eq] at hS; linarith
    rw [h_eq_4, mul_assoc]
    exact mul_le_mul_of_nonneg_left eval_rename_sum_inr_eq_aeval_map h_nonneg_2
  have true_side_bound : true_side_finset ≤ h_witness_14 * u / (g' + 1) + nonneg_val := by
    have := div_le_div_of_nonneg_right hX (show (0 : ℝ) ≤ g' + 1 by linarith)
    rw [true_side_finset_eq]; linarith
  have h_nonneg_side : 0 ≤ true_side_finset := by rw [true_side_finset_eq]; positivity
  have degree_le_x : c₆ * (H₂ / (k₂ + 1)) ≤ u / (2 * (k + 1)) := by
    have h_k2_nonneg : 0 ≤ k₂ := by rw [h_k2_eq]; positivity
    have e : c₆ * (H₂ / (k₂ + 1)) = c₆ * C₂ * u / (k₂ + 1) := by rw [h_height_eq]; ring
    rw [e, div_le_div_iff₀ (by linarith) (by positivity), h_k2_eq]
    linarith
  have hgg : c₆ * (h_witness_14 * u / (g' + 1)) ≤ u / (2 * (k + 1)) := by
    have e : c₆ * (h_witness_14 * u / (g' + 1)) = c₆ * h_witness_14 * u / (g' + 1) := by ring
    have h := mul_le_mul_of_nonneg_left A2 hu0
    rw [e, div_le_div_iff₀ (by linarith) (by positivity)]
    linarith
  have pow_le_t : u / (k + 1) ≤ H / (k + 1) + 1 := by
    rw [hu, add_div]
    have : 1 / (k + 1) ≤ 1 := by rw [div_le_one k_pos_2]; linarith
    linarith
  have half_r_s_eq : u / (2 * (k + 1)) + u / (2 * (k + 1)) = u / (k + 1) := by field_simp; ring
  have h_w_nonneg : 0 ≤ true_side_finset + H₂ / (k₂ + 1) := by
    have h_k2_nonneg : 0 ≤ k₂ := by rw [h_k2_eq]; positivity
    positivity
  have h_finset_bound_2 : c₆ * (true_side_finset + H₂ / (k₂ + 1)) ≤ H / (k + 1) + 1 + h_upper_bound * nonneg_val := by
    have e1 : c₆ * true_side_finset ≤ c₆ * (h_witness_14 * u / (g' + 1)) + c₆ * nonneg_val := by
      rw [← mul_add]; exact mul_le_mul_of_nonneg_left true_side_bound h_c6_nonneg
    have e2 : c₆ * nonneg_val ≤ h_upper_bound * nonneg_val := mul_le_mul_of_nonneg_right A1 h_nonneg_15
    rw [mul_add]; linarith
  constructor
  · have hB0 : 0 ≤ 1 + (a * (true_side_finset + H₂ / (k₂ + 1)) + K₂) := by
      have := mul_nonneg (by linarith : (0 : ℝ) ≤ a) h_w_nonneg
      linarith
    have e1 : hP' ≤ γ * (1 + (a * (true_side_finset + H₂ / (k₂ + 1)) + K₂)) :=
      h_bound_27.trans (mul_le_mul_of_nonneg_right h_gg_le_gamma hB0)
    have eval_rename_sum_inr_eq_aeval_map : γ * a * (true_side_finset + H₂ / (k₂ + 1)) ≤ c₆ * (true_side_finset + H₂ / (k₂ + 1)) :=
      mul_le_mul_of_nonneg_right gamma_a_le_c6 h_w_nonneg
    have bounded_rational_projection_from_linear_map : γ * (1 + (a * (true_side_finset + H₂ / (k₂ + 1)) + K₂)) =
        γ * (1 + K₂) + γ * a * (true_side_finset + H₂ / (k₂ + 1)) := by ring
    linarith
  · have nonneg_weight : 0 ≤ c7_nonneg := by rw [eq_3_x]; positivity
    have e1 : tt + indexed_scalar_family ≤ c7_nonneg * (1 + H₁ + τ) := by
      have eval_rename_sum_inr_eq_aeval_map : 2 * a * (1 + H₁  + τ + w) ≤ 2 * a * (1 + H₁ + τ + a * (1 + H₁ + τ)) := by gcongr
      have bounded_height_and_index_main_implication : 2 * a * (1 + H₁  + τ + a * (1 + H₁ + τ)) = c7_nonneg * (1 + H₁ + τ) := by rw [eq_3_x]; ring
      linarith
    have bounded_rational_projection_from_linear_map : c7_nonneg * (1 + H₁ + τ) ≤ c7_nonneg * (1 + H₁ + (a * (1 + H₁ + true_side_finset + H₂ / (k₂ + 1)) + K₂)) :=
      mul_le_mul_of_nonneg_left       (by linarith) nonneg_weight
    have nonzero_weight_existence_main_implication_chains_2 : c7_nonneg * a * (true_side_finset + H₂ / (k₂ + 1)) ≤ c₆ * (true_side_finset + H₂ / (k₂ + 1)) :=
      mul_le_mul_of_nonneg_right      scaled_a_bound h_w_nonneg
    have bilinear_vanishing_main_implication : c7_nonneg * (1 + a) * b * hgt ≤ h_upper_bound * hgt := mul_le_mul_of_nonneg_right lift_bound_2 hp0
    have frame_e1_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant : c7_nonneg * (1 + H₁ + (a * (1 + H₁ + true_side_finset + H₂ / (k₂ + 1)) + K₂)) =
        c7_nonneg * (1 + a + K₂) + c7_nonneg * (1 + a) * b + c7_nonneg * (1 + a) * b * hgt +
          c7_nonneg * a * (true_side_finset + H₂ / (k₂ + 1)) := by rw [h1_eq_b_times]; ring
    linarith

theorem main_theorem_heights_valuations_kahler_4 : lift_preserves_prop_c_heights_valuations_kahler := by
  intro h_approximation formally_smooth h_one_le_prod G G' hL h_mem_4 matrix_step_data h_approximation_4 h_surj_6 hNM N Q err h_witness_33 F K _ _ _ _ P t y g k g' H E T
    hC hgen hM total_coeff_degree h_height_bound_15 mult_eval_graded_ideal hg' hQ hcard hE
  classical
  have hG : good_function_structure_probabilistic_independence_bounds G := hL.1
  have hL' : ∀ b, G^[99] b ≤ G' b := hL.2
  obtain ⟨𝓑, P₁, y₁, hS₁, ht₀, hy₀⟩ := matrix_step_data F K P t y g (max_coeff_nat_abs P) hC hM total_coeff_degree le_rfl
  have hP0 : 0 ≤ max_coeff_nat_abs P := nonneg_approximation_height_valuation P
  have h_alg_indep_apply : 0 ≤ H := hP0.trans h_height_bound_15
  obtain ⟨-, -, h_bound_23, -, -⟩ := formally_smooth F K 𝓑
  set b := G g with hb
  set r := b + 2 * g_cubed_times_twelve b ^ 2 + 2 with hr
  set g₂ := 2 * b + 2 * g_cubed_times_twelve b ^ 2 + 3 with hg₂
  set a := G g₂ with ha
  set γ := G b with hγ
  set C₂ := a * (1 + b + a * (b + 2) + a * (1 + b + a * (b + 2))) with hC₂
  set c7_nonneg := 2 * a * (1 + a) with h_eq_2
  set c₆ := γ * a + c7_nonneg * a with c6_ne_zero_2
  set k₂ := 2 * (k + 1) * c₆ * C₂ with hk₂
  set K₂ := G (g₂ + k₂) with hK₂
  set gb := g₂ + K₂ with hgb
  set h_witness_14 := G gb * (1 + K₂ + K₂ * C₂ + 2 * g₂ * C₂) with h_model_bounded
  set β := (8 * g₂ ^ 3 + 8) * a with hβ
  have base_change_poly : kaehler_differential_rank F K ≤ b := h_bound_23.trans hS₁.card_le
  have hb1 : 1 ≤ b := (Nat.zero_le g).trans_lt (iterate_strictly_increasing_iterate_growth_and_height_nonneg hG g)
  have imaginary_part_inequality : 1 ≤ a := (Nat.zero_le g₂).trans_lt (iterate_strictly_increasing_iterate_growth_and_height_nonneg hG g₂)
  have h_group_action_le : b ≤ g₂ := by omega
  obtain ⟨A1, lift_bound_2, A2, coeff_map_ideal_image, h_growth_lower_bound, homogeneous_ideal_membership, etale_subring_valuation⟩ := growth_function_bounds_collection (N := N) (g' := g') hG hL' hg' hb hg₂ ha hγ
    hC₂ h_eq_2
    c6_ne_zero_2 hk₂ hK₂ hgb h_model_bounded hβ
  have hS₂ : basis_structure 𝓑 P₁ y₁ g₂ ((b : ℝ) * (1 + max_coeff_nat_abs P)) := sat_mono_in_g hS₁ h_group_action_le
  obtain ⟨submodule_bound_def, volume_zero, h_cong_lift⟩ := exists_few_bad_valuations h_approximation h_mem_4 hC hS₂ (condition_monotone_in_parameters ht₀ h_group_action_le le_rfl)
    (condition_monotone_in_parameters hy₀ h_group_action_le le_rfl) hM.transcendental imaginary_part_inequality
  have h_axiomatic_witness : submodule_bound_def.encard ≤ ((β : ℕ) : ℕ∞) := volume_zero
  set H₁ : ℝ := (b : ℝ) * (1 + max_coeff_nat_abs P) with hH₁
  set u : ℝ := 1 + H with hu
  set H₂ : ℝ := (C₂ : ℝ) * u with hH₂
  have hu1 : 1 ≤ u := by linarith
  have h_h1_nonneg : 0 ≤ H₁ := by positivity
  have h1_le_bu : H₁ ≤ b * u := by rw [hH₁, hu]; gcongr
  have b_le_c_two : b ≤ C₂ := by
    calc b ≤ 1 + b + a * (b + 2) + a * (1 + b + a * (b + 2)) := by omega
      _ ≤ C₂ := Nat.le_mul_of_pos_left _ imaginary_part_inequality
  have h2_nonneg : 0 ≤ H₂ := by positivity
  have h_h1_le_h2 : H₁ ≤ H₂ := h1_le_bu.trans (by rw [hH₂]; gcongr)
  have fixed_element_is_scalar : ∀ O ∈ T \ submodule_bound_def, witt_vector_construction 𝓑 y₁ H₂ O := fun O hO => by
    have h := from_heights_valuations_kahler (h_cong_lift O hO.2) (mult_eval_graded_ideal O hO.1) (by exact_mod_cast imaginary_part_inequality) (by positivity) h_alg_indep_apply
      h1_le_bu h_h1_nonneg
    convert h using 1
    rw [hH₂, hC₂]
    push_cast
    ring
  have h_bound_18 : β + 2 * g₂ * G ((g₂ + 2) ^ 2) ≤ G' (g + k + N g') := by
    linarith [etale_subring_valuation, Nat.zero_le (G (gb + N g'))]
  have beta_bound : β + (a + G (gb + N g')) ≤ G' (g + k + N g') := by
    linarith [etale_subring_valuation, Nat.zero_le (2 * g₂ * G ((g₂ + 2) ^ 2))]
  have analytic_approx : ((2 * g₂ * G ((g₂ + 2) ^ 2) : ℕ) : ℕ∞) < (T \ submodule_bound_def).encard :=
    encard_set_difference_bound h_axiomatic_witness hcard h_bound_18
  obtain ⟨q, h_q_exists_3, prime_avoid_divisibility⟩ := pigeonhole_valuation_tuple h_approximation formally_smooth h_mem_4 hS₂ (T \ submodule_bound_def)
    (fun O hO => (h_cong_lift O hO.2).2.2.2.1) (fun O hO => (h_cong_lift O hO.2).2.2.1) analytic_approx
  obtain ⟨a₀, a₁, ha01⟩ := Fintype.exists_pair_of_one_lt_card
    (show 1 < Fintype.card 𝓑.witt_polynomial_data_index_type by omega)
  obtain ⟨divisibility_constraints_full⟩ := h_one_le_prod F K hC 𝓑.D (𝓑.witt_polynomial_data_index_type ⊕ Option (𝓑.witt_polynomial_data_index_type ⊕ Fin r))
  let j : 𝓑.witt_polynomial_data_index_type ↪ Option (𝓑.witt_polynomial_data_index_type ⊕ Fin r) :=
    ⟨fun c => some (Sum.inl c), fun c c' h => by simpa using h⟩
  have ho : (none : Option (𝓑.witt_polynomial_data_index_type ⊕ Fin r)) ∉ Set.range j := by
    rintro ⟨c, hc⟩
    simp [j] at hc
  have card_option_le : Fintype.card (Option (𝓑.witt_polynomial_data_index_type ⊕ Fin r)) = Fintype.card 𝓑.witt_polynomial_data_index_type + r + 1 := by
    simp [Fintype.card_option, Fintype.card_sum]
  have h_card_bound_28 : Fintype.card (Option (𝓑.witt_polynomial_data_index_type ⊕ Fin r)) ≤ g₂ := by
    rw [card_option_le]; have := hS₁.card_le; omega
  obtain ⟨n, Φ, 𝒰, S, Ξ, h_dense_subspace, B, nonnegativity_bound, hΦ, h𝒰, hSc, h_stabilizer_3, dominates_image_bound, h_extra_4, hB, hfin⟩ :=
    h_surj_6 F K 𝓑 P₁ y₁ g₂ k₂ H₁ H₂ q (Option (𝓑.witt_polynomial_data_index_type ⊕ Fin r)) divisibility_constraints_full j none a₀ a₁ hS₂ h_h1_le_h2
      (fun c => fixed_element_is_scalar _ (h_q_exists_3 c)) prime_avoid_divisibility h_card_bound_28 ho ha01
  have not_in_iterated_tower : (((a + G (gb + N g')) : ℕ) : ℕ∞) < (T \ submodule_bound_def).encard :=
    encard_set_difference_bound h_axiomatic_witness hcard beta_bound
  have iterated_tower_bounds_2 : ((G (gb + N g') : ℕ) : ℕ∞) < ((T \ submodule_bound_def) \ B).encard :=
    encard_set_difference_bound (show B.encard ≤ ((a : ℕ) : ℕ∞) from hB) not_in_iterated_tower le_rfl
  have h_k2_ge_one : 1 ≤ K₂ := (Nat.zero_le _).trans_lt (iterate_strictly_increasing_iterate_growth_and_height_nonneg hG _)
  have h2_bound : H₂ ≤ (K₂ : ℝ) * (1 + H₂) := by
    have : (1 : ℝ) ≤ K₂ := by exact_mod_cast h_k2_ge_one
    nlinarith
  obtain ⟨x, z, hx, h_eval_eq_5, h_mem_u, h_j_bound_2⟩ :=
    h_approximation_4 N Q err h_witness_33 F K P₁ 𝓑.t y₁ 𝓑.D gb g' ((K₂ : ℝ) * (1 + H₂))
    𝓑.witt_polynomial_data_index_type (Option (𝓑.witt_polynomial_data_index_type ⊕ Fin r)) (Fin n) divisibility_constraints_full q Φ 𝒰 S ((T \ submodule_bound_def) \ B) hS₂.model 𝓑.det_t_eq_one
    ⟨hS₂.degree.1.trans (by omega), fun i => (hS₂.degree.2 i).trans (by omega)⟩
    (hS₂.height_le.trans (h_h1_le_h2.trans h2_bound)) (fun c => (fixed_element_is_scalar _ (h_q_exists_3 c)).1)
    (by rw [Fintype.card_fin]; omega) (fun f => condition_monotone_in_parameters (hΦ f) (by omega) le_rfl)
    (fun w hw => ⟨(h𝒰 w hw).1, monotone_degree_heights_valuations_kahler_3 (h𝒰 w hw).2 (by omega)⟩) (fun c hc => hSc c hc) homogeneous_ideal_membership hQ iterated_tower_bounds_2
  set nonneg_val := max 0 (err g' (finrank ℚ F) (Real.log |(discr F : ℝ)|)) with h_nonneg_15
  have h_nonneg_9 : 0 ≤ nonneg_val := le_max_left _ _
  have h_valuation_bound_4 : 0 ≤ ∑ i, (ht (valuation_apply_x (x i) 𝓑.t) + ht (valuation_apply_x (x i) y₁)) :=
    Finset.sum_nonneg fun i _ => add_nonneg (ht_nonneg_heights_valuations_kahler_3 _) (ht_nonneg_heights_valuations_kahler_3 _)
  set true_side_finset : ℝ := (G gb : ℝ) *
    (1 + K₂ * (1 + H₂) + ∑ i, (ht (valuation_apply_x (x i) 𝓑.t) + ht (valuation_apply_x (x i) y₁))) /
    (g' + 1) + nonneg_val with h_trans
  have h_nonneg_side : 0 ≤ true_side_finset := by positivity
  obtain ⟨ht_bound, det_bound_divisibility, le_mul_of_one, h_prod_bound⟩ := hfin x z true_side_finset h_nonneg_side
    (fun i => ⟨(hx i).1.2, fixed_element_is_scalar _ (hx i).1.1, (hx i).2.1⟩) h_eval_eq_5 h_mem_u
    (h_j_bound_2 Ξ h_stabilizer_3 fun i w hw => h_extra_4 i w (Or.inl hw))
    (h_j_bound_2 h_dense_subspace dominates_image_bound fun i w hw => h_extra_4 i w (Or.inr hw))
  have h_vec_mul_zero_2 : kaehler_differential_rank F K + 2 * g_cubed_times_twelve (kaehler_differential_rank F K) ^ 2 + 2 ≤
      Fintype.card (Option (𝓑.witt_polynomial_data_index_type ⊕ Fin r)) := by
    have h1 : g_cubed_times_twelve (kaehler_differential_rank F K) ≤ g_cubed_times_twelve b := by
      simp only [g_cubed_times_twelve]; gcongr
    have h2 : g_cubed_times_twelve (kaehler_differential_rank F K) ^ 2 ≤ g_cubed_times_twelve b ^ 2 := Nat.pow_le_pow_left h1 2
    rw [card_option_le]; omega
  obtain ⟨P', t', y', h_j_related, h_deriv_degree_le, h_last_5⟩ :=
    hNM F K 𝓑 y₁ H₂ _ q (Option (𝓑.witt_polynomial_data_index_type ⊕ Fin r)) divisibility_constraints_full j none a₀ a₁
    x z hC hS₂.smooth ho h_vec_mul_zero_2 (fun i => fixed_element_is_scalar _ (hx i).1.1) h_eval_eq_5 det_bound_divisibility le_mul_of_one h_prod_bound
  have hsx : ∑ i, (ht (valuation_apply_x (x i) 𝓑.t) + ht (valuation_apply_x (x i) y₁)) ≤ g₂ * (2 * H₂) := by
    calc ∑ i, (ht (valuation_apply_x (x i) 𝓑.t) + ht (valuation_apply_x (x i) y₁))
        ≤ ∑ _i : Option (𝓑.witt_polynomial_data_index_type ⊕ Fin r), 2 * H₂ := Finset.sum_le_sum fun i _ => by
          have hp := fixed_element_is_scalar _ (hx i).1.1
          linarith [(hp.2.2 𝓑.t (Or.inl rfl)).2, (hp.2.2 y₁ (Or.inr (Or.inl rfl))).2]
      _ = Fintype.card (Option (𝓑.witt_polynomial_data_index_type ⊕ Fin r)) * (2 * H₂) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ g₂ * (2 * H₂) := mul_le_mul_of_nonneg_right (by exact_mod_cast h_card_bound_28) (by positivity)
  obtain ⟨-, -, -, -, hy1, -, -, b_eq_max_one, h_residual_2⟩ := h_cong_lift (x none) (hx none).1.1.2
  obtain ⟨e1, e2⟩ := final_inequality_chain_heights_valuations_kahler (a := a) (γ := γ) (Gg := G (kaehler_differential_rank F K)) (h_witness_14 := h_witness_14) (c₆ := c₆)
    (c7_nonneg := c7_nonneg)
    (K₂ := K₂) (k₂ := k₂) (C₂ := C₂) (b := b) (g₂ := g₂) (h_nonneg_19 := G gb) (k := k) (g' := g')
    (h_upper_bound := G' g) (h_bound_33 := G' (g + k)) (by exact_mod_cast imaginary_part_inequality) (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    hP0 h_height_bound_15 h_nonneg_9 h_valuation_bound_4
    (by rw [hk₂]; push_cast; ring) (by rw [h_model_bounded]; push_cast; ring) (by rw [h_eq_2]; push_cast; ring)
    (by exact_mod_cast (show γ * a ≤ c₆ by omega)) (by exact_mod_cast (show c7_nonneg * a ≤ c₆ by omega))
    (by exact_mod_cast A1) (by exact_mod_cast lift_bound_2) (by exact_mod_cast A2) (by exact_mod_cast coeff_map_ideal_image)
    (by exact_mod_cast h_growth_lower_bound) hE rfl rfl hsx rfl h_last_5 (by exact_mod_cast hG.1 base_change_poly) (ht_bound none) hy1
    b_eq_max_one h_residual_2
  exact ⟨⟨P', t', y', h_j_related, h_deriv_degree_le, e1⟩, x none, (hx none).1.1.1, e2⟩

end valuation_height_bounds_4.heights_valuations_kahler
