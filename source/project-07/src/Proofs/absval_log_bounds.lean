module
public import Proofs.height_valuation_lift_bounds
public import Proofs.schwarz_lemma_heights
public import Proofs.pairing_cross_ratio
public import Proofs.valuation_ring_finite_places
public import Proofs.slack_variable_bounds

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.heights_valuations_kahler.absval_log_bounds
open NumberField Module Polynomial IntermediateField bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding diophantine_approximation_height_bounds valuation_height_bounds_4.heights_valuations_kahler Finset

theorem absval_log_mul {F : Type} [Field F] (w : AbsoluteValue F ℝ) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    Real.log (w (x * y)) = Real.log (w x) + Real.log (w y) := by
  rw [map_mul, Real.log_mul ((w.ne_zero_iff).2 hx) ((w.ne_zero_iff).2 hy)]

theorem absval_log_div {F : Type} [Field F] (w : AbsoluteValue F ℝ) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    Real.log (w (x / y)) = Real.log (w x) - Real.log (w y) := by
  rw [map_div₀, Real.log_div ((w.ne_zero_iff).2 hx) ((w.ne_zero_iff).2 hy)]

theorem absval_log_pow {F : Type} [Field F] (w : AbsoluteValue F ℝ) (x : F) (n : ℕ) :
    Real.log (w (x ^ n)) = n * Real.log (w x) := by
  rw [map_pow, Real.log_pow]

theorem nonarchimedean_sum_le_max_absval_log_bounds {F : Type} [Field F] (w : AbsoluteValue F ℝ) (hw : IsNonarchimedean w)
    {A : Type} [Fintype A] [Nonempty A] (f : A → F) : ∃ b, w (∑ a, f a) ≤ w (f b) := by
  classical
  obtain ⟨b, -, hb⟩ := Finset.exists_max_image Finset.univ (fun a => w (f a)) Finset.univ_nonempty
  refine ⟨b, ?_⟩
  have key : ∀ t : Finset A, w (∑ a ∈ t, f a) ≤ w (f b) := by
    intro t
    induction t using Finset.induction_on with
    | empty => simp
    | insert i t hi ih =>
      rw [Finset.sum_insert hi]
      exact (hw _ _).trans (max_le (hb i (Finset.mem_univ i)) ih)
  exact key Finset.univ

theorem nonarchimedean_scaled_sum_pow_bound {F : Type} [Field F] (w : AbsoluteValue F ℝ) (hw : IsNonarchimedean w) {A : Type}
    [Fintype A] [Nonempty A] (color_branch_selection : F) (derivation_lift_to_poly vec : A → F) (m : ℕ) (P μ : ℝ) (hμ : 0 ≤ μ)
    (hc : ∀ b, w (color_branch_selection * derivation_lift_to_poly b ^ m) ≤ P) (discrete_gaussian_lattice : ∀ b, w (vec b) ≤ μ) :
    w (color_branch_selection * (∑ b, derivation_lift_to_poly b * vec b) ^ m) ≤ P * μ ^ m := by
  obtain ⟨b, hb⟩ := nonarchimedean_sum_le_max_absval_log_bounds w hw fun b => derivation_lift_to_poly b * vec b
  have h1 : w (∑ b, derivation_lift_to_poly b * vec b) ≤ w (derivation_lift_to_poly b) * μ :=
    hb.trans (by rw [map_mul]; exact mul_le_mul_of_nonneg_left (discrete_gaussian_lattice b) (by positivity))
  calc w (color_branch_selection * (∑ b, derivation_lift_to_poly b * vec b) ^ m) = w color_branch_selection * w (∑ b, derivation_lift_to_poly b * vec b) ^ m := by rw [map_mul, map_pow]
    _ ≤ w color_branch_selection * (w (derivation_lift_to_poly b) * μ) ^ m := by gcongr
    _ = w (color_branch_selection * derivation_lift_to_poly b ^ m) * μ ^ m := by rw [map_mul, map_pow, mul_pow, mul_assoc]
    _ ≤ P * μ ^ m := by gcongr; exact hc b

theorem absval_exp_bound_from_log {F : Type} [Field F] (w : AbsoluteValue F ℝ) {color_branch_selection x : F} (hc : color_branch_selection ≠ 0) {m : ℕ}
    (hm : 0 < m) {P R : ℝ} (h : w (color_branch_selection * x ^ m) ≤ P) (hPR : Real.log P ≤ R) :
    w x ≤ Real.exp ((R - Real.log (w color_branch_selection)) / m) := by
  by_cases hx : x = 0
  · rw [hx, map_zero]; exact (Real.exp_pos _).le
  have hpos : 0 < w (color_branch_selection * x ^ m) := (AbsoluteValue.pos_iff w).2 (mul_ne_zero hc (pow_ne_zero _ hx))
  have hl := (Real.log_le_log hpos h).trans hPR
  rw [absval_log_mul w hc (pow_ne_zero _ hx), absval_log_pow] at hl
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  rw [← Real.exp_log ((AbsoluteValue.pos_iff w).2 hx)]
  refine Real.exp_le_exp.2 ?_
  rw [le_div_iff₀ hm']
  linarith

theorem absval_log_rational_expression_bound {F : Type} [Field F] (w : AbsoluteValue F ℝ) {s q x_field_elem w_log_rat x_elem h_field_elem : F} {lam : ℝ}
    (hs : s = q * (x_field_elem / w_log_rat / (x_elem / h_field_elem)) / x_elem) (hs0 : s ≠ 0) (const_integrable : x_field_elem ≠ 0) (h_bound_16 : w_log_rat ≠ 0) (h_coeff_zero_4 : x_elem ≠ 0)
    (h_applied_4 : h_field_elem ≠ 0) (hq : w q ≤ Real.exp lam) :
    Real.log (w s) ≤ lam + Real.log (w x_field_elem) - Real.log (w w_log_rat) - 2 * Real.log (w x_elem) + Real.log (w h_field_elem) := by
  have zero_character_bounded_denominator : q ≠ 0 := by rintro rfl; simp at hs; exact hs0 hs
  have hlq : Real.log (w q) ≤ lam := by
    rw [← Real.log_exp lam]; exact Real.log_le_log ((AbsoluteValue.pos_iff w).2 zero_character_bounded_denominator) hq
  rw [hs, absval_log_div w (by positivity) h_coeff_zero_4, absval_log_mul w zero_character_bounded_denominator (by positivity), absval_log_div w (by positivity)
    (by positivity), absval_log_div w const_integrable h_bound_16, absval_log_div w h_coeff_zero_4 h_applied_4]
  linarith

theorem absval_log_determinant_like_bound {F : Type} [Field F] (w : AbsoluteValue F ℝ)
    (h_val_lt_one_2 : bounded_height_framework.valuation_transcendence_main.derivation_height_bounds_2.nonarchimedean_determinant_bound_derivation_height_bounds) (hw : IsNonarchimedean w) {A : Type} [Fintype A]
    (σ σ' α β : A → F) {s infinite_place_coefficient_data κ₁ d : F} {lam ε₀ ε₁ : ℝ}
    (hs : s = infinite_place_coefficient_data / κ₁ * ((∑ a, α a * σ a) * (∑ b, β b * σ' b) - (∑ b, β b * σ b) * (∑ a, α a * σ' a)) / d ^ 3)
    (hs0 : s ≠ 0) (h_second_component_4 : infinite_place_coefficient_data ≠ 0) (hκ₁ : κ₁ ≠ 0) (hd : d ≠ 0)
    (hW : ∀ a b, w (σ a * σ' b - σ' a * σ b) ≤ Real.exp lam ^ 3) (hα : ∀ a, w (α a) ≤ Real.exp ε₀)
    (hβ : ∀ b, w (β b) ≤ Real.exp ε₁) :
    Real.log (w s) ≤ Real.log (w infinite_place_coefficient_data) - Real.log (w κ₁) + ε₀ + ε₁ + 3 * lam - 3 * Real.log (w d) := by
  set special_element_condition_special_element_closure_congruence := (∑ a, α a * σ a) * (∑ b, β b * σ' b) - (∑ b, β b * σ b) * (∑ a, α a * σ' a)
  have h_w_nonneg : special_element_condition_special_element_closure_congruence ≠ 0 := by rintro h; rw [h] at hs; simp at hs; exact hs0 hs
  have select_local_pick_structure := h_val_lt_one_2 F w hw A σ σ' α β (Real.exp lam ^ 3) (Real.exp ε₀) (Real.exp ε₁) (by positivity)
    (by positivity) (by positivity) hW hα hβ
  have nonvanishing_log_representation : Real.log (w special_element_condition_special_element_closure_congruence) ≤ ε₀ + ε₁ + 3 * lam := by
    have := Real.log_le_log ((AbsoluteValue.pos_iff w).2 h_w_nonneg) select_local_pick_structure
    rwa [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_exp, Real.log_exp, Real.log_exp] at this
  rw [hs, absval_log_div w (by positivity) (pow_ne_zero _ hd), absval_log_mul w (div_ne_zero h_second_component_4 hκ₁) h_w_nonneg,
    absval_log_div w h_second_component_4 hκ₁, absval_log_pow]
  push_cast
  linarith

theorem finite_place_support_finite_set {F : Type} [Field F] [NumberField F]
    (hpf : bounded_height_framework.height_bound_conjectures.Frame.modular_action_structure.product_formula_element) (X : Finset F) {ι : Type} [Finite ι]
    (ν : ι → FinitePlace F → ℝ) (hν : ∀ i, (Function.mulSupport (ν i)).Finite) :
    ∃ T : Finset (FinitePlace F), (∀ x ∈ X, x ≠ 0 → ∀ w : FinitePlace F, Real.log (w x) ≠ 0 → w ∈ T) ∧
      ∀ i w, ν i w ≠ 1 → w ∈ T := by
  classical
  have h1 : (⋃ x ∈ X.filter (· ≠ 0), Function.support fun w : FinitePlace F => Real.log (w x)).Finite :=
    Set.Finite.biUnion (X.filter (· ≠ 0)).finite_toSet fun x hx =>
      (hpf F x (Finset.mem_filter.1 (Finset.mem_coe.1 hx)).2).1
  have h2 : (⋃ i, Function.mulSupport (ν i)).Finite := Set.finite_iUnion hν
  refine ⟨(h1.union h2).toFinset, fun x hx h0 w hw => ?_, fun i w hw => ?_⟩
  · rw [Set.Finite.mem_toFinset]
    left
    simp only [Set.mem_iUnion]
    exact ⟨x, Finset.mem_filter.2 ⟨hx, h0⟩, hw⟩
  · rw [Set.Finite.mem_toFinset]
    right
    exact Set.mem_iUnion.2 ⟨i, hw⟩

theorem log_min_eq_min_log_absval_log_bounds {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Real.log (min x y) = min (Real.log x) (Real.log y) := by
  rcases le_total x y with h | h
  · rw [min_eq_left h, min_eq_left (Real.log_le_log hx h)]
  · rw [min_eq_right h, min_eq_right (Real.log_le_log hy h)]

theorem log_max_eq_max_log_absval_log_bounds {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Real.log (max x y) = max (Real.log x) (Real.log y) := by
  rcases le_total x y with h | h
  · rw [max_eq_right h, max_eq_right (Real.log_le_log hx h)]
  · rw [max_eq_left h, max_eq_left (Real.log_le_log hy h)]

theorem log_product_quotient {x y u v : ℝ} (hx : 0 < x) (hy : 0 < y) (hu : 0 < u) (boolean_component_weight : 0 < v) :
    Real.log (x * y⁻¹ * u⁻¹ * v) = Real.log x - Real.log y - Real.log u + Real.log v := by
  rw [Real.log_mul (by positivity) boolean_component_weight.ne', Real.log_mul (by positivity) (by positivity),
    Real.log_mul hx.ne' (by positivity), Real.log_inv, Real.log_inv]
  ring

theorem finite_place_nat_le_one_absval_log_bounds {F : Type} [Field F] [NumberField F] (w : FinitePlace F) (n : ℕ) :
    w (n : F) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    exact (FinitePlace.add_le w _ _).trans (max_le ih (by simp))

theorem infinite_place_nat_eq_self_absval_log_bounds {F : Type} [Field F] (v : InfinitePlace F) (n : ℕ) :
    v (n : F) = n := by
  rw [← InfinitePlace.norm_embedding_eq, map_natCast, Complex.norm_natCast]


theorem log_product_power_expansion {A : Type} [Fintype A] (μ : A → ℝ) (e : A → ℕ) (w_mu_injective ν x : ℝ) (m : ℕ)
    (hμ : ∀ b, 0 < μ b) (h_is_integral_5 : 0 < w_mu_injective) (hν : 0 < ν) :
    Real.log ((∏ b, μ b ^ e b) * w_mu_injective ^ m * ν ^ x) =
      ∑ b, (e b : ℝ) * Real.log (μ b) + m * Real.log w_mu_injective + x * Real.log ν := by
  have hp : (∏ b, μ b ^ e b) ≠ 0 := Finset.prod_ne_zero_iff.2 fun b _ => pow_ne_zero _ (hμ b).ne'
  rw [Real.log_mul (mul_ne_zero hp (pow_ne_zero _ h_is_integral_5.ne')) (Real.rpow_pos_of_pos hν _).ne',
    Real.log_mul hp (pow_ne_zero _ h_is_integral_5.ne'), Real.log_prod (fun b _ => pow_ne_zero _ (hμ b).ne'),
    Real.log_rpow hν, Real.log_pow]
  simp only [Real.log_pow]

theorem linear_combination_bound_absval_log_bounds {height_bound_exponent_core_height_inequality g₂ E h_zero_smul lo ρ eta_times_v U Q : ℝ} (combined_geometry_hyp : 0 ≤ height_bound_exponent_core_height_inequality) (hg : 0 ≤ g₂) (hE : 0 ≤ E)
    (h_lo_nonneg_2 : 0 ≤ lo) (hlo : lo ≤ h_zero_smul) (h_delta_bound_3 : 0 ≤ ρ) (hρ : ρ ≤ h_zero_smul) (eta_v_nonneg : 0 ≤ eta_times_v) (h_eta_in_v : eta_times_v ≤ h_zero_smul)
    (hU : U = 2 * E + (2 * height_bound_exponent_core_height_inequality + 1) * lo) (hQ : Q = ρ + g₂ * U + eta_times_v) :
    2 * Q + 2 * U ≤ 100 * (1 + g₂) * (height_bound_exponent_core_height_inequality + 1) * (E + h_zero_smul) ∧
      8 * (Q + U) + U ≤ 100 * (1 + g₂) * (height_bound_exponent_core_height_inequality + 1) * (E + h_zero_smul) := by
  have l_pos : 0 ≤ h_zero_smul := h_lo_nonneg_2.trans hlo
  have h_bound_29 : 0 ≤ U := by rw [hU]; positivity
  have extension_defect : U ≤ (2 * height_bound_exponent_core_height_inequality + 2) * (E + h_zero_smul) := by
    rw [hU]; nlinarith [mul_le_mul_of_nonneg_left hlo (by positivity : (0 : ℝ) ≤ 2 * height_bound_exponent_core_height_inequality + 1)]
  have hgU := mul_le_mul_of_nonneg_left extension_defect hg
  have h_log_height_nonneg : 0 ≤ Q := by rw [hQ]; positivity
  have h1 := mul_nonneg combined_geometry_hyp hE
  have h2 := mul_nonneg combined_geometry_hyp l_pos
  have h3 := mul_nonneg hg hE
  have h4 := mul_nonneg hg l_pos
  have h5 := mul_nonneg (mul_nonneg hg combined_geometry_hyp) hE
  have reduction_coordinate_height_dichotomy := mul_nonneg (mul_nonneg hg combined_geometry_hyp) l_pos
  have log_bound : 8 * (Q + U) + U ≤ 100 * (1 + g₂) * (height_bound_exponent_core_height_inequality + 1) * (E + h_zero_smul) := by
    rw [hQ]; nlinarith
  exact ⟨by linarith, log_bound⟩

open bounded_height_framework.valuation_transcendence_main.derivation_height_bounds_2.valuation_ring_finite_places in
theorem valuation_ratio_identity_absval_log_bounds {F K : Type} [Field F] [Field K] [Algebra F K] {𝓑 : witt_polynomial_data F K} {M : Type}
    [DecidableEq M] (P : derivation_extension_data 𝓑.D (𝓑.witt_polynomial_data_index_type ⊕ M)) (j : 𝓑.witt_polynomial_data_index_type ↪ M) (o : M) (a₀ a₁ : 𝓑.witt_polynomial_data_index_type) (i : M)
    (z : valuation_data_diophantine_approximation_framework_2 P.L F) (hr0 : ratio_def P j o a₀ a₁ i ≠ 0)
    (m1 : P.pd (.inr i) (ratio_def P j o a₀ a₁ i) / ratio_def P j o a₀ a₁ i ∈ z.A) (double_poly_map : ratio_def P j o a₀ a₁ i ∈ z.A)
    (d0 : matrix_vector_product_heights_valuations_kahler P j a₀ i ∈ z.A) (implication_chain_3 : (matrix_vector_product_heights_valuations_kahler P j a₀ i)⁻¹ ∈ z.A)
    (coord_i_le_k_sq : z.val (ratio_def P j o a₀ a₁ i) = z.val (matrix_vector_product_heights_valuations_kahler P j a₁ i) * (z.val (matrix_vector_product_heights_valuations_kahler P j a₁ o))⁻¹ *
      (z.val (matrix_vector_product_heights_valuations_kahler P j a₀ i))⁻¹ * z.val (matrix_vector_product_heights_valuations_kahler P j a₀ o)) :
    z.val (ratio_mod_p P j o a₀ a₁ i) =
      z.val (P.pd (.inr i) (ratio_def P j o a₀ a₁ i) / ratio_def P j o a₀ a₁ i) *
        (z.val (matrix_vector_product_heights_valuations_kahler P j a₁ i) / z.val (matrix_vector_product_heights_valuations_kahler P j a₁ o) /
          (z.val (matrix_vector_product_heights_valuations_kahler P j a₀ i) / z.val (matrix_vector_product_heights_valuations_kahler P j a₀ o))) / z.val (matrix_vector_product_heights_valuations_kahler P j a₀ i) := by
  have hsl' : ratio_mod_p P j o a₀ a₁ i = P.pd (.inr i) (ratio_def P j o a₀ a₁ i) / ratio_def P j o a₀ a₁ i *
      ratio_def P j o a₀ a₁ i * (matrix_vector_product_heights_valuations_kahler P j a₀ i)⁻¹ := by
    rw [div_mul_cancel₀ _ hr0, ← div_eq_mul_inv]
    rfl
  rw [hsl', valuation_preserves_multiplication_valuation_ring_hom_and_derivations z (z.A.mul_mem m1 double_poly_map) implication_chain_3, valuation_preserves_multiplication_valuation_ring_hom_and_derivations z m1 double_poly_map, rel_inv_eq_inv_val z d0 implication_chain_3, coord_i_le_k_sq]
  simp only [div_eq_mul_inv, mul_inv, inv_inv]
  ring

open bounded_height_framework.valuation_transcendence_main.derivation_height_bounds_2.valuation_ring_finite_places bounded_height_framework.valuation_transcendence_main.derivation_height_bounds_2.pairing_determinant_cross_ratio in
theorem valuation_determinant_formula {F K : Type} [Field F] [Field K] [Algebra F K] {𝓑 : witt_polynomial_data F K} {M : Type}
    [DecidableEq M] (P : derivation_extension_data 𝓑.D (𝓑.witt_polynomial_data_index_type ⊕ M)) (j : 𝓑.witt_polynomial_data_index_type ↪ M) {o i : M} (a₀ a₁ : 𝓑.witt_polynomial_data_index_type)
    (z : valuation_data_diophantine_approximation_framework_2 P.L F) (hi : i ∉ Set.range j) (fiber_card_bound_2 : o ≠ i)
    (d0 : matrix_vector_product_heights_valuations_kahler P j a₀ i ∈ z.A) (h_finrank_nonneg_2 : (matrix_vector_product_heights_valuations_kahler P j a₀ i)⁻¹ ∈ z.A) (d1 : matrix_vector_product_heights_valuations_kahler P j a₁ i ∈ z.A)
    (e0 : matrix_vector_product_heights_valuations_kahler P j a₀ o ∈ z.A) (e1 : matrix_vector_product_heights_valuations_kahler P j a₁ o ∈ z.A) (h_finrank_sum_eq : (matrix_vector_product_heights_valuations_kahler P j a₁ o)⁻¹ ∈ z.A)
    (hdc : ∀ a b, matrix_entry_inverse P j a b ∈ z.A)
    (discrete_gaussian_lattice : ∀ b, one_point_coords P (.inr i) b ∈ z.A ∧ P.x (.inr i) (𝓑.D (𝓑.s b)) ∈ z.A)
    (h_coeff_zero_4 : matrix_vector_product_heights_valuations_kahler P j a₀ i ≠ 0) (h_applied_4 : matrix_vector_product_heights_valuations_kahler P j a₀ o ≠ 0) (h_bound_16 : matrix_vector_product_heights_valuations_kahler P j a₁ o ≠ 0) :
    z.val (ratio_mod_p P j o a₀ a₁ i) = z.val (matrix_vector_product_heights_valuations_kahler P j a₀ o) / z.val (matrix_vector_product_heights_valuations_kahler P j a₁ o) *
      ((∑ b, z.val (matrix_entry_inverse P j a₀ b) * z.val (one_point_coords P (.inr i) b)) *
          (∑ b, z.val (matrix_entry_inverse P j a₁ b) * z.val (P.x (.inr i) (𝓑.D (𝓑.s b)))) -
        (∑ b, z.val (matrix_entry_inverse P j a₁ b) * z.val (one_point_coords P (.inr i) b)) *
          (∑ b, z.val (matrix_entry_inverse P j a₀ b) * z.val (P.x (.inr i) (𝓑.D (𝓑.s b))))) /
      z.val (matrix_vector_product_heights_valuations_kahler P j a₀ i) ^ 3 := by
  have h_val_eq : ∀ a, z.val (matrix_vector_product_heights_valuations_kahler P j a i) =
      ∑ b, z.val (matrix_entry_inverse P j a b) * z.val (one_point_coords P (.inr i) b) := fun a => by
    unfold matrix_vector_product_heights_valuations_kahler
    rw [val_sum_on_A z _ _ (fun b _ => z.A.mul_mem (hdc a b) (discrete_gaussian_lattice b).1)]
    exact Finset.sum_congr rfl fun b _ => valuation_preserves_multiplication_valuation_ring_hom_and_derivations z (hdc a b) (discrete_gaussian_lattice b).1
  have h_in_z : ∀ a, (∑ b, matrix_entry_inverse P j a b * P.x (.inr i) (𝓑.D (𝓑.s b))) ∈ z.A := fun a =>
    z.A.sum_mem fun b _ => z.A.mul_mem (hdc a b) (discrete_gaussian_lattice b).2
  have h_sum_eq_11 : ∀ a, z.val (∑ b, matrix_entry_inverse P j a b * P.x (.inr i) (𝓑.D (𝓑.s b))) =
      ∑ b, z.val (matrix_entry_inverse P j a b) * z.val (P.x (.inr i) (𝓑.D (𝓑.s b))) := fun a => by
    rw [val_sum_on_A z _ _ (fun b _ => z.A.mul_mem (hdc a b) (discrete_gaussian_lattice b).2)]
    exact Finset.sum_congr rfl fun b _ => valuation_preserves_multiplication_valuation_ring_hom_and_derivations z (hdc a b) (discrete_gaussian_lattice b).2
  have lower_bound_d := ratio_formula_two_index P j a₀ a₁ hi fiber_card_bound_2 h_coeff_zero_4 h_applied_4 h_bound_16
  rw [pd_inr_diagonal_expansion P j hi, pd_inr_diagonal_expansion P j hi] at lower_bound_d
  set W : P.L := matrix_vector_product_heights_valuations_kahler P j a₀ i * (∑ b, matrix_entry_inverse P j a₁ b * P.x (.inr i) (𝓑.D (𝓑.s b))) -
    matrix_vector_product_heights_valuations_kahler P j a₁ i * (∑ b, matrix_entry_inverse P j a₀ b * P.x (.inr i) (𝓑.D (𝓑.s b))) with h_span_2
  have threshold_max_approximation_framework : W ∈ z.A := z.A.sub_mem (z.A.mul_mem d0 (h_in_z a₁)) (z.A.mul_mem d1 (h_in_z a₀))
  have aeval_sum_elim_eq : z.val W = (∑ b, z.val (matrix_entry_inverse P j a₀ b) * z.val (one_point_coords P (.inr i) b)) *
        (∑ b, z.val (matrix_entry_inverse P j a₁ b) * z.val (P.x (.inr i) (𝓑.D (𝓑.s b)))) -
      (∑ b, z.val (matrix_entry_inverse P j a₁ b) * z.val (one_point_coords P (.inr i) b)) *
        (∑ b, z.val (matrix_entry_inverse P j a₀ b) * z.val (P.x (.inr i) (𝓑.D (𝓑.s b)))) := by
    rw [h_span_2, val_subtraction z (z.A.mul_mem d0 (h_in_z a₁)) (z.A.mul_mem d1 (h_in_z a₀)),
      valuation_preserves_multiplication_valuation_ring_hom_and_derivations z d0 (h_in_z a₁), valuation_preserves_multiplication_valuation_ring_hom_and_derivations z d1 (h_in_z a₀), h_val_eq, h_val_eq, h_sum_eq_11, h_sum_eq_11]
  have hsl' : ratio_mod_p P j o a₀ a₁ i = matrix_vector_product_heights_valuations_kahler P j a₀ o * (matrix_vector_product_heights_valuations_kahler P j a₁ o)⁻¹ * W *
      (matrix_vector_product_heights_valuations_kahler P j a₀ i)⁻¹ ^ 3 := by
    rw [lower_bound_d]
    simp only [div_eq_mul_inv, inv_pow]
  rw [hsl', valuation_preserves_multiplication_valuation_ring_hom_and_derivations z (z.A.mul_mem (z.A.mul_mem e0 h_finrank_sum_eq) threshold_max_approximation_framework) (z.A.pow_mem h_finrank_nonneg_2 3),
    valuation_preserves_multiplication_valuation_ring_hom_and_derivations z (z.A.mul_mem e0 h_finrank_sum_eq) threshold_max_approximation_framework, valuation_preserves_multiplication_valuation_ring_hom_and_derivations z e0 h_finrank_sum_eq, rel_inv_eq_inv_val z e1 h_finrank_sum_eq, val_preserves_nat_pow z h_finrank_nonneg_2,
    rel_inv_eq_inv_val z d0 h_finrank_nonneg_2, aeval_sum_elim_eq]
  simp only [div_eq_mul_inv, inv_pow]

end valuation_height_bounds_4.heights_valuations_kahler.absval_log_bounds
