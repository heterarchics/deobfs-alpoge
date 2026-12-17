module
public import Proofs.integral_lift_descent_bounds
public import Proofs.height_poly_invariance

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.heights_valuations_kahler
open NumberField Module Polynomial IntermediateField diophantine_approximation_height_bounds bounded_height_framework.V.algebraic_independence_bounding valuation_height_bounds_4.matrix_filtration_data

namespace iterate_growth_counting_bounds

private theorem encard_bound_via_finite_subsets {α β : Type} (f : α → β) {A : Set α} {B : ℕ}
    (h : ∀ P ⊆ A, P.Finite → (f '' P).encard ≤ B) : (f '' A).encard ≤ B := by
  by_contra hlt
  have hk : ((B + 1 : ℕ) : ℕ∞) ≤ (f '' A).encard := by
    push_cast
    exact Order.add_one_le_of_lt (not_le.mp hlt)
  obtain ⟨X, hX, h_analytic_at_2⟩ := Set.exists_subset_encard_eq hk
  have h_last_mul_zero : X.Finite := Set.finite_of_encard_eq_coe h_analytic_at_2
  obtain ⟨P, h_weighted_homog_sum, hPf, gauss_theta_witness⟩ := Set.exists_subset_image_finite_and.1 ⟨X, hX, h_last_mul_zero, rfl⟩
  have := h P h_weighted_homog_sum hPf
  rw [← gauss_theta_witness, h_analytic_at_2] at this
  norm_cast at this
  omega

private theorem grow_fun_quadratic_lower_bound {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (x : ℕ) : (x + 2) ^ 2 ≤ G x :=
  (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 x)

private theorem growth_function_lower_bound_b {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (x : ℕ) : x ≤ G x := by
  have := grow_fun_quadratic_lower_bound hG x
  nlinarith

private theorem iterate_monotone_teichmuller_lift_construction_3 {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {i j b b' : ℕ} (hij : i ≤ j) (hb : b ≤
    b') :
    G^[i] b ≤ G^[j] b' := by
  refine ((hG.1.iterate i) hb).trans ?_
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [add_comm, Function.iterate_add_apply]
  exact Function.id_le_iterate_of_id_le (fun x => growth_function_lower_bound_b hG x) m _

private theorem iterate_upper_bound_transitivity_teichmuller_lift_construction {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {i j b x : ℕ} (hx : x ≤ G^[i] b) (hij :
    i ≤ j) :
    x ≤ G^[j] b :=
  hx.trans (iterate_monotone_teichmuller_lift_construction_3 hG hij le_rfl)

private theorem sum_le_iterate_bound {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {i b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤
    G^[i] b) :
    x + y ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  have := grow_fun_quadratic_lower_bound hG (G^[i] b)
  nlinarith

private theorem mul_le_iterate_bound {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {i b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤
    G^[i] b) :
    x * y ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  have := grow_fun_quadratic_lower_bound hG (G^[i] b)
  have := Nat.mul_le_mul hx hy
  nlinarith

private theorem apply_G_le_iterate_bound {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {i b x : ℕ} (hx : x ≤ G^[i] b) :
    G x ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  exact hG.1 hx

private theorem small_value_iterate_bound {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {x : ℕ} (b : ℕ) (hx : x ≤ 4) : x ≤ G^[1]
    b := by
  have := grow_fun_quadratic_lower_bound hG b
  have h4 : 2 ^ 2 ≤ (b + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  simp only [Function.iterate_one]
  omega

private theorem height_sigma_inequality {a e c κ h σ m w u E₁ p : ℝ} (ha : 0 ≤ a) (he : 0 ≤ e)
    (hh : 0 ≤ h) (hσ : 0 ≤ σ) (hm0 : 0 ≤ m) (hw : 4 * (a + 2) * a * w ≤ 1 + h + σ)
    (hm : m ≤ w + e) (hκ : 4 * (a + 2) ^ 2 ≤ κ) (hu : u * κ = a * (1 + h + m) + h) (hE : E₁ = u + a
        * m + c)
    (existence_special_eigenvector : σ ≤ a * h + E₁) (infimum_related_value : h ≤ p + 1) (hp : p ≤ E₁) :
    h + σ ≤ 1 + 2 * (a * e + (a + 2) * (a * e + c) + a + 1) := by
  have h_nonneg_expression : 0 < κ := by nlinarith
  have haw : a * w ≤ 1 + h + σ := by nlinarith
  have hH : a * (1 + h + m) + h ≤ (a + 2) * (1 + h + σ) + a * e := by
    nlinarith [mul_le_mul_of_nonneg_left hm ha]
  have hu0 : 0 ≤ u := by
    by_contra hneg
    have : u * κ < 0 := mul_neg_of_neg_of_pos (not_le.mp hneg) h_nonneg_expression
    nlinarith [mul_nonneg ha hm0]
  have h1 : (a + 2) * u * (4 * (a + 2) ^ 2) ≤ (a + 2) * u * κ :=
    mul_le_mul_of_nonneg_left hκ (by positivity)
  have h2 : (a + 2) * u * κ = (a + 2) * (a * (1 + h + m) + h) := by rw [mul_assoc, hu]
  have h3 : (a + 2) * (a * (1 + h + m) + h) ≤ (a + 2) * ((a + 2) * (1 + h + σ) + a * e) :=
    mul_le_mul_of_nonneg_left hH (by linarith)
  have h4 : (a + 2) * (a * e) ≤ 4 * (a + 2) ^ 2 * (a * e) :=
    mul_le_mul_of_nonneg_right (by nlinarith) (mul_nonneg ha he)
  have hu' : (a + 2) * u ≤ (1 + h + σ) / 4 + a * e := by
    by_contra hlt
    have h5 := mul_lt_mul_of_pos_right (not_le.mp hlt) (by positivity : (0 : ℝ) < 4 * (a + 2) ^ 2)
    nlinarith
  have h_product_bound : (a + 2) * (a * w) ≤ (1 + h + σ) / 4 := by nlinarith
  have h_k_exists : (a + 2) * E₁ ≤ (a + 2) * u + (a + 2) * (a * w) + (a + 2) * (a * e + c) := by
    rw [hE]
    nlinarith [mul_le_mul_of_nonneg_left hm ha]
  have reduction_coordinate_height_dichotomy : (a + 1) * h ≤ (a + 1) * (E₁ + 1) := mul_le_mul_of_nonneg_left (by linarith) (by
      linarith)
  nlinarith


private def g_shifted (G : ℕ → ℕ) (g : ℕ) : ℕ := G (g_cubed_times_twelve g)

private def kappa_bound (G : ℕ → ℕ) (g : ℕ) : ℕ := 4 * (g_shifted G g + 2) ^ 2

private def composite_index (G : ℕ → ℕ) (g k : ℕ) : ℕ :=
  G (g_cubed_times_twelve g + kappa_bound G g + k) + 4 * (g_shifted G g + 2) * g_shifted G g * G k

private def degree_bound_expr (G : ℕ → ℕ) (g k : ℕ) : ℕ :=
  1 + 2 * (g_shifted G g * G (composite_index G g k) +
    (g_shifted G g + 2) * (g_shifted G g * G (composite_index G g k) + G (g_cubed_times_twelve g + kappa_bound G
        g)) +
      g_shifted G g + 1)

private def exponent_bound_iterate_growth_counting_bounds (G : ℕ → ℕ) (g k : ℕ) : ℕ :=
  g_shifted G g * (1 + G k) * (1 + degree_bound_expr G g k) + g_shifted G g * G (composite_index G g k)

private def main_count_bound (G : ℕ → ℕ) (g k : ℕ) : ℕ :=
  G (g_cubed_times_twelve g) + (G (g_cubed_times_twelve g + G (composite_index G g k)) +
    (G (g_cubed_times_twelve g + kappa_bound G g + G (composite_index G g k)) + G (k + exponent_bound_iterate_growth_counting_bounds G g k)))

private theorem scaled_product_inequality_iterate_growth_counting_bounds {a c γ X : ℝ} (hγ : 0 < γ) (hX : 0 ≤ X) (h : 4 * (a + 2) * a * c ≤
    γ) :
    4 * (a + 2) * a * (c * X / γ) ≤ X := by
  rw [mul_div_assoc', div_le_iff₀ hγ]
  nlinarith [mul_le_mul_of_nonneg_right h hX]

private theorem max_divide_bound {L c X γ e : ℝ} (hγ : 0 < γ) (c_le_x : 0 ≤ c * X) (he : 0 ≤ e)
    (hL : L ≤ c * X) : max 0 (L / γ + e) ≤ c * X / γ + e :=
  max_le (by positivity) (by linarith [div_le_div_of_nonneg_right hL hγ.le])

private theorem height_product_inequality_iterate_growth_counting_bounds {a c e h σ m M : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (hσ : 0 ≤ σ)
    (hm : m ≤ c * (1 + h + σ) + e) (hM : h + σ ≤ M) : a * (1 + h + m) ≤ a * (1 + c) * (1 + M) + a *
        e := by
  have e0 : c * (1 + h + σ) ≤ c * (1 + M) := mul_le_mul_of_nonneg_left (by linarith) hc
  have e1 : 1 + h + m ≤ (1 + c) * (1 + M) + e := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left e1 ha]

private theorem count_small_primes_bound {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (hW : discriminant_and_height_bound G) (hK : combined_bound_statement G)
    (hB : degree_constrained_height_bound G) {g : ℕ} (hg : 2 ≤ g) {E K₀ : Type} [Field E] [NumberField E] [Field K₀]
    [Algebra E K₀] (G₁ : E[X][X]) (t₀ y₀ : K₀) (hK₀ : transcendental_extension_with_trivial_residues_heights_valuations_kahler E K₀) (hg₀ : kaehler_differential_rank E K₀ = g)
    (hm₀ : entropy_axioms_full G₁ t₀ y₀) (total_coeff_degree : bounded_bivariate_polynomial G₁ (g_cubed_times_twelve g)) {σ : ℝ} (hσ : 0 ≤ σ)
    (h_valuation_comap : Real.log |(discr E : ℝ)| ≤ G (finrank ℚ E) * (1 + max_coeff_nat_abs G₁ + σ))
    (exists_orthogonal_nilpotent_element : ∀ (P : E[X][X]) (t' y' : K₀), entropy_axioms_full P t' y' → bounded_bivariate_polynomial P (g_cubed_times_twelve g) →
      max_coeff_nat_abs G₁ ≤ max_coeff_nat_abs P + 1) :
    ((fun O => valuation_apply_x O t₀) '' {O : upper_range_set E K₀ | σ ≤ ht (valuation_apply_x O t₀) + ht (valuation_apply_x O y₀) ∧
      ht (valuation_apply_x O t₀) + ht (valuation_apply_x O y₀) ≤ G (g_cubed_times_twelve g) * (1 + max_coeff_nat_abs G₁ +
        max 0 (Real.log |(discr E : ℝ)| / ((composite_index G g (finrank ℚ E) : ℝ) + 1) +
          G (composite_index G g (finrank ℚ E))))}).encard ≤
      ((G (g_cubed_times_twelve g + kappa_bound G g + G (composite_index G g (finrank ℚ E))) +
        G (finrank ℚ E + exponent_bound_iterate_growth_counting_bounds G g (finrank ℚ E)) : ℕ) : ℕ∞) := by
  set n := g_cubed_times_twelve g with hn
  set k := finrank ℚ E with hk
  set a := G n with ha
  set c := G k with hc
  set k' := kappa_bound G g with hk'
  set g' := composite_index G g k with hg'
  set e := G g' with he
  set power_bound_property := G (n + k') with h_power_bound_3
  set h := max_coeff_nat_abs G₁ with h_sum_eq_9
  have h0 : 0 ≤ h := singleton_case_implication.poly_height_nonneg_iterate_growth_and_height_nonneg G₁
  have h_det_norm_lower_bound : n + k' + k ≤ g' := (growth_function_lower_bound_b hG _).trans (Nat.le_add_right _ _)
  have h_k_le_g : k ≤ g' := by omega
  have power_bound_le_g : power_bound_property ≤ g' := (hG.1 (by omega : n + k' ≤ n + k' + k)).trans (Nat.le_add_right _ _)
  have hgg : 4 * (a + 2) * a * c ≤ g' := Nat.le_add_left _ _
  set L := Real.log |(discr E : ℝ)| with hessian_def
  set m := max 0 (L / ((g' : ℝ) + 1) + (e : ℝ)) with h_m_def
  have hm0 : 0 ≤ m := le_max_left _ _
  set Λ₀ := (a : ℝ) * (1 + h + m) with le_max_left_2
  set Small := {O : upper_range_set E K₀ | σ ≤ ht (valuation_apply_x O t₀) + ht (valuation_apply_x O y₀) ∧
    ht (valuation_apply_x O t₀) + ht (valuation_apply_x O y₀) ≤ Λ₀} with h_3
  by_cases hN : ((G (n + k' + e)) : ℕ∞) < Small.encard
  · have h_norm_nonzero : 0 ≤ Λ₀ := mul_nonneg (Nat.cast_nonneg _) (by linarith)
    set H := Λ₀ + h with hH
    set E₁ := H / ((k' : ℝ) + 1) + (a : ℝ) * m + (power_bound_property : ℝ) with h_approx_condition
    obtain ⟨⟨P', t', y', h_preserved_data, coeff_d_eq_one, h_wronskian_deriv⟩, O, product_in_graded_ideal, hO⟩ := hK G (fun g d => d ≤ g)
      (fun g _ L => L / (g + 1) + G g) hB E K₀ G₁ t₀ y₀ n k' g' H E₁ Small hK₀ (by rw [hg₀]; exact
          hg) hm₀ total_coeff_degree
      (by linarith) (fun O hO => by linarith [hO.2, singleton_case_implication.height_nonneg_height_reduction_main_theorem (valuation_apply_x O y₀)]) power_bound_le_g
          h_k_le_g hN le_rfl
    rw [hg₀] at coeff_d_eq_one
    have sep_poly_cond := exists_orthogonal_nilpotent_element P' t' y' h_preserved_data coeff_d_eq_one
    have hX : 0 ≤ 1 + h + σ := by linarith
    have hγ : (0 : ℝ) < (g' : ℝ) + 1 := by positivity
    have hgg' : 4 * ((a : ℝ) + 2) * a * c ≤ (g' : ℝ) + 1 := by
      have : ((4 * (a + 2) * a * c : ℕ) : ℝ) ≤ g' := by exact_mod_cast hgg
      push_cast at this
      linarith
    have c_le_x : (0 : ℝ) ≤ c * (1 + h + σ) := mul_nonneg (Nat.cast_nonneg _) hX
    have hw := scaled_product_inequality_iterate_growth_counting_bounds hγ hX hgg'
    have hmw : m ≤ c * (1 + h + σ) / ((g' : ℝ) + 1) + e :=
      max_divide_bound hγ c_le_x (Nat.cast_nonneg _) h_valuation_comap
    have hκ : 4 * ((a : ℝ) + 2) ^ 2 ≤ (k' : ℝ) + 1 := by
      have : (k' : ℝ) = 4 * ((a : ℝ) + 2) ^ 2 := by simp [hk', kappa_bound, g_shifted, ha, hn]
      linarith
    have hu : H / ((k' : ℝ) + 1) * ((k' : ℝ) + 1) = a * (1 + h + m) + h :=
      div_mul_cancel₀ _ (by positivity)
    have hsum := height_sigma_inequality (e := (e : ℝ)) (c := (power_bound_property : ℝ)) (Nat.cast_nonneg a) (Nat.cast_nonneg
        e)
      h0 hσ hm0 hw hmw hκ hu rfl (by linarith [product_in_graded_ideal.1]) sep_poly_cond h_wronskian_deriv
    have hM : h + σ ≤ degree_bound_expr G g k := by
      have : (degree_bound_expr G g k : ℝ) = 1 + 2 * (a * e + (a + 2) * (a * e + power_bound_property) + a + 1) := by
        simp [degree_bound_expr, g_shifted, ha, he, h_power_bound_3, hk', hg', hn]
      linarith
    have hm' : m ≤ c * (1 + h + σ) + e := by
      have : c * (1 + h + σ) / ((g' : ℝ) + 1) ≤ c * (1 + h + σ) :=
        div_le_self c_le_x (by linarith [(Nat.cast_nonneg g' : (0 : ℝ) ≤ g')])
      linarith
    have hΛ : Λ₀ ≤ exponent_bound_iterate_growth_counting_bounds G g k := by
      have boolean_component_weight : (exponent_bound_iterate_growth_counting_bounds G g k : ℝ) = a * (1 + c) * (1 + degree_bound_expr G g k) + a * e := by
        simp [exponent_bound_iterate_growth_counting_bounds, g_shifted, ha, hc, he, hg', hn]
      rw [boolean_component_weight]
      exact height_product_inequality_iterate_growth_counting_bounds (Nat.cast_nonneg _) (Nat.cast_nonneg _) hσ hm' hM
    have hsub : (fun O => valuation_apply_x O t₀) '' Small ⊆ {x : E | ht x ≤ (exponent_bound_iterate_growth_counting_bounds G g k : ℕ)} := by
      rintro _ ⟨O, hO, rfl⟩
      change ht (valuation_apply_x O t₀) ≤ _
      linarith [hO.2, singleton_case_implication.height_nonneg_height_reduction_main_theorem (valuation_apply_x O y₀)]
    refine (Set.encard_le_encard hsub).trans (((hW E).2 _).trans ?_)
    exact_mod_cast Nat.le_add_left _ _
  · refine (Set.encard_image_le _ _).trans ((not_lt.mp hN).trans ?_)
    exact_mod_cast Nat.le_add_right _ _

private theorem counting_bound_adjoin {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (hF : number_field_height_lemmas_height_bound_conjecture_chain_3) (hW :
    discriminant_and_height_bound G)
    (hSub : descent_with_bounded_fiber G) (hL : cardinality_bound_statement G) (hK : combined_bound_statement G) (hB : degree_constrained_height_bound G) {g : ℕ}
        (hg : 2 ≤ g)
    {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] (G₀ : F[X][X]) (t y : K) (T :
        Set F) (σ : ℝ)
    (Q : Set (upper_range_set F K)) (hKc : transcendental_extension_with_trivial_residues_heights_valuations_kahler F K) (d_k_le_g : kaehler_differential_rank F K = g) (hm : entropy_axioms_full G₀ t y)
    (hd : bounded_bivariate_polynomial G₀ (g_cubed_times_twelve g))
    (exists_orthogonal_nilpotent_element : ∀ (P : F[X][X]) (t' y' : K), entropy_axioms_full P t' y' → bounded_bivariate_polynomial P (g_cubed_times_twelve g) →
      max_coeff_nat_abs G₀ ≤ max_coeff_nat_abs P + 1)
    (hσ : 0 ≤ σ) (hT : ∀ x ∈ T, ht x ≤ max_coeff_nat_abs G₀ + σ) (h_deg : ∀ i j, (G₀.coeff i).coeff j ∈ adjoin
        ℚ T)
    (hQ : ∀ O ∈ Q, valuation_apply_x O t ∈ adjoin ℚ T ∧ valuation_apply_x O y ∈ adjoin ℚ T ∧ σ ≤ ht (valuation_apply_x O t) + ht (valuation_apply_x
        O y)) :
    ((fun O => valuation_apply_x O t) '' Q).encard ≤ main_count_bound G g (finrank ℚ (adjoin ℚ T)) := by
  set E := adjoin ℚ T
  set f : E →+* F := algebraMap E F with hf
  have h3 : ∀ x : E, ht (f x) = ht x := hF.2.2 E F f
  obtain ⟨G₁, hG₁⟩ := singleton_case_implication.intermediate_field_surj_onto E G₀ h_deg
  have infimum_related_value : entropy_axioms_full (G₁.map (mapRingHom (algebraMap E F))) t y := by rw [hG₁]; exact hm
  have total_coeff_degree : bounded_bivariate_polynomial G₁ (g_cubed_times_twelve g) := 
    (singleton_case_implication.map_iff_height_bounds_and_field_lifts f G₁ _).1 (by rw [hG₁]; exact hd)
  have hh₁ : max_coeff_nat_abs G₁ = max_coeff_nat_abs G₀ := by rw [← hG₁, singleton_case_implication.poly_height_invariant_under_isometry f h3]
  obtain ⟨K₀, _, _, t₀, y₀, B, hK₀, hm₀, hgen, hBc, generic_point_result, h_cone_admissibility⟩ :=
    hSub E F K G₁ t y (g_cubed_times_twelve g) hKc total_coeff_degree infimum_related_value
  have hg₀ : kaehler_differential_rank E K₀ = g := hgen.trans d_k_le_g
  have h2 : 2 ≤ kaehler_differential_rank E K₀ := by rw [hg₀]; exact hg
  have h_valuation_comap : Real.log |(discr E : ℝ)| ≤ G (finrank ℚ E) * (1 + max_coeff_nat_abs G₁ + σ) := by
    have := (hW E).1 (((↑) : E → F) ⁻¹' T) (max_coeff_nat_abs G₀ + σ) (singleton_case_implication.adjoin_coe_preimage_eq_top
        T)
      (by linarith [singleton_case_implication.poly_height_nonneg_iterate_growth_and_height_nonneg G₀]) fun x hx => by rw [← h3 x]; exact hT _ hx
    rw [hh₁]
    linarith
  have obtain_component_4 : ∀ (P : E[X][X]) (t' y' : K₀), entropy_axioms_full P t' y' → bounded_bivariate_polynomial P (g_cubed_times_twelve g) →
      max_coeff_nat_abs G₁ ≤ max_coeff_nat_abs P + 1 := by
    intro P t' y' hP h_divides
    obtain ⟨t'', y'', h_m_lt_z⟩ := generic_point_result P t' y' hP
    have := exists_orthogonal_nilpotent_element _ t'' y'' h_m_lt_z ((singleton_case_implication.map_iff_height_bounds_and_field_lifts f P _).2 h_divides)
    rwa [singleton_case_implication.poly_height_invariant_under_isometry f h3, ← hh₁] at this
  have h_det_norm_lower_bound : g_cubed_times_twelve g + kappa_bound G g + finrank ℚ E ≤ composite_index G g (finrank ℚ E) :=
    (growth_function_lower_bound_b hG _).trans (Nat.le_add_right _ _)
  have h_gap_strict : G (g_cubed_times_twelve g) ≤ composite_index G g (finrank ℚ E) :=
    (hG.1 (by omega)).trans (Nat.le_add_right _ _)
  have h_j_bound_2 := count_small_primes_bound hG hW hK hB hg G₁ t₀ y₀ hK₀ hg₀ hm₀ total_coeff_degree hσ h_valuation_comap obtain_component_4
  have h_vanishing_graded := hL G (fun g d => d ≤ g) (fun g _ L => L / (g + 1) + G g) hB E K₀ G₁ t₀ y₀
      (g_cubed_times_twelve g)
    (composite_index G g (finrank ℚ E)) hK₀ h2 hm₀ total_coeff_degree h_gap_strict (show finrank ℚ E ≤ _ by omega)
  set Λ₀ : ℝ := G (g_cubed_times_twelve g) * (1 + max_coeff_nat_abs G₁ +
    max 0 (Real.log |(discr E : ℝ)| / ((composite_index G g (finrank ℚ E) : ℝ) + 1) +
      G (composite_index G g (finrank ℚ E)))) with le_max_left_2
  set s : upper_range_set E K₀ → ℝ := fun O => ht (valuation_apply_x O t₀) + ht (valuation_apply_x O y₀) with hs
  have hsub : (fun O => valuation_apply_x O t) '' Q ⊆ (fun O => valuation_apply_x O t) '' B ∪
      f '' ((fun O => valuation_apply_x O t₀) '' {O | Λ₀ < s O} ∪
        (fun O => valuation_apply_x O t₀) '' {O | σ ≤ s O ∧ s O ≤ Λ₀}) := by
    rintro _ ⟨O, h_q_bound, rfl⟩
    by_cases psi_maps_into_b : O ∈ B
    · exact Or.inl ⟨O, psi_maps_into_b, rfl⟩
    · right
      obtain ⟨ht', hy', h_sigma_3⟩ := hQ O h_q_bound
      obtain ⟨h_valuation_subring, e1, e2⟩ := h_cone_admissibility O psi_maps_into_b ⟨valuation_apply_x O t, ht'⟩ ⟨valuation_apply_x O y, hy'⟩ rfl rfl
      refine ⟨valuation_apply_x h_valuation_subring t₀, ?_, by rw [e1]; rfl⟩
      have h_remainder_6 : σ ≤ s h_valuation_subring := by
        have eval_rename_sum_inr_eq_aeval_map : ht (valuation_apply_x h_valuation_subring t₀) = ht (valuation_apply_x O t) := by rw [e1, ← h3]; rfl
        have bounded_rational_projection_from_linear_map : ht (valuation_apply_x h_valuation_subring y₀) = ht (valuation_apply_x O y) := by rw [e2, ← h3]; rfl
        change σ ≤ ht (valuation_apply_x h_valuation_subring t₀) + ht (valuation_apply_x h_valuation_subring y₀)
        rw [eval_rename_sum_inr_eq_aeval_map, bounded_rational_projection_from_linear_map]
        exact h_sigma_3
      by_cases hΛ : s h_valuation_subring ≤ Λ₀
      · exact Or.inr ⟨h_valuation_subring, ⟨h_remainder_6, hΛ⟩, rfl⟩
      · exact Or.inl ⟨h_valuation_subring, not_le.mp hΛ, rfl⟩
  refine (Set.encard_le_encard hsub).trans ((Set.encard_union_le _ _).trans ?_)
  refine (add_le_add ((Set.encard_image_le _ _).trans hBc)
    ((Set.encard_image_le _ _).trans ((Set.encard_union_le _ _).trans
      (add_le_add ((Set.encard_image_le _ _).trans h_vanishing_graded) h_j_bound_2)))).trans ?_
  simp only [main_count_bound]
  push_cast
  exact le_rfl

private theorem counting_bound_finite_set {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (hF : number_field_height_lemmas_height_bound_conjecture_chain_3) (hW : discriminant_and_height_bound G)
    (hSub : descent_with_bounded_fiber G) (hL : cardinality_bound_statement G) (hK : combined_bound_statement G) (hB : degree_constrained_height_bound G) {g : ℕ}
        (hg : 2 ≤ g)
    (d : ℕ) {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] (G₀ : F[X][X]) (t y : K)
    (h_exists_f : finrank ℚ F = d) (hKc : transcendental_extension_with_trivial_residues_heights_valuations_kahler F K) (d_k_le_g : kaehler_differential_rank F K = g) (hm : entropy_axioms_full G₀ t y)
    (hd : bounded_bivariate_polynomial G₀ (g_cubed_times_twelve g))
    (exists_orthogonal_nilpotent_element : ∀ (P : F[X][X]) (t' y' : K), entropy_axioms_full P t' y' → bounded_bivariate_polynomial P (g_cubed_times_twelve g) →
      max_coeff_nat_abs G₀ ≤ max_coeff_nat_abs P + 1)
    (S : Set (upper_range_set F K)) (hS : S.Finite) :
    ((fun O => valuation_apply_x O t) '' S).encard ≤ ∑ k ∈ Finset.range (d + 1), main_count_bound G g k := by
  set s : upper_range_set F K → ℝ := fun O => ht (valuation_apply_x O t) + ht (valuation_apply_x O y) with h_sigma_over_sqrt_m
  have hs0 : ∀ O, 0 ≤ s O := fun O => add_nonneg (singleton_case_implication.height_nonneg_height_reduction_main_theorem _)
      (singleton_case_implication.height_nonneg_height_reduction_main_theorem _)
  set Z : Set F := {x | ∃ i j, (G₀.coeff i).coeff j = x ∧ x ≠ 0}
  set T : upper_range_set F K → Set F :=
    fun O => Z ∪ {x | ∃ O' ∈ S, s O' ≤ s O ∧ (x = valuation_apply_x O' t ∨ x = valuation_apply_x O' y)}
  set Φ : upper_range_set F K → IntermediateField ℚ F := fun O => adjoin ℚ (T O)
  have hmono : ∀ O O', s O ≤ s O' → Φ O ≤ Φ O' := fun O O' h_upper_bound_2 =>
    adjoin.mono _ _ _ (Set.union_subset_union_right _ fun _ ⟨r, hr, hrs, hx⟩ => ⟨r, hr, hrs.trans
        h_upper_bound_2, hx⟩)
  have hle : ∀ O, finrank ℚ (Φ O) ≤ d := fun O =>
    (finrank_le_of_le_right le_top).trans_eq (finrank_top'.trans h_exists_f)
  have hcov : (fun O => valuation_apply_x O t) '' S ⊆
      ⋃ k ∈ Finset.range (d + 1), (fun O => valuation_apply_x O t) '' {O ∈ S | finrank ℚ (Φ O) = k} := by
    rintro _ ⟨O, hO, rfl⟩
    exact Set.mem_biUnion (Finset.mem_range.2 (Nat.lt_succ_of_le (hle O))) ⟨O, ⟨hO, rfl⟩, rfl⟩
  refine (Set.encard_le_encard hcov).trans ((singleton_case_implication.encard_union_le_sum _ _).trans ?_)
  push_cast
  refine Finset.sum_le_sum fun k _ => ?_
  set R := {O ∈ S | finrank ℚ (Φ O) = k}
  rcases R.eq_empty_or_nonempty with hR | hR
  · rw [hR, Set.image_empty, Set.encard_empty]
    exact zero_le
  obtain ⟨h_valuation_subring, h_exists_6, h_min_valuation⟩ := Set.exists_min_image R s (hS.subset (Set.sep_subset _ _)) hR
  have hΦ : ∀ O ∈ R, Φ O = Φ h_valuation_subring := fun O hO => by
    rcases le_total (s O) (s h_valuation_subring) with h' | h'
    · exact IntermediateField.eq_of_le_of_finrank_eq (hmono _ _ h') (hO.2.trans h_exists_6.2.symm)
    · exact (IntermediateField.eq_of_le_of_finrank_eq (hmono _ _ h') (h_exists_6.2.trans hO.2.symm)).symm
  have hT : ∀ x ∈ T h_valuation_subring, ht x ≤ max_coeff_nat_abs G₀ + s h_valuation_subring := by
    rintro x (⟨i, j, rfl, hx⟩ | ⟨O, hO, orbit_case, rfl | rfl⟩)
    · linarith [singleton_case_implication.coeff_height_le_poly_height_height_bounds_and_field_lifts G₀ hx, hs0 h_valuation_subring]
    · linarith [singleton_case_implication.height_nonneg_height_reduction_main_theorem (valuation_apply_x O y), singleton_case_implication.poly_height_nonneg_iterate_growth_and_height_nonneg G₀]
    · linarith [singleton_case_implication.height_nonneg_height_reduction_main_theorem (valuation_apply_x O t), singleton_case_implication.poly_height_nonneg_iterate_growth_and_height_nonneg G₀]
  have h_deg : ∀ i j, (G₀.coeff i).coeff j ∈ Φ h_valuation_subring := fun i j => by
    by_cases hx : (G₀.coeff i).coeff j = 0
    · rw [hx]
      exact zero_mem _
    · exact subset_adjoin ℚ _ (Or.inl ⟨i, j, rfl, hx⟩)
  have hmem : ∀ O ∈ R, valuation_apply_x O t ∈ Φ h_valuation_subring ∧ valuation_apply_x O y ∈ Φ h_valuation_subring := fun O hO => by
    rw [← hΦ O hO]
    exact ⟨subset_adjoin ℚ _ (Or.inr ⟨O, hO.1, le_rfl, Or.inl rfl⟩),
      subset_adjoin ℚ _ (Or.inr ⟨O, hO.1, le_rfl, Or.inr rfl⟩)⟩
  have := counting_bound_adjoin hG hF hW hSub hL hK hB hg G₀ t y (T h_valuation_subring) (s h_valuation_subring) R hKc d_k_le_g hm hd
      exists_orthogonal_nilpotent_element
    (hs0 h_valuation_subring) hT h_deg fun O hO => ⟨(hmem O hO).1, (hmem O hO).2, h_min_valuation O hO⟩
  rwa [show finrank ℚ (adjoin ℚ (T h_valuation_subring)) = k from h_exists_6.2] at this

private theorem main_count_bound_iterate {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {g k b : ℕ} (hgb : g ≤ b) (diophantine_approximation_property_holds_integral_extension_auto : k ≤ b) :
    main_count_bound G g k ≤ G^[28] b := by
  have up : ∀ {i j x : ℕ}, x ≤ G^[i] b → i ≤ j → x ≤ G^[j] b := fun hx hij => iterate_upper_bound_transitivity_teichmuller_lift_construction hG
      hx hij
  have hg0 : g ≤ G^[0] b := hgb
  have transition_matrix_existence : k ≤ G^[0] b := diophantine_approximation_property_holds_integral_extension_auto
  have h4 : 4 ≤ G^[1] b := small_value_iterate_bound hG b le_rfl
  have h1 : 1 ≤ G^[1] b := small_value_iterate_bound hG b (by norm_num)
  have h2 : 2 ≤ G^[1] b := small_value_iterate_bound hG b (by norm_num)
  have hgg : g * g ≤ G^[1] b := mul_le_iterate_bound hG hg0 hg0
  have h_iterate_bound_18 : g * g * g ≤ G^[2] b := mul_le_iterate_bound hG hgg (up hg0 (by norm_num))
  have pow_k_eq_16 : 4 * 4 ≤ G^[2] b := mul_le_iterate_bound hG h4 h4
  have hn : g_cubed_times_twelve g ≤ G^[3] b := by
    have := mul_le_iterate_bound hG pow_k_eq_16 h_iterate_bound_18
    calc g_cubed_times_twelve g = 12 * (g * g * g) := by simp only [g_cubed_times_twelve]; ring
      _ ≤ 4 * 4 * (g * g * g) := Nat.mul_le_mul_right _ (by norm_num)
      _ ≤ _ := this
  have ha : G (g_cubed_times_twelve g) ≤ G^[4] b := apply_G_le_iterate_bound hG hn
  have hc : G k ≤ G^[1] b := apply_G_le_iterate_bound hG transition_matrix_existence
  have main_implication_one_holds_number_theoretic_transfer : G (g_cubed_times_twelve g) + 2 ≤ G^[5] b := sum_le_iterate_bound hG ha (up h2 (by norm_num))
  have hsq : (G (g_cubed_times_twelve g) + 2) ^ 2 ≤ G^[6] b := by
    rw [pow_two]
    exact mul_le_iterate_bound hG main_implication_one_holds_number_theoretic_transfer main_implication_one_holds_number_theoretic_transfer
  have hk' : kappa_bound G g ≤ G^[7] b := mul_le_iterate_bound hG (up h4 (by norm_num)) hsq
  have n_le_h_times_k : g_cubed_times_twelve g + kappa_bound G g ≤ G^[8] b := sum_le_iterate_bound hG (up hn (by norm_num)) hk'
  have h_iterate_bound_12 : g_cubed_times_twelve g + kappa_bound G g + k ≤ G^[9] b := sum_le_iterate_bound hG n_le_h_times_k (up transition_matrix_existence (by
      norm_num))
  have nonneg_eight_m0 : 4 * (G (g_cubed_times_twelve g) + 2) ≤ G^[6] b := mul_le_iterate_bound hG (up h4 (by norm_num)) main_implication_one_holds_number_theoretic_transfer
  have iterated_growth_bound : 4 * (G (g_cubed_times_twelve g) + 2) * G (g_cubed_times_twelve g) ≤ G^[7] b :=
    mul_le_iterate_bound hG nonneg_eight_m0 (up ha (by norm_num))
  have h_iterate_bound_9 : 4 * (G (g_cubed_times_twelve g) + 2) * G (g_cubed_times_twelve g) * G k ≤ G^[8] b :=
    mul_le_iterate_bound hG iterated_growth_bound (up hc (by norm_num))
  have hg' : composite_index G g k ≤ G^[11] b :=
    sum_le_iterate_bound hG (up (apply_G_le_iterate_bound hG h_iterate_bound_12) (by norm_num)) (up h_iterate_bound_9 (by norm_num))
  have he : G (composite_index G g k) ≤ G^[12] b := apply_G_le_iterate_bound hG hg'
  have h_vanishing_graded : G (g_cubed_times_twelve g + G (composite_index G g k)) ≤ G^[14] b :=
    apply_G_le_iterate_bound hG (sum_le_iterate_bound hG (up hn (by norm_num)) he)
  have v_le_bound_expr : G (g_cubed_times_twelve g + kappa_bound G g + G (composite_index G g k)) ≤ G^[14] b :=
    apply_G_le_iterate_bound hG (sum_le_iterate_bound hG (up n_le_h_times_k (by norm_num)) he)
  have hKc : G (g_cubed_times_twelve g + kappa_bound G g) ≤ G^[9] b := apply_G_le_iterate_bound hG n_le_h_times_k
  have hae : G (g_cubed_times_twelve g) * G (composite_index G g k) ≤ G^[13] b := mul_le_iterate_bound hG (up ha (by
      norm_num)) he
  have hs1 : G (g_cubed_times_twelve g) * G (composite_index G g k) + G (g_cubed_times_twelve g + kappa_bound G g) ≤ G^[14]
      b :=
    sum_le_iterate_bound hG hae (up hKc (by norm_num))
  have pfaffian_as_determinant_of_submatrix : (G (g_cubed_times_twelve g) + 2) *
      (G (g_cubed_times_twelve g) * G (composite_index G g k) + G (g_cubed_times_twelve g + kappa_bound G g)) ≤ G^[15] b :=
    mul_le_iterate_bound hG (up main_implication_one_holds_number_theoretic_transfer (by norm_num)) hs1
  have h_unit_valuation := sum_le_iterate_bound hG (up hae (by norm_num)) pfaffian_as_determinant_of_submatrix
  have h_matroid_closure := sum_le_iterate_bound hG h_unit_valuation (up ha (by norm_num))
  have h_degree_triple_prop := sum_le_iterate_bound hG h_matroid_closure (up h1 (by norm_num))
  have h_dual_pair := mul_le_iterate_bound hG (up h2 (by norm_num)) h_degree_triple_prop
  have hM : degree_bound_expr G g k ≤ G^[20] b := sum_le_iterate_bound hG (up h1 (by norm_num)) h_dual_pair
  have hc1 : 1 + G k ≤ G^[5] b := sum_le_iterate_bound hG (up h1 (by norm_num)) (up hc (by norm_num))
  have hac : G (g_cubed_times_twelve g) * (1 + G k) ≤ G^[6] b := mul_le_iterate_bound hG (up ha (by norm_num)) hc1
  have hM1 : 1 + degree_bound_expr G g k ≤ G^[21] b := sum_le_iterate_bound hG (up h1 (by norm_num)) hM
  have h_iterate_bound_8 := mul_le_iterate_bound hG (up hac (by norm_num)) hM1
  have hΛ : exponent_bound_iterate_growth_counting_bounds G g k ≤ G^[23] b := sum_le_iterate_bound hG h_iterate_bound_8 (up hae (by norm_num))
  have g_iterated_bound : G (k + exponent_bound_iterate_growth_counting_bounds G g k) ≤ G^[25] b :=
    apply_G_le_iterate_bound hG (sum_le_iterate_bound hG (up transition_matrix_existence (by norm_num)) hΛ)
  have choice_I2_lower_bound := sum_le_iterate_bound hG (up v_le_bound_expr (by norm_num)) g_iterated_bound
  have choice_alpha_exponential_bound := sum_le_iterate_bound hG (up h_vanishing_graded (by norm_num)) choice_I2_lower_bound
  exact sum_le_iterate_bound hG (up ha (by norm_num)) choice_alpha_exponential_bound

private theorem final_cost_bound {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (g d : ℕ) :
    (∑ k ∈ Finset.range (d + 1), main_count_bound G g k) * (2 * g_cubed_times_twelve g) ≤ G^[99] (g + d) := by
  set b := g + d
  have up : ∀ {i j x : ℕ}, x ≤ G^[i] b → i ≤ j → x ≤ G^[j] b := fun hx hij => iterate_upper_bound_transitivity_teichmuller_lift_construction hG
      hx hij
  have hsum : ∑ k ∈ Finset.range (d + 1), main_count_bound G g k ≤ (d + 1) * G^[28] b := by
    calc ∑ k ∈ Finset.range (d + 1), main_count_bound G g k ≤ ∑ _k ∈ Finset.range (d + 1), G^[28] b :=
          Finset.sum_le_sum fun k hk => main_count_bound_iterate hG (by omega)
            (by have := Finset.mem_range.1 hk; omega)
      _ = (d + 1) * G^[28] b := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
  have moller_column_decomposition : d + 1 ≤ G^[2] b := sum_le_iterate_bound hG (up (show d ≤ G^[0] b by simp [b]) (by norm_num))
    (small_value_iterate_bound hG b (by norm_num))
  have hs := mul_le_iterate_bound hG (up moller_column_decomposition (by norm_num)) (le_refl (G^[28] b))
  have hg0 : g ≤ G^[0] b := by simp [b]
  have hgg : g * g ≤ G^[1] b := mul_le_iterate_bound hG hg0 hg0
  have h_iterate_bound_18 : g * g * g ≤ G^[2] b := mul_le_iterate_bound hG hgg (up hg0 (by norm_num))
  have h4 : 4 ≤ G^[1] b := small_value_iterate_bound hG b le_rfl
  have pow_k_eq_16 : 4 * 4 ≤ G^[2] b := mul_le_iterate_bound hG h4 h4
  have h2 : 2 ≤ G^[1] b := small_value_iterate_bound hG b (by norm_num)
  have h2n : 2 * g_cubed_times_twelve g ≤ G^[4] b := by
    have h_product_bound_3 := mul_le_iterate_bound hG pow_k_eq_16 h_iterate_bound_18
    have := mul_le_iterate_bound hG (up h2 (by norm_num)) h_product_bound_3
    calc 2 * g_cubed_times_twelve g = 2 * (12 * (g * g * g)) := by simp only [g_cubed_times_twelve]; ring
      _ ≤ 2 * (4 * 4 * (g * g * g)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by norm_num))
      _ ≤ _ := this
  have H_product_rule := mul_le_iterate_bound hG (hsum.trans hs) (up h2n (by norm_num))
  exact up H_product_rule (by norm_num)

end iterate_growth_counting_bounds

theorem main_theorem_7 : iterate_growth_counting_bounds := by
  intro hV hM hF G G' hGG' hW hSub hL hK hB F _ _ K _ _ hKc hg2
  obtain ⟨hG, hG'⟩ := hGG'
  obtain ⟨G₀, t, y, hm, total_coeff_degree, exists_orthogonal_nilpotent_element⟩ := singleton_case_implication.minimal_height_poly_exists hM hKc rfl hg2
  set n := g_cubed_times_twelve (kaehler_differential_rank F K) with hn
  set bounded_by_m := ∑ k ∈ Finset.range (finrank ℚ F + 1), iterate_growth_counting_bounds.main_count_bound G (kaehler_differential_rank F K) k
      with h_l1_norm_height
  have h_intro_var_20 : ((fun O : upper_range_set F K => valuation_apply_x O t) '' Set.univ).encard ≤ bounded_by_m :=
    iterate_growth_counting_bounds.encard_bound_via_finite_subsets _ fun S _ hS =>
      iterate_growth_counting_bounds.counting_bound_finite_set hG hF hW hSub hL hK hB hg2 _ G₀ t y rfl hKc rfl hm total_coeff_degree
          exists_orthogonal_nilpotent_element S hS
  have hfin : ((fun O : upper_range_set F K => valuation_apply_x O t) '' Set.univ).Finite := Set.finite_of_encard_le_coe
      h_intro_var_20
  have hpos : 0 < finrank F⟮t⟯ K := by
    rw [← hm.natDegree_eq]
    exact hm.natDegree_pos
  have hfd : FiniteDimensional F⟮t⟯ K := Module.finite_of_finrank_pos hpos
  have last_component_2 : ∀ c : F, {O : upper_range_set F K | valuation_apply_x O t = c}.encard ≤ ((2 * n : ℕ) : ℕ∞) := by
    intro c
    refine ((hV F K).2 t hm.transcendental hfd c).trans ?_
    have : finrank F⟮t⟯ K ≤ n := by
      rw [← hm.natDegree_eq]
      exact total_coeff_degree.1
    exact_mod_cast (by omega : 2 * finrank F⟮t⟯ K ≤ 2 * n)
  have hcover : (Set.univ : Set (upper_range_set F K)) ⊆ ⋃ c ∈ hfin.toFinset, {O | valuation_apply_x O t = c} := by
    intro O _
    exact Set.mem_biUnion (hfin.mem_toFinset.2 ⟨O, trivial, rfl⟩) rfl
  have h_factorization_8 : (upper_range_set F K).encard ≤ ((bounded_by_m * (2 * n) : ℕ) : ℕ∞) := by
    have e1 : (upper_range_set F K).encard = (Set.univ : Set (upper_range_set F K)).encard := by
      rw [Set.encard_univ]
      rfl
    rw [e1]
    refine (Set.encard_le_encard hcover).trans ((singleton_case_implication.encard_union_le_sum _ _).trans ?_)
    refine (Finset.sum_le_sum fun c _ => last_component_2 c).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcard : (hfin.toFinset.card : ℕ∞) ≤ bounded_by_m := by
      rw [← Set.Finite.encard_eq_coe_toFinset_card]
      exact h_intro_var_20
    push_cast
    gcongr
  refine h_factorization_8.trans ?_
  exact_mod_cast (iterate_growth_counting_bounds.final_cost_bound hG (kaehler_differential_rank F K) (finrank ℚ F)).trans (hG' _)

end valuation_height_bounds_4.heights_valuations_kahler
