import Proofs.minkowski_lattice_bound
section

noncomputable section
namespace multivariate_polynomial_homogeneous.polynomial_system_degree_bounds
open bounded_height_framework bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
open _root_.NumberField Matrix

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

theorem norm_of_finite_place_ge_two (v : FinitePlace K) : (2 : ℝ) ≤ finite_place_abs_norm_height_and_lattice_definitions v := by
  have h0 : Ideal.absNorm v.maximalIdeal.asIdeal ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]
    exact v.maximalIdeal.ne_bot
  have h1 : Ideal.absNorm v.maximalIdeal.asIdeal ≠ 1 := by
    rw [Ne, Ideal.absNorm_eq_one_iff]
    exact v.maximalIdeal.isPrime.ne_top
  have h2 : 2 ≤ Ideal.absNorm v.maximalIdeal.asIdeal := by omega
  unfold finite_place_abs_norm_height_and_lattice_definitions
  exact_mod_cast h2

theorem finite_place_integral_le_one_height_and_lattice_definitions (v : FinitePlace K) {y : K} (hy : IsIntegral ℤ y) :
    v y ≤ 1 := by
  have h := FinitePlace.norm_le_one K v.maximalIdeal (⟨y, hy⟩ : 𝓞 K)
  rw [FinitePlace.norm_embedding_eq] at h
  exact h

omit [NumberField K] in
theorem dot_product_preserves_integrality {l z : Fin n → K} (hl : ∀ j, IsIntegral ℤ (l j))
    (hz : ∀ j, IsIntegral ℤ (z j)) : IsIntegral ℤ (l ⬝ᵥ z) := by
  unfold dotProduct
  exact IsIntegral.sum _ fun j _ => (hl j).mul (hz j)

theorem infinite_place_dot_product_bound (w : InfinitePlace K) {l : Fin n → K} {h₁ : ℝ}
    (hl : ∀ j, house (l j) ≤ Real.exp h₁) (z : Fin n → K) :
    w (l ⬝ᵥ z) ≤ n * Real.exp h₁ * infinite_place_sup_norm_height_and_lattice_definitions w z := by
  have key : ∀ j, ‖w.embedding (l j * z j)‖ ≤ Real.exp h₁ * infinite_place_sup_norm_height_and_lattice_definitions w z := by
    intro j
    rw [map_mul, norm_mul, InfinitePlace.norm_embedding_eq w (z j)]
    exact mul_le_mul ((norm_embedding_le_house _ _).trans (hl j))
      (le_ciSup (Finite.bddAbove_range fun i => w (z i)) j) (apply_nonneg w _)
      (Real.exp_pos _).le
  rw [← InfinitePlace.norm_embedding_eq]
  unfold dotProduct
  rw [map_sum]
  calc ‖∑ j, w.embedding (l j * z j)‖ ≤ ∑ j, ‖w.embedding (l j * z j)‖ := norm_sum_le _ _
    _ ≤ ∑ _j : Fin n, Real.exp h₁ * infinite_place_sup_norm_height_and_lattice_definitions w z := Finset.sum_le_sum fun j _ => key j
    _ = n * Real.exp h₁ * infinite_place_sup_norm_height_and_lattice_definitions w z := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring

def finite_place_log_exponent (v : FinitePlace K) (y : K) : ℕ := ⌊-Real.log (v y) / Real.log (finite_place_abs_norm_height_and_lattice_definitions v)⌋₊

theorem log_exponent_lower_bound (v : FinitePlace K) {y : K} (hy : y ≠ 0) (hy1 : v y ≤ 1) :
    (finite_place_log_exponent v y : ℝ) * Real.log (finite_place_abs_norm_height_and_lattice_definitions v) ≤ -Real.log (v y) := by
  have hN : 0 < Real.log (finite_place_abs_norm_height_and_lattice_definitions v) := Real.log_pos (by linarith [norm_of_finite_place_ge_two v])
  have hr : 0 ≤ -Real.log (v y) / Real.log (finite_place_abs_norm_height_and_lattice_definitions v) :=
    div_nonneg (neg_nonneg.mpr (Real.log_nonpos (apply_nonneg v y) hy1)) hN.le
  have h := Nat.floor_le hr
  unfold finite_place_log_exponent
  calc (⌊-Real.log (v y) / Real.log (finite_place_abs_norm_height_and_lattice_definitions v)⌋₊ : ℝ) * Real.log (finite_place_abs_norm_height_and_lattice_definitions v)
      ≤ -Real.log (v y) / Real.log (finite_place_abs_norm_height_and_lattice_definitions v) * Real.log (finite_place_abs_norm_height_and_lattice_definitions v) :=
        mul_le_mul_of_nonneg_right h hN.le
    _ = -Real.log (v y) := div_mul_cancel₀ _ hN.ne'

theorem log_exponent_upper_bound (v : FinitePlace K) (y : K) :
    -Real.log (v y) - Real.log (finite_place_abs_norm_height_and_lattice_definitions v) ≤ (finite_place_log_exponent v y : ℝ) * Real.log (finite_place_abs_norm_height_and_lattice_definitions v) := by
  have hN : 0 < Real.log (finite_place_abs_norm_height_and_lattice_definitions v) := Real.log_pos (by linarith [norm_of_finite_place_ge_two v])
  have h := Nat.lt_floor_add_one (-Real.log (v y) / Real.log (finite_place_abs_norm_height_and_lattice_definitions v))
  unfold finite_place_log_exponent
  have h2 : (-Real.log (v y) / Real.log (finite_place_abs_norm_height_and_lattice_definitions v) - 1) * Real.log (finite_place_abs_norm_height_and_lattice_definitions v) ≤
      (⌊-Real.log (v y) / Real.log (finite_place_abs_norm_height_and_lattice_definitions v)⌋₊ : ℝ) * Real.log (finite_place_abs_norm_height_and_lattice_definitions v) :=
    mul_le_mul_of_nonneg_right (by linarith) hN.le
  rw [sub_mul, div_mul_cancel₀ _ hN.ne', one_mul] at h2
  exact h2

theorem valuation_power_bound_height_and_lattice_definitions (v : FinitePlace K) {y : K} (hy : y ≠ 0) (hy1 : v y ≤ 1) :
    v y ≤ finite_place_abs_norm_height_and_lattice_definitions v ^ (-(finite_place_log_exponent v y : ℤ)) := by
  have valuation_bound_submodule_2 : 0 < finite_place_abs_norm_height_and_lattice_definitions v := by linarith [norm_of_finite_place_ge_two v]
  have boolean_component_weight : 0 < v y := FinitePlace.pos_iff.mpr hy
  rw [← Real.log_le_log_iff boolean_component_weight (zpow_pos valuation_bound_submodule_2 _), Real.log_zpow]
  have := log_exponent_lower_bound v hy hy1
  push_cast
  linarith

theorem inf_component_dot_product {R : ℕ} (L : Fin R → Fin n → K) (T : Finset (FinitePlace K))
    (h_infinite_place : InfinitePlace K → Fin n → Fin R) (main_upper_bound_expression : FinitePlace K → Fin n → Fin R)
    (w : InfinitePlace K) (z : Fin n → K) (i : Fin n) :
    ((zeta_function_structure.mk_place_matrix_data L T h_infinite_place main_upper_bound_expression).inf w *ᵥ z) i = L (h_infinite_place w i) ⬝ᵥ z := by
  simp [zeta_function_structure.mk_place_matrix_data, Matrix.mulVec, dotProduct]

theorem fin_component_dot_product {R : ℕ} (L : Fin R → Fin n → K) (T : Finset (FinitePlace K))
    (h_infinite_place : InfinitePlace K → Fin n → Fin R) (main_upper_bound_expression : FinitePlace K → Fin n → Fin R)
    (v : FinitePlace K) (z : Fin n → K) (i : Fin n) :
    ((zeta_function_structure.mk_place_matrix_data L T h_infinite_place main_upper_bound_expression).fin v *ᵥ z) i = L (main_upper_bound_expression v i) ⬝ᵥ z := by
  simp [zeta_function_structure.mk_place_matrix_data, Matrix.mulVec, dotProduct]

theorem x_in_admissible_set {R : ℕ} (L : Fin R → Fin n → K) (T : Finset (FinitePlace K))
    (h_infinite_place : InfinitePlace K → Fin n → Fin R) (main_upper_bound_expression : FinitePlace K → Fin n → Fin R) {x : Fin n → K}
    (h_one_le_pow_4 : ∀ r j, IsIntegral ℤ (L r j)) (hxi : ∀ j, IsIntegral ℤ (x j))
    (hT : ∀ v ∈ T, ∀ i, L (main_upper_bound_expression v i) ⬝ᵥ x ≠ 0) :
    x ∈ energy_vector (zeta_function_structure.mk_place_matrix_data L T h_infinite_place main_upper_bound_expression) (fun v i => finite_place_log_exponent v (L (main_upper_bound_expression v i) ⬝ᵥ x)) := by
  refine ⟨hxi, fun v boolean_component_weight i => ?_⟩
  rw [fin_component_dot_product]
  exact valuation_power_bound_height_and_lattice_definitions v (hT v boolean_component_weight i)
    (finite_place_integral_le_one_height_and_lattice_definitions v (dot_product_preserves_integrality (h_one_le_pow_4 _) hxi))

theorem log_sum_equals_one {R : ℕ} (L : Fin R → Fin n → K) (T : Finset (FinitePlace K))
    (h_infinite_place : InfinitePlace K → Fin n → Fin R) (main_upper_bound_expression : FinitePlace K → Fin n → Fin R) {x : Fin n → K}
    (hn : 0 < n) (hI : ∀ w i, L (h_infinite_place w i) ⬝ᵥ x ≠ 0) :
    archimedean_height (zeta_function_structure.mk_place_matrix_data L T h_infinite_place main_upper_bound_expression)
      (fun (w : InfinitePlace K) i => Real.log (w (L (h_infinite_place w i) ⬝ᵥ x))) x = 1 := by
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have key : ∀ (w : InfinitePlace K) i, Real.exp (-Real.log (w (L (h_infinite_place w i) ⬝ᵥ x))) *
      w (((zeta_function_structure.mk_place_matrix_data L T h_infinite_place main_upper_bound_expression).inf w *ᵥ x) i) = 1 := by
    intro w i
    have hp : 0 < w (L (h_infinite_place w i) ⬝ᵥ x) := InfinitePlace.pos_iff.mpr (hI w i)
    rw [inf_component_dot_product, Real.exp_neg, Real.exp_log hp]
    exact inv_mul_cancel₀ hp.ne'
  unfold archimedean_height
  simp only [key, ciSup_const]

theorem injective_sum_reindex {R : ℕ} (f : Fin n → Fin R) (hf : Function.Injective f)
    (g : Fin R → ℝ) : ∑ i, g (f i) = ∑ r, if ∃ i, f i = r then g r else 0 := by
  classical
  rw [← Finset.sum_filter]
  have e : Finset.univ.filter (fun r => ∃ i, f i = r) = Finset.univ.image f := by
    ext r
    simp
  rw [e, Finset.sum_image fun i _ j _ h => hf h]

theorem log_sum_bound_by_degree {y : K} (hy : y ≠ 0) (hyi : IsIntegral ℤ y) {B : ℝ}
    (hB0 : 0 ≤ B) (hB : ∀ w : InfinitePlace K, Real.log (w y) ≤ B) (P : InfinitePlace K → Prop)
    [DecidablePred P] (Q : Finset (FinitePlace K)) :
    (∑ w : InfinitePlace K, if P w then (w.mult : ℝ) * -Real.log (w y) else 0) +
      ∑ v ∈ Q, -Real.log (v y) ≤
      (Module.finrank ℚ K : ℝ) * B := by
  classical
  have hwp : ∀ w : InfinitePlace K, 0 < w y := fun w => InfinitePlace.pos_iff.mpr hy
  have hvp : ∀ v : FinitePlace K, 0 < v y := fun v => FinitePlace.pos_iff.mpr hy
  have hsupp : (Function.mulSupport fun v : FinitePlace K => v y).Finite :=
    FinitePlace.hasFiniteMulSupport hy
  have hfin : ∏ᶠ v : FinitePlace K, v y ≤ ∏ v ∈ Q, v y := by
    have hsub : Function.mulSupport (fun v : FinitePlace K => v y) ⊆ ↑(hsupp.toFinset ∪ Q) :=
      fun v boolean_component_weight => Finset.mem_coe.mpr (Finset.mem_union_left _ (hsupp.mem_toFinset.mpr boolean_component_weight))
    rw [finprod_eq_prod_of_mulSupport_subset _ hsub,
      ← Finset.prod_sdiff (Finset.subset_union_right (s₁ := hsupp.toFinset))]
    have hle : ∏ v ∈ (hsupp.toFinset ∪ Q) \ Q, v y ≤ 1 :=
      Finset.prod_le_one₀ (fun v _ => (hvp v).le) fun v _ => finite_place_integral_le_one_height_and_lattice_definitions v hyi
    calc (∏ v ∈ (hsupp.toFinset ∪ Q) \ Q, v y) * ∏ v ∈ Q, v y ≤ 1 * ∏ v ∈ Q, v y :=
          mul_le_mul_of_nonneg_right hle (Finset.prod_nonneg fun v _ => (hvp v).le)
      _ = ∏ v ∈ Q, v y := one_mul _
  have hI0 : 0 < ∏ w : InfinitePlace K, w y ^ w.mult :=
    Finset.prod_pos fun w _ => pow_pos (hwp w) _
  have h_log_height_nonneg_2 : 0 < ∏ v ∈ Q, v y := Finset.prod_pos fun v _ => hvp v
  have h1 : 1 ≤ (∏ w : InfinitePlace K, w y ^ w.mult) * ∏ v ∈ Q, v y := by
    rw [← prod_abs_eq_one hy]
    exact mul_le_mul_of_nonneg_left hfin hI0.le
  have h2 : 0 ≤ (∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (w y)) +
      ∑ v ∈ Q, Real.log (v y) := by
    have h3 := Real.log_nonneg h1
    rw [Real.log_mul hI0.ne' h_log_height_nonneg_2.ne', Real.log_prod (fun w _ => (pow_pos (hwp w) _).ne'),
      Real.log_prod (fun v _ => (hvp v).ne')] at h3
    simpa only [Real.log_pow] using h3
  have h4 : ∀ w : InfinitePlace K, (if P w then (w.mult : ℝ) * -Real.log (w y) else 0) +
      (w.mult : ℝ) * Real.log (w y) ≤ (w.mult : ℝ) * B := by
    intro w
    have hm : (0 : ℝ) ≤ w.mult := Nat.cast_nonneg _
    split_ifs
    · nlinarith
    · simpa using mul_le_mul_of_nonneg_left (hB w) hm
  have h5 : ∑ w : InfinitePlace K, (w.mult : ℝ) * B = (Module.finrank ℚ K : ℝ) * B := by
    rw [← Finset.sum_mul, ← Nat.cast_sum, InfinitePlace.sum_mult_eq]
  have reduction_coordinate_height_dichotomy := Finset.sum_le_sum fun w (_ : w ∈ Finset.univ) => h4 w
  rw [Finset.sum_add_distrib, h5] at reduction_coordinate_height_dichotomy
  have h7 : ∑ v ∈ Q, -Real.log (v y) = -∑ v ∈ Q, Real.log (v y) :=
    Finset.sum_neg_distrib _
  linarith

theorem combined_log_bound_height_and_lattice_definitions {R : ℕ} (L : Fin R → Fin n → K) (T : Finset (FinitePlace K))
    (h_infinite_place : InfinitePlace K → Fin n → Fin R) (main_upper_bound_expression : FinitePlace K → Fin n → Fin R)
    (hF : pair_nonvanishing_indexed_family L T h_infinite_place main_upper_bound_expression) {x : Fin n → K} (h_one_le_pow_4 : ∀ r j, IsIntegral ℤ (L r j))
    (hxi : ∀ j, IsIntegral ℤ (x j)) (hT : ∀ v ∈ T, ∀ i, L (main_upper_bound_expression v i) ⬝ᵥ x ≠ 0) {B : ℝ}
    (hB0 : 0 ≤ B) (hB : ∀ r (w : InfinitePlace K), Real.log (w (L r ⬝ᵥ x)) ≤ B) :
    -lattice_volume_bound (zeta_function_structure.mk_place_matrix_data L T h_infinite_place main_upper_bound_expression) (fun v i => finite_place_log_exponent v (L (main_upper_bound_expression v i) ⬝ᵥ x))
      (fun (w : InfinitePlace K) i => Real.log (w (L (h_infinite_place w i) ⬝ᵥ x))) ≤
        R * (Module.finrank ℚ K) * B := by
  classical
  have h_injective : ∀ w, Function.Injective (h_infinite_place w) := fun w =>
    Function.Injective.of_comp (f := L) (g := h_infinite_place w) (hF.1 w).injective
  have alg_map_injective : ∀ v ∈ T, Function.Injective (main_upper_bound_expression v) := fun v boolean_component_weight =>
    Function.Injective.of_comp (f := L) (g := main_upper_bound_expression v) (hF.2 v boolean_component_weight).injective
  have ha : ∀ v ∈ T, ∀ i, (finite_place_log_exponent v (L (main_upper_bound_expression v i) ⬝ᵥ x) : ℝ) * Real.log (finite_place_abs_norm_height_and_lattice_definitions v) ≤
      -Real.log (v (L (main_upper_bound_expression v i) ⬝ᵥ x)) := fun v boolean_component_weight i =>
    log_exponent_lower_bound v (hT v boolean_component_weight i)
      (finite_place_integral_le_one_height_and_lattice_definitions v (dot_product_preserves_integrality (h_one_le_pow_4 _) hxi))
  have mixed_sub : -lattice_volume_bound (zeta_function_structure.mk_place_matrix_data L T h_infinite_place main_upper_bound_expression) (fun v i => finite_place_log_exponent v (L (main_upper_bound_expression v i) ⬝ᵥ x))
      (fun (w : InfinitePlace K) i => Real.log (w (L (h_infinite_place w i) ⬝ᵥ x))) ≤
      (∑ w : InfinitePlace K, ∑ i, (w.mult : ℝ) * -Real.log (w (L (h_infinite_place w i) ⬝ᵥ x))) +
        ∑ v ∈ T, ∑ i, -Real.log (v (L (main_upper_bound_expression v i) ⬝ᵥ x)) := by
    have h1 : ∑ v ∈ T, ∑ i, (finite_place_log_exponent v (L (main_upper_bound_expression v i) ⬝ᵥ x) : ℝ) * Real.log (finite_place_abs_norm_height_and_lattice_definitions v) ≤
        ∑ v ∈ T, ∑ i, -Real.log (v (L (main_upper_bound_expression v i) ⬝ᵥ x)) :=
      Finset.sum_le_sum fun v boolean_component_weight => Finset.sum_le_sum fun i _ => ha v boolean_component_weight i
    have h2 : ∑ w : InfinitePlace K, (w.mult : ℝ) * ∑ i, Real.log (w (L (h_infinite_place w i) ⬝ᵥ x)) =
        -∑ w : InfinitePlace K, ∑ i, (w.mult : ℝ) * -Real.log (w (L (h_infinite_place w i) ⬝ᵥ x)) := by
      simp only [Finset.mul_sum, mul_neg, Finset.sum_neg_distrib, neg_neg]
    simp only [lattice_volume_bound, zeta_function_structure.mk_place_matrix_data]
    linarith
  have h_nat_sum_eq : ∀ w : InfinitePlace K, ∑ i, (w.mult : ℝ) * -Real.log (w (L (h_infinite_place w i) ⬝ᵥ x)) =
      ∑ r, if ∃ i, h_infinite_place w i = r then (w.mult : ℝ) * -Real.log (w (L r ⬝ᵥ x)) else 0 := fun w =>
    injective_sum_reindex (h_infinite_place w) (h_injective w) fun r => (w.mult : ℝ) * -Real.log (w (L r ⬝ᵥ x))
  have monomial_basis_function : ∀ v ∈ T, ∑ i, -Real.log (v (L (main_upper_bound_expression v i) ⬝ᵥ x)) =
      ∑ r, if ∃ i, main_upper_bound_expression v i = r then -Real.log (v (L r ⬝ᵥ x)) else 0 := fun v boolean_component_weight =>
    injective_sum_reindex (main_upper_bound_expression v) (alg_map_injective v boolean_component_weight) fun r => -Real.log (v (L r ⬝ᵥ x))
  rw [Finset.sum_congr rfl fun w _ => h_nat_sum_eq w, Finset.sum_congr rfl monomial_basis_function, Finset.sum_comm,
    Finset.sum_comm (s := T), ← Finset.sum_add_distrib] at mixed_sub
  have almost_everywhere_main_result : ∀ r, (∑ w : InfinitePlace K,
      if ∃ i, h_infinite_place w i = r then (w.mult : ℝ) * -Real.log (w (L r ⬝ᵥ x)) else 0) +
      ∑ v ∈ T, (if ∃ i, main_upper_bound_expression v i = r then -Real.log (v (L r ⬝ᵥ x)) else 0) ≤
      (Module.finrank ℚ K : ℝ) * B := by
    intro r
    by_cases h0 : L r ⬝ᵥ x = 0
    · simp only [h0, map_zero, Real.log_zero, neg_zero, mul_zero, ite_self,
        Finset.sum_const_zero, add_zero]
      exact mul_nonneg (Nat.cast_nonneg _) hB0
    · rw [← Finset.sum_filter (s := T)]
      exact log_sum_bound_by_degree h0 (dot_product_preserves_integrality (h_one_le_pow_4 r) hxi) hB0
        (fun w => hB r w) (fun w => ∃ i, h_infinite_place w i = r) _
  have h3 := Finset.sum_le_sum fun r (_ : r ∈ Finset.univ) => almost_everywhere_main_result r
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h3
  linarith

omit [NumberField K] in
theorem infinite_place_norm_positive (w : InfinitePlace K) {x : Fin n → K} (hx : x ≠ 0) :
    0 < infinite_place_sup_norm_height_and_lattice_definitions w x := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hx
  exact lt_of_lt_of_le (InfinitePlace.pos_iff.mpr hj)
    (le_ciSup (f := fun i => w (x i)) (Finite.bddAbove_range _) j)

theorem finite_place_eval_pos (v : FinitePlace K) {x : Fin n → K} (hx : x ≠ 0) :
    0 < finite_place_sup_norm v x := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hx
  exact lt_of_lt_of_le (FinitePlace.pos_iff.mpr hj)
    (le_ciSup (f := fun i => v (x i)) (Finite.bddAbove_range _) j)

theorem lhs_positivity {R : ℕ} (L : Fin R → Fin n → K) (T : Finset (FinitePlace K))
    (h_infinite_place : InfinitePlace K → Fin n → Fin R) (main_upper_bound_expression : FinitePlace K → Fin n → Fin R) {x : Fin n → K}
    (hx : x ≠ 0) (hI : ∀ w i, L (h_infinite_place w i) ⬝ᵥ x ≠ 0) (hT : ∀ v ∈ T, ∀ i, L (main_upper_bound_expression v i) ⬝ᵥ x ≠ 0) :
    0 < lhs L T h_infinite_place main_upper_bound_expression x := by
  have log_lead_exists : ∀ v : FinitePlace K, 0 < finite_place_sup_norm v x := fun v => finite_place_eval_pos v hx
  unfold lhs
  exact mul_pos (Finset.prod_pos fun w _ => Finset.prod_pos fun i _ =>
      pow_pos (div_pos (InfinitePlace.pos_iff.mpr (hI w i)) (infinite_place_norm_positive w hx)) _)
    (Finset.prod_pos fun v boolean_component_weight => Finset.prod_pos fun i _ =>
      div_pos (FinitePlace.pos_iff.mpr (hT v boolean_component_weight i)) (log_lead_exists v))

theorem lhs_log_decomposition {R : ℕ} (L : Fin R → Fin n → K) (T : Finset (FinitePlace K))
    (h_infinite_place : InfinitePlace K → Fin n → Fin R) (main_upper_bound_expression : FinitePlace K → Fin n → Fin R) {x : Fin n → K}
    (hx : x ≠ 0) (hI : ∀ w i, L (h_infinite_place w i) ⬝ᵥ x ≠ 0) (hT : ∀ v ∈ T, ∀ i, L (main_upper_bound_expression v i) ⬝ᵥ x ≠ 0) :
    Real.log (lhs L T h_infinite_place main_upper_bound_expression x) =
      (∑ w : InfinitePlace K,
        (w.mult : ℝ) * ∑ i, (Real.log (w (L (h_infinite_place w i) ⬝ᵥ x)) - Real.log (infinite_place_sup_norm_height_and_lattice_definitions w x))) +
        ∑ v ∈ T, ∑ i, (Real.log (v (L (main_upper_bound_expression v i) ⬝ᵥ x)) - Real.log (finite_place_sup_norm v x)) := by
  have hnI : ∀ w : InfinitePlace K, 0 < infinite_place_sup_norm_height_and_lattice_definitions w x := fun w => infinite_place_norm_positive w hx
  have log_lead_exists : ∀ v : FinitePlace K, 0 < finite_place_sup_norm v x := fun v => finite_place_eval_pos v hx
  have project_onto_lie_g : ∀ w i, 0 < (w (L (h_infinite_place w i) ⬝ᵥ x) / infinite_place_sup_norm_height_and_lattice_definitions w x) ^ w.mult := fun w i =>
    pow_pos (div_pos (InfinitePlace.pos_iff.mpr (hI w i)) (hnI w)) _
  have F_j_maps_into_G : ∀ v ∈ T, ∀ i, 0 < v (L (main_upper_bound_expression v i) ⬝ᵥ x) / finite_place_sup_norm v x := fun v boolean_component_weight i =>
    div_pos (FinitePlace.pos_iff.mpr (hT v boolean_component_weight i)) (log_lead_exists v)
  unfold lhs
  rw [Real.log_mul (Finset.prod_pos fun w _ => Finset.prod_pos fun i _ => project_onto_lie_g w i).ne'
      (Finset.prod_pos fun v boolean_component_weight => Finset.prod_pos fun i _ => F_j_maps_into_G v boolean_component_weight i).ne',
    Real.log_prod (fun w _ => (Finset.prod_pos fun i _ => project_onto_lie_g w i).ne'),
    Real.log_prod (fun v boolean_component_weight => (Finset.prod_pos fun i _ => F_j_maps_into_G v boolean_component_weight i).ne')]
  congr 1
  · refine Finset.sum_congr rfl fun w _ => ?_
    rw [Real.log_prod (fun i _ => (project_onto_lie_g w i).ne'), Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.log_pow, Real.log_div (InfinitePlace.pos_iff.mpr (hI w i)).ne' (hnI w).ne']
  · refine Finset.sum_congr rfl fun v boolean_component_weight => ?_
    rw [Real.log_prod (fun i _ => (F_j_maps_into_G v boolean_component_weight i).ne')]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.log_div (FinitePlace.pos_iff.mpr (hT v boolean_component_weight i)).ne' (log_lead_exists v).ne']

omit [NumberField K] in
theorem infinite_place_nat_cast_height_and_lattice_definitions (w : InfinitePlace K) (m : ℕ) : w (m : K) = m := by
  rw [← InfinitePlace.norm_embedding_eq, map_natCast, Complex.norm_natCast]

omit [NumberField K] in
theorem nat_cast_is_integral_height_and_lattice_definitions (m : ℕ) : IsIntegral ℤ (m : K) := by
  simpa using (isIntegral_algebraMap : IsIntegral ℤ (algebraMap ℤ K (m : ℤ)))

theorem scaled_lhs_upper_bound {R : ℕ} (L L' : Fin R → Fin n → K) (m : Fin R → ℕ)
    (hL' : ∀ r j, L' r j = (m r : K) * L r j) (T : Finset (FinitePlace K))
    (h_infinite_place : InfinitePlace K → Fin n → Fin R) (main_upper_bound_expression : FinitePlace K → Fin n → Fin R) {x : Fin n → K}
    (hx : x ≠ 0) (hxi : ∀ j, IsIntegral ℤ (x j)) (hm : ∀ r, 0 < m r) {c : ℝ}
    (hc : ∀ r, Real.log (m r) ≤ c) (hI : ∀ w i, L (h_infinite_place w i) ⬝ᵥ x ≠ 0)
    (hT : ∀ v ∈ T, ∀ i, L (main_upper_bound_expression v i) ⬝ᵥ x ≠ 0) :
    lattice_volume_bound (zeta_function_structure.mk_place_matrix_data L' T h_infinite_place main_upper_bound_expression) (fun v i => finite_place_log_exponent v (L' (main_upper_bound_expression v i) ⬝ᵥ x))
        (fun (w : InfinitePlace K) i => Real.log (w (L' (h_infinite_place w i) ⬝ᵥ x))) ≤
      Real.log (lhs L T h_infinite_place main_upper_bound_expression x) + n * ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (infinite_place_sup_norm_height_and_lattice_definitions w x) +
        n * Real.log (product_abs_norms_finite_places T) + n * Module.finrank ℚ K * c := by
  have hnI : ∀ w : InfinitePlace K, 0 < infinite_place_sup_norm_height_and_lattice_definitions w x := fun w => infinite_place_norm_positive w hx
  have log_lead_exists : ∀ v : FinitePlace K, 0 < finite_place_sup_norm v x := fun v => finite_place_eval_pos v hx
  have h_sup_norm_le_one : ∀ v : FinitePlace K, finite_place_sup_norm v x ≤ 1 := fun v =>
    Real.iSup_le (fun j => finite_place_integral_le_one_height_and_lattice_definitions v (hxi j)) zero_le_one
  have psi_single_dot_v_eq_psi_v : ∀ r, L' r ⬝ᵥ x = (m r : K) * (L r ⬝ᵥ x) := by
    intro r
    simp only [dotProduct, hL', Finset.mul_sum, mul_assoc]
  have minpoly_nat_degree_ne_zero : ∀ r, (m r : K) ≠ 0 := fun r => by exact_mod_cast (hm r).ne'
  have power_2 : ∀ w : InfinitePlace K, (w.mult : ℝ) * ∑ i, Real.log (w (L' (h_infinite_place w i) ⬝ᵥ x)) ≤
      (w.mult : ℝ) * ∑ i, (Real.log (w (L (h_infinite_place w i) ⬝ᵥ x)) - Real.log (infinite_place_sup_norm_height_and_lattice_definitions w x)) +
        (w.mult : ℝ) * (n * (Real.log (infinite_place_sup_norm_height_and_lattice_definitions w x) + c)) := by
    intro w
    have h1 : ∑ i, Real.log (w (L' (h_infinite_place w i) ⬝ᵥ x)) ≤
        ∑ i, ((Real.log (w (L (h_infinite_place w i) ⬝ᵥ x)) - Real.log (infinite_place_sup_norm_height_and_lattice_definitions w x)) +
          (Real.log (infinite_place_sup_norm_height_and_lattice_definitions w x) + c)) := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hm0 : (0 : ℝ) < m (h_infinite_place w i) := by exact_mod_cast hm _
      rw [psi_single_dot_v_eq_psi_v, map_mul, infinite_place_nat_cast_height_and_lattice_definitions,
        Real.log_mul hm0.ne' (InfinitePlace.pos_iff.mpr (hI w i)).ne']
      linarith [hc (h_infinite_place w i)]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at h1
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
  have option_elim_selector : ∀ v ∈ T, -∑ i, (finite_place_log_exponent v (L' (main_upper_bound_expression v i) ⬝ᵥ x) : ℝ) * Real.log (finite_place_abs_norm_height_and_lattice_definitions v) ≤
      ∑ i, (Real.log (v (L (main_upper_bound_expression v i) ⬝ᵥ x)) - Real.log (finite_place_sup_norm v x)) + n * Real.log (finite_place_abs_norm_height_and_lattice_definitions v) := by
    intro v boolean_component_weight
    have h1 : ∀ i, -((finite_place_log_exponent v (L' (main_upper_bound_expression v i) ⬝ᵥ x) : ℝ) * Real.log (finite_place_abs_norm_height_and_lattice_definitions v)) ≤
        (Real.log (v (L (main_upper_bound_expression v i) ⬝ᵥ x)) - Real.log (finite_place_sup_norm v x)) + Real.log (finite_place_abs_norm_height_and_lattice_definitions v) := by
      intro i
      have hy : 0 < v (L (main_upper_bound_expression v i) ⬝ᵥ x) := FinitePlace.pos_iff.mpr (hT v boolean_component_weight i)
      have hy' : 0 < v (L' (main_upper_bound_expression v i) ⬝ᵥ x) := by
        rw [psi_single_dot_v_eq_psi_v]
        exact FinitePlace.pos_iff.mpr (mul_ne_zero (minpoly_nat_degree_ne_zero _) (hT v boolean_component_weight i))
      have hle : v (L' (main_upper_bound_expression v i) ⬝ᵥ x) ≤ v (L (main_upper_bound_expression v i) ⬝ᵥ x) := by
        rw [psi_single_dot_v_eq_psi_v, map_mul]
        exact mul_le_of_le_one_left (apply_nonneg v _)
          (finite_place_integral_le_one_height_and_lattice_definitions v (nat_cast_is_integral_height_and_lattice_definitions _))
      have h2 := log_exponent_upper_bound v (L' (main_upper_bound_expression v i) ⬝ᵥ x)
      have h3 := Real.log_le_log hy' hle
      have h4 := Real.log_nonpos (log_lead_exists v).le (h_sup_norm_le_one v)
      linarith
    calc -∑ i, (finite_place_log_exponent v (L' (main_upper_bound_expression v i) ⬝ᵥ x) : ℝ) * Real.log (finite_place_abs_norm_height_and_lattice_definitions v)
        = ∑ i, -((finite_place_log_exponent v (L' (main_upper_bound_expression v i) ⬝ᵥ x) : ℝ) * Real.log (finite_place_abs_norm_height_and_lattice_definitions v)) :=
          (Finset.sum_neg_distrib _).symm
      _ ≤ ∑ i, ((Real.log (v (L (main_upper_bound_expression v i) ⬝ᵥ x)) - Real.log (finite_place_sup_norm v x)) + Real.log (finite_place_abs_norm_height_and_lattice_definitions v)) :=
          Finset.sum_le_sum fun i _ => h1 i
      _ = ∑ i, (Real.log (v (L (main_upper_bound_expression v i) ⬝ᵥ x)) - Real.log (finite_place_sup_norm v x)) + n * Real.log (finite_place_abs_norm_height_and_lattice_definitions v) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
  have swap_flag := Finset.sum_le_sum fun w (_ : w ∈ Finset.univ) => power_2 w
  have product_cardinality_term := Finset.sum_le_sum option_elim_selector
  rw [Finset.sum_add_distrib] at swap_flag product_cardinality_term
  rw [Finset.sum_neg_distrib] at product_cardinality_term
  have e1 : ∑ w : InfinitePlace K, (w.mult : ℝ) * (n * (Real.log (infinite_place_sup_norm_height_and_lattice_definitions w x) + c)) =
      n * ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (infinite_place_sup_norm_height_and_lattice_definitions w x) +
        n * Module.finrank ℚ K * c := by
    have e2 : ∀ w : InfinitePlace K, (w.mult : ℝ) * (n * (Real.log (infinite_place_sup_norm_height_and_lattice_definitions w x) + c)) =
        n * ((w.mult : ℝ) * Real.log (infinite_place_sup_norm_height_and_lattice_definitions w x)) + n * c * (w.mult : ℝ) := fun w => by ring
    rw [Finset.sum_congr rfl fun w _ => e2 w, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, ← Nat.cast_sum, InfinitePlace.sum_mult_eq]
    ring
  have eval_rename_sum_inr_eq_aeval_map : ∑ v ∈ T, (n : ℝ) * Real.log (finite_place_abs_norm_height_and_lattice_definitions v) = n * Real.log (product_abs_norms_finite_places T) := by
    have bounded_height_and_index_main_implication : product_abs_norms_finite_places T = ∏ v ∈ T, finite_place_abs_norm_height_and_lattice_definitions v := rfl
    rw [← Finset.mul_sum, bounded_height_and_index_main_implication,
      Real.log_prod fun v _ => (lt_of_lt_of_le two_pos (norm_of_finite_place_ge_two v)).ne']
  have bounded_rational_projection_from_linear_map := lhs_log_decomposition L T h_infinite_place main_upper_bound_expression hx hI hT
  simp only [lattice_volume_bound, zeta_function_structure.mk_place_matrix_data]
  rw [e1] at swap_flag
  rw [eval_rename_sum_inr_eq_aeval_map] at product_cardinality_term
  linarith

end multivariate_polynomial_homogeneous.polynomial_system_degree_bounds
