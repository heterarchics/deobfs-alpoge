import Proofs.witt_vector_filtration_6
import Proofs.height_product_formula
import Proofs.chamber_height_bounds
import Proofs.matrix_lu_determinant_bounds
import Proofs.combinatorial_config_cardinality
import Proofs.tower_growth_iterate_bounds
import Proofs.height_recursive_inequality
import Proofs.valuation_height_identities
import Proofs.number_field_height_bounds_2
import Proofs.matrix_leading_term_telescoping
import Proofs.size_log_threshold_bounds
import Proofs.witt_vector_filtration_12

noncomputable section
namespace bounded_height_framework.witt_vector_valuation_filtration
open NumberField Module bounded_height_framework.witt_vector_valuation_filtration.product_formula_x.valuation_transfer_main
open diophantine_approximation_height_bounds (ht)

private theorem infinite_place_valuation_bound_witt_vector_valuation_filtration_3 {F ι : Type} [Field F] [NumberField F] [Fintype ι] [DecidableEq ι]
    {K D W : ℕ} {x : ι → F} {J : ℝ} {u : Bool → F} {infinite_place_coefficient_data : InfinitePlace F → monomial_kind ι}
    {κ₁ : FinitePlace F → monomial_kind ι} {S : Finset (FinitePlace F)} (hx : ∀ l, x l ≠ 0)
    (hK : auxiliary_height_condition_witt_vector_valuation_filtration_3 K D W x J u infinite_place_coefficient_data κ₁ S) (v : InfinitePlace F) (l : ι) :
    (0 ≤ (infinite_place_coefficient_data v).e l → v (x l) ≤ 1) ∧ ((infinite_place_coefficient_data v).e l < 0 → 1 ≤ v (x l)) := by
  obtain ⟨-, -, -, hu, hb⟩ := hK.2.1 v
  have h₂ := (hb l).2
  exact absolute_value_sign_from_powers v.1 (hx l) (hK.1 true).1 hu (δ := 1) le_rfl (hb l).1
    (by rw [Nat.cast_one]; exact h₂)

private theorem finite_place_valuation_bound_witt_vector_valuation_filtration_3 {F ι : Type} [Field F] [NumberField F] [Fintype ι] [DecidableEq ι]
    {K D W : ℕ} {x : ι → F} {J : ℝ} {u : Bool → F} {infinite_place_coefficient_data : InfinitePlace F → monomial_kind ι}
    {κ₁ : FinitePlace F → monomial_kind ι} {S : Finset (FinitePlace F)} (hx : ∀ l, x l ≠ 0)
    (hK : auxiliary_height_condition_witt_vector_valuation_filtration_3 K D W x J u infinite_place_coefficient_data κ₁ S) (w : FinitePlace F) (l : ι) :
    (0 ≤ (κ₁ w).e l → w (x l) ≤ 1) ∧ ((κ₁ w).e l < 0 → 1 ≤ w (x l)) := by
  obtain ⟨-, -, -, hu, hb, -⟩ := hK.2.2.1 w
  have h₂ := (hb l).2
  by_cases h2 : (κ₁ w).kind = 2
  · simp only [h2, ↓reduceIte] at h₂
    exact absolute_value_sign_from_powers w.1 (hx l) (hK.1 false).1 hu (δ := 1) le_rfl (hb l).1
      (by rw [Nat.cast_one]; exact h₂)
  · simp only [h2, ↓reduceIte, add_zero] at h₂
    exact absolute_value_sign_from_powers w.1 (hx l) (hK.1 false).1 hu (δ := 0) zero_le_one (hb l).1
      (by rw [Nat.cast_zero, add_zero]; exact h₂)

private theorem log_height_eq_degree_times_height_witt_vector_valuation_filtration_3 {F : Type} [Field F] [NumberField F] (y : F) :
    Height.logHeight₁ y = finrank ℚ F * ht y := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  rw [ht]
  field_simp

theorem place_height_inequality_holds : place_height_inequality := by
  intro F ι φ _ _ _ _ K D W x J u infinite_place_coefficient_data κ₁ S sh a b l₁ e t hx hK ha hb
  have key := height_logHeight_identity (hx l₁) (fun f => 0 ≤ (sh f).e l₁) e t a b
    (fun v => by simpa [ha v, not_le] using infinite_place_valuation_bound_witt_vector_valuation_filtration_3 hx hK v l₁)
    (fun w => by simpa [hb w, not_le] using finite_place_valuation_bound_witt_vector_valuation_filtration_3 hx hK w l₁)
  rw [key, log_height_eq_degree_times_height_witt_vector_valuation_filtration_3]
  exact le_of_eq (by ring)

end bounded_height_framework.witt_vector_valuation_filtration

end

namespace bounded_height_framework.witt_vector_valuation_filtration

theorem main_theorem_implication_chain_2_wrapper : product_formula_x :=
  opaque_main_result_witt_vector_valuation_filtration_3_3 auxiliary_polynomial_vanishing_implies_unique_witness_height_bound identity_update_col_mulVec_alias matrix_reduction_implies_extension_exists equiv_family_construction main_result_growth_to_height
    (main_conclusion_from_seventeen_hypotheses matrix_nonvanishing_main_result bounded_height_existence_holds parameter_bounds_under_arithmetic_hypotheses nonsingular_submatrix_existence_main
        main_result_from_hypotheses_a namespace_instantiation_witt_vector_valuation_filtration_3
      nonzero_property_from_galois_invariant_approximation main_theorem_6 vanishing_condition_holds matrix_factorization_existence_witt_vector_valuation_filtration_3_2 finite_place_bound_instance
      (fun _ => main_result_8) (fun _ => unconditional_height_inequality_main) main_implication_statement_witt_vector_valuation_filtration_3_3 height_bound_main_result_witt_vector_valuation_filtration_3 degree_bound_from_hypothesis_instance
          place_height_inequality_holds)

end bounded_height_framework.witt_vector_valuation_filtration

noncomputable section
namespace bounded_height_framework.witt_vector_valuation_filtration
open MvPolynomial NumberField Module bounded_height_framework.V bounded_height_framework.V.four_distinct_indices bounded_height_framework.V.algebraic_independence_bounding height_bound_monomial_system
open bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.algebraic_number_theory_minkowski.approximation_teichmuller bounded_height_framework.field_jacobian_criterion_main bounded_height_framework.One
open diophantine_approximation_height_bounds (ht)

namespace height_degree_bounds

theorem ht_nonneg_height_degree_bounds_3 {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

theorem one_le_height_bound {F γ : Type} [Field F] [NumberField F] [Fintype γ] (c : γ → F) : 1 ≤
    conductor_sum c := by
  unfold conductor_sum
  linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => ht_nonneg_height_degree_bounds_3 (c i)]

theorem height_le_mono {σ : Type} {g g' : ℕ} (h : g ≤ g') {P : MvPolynomial σ ℤ} (hP : main_estimates_and_descent g P) :
    main_estimates_and_descent g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

theorem lattice_integrality_monotone_tower_growth_bounds_2 {σ : Type} {r : ℕ} {𝓛 : system_data σ r} {g g' : ℕ} (h : g ≤ g') (hL : 𝓛.size_parameter_class g) :
    𝓛.size_parameter_class g' :=
  ⟨hL.1.trans h, fun i => height_le_mono h (hL.2.1 i), fun i => height_le_mono h (hL.2.2 i)⟩

theorem zero_entry_implies_height_bound {F : Type} [Field F] [NumberField F] {s : ℕ} (t : Fin s → F) (i : Fin s)
    (height_of_finite_family_nonneg : t i = 0)
    {g : ℕ} (hg : 1 ≤ g) {h : ℝ} (hh : 0 ≤ h) : height_bound_exists_diophantine_approximation_framework_2 g h t := by
  refine ⟨X i, X_ne_zero i, by rw [totalDegree_X]; exact hg, fun α => ?_, by simpa using height_of_finite_family_nonneg⟩
  classical
  rw [coeff_X]
  split_ifs
  · simpa [ht, Height.logHeight₁_one] using hh
  · simpa [ht, Height.logHeight₁_zero] using hh

theorem upper_bound_G_le_X_plus_one {F ι : Type} [Field F] [NumberField F] (x : ι → F) (V : Matrix (Fin 1) ι F)
    {G X : ℝ} (hX : 0 ≤ X)
    (hG : auxiliary_bound_property_hensel_lift_transcendence x V G) (hfin : ∀ w, padic_valuation_condition w x (V 0))
    (hinf : ∀ (w : InfinitePlace F) l, w (V 0 l / x l) ≤ Real.exp X) : G ≤ X + 1 := by
  obtain ⟨S, o, o', -, hsum, hC⟩ := hG
  set N : ℕ := ⌈Real.exp X⌉₊ with card_def_2
  have h_poly_ineq_2 : 1 ≤ Real.exp X := Real.one_le_exp hX
  have h_exp_le_ceil : Real.exp X ≤ N := Nat.le_ceil _
  have hN1 : (1 : ℝ) ≤ N := h_poly_ineq_2.trans h_exp_le_ceil
  have h_small_valuation : (N : ℝ) < Real.exp X + 1 := Nat.ceil_lt_add_one (by positivity)
  have h_frobenius : ∀ w ∈ S, o w ≤ 0 := by
    intro w _
    have := (hC 1 (by simp)).1 w (fun a => by rw [Fin.eq_zero a, Matrix.one_mul]; exact hfin w)
    simpa using this
  have hNF : (N : F) ≠ 0 := by exact_mod_cast
                                 (show N ≠ 0 by exact_mod_cast (show (0 : ℝ) < N by linarith).ne')
  have h_main_5 : ∀ w : InfinitePlace F, o' w ≤ Real.log N := by
    intro w
    have det_bound_divisibility : (Matrix.of fun _ _ => (N : F)⁻¹ : Matrix (Fin 1) (Fin 1) F).det = (N : F)⁻¹ := by
      rw [Matrix.det_unique]; rfl
    have key := (hC (Matrix.of fun _ _ => (N : F)⁻¹) (by rw [det_bound_divisibility]; exact inv_ne_zero hNF)).2 w
        (fun a l => by
      rw [Fin.eq_zero a, Matrix.mul_apply, Fin.sum_univ_one, Matrix.of_apply, mul_div_assoc,
          map_mul, map_inv₀,
        InfinitePlace.map_natCast]
      calc (N : ℝ)⁻¹ * w (V 0 l / x l) ≤ (N : ℝ)⁻¹ * Real.exp X := by gcongr; exact hinf w l
        _ ≤ (N : ℝ)⁻¹ * N := by gcongr
        _ = 1 := inv_mul_cancel₀ (by linarith))
    rwa [det_bound_divisibility, map_inv₀, InfinitePlace.map_natCast, Real.log_inv, neg_neg] at key
  have hpos : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hsum' : (finrank ℚ F : ℝ) * G ≤ finrank ℚ F * Real.log N := by
    calc (finrank ℚ F : ℝ) * G ≤ ∑ w ∈ S, o w + ∑ w : InfinitePlace F, w.mult * o' w := hsum
      _ ≤ 0 + ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log N := by
          gcongr with w
          · exact Finset.sum_nonpos h_frobenius
          · exact h_main_5 w
      _ = finrank ℚ F * Real.log N := by
          rw [zero_add, ← Finset.sum_mul]; congr 1; exact_mod_cast InfinitePlace.sum_mult_eq
  have g_le_n : G ≤ Real.log N := le_of_mul_le_mul_left hsum' hpos
  have nonvanishing_log_representation : Real.log N ≤ X + 1 := by
    rw [Real.log_le_iff_le_exp (by linarith), Real.exp_add]
    have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    nlinarith
  linarith

theorem bounds_on_height_degree_bounds_3 (d : ℕ) : 4 * (d ^ 2 + 1) ≤ degree_factorial_bound d ∧ d + 1 ≤ degree_factorial_bound d := by
  have h1 : (d + 3) ^ 6 ≤ degree_factorial_bound d := Nat.pow_le_pow_left (Nat.self_le_factorial _) 6
  constructor
  · calc 4 * (d ^ 2 + 1) ≤ (d + 3) ^ 2 * (d + 3) ^ 4 := by
          have : 4 ≤ (d + 3) ^ 4 := le_trans (by norm_num)
              (Nat.pow_le_pow_left (show 3 ≤ d + 3 by omega) 4)
          have hd : d ^ 2 + 1 ≤ (d + 3) ^ 2 := by ring_nf; omega
          calc 4 * (d ^ 2 + 1) ≤ (d + 3) ^ 4 * (d + 3) ^ 2 := Nat.mul_le_mul this hd
            _ = _ := by ring
      _ = (d + 3) ^ 6 := by ring
      _ ≤ _ := h1
  · calc d + 1 ≤ (d + 3) ^ 1 := by rw [pow_one]; omega
      _ ≤ (d + 3) ^ 6 := Nat.pow_le_pow_right (by omega) (by norm_num)
      _ ≤ _ := h1

theorem tower_bound_height_degree_bounds_3 (d L : ℕ) : degree_factorial_bound d ≤ 2 ^ 2 ^ (L + 4 * (d + 3)) := by
  have hx : d + 3 < 2 ^ (d + 3) := Nat.lt_two_pow_self
  have h1 : (d + 3).factorial ≤ 2 ^ ((d + 3) * (d + 3)) := by
    calc (d + 3).factorial ≤ (d + 3) ^ (d + 3) := Nat.factorial_le_pow _
      _ ≤ (2 ^ (d + 3)) ^ (d + 3) := Nat.pow_le_pow_left hx.le _
      _ = _ := by rw [← pow_mul]
  have h2 : 6 * ((d + 3) * (d + 3)) ≤ 2 ^ (L + 4 * (d + 3)) := by
    have z_sub_x_ne_zero : 8 ≤ 2 ^ (2 * (d + 3)) := by
      calc 8 = 2 ^ 3 := by norm_num
        _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hsq : (d + 3) * (d + 3) ≤ 2 ^ (2 * (d + 3)) := by
      rw [two_mul, pow_add]; exact Nat.mul_le_mul hx.le hx.le
    calc 6 * ((d + 3) * (d + 3)) ≤ 2 ^ (2 * (d + 3)) * 2 ^ (2 * (d + 3)) :=
          Nat.mul_le_mul (by omega) hsq
      _ = 2 ^ (4 * (d + 3)) := by rw [← pow_add]; ring_nf
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)
  calc degree_factorial_bound d = (d + 3).factorial ^ 6 := rfl
    _ ≤ (2 ^ ((d + 3) * (d + 3))) ^ 6 := Nat.pow_le_pow_left h1 6
    _ = 2 ^ (6 * ((d + 3) * (d + 3))) := by rw [← pow_mul]; ring_nf
    _ ≤ _ := Nat.pow_le_pow_right (by norm_num) h2

theorem growth_lower_bound_doubled (d L : ℕ) : 2 * 2 ^ 2 ^ (L + 4 * (d + 3)) + 1 ≤ 2 ^ 2 ^ (L + 8 * (d + 3)) := by
  set A := 2 ^ (L + 4 * (d + 3)) with hA
  have hA2 : 2 ≤ A := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ A := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hle : A + 2 ≤ 2 ^ (L + 8 * (d + 3)) := by
    calc A + 2 ≤ 2 * A := by omega
      _ = 2 ^ (L + 4 * (d + 3) + 1) := by rw [hA, pow_succ]; ring
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h1 : 1 ≤ 2 ^ A := Nat.one_le_two_pow
  calc 2 * 2 ^ A + 1 ≤ 2 ^ (A + 2) := by rw [pow_add]; omega
    _ ≤ _ := Nat.pow_le_pow_right (by norm_num) hle

theorem monotone_in_s_height_degree_bounds_3_3 (K k L : ℕ) {s s' : ℕ} (h : s ≤ s') : explicit_constant_formula_witt_vector_valuation_filtration_3 K k L s ≤
    explicit_constant_formula_witt_vector_valuation_filtration_3 K k L s' := by
  unfold explicit_constant_formula_witt_vector_valuation_filtration_3
  gcongr

theorem cubic_function_lower_bound (K k L s : ℕ) : k * (K + 1) ≤ explicit_constant_formula_witt_vector_valuation_filtration_3 (K ^ 3) k L s := by
  unfold explicit_constant_formula_witt_vector_valuation_filtration_3
  have h1 : K + 1 ≤ (K ^ 3 + 1) ^ 7 := by
    calc K + 1 ≤ K ^ 3 + 1 := by
          rcases Nat.eq_zero_or_pos K with rfl | hK
          · simp
          · exact Nat.add_le_add_right (Nat.le_self_pow (by norm_num) K) 1
      _ ≤ _ := Nat.le_self_pow (by norm_num) _
  have h2 : 1 ≤ 2 ^ s * (s + 2).factorial := Nat.one_le_iff_ne_zero.mpr (by positivity)
  calc k * (K + 1) ≤ 1 * k * (K ^ 3 + 1) ^ 7 * 1 * 1 := by rw [one_mul, mul_one, mul_one]; gcongr
    _ ≤ _ := by gcongr <;> omega

theorem two_S_le_S_cubed {S : ℕ} (hS : 4 ≤ S) : 2 * S ≤ S ^ 3 := by
  have : 2 ≤ S * S := by nlinarith
  calc 2 * S ≤ S * S * S := Nat.mul_le_mul_right S this
    _ = S ^ 3 := by ring

theorem sum_bound_cubic_S {ι : Type} [Fintype ι] (h : ι → ℝ) {S d : ℕ} {H : ℝ} (hH : 1 ≤ H)
    (alg_dep_matroid_closure : 4 * (d ^ 2 + 1) ≤ S)
    (hcard : Fintype.card ι ≤ 2 * S) (hl : ∀ l, h l ≤ S * d ^ 2 * (H + 1) + S) : ∑ l, h l ≤
        ((S ^ 3 : ℕ) : ℝ) * H := by
  have hS : (4 : ℝ) * ((d : ℝ) ^ 2 + 1) ≤ S := by exact_mod_cast alg_dep_matroid_closure
  have hc : (Fintype.card ι : ℝ) ≤ 2 * S := by exact_mod_cast hcard
  have hS0 : (0 : ℝ) ≤ S := Nat.cast_nonneg _
  have moller_character_formula : (0 : ℝ) ≤ (d : ℝ) ^ 2 := by positivity
  have h_alg_indep_apply : 0 ≤ H := by linarith
  have h1 : (S : ℝ) * d ^ 2 ≤ S * d ^ 2 * H := le_mul_of_one_le_right (by positivity) hH
  have h2 : (S : ℝ) ≤ S * H := le_mul_of_one_le_right hS0 hH
  have hT : (S : ℝ) * d ^ 2 * (H + 1) + S ≤ 2 * S * ((d : ℝ) ^ 2 + 1) * H := by linarith
  have valuation_subring_integral_2 : (0 : ℝ) ≤ 2 * S * ((d : ℝ) ^ 2 + 1) * H := by positivity
  calc ∑ l, h l ≤ ∑ _l : ι, ((S : ℝ) * d ^ 2 * (H + 1) + S) := Finset.sum_le_sum fun l _ => hl l
    _ = (Fintype.card ι : ℝ) * ((S : ℝ) * d ^ 2 * (H + 1) + S) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ (2 * S) * (2 * S * ((d : ℝ) ^ 2 + 1) * H) :=
        mul_le_mul hc hT (by positivity) (by positivity)
    _ = (S : ℝ) * S * (4 * ((d : ℝ) ^ 2 + 1)) * H := by ring
    _ ≤ (S : ℝ) * S * S * H := by gcongr
    _ = _ := by push_cast; ring

theorem incompatible_hypotheses_derive_false {H E : ℝ} {n S M : ℕ} (hE : H / (n + 2) ≤ E)
    (hg : ((1 : ℕ) : ℝ) * E - S ≤ H / ((2 * (n + 2) : ℕ) : ℝ) + 1) (hM : 2 * (n + 2) * (S + 1) ≤ M)
    (hH : (M : ℝ) + 1 ≤ H) : False := by
  have hM' : (2 * ((n : ℝ) + 2)) * ((S : ℝ) + 1) ≤ M := by exact_mod_cast hM
  have hn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  push_cast at hg
  have half_r_s_eq : H / (n + 2) = 2 * (H / (2 * (n + 2))) := by field_simp
  have hle : H / (2 * (n + 2)) ≤ S + 1 := by linarith
  rw [div_le_iff₀ (by positivity)] at hle
  nlinarith

end height_degree_bounds

open height_degree_bounds in
theorem main_theorem_implication_chain_4_wrapper : height_degree_bounds := by
  intro sl_condition h_left_kernel_3 h_equivariant_perm h_coeff_bounded main_implication_2 h_charpoly_eval h_intro_var_12 h_surj_5 k F _ _ _ _ _ d n L x₀ 𝓛 c hd hx0 hx1 hsize h_jacobian_nonvanishing hs hL
      h_extra_11 M g h_det_norm_lower_bound
  have hM : M = explicit_constant_formula_witt_vector_valuation_filtration_3 (degree_factorial_bound d ^ 3) (2 * (n + 2)) (L + 8 * (d + 3)) d := rfl
  have hg : g = step_three d 3 (2 ^ 2 ^ (L + 8 * (d + 3))) := rfl
  clear_value M g
  obtain ⟨alg_dep_matroid_closure, hSd⟩ := bounds_on_height_degree_bounds_3 d
  have hg1 : 1 ≤ g := hg ▸
    Nat.one_le_two_pow.trans (((h_left_kernel_3 d).2.2 (tower_growth_function_number_field_approximation_and_witt_vectors d) (h_left_kernel_3 d).1).1 0 (9 ^ 3) _ _
        (Nat.zero_le _) le_rfl)
  have norm_le_one_2 : 1 ≤ conductor_sum c := one_le_height_bound c
  by_cases hz : ∃ i, charpoly_coeff_vector k d x₀ (𝓛.e i) = 0
  · obtain ⟨i, hi⟩ := hz
    exact zero_entry_implies_height_bound (charpoly_coeff_vector k d x₀ ∘ 𝓛.e) i hi hg1
        (mul_nonneg (Nat.cast_nonneg _) (by linarith))
  push Not at hz
  have analytic_coord_subalg : 2 ^ 2 ^ L ≤ 2 ^ 2 ^ (L + 4 * (d + 3)) :=
    Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega))
  have h_four_le_b_pow : 2 ^ 2 ^ (L + 4 * (d + 3)) ≤ 2 ^ 2 ^ (L + 8 * (d + 3)) :=
    Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega))
  obtain ⟨v, boolean_component_weight⟩ := h_equivariant_perm k d 𝓛 c (charpoly_coeff_vector k d x₀) h_jacobian_nonvanishing
  obtain ⟨N, ξ, hN, hξ, cl_plus_aj_bound⟩ := h_intro_var_12 d
  have h_s_le_bound := tower_bound_height_degree_bounds_3 d L
  generalize degree_factorial_bound d = S at *
  rcases h_coeff_bounded d k d (2 ^ 2 ^ (L + 8 * (d + 3))) N 𝓛 c (charpoly_coeff_vector k d x₀) v ξ le_rfl
    (lattice_integrality_monotone_tower_growth_bounds_2 (analytic_coord_subalg.trans h_four_le_b_pow) hsize) h_jacobian_nonvanishing boolean_component_weight
    (fun i => height_le_mono (h_s_le_bound.trans h_four_le_b_pow) (hξ i)) with hrel | h_weight_component
  · rw [hg]; exact hrel
  exfalso
  obtain ⟨r, witness_and_props, c', x, V, A, f, hr, hsr, -, hsize', hc', h_extra_6, -, hf, hP⟩ :=
    main_implication_2 k d (2 ^ 2 ^ (L + 4 * (d + 3))) S N 𝓛 c (charpoly_coeff_vector k d x₀) v ξ (by omega) h_s_le_bound
      (lattice_integrality_monotone_tower_growth_bounds_2 analytic_coord_subalg hsize) h_jacobian_nonvanishing boolean_component_weight hξ hz
  have theorem_aux : 𝓛.s ≤ d := by simpa using Fintype.card_le_of_embedding 𝓛.e
  have m_le_m_sq : explicit_constant_formula_witt_vector_valuation_filtration_3 (S ^ 3) (2 * (n + 2)) (L + 8 * (d + 3)) 𝓛.s ≤ M :=
      hM ▸ monotone_in_s_height_degree_bounds_3_3 _ _ _ theorem_aux
  have h_cell_property : ((2 ^ 2 ^ explicit_constant_formula_witt_vector_valuation_filtration_3 (S ^ 3) (2 * (n + 2)) (L + 8 * (d + 3)) 𝓛.s : ℕ) : ℝ) *
      (conductor_sum c' + height_bound_function_number_field_height_approximation (2 ^ explicit_constant_formula_witt_vector_valuation_filtration_3 (S ^ 3) (2 * (n + 2)) (L + 8 * (d + 3)) 𝓛.s) k) ≤
          ht x₀ := by
    rw [hc']
    refine le_trans ?_ h_det_norm_lower_bound
    have h1 := ((sl_condition k).2 (2 ^ explicit_constant_formula_witt_vector_valuation_filtration_3 (S ^ 3) (2 * (n + 2)) (L + 8 * (d + 3)) 𝓛.s)).1
    have house_pow_le_pow_house : 2 ^ 2 ^ explicit_constant_formula_witt_vector_valuation_filtration_3 (S ^ 3) (2 * (n + 2)) (L + 8 * (d + 3)) 𝓛.s ≤ 2 ^ 2 ^ M :=
      Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) m_le_m_sq)
    have eval2_homogeneous_scaling_compatible_embedding_lifting := ((sl_condition k).2 _).2.2 _ (Nat.pow_le_pow_right (show 0 < 2 by norm_num) m_le_m_sq)
    exact mul_le_mul (by exact_mod_cast house_pow_le_pow_house) (by linarith) (by linarith) (Nat.cast_nonneg _)
  have left_kernel_of_one_minus_eps : (M : ℝ) + 1 ≤ ht x₀ := by
    have power_two_m_bound := ((sl_condition k).2 (2 ^ M)).1
    have m_plus_one_le_exp : M + 1 ≤ 2 ^ 2 ^ M :=
      (Nat.lt_two_pow_self).trans_le (Nat.pow_le_pow_right (by norm_num) Nat.lt_two_pow_self.le)
    have hc1 : ((M + 1 : ℕ) : ℝ) ≤ ((2 ^ 2 ^ M : ℕ) : ℝ) := by exact_mod_cast m_plus_one_le_exp
    push_cast at hc1
    have : ((2 ^ 2 ^ M : ℕ) : ℝ) * 1 ≤ ((2 ^ 2 ^ M : ℕ) : ℝ) *
        (conductor_sum c + height_bound_function_number_field_height_approximation (2 ^ M) k) := by
      gcongr; linarith
    push_cast at this h_det_norm_lower_bound
    linarith
  have h_sum_le_twice : 𝓛.s + r ≤ 2 * S := by omega
  have s_plus_r_bound : 𝓛.s + r ≤ S ^ 3 := h_sum_le_twice.trans (two_S_le_S_cubed (by omega))
  have hsum : ∑ l, ht (x l) ≤ ((S ^ 3 : ℕ) : ℝ) * ht x₀ := by
    refine sum_bound_cubic_S _ (by have := (M.cast_nonneg : (0 : ℝ) ≤ M); linarith) alg_dep_matroid_closure
        (by simpa using h_sum_le_twice) fun l => ?_
    obtain ⟨P, hPb, hPx⟩ := hP l
    rw [hPx]
    exact (h_charpoly_eval k F d x₀ hd).2 _ P hPb
  have transfer_prop_a : 2 * (n + 2) ≤ 2 ^ (L + 8 * (d + 3)) := by
    have h1 : L < 2 ^ L := Nat.lt_two_pow_self
    have h2 : 2 ^ (L + 1) ≤ 2 ^ (L + 8 * (d + 3)) := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [pow_succ] at h2
    omega
  obtain ⟨u, hu0, hu_bound, h_fourth_component_3⟩ := h_surj_5 k (S ^ 3) (2 * (n + 2)) (L + 8 * (d + 3)) 𝓛.s r witness_and_props c' x V A
    (ht x₀) (by omega) transfer_prop_a hs hr s_plus_r_bound (lattice_integrality_monotone_tower_growth_bounds_2 (growth_lower_bound_doubled d L) hsize') h_extra_6 h_cell_property hsum
  set v₁ : Matrix (Fin 1) (Fin d) k := Matrix.of fun _ l => ∑ j, u j * v j l with hv₁
  have hli : LinearIndependent k v₁.row := by
    rw [linearIndependent_unique_iff]
    obtain ⟨j₀, sieve_bound⟩ : ∃ j, u j ≠ 0 := by
      by_contra h
      push Not at h
      exact hu0 (funext h)
    intro h0
    have h1 := congrFun h0 (𝓛.e j₀)
    simp [v₁, Matrix.row, boolean_component_weight.1] at h1
    exact sieve_bound h1
  have h_deformation_lift : lifted_solution_exists ξ (charpoly_coeff_vector k d x₀) v₁ := by
    intro c₀
    obtain ⟨γ, hγ, bdd_above_cond⟩ := h_weight_component (fun j => c₀ 0 * u j)
    refine ⟨γ, fun l => ⟨(hγ l).1, ?_⟩, bdd_above_cond⟩
    rw [(hγ l).2, Fin.sum_univ_one]
    simp only [v₁, Matrix.of_apply, Finset.mul_sum, mul_assoc]
  have height_bound_bilinear : ∀ i, Matrix.vecMul u V (f i) = ∑ l,
      aeval (charpoly_coeff_vector k d x₀) (pderiv l (ξ i)) * v₁ 0 l := by
    intro i
    simp only [Matrix.vecMul, dotProduct, (hf i).2, v₁, Matrix.of_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => by ring
  have hX : 0 ≤ ht x₀ / ((2 * (n + 2) : ℕ) : ℝ) := by
    have := (M.cast_nonneg : (0 : ℝ) ≤ M)
    exact div_nonneg (by linarith) (Nat.cast_nonneg _)
  have witt_vector_bound_goal := upper_bound_G_le_X_plus_one _ _ hX (cl_plus_aj_bound k F x₀ 1 v₁ hd hx0 hx1 hli h_deformation_lift) (fun w => by
    obtain ⟨c₀, hc₀, hl⟩ := hu_bound w
    refine ⟨c₀, hc₀, fun i => ?_⟩
    have h := hl (f i)
    rw [(hf i).1, height_bound_bilinear i] at h
    exact h) (fun w i => by
    have h := h_fourth_component_3 w (f i)
    rw [(hf i).1, height_bound_bilinear i] at h
    exact h)
  have h_degree_bound_12 : 2 * (n + 2) * (S + 1) ≤ M := hM ▸ cubic_function_lower_bound S (2 * (n + 2)) _ d
  exact incompatible_hypotheses_derive_false h_extra_11 witt_vector_bound_goal h_degree_bound_12 left_kernel_of_one_minus_eps

end bounded_height_framework.witt_vector_valuation_filtration

end

namespace bounded_height_framework.witt_vector_valuation_filtration
open bounded_height_framework.V.four_distinct_indices

theorem growth_hierarchy_implies_tower_self_le : implies_witt_vector_valuation_filtration_3_2 := by
  intro f_is_additive d b
  have h := ((f_is_additive d).2.2 (tower_growth_function_number_field_approximation_and_witt_vectors d) (f_is_additive d).1).1 0 (9 ^ 3) b b (Nat.zero_le _) le_rfl
  exact h

end bounded_height_framework.witt_vector_valuation_filtration

namespace bounded_height_framework.witt_vector_valuation_filtration
open bounded_height_framework.V.four_distinct_indices

theorem growth_hierarchy_implies_tower_monotone : implies_witt_vector_valuation_filtration_3_3 := by
  intro f_is_additive d b b' h
  exact ((f_is_additive d).1.1.iterate (9 ^ 3)) h

end bounded_height_framework.witt_vector_valuation_filtration

noncomputable section
namespace bounded_height_framework.witt_vector_valuation_filtration
open NumberField Module bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.field_jacobian_criterion_main
open diophantine_approximation_height_bounds (ht normalized_varying_places_height)

private theorem log_discriminant_nonneg_ideal_power_valuation_bounds_3 (F : Type) [Field F] [NumberField F] :
    0 ≤ Real.log |(discr F : ℝ)| :=
  Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))

theorem height_lower_bound_witt_vector_valuation_filtration_3_2 : height_lower_bound_witt_vector_valuation_filtration_3_3 := by
  intro F _ _ n x₀ Y log_height_nonneg boolean_component_weight
  have hS : 0 ≤ normalized_varying_places_height x₀ + Real.log |(discr F : ℝ)| / finrank ℚ F :=
    add_nonneg (nonneg_of_real_valuation x₀) (div_nonneg (log_discriminant_nonneg_ideal_power_valuation_bounds_3 F) (Nat.cast_nonneg _))
  have hP : 0 ≤ (1 + 1 / ((n : ℝ) + 1)) * (normalized_varying_places_height x₀ + Real.log |(discr F : ℝ)| / finrank ℚ F) := by
    positivity
  refine ⟨?_, by linarith⟩
  have e : (1 + 1 / ((n : ℝ) + 1)) = (n + 2) / (n + 1) := by field_simp; ring
  have h1 : (n + 2) / (n + 1) * (normalized_varying_places_height x₀ + Real.log |(discr F : ℝ)| / finrank ℚ F) ≤ ht x₀ := by
    rw [← e]; linarith
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at h1
  unfold defect_at_b normalized_log_discriminant_algebraic_number_theory_minkowski
  rw [div_le_iff₀ (by positivity)]
  nlinarith [ht x₀]

end bounded_height_framework.witt_vector_valuation_filtration

end
