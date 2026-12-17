import Proofs.height_comparison_framework
import Proofs.cross_ratio_height_bound

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace height_comparison_framework.valuation_compatible_data
open Polynomial NumberField Finset Module Height
open Polynomial.Bivariate (swap)
open scoped Classical

namespace linear_indep_span

theorem dual_submodule_construction {K : Type} [Field K] [NumberField K] {de : ℕ} (g : coprime_homogeneous_pair K de) (T : Finset (Option K)) (J : ℝ)
    (hT : 2 * de < T.card) (left_kernel_of_one_minus_eps : 0 ≤ J)
    (h : ∀ x ∈ T, logHeight (option_to_vector x) ≤ J ∧ logHeight (option_to_vector (mapped_sub g x)) ≤ J) :
    log_height_of_coefficients de ![g.F, g.G] ≤ (2 * de + 2) * (de + 1) * J + finrank ℚ K * (2 * de + 2) ^ 2 := by
  obtain ⟨-, -, -, -, -, hact, -, ne, -⟩ := M.some_property_instance_fraction_ring K de g
  let row : T → Fin 2 × Fin (de + 1) → K := fun x p =>
    ![option_to_vector (mapped_sub g x) 1, -option_to_vector (mapped_sub g x) 0] p.1 * M.binomial_form de (option_to_vector x.1) p.2
  have lift_matrix_equation : ∀ (x : T) c, row x ⬝ᵥ c = 0 ↔ M.relation_system_structure de c (option_to_vector x.1) (option_to_vector (mapped_sub g x)) := fun x c => by
    refine Iff.trans (Eq.congr_left ?_) sub_eq_zero
    rw [sum_mul, sum_mul, sub_eq_add_neg, ← sum_neg_distrib, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two]
    refine congrArg₂ _ (sum_congr rfl fun k _ => ?_) (sum_congr rfl fun k _ => ?_) <;>
      simp only [row, M.binomial_form, Matrix.cons_val_zero, Matrix.cons_val_one] <;> ring
  have own : ∀ x ∈ T, M.relation_system_structure de (coeff_matrix_extract de ![g.F, g.G]) (option_to_vector x) (option_to_vector (mapped_sub g x)) := fun x _ => by
    rw [M.relation_system_structure, ← hact, ← hact]; exact M.option_proj_consistent _ _ rfl
  have scaled_gamma_def : ∀ y : Option K, logHeight ![option_to_vector y 1, -option_to_vector y 0] = logHeight (option_to_vector y) := fun y => by
    rw [logHeight_swap]
    cases y with
    | none => rw [← logHeight_neg]; congr 1; funext i; fin_cases i <;> simp [option_to_vector]
    | some s => simp [option_to_vector, ← Height.logHeight₁_eq_logHeight]
  obtain ⟨c, c0, hc, hh⟩ := C.small_height_null_vector_main K T _ row ((de + 1) * J) (coeff_matrix_extract de ![g.F, g.G]) (by positivity)
    (fun x => by
      have a := logHeight_mul_le (fun p : Fin 2 × Fin (de + 1) => ![option_to_vector (mapped_sub g x) 1, -option_to_vector (mapped_sub g x) 0] p.1)
        fun p => M.binomial_form de (option_to_vector x.1) p.2
      have a₁ := (logHeight_comp_le (Prod.fst : Fin 2 × Fin (de + 1) → Fin 2) _).trans ((scaled_gamma_def _).le.trans (h x x.2).2)
      have a₂ := (logHeight_comp_le (Prod.snd : Fin 2 × Fin (de + 1) → _) _).trans ((M.valuation_monomial_eval_bound de (valuation_ring_structure.vector_x_one_ne_zero x.1)).trans
        (mul_le_mul_of_nonneg_left (h x x.2).1 (Nat.cast_nonneg _)))
      exact a.trans ((add_le_add a₁ a₂).trans (le_of_eq (by ring))))
    (fun h0 => ne _ (valuation_ring_structure.vector_x_one_ne_zero none) (funext fun i => by rw [hact, h0]; simp))
    fun x => (lift_matrix_equation x _).2 (own x x.2)
  obtain ⟨μ, rfl⟩ := M.vandermonde_proportionality_uniqueness M.some_property_instance_fraction_ring g T id Function.injective_id (fun x => option_to_vector (mapped_sub g x))
    (fun x _ => valuation_ring_structure.vector_x_one_ne_zero _) hT own c fun x hx => (lift_matrix_equation ⟨x, hx⟩ c).1 (hc _)
  rw [logHeight_smul_eq_logHeight _ (left_ne_zero_of_smul c0)] at hh
  refine hh.trans (le_of_eq ?_)
  simp only [Fintype.card_prod, Fintype.card_fin]
  push_cast
  ring

theorem high (galois_division_valuation : valuation_integral_closure_convergence) {K : Type} [Field K] [NumberField K] {de : ℕ} (hde : 2 ≤ de) (f : coprime_homogeneous_pair K de) {p q r : K}
    (project_to_tail : p ≠ q) (pr : p ≠ r) (rational_to_real_matrix : q ≠ r) (T : Finset (Option K)) (J : ℝ) (left_kernel_of_one_minus_eps : 0 ≤ J)
    (hs : finrank ℚ K + ((2 * de + 2) * (de + 1) * J + finrank ℚ K * (2 * de + 2) ^ 2) < size f) :
    T.card ≤ 2 * de +
      (((T ∪ T.image (mapped_sub f)).eraseNone.filter fun z => J ≤ logHeight₁ (approximation_from_matrix_structure_homogeneous_approximation_4 p q r z)).card + 1) * (de + 1) := by
  have d : (!![q - r, -p * (q - r); q - p, -r * (q - p)] : Matrix (Fin 2) (Fin 2) K).det ≠ 0 := by
    rw [Matrix.det_fin_two_of, show (q - r) * (-r * (q - p)) - -p * (q - r) * (q - p) = (q - r) * (q - p) * (p - r) by
      ring]
    exact mul_ne_zero (mul_ne_zero (sub_ne_zero.2 rational_to_real_matrix) (sub_ne_zero.2 project_to_tail.symm)) (sub_ne_zero.2 pr)
  obtain ⟨u, hu⟩ : ∃ u : GL (Fin 2) K, ∀ x, logHeight (option_to_vector (valuation_ring_structure.sigma_fst_is_type_fn u (some x))) = logHeight₁ (approximation_from_matrix_structure_homogeneous_approximation_4 p q r x) := by
    refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero _ d, fun x => ?_⟩
    have v0 : (Matrix.GeneralLinearGroup.mkOfDetNeZero _ d).1.mulVec ![x, 1] 0 = (x - p) * (q - r) := by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
    have v1 : (Matrix.GeneralLinearGroup.mkOfDetNeZero _ d).1.mulVec ![x, 1] 1 = (x - r) * (q - p) := by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
    rw [valuation_ring_structure.sigma_fst_is_type_fn, show option_to_vector (some x) = ![x, 1] from rfl, to_additive_character, v0, v1, approximation_from_matrix_structure_homogeneous_approximation_4, Height.logHeight₁_eq_logHeight]
    split_ifs with h0
    · rw [h0, div_zero, logHeight_swap]; rfl
    · rfl
  obtain ⟨g, g₁, -, g₃⟩ := galois_division_valuation de hde K f u
  have comm : ∀ x, mapped_sub g (valuation_ring_structure.sigma_fst_is_type_fn u x) = valuation_ring_structure.sigma_fst_is_type_fn u (mapped_sub f x) := fun x => by
    obtain ⟨c, hc, h⟩ := valuation_ring_structure.kernel_eq_image_pi_smul (valuation_ring_structure.gl_matrix_mul_vec_ne_zero_iff u (valuation_ring_structure.vector_x_one_ne_zero x))
    rw [mapped_sub, mapped_sub, valuation_ring_structure.projected_action_commutes u ((M.some_property_instance_fraction_ring K de f).2.2.2.2.2.2.2.1 _ (valuation_ring_structure.vector_x_one_ne_zero x)), valuation_ring_structure.sigma_fst_is_type_fn, h,
      (M.some_property_instance_fraction_ring K de g).2.2.2.2.2.2.2.2, valuation_ring_structure.option_to_value_scalar_invariant (pow_ne_zero _ hc), (g₃ _).1]
  set H := (T ∪ T.image (mapped_sub f)).eraseNone.filter fun z => J ≤ logHeight₁ (approximation_from_matrix_structure_homogeneous_approximation_4 p q r z) with hH
  set bounded_by_m := insert none (H.image some) with h_l1_norm_height
  have low : ∀ y ∈ T ∪ T.image (mapped_sub f), y ∉ bounded_by_m → logHeight (option_to_vector (valuation_ring_structure.sigma_fst_is_type_fn u y)) ≤ J := fun y hy hn => by
    cases y with
    | none => exact absurd (mem_insert_self _ _) hn
    | some z =>
      rw [hu]
      exact (not_le.1 fun h => hn (mem_insert_of_mem (mem_image_of_mem _ (mem_filter.2 ⟨mem_eraseNone.2 hy, h⟩)))).le
  have a₀ : (T.filter fun x => x ∉ bounded_by_m ∧ mapped_sub f x ∉ bounded_by_m).card ≤ 2 * de := by
    by_contra hc
    have := dual_submodule_construction g ((T.filter fun x => x ∉ bounded_by_m ∧ mapped_sub f x ∉ bounded_by_m).image (valuation_ring_structure.sigma_fst_is_type_fn u)) J
      (by rw [card_image_of_injective _ (valuation_ring_structure.projected_action_injective u)]; omega) left_kernel_of_one_minus_eps fun y hy => by
        obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
        obtain ⟨h₁, h₂, h₃⟩ := mem_filter.1 hx
        rw [comm]
        exact ⟨low _ (mem_union_left _ h₁) h₂, low _ (mem_union_right _ (mem_image_of_mem _ h₁)) h₃⟩
    have k := ciInf_le (f := fun u : GL (Fin 2) K => log_height_of_coefficients de (linear_substitution_of_pair u f.F f.G))
      ⟨0, by rintro _ ⟨u, rfl⟩; exact logHeight_nonneg _⟩ u
    rw [weight_function_sieve_bilinear_intersection_axioms] at g₁
    rw [size] at hs
    linarith
  have a₁ : T ⊆ (T.filter fun x => x ∉ bounded_by_m ∧ mapped_sub f x ∉ bounded_by_m) ∪
      (bounded_by_m ∪ bounded_by_m.biUnion fun y => T.filter fun x => mapped_sub f x = y) := fun x hx => by
    by_cases h₁ : x ∈ bounded_by_m
    · exact mem_union_right _ (mem_union_left _ h₁)
    · by_cases h₂ : mapped_sub f x ∈ bounded_by_m
      · exact mem_union_right _ (mem_union_right _ (mem_biUnion.2 ⟨_, h₂, mem_filter.2 ⟨hx, rfl⟩⟩))
      · exact mem_union_left _ (mem_filter.2 ⟨hx, h₁, h₂⟩)
  have tower_height_base : bounded_by_m.card ≤ H.card + 1 := (card_insert_le _ _).trans (Nat.add_le_add_right card_image_le _)
  have a₂ := (card_biUnion_le_card_mul bounded_by_m _ de fun y _ => M.fiber_cardinality_bound_instance K de f y (T.filter fun x => mapped_sub f x = y) (by omega)
    fun x hx => (mem_filter.1 hx).2).trans (Nat.mul_le_mul_right _ tower_height_base)
  have a₃ := (card_le_card a₁).trans ((card_union_le _ _).trans (Nat.add_le_add a₀ (card_union_le _ _)))
  rw [mul_add, mul_one]
  omega

private theorem parametric_inequality_bound_diophantine_height_inequalities {e q κ C s d R E m h : ℝ} (he : 4 ≤ e) (hq : e ^ 2 ≤ 4 * q) (hκ : 0 < κ) (hC : 1 ≤ C)
    (hs : 0 ≤ s) (hd : 1 ≤ d) (coroot_commutes_with_other_e : 832 * κ * C ≤ e) (h₁ : q * (s / (2 * κ)) ≤ m)
    (h₂ : h ≤ 2 * e ^ 2 * (2 * e * (2 * C * s)) + R * d) (h₃ : m / d ≤ 13 / (2 * e ^ 2) * (h / d) + E) :
    s ≤ |R| * d + E * d := by
  have d0 : 0 < d := by linarith
  have a : m ≤ 13 / (2 * e ^ 2) * h + E * d := by
    have := mul_le_mul_of_nonneg_right h₃ d0.le
    rwa [div_mul_cancel₀ _ d0.ne', add_mul, mul_assoc, div_mul_cancel₀ _ d0.ne'] at this
  have b : 13 / (2 * e ^ 2) * h ≤ 52 * e * C * s + |R| * d :=
    calc _ ≤ 13 / (2 * e ^ 2) * (2 * e ^ 2 * (2 * e * (2 * C * s)) + |R| * d) := by
          gcongr; exact h₂.trans (by gcongr; exact le_abs_self R)
      _ = 52 * e * C * s + 13 / (2 * e ^ 2) * (|R| * d) := by field_simp; ring
      _ ≤ _ := add_le_add_right (mul_le_of_le_one_left (by positivity) ((div_le_one (by positivity)).2 (by nlinarith))) _
  have c : 104 * e * C * s ≤ q * (s / (2 * κ)) := by
    rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hq hs, mul_le_mul_of_nonneg_right coroot_commutes_with_other_e (by positivity : 0 ≤ e * s)]
  have : s ≤ 52 * e * C * s := le_mul_of_one_le_left hs (by nlinarith)
  linarith

theorem choice {r : ℕ} (Θ : MvPolynomial (Fin r ⊕ Fin r) ℤ) (hΘ : Θ ≠ 0) : ∃ t : ℕ,
    ∀ (K : Type) [Field K] [NumberField K] (X : Finset K) (J : ℝ),
      (∀ a b c : K, a ≠ b → a ≠ c → b ≠ c → t < (X.filter fun z => J ≤ logHeight₁ (approximation_from_matrix_structure_homogeneous_approximation_4 a b c z)).card) →
      ∃ y : Fin r ⊕ Fin r → K, Function.Injective y ∧ MvPolynomial.aeval y Θ ≠ 0 ∧ (∀ a, y a ∈ X) ∧
        (r / 2 : ℕ) * J ≤ logHeight (cross_difference_product y) := by
  obtain ⟨tiling_type, e'⟩ : ∃ tiling_type, tiling_type = Θ * ∏ p ∈ univ.offDiag, (MvPolynomial.X p.1 - MvPolynomial.X p.2) := ⟨_, rfl⟩
  have coeff_zero_eq_3 : tiling_type ≠ 0 := e' ▸ mul_ne_zero hΘ (prod_ne_zero_iff.2 fun p hp =>
    sub_ne_zero.2 fun h => (mem_offDiag.1 hp).2.2 (MvPolynomial.X_injective h))
  obtain ⟨ε⟩ : Nonempty ((Fin (r / 2) × Fin 2) ⊕ Fin (r % 2) ≃ Fin r) :=
    ⟨Fintype.equivFinOfCardEq (by simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; omega)⟩
  refine ⟨tiling_type.totalDegree, fun K _ _ X J hH => ?_⟩
  let P := tiling_type.map (algebraMap ℤ K)
  have vec_val_pair : P.totalDegree ≤ tiling_type.totalDegree := Finset.sup_mono (MvPolynomial.support_map_subset _ _)
  have good : ∀ y, MvPolynomial.eval y P ≠ 0 → Function.Injective y ∧ MvPolynomial.aeval y Θ ≠ 0 := fun y hy => by
    rw [MvPolynomial.eval_map, ← MvPolynomial.aeval_def, e', map_mul, map_prod] at hy
    refine ⟨fun a b h => ?_, left_ne_zero_of_mul hy⟩
    by_contra hn
    exact prod_ne_zero_iff.1 (right_ne_zero_of_mul hy) (a, b) (mem_offDiag.2 ⟨mem_univ _, mem_univ _, hn⟩) (by simp [h])
  obtain ⟨y₀, h₀⟩ : ∃ y, MvPolynomial.eval y P ≠ 0 := by
    by_contra hn
    push Not at hn
    exact coeff_zero_eq_3 (MvPolynomial.map_injective _ (algebraMap ℤ K).injective_int
      ((MvPolynomial.funext fun y => by rw [map_zero]; exact hn y).trans (map_zero _).symm))
  obtain ⟨y₁, h₁, -, k₁⟩ := move P (fun _ => X) univ (fun _ _ => vec_val_pair.trans_lt
    ((hH 0 1 2 (by norm_num) (by norm_num) (by norm_num)).trans_le (card_filter_le _ _))) y₀ h₀
  have inj := (good y₁ h₁).1
  let k : Fin (r / 2) → Fin r ⊕ Fin r := fun j => .inl (ε (.inl (j, 0)))
  have G_i_w_is_eval : Function.Injective k := fun a b h => by simpa [k] using h
  let H : Fin (r / 2) → Finset K := fun j => X.filter fun z => J ≤
    logHeight₁ (approximation_from_matrix_structure_homogeneous_approximation_4 (y₁ (.inr (ε (.inl (j, 0))))) (y₁ (.inl (ε (.inl (j, 1))))) (y₁ (.inr (ε (.inl (j, 1))))) z)
  obtain ⟨y, h₂, k₂, k₃⟩ := move P (Function.extend k H fun _ => ∅) (univ.image k) (fun a ha => by
    obtain ⟨j, -, rfl⟩ := mem_image.1 ha
    rw [G_i_w_is_eval.extend_apply]
    exact vec_val_pair.trans_lt (hH _ _ _ (inj.ne (by simp)) (inj.ne (by simp)) (inj.ne (by simp)))) y₁ h₁
  have k₄ : ∀ j, y (k j) ∈ H j := fun j => by
    have := k₃ _ (mem_image_of_mem k (mem_univ j))
    rwa [G_i_w_is_eval.extend_apply] at this
  refine ⟨y, (good y h₂).1, (good y h₂).2, fun a => ?_, le_trans ?_ (sum_logheight_one_cross_ratio_bound ε y (good y h₂).1)⟩
  · by_cases h : a ∈ univ.image k
    · obtain ⟨j, -, rfl⟩ := mem_image.1 h
      exact (mem_filter.1 (k₄ j)).1
    · rw [k₂ a h]; exact k₁ a (mem_univ _)
  · refine le_trans (le_of_eq (by simp)) (sum_le_sum (f := fun _ => J) fun j _ => ?_)
    rw [k₂ (.inr _) (by simp [k]), k₂ (.inr _) (by simp [k]), k₂ (.inl (ε (.inl (j, 1)))) (by simp [k])]
    exact (mem_filter.1 (k₄ j)).2

theorem small (implication_chain_14 : limit_height_properties) {K : Type} [Field K] [NumberField K] {de : ℕ} (hde : 2 ≤ de) (f : coprime_homogeneous_pair K de)
    (T : Finset (Option K)) {a : ℝ} (h : ∀ x ∈ T, de * dynamical_height f x ≤ a) :
    ∀ z ∈ (T ∪ T.image (mapped_sub f)).eraseNone, ratio_le_sum_cross f ![z, 1] ≤ a := by
  obtain ⟨C, -, implication_chain_14⟩ := implication_chain_14 de hde
  intro z hz
  rw [show ![z, 1] = option_to_vector (some z) from rfl]
  rcases mem_union.1 (mem_eraseNone.1 hz) with h' | h'
  · exact (le_mul_of_one_le_left (implication_chain_14 K f _ (valuation_ring_structure.vector_x_one_ne_zero (some z))).2.1 (by exact_mod_cast (by omega : 1 ≤ de))).trans
      (h (some z) h')
  · obtain ⟨x, hx, h'⟩ := mem_image.1 h'
    rw [← h', mapped_sub, (implication_chain_14 K f _ ((M.some_property_instance_fraction_ring K de f).2.2.2.2.2.2.2.1 _ (valuation_ring_structure.vector_x_one_ne_zero x))).2.2.2.2.2,
      (implication_chain_14 K f _ (valuation_ring_structure.vector_x_one_ne_zero x)).2.2.2.1]
    exact h x hx

private theorem disjunction_bound_unification {s A R C d L : ℝ} (hA : 0 ≤ A) (hR : 0 ≤ R) (hC : 0 ≤ C) (hd : 0 ≤ d) (hL : 0 ≤ L)
    (h : s ≤ A * d ∨ s ≤ R * d + C * (1 + L) * d) : s ≤ (A + R + C) * d * (1 + L) := by
  have a := mul_nonneg hA hd
  have b := mul_nonneg hR hd
  have c := mul_nonneg hC hd
  rcases h with h | h <;> nlinarith [mul_nonneg a hL, mul_nonneg b hL, mul_nonneg c hL]

theorem sigma_tendsto_at_top (de : ℕ) : inductive_step_for_de de := by
  intro hde hT
  have t := instance_m0
  have implication_chain_14 := t.implication_chain_14 t.m0 (t.rho_inv_mul_eq_one anonymous_instance_construction.four_element_fin_vector t.m0)
  have galois_division_valuation := t.galois_division_valuation t.m0 implication_chain_14
  obtain ⟨C, hC, sup⟩ := t.chart_existence t.m0 implication_chain_14 t.transfer_integral_closure (t.galois_analytic_div t.m0) t.pair_base_change_exists (t.base_change_height_relations t.m0 t.m1 implication_chain_14) de hde
  have D2 : (2 : ℝ) ≤ de := by exact_mod_cast hde
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = (2 * de + 2) * (de + 1) := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = (2 * de + 2) ^ 2 := ⟨_, rfl⟩
  have kappa_witness : 0 < κ := by rw [hκ]; positivity
  have e_two_arg_function : 0 ≤ A := by rw [hA]; positivity
  obtain ⟨i, hi⟩ := pow_unbounded_of_one_lt (832 * κ * C + 4) (show (1 : ℝ) < de by linarith)
  have h_kappa_witness : 0 < 832 * κ * C := by positivity
  rw [← Nat.cast_pow] at hi
  have bounded_rational_projection_from_linear_map : 4 ≤ de ^ i := by exact_mod_cast (by linarith : (4 : ℝ) ≤ (de ^ i : ℕ))
  have choice_I2_lower_bound : 1 ≤ i := Nat.pos_of_ne_zero fun h => by rw [h, pow_zero] at bounded_rational_projection_from_linear_map; omega
  have row_at_label := fun (K : Type) [Field K] [NumberField K] (f : coprime_homogeneous_pair K de) U h => (sup K f U h).1 i choice_I2_lower_bound
  generalize de ^ i = e at hi bounded_rational_projection_from_linear_map row_at_label
  have ackermann_growth_bound_theta_height_main_proofs : 16 ≤ e ^ 2 := Nat.pow_le_pow_left bounded_rational_projection_from_linear_map 2
  have zmod4_eval_ring_hom : e ^ 2 ≤ 4 * (e ^ 2 / 2) := by omega
  have e0 : (0 : ℝ) < e := by linarith
  have e1 : 832 * κ * C ≤ e := by linarith
  obtain ⟨Θ, C₀, B, hΘ, hT⟩ := hT _ ackermann_growth_bound_theta_height_main_proofs
  obtain ⟨R, hR⟩ := logheight_bound_for_span t.m1 (e ^ 2)
  obtain ⟨C', C0, hC'⟩ := elementary_log_bound C₀ B
  obtain ⟨n, hn⟩ := choice Θ hΘ
  refine ⟨(2 * de + (n + 1) * (de + 1) : ℕ), 2 * (1 + A) + |R| + C', 1 / (de * e),
    by positivity, by positivity, by positivity, fun K _ _ f₀ ⟨T₀, hB, hT₀⟩ => ?_⟩
  obtain ⟨hs, f, T, e₁, e₂, e₃, e₄⟩ := t.injective_derivative_and_divisibility_imply_size_preserving_reduction implication_chain_14 galois_division_valuation de hde K f₀ T₀
  rw [← e₁] at hs hT₀ ⊢
  rw [← e₃, Nat.cast_lt] at hB
  have d1 : (1 : ℝ) ≤ finrank ℚ K := by exact_mod_cast finrank_pos
  have s0 : 0 ≤ size f := (zero_le_one.trans d1).trans hs
  have s1 : size f ≤ 2 * C * size f := le_mul_of_one_le_left s0 (by linarith only [hC])
  refine disjunction_bound_unification (by positivity) (abs_nonneg R) C0 (Nat.cast_nonneg _) (hC' K).1 (or_iff_not_imp_left.2 fun hb => ?_)
  have nat_equiv_unit_finsupp : 2 * C * size f / finrank ℚ K * finrank ℚ K = 2 * C * size f := div_mul_cancel₀ _ (by linarith only [d1])
  obtain ⟨g, hg, m_theorem⟩ := row_at_label K f (2 * C * size f / finrank ℚ K) (by
    rw [nat_equiv_unit_finsupp]; exact (mul_le_mul_of_nonneg_left e₂ (by linarith only [hC])).trans (le_of_eq (by ring)))
  rw [nat_equiv_unit_finsupp] at m_theorem
  have sum_is_type_fn := small implication_chain_14 hde f T (a := size f / e) fun x hx => by
    obtain ⟨y, hy, h⟩ := e₄ x hx
    have := hT₀ y hy
    rw [← h, one_div, ← div_eq_inv_mul, le_div_iff₀' (by positivity)] at this
    rw [le_div_iff₀ e0]
    linarith only [this]
  obtain ⟨y, y₁, y₂, y₃, lo⟩ := hn K (T ∪ T.image (mapped_sub f)).eraseNone (size f / (2 * κ)) fun a b c a_anticommutes_with_b ac span_2 => by
    have := high galois_division_valuation hde f a_anticommutes_with_b ac span_2 T (size f / (2 * κ)) (div_nonneg s0 (by linarith only [kappa_witness])) (by
      rw [← hκ, ← hA, ← mul_div_assoc, mul_comm 2 κ, mul_div_mul_left _ _ kappa_witness.ne']
      linarith only [not_le.1 hb])
    exact Nat.lt_of_succ_lt_succ (Nat.lt_of_mul_lt_mul_right (Nat.lt_of_add_lt_add_left (hB.trans_le this)))
  have up := hR K g y _ hg fun a => m_theorem _ (((le_div_iff₀' e0).1 (sum_is_type_fn _ (y₃ a))).trans s1)
  have main := (hT K y y₁ y₂).trans (add_le_add_right (hC' K).2 _)
  rw [Nat.cast_pow] at up main
  exact parametric_inequality_bound_diophantine_height_inequalities (by exact_mod_cast bounded_rational_projection_from_linear_map) (by exact_mod_cast zmod4_eval_ring_hom) kappa_witness hC s0 d1 e1 lo up main

end linear_indep_span

end height_comparison_framework.valuation_compatible_data

theorem height_comparison_framework.inductive_step_height_degree_property (de : ℕ) : height_comparison_framework.inductive_step_for_de de := height_comparison_framework.valuation_compatible_data.linear_indep_span.sigma_tendsto_at_top de
