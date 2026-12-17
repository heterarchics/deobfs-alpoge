import Proofs.tower_complexity_bounds
import Proofs.theta_function_algebraicity
import Proofs.theta_series_quadratic_forms_2

namespace matrix_quadratic_forms

open ring_automorphism_lifting.K Matrix Complex bounded_height_framework.gaussian_theta_transformations Module

variable {g M : ℕ}

open Submodule in
private theorem adjoin_finite_dim_bound_matrix_quadratic_forms {K ι : Type} [Field K] [Algebra K ℂ] [Fintype ι] {y : ι → ℂ} {n : ι → ℕ}
    (hn : ∀ i, 2 ≤ n i) (h : ∀ i, y i ^ n i ∈ span K (insert 1 (Set.range y))) :
    FiniteDimensional K (IntermediateField.adjoin K (Set.range y)) ∧
      finrank K (IntermediateField.adjoin K (Set.range y)) ≤ ∏ i, n i := by
  classical
  let W := span K (Set.range fun e : ∀ i, Fin (n i) => ∏ i, y i ^ (e i : ℕ))
  have mono : ∀ d (e : ι → ℕ), ∑ i, e i < d → ∏ i, y i ^ e i ∈ W := fun d => by
    induction d with
    | zero => simp
    | succ d ih =>
      intro e he
      by_cases! k : ∀ i, e i < n i
      · exact subset_span ⟨fun i => ⟨e i, k i⟩, rfl⟩
      obtain ⟨i, hi⟩ := k
      obtain ⟨e, rfl⟩ := exists_add_of_le (show Pi.single i (n i) ≤ e from fun j => by
        by_cases c : j = i <;> simp [c, hi])
      have single : ∀ j m, ∏ l, y l ^ (Pi.single j m + e : ι → ℕ) l = y j ^ m * ∏ l, y l ^ e l := fun j m => by
        simp only [Pi.add_apply, pow_add, Finset.prod_mul_distrib]
        simp [Pi.single_apply]
      have := hn i
      simp only [Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single', Finset.mem_univ, ite_true] at he
      rw [single]
      refine (span_le (p := W.comap (LinearMap.mulRight K _))).2 ?_ (h i)
      rintro _ (rfl | ⟨j, rfl⟩)
      · simpa using ih e (by omega)
      · have := ih (Pi.single j 1 + e) (by simp [Finset.sum_add_distrib]; omega)
        rwa [single, pow_one] at this
  have le : (Algebra.adjoin K (Set.range y)).toSubmodule ≤ W := by
    rw [Algebra.adjoin_eq_span, span_le]
    intro x hx
    obtain ⟨e, rfl⟩ := Submonoid.mem_closure_range_iff_of_fintype.1 hx
    exact mono _ e (Nat.lt_succ_self _)
  have : FiniteDimensional K W := FiniteDimensional.span_of_finite K (Set.finite_range _)
  have fin := Submodule.finiteDimensional_of_le le
  rw [← IntermediateField.adjoin_toSubalgebra_of_isAlgebraic fun x hx => (IsIntegral.of_mem_of_fg _
    (Module.Finite.iff_fg.1 fin) x (Algebra.subset_adjoin hx)).isAlgebraic] at le fin
  exact ⟨fin, (finrank_mono le).trans ((finrank_range_le_card _).trans (by simp))⟩

private theorem exists_root_power_decomposition {Ω : Matrix (Fin g) (Fin g) ℂ} (h : symmetric_positive_definite_imaginary Ω) (M₀ : M ≠ 0)
    (l : (Fin g → ℤ) × (Fin g → ℤ)) :
    ∃ (n : ℤ) (r : connected_decomposition_group_action (Fin g) M), gaussian_lattice_product Ω (scaled_lattice_vector_matrix_quadratic_forms_2 M l) = ex (1 / M ^ 2) ^ n * evaluate_quadratic_form M Ω r := by
  have e : scaled_base_point (0 : connected_decomposition_group_action (Fin g) 1) = 0 := by ext <;> simp [scaled_base_point]
  simpa [theta_shift_identity_matrix_quadratic_forms_2 h, alg_ev_map, e, sym, approximation_hypotheses_valuation_definitions.ex_zero] using gaussian_sum_decomposition_matrix_quadratic_forms_3 h M₀ (one_dvd M) l 0

private theorem root_of_unity_power_identity_matrix_quadratic_forms_2 {k : ℕ} (N₀ : M * k ≠ 0) :
    ex (1 / M ^ 2) = ex (1 / (M * k : ℕ) ^ 2) ^ ((k : ℤ) ^ 2) := by
  have : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (left_ne_zero_of_mul N₀)
  have : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (right_ne_zero_of_mul N₀)
  rw [← ex_mul_pow]
  congr 1
  push_cast
  field_simp

private theorem bilinear_form_as_root_power (b : connected_decomposition_group_action (Fin g) M) :
    bilinear_form_evaluation_matrix_quadratic_forms b = ex (1 / M ^ 2) ^ (∑ i, (b.1 i : ℕ) * (b.2 i : ℕ)) := by
  rw [← zpow_natCast, ← ex_mul_pow, bilinear_form_evaluation_matrix_quadratic_forms]
  congr 1
  simp only [embed_real_to_complex_complex_exponential_fundamentals, scaled_base_point, dotProduct]
  push_cast
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by ring

open approximation_hypotheses_valuation_definitions in
private theorem quartic_theta_expansion {Ω : Matrix (Fin g) (Fin g) ℂ} (h : symmetric_positive_definite_imaginary Ω) : ∃ c : connected_decomposition_group_action (Fin g) 2 → ℂ,
    (∀ x, Fintype.card (connected_decomposition_group_action (Fin g) 2) * gaussian_lattice_product Ω ((1 / 2 : ℝ) • x) ^ 4 = ∑ b, c b * lift_to_away_den 2 Ω x b) ∧
      ∀ b x, c b * lift_to_away_den 2 Ω x b = ∑ d : connected_decomposition_group_action (Fin g) 2, ex (-2 * sym (scaled_base_point b) (energy_vector (up d))) *
        (ex ((up d).1 ⬝ᵥ (up d).2 : ℤ) * (ex (sym (energy_vector (up d)) x) * gaussian_lattice_product Ω ((1 / 2 : ℝ) • (x + energy_vector (up d))) ^ 4)) := by
  have gaussians_is_gaussian : structure_differentiable_at_zero Ω 1 fun x => gaussian_lattice_product Ω ((1 / 2 : ℝ) • x) ^ 4 := by
    simpa only [add_zero, pow_succ, pow_zero, one_mul] using four_gaussian_product_integral h (a := 0) (b := 0) (c := 0) (d := 0) (by simp)
  choose c hc using theta_projection_eigenvalue (m := 2) h even_two gaussians_is_gaussian fun l => funext fun x => by
    rw [alg_ev_map, smul_add, smul_smul, Nat.cast_ofNat, one_div_mul_cancel two_ne_zero, one_smul, gaussian_shift_identity_complex_exponential_fundamentals h, ← ex_two_mul_int_eq_one,
      ← ex_add_periodic_function_fourier, mul_pow, ← mul_assoc, ← zpow_natCast (ex _), ← ex_mul_pow, ← ex_add_periodic_function_fourier,
      ex_periodic_mod_two (t := 0) (2 * (l.1 ⬝ᵥ l.2)), ex_zero, one_mul]
    rw [sym_smul_left_theta_exponential_symmetry, sym_smul_right_theta_exponential_symmetry]
    push_cast
    ring
  refine ⟨c, fun x => ?_, fun b x => ?_⟩
  · exact (congrFun (theta_projection_sum_identity (m := 2) (F := fun x => gaussian_lattice_product Ω ((1 / 2 : ℝ) • x) ^ 4)) x).symm.trans
      ((Finset.sum_apply _ _ _).trans (Finset.sum_congr rfl fun b _ => theta_shift_identity_matrix_quadratic_forms_2 h x b ▸ congrFun (hc b) x))
  · rw [theta_shift_identity_matrix_quadratic_forms_2 h]
    refine (congrFun (hc b) x).symm.trans ?_
    simp only [P, S, alg_ev_map, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ofReal_one, one_mul]

theorem span_membership_of_theta_ratio {Ω : Matrix (Fin g) (Fin g) ℂ} (h : symmetric_positive_definite_imaginary Ω) {κ : ℂ} (infinite_place_coefficient_data : κ ≠ 0) {K : Subfield ℂ}
    (four : ∀ d : connected_decomposition_group_action (Fin g) 4, gaussian_lattice_product Ω (scaled_base_point d) / κ ∈ K) (M₀ : M ≠ 0) (hM : 4 ∣ M) (root : ex (1 / M ^ 2) ∈ K)
    (r : connected_decomposition_group_action (Fin g) M) : (evaluate_quadratic_form M Ω r / κ) ^ 4 ∈ Submodule.span K (Set.range fun r => evaluate_quadratic_form M Ω r / κ) := by
  obtain ⟨c, hc, hc'⟩ := quartic_theta_expansion h
  have card : (Fintype.card (connected_decomposition_group_action (Fin g) 2) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have small : ex (1 / (4 : ℕ) ^ 2) ∈ K := by
    obtain ⟨j, rfl⟩ := hM
    exact root_of_unity_power_identity_matrix_quadratic_forms_2 M₀ ▸ zpow_mem root _
  have phase : ∀ (n : ℤ) l l', ex (n * sym (scaled_lattice_vector_matrix_quadratic_forms_2 4 l) (scaled_lattice_vector_matrix_quadratic_forms_2 (ν := Fin g) 4 l')) ∈ K := fun n l l' => by
    convert zpow_mem small (n * (l.1 ⬝ᵥ l'.2 - l.2 ⬝ᵥ l'.1)) using 1
    rw [← ex_mul_pow, scaled_lattice_vector_matrix_quadratic_forms_2, scaled_lattice_vector_matrix_quadratic_forms_2, approximation_hypotheses_valuation_definitions.sym_smul_left_theta_exponential_symmetry, approximation_hypotheses_valuation_definitions.sym_smul_right_theta_exponential_symmetry, approximation_hypotheses_valuation_definitions.sym_of_embed_pair_formula]
    congr 1
    push_cast
    ring
  have linear_chaining_inequality : ∀ l, energy_vector l = scaled_lattice_vector_matrix_quadratic_forms_2 (ν := Fin g) 4 ((4 : ℤ) • l) := fun l => by
    rw [scaled_lattice_vector_matrix_quadratic_forms_2, approximation_hypotheses_valuation_definitions.embed_int_smul, smul_smul]
    norm_num
  have pair_of_fin2 : ∀ l, scaled_lattice_vector_matrix_quadratic_forms_2 2 l = scaled_lattice_vector_matrix_quadratic_forms_2 (ν := Fin g) 4 ((2 : ℤ) • l) := fun l => by
    rw [scaled_lattice_vector_matrix_quadratic_forms_2, scaled_lattice_vector_matrix_quadratic_forms_2, approximation_hypotheses_valuation_definitions.embed_int_smul, smul_smul]
    norm_num
  have coeff : ∀ b, c b / κ ^ 3 ∈ K := fun b => by
    obtain ⟨b', hb⟩ := Function.ne_iff.1 (evaluation_nonzero_hensel_lift_main_2 h even_two two_ne_zero 0)
    rw [theta_shift_identity_matrix_quadratic_forms_2 h, alg_ev_map, zero_add] at hb
    have ne : lift_to_away_den 2 Ω (scaled_lattice_vector_matrix_quadratic_forms_2 2 (approximation_hypotheses_valuation_definitions.up b' - approximation_hypotheses_valuation_definitions.up b)) b ≠ 0 := by
      have e : scaled_lattice_vector_matrix_quadratic_forms_2 2 (approximation_hypotheses_valuation_definitions.up b' - approximation_hypotheses_valuation_definitions.up b) + scaled_base_point b = scaled_base_point b' := by
        rw [approximation_hypotheses_valuation_definitions.eq_scaled_up, approximation_hypotheses_valuation_definitions.eq_scaled_up, scaled_lattice_vector_matrix_quadratic_forms_2, ← smul_add, ← approximation_hypotheses_valuation_definitions.embed_additive_theta_exponential_symmetry, sub_add_cancel]
      rw [theta_shift_identity_matrix_quadratic_forms_2 h, alg_ev_map, e]
      exact mul_ne_zero (approximation_hypotheses_valuation_definitions.ex_never_zero_periodic_function_fourier _) (right_ne_zero_of_mul hb)
    have e := hc' b (scaled_lattice_vector_matrix_quadratic_forms_2 2 (approximation_hypotheses_valuation_definitions.up b' - approximation_hypotheses_valuation_definitions.up b))
    generalize approximation_hypotheses_valuation_definitions.up b' - approximation_hypotheses_valuation_definitions.up b = l at ne e
    have value : lift_to_away_den 2 Ω (scaled_lattice_vector_matrix_quadratic_forms_2 2 l) b / κ ∈ K := by
      obtain ⟨n, r, e⟩ := gaussian_sum_decomposition_matrix_quadratic_forms_3 h four_ne_zero (by norm_num : 2 ∣ 4) ((2 : ℤ) • l) b
      rw [pair_of_fin2, e, mul_div_assoc]
      exact mul_mem (zpow_mem small n) (four r)
    have sum : c b * lift_to_away_den 2 Ω (scaled_lattice_vector_matrix_quadratic_forms_2 2 l) b / κ ^ 4 ∈ K := by
      rw [e, Finset.sum_div]
      refine sum_mem fun d _ => ?_
      have e' : (1 / 2 : ℝ) • (scaled_lattice_vector_matrix_quadratic_forms_2 2 l + energy_vector (approximation_hypotheses_valuation_definitions.up d)) = scaled_lattice_vector_matrix_quadratic_forms_2 4 (l + (2 : ℤ) • approximation_hypotheses_valuation_definitions.up d) := by
        rw [scaled_lattice_vector_matrix_quadratic_forms_2, scaled_lattice_vector_matrix_quadratic_forms_2, approximation_hypotheses_valuation_definitions.embed_additive_theta_exponential_symmetry, approximation_hypotheses_valuation_definitions.embed_int_smul]
        push_cast
        module
      obtain ⟨n, r, e''⟩ := exists_root_power_decomposition h four_ne_zero (l + (2 : ℤ) • approximation_hypotheses_valuation_definitions.up d)
      rw [mul_div_assoc, mul_div_assoc, mul_div_assoc, ← div_pow, e', e'', mul_div_assoc]
      refine mul_mem ?_ (mul_mem (approximation_hypotheses_valuation_definitions.ex_two_mul_int_eq_one _ ▸ zpow_mem (neg_mem (one_mem _)) _) (mul_mem ?_
        (pow_mem (mul_mem (zpow_mem small n) (four r)) 4)))
      · have := phase (-2) ((2 : ℤ) • approximation_hypotheses_valuation_definitions.up b) ((4 : ℤ) • approximation_hypotheses_valuation_definitions.up d)
        rwa [← linear_chaining_inequality, ← pair_of_fin2, scaled_lattice_vector_matrix_quadratic_forms_2, ← approximation_hypotheses_valuation_definitions.eq_scaled_up, Int.cast_neg, Int.cast_ofNat] at this
      · simpa only [← linear_chaining_inequality, ← pair_of_fin2, Int.cast_one, one_mul] using phase 1 ((4 : ℤ) • approximation_hypotheses_valuation_definitions.up d) ((2 : ℤ) • l)
    convert div_mem sum value using 1
    field_simp
  have mem : ∀ b, lift_to_away_den 2 Ω (scaled_lattice_vector_matrix_quadratic_forms_2 M ((2 : ℤ) • approximation_hypotheses_valuation_definitions.up r)) b / κ ∈
      Submodule.span K (Set.range fun r => evaluate_quadratic_form M Ω r / κ) := fun b => by
    obtain ⟨n, r, e⟩ := gaussian_sum_decomposition_matrix_quadratic_forms_3 h M₀ (dvd_trans (by norm_num : 2 ∣ 4) hM) ((2 : ℤ) • approximation_hypotheses_valuation_definitions.up r) b
    rw [e, mul_div_assoc]
    exact Submodule.smul_mem _ (⟨_, zpow_mem root n⟩ : K) (Submodule.subset_span ⟨r, rfl⟩)
  rw [scaled_lattice_vector_matrix_quadratic_forms_2, approximation_hypotheses_valuation_definitions.embed_int_smul, smul_comm, ← approximation_hypotheses_valuation_definitions.eq_scaled_up] at mem
  have e₁ := hc (((2 : ℤ) : ℝ) • scaled_base_point r)
  rw [smul_smul, show (1 / 2 : ℝ) * (2 : ℤ) = 1 by norm_num, one_smul] at e₁
  have e : (evaluate_quadratic_form M Ω r / κ) ^ 4 = Fintype.card (connected_decomposition_group_action (Fin g) 2) * gaussian_lattice_product Ω (scaled_base_point r) ^ 4 /
      (κ ^ 4 * Fintype.card (connected_decomposition_group_action (Fin g) 2)) := by
    rw [evaluate_quadratic_form]
    field_simp
  rw [e, e₁, Finset.sum_div]
  refine sum_mem fun b _ => ?_
  convert Submodule.smul_mem _ (⟨_, div_mem (coeff b) (natCast_mem K (Fintype.card (connected_decomposition_group_action (Fin g) 2)))⟩ : K)
    (mem b) using 1
  simp only [Subfield.smul_def, smul_eq_mul]
  field_simp

theorem field_extension_degree_bound_matrix_quadratic_forms (M₀ : M ≠ 0) (h₄ : 4 ∣ M) {k : ℕ} (hk : k ≠ 0) (Ω : Matrix (Fin g) (Fin g) ℂ)
    (h : symmetric_positive_definite_imag Ω) (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : derivation_rank_kernel_structure g M → L)
    (hy : proportional_to_embedding i (theta_series_zero_linear_term M Ω) y) :
    ∃ (L' : Type) (_ : Field L') (_ : NumberField L') (_ : Algebra L L') (z : theta_data_structure g (M * k) L'),
      z.Ω = Ω ∧ z.i.comp (algebraMap L L') = i ∧ finrank L L' ≤ aux_bound_sq g (M * k) := by
  obtain ⟨κ, hκ⟩ := hy
  have N₀ : M * k ≠ 0 := mul_ne_zero M₀ hk
  have value : ∀ b : connected_decomposition_group_action (Fin g) M,
      ex (1 / M ^ 2) ^ (∑ i, (b.1 i : ℕ) * (b.2 i : ℕ)) * evaluate_quadratic_form M Ω b = κ * i (y b) := fun b =>
    bilinear_form_as_root_power b ▸ (twisted_eval_symmetric_case h.1 b).symm.trans (congrFun hκ b)
  have infinite_place_coefficient_data : κ ≠ 0 := by
    rintro rfl
    refine evaluation_nonzero_hensel_lift_main_2 (Ω := Ω) h (even_iff_two_dvd.2 (dvd_trans (by norm_num) h₄)) M₀ 0 (funext fun b => ?_)
    have e : gaussian_lattice_product Ω (scaled_base_point b) = 0 :=
      (mul_eq_zero.1 ((value b).trans (zero_mul _))).resolve_left (pow_ne_zero _ (approximation_hypotheses_valuation_definitions.ex_never_zero_periodic_function_fourier _))
    rw [theta_shift_identity_matrix_quadratic_forms_2 h, alg_ev_map, zero_add, e, mul_zero, Pi.zero_apply]
  let := i.toAlgebra
  let u : Unit → ℂ := fun _ => ex (1 / (M * k : ℕ) ^ 2)
  obtain ⟨vanishing_eventually, le₁⟩ := adjoin_finite_dim_bound_matrix_quadratic_forms (K := L) (y := u) (n := fun _ => 2 * (M * k) ^ 2)
    (fun _ => Nat.le_mul_of_pos_right 2 (by positivity)) fun _ => by
      have : ((M * k : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 N₀
      rw [← zpow_natCast, ← ex_mul_pow, approximation_hypotheses_valuation_definitions.ex_periodic_mod_two (t := 0) 1 (by
        rw [Int.cast_natCast, Nat.cast_mul 2, Nat.cast_pow]
        field_simp
        norm_num), approximation_hypotheses_valuation_definitions.ex_zero]
      exact Submodule.subset_span (Set.mem_insert _ _)
  set E := IntermediateField.adjoin L (Set.range u)
  have root : ex (1 / (M * k : ℕ) ^ 2) ∈ E := IntermediateField.subset_adjoin _ _ ⟨(), rfl⟩
  have frame_e_is_root_of_cubic : ex (1 / M ^ 2) ∈ E := root_of_unity_power_identity_matrix_quadratic_forms_2 N₀ ▸ zpow_mem root _
  have four : ∀ d : connected_decomposition_group_action (Fin g) 4, gaussian_lattice_product Ω (scaled_base_point d) / κ ∈ E := fun d => by
    obtain ⟨j, hj⟩ := h₄
    have e : scaled_base_point d = scaled_lattice_vector_matrix_quadratic_forms_2 M ((j : ℤ) • approximation_hypotheses_valuation_definitions.up d) := by
      have : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (right_ne_zero_of_mul (hj ▸ M₀))
      rw [approximation_hypotheses_valuation_definitions.eq_scaled_up, scaled_lattice_vector_matrix_quadratic_forms_2, approximation_hypotheses_valuation_definitions.embed_int_smul, smul_smul, hj]
      congr 1
      push_cast
      field_simp
    obtain ⟨n, r, e'⟩ := exists_root_power_decomposition h M₀ ((j : ℤ) • approximation_hypotheses_valuation_definitions.up d)
    rw [e, e', mul_div_assoc]
    refine mul_mem (zpow_mem frame_e_is_root_of_cubic n) ?_
    convert div_mem (E.algebraMap_mem (y r)) (pow_mem frame_e_is_root_of_cubic (∑ i, (r.1 i : ℕ) * (r.2 i : ℕ))) using 1
    rw [div_eq_div_iff infinite_place_coefficient_data (pow_ne_zero _ (approximation_hypotheses_valuation_definitions.ex_never_zero_periodic_function_fourier _)), mul_comm, value, mul_comm]
    rfl
  let x : connected_decomposition_group_action (Fin g) (M * k) → ℂ := fun r => evaluate_quadratic_form (M * k) Ω r / κ
  obtain ⟨h_nonzero_vanishing, le₂⟩ := adjoin_finite_dim_bound_matrix_quadratic_forms (K := E) (y := x) (n := fun _ => 4) (fun _ => by norm_num) fun r =>
    Submodule.span_mono (Set.subset_insert _ _)
      (span_membership_of_theta_ratio h infinite_place_coefficient_data (K := E.toSubfield) four N₀ (h₄.mul_right k) root r)
  set F := IntermediateField.adjoin E (Set.range x)
  have : FiniteDimensional L F := FiniteDimensional.trans L E F
  refine ⟨F, inferInstance, NumberField.of_module_finite L F, inferInstance,
    ⟨Ω, algebraMap F ℂ, fun r => ⟨x r, IntermediateField.subset_adjoin _ _ ⟨r, rfl⟩⟩, h,
      ⟨algebraMap E F ⟨_, root⟩, rfl⟩, κ, infinite_place_coefficient_data, funext fun r => (mul_div_cancel₀ _ infinite_place_coefficient_data).symm⟩, rfl, rfl, ?_⟩
  have := Module.Free.of_divisionRing E F
  rw [← finrank_mul_finrank L E F]
  exact Nat.mul_le_mul (le₁.trans_eq (by simp)) (le₂.trans_eq (by simp [two_mul, pow_add]))

end matrix_quadratic_forms
