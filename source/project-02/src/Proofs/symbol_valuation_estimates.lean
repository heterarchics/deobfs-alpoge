import Proofs.filtration_unit_ball

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.Flat.paired_orthogonality.flat_symbol_identities
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework.algebraic_number_theory_minkowski cone_replacement_property
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_2)

variable {p : ℕ} [Fact p.Prime] {r : ℕ} (f : combinatorial_data_structure r) {𝒲 : Type} {o : 𝒲 → Fin 6 → ℝ} {G : 𝒲 → ℝ}

private theorem symbol_multiplicative (x y : MvPolynomial (move_type r) ℤ) : symbol p 2 (x * y) = symbol p 2 x * symbol p 2 y :=
  eval₂_mul _ _

private theorem symbol_pow_mul (x : MvPolynomial (move_type r) ℤ) (k : ℕ) : symbol p 2 (x ^ k) = symbol p 2 x ^ k :=
  eval₂_pow _ _

private theorem symbol_sub_additive (x y : MvPolynomial (move_type r) ℤ) : symbol p 2 (x - y) = symbol p 2 x - symbol p 2 y :=
  eval₂_sub _ _ _

private theorem symbol_coeff_zero_membership : (symbol p 2 f.fst_3).coeff 0 ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 (1 / p) ∧
    (symbol p 2 f.snd).coeff 0 ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 (1 / p) ∧ (symbol p 2 f.snd).coeff 1 ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 1 := by
  have ha := coeff_zero_one_weighted_membership (p := p) 1 (Sum.inl 0 : move_type r)
  have hb := coeff_zero_one_weighted_membership (p := p) 1 (Sum.inl 1 : move_type r)
  have hab : (symbol p 2 (X (Sum.inl 0) + X (Sum.inl 1) : MvPolynomial (move_type r) ℤ)).coeff 0 ∈
      weight_le_submodule_graded_ideal_witt_constructions_2 p _ (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 (1 / p) := by
    rw [show symbol p 2 (X (Sum.inl 0) + X (Sum.inl 1) : MvPolynomial (move_type r) ℤ) =
      symbol p 2 (X (Sum.inl 0)) + symbol p 2 (X (Sum.inl 1)) from eval₂_add _ _, WittVector.add_coeff_zero]
    exact add_mem ha.1 hb.1
  unfold combinatorial_data_structure.fst_3 combinatorial_data_structure.snd
  generalize f.build_frame = i
  fin_cases i
  exacts [⟨ha.1, hb⟩, ⟨hb.1, ha⟩, ⟨hab, ha⟩]

private theorem degree_constraints : f.e * f.masked_perturbed_ratio_flat_main_constructions 2 = f.k * f.masked_perturbed_ratio_flat_main_constructions 0 + f.e * f.masked_perturbed_ratio_flat_main_constructions 1 ∧ f.masked_perturbed_ratio_flat_main_constructions 3 = 7 ∧ f.masked_perturbed_ratio_flat_main_constructions 4 = 7 ∧
    f.e ≠ 0 ∧ f.k + 3 * f.e + 3 ≤ flat_degree_bound r := by
  have h : flat_degree_bound r = 8 * r ^ 3 + 24 * r ^ 2 + 24 * r + 8 := by unfold flat_degree_bound; ring
  rcases f with x | j
  · have h₁ := x.2.2.1.2
    have h₂ := x.2.2.2.2
    refine ⟨?_, rfl, rfl, Nat.succ_ne_zero _, ?_⟩
    · show combinatorial_data_structure.e (.inl x) * (21 * combinatorial_data_structure.k (.inl x) + 20) =
        combinatorial_data_structure.k (.inl x) * (7 * combinatorial_data_structure.e (.inl x)) + combinatorial_data_structure.e (.inl x) * (14 * combinatorial_data_structure.k (.inl x) + 20)
      ring
    · show (x.2.2.2 : ℕ) + 3 * ((x.2.2.1 : ℕ) + 1) + 3 ≤ _
      omega
  · refine ⟨?_, rfl, rfl, one_ne_zero, ?_⟩
    · show 1 * (r + 2) = r * 1 + 1 * 2
      ring
    · show r + 3 * 1 + 3 ≤ _
      omega

private theorem main_existence_flat_symbol_identities (hs : flat_witt_polynomial_identities) (hp : p ≠ 2) (hg : ∀ v, f.weight_constraint (o v) (G v)) :
    ∃ (u : ℕ) (Z : combinatorial_structure_probabilistic_independence_bounds_2 p 2 (move_type r)), f.weight_tuple 2 = u + 1 ∧
      f.height_bound_flat_polynomial_setup = 2 * u + f.e * f.masked_perturbed_ratio_flat_main_constructions 2 + (f.e - 1) * (u + 1) ∧
      ((symbol p 2 f.stdBasis_x).coeff 0 ∈ scaled_filtration_submodule p (masked_perturbed_ratio_flat_main_constructions r) f.submodule_2 f.weight_tuple o 1 u fun _ => 0) ∧
      (symbol p 2 f.stdBasis_x).coeff 0 ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 (1 / p) ∧ (symbol p 2 f.stdBasis_x).coeff 1 ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 1 ∧
      Z ∈ filtration_submodule_flat_witt_coefficient_bounds p (masked_perturbed_ratio_flat_main_constructions r) f.submodule_2 f.weight_tuple o 4 (2 * u + 2) G ∧
      ((symbol p 2 f.stdBasis_x).coeff 0 ^ p) ^ 2 * witt_cross_product (symbol p 2 f.fst_3) (symbol p 2 f.snd) =
        witt_cross_product (symbol p 2 f.top) (symbol p 2 f.stdBasis_x * symbol p 2 f.snd) + Z := by
  cases hf : f.shift
  · have hu : symbol p 2 f.stdBasis_x = 1 := by
      rw [combinatorial_data_structure.stdBasis_x, hf, if_neg Bool.false_ne_true]
      exact eval₂_one _ _
    refine ⟨0, 0, by simp [combinatorial_data_structure.weight_tuple, hf], by simp [combinatorial_data_structure.height_bound_flat_polynomial_setup, combinatorial_data_structure.weight_tuple, hf], ?_, ?_, ?_,
      zero_mem _, ?_⟩ <;> rw [hu]
    · rw [WittVector.one_coeff_zero]
      exact filtration_monotone_flat_witt_coefficient_bounds (unit_ball_intersection_in_filtration le_rfl (one_in_valuation_ring _) (one_in_valuation_ring _)) (by positivity) (by simp) (by simp)
    · rw [WittVector.one_coeff_zero]
      exact weighted_sublevel_set_monotone (by positivity) (one_in_valuation_ring _)
    · rw [WittVector.one_coeff_eq_of_pos _ _ _ one_pos]
      exact zero_mem _
    · rw [WittVector.one_coeff_zero, combinatorial_data_structure.top, hf, if_neg Bool.false_ne_true, one_pow, one_pow, one_mul, one_mul,
        add_zero]
  · obtain ⟨-, w₃, w₄, -⟩ := degree_constraints f
    have hu : f.stdBasis_x = f.var_inr 3 := by rw [combinatorial_data_structure.stdBasis_x, hf, if_pos rfl]
    have ht : f.top = f.var_inr 3 * f.fst_3 - f.var_inr 4 * f.snd := by rw [combinatorial_data_structure.top, hf, if_pos rfl]
    have hε := in_A (p := p) (w := masked_perturbed_ratio_flat_main_constructions r) (g := f.submodule_2) (m := f.weight_tuple) (o := o) (.inr (f, 3))
    have hA := in_A (p := p) (w := masked_perturbed_ratio_flat_main_constructions r) (g := f.submodule_2) (m := f.weight_tuple) (o := o) (.inr (f, 4))
    have hd := coeff_zero_one_weighted_membership (p := p) 1 (.inr (f, 3) : move_type r)
    rw [show masked_perturbed_ratio_flat_main_constructions r (.inr (f, 3)) = 7 from w₃] at hε
    rw [show masked_perturbed_ratio_flat_main_constructions r (.inr (f, 4)) = 7 from w₄] at hA
    have hl : (symbol p 2 f.fst_3).coeff 0 ∈ scaled_filtration_submodule p (masked_perturbed_ratio_flat_main_constructions r) f.submodule_2 f.weight_tuple o 1 (1 : ℕ) fun v => o v 1 :=
      scaled_filtration_monotone (e_i_over_d_xk_in_valuation (g := f.submodule_2) 0) le_rfl le_rfl fun v => (hg v).least.1
    have hl' : (symbol p 2 f.snd).coeff 0 ∈ scaled_filtration_submodule p (masked_perturbed_ratio_flat_main_constructions r) f.submodule_2 f.weight_tuple o 1 (1 : ℕ) fun v => o v 1 :=
      e_i_over_d_xk_in_valuation (g := f.submodule_2) 1
    have z₁ := filtration_mul_flat_witt_coefficient_bounds (filtration_element_power (step_mem_chain hl') 2) (sub_mem (filtration_mul_flat_witt_coefficient_bounds (step_mem_chain hA.1) hε.2) (filtration_mul_flat_witt_coefficient_bounds (step_mem_chain hε.1) hA.2))
    have z₂ := filtration_mul_flat_witt_coefficient_bounds (step_mem_chain (scaled_filtration_mul hε.1 hl'))
      (scaled_filtration_pth_power_le (homogeneous_polynomial_eval_in_submodule_power (hs p hp).1 (scaled_filtration_mul hε.1 hl) (neg_mem (scaled_filtration_mul hA.1 hl'))))
    rw [hu, ht]
    refine ⟨7, _, by simp [combinatorial_data_structure.weight_tuple, hf], by simp [combinatorial_data_structure.height_bound_flat_polynomial_setup, combinatorial_data_structure.weight_tuple, hf], hε.1, hd.1, hd.2,
      add_mem (filtration_monotone_flat_witt_coefficient_bounds z₁ (by norm_num) (by norm_num) fun v => ?_) (filtration_monotone_flat_witt_coefficient_bounds z₂ (by norm_num) (by norm_num) fun v => ?_),
      ?_⟩
    · have := (hg v).modified_energy_functional.2.2.2 hf
      push_cast
      linarith
    · linarith [(hg v).modified_energy_functional.2.2.2 hf]
    · simp only [combinatorial_data_structure.var_inr, symbol_sub_additive, symbol_multiplicative, witt_cross_product, witt_vector_sub_coeff_one hs hp, witt_mul_coeff_one_char_p hs hp, witt_vector_mul_coeff_zero,
        witt_vector_sub_coeff_zero_flat_witt_coefficient_bounds, sub_pow_char, mul_pow]
      ring

private theorem key_valuation_estimate (hs : flat_witt_polynomial_identities) (hp : p ≠ 2) {n L Y E M : WittVector p (combinatorial_structure_probabilistic_independence_bounds_2 p 2 (move_type r))} (e k : ℕ)
    {a b c d : ℝ} (hn : n.coeff 0 ∈ scaled_filtration_submodule p (masked_perturbed_ratio_flat_main_constructions r) f.submodule_2 f.weight_tuple o 1 a fun v => o v 5)
    (hn₁ : n.coeff 1 ∈ filtration_submodule_flat_witt_coefficient_bounds p (masked_perturbed_ratio_flat_main_constructions r) f.submodule_2 f.weight_tuple o 1 a fun _ => 0)
    (hY : Y.coeff 0 ∈ scaled_filtration_submodule p (masked_perturbed_ratio_flat_main_constructions r) f.submodule_2 f.weight_tuple o 1 b fun v => o v 3)
    (pos_def_preserved : Y.coeff 1 ∈ filtration_submodule_flat_witt_coefficient_bounds p (masked_perturbed_ratio_flat_main_constructions r) f.submodule_2 f.weight_tuple o 1 b fun _ => 0)
    (hE : E.coeff 0 ∈ scaled_filtration_submodule p (masked_perturbed_ratio_flat_main_constructions r) f.submodule_2 f.weight_tuple o 1 c fun v => o v 4)
    (h_approx_condition : E.coeff 1 ∈ filtration_submodule_flat_witt_coefficient_bounds p (masked_perturbed_ratio_flat_main_constructions r) f.submodule_2 f.weight_tuple o 1 c fun _ => 0)
    (hL : L.coeff 0 ∈ scaled_filtration_submodule p (masked_perturbed_ratio_flat_main_constructions r) f.submodule_2 f.weight_tuple o 1 d fun v => o v 2)
    (hM : M.coeff 0 ∈ scaled_filtration_submodule p (masked_perturbed_ratio_flat_main_constructions r) f.submodule_2 f.weight_tuple o 2 d fun v => o v 1)
    (hom : ((e : ℝ) + 1) * a = k * b + (e + 1) * c)
    (rel : ∀ v, ((e : ℝ) + 1) * (o v 5 + o v 2) = k * o v 3 + (e + 1) * (o v 4 + o v 1)) (hg : ∀ v, f.weight_constraint (o v) (G v)) :
    M.coeff 0 ^ p * (L.coeff 0 ^ p) ^ (e + 1) * (n ^ (e + 1)).coeff 1 -
        (M.coeff 0 ^ p) ^ (e + 2) * (Y ^ k * E ^ (e + 1)).coeff 1 +
        M.coeff 0 ^ p * aeval ![(n ^ (e + 1)).coeff 0 * L.coeff 0 ^ (e + 1),
          -((Y ^ k * E ^ (e + 1)).coeff 0 * M.coeff 0 ^ (e + 1))] (fermat_quotient_sum p) ∈
      filtration_submodule_flat_witt_coefficient_bounds p (masked_perturbed_ratio_flat_main_constructions r) f.submodule_2 f.weight_tuple o (k + 3 * (e + 1) + 2) ((e + 1) * a + (e + 2) * d)
        fun v => (e + 1) * o v 5 + e * o v 2 + G v := by
  have e₀ : (0 : ℝ) ≤ e := Nat.cast_nonneg _
  have k₀ : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  rw [witt_mul_coeff_one_char_p hs hp, mul_add ((M.coeff 0 ^ p) ^ (e + 2)), witt_vector_mul_coeff_zero, witt_vector_pow_coeff_zero_witt_filtration_predicates, witt_vector_pow_coeff_zero_witt_filtration_predicates,
    witt_vector_pow_coeff_zero_witt_filtration_predicates]
  refine add_mem (sub_mem ?_ (add_mem ?_ ?_)) ?_
  · refine filtration_monotone_flat_witt_coefficient_bounds (filtration_mul_flat_witt_coefficient_bounds (filtration_mul_flat_witt_coefficient_bounds (step_mem_chain hM) (filtration_element_power (step_mem_chain hL) (e + 1)))
      (coeff_one_power_membership hs hp hn hn₁ (e + 1))) ?_ ?_ fun v => ?_ <;> push_cast
    exacts [by linarith, by linarith, by linarith [(hg v).modified_energy_functional.2.2.1]]
  · refine filtration_monotone_flat_witt_coefficient_bounds (filtration_mul_flat_witt_coefficient_bounds (filtration_element_power (step_mem_chain hM) (e + 2)) (filtration_mul_flat_witt_coefficient_bounds (step_mem_chain (e_root_pow_eq hY k))
      (coeff_one_power_membership hs hp hE h_approx_condition (e + 1)))) ?_ ?_ fun v => ?_ <;> push_cast
    exacts [by linarith, by linarith, by linarith [(hg v).modified_energy_functional.2.1, rel v]]
  · refine filtration_monotone_flat_witt_coefficient_bounds (filtration_mul_flat_witt_coefficient_bounds (filtration_element_power (step_mem_chain hM) (e + 2)) (filtration_mul_flat_witt_coefficient_bounds (step_mem_chain (e_root_pow_eq hE (e + 1)))
      (coeff_one_power_membership hs hp hY pos_def_preserved k))) ?_ ?_ fun v => ?_ <;> push_cast
    exacts [by linarith, by linarith, by linarith [(hg v).modified_energy_functional.1, rel v]]
  · refine filtration_monotone_flat_witt_coefficient_bounds (filtration_mul_flat_witt_coefficient_bounds (step_mem_chain hM) (scaled_filtration_pth_power_le (homogeneous_polynomial_eval_in_submodule_power (hs p hp).1
      (scaled_filtration_monotone (scaled_filtration_mul (e_root_pow_eq hn (e + 1)) (e_root_pow_eq hL (e + 1))) ?_ ?_ fun v => ?_)
      (neg_mem (scaled_filtration_mul (scaled_filtration_mul (e_root_pow_eq hY k) (e_root_pow_eq hE (e + 1))) (e_root_pow_eq hM (e + 1))))))) ?_ ?_ fun v => ?_ <;>
      push_cast
    exacts [by linarith, by linarith, by linarith [rel v], by linarith, by linarith,
      by linarith [(hg v).modified_energy_functional.1, (hg v).nonneg 3, rel v]]

private theorem homogeneous_bounded_eval (hg : ∀ v, f.weight_constraint (o v) (G v)) {B : MvPolynomial (Fin 2) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)} {δ : ℕ}
    (hB : B.IsHomogeneous δ) (δ₁ : p ≤ 2 * δ + 1) (δ₂ : 2 * δ ≤ p + 1) :
    aeval ![(symbol p 2 f.fst_3).coeff 0, (symbol p 2 f.snd).coeff 0] B ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 1 ∧
    ∀ x ∈ filtration_submodule_flat_witt_coefficient_bounds p (masked_perturbed_ratio_flat_main_constructions r) f.submodule_2 f.weight_tuple o (flat_degree_bound r - 1) (f.height_bound_flat_polynomial_setup + 2)
      fun v => f.weight_sum_flat_polynomial_setup (o v) + G v, aeval ![(symbol p 2 f.fst_3).coeff 0, (symbol p 2 f.snd).coeff 0] B * x ∈
        flat_submodule_sup p (masked_perturbed_ratio_flat_main_constructions r) f.submodule_2 f.weight_tuple o (flat_degree_bound r) (f.height_bound_flat_polynomial_setup + 5 / 2 + 1 / (2 * p))
          fun v => f.weight_sum_flat_polynomial_setup (o v) + G v + (1 / 2 - 1 / (2 * p)) * o v 1 := by
  have p₂ := (Fact.out : p.Prime).two_le
  have p₀ : (0 : ℝ) < p := Nat.cast_pos.2 (by omega)
  have pp : (p : ℝ) * (1 / p) = 1 := mul_one_div_cancel p₀.ne'
  have a₀ : (0 : ℝ) ≤ 1 / p := by positivity
  have a₁ := mul_le_mul_of_nonneg_right (show (p : ℝ) ≤ 2 * δ + 1 by exact_mod_cast δ₁) a₀
  have a₂ := mul_le_mul_of_nonneg_right (show 2 * (δ : ℝ) ≤ p + 1 by exact_mod_cast δ₂) a₀
  have a₃ := mul_le_mul_of_nonneg_right (show (δ : ℝ) ≤ p by exact_mod_cast (by omega : δ ≤ p)) a₀
  obtain ⟨dl, h_symbol_coeff, -⟩ := symbol_coeff_zero_membership (p := p) f
  have hl : (symbol p 2 f.fst_3).coeff 0 ∈ scaled_filtration_submodule p (masked_perturbed_ratio_flat_main_constructions r) f.submodule_2 f.weight_tuple o 1 (1 : ℕ) fun v => o v 1 :=
    scaled_filtration_monotone (e_i_over_d_xk_in_valuation (g := f.submodule_2) 0) le_rfl le_rfl fun v => (hg v).least.1
  have hl' : (symbol p 2 f.snd).coeff 0 ∈ scaled_filtration_submodule p (masked_perturbed_ratio_flat_main_constructions r) f.submodule_2 f.weight_tuple o 1 (1 : ℕ) fun v => o v 1 :=
    e_i_over_d_xk_in_valuation (g := f.submodule_2) 1
  rw [show 1 / (2 * (p : ℝ)) = 1 / p / 2 by field_simp]
  refine ⟨weighted_sublevel_set_monotone (by linarith) (unit_ball_power_bound _ _ δ (homogeneous_polynomial_eval_in_submodule_power hB dl h_symbol_coeff)), fun x hx => filtration_le_target _
    (filtration_monotone_flat_witt_coefficient_bounds (filtration_mul_flat_witt_coefficient_bounds (filtration_power_ideal δ (homogeneous_polynomial_eval_in_submodule_power hB hl hl')) hx) (by linarith) ?_ fun v => ?_)⟩
  · rw [Nat.cast_one]
    linarith
  · rw [div_eq_mul_one_div (o v 1)]
    linarith [mul_le_mul_of_nonneg_right (show 1 / 2 - 1 / (p : ℝ) / 2 ≤ δ * (1 / p) by linarith) ((hg v).nonneg 1)]

private theorem symbol_factorization {e : ℕ} (he : f.e = e + 1) :
    symbol p 2 f.constraint_vector = symbol p 2 (f.var_inr 2) ^ (e + 1) * symbol p 2 f.top ^ (e + 1) -
      symbol p 2 (f.var_inr 0) ^ f.k * symbol p 2 (f.var_inr 1) ^ (e + 1) * (symbol p 2 f.stdBasis_x * symbol p 2 f.snd) ^ (e + 1) ∧
    def_witt_coeff_power p 2 f.lead = ((symbol p 2 f.stdBasis_x).coeff 0 ^ p) ^ 2 *
      ((symbol p 2 (f.var_inr 2) ^ (e + 1)).coeff 0 ^ p * ((symbol p 2 f.top).coeff 0 ^ p) ^ e) := by
  constructor
  · rw [combinatorial_data_structure.constraint_vector, he]
    simp only [symbol_sub_additive, symbol_multiplicative, symbol_pow_mul]
    ring
  · rw [eq_coeff_zero_pow_p, combinatorial_data_structure.lead, he, Nat.add_sub_cancel]
    simp only [symbol_multiplicative, symbol_pow_mul, witt_vector_mul_coeff_zero, witt_vector_pow_coeff_zero_witt_filtration_predicates]
    ring

private theorem eval_polynomial_family {S : Type} [CommRing S] {c U n L W W' Z ρ₀ ρ₁ m₀ m₁ t₁ t₂ t₃ : S} (B A l l' : S)
    (key : c * n * L * W' = c * ρ₀ * m₁ - m₀ * ρ₁ + t₁ - t₂ + t₃) (shift : U ^ 2 * W = W' + Z) :
    c * (U ^ 2 * (n * L) * (B * W + l * l' * A)) = c * (B * (n * L * Z) + A * (U ^ 2 * (n * L) * (l * l'))) +
      B * (t₁ - t₂ + t₃) + (c * (ρ₀ * (B * m₁)) - ρ₁ * (B * m₀)) := by
  linear_combination B * key + c * B * n * L * shift

theorem main_conclusion_flat_symbol_identities (hs : flat_witt_polynomial_identities) (hp : p ≠ 2) (he : f.e < p) {B A : MvPolynomial (Fin 2) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)}
    (hh : degree_constraint B A) (hg : ∀ v, f.weight_constraint (o v) (G v)) :
    def_witt_coeff_power p 2 f.lead * witt_bilinear_form B A (symbol p 2 f.fst_3) (symbol p 2 f.snd) ∈
    flat_submodule_sup p (masked_perturbed_ratio_flat_main_constructions r) f.submodule_2 f.weight_tuple o (flat_degree_bound r) (f.height_bound_flat_polynomial_setup + 5 / 2 + 1 / (2 * p))
      (fun v => f.weight_sum_flat_polynomial_setup (o v) + G v + (1 / 2 - 1 / (2 * p)) * o v 1) ⊔
      symbol_ideal_submodule p 2 (flat_degree_bound r) combinatorial_data_structure.constraint_vector := by
  obtain ⟨δ, hB, hA, δ₁, δ₂⟩ := hh
  obtain ⟨d_a_param, height_bound_product_height_bound_estimates⟩ := homogeneous_bounded_eval f hg hB δ₁ δ₂
  obtain ⟨-, homog_bounded_eval_witness⟩ := homogeneous_bounded_eval f hg hA δ₁ δ₂
  obtain ⟨u, Z, cone_correction, h_cone_bound_2, hU, h_bound_91, cone_correction_bound_result, morphism_evaluation_at_points, hW⟩ := main_existence_flat_symbol_identities f hs hp hg
  obtain ⟨hom, -, -, e₀, step⟩ := degree_constraints f
  obtain ⟨-, h_coeff_zero_mem, dl₁⟩ := symbol_coeff_zero_membership (p := p) f
  obtain ⟨e, hfe⟩ := Nat.exists_eq_add_one_of_ne_zero e₀
  obtain ⟨hρ, hlead⟩ := symbol_factorization (p := p) f hfe
  have pp : (p : ℝ) * (1 / p) = 1 := mul_one_div_cancel (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  have hl : (symbol p 2 f.fst_3).coeff 0 ∈ scaled_filtration_submodule p (masked_perturbed_ratio_flat_main_constructions r) f.submodule_2 f.weight_tuple o 1 (1 : ℕ) fun v => o v 0 :=
    e_i_over_d_xk_in_valuation (g := f.submodule_2) 0
  have hl' : (symbol p 2 f.snd).coeff 0 ∈ scaled_filtration_submodule p (masked_perturbed_ratio_flat_main_constructions r) f.submodule_2 f.weight_tuple o 1 (1 : ℕ) fun v => o v 1 :=
    e_i_over_d_xk_in_valuation (g := f.submodule_2) 1
  have hL : (symbol p 2 f.top).coeff 0 ∈ scaled_filtration_submodule p (masked_perturbed_ratio_flat_main_constructions r) f.submodule_2 f.weight_tuple o 1 (u + 1) fun v => o v 2 :=
    scaled_filtration_monotone (e_i_over_d_xk_in_valuation (g := f.submodule_2) 2) le_rfl (by rw [cone_correction, Nat.cast_succ]) fun _ => le_rfl
  have hn : (symbol p 2 (f.var_inr 2)).coeff 0 ∈ scaled_filtration_submodule p (masked_perturbed_ratio_flat_main_constructions r) f.submodule_2 f.weight_tuple o 1 (f.masked_perturbed_ratio_flat_main_constructions 2) fun v => o v 5 :=
    e_i_over_d_xk_in_valuation (g := f.submodule_2) 5
  have hM : (symbol p 2 f.stdBasis_x * symbol p 2 f.snd).coeff 0 ∈
      scaled_filtration_submodule p (masked_perturbed_ratio_flat_main_constructions r) f.submodule_2 f.weight_tuple o 2 (u + 1) fun v => o v 1 := by
    rw [witt_vector_mul_coeff_zero]
    exact scaled_filtration_monotone (scaled_filtration_mul hU hl') (by norm_num) (by norm_num) fun _ => (zero_add _).ge
  have hN := filtration_mul_flat_witt_coefficient_bounds (step_mem_chain (e_root_pow_eq hn (e + 1))) (filtration_element_power (step_mem_chain hL) e)
  rw [← witt_vector_pow_coeff_zero_witt_filtration_predicates (symbol p 2 (f.var_inr 2))] at hN
  have e₁ : (0 : ℝ) ≤ e := Nat.cast_nonneg _
  have k₁ : (0 : ℝ) ≤ f.k := Nat.cast_nonneg _
  rw [hfe] at hom step h_cone_bound_2 he
  have chain_backward_step_eq_level_set : (f.k : ℝ) + 3 * (e + 1) + 3 ≤ flat_degree_bound r := by exact_mod_cast step
  have h_height_eq_2 : (f.height_bound_flat_polynomial_setup : ℝ) = 2 * u + (e + 1) * f.masked_perturbed_ratio_flat_main_constructions 2 + e * (u + 1) := by exact_mod_cast h_cone_bound_2
  have order : ∀ v, f.weight_sum_flat_polynomial_setup (o v) = (e + 1) * o v 5 + e * o v 2 := fun v => by
    rw [combinatorial_data_structure.weight_sum_flat_polynomial_setup, hfe, Nat.cast_succ, add_sub_cancel_right]
  have change_of_variables_partition : ∀ v, G v ≤ o v 0 + o v 1 := fun v => by
    cases hf : f.shift
    · linarith only [(hg v).least.2.2 hf, (hg v).modified_energy_functional.1, (hg v).nonneg 3]
    · linarith only [(hg v).least.1, (hg v).modified_energy_functional.2.2.2 hf]
  have t₀ := height_bound_product_height_bound_estimates _ (filtration_monotone_flat_witt_coefficient_bounds (filtration_mul_flat_witt_coefficient_bounds hN morphism_evaluation_at_points) (by push_cast; linarith only [chain_backward_step_eq_level_set, e₁, k₁])
    (by push_cast; linarith only [h_height_eq_2]) fun v => by push_cast; linarith only [order v])
  have hY : (symbol p 2 (f.var_inr 0)).coeff 0 ∈ scaled_filtration_submodule p (masked_perturbed_ratio_flat_main_constructions r) f.submodule_2 f.weight_tuple o 1 (f.masked_perturbed_ratio_flat_main_constructions 0) fun v => o v 3 :=
    e_i_over_d_xk_in_valuation (g := f.submodule_2) 3
  have hE : (symbol p 2 (f.var_inr 1)).coeff 0 ∈ scaled_filtration_submodule p (masked_perturbed_ratio_flat_main_constructions r) f.submodule_2 f.weight_tuple o 1 (f.masked_perturbed_ratio_flat_main_constructions 1) fun v => o v 4 :=
    e_i_over_d_xk_in_valuation (g := f.submodule_2) 4
  have second : ∀ i, (symbol p 2 (f.var_inr i)).coeff 1 ∈
      filtration_submodule_flat_witt_coefficient_bounds p (masked_perturbed_ratio_flat_main_constructions r) f.submodule_2 f.weight_tuple o 1 (f.masked_perturbed_ratio_flat_main_constructions i) fun _ => 0 := fun i =>
    (in_A (p := p) (w := masked_perturbed_ratio_flat_main_constructions r) (g := f.submodule_2) (m := f.weight_tuple) (o := o) (.inr (f, i))).2
  have hom' : ((e : ℝ) + 1) * f.masked_perturbed_ratio_flat_main_constructions 2 = f.k * f.masked_perturbed_ratio_flat_main_constructions 0 + (e + 1) * f.masked_perturbed_ratio_flat_main_constructions 1 := by exact_mod_cast hom
  have rel : ∀ v, ((e : ℝ) + 1) * (o v 5 + o v 2) = f.k * o v 3 + (e + 1) * (o v 4 + o v 1) := fun v => by
    have := (hg v).rel
    rwa [hfe, Nat.cast_succ] at this
  have t₁ := height_bound_product_height_bound_estimates _ (filtration_monotone_flat_witt_coefficient_bounds (key_valuation_estimate f hs hp e f.k hn (second 2) hY (second 0) hE (second 1) hL hM hom' rel hg)
    (by linarith only [chain_backward_step_eq_level_set]) (by linarith only [h_height_eq_2]) fun v => by linarith only [order v])
  have t₂ := homog_bounded_eval_witness _ (filtration_monotone_flat_witt_coefficient_bounds (filtration_mul_flat_witt_coefficient_bounds (filtration_mul_flat_witt_coefficient_bounds (filtration_element_power (step_mem_chain hU) 2) hN) (filtration_mul_flat_witt_coefficient_bounds (step_mem_chain hl) (step_mem_chain hl')))
    (by push_cast; linarith only [chain_backward_step_eq_level_set, e₁, k₁]) (by push_cast; linarith only [h_height_eq_2])
    fun v => by push_cast; linarith only [order v, change_of_variables_partition v])
  have s₀ := constant_coeff_pow_in_ideal (p := p) (k := flat_degree_bound r) (by omega) combinatorial_data_structure.constraint_vector f
    (weighted_sublevel_set_monotone (by rw [pp]; linarith only [chain_backward_step_eq_level_set, e₁, k₁]) (mul_mem_valuation_set_graded_ideal_witt_constructions_2 d_a_param
      (add_mem (mul_mem_valuation_set_graded_ideal_witt_constructions_2 (pow_mem_valuation_set_graded_ideal_witt_constructions_2 h_bound_91 p) dl₁) (mul_mem_valuation_set_graded_ideal_witt_constructions_2 (pow_mem_valuation_set_graded_ideal_witt_constructions_2 h_coeff_zero_mem p) cone_correction_bound_result))))
  have s₁ := linear_coeff_in_ideal (p := p) (k := flat_degree_bound r) (by omega) combinatorial_data_structure.constraint_vector f
    (weighted_sublevel_set_monotone (by rw [mul_add, pp]; linarith only [chain_backward_step_eq_level_set, e₁, k₁]) (mul_mem_valuation_set_graded_ideal_witt_constructions_2 d_a_param (pow_mem_valuation_set_graded_ideal_witt_constructions_2 (mul_mem_valuation_set_graded_ideal_witt_constructions_2 h_bound_91 h_coeff_zero_mem) p)))
  rw [← witt_mul_coeff_one_char_p hs hp] at s₀
  rw [← witt_vector_mul_coeff_zero] at s₁
  have key := log_derivatives hs hp (symbol p 2 (f.var_inr 2) ^ (e + 1))
    (symbol p 2 (f.var_inr 0) ^ f.k * symbol p 2 (f.var_inr 1) ^ (e + 1)) (symbol p 2 f.top)
    (symbol p 2 f.stdBasis_x * symbol p 2 f.snd) e
  have unit : ((e + 1 : ℕ) : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) ≠ 0 := fun h =>
    absurd (Nat.le_of_dvd e.succ_pos ((CharP.cast_eq_zero_iff (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) p _).1 h)) he.not_ge
  have sum := Submodule.add_mem_sup (add_mem (nsmul_mem (add_mem t₀ t₂) (e + 1)) t₁) (sub_mem (nsmul_mem s₀ (e + 1)) s₁)
  rw [nsmul_eq_mul, nsmul_eq_mul] at sum
  rw [← hρ] at key
  rw [← Submodule.smul_mem_iff _ unit, Algebra.smul_def, map_natCast, hlead, witt_bilinear_form, eval_polynomial_family _ _ _ _ key hW]
  exact sum

end bounded_height_framework.Flat.paired_orthogonality.flat_symbol_identities
