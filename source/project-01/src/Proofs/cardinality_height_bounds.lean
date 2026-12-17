import Proofs.integral_dual_basis_embedding
import Proofs.galois_degree_bounds
import Proofs.modular_form_vanishing_height
import Proofs.bounded_height_quadratic_forms
import Proofs.trace_annihilator_decomposition
import Proofs.integral_lattice_valuation

namespace matrix_quadratic_forms_2

open ring_automorphism_lifting.K vanishing_ideal_cone_geometry Height Module

def effective_bound_formula (g k N d : ℕ) : ℕ := 2 * d * (N ^ (2 * g)) ^ d + tower_exponent_bound_matrix_quadratic_forms g (2 * k * (d * N ^ 2)) + g

def secondary_bound_formula (e : ℕ → ℕ) (N d n : ℕ) : ℕ := (effective_bound_composition e n (polynomial_n_r_bound n * d + 1) + n * n) * (d * N ^ 2)

def tertiary_bound_formula (g d n c s : ℕ) : ℕ := d * ((polynomial_n_r_bound n * d + 1) * (c + (g + 1) * (3 * d * degree_bound_formula_matrix_quadratic_forms_2 d)) +
  polynomial_n_r_bound n * ((4 ^ g + 1) * d + d * degree_bound_formula_matrix_quadratic_forms_2 d + 1) + s) + ((4 ^ g + 1) * d + d * degree_bound_formula_matrix_quadratic_forms_2 d)

variable {e : ℕ → ℕ} {C : ℕ → ℕ → ℕ} {g k N c r d n : ℕ}

theorem shimura_data_matrix_quadratic_forms.vanishing_on_fixed_points.injection_card_bound (gauss_norm : elimination_height_bounds.determinant_height_bound_statement e C) (modified_energy_functional : height_inequality_property_matrix_quadratic_forms g N c) (N₀ : N ≠ 0) (hN : 8 ∣ N)
    {X : shimura_data_matrix_quadratic_forms g k ⊤} (sep : X.vanishing_on_fixed_points r) (r₀ : r ≠ 0) (hd : d = factorial_bound_gkn g k N)
    (hn : n = effective_bound_formula g k N d) (hr : (secondary_bound_formula e N d n).factorial ∣ r) : X.greedy_fix.encard ≤ ((2 * 3 ^ tertiary_bound_formula g d n c
      (∑ m ∈ Finset.range (effective_bound_composition e n (polynomial_n_r_bound n * d + 1)), C m 1) + 1) ^ n * (k * N * k) ^ (2 * g) : ℕ) := by
  classical
  have even : Even N := even_iff_two_dvd.2 ((by norm_num : 2 ∣ 8).trans hN)
  obtain ⟨L, _, _, _, i, deg, ⟨D⟩⟩ := X.finite_spanning_set_for N₀ even
  rw [← hd] at deg
  have d₀ : 0 < finrank ℚ L := finrank_pos
  obtain ⟨δ, ω, frame⟩ := exists_pair_satisfying_property L
  have hF : degree_bound_formula_matrix_quadratic_forms_2 (finrank ℚ L) ≤ degree_bound_formula_matrix_quadratic_forms_2 d := by
    unfold degree_bound_formula_matrix_quadratic_forms_2
    gcongr
  choose a ha using fun m : X.greedy_fix => QuotientAddGroup.mk_surjective m.1
  choose p hp using D.value
  have point (b) (hb) : residue_pair_def i (p b hb) (evaluation_2 N X.Ω ((N : ℝ) • replace_form b)) :=
    (hp b hb 1).imp fun _ h => ⟨h.1, (funext (D.eval_poly_one · (replace_form b))).symm.trans h.2⟩
  have ne (b : pair_of_rational_vectors (Fin g)) (hb : (b : pair_of_rational_vectors (Fin g) ⧸ X.lattice) ∈ X.greedy_fix) (s) : ∃ l, D.form s l (replace_form b) ≠ 0 := by
    obtain ⟨κ, -, h⟩ := point b hb
    obtain ⟨κ', infinite_place_coefficient_data, h'⟩ := hp b hb s
    obtain ⟨l, hl⟩ := Function.ne_iff.1 (nonvanishing_of_nonzero_coefficients X.symm_implies even N₀ ((N : ℝ) • replace_form b))
    exact ⟨l, (congrFun h' l).trans_ne (mul_ne_zero infinite_place_coefficient_data fun z => hl (by simpa [h] using .inr (by simpa using z)))⟩
  have zero : ((0 : pair_of_rational_vectors (Fin g)) : pair_of_rational_vectors (Fin g) ⧸ X.lattice) ∈ X.greedy_fix := fun σ => map_zero _
  have hy : residue_pair_def i (p 0 zero) (evaluate_quadratic_form N X.Ω) := by
    convert point 0 zero using 1
    funext b
    rw [theta_shift_identity_matrix_quadratic_forms_2 X.symm_implies, show replace_form (0 : pair_of_rational_vectors (Fin g)) = 0 by ext <;> simp [replace_form]]
    simp [sqrt_eight_lambda_eta, evaluate_quadratic_form, sym, approximation_hypotheses_valuation_definitions.ex_zero]
  choose J left_kernel_of_one_minus_eps using ne 0 zero
  have hE := D.product_form_annihilator 1 J
  simp only [one_mul] at hE
  have E₀ : (fun x => ∏ s, D.form s (J s) x) ≠ 0 := fun z => Finset.prod_ne_zero_iff.2 (fun s _ => left_kernel_of_one_minus_eps s) (congrFun z _)
  have hS (x) (hx : ∏ s, D.form s (J s) x ≠ 0) : x ∈ {x | ∀ s, ∃ b, D.form s b x ≠ 0} := fun s =>
    ⟨_, Finset.prod_ne_zero_iff.1 hx s (Finset.mem_univ s)⟩
  have theta := D.trace_annihilator δ
  have mem (m : X.greedy_fix) : (a m : pair_of_rational_vectors (Fin g) ⧸ X.lattice) ∈ X.greedy_fix := ha m ▸ m.2
  have card : Fintype.card ((Fin (finrank ℚ L) ⊕ Fin (finrank ℚ L)) × ((L ≃ₐ[ℚ] L) → extended_index_type_sieve_bilinear_intersection_axioms (Fin g) N)) ≤ n := by
    rw [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, Fintype.card_fun, card_eq_ncard_of_weighted_sum, Fintype.card_eq_nat_card,
      IsGalois.card_aut_eq_finrank, hn, effective_bound_formula, add_assoc]
    exact (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by positivity) deg)).trans le_self_add
  set h := logHeight (p 0 zero) / finrank ℚ L with hh
  have h₀ : 0 ≤ h := div_nonneg (logHeight_nonneg _) (Nat.cast_nonneg _)
  have low (b) (hb) : logHeight (trace_product_def δ (p b hb)) ≤ d * h + ((4 ^ g + 1) * d + d * degree_bound_formula_matrix_quadratic_forms_2 d : ℕ) := by
    have h₁ := frame.log_height_bound_general_elements (p b hb)
    have h₂ := log_height_bound_rational_point X.symm_implies N₀ hN (by
      obtain ⟨m, m₀, hm⟩ := integral_lattice_valuation.norm_le_one_clears_denominator b
      obtain ⟨l, hl⟩ := integral_lattice_valuation.integral_iff_image_in_lattice.1 hm
      exact_mod_cast approximation_hypotheses_valuation_definitions.is_rat_int_smul (a := replace_form b) ⟨m, l, m₀, .trans (by ext <;> simp [replace_form]) hl⟩ N) (point b hb) hy
    have h₃ : logHeight (p 0 zero) ≤ d * h := by
      rw [← div_mul_cancel₀ (logHeight (p 0 zero)) (Nat.cast_ne_zero.2 d₀.ne'), mul_comm]
      gcongr
    have h₄ := Nat.cast_le (α := ℝ).2 (add_le_add (Nat.mul_le_mul_left (4 ^ g + 1) deg) (Nat.mul_le_mul deg hF))
    rw [Nat.cast_add] at h₄
    linarith
  have key := schmidt_bundled_subspace_theorem gauss_norm (n := n) (r := polynomial_n_r_bound n * d + 1) (p := fun (x : {x | ∀ s, ∃ b, D.form s b x ≠ 0}) l =>
      D.trace δ l x) (fun x => wronskian_like_matrix (D.trace δ) x) (shimura_data_matrix_quadratic_forms.injective_map_on_support theta hE E₀ hS)
    (fun j Q hQ z x => homogeneous_poly_euler_derivative_vanishes (fun l => (theta l).1) hQ
      (shimura_data_matrix_quadratic_forms.vanishing_on_nonzero_set theta hE E₀ hQ fun x hx => z ⟨x, hS x hx⟩) x)
    (fun x => D.trace_nonvanishing frame N₀ even x.2)
    (fun f => (shimura_data_matrix_quadratic_forms.existence_nonzero_homogeneous_vanishing theta (by positivity) f).imp fun _ q => ⟨q.1, q.2.1, fun x => q.2.2 x⟩) card
    (by
      rw [hn, effective_bound_formula]
      refine le_trans ?_ (le_add_self.trans le_self_add)
      unfold tower_exponent_bound_matrix_quadratic_forms
      gcongr) (hn ▸ le_add_self)
    (t := fun b : {b : pair_of_rational_vectors (Fin g) // (b : pair_of_rational_vectors (Fin g) ⧸ X.lattice) ∈ X.greedy_fix} => ⟨replace_form b, ne b b.2⟩)
    (fun b => D.trace_annihilator_evaluation δ (hp b b.2))
    (fun j hj Q hQ z x => sep.eval_zero_iff_homogeneous r₀ theta hQ (by positivity)
      (Nat.mul_le_mul hj (Nat.mul_le_mul_right _ deg)) hr (fun b hb => z ⟨b, hb⟩) x)
    (η := h - (c + (g + 1) * (3 * d * degree_bound_formula_matrix_quadratic_forms_2 d) : ℕ)) (by positivity) (fun b => low b b.2) fun b π hπ => by
      refine le_trans ?_ (D.log_height_lower_bound_from_trace frame N₀ even modified_energy_functional hy (hp b b.2) hπ)
      gcongr
      rw [Fintype.card_sum, Fintype.card_fin]
      omega
  refine (bounded_cardinality_via_rational_heights (X.torsion_bound_abelian_variety (mul_ne_zero X.ne_zero N₀))
    (x := fun m => trace_product_def δ (p _ (mem m))) (fun m z => ?_) (fun m => (low _ (mem m)).trans ?_)
    fun m m' z hz => ?_).trans (Nat.cast_le.2 (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (Nat.succ_pos _) card)))
  · obtain ⟨κ, -, hκ⟩ := D.trace_annihilator_evaluation δ (hp _ (mem m))
    obtain ⟨I, hI⟩ := Function.ne_iff.1 (D.trace_nonvanishing frame N₀ even (ne _ (mem m)))
    exact hI (Matrix.det_eq_zero_of_column_eq_zero none fun t => (congrFun hκ (I t)).trans
      (show _ = (0 : ℂ) by simp [z]))
  · rw [tertiary_bound_formula, Nat.cast_add (d * _), Nat.cast_mul d]
    gcongr
    push_cast at key ⊢
    linarith
  · obtain ⟨κ, -, hκ⟩ := D.trace_annihilator_evaluation δ (hp _ (mem m))
    obtain ⟨κ', infinite_place_coefficient_data, hκ'⟩ := D.trace_annihilator_evaluation δ (hp _ (mem m'))
    obtain ⟨z', hz'⟩ := D.cone_evaluation_proportionality frame (ne _ (mem m)) (z := κ * z / κ') (a' := replace_form (a m')) (by
      rw [hκ, hκ', hz]
      funext v
      simp only [Pi.smul_apply, Function.comp_apply, smul_eq_mul, map_mul, eq_ratCast]
      field_simp)
    obtain ⟨l, hl⟩ := proportional_implies_lattice_shift X.symm_implies N₀ even hz'
    rw [← ha, ← ha, ← QuotientAddGroup.mk_sub, ← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff, mul_smul]
    refine X.exponent _ (integral_lattice_valuation.integral_iff_image_in_lattice.2 ⟨l, ?_⟩)
    rw [← sub_eq_iff_eq_add'.2 hl]
    ext <;> simp [replace_form, mul_sub]

private theorem uniform_bound_exists_multivariable_power_series_bounds (f : ℕ × ℕ → ℕ) :
    ∃ m : ℕ → ℕ, (Computable f → Computable m) ∧ ∀ t g k, g + k ≤ t → f (g, k) ≤ m t :=
  ⟨fun t => ((List.range (t + 1)).map fun g => ((List.range (t + 1)).map fun k => f (g, k)).sum).sum,
    fun hf => number_field_discriminant_height_bounds.prime_ideal_containment_set.computable_nat_list_sum (number_field_discriminant_height_bounds.prime_ideal_containment_set.map (by fun_prop) (number_field_discriminant_height_bounds.prime_ideal_containment_set.computable_nat_list_sum (number_field_discriminant_height_bounds.prime_ideal_containment_set.map (by fun_prop)
      (hf.comp ((Computable.snd.comp .fst).pair .snd))))), fun t g k h =>
    (le_sum_range_map_matrix_quadratic_forms_2 (fun k => f (g, k)) (by omega)).trans (le_sum_range_map_matrix_quadratic_forms_2
      (fun g => ((List.range (t + 1)).map fun k => f (g, k)).sum) (by omega))⟩

attribute [local irreducible] Computable in
theorem computable_height_bound_implies_fixed_point_bound (modified_energy_functional : witt_vector_bound) : computable_fixed_point_bound := by
  intro e C gauss_norm
  obtain ⟨c, hc, modified_energy_functional⟩ := modified_energy_functional
  obtain ⟨N, hN, denominator_bound_bound_expression_positivity⟩ : ∃ N : ℕ × ℕ → ℕ, Computable N ∧ ∀ x, N x = 2 * def_factorial_power_bound x.1 :=
    ⟨_, by unfold def_factorial_power_bound; fun_prop, fun _ => rfl⟩
  obtain ⟨d, hd, finset_product_norm_ratio⟩ : ∃ d : ℕ × ℕ → ℕ, Computable d ∧ ∀ x, d x = factorial_bound_gkn x.1 x.2 (N x) :=
    ⟨_, by unfold factorial_bound_gkn; fun_prop, fun _ => rfl⟩
  obtain ⟨n, hn, en⟩ : ∃ n : ℕ × ℕ → ℕ, Computable n ∧ ∀ x, n x = effective_bound_formula x.1 x.2 (N x) (d x) :=
    ⟨_, by unfold effective_bound_formula tower_exponent_bound_matrix_quadratic_forms; fun_prop, fun _ => rfl⟩
  obtain ⟨r, hr, le⟩ := uniform_bound_exists_multivariable_power_series_bounds fun x => secondary_bound_formula e (N x) (d x) (n x)
  obtain ⟨B, hB, le'⟩ := uniform_bound_exists_multivariable_power_series_bounds fun x => (2 * 3 ^ tertiary_bound_formula x.1 (d x) (n x) (c x.1 (N x))
    (∑ m ∈ Finset.range (effective_bound_composition e (n x) (polynomial_n_r_bound (n x) * d x + 1)), C m 1) + 1) ^ n x * (x.2 * N x * x.2) ^ (2 * x.1)
  refine ⟨fun t => 2 * (r t).factorial, B, fun he hC => ?_, fun t => ⟨by positivity, even_two_mul _,
    fun g k X ht sep => ?_⟩⟩
  · obtain ⟨s, hs, e_operator_linear_combination⟩ : ∃ s : ℕ × ℕ → ℕ, Computable s ∧ ∀ x, s x = polynomial_n_r_bound (n x) :=
      ⟨_, by unfold polynomial_n_r_bound; fun_prop, fun _ => rfl⟩
    obtain ⟨b, hb, b_prime_decomposition⟩ : ∃ b : ℕ × ℕ → ℕ, Computable b ∧ ∀ x, b x = effective_bound_composition e (n x) (s x * d x + 1) :=
      ⟨_, (schmidt_evertse_ferretti_toolkit.bound_computable he).comp (by fun_prop), fun _ => rfl⟩
    obtain ⟨u, hu, exists_derivative_operator⟩ : ∃ u : ℕ × ℕ → ℕ, Computable u ∧ ∀ x, u x = ∑ m ∈ Finset.range (b x), C m 1 :=
      ⟨fun x => ((List.range (b x)).map fun m => C m 1).sum,
        number_field_discriminant_height_bounds.prime_ideal_containment_set.computable_nat_list_sum (number_field_discriminant_height_bounds.prime_ideal_containment_set.map (number_field_discriminant_height_bounds.prime_ideal_containment_set.computable_list_range_computable_function_closure_5 hb) (hC.comp .snd (.const 1))), fun _ => rfl⟩
    obtain ⟨w, hw, embed_torsion⟩ : ∃ w : ℕ × ℕ → ℕ, Computable w ∧ ∀ x, w x = c x.1 (N x) := ⟨_, hc.comp .fst hN, fun _ => rfl⟩
    have := hr (by simp only [secondary_bound_formula, ← e_operator_linear_combination, ← b_prime_decomposition]; fun_prop)
    exact ⟨by fun_prop, hB (by simp only [tertiary_bound_formula, degree_bound_formula_matrix_quadratic_forms_2, ← e_operator_linear_combination, ← b_prime_decomposition, ← exists_derivative_operator, ← embed_torsion]; fun_prop)⟩
  · have z_sub_x_ne_zero : 8 ∣ N (g, k) := denominator_bound_bound_expression_positivity _ ▸ Dvd.dvd.mul_left (Dvd.dvd.mul_right (pow_dvd_pow 2 (show 3 ≤ g + 4 by omega)) _) 2
    exact (sep.injection_card_bound gauss_norm (modified_energy_functional g _ (denominator_bound_bound_expression_positivity (g, k)).ge ((by norm_num : 4 ∣ 8).trans z_sub_x_ne_zero))
      (by rw [denominator_bound_bound_expression_positivity, def_factorial_power_bound]; positivity) z_sub_x_ne_zero (by positivity) (finset_product_norm_ratio (g, k)) (en (g, k))
      ((Nat.factorial_dvd_factorial (le t g k ht)).mul_left 2)).trans (Nat.cast_le.2 (le' t g k ht))

end matrix_quadratic_forms_2
