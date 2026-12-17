import Proofs.integer_norm_bounds_2
import Proofs.weighted_valuation_heights
import Proofs.gaussian_sum_zmod_lift
import Proofs.polynomial_growth
import Proofs.cayley_transform_bound
set_option autoImplicit false
noncomputable section
section
namespace theta_series_lie_algebra.lie_algebra_height_and_submodule.I
open Matrix Complex theta_series_lie_algebra.height_bounds_and_theta_series_approximation
open bilinear_form_shift_operator (alternating_bilinear_form_siegel_parabolic_covering evaluate_over_D apply_group_element_at_index structure_morphism_data section_retraction_structure four_theta_identity_degree_g unit_factor_two)
variable {ι κ κ' : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [Fintype κ'] {E : Matrix ι ι ℤ} {J : Matrix ι ι ℝ}
  {θ : (ι → ℝ) → ℂ}
theorem property_iterated (tr : height_function_statement) (witt_trunc_lift : reduced_theta_data) : ∃ e : ℕ, e ≤ 6 ∧ ∀ {E : Matrix ι ι ℤ} {J θ g H c₀}, section_retraction_structure E J θ → four_theta_identity_degree_g g E θ → nonvanishing_on_set_homogeneous_polynomial_nonvanishing θ → 0 < H →
    definable_x E θ (4 * H) 0 c₀ ≠ 0 → ∀ (P Q : ι → ℝ) (n : ℕ), 0 < n → ∀ (Γ : Type) [LinearOrderedCommGroupWithZero Γ]
      (ν : ℂ →*₀ Γ) t, rule_entry ν t → ∀ C w, C = t ^ 2 ^ Fintype.card ι * trace_JAJA ν ![1, 1 / 2] ^ g * trace_JAJA ν (scaling_factor_existence (definable_x E θ (4 * H) 0)) →
      w = wt ν E θ (definable_x E θ (4 * H) 0 c₀) →
      (w (4 * H) (P + Q) * w (4 * H) (P - Q) ≤ C ^ e * (w (4 * H) P * w (4 * H) Q) ^ 2 ∧
        (w (4 * H) P * w (4 * H) Q) ^ 2 ≤ C ^ e * (w (4 * H) (P + Q) * w (4 * H) (P - Q))) ∧
      w (4 * H) P ^ n ^ 2 ≤ C ^ (e * (n ^ 2 + 1)) * w (4 * H) (n • P) ∧ w (4 * H * n) P ≤ C ^ e * w (4 * H) P := by
  obtain ⟨e, β, h⟩ := tr
  refine ⟨e, β, fun {E J θ g H c₀} T q nz H0 h0 P Q n n0 Γ _ ν t p C w hC hw => ?_⟩
  have v : ∀ m : Fin 2 → ℤ, (of fun i => ![P i, Q i]) *ᵥ evaluate_over_D m = (m 0 : ℝ) • P + (m 1 : ℝ) • Q := fun m =>
    funext fun i => by simp [mulVec, dotProduct, evaluate_over_D, mul_comm]
  have s := witt_trunc_lift ι E J θ g H n 2 (of fun i => ![P i, Q i]) 0 c₀ T q nz H0 n0 h0 Γ ν t p
  obtain ⟨φ, ψ, s1, s2, cancellation_mod_three, existence_bound_nat_param⟩ : ∃ φ ψ, bounded_by_s_class (n • AddMonoidHom.inl (ι → ℤ) (Fin 2 → ℤ)) (2 * H)
      (t ^ 2 ^ Fintype.card ι * trace_JAJA ν ![1, 1 / 2] ^ g) (trace_JAJA ν (scaling_factor_existence (definable_x E θ (4 * H) 0))) φ ψ ∧ (∀ a, ψ a ≠ 0) ∧
      (∀ m, ψ (0, m) = w (4 * H) ((m 0 : ℝ) • P + (m 1 : ℝ) • Q)) ∧
      ∀ a, ν ((definable_x E θ (4 * H) 0 c₀)⁻¹ * structure_morphism_data E (apply_group_element_at_index (4 * H * n) a) θ P) = φ (a, ![1, 0]) :=
    ⟨_, _, s.1, s.2, fun m => hw ▸ congrArg (trace_JAJA ν) (funext fun c => by
      rw [Prod.mk_add_mk, zero_add, add_zero, U_linearity, v, zero_mulVec, dotProduct_zero, exp_zero, mul_one,
        div_eq_inv_mul, show apply_group_element_at_index (4 * H * n) (fun i => ((n * c i : ℕ) : ℤ)) = apply_group_element_at_index (4 * H) fun i => ((c i : ℕ) : ℤ) from
          funext fun i => by
            have : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 n0.ne'
            simp only [apply_group_element_at_index]
            push_cast
            rw [mul_comm (n : ℝ), mul_div_mul_right _ _ this]]
      rfl), fun a => by simp only [U_linearity, v]; simp [div_eq_inv_mul]⟩
  obtain ⟨t1, t2, sum_bounded_by_next_growth, -⟩ := h _ _ _ _ _ _ _ _ _ s1 s2
  rw [← hC] at t1 t2 sum_bounded_by_next_growth
  refine ⟨by simpa [cancellation_mod_three, sub_eq_add_neg] using t1 (0, ![1, 0]) (0, ![0, 1]),
    by simpa [cancellation_mod_three, Nat.cast_smul_eq_nsmul] using (sum_bounded_by_next_growth (0, ![1, 0]) n).1, (congrFun₂ hw _ _).trans_le
      (bounded_by_G_intro fun c => (existence_bound_nat_param _).trans_le ?_)⟩
  have a := s1.le (fun i => ((c i : ℕ) : ℤ), ![1, 0]) 0
  have b := t2 (0, ![1, 0]) (fun i => ((c i : ℕ) : ℤ), 0) n n0 ⟨_, rfl⟩
  rw [map_zero, add_zero] at a
  rw [Prod.mk_add_mk, zero_add, add_zero, cancellation_mod_three] at b
  simpa using a.trans b
theorem main_composite_theorem_weighted_valuation_and_theta_function : quotient_ker_one_minus_sigma_mod_range → main_conjugation_result → height_function_statement → reduced_theta_data → hypothesis_bundle_lie_algebra_height_and_submodule → submodule_growth_bound_height_bounds_and_theta_series_approximation := by
  rintro h0 h1 tr witt_trunc_lift nz ι _ _ _ ⟨H, rfl⟩ M0 R₀ hB₀ β β'
  obtain ⟨e, h_beta_le_iterate, lc⟩ := property_iterated (ι := ι) tr witt_trunc_lift
  replace h_beta_le_iterate : e ≤ R₀ := h_beta_le_iterate.trans (le_trans (by norm_num) hB₀)
  have beta_plus_one_le_iter : e * (Fintype.card ι + Fintype.card (ι → Fin (4 * H)) + 2 ^ Fintype.card ι) ≤ approximation_growth_bounds.E 1 R₀ := (approximation_growth_bounds.approximate_function (k := 0) hB₀ (by repeat' first | (apply approximation_growth_bounds.Le.mu_applied_to_base; with_reducible assumption) | (apply approximation_growth_bounds.Le.le_transitive_in_level; with_reducible assumption; decide) | (apply approximation_growth_bounds.Le.self_2; decide) | (with_reducible first | apply approximation_growth_bounds.Le.add | apply approximation_growth_bounds.Le.mul | apply approximation_growth_bounds.Le.pow | apply approximation_growth_bounds.Le.le_factorial | apply approximation_growth_bounds.Le.le_fin_card | apply approximation_growth_bounds.Le.le_sum_card_x | apply approximation_growth_bounds.Le.le_prod_card | apply approximation_growth_bounds.Le.le_option_card | apply approximation_growth_bounds.Le.le_subtype_card | apply approximation_growth_bounds.Le.le_fun_card | apply approximation_growth_bounds.Le.apply_group_element_at_index)))
  refine ⟨e * (Fintype.card ι + Fintype.card (ι → Fin (4 * H)) + (2 ^ Fintype.card ι : ℕ)),
    by exact_mod_cast beta_plus_one_le_iter, fun E J θ g T q hg a0 => ?_⟩
  clear β β' h_beta_le_iterate beta_plus_one_le_iter hB₀
  replace nz := nz ι E J θ g T q
  obtain ⟨c₀, s0⟩ := Function.ne_iff.1 (nondegenerate_implies_nonzero_and_normalized a0).1
  replace lc := fun P Q n n0 Γ (_ : LinearOrderedCommGroupWithZero Γ) ν t p =>
    lc T q nz (by omega) s0 P Q n n0 Γ ν t p _ _ rfl rfl
  have : Nonempty (ι → Fin (4 * H)) := ⟨c₀⟩
  have p0 : 0 ≤ minimal_height_height_bounds_and_theta_series_approximation (definable_x E θ (4 * H) 0) := a0.elim fun t h => ((h0.1 _ _).1 t h).2.trans_eq ((h0.1 _ _).1 t h).1.symm
  obtain ⟨r1, r2⟩ := transform_preserves_nonvanishing_and_bounds_height h1 a0 p0
  obtain ⟨minimum_exponential_sum_implies_zero_derivative, fin24_to_fin4_integer_table⟩ := specific_sequence_norm_bound h1 a0
  obtain ⟨etale_lifting_2, invariant_poly_extension⟩ := (h1.2.1 _ _ minimum_exponential_sum_implies_zero_derivative).2 g
  obtain ⟨valuation_growth_bound, jacobian_wronskian_descent⟩ := h1.2.2 _ _ _ _ etale_lifting_2 r1
  have key : ∀ {α β : Type} [Fintype α] [Fintype β] [Nonempty β] {x : α → ℂ} {y : β → ℂ} {k : ℕ},
      (∀ (Γ : Type) [LinearOrderedCommGroupWithZero Γ] (ν : ℂ →*₀ Γ) t, rule_entry ν t → trace_JAJA ν x ≤ (t ^ 2 ^ Fintype.card ι *
        trace_JAJA ν ![1, 1 / 2] ^ g * trace_JAJA ν (scaling_factor_existence (definable_x E θ (4 * H) 0))) ^ k * trace_JAJA ν y) → polynomial_data_structure y → x ≠ 0 → polynomial_data_structure x ∧ minimal_height_height_bounds_and_theta_series_approximation x ≤ minimal_height_height_bounds_and_theta_series_approximation y + k *
          (Fintype.card ι + Fintype.card (ι → Fin (4 * H)) + (2 ^ Fintype.card ι : ℕ)) * (minimal_height_height_bounds_and_theta_series_approximation (definable_x E θ (4 * H) 0) + 1) :=
    fun {α β} _ _ _ x y k h hy x0 => by
      obtain ⟨bound_iterated, k_leq_R_bound⟩ := (h1.2.1 _ _ valuation_growth_bound).2 k
      obtain ⟨card_le_two_pow_T, block_matrix_assembly⟩ := h1.2.2 _ _ _ _ bound_iterated hy
      refine ((h1.1 _ _ x _ (2 ^ Fintype.card ι * k) fun Γ _ ν t p => ?_).2 card_le_two_pow_T x0).imp_right fun b => b.trans ?_
      · rw [sup_valuation_product, norm_pow_bound, sup_valuation_product, norm_pow_bound, pow_mul, ← mul_assoc, ← mul_pow, ← mul_assoc]
        exact h Γ ν t p
      · rw [block_matrix_assembly, k_leq_R_bound, jacobian_wronskian_descent, invariant_poly_extension, Nat.cast_mul, add_comm _ (minimal_height_height_bounds_and_theta_series_approximation y), add_assoc, mul_comm _ (k : ℝ), ← mul_add, mul_assoc]
        refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ k.cast_nonneg)
        have := (mul_le_of_le_one_right g.cast_nonneg fin24_to_fin4_integer_table).trans (Nat.cast_le.2 hg)
        have := mul_nonneg (add_nonneg (Fintype.card ι).cast_nonneg (2 ^ Fintype.card ι : ℕ).cast_nonneg) p0
        have := (Fintype.card (ι → Fin (4 * H))).cast_nonneg (α := ℝ)
        linarith
  have sc : ∀ {N P}, polynomial_data_structure ((definable_x E θ (4 * H) 0 c₀)⁻¹ • definable_x E θ N P) → polynomial_data_structure (definable_x E θ N P) := fun h =>
    smul_inv_smul₀ s0 (definable_x E θ _ _) ▸ ((h1.2.1 _ _ h).1 _ s0).1
  have sc' := fun {N P} (h : polynomial_data_structure (definable_x E θ N P)) => (h1.2.1 _ _ h).1 _ (inv_ne_zero s0)
  have ne := fun {N} h h2 P => smul_ne_zero (inv_ne_zero s0) (nonvanishing_even_exponential T nz (N := N) h h2 P)
  have square_cubic_bound := ne M0 (Dvd.dvd.mul_right (by norm_num) H)
  have twisted_coeval_term : ∀ P Q, (fun p : _ × _ => ((definable_x E θ (4 * H) 0 c₀)⁻¹ • definable_x E θ (4 * H) P) p.1 *
      ((definable_x E θ (4 * H) 0 c₀)⁻¹ • definable_x E θ (4 * H) Q) p.2) ≠ 0 := fun P Q => (Function.ne_iff.1 (square_cubic_bound P)).elim fun i hi =>
    (Function.ne_iff.1 (square_cubic_bound Q)).elim fun j hj => Function.ne_iff.2 ⟨(i, j), mul_ne_zero hi hj⟩
  have p_is_nonunit : ∀ {α : Type} {x : α → ℂ} (k : ℕ), x ≠ 0 → x ^ k ≠ 0 := fun k h =>
    Function.ne_iff.2 ((Function.ne_iff.1 h).imp fun i => pow_ne_zero k)
  have pr := fun P Q (a : polynomial_data_structure (definable_x E θ (4 * H) P)) (b : polynomial_data_structure (definable_x E θ (4 * H) Q)) => key (fun Γ _ ν t p => by
    rw [sup_valuation_product, norm_pow_bound, sup_valuation_product]
    exact (lc P Q 1 one_pos Γ _ ν t p).1.1) ((h1.2.1 _ _ (h1.2.2 _ _ _ _ (sc' a).1 (sc' b).1).1).2 2).1
      (twisted_coeval_term (P + Q) (P - Q))
  have pm := fun P Q a b => (tensor_product_norm_decomposition h0 (square_cubic_bound _) (square_cubic_bound _) (pr P Q a b).1).imp sc sc
  let G : AddSubgroup (ι → ℝ) :=
    { carrier := {P | polynomial_data_structure (definable_x E θ (4 * H) P)}
      zero_mem' := a0
      add_mem' := fun a b => (pm _ _ a b).1
      neg_mem' := fun {P} a => zero_sub P ▸ (pm _ _ a0 a).2 }
  refine ⟨{ G with smul_mem' := fun x P a => sc ((h0.1 _ _).2.1.2 ⟨square_cubic_bound _, fun i j => ?_⟩) }, fun _ => Iff.rfl,
    fun a => ((h1.1 _ _ _ _ 0 (le_of_factored_as_root_of_unity_times fun c => ?_)).2 a0 (nonvanishing_even_exponential T nz M0 (by omega) _)).1, fun P a => ⟨?_, fun Q b => ?_⟩⟩
  · have := G.zsmul_mem a x.num
    rw [← Int.cast_smul_eq_zsmul ℚ, ← Rat.den_mul_eq_num, mul_smul, Nat.cast_smul_eq_nsmul] at this
    refine .of_pow (pow_pos x.den_pos 2) ?_
    rw [div_pow]
    exact ((h0.1 _ _).2.1.1 (key (fun Γ _ ν t p => by
      rw [norm_pow_bound]
      exact (lc (x • P) 0 x.den x.den_pos Γ _ ν t p).2.1) (sc' this).1 (p_is_nonunit _ (square_cubic_bound _))).1).2 i j
  · obtain ⟨z, d, integer_matrix_one, k⟩ := gaussian_decomposition_root_of_unity T M0 ((fun i => ((c i : ℕ) : ℤ)) + (4 * H) • a)
    have r := bilinear_form_shift_operator.D.unit_circle_char_power_rule E M0 one_pos (fun i => ((c i : ℕ) : ℤ)) a
    rw [mul_one, identity_coeff_at_index] at r
    refine ⟨_ * z, 2 * (4 * H), d, by omega, (mul_pow _ _ _).trans (by rw [r, integer_matrix_one, mul_one]), ?_⟩
    rw [mul_assoc, ← k, scaling_additive_bilinear_form_shift_operator, scaling_N_times_N_is_identity M0, definable_x, structure_morphism_data, structure_morphism_data, add_comm (evaluate_over_D a)]
    simp [alternating_bilinear_form_siegel_parabolic_covering, theta_zero_x]
  · rintro _ triangular_action_conditions ⟨n, rfl⟩
    have := key (fun Γ _ ν t p => (lc P 0 n (pos_of_mul_pos_right triangular_action_conditions M0.le) Γ _ ν t p).2.2) (sc' a).1
      (ne triangular_action_conditions (Dvd.dvd.mul_right (by omega) n) P)
    exact ⟨sc this.1, (sc' (sc this.1)).2 ▸ (sc' a).2 ▸ this.2⟩
  · obtain ⟨c1, c2⟩ := pm P Q a b
    obtain ⟨d1, d2⟩ := h1.2.2 _ _ _ _ (sc' a).1 (sc' b).1
    obtain ⟨d3, D4_vec_mul_injective⟩ := h1.2.2 _ _ _ _ (sc' c1).1 (sc' c2).1
    have complex_sum_bounded_by := ((h1.2.1 _ _ d1).2 2).2
    have derivation_six_is_zero := (pr P Q a b).2
    have h_derivation_bound_2 := (key (fun Γ _ ν t p => by
      rw [sup_valuation_product, norm_pow_bound, sup_valuation_product]
      exact (lc P Q 1 one_pos Γ _ ν t p).1.2) d3 (p_is_nonunit 2 (twisted_coeval_term P Q))).2
    rw [complex_sum_bounded_by, d2, D4_vec_mul_injective, (sc' a).2, (sc' b).2, (sc' c1).2, (sc' c2).2, Nat.cast_ofNat] at derivation_six_is_zero h_derivation_bound_2
    exact abs_le.2 ⟨by linarith, by linarith⟩
end theta_series_lie_algebra.lie_algebra_height_and_submodule.I
end
section
namespace theta_series_lie_algebra.lie_algebra_height_and_submodule
open Matrix Complex NumberField theta_series_lie_algebra.height_bounds_and_theta_series_approximation
open bilinear_form_shift_operator (alternating_bilinear_form_siegel_parabolic_covering norm_sq_of_bounded_degree evaluate_over_D apply_group_element_at_index structure_morphism_data section_retraction_structure hermitian_complex_structure Std four_theta_identity_degree_g unit_factor_two IsRat map_int_to_rat map_to_real_x commutant_of_J choice_admissibility truncated_composition_in_kernel)
variable {ι : Type} [Fintype ι] [DecidableEq ι] {E : Matrix ι ι ℤ} {J : Matrix ι ι ℝ} {θ : (ι → ℝ) → ℂ}
theorem approximation_to_algebraic_relation_lie_algebra_height_and_submodule_3 (h1 : main_conjugation_result) (p1 : poly_q) (q_bracket_bound : bad_prime_condition) : approximation_to_algebraic_relation_lie_algebra_height_and_submodule_2 := by
  refine fun ι _ _ R₀ hB₀ β => ⟨12 * 2 ^ Fintype.card (Option ι) + 2, (approximation_growth_bounds.approximate_function (k := 0) hB₀ (by repeat' first | (apply approximation_growth_bounds.Le.mu_applied_to_base; with_reducible assumption) | (apply approximation_growth_bounds.Le.le_transitive_in_level; with_reducible assumption; decide) | (apply approximation_growth_bounds.Le.self_2; decide) | (with_reducible first | apply approximation_growth_bounds.Le.add | apply approximation_growth_bounds.Le.mul | apply approximation_growth_bounds.Le.pow | apply approximation_growth_bounds.Le.le_factorial | apply approximation_growth_bounds.Le.le_fin_card | apply approximation_growth_bounds.Le.le_sum_card_x | apply approximation_growth_bounds.Le.le_prod_card | apply approximation_growth_bounds.Le.le_option_card | apply approximation_growth_bounds.Le.le_subtype_card | apply approximation_growth_bounds.Le.le_fun_card | apply approximation_growth_bounds.Le.apply_group_element_at_index))), fun E J θ k _ η N' R w => ?_⟩
  clear β hB₀
  rw [show 4 * R + 3 = 2 * (2 * R + 1) + 1 by ring]
  intro y T triangular_action_conditions h_eta_ne_one hw G A lo num n
  obtain ⟨N, hN⟩ : ∃ N, N = 2 ^ n * N' := ⟨_, rfl⟩
  have n0 : 0 < N := hN ▸ by positivity
  have : NeZero (2 * N ^ 2) := ⟨by positivity⟩
  have sj : ∀ {P : (ι → ZMod (2 * N ^ 2)) → Prop}, (∀ x, P (basis_matrices N x)) → ∀ x, P x := fun h x => submodule_surjectivity n0 x ▸ h _
  have pair_set_bounded_dependence_structure : ∀ j : ℤ, j ∈ Finset.Icc (-(R * 2 ^ n : ℤ)) (R * 2 ^ n) ↔ |(j : ℝ) / 2 ^ n| ≤ R := fun j => by
    rw [Finset.mem_Icc, ← abs_le, abs_div, div_le_iff₀ (by positivity), abs_of_pos (a := (2 : ℝ) ^ n) (by positivity)]
    norm_cast
  replace A : ∀ j : Finset.Icc (-(R * 2 ^ n : ℤ)) (R * 2 ^ n), polynomial_data_structure (definable_x E θ N (((j : ℝ) / 2 ^ n) • w)) ∧
      minimal_height_height_bounds_and_theta_series_approximation (definable_x E θ N (((j : ℝ) / 2 ^ n) • w)) ≤ η := fun j => by
    have := A N n0 (hN ▸ dvd_mul_left _ _) (j / 2 ^ n) (by exact_mod_cast (pair_set_bounded_dependence_structure j).1 j.2)
    exact_mod_cast this
  choose t t0 ht using fun j => (nondegenerate_implies_nonzero_and_normalized (A j).1).2
  have f1 : ∀ a : ι → ℤ, apply_group_element_at_index N (2 ^ n • a) = apply_group_element_at_index N' a := fun a => hN ▸ composition_action_on_element (by positivity) N' a
  have f2 : ∀ a : ι → ℤ, apply_group_element_at_index N (N • a) = evaluate_over_D a := scaling_N_times_N_is_identity n0
  have twisted_coeval_term : ∀ x a p, ‖gaussian_sum_modulus E θ N (basis_matrices N (2 ^ n • a - x)) (basis_matrices N x) p‖ = ‖structure_morphism_data E (apply_group_element_at_index N' a) θ p‖ := fun x a p => by
    rw [gaussian_sum_compat_zmod T n0, gaussian_shift_composition, ← scaling_additive_bilinear_form_shift_operator, add_sub_cancel, f1, Pi.smul_apply, norm_smul, q_param_norm_formula, one_mul]
  let ψ : ℤ × (ι → ℤ) →+ ZMod (2 * N ^ 2) × (ι → ZMod (2 * N ^ 2)) :=
    .prodMap (2 ^ n • Int.castAddHom _) (N • N' • basis_matrices N)
  have hψ : ∀ i z, ψ (i, z) = (((2 ^ n * i : ℤ) : ZMod _), basis_matrices N (N • N' • z)) := fun i z =>
    Prod.ext (by simp [ψ]) (by rw [map_nsmul, map_nsmul]; rfl)
  clear_value ψ
  refine (schmidt_subspace_theorem_lie_algebra_height_and_submodule q_bracket_bound k ψ.range (1, 0) n (2 ^ Fintype.card (Option ι)) (2 * R + 1)
    (fun b : Finset.Icc (-(R * 2 ^ n : ℤ)) (R * 2 ^ n) × _ => ((b.1 : ℤ), b.2))
    (fun a b => t b.1 * gaussian_sum_modulus E θ N a b.2 (((b.1 : ℝ) / 2 ^ n) • w)) η (Real.exp (η - R / 2)) (fun i => basis_matrices N (2 ^ n • y i))
    ⟨(1, 0), by clear * - hψ; simp [hψ]⟩ ?_ (by linarith) (Real.exp_pos _) (fun ⟨j, x⟩ => ?_) (fun σ hσ => ?_) (fun a ξ ⟨j₀, x⟩ j h => ?_)
    ?_ ?_).imp fun ξ ⟨h_k_witness_3, H⟩ => ⟨h_k_witness_3, fun j hj a => ?_⟩
  rotate_right
  · have := H (⟨j, Finset.mem_Icc.2 (abs_le.1 hj)⟩, basis_matrices N (N • N' • a)) j ⟨(0, a), by clear * - hψ; simp [hψ]⟩
    simp only [gaussian_sum_compat_zmod T n0, f1, f2] at this
    simp only [gaussian_sum_factorization (evaluate_over_D _), mul_left_comm (ξ _), ← Finset.mul_sum] at this
    exact (mul_eq_zero.1 ((mul_eq_zero.1 this).resolve_left (t0 _))).resolve_left (ne_zero_graded_complex_eigenspace _)
  · refine le_trans (Nat.card_le_card_of_injective (fun x => ⟨fun o => o.elim x.1.1 x.1.2, funext fun o => by
      cases o
      exacts [congrArg Prod.fst x.2, congrFun (congrArg Prod.snd x.2) _]⟩) fun x y h => ?_)
      ((bilinear_form_shift_operator.identity_principle_on_solution_set_bilinear_form_shift_operator (Option ι)).2 N n0)
    have := congrFun (congrArg Subtype.val h)
    exact Subtype.ext (Prod.ext (this none) (funext fun i => this (some i)))
  · induction x using sj with | _ x => ?_
    have le := h1.1 _ _ (fun a => t j * gaussian_sum_modulus E θ N a (basis_matrices N x) (((j : ℝ) / 2 ^ n) • w)) _ 0
      (le_of_factored_as_root_of_unity_times (y := t j • definable_x E θ N (((j : ℝ) / 2 ^ n) • w)) (sj fun a => by
        obtain ⟨z, c, integer_matrix_one, e⟩ := gaussian_decomposition_root_of_unity T n0 (x + a)
        refine ⟨bilinear_form_shift_operator.exp_decay_factor (alternating_bilinear_form_siegel_parabolic_covering E (apply_group_element_at_index N a) (apply_group_element_at_index N x) / 2) * z, 2 * (N * N), c, by positivity, by
          rw [mul_pow, bilinear_form_shift_operator.D.unit_circle_char_power_rule E n0 n0, ← mul_assoc, pow_mul, integer_matrix_one, one_pow, one_mul], ?_⟩
        rw [gaussian_sum_compat_zmod T n0, gaussian_shift_composition, ← scaling_additive_bilinear_form_shift_operator, Pi.smul_apply, e, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
        ring))
    obtain ⟨z, hz⟩ := Function.ne_iff.1 T.ne
    obtain ⟨a, ha⟩ := lo (((j : ℝ) / 2 ^ n) • w) z
    have ne : (fun a => t j * gaussian_sum_modulus E θ N a (basis_matrices N x) (((j : ℝ) / 2 ^ n) • w)) ≠ 0 := fun h => by
      rw [← twisted_coeval_term x, (mul_eq_zero.1 (congrFun h _)).resolve_left (t0 j), norm_zero, mul_zero] at ha
      exact hz (norm_le_zero_iff.1 ha)
    have s := (h1.2.1 _ _ (A j).1).1 _ (t0 j)
    exact ⟨le.1 (ht j), ne, (le.2 s.1 ne).2.trans (by rw [s.2, Nat.cast_zero, add_zero]; exact (A j).2)⟩
  · obtain ⟨u, b, H⟩ := G σ hσ N n0
    obtain ⟨U, hU⟩ := zmod_linear_equiv_from_u T n0 H
    let φ := ((LinearEquiv.refl _ (ZMod (2 * N ^ 2))).skewProd U
      (LinearMap.toSpanSingleton _ _ (basis_matrices N (N' • N' • b)))).restrictScalars ℤ
    have hφ : ∀ (j : ℤ) x, φ (j, basis_matrices N x) = ((j : ZMod _), basis_matrices N ((j * N') • N' • b + u *ᵥ x)) := fun j x => by
      simp only [φ, LinearEquiv.restrictScalars_apply, LinearEquiv.skewProd_apply, LinearEquiv.refl_apply, hU,
        LinearMap.toSpanSingleton_apply, Int.cast_smul_eq_zsmul, map_add, mul_smul, natCast_zsmul, map_zsmul, add_comm]
    refine ⟨φ, ?_, U.toEquiv, Equiv.prodCongrRight fun j => U.toEquiv.trans (Equiv.addRight
      (((j : ℤ) : ZMod (2 * N ^ 2)) • basis_matrices N (N' • N' • b))), fun ⟨j, x⟩ => ⟨rfl, ?_⟩⟩
    · rintro _ ⟨⟨i, z⟩, rfl⟩
      refine ⟨(i, i • b + u *ᵥ z), ?_⟩
      rw [hψ, hψ, hφ, mulVec_smul, mulVec_smul, smul_add, smul_add]
      congr 3
      ext l
      simp [hN]
      ring
    · induction x using sj with | _ x => ?_
      obtain ⟨s, hs⟩ := ring_aut_gaussian_sum_transform T n0 H (j * N') x
      rw [show (((j * N' : ℤ) : ℝ) / N) = j / 2 ^ n by
        rw [hN]; push_cast; exact mul_div_mul_right _ _ (by positivity)] at hs
      refine ⟨σ (t j) * s / t j, sj fun a => ?_⟩
      change _ = _ * (t j * gaussian_sum_modulus E θ N (U _) (φ (j, basis_matrices N x)).2 (((j : ℝ) / 2 ^ n) • w))
      rw [map_mul, hs, hU, hφ, ← mul_assoc, ← mul_assoc, div_mul_cancel₀ _ (t0 j)]
  · induction x using sj with | _ x => ?_
    obtain ⟨-, a2, a3⟩ := bilinear_form_shift_operator.index_type_main_holds ι E J
    have top_level_sigma_equals_base := norm_pos_iff.2 (t0 j₀)
    have := p1 ι E J _ (Real.exp η * ((∑ i, ‖ξ i‖) * ⨆ a, ‖t j₀ * gaussian_sum_modulus E θ N a (basis_matrices N x) (((j₀ : ℝ) / 2 ^ n) • w)‖))
      ((j₀ - j) / 2 ^ n) 0 w R (a3 _ (fun i => ξ i * t j₀) (fun i => gaussian_sum_modulus E θ N (a i) (basis_matrices N x)) fun i => a2 _ _ (a2 _ _ T.jet_implies))
      (fun z => ?_) ((eq_or_ne w 0).elim (by rintro rfl; simp [norm_sq_of_bounded_degree, alternating_bilinear_form_siegel_parabolic_covering]) fun h => (T.to_mvpolynomial.pos w h).le) hw
      (fun i hi => ?_) _ ((pair_set_bounded_dependence_structure _).1 j₀.2)
    · simp only [zero_add, mul_assoc] at this
      exact this.trans_eq (by rw [sub_eq_add_neg, Real.exp_add]; ring)
    · rw [Finset.sum_mul, Finset.mul_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [mul_assoc, norm_mul, mul_left_comm, norm_mul, gaussian_sum_modulus, structure_morphism_data, structure_morphism_data, norm_mul, norm_mul, q_param_norm_formula, q_param_norm_formula, one_mul, one_mul]
      obtain ⟨c, hc⟩ := lo (((j₀ : ℝ) / 2 ^ n) • w) (z + _ + _)
      refine mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hc top_level_sigma_equals_base.le).trans ?_) (norm_nonneg _)
      rw [mul_left_comm, ← twisted_coeval_term x, ← norm_mul]
      exact mul_le_mul_of_nonneg_left (Finite.le_ciSup (fun a => ‖t j₀ * gaussian_sum_modulus E θ N a (basis_matrices N x) _‖) _) (Real.exp_pos _).le
    · have e : ((j₀ : ℝ) - j) / 2 ^ n + i = (j₀ - j + 2 ^ n * i : ℤ) / 2 ^ n := by
        push_cast
        field_simp
      rw [e] at hi ⊢
      have := h (⟨_, (pair_set_bounded_dependence_structure _).2 hi⟩, basis_matrices N x) ⟨(i, 0), by clear * - hψ; simp [hψ]⟩
      simp only [mul_left_comm (ξ _), ← Finset.mul_sum] at this
      simp only [zero_add, mul_assoc, mul_left_comm (ξ _), ← Finset.mul_sum]
      exact mul_eq_zero_of_right _ ((mul_eq_zero.1 this).resolve_left (t0 _))
  · classical
    refine ⟨Finset.univ.filter fun b => 2 ^ n ∣ (b.1 : ℤ) ∧ b.2 = 0, (Finset.card_le_card_of_injOn
      (t := Finset.Icc (-R : ℤ) R) (fun b => (b.1 : ℤ) / 2 ^ n) ?_ ?_).trans (by simp; omega), ?_⟩
    · rintro ⟨⟨_, h⟩, _⟩ hb
      obtain ⟨⟨i, rfl⟩, -⟩ := (Finset.mem_filter.1 hb).2
      have := (pair_set_bounded_dependence_structure _).1 h
      rw [Int.cast_mul, Int.cast_pow, Int.cast_two, mul_div_cancel_left₀ _ (by positivity)] at this
      simpa [← abs_le] using (show |i| ≤ R by exact_mod_cast this)
    · intro b hb c hc e
      have hb := (Finset.mem_filter.1 hb).2
      have hc := (Finset.mem_filter.1 hc).2
      exact Prod.ext (Subtype.ext ((Int.ediv_left_inj hb.1 hc.1).1 e)) (hb.2.trans hc.2.symm)
    · rintro ⟨j, x⟩ ⟨⟨i, z⟩, e⟩
      rw [hψ, Prod.mk.injEq, ZMod.intCast_eq_intCast_iff_dvd_sub] at e
      obtain ⟨e, rfl⟩ := e
      obtain ⟨c, hc⟩ := (bilinear_form_shift_operator.connected_component_from_hypothesis_group_action_analytic_solution bilinear_form_shift_operator.index_type_main_holds ι E J θ T).2.1 (AddSubgroup.zmultiples (N' • z))
        (((j : ℝ) / 2 ^ n) • w) _ (AddSubgroup.mem_zmultiples _)
      refine ⟨(j, 0), Finset.mem_filter.2 ⟨Finset.mem_univ _, (dvd_sub_left (dvd_mul_right _ i)).1
        (Dvd.dvd.trans ⟨2 * N' * N, by rw [hN]; push_cast; ring⟩ e), rfl⟩,
        bilinear_form_shift_operator.exp_decay_factor (alternating_bilinear_form_siegel_parabolic_covering E (evaluate_over_D (N' • z)) (((j : ℝ) / 2 ^ n) • w) / 2) * c, fun l => ?_⟩
      rw [← map_zero (basis_matrices N), ← smul_zero (A := ι → ℤ) N]
      simp only [gaussian_sum_compat_zmod T n0, f1, f2]
      rw [gaussian_sum_factorization (evaluate_over_D _), gaussian_sum_factorization (evaluate_over_D 0), show evaluate_over_D (0 : ι → ℤ) = 0 from funext fun _ => Int.cast_zero, hc,
        show ∀ p, alternating_bilinear_form_siegel_parabolic_covering E 0 p = 0 from fun _ => zero_dotProduct _, zero_div, theta_zero_x, add_zero]
      · ring
      · rintro _ ⟨m, rfl⟩
        refine ⟨y l ⬝ᵥ E *ᵥ (m • z), ?_⟩
        simp only [alternating_bilinear_form_siegel_parabolic_covering, apply_group_element_at_index, evaluate_over_D, dotProduct, mulVec, map_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        simp only [nsmul_eq_mul]
        push_cast
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by field_simp
  · have d1 : (1 : ℝ) ≤ Module.finrank ℚ k := by exact_mod_cast Module.finrank_pos
    have p_adic_prime_nonzero : 0 ≤ Real.log (R + 1) := Real.log_nonneg (by simp)
    have l1 : Real.log (2 * (2 * R + 1 : ℕ) + 1) ≤ 2 + Real.log (R + 1) := by
      rw [Real.log_le_iff_le_exp (by positivity), Real.exp_add, Real.exp_log (by positivity)]
      push_cast
      nlinarith [Real.quadratic_le_exp_of_nonneg zero_le_two, Nat.cast_nonneg (α := ℝ) R]
    rw [Real.log_exp]
    push_cast at num l1 ⊢
    have v0 : (0 : ℝ) ≤ 2 ^ Fintype.card (Option ι) * Module.finrank ℚ k := by positivity
    nlinarith [mul_le_mul_of_nonneg_left l1 v0, mul_nonneg v0 p_adic_prime_nonzero, mul_nonneg v0 (sub_nonneg.2 h_eta_ne_one),
      mul_nonneg (sub_nonneg.2 d1) (add_nonneg (zero_le_one.trans h_eta_ne_one) p_adic_prime_nonzero)]
end theta_series_lie_algebra.lie_algebra_height_and_submodule
end
section
namespace theta_series_lie_algebra.lie_algebra_height_and_submodule
open Matrix
open bilinear_form_shift_operator (alternating_bilinear_form_siegel_parabolic_covering norm_sq_of_bounded_degree hermitian_complex_structure Std map_int_to_rat commutant_of_J choice_admissibility)
theorem rational_submodule_span_bound_lie_algebra_height_and_submodule_3 : rational_submodule_span_bound_lie_algebra_height_and_submodule_2 := by
  intro ι _ _ R₀ hB₀ β
  have h_beta_le_iterate : Module.finrank ℚ (Matrix ι ι ℚ) ≤ approximation_growth_bounds.E 1 R₀ := (approximation_growth_bounds.approximate_function (k := 0) hB₀ (by repeat' first | (apply approximation_growth_bounds.Le.mu_applied_to_base; with_reducible assumption) | (apply approximation_growth_bounds.Le.le_transitive_in_level; with_reducible assumption; decide) | (apply approximation_growth_bounds.Le.self_2; decide) | (with_reducible first | apply approximation_growth_bounds.Le.add | apply approximation_growth_bounds.Le.mul | apply approximation_growth_bounds.Le.pow | apply approximation_growth_bounds.Le.le_factorial | apply approximation_growth_bounds.Le.le_fin_card | apply approximation_growth_bounds.Le.le_sum_card_x | apply approximation_growth_bounds.Le.le_prod_card | apply approximation_growth_bounds.Le.le_option_card | apply approximation_growth_bounds.Le.le_subtype_card | apply approximation_growth_bounds.Le.le_fun_card | apply approximation_growth_bounds.Le.apply_group_element_at_index)))
  have beta_plus_one_le_iter : Module.finrank ℚ (Matrix (ι × Fin 2) (ι × Fin 2) ℚ) + 1 ≤ approximation_growth_bounds.E 1 R₀ := (approximation_growth_bounds.approximate_function (k := 0) hB₀ (by repeat' first | (apply approximation_growth_bounds.Le.mu_applied_to_base; with_reducible assumption) | (apply approximation_growth_bounds.Le.le_transitive_in_level; with_reducible assumption; decide) | (apply approximation_growth_bounds.Le.self_2; decide) | (with_reducible first | apply approximation_growth_bounds.Le.add | apply approximation_growth_bounds.Le.mul | apply approximation_growth_bounds.Le.pow | apply approximation_growth_bounds.Le.le_factorial | apply approximation_growth_bounds.Le.le_fin_card | apply approximation_growth_bounds.Le.le_sum_card_x | apply approximation_growth_bounds.Le.le_prod_card | apply approximation_growth_bounds.Le.le_option_card | apply approximation_growth_bounds.Le.le_subtype_card | apply approximation_growth_bounds.Le.le_fun_card | apply approximation_growth_bounds.Le.apply_group_element_at_index)))
  have eval_rename_sum_exists : Fintype.card (ι × Fin 2) ≤ approximation_growth_bounds.E 1 R₀ := (approximation_growth_bounds.approximate_function (k := 0) hB₀ (by repeat' first | (apply approximation_growth_bounds.Le.mu_applied_to_base; with_reducible assumption) | (apply approximation_growth_bounds.Le.le_transitive_in_level; with_reducible assumption; decide) | (apply approximation_growth_bounds.Le.self_2; decide) | (with_reducible first | apply approximation_growth_bounds.Le.add | apply approximation_growth_bounds.Le.mul | apply approximation_growth_bounds.Le.pow | apply approximation_growth_bounds.Le.le_factorial | apply approximation_growth_bounds.Le.le_fin_card | apply approximation_growth_bounds.Le.le_sum_card_x | apply approximation_growth_bounds.Le.le_prod_card | apply approximation_growth_bounds.Le.le_option_card | apply approximation_growth_bounds.Le.le_subtype_card | apply approximation_growth_bounds.Le.le_fun_card | apply approximation_growth_bounds.Le.apply_group_element_at_index)))
  set n := Fintype.card ι with hn
  set m := Module.finrank ℚ (Matrix (ι × Fin 2) (ι × Fin 2) ℚ) + 1 with hm
  set K := Fintype.card (ι × Fin 2) with hK
  refine ⟨Module.finrank ℚ (Matrix ι ι ℚ) * m, 3 * (K.factorial * (1 + m * (n * n + 1)) ^ K) + K, (approximation_growth_bounds.approximate_function (k := 1) hB₀ (by repeat' first | (apply approximation_growth_bounds.Le.mu_applied_to_base; with_reducible assumption) | (apply approximation_growth_bounds.Le.le_transitive_in_level; with_reducible assumption; decide) | (apply approximation_growth_bounds.Le.self_2; decide) | (with_reducible first | apply approximation_growth_bounds.Le.add | apply approximation_growth_bounds.Le.mul | apply approximation_growth_bounds.Le.pow | apply approximation_growth_bounds.Le.le_factorial | apply approximation_growth_bounds.Le.le_fin_card | apply approximation_growth_bounds.Le.le_sum_card_x | apply approximation_growth_bounds.Le.le_prod_card | apply approximation_growth_bounds.Le.le_option_card | apply approximation_growth_bounds.Le.le_subtype_card | apply approximation_growth_bounds.Le.le_fun_card | apply approximation_growth_bounds.Le.apply_group_element_at_index))),
    (approximation_growth_bounds.approximate_function (k := 1) hB₀ (by repeat' first | (apply approximation_growth_bounds.Le.mu_applied_to_base; with_reducible assumption) | (apply approximation_growth_bounds.Le.le_transitive_in_level; with_reducible assumption; decide) | (apply approximation_growth_bounds.Le.self_2; decide) | (with_reducible first | apply approximation_growth_bounds.Le.add | apply approximation_growth_bounds.Le.mul | apply approximation_growth_bounds.Le.pow | apply approximation_growth_bounds.Le.le_factorial | apply approximation_growth_bounds.Le.le_fin_card | apply approximation_growth_bounds.Le.le_sum_card_x | apply approximation_growth_bounds.Le.le_prod_card | apply approximation_growth_bounds.Le.le_option_card | apply approximation_growth_bounds.Le.le_subtype_card | apply approximation_growth_bounds.Le.le_fun_card | apply approximation_growth_bounds.Le.apply_group_element_at_index))), fun E J X P S hX hs => ?_⟩
  clear β h_beta_le_iterate beta_plus_one_le_iter eval_rename_sum_exists hB₀
  obtain ⟨f, h1, h2⟩ := span_by_finitely_many_elements {x | x ∈ commutant_of_J J ∧ ∃ z : Matrix ι ι ℤ, x = map_int_to_rat z ∧ ∀ i j, (|z i j| : ℝ) ≤ X}
    ⟨show map_int_to_rat 0 ∈ commutant_of_J J from commutant_iff_commutation.2 (by simp), 0, rfl, by simpa using fun _ _ => hX⟩
  choose h3 φ h4 h5 using h1
  obtain rfl : f = fun i => map_int_to_rat (φ i) := funext h4
  let t := fun i => block_matrix_construction_lie_algebra_height_and_submodule_3 (φ i) (E * (φ i)ᵀ * E)
  have hF : (0 : ℤ) ≤ ⌊X⌋ := Int.floor_nonneg.2 hX
  have reduction_coordinate_height_dichotomy : ∀ i p q, |t i p q| ≤ (n * n + 1) * ⌊X⌋ := fun i ⟨a, p⟩ ⟨b, q⟩ => by
    have h7 : ∀ a b, |φ i a b| ≤ ⌊X⌋ := fun a b => Int.le_floor.2 (by exact_mod_cast h5 i a b)
    have z_sub_x_ne_zero : ∀ (A B : Matrix ι ι ℤ) (x y : ℤ), (∀ a b, |A a b| ≤ x) → (∀ a b, |B a b| ≤ y) → ∀ a b,
        |(A * B) a b| ≤ n * (x * y) := fun A B x y hA hB a b => by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (x * y) fun c _ => ?_).trans_eq (by simp [hn]))
      rw [abs_mul]
      exact mul_le_mul (hA _ _) (hB _ _) (abs_nonneg _) ((abs_nonneg _).trans (hA a c))
    have h_sub_ne_zero := z_sub_x_ne_zero _ _ _ _ (z_sub_x_ne_zero _ (φ i)ᵀ _ _ S.2 fun a b => h7 b a) S.2 a b
    have eval_sum_result : (0 : ℤ) ≤ n * n * ⌊X⌋ := by positivity
    fin_cases p <;> fin_cases q
    · exact abs_zero.trans_le (by positivity)
    · exact (h7 a b).trans (by linarith)
    · exact h_sub_ne_zero.trans (by linarith)
    · exact abs_zero.trans_le (by positivity)
  have h7 : ∀ i (e : Fin m), _ := fun i e => cayley_transform_preserves_structure (t := ((e : ℕ) + 1 : ℤ) • t i) (block_matrix_preserves_relation P)
    (by rw [transpose_smul, smul_mul_assoc, mul_smul_comm, ← smul_neg, (block_matrix_skew_symmetry P S (h3 i)).1])
    (commutant_iff_commutation.2 (by rw [map_zsmul, smul_mul_assoc, mul_smul_comm, commutant_iff_commutation.1 (block_matrix_skew_symmetry P S (h3 i)).2]))
  have z_sub_x_ne_zero : ∀ i (e : Fin m), _ := fun i e => cayley_transform_integer_bound (t := ((e : ℕ) + 1 : ℤ) • t i) (Y := 1 + m * ((n * n + 1) * ⌊X⌋))
    (le_add_of_nonneg_right (by positivity)) fun p q => by
      rw [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      refine (abs_sub _ _).trans (add_le_add (by rw [Matrix.one_apply]; split_ifs <;> simp) ?_)
      rw [abs_mul]
      exact mul_le_mul (by have := e.2; rw [abs_of_nonneg (by positivity)]; omega) (reduction_coordinate_height_dichotomy i p q) (abs_nonneg _) (by positivity)
  have h_sub_ne_zero : ∀ z : ℤ, |z| ≤ 3 * (K.factorial * (1 + m * ((n * n + 1) * ⌊X⌋)) ^ K) →
      |(z : ℝ)| ≤ (X + 2) ^ (3 * (K.factorial * (1 + m * (n * n + 1)) ^ K) + K) := fun z hz => by
    have hz : |(z : ℝ)| ≤ 3 * (K.factorial * (1 + m * ((n * n + 1) * ⌊X⌋)) ^ K) := by exact_mod_cast hz
    have a1 : (1 + m * ((n * n + 1) * ⌊X⌋) : ℝ) ≤ (1 + m * (n * n + 1)) * (X + 2) := by
      have : (m * (n * n + 1) : ℝ) * ⌊X⌋ ≤ m * (n * n + 1) * (X + 2) :=
        mul_le_mul_of_nonneg_left ((Int.floor_le X).trans (by linarith)) (by positivity)
      linarith
    have a2 : ∀ a : ℕ, (a : ℝ) ≤ (X + 2) ^ a := fun a =>
      le_trans (by exact_mod_cast Nat.lt_two_pow_self.le) (pow_le_pow_left₀ zero_le_two (by linarith) a)
    have a3 : (0 : ℝ) ≤ ⌊X⌋ := by exact_mod_cast hF
    rw [pow_add]
    refine hz.trans (le_trans ?_ (mul_le_mul_of_nonneg_right (a2 _) (by positivity)))
    push_cast
    rw [mul_assoc, mul_assoc, ← mul_pow]
    gcongr
  refine ⟨fun l => (1 + ((l.modNat : ℕ) + 1 : ℤ) • t l.divNat) * (1 - ((l.modNat : ℕ) + 1 : ℤ) • t l.divNat).adjugate,
    fun l => (1 - ((l.modNat : ℕ) + 1 : ℤ) • t l.divNat).det.natAbs, fun l => ⟨⟨Int.natAbs_pos.2 (h7 _ _).1,
      by rw [Int.natCast_natAbs, sq_abs]; exact (h7 _ _).2.1, (h7 _ _).2.2⟩,
      by rw [Nat.cast_natAbs, Int.cast_abs]; exact h_sub_ne_zero _ (z_sub_x_ne_zero _ _).2.1,
      commutant_iff_commutation.2 ((block_extract_left_mul J _ 0 1).symm.trans ((congrArg (block_extract · 0 1) (commutant_iff_commutation.1 (h7 _ _).2.2)).trans (block_extract_right_mul J _ 0 1))),
      fun p q => h_sub_ne_zero _ ((z_sub_x_ne_zero _ _).2.2 p q)⟩, hs.trans (h2.trans (Submodule.span_le.2 ?_))⟩
  rintro _ ⟨i, rfl⟩
  let z : Matrix (ι × Fin 2) (ι × Fin 2) ℤ →+* Matrix (ι × Fin 2) (ι × Fin 2) ℚ := (Int.castRingHom ℚ).mapMatrix
  have hd : ∀ e : Fin m, (((1 - ((e : ℕ) + 1 : ℤ) • t i).det : ℤ) : ℚ) ≠ 0 := fun e => Int.cast_ne_zero.2 (h7 i e).1
  obtain ⟨c, hc⟩ := eigenvalue_decomposition_lie_algebra_height_and_submodule (z (t i))
    (fun e : Fin m => (((1 - ((e : ℕ) + 1 : ℤ) • t i).det : ℤ) : ℚ)⁻¹ • z (1 - ((e : ℕ) + 1 : ℤ) • t i).adjugate)
    (fun e => (((e : ℕ) + 1 : ℤ) : ℚ)⁻¹) (fun e e' h => Fin.ext (by simpa using h)) (fun e => by positivity) fun e => by
      have := congrArg z (mul_adjugate (1 - ((e : ℕ) + 1 : ℤ) • t i))
      rw [map_mul, map_sub, map_zsmul, map_zsmul, map_one] at this
      exact inverse_element_identity _ _ _ _ (by positivity) (hd e) this
  have : map_int_to_rat (φ i) = ∑ e : Fin m, (c e * (((1 - ((e : ℕ) + 1 : ℤ) • t i).det : ℤ) : ℚ)⁻¹ / 2) •
      map_int_to_rat (extract_off_diagonal_block_lie_algebra_height_and_submodule ((1 + ((e : ℕ) + 1 : ℤ) • t i) * (1 - ((e : ℕ) + 1 : ℤ) • t i).adjugate)) := by
    ext a b
    refine (congrFun₂ hc (a, 0) (b, 1)).trans ?_
    rw [Matrix.sum_apply, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [(z_sub_x_ne_zero i e).1]
    simp only [z, map_int_to_rat, extract_off_diagonal_block_lie_algebra_height_and_submodule, Matrix.smul_apply, Matrix.sub_apply, Matrix.map_apply, of_apply, RingHom.mapMatrix_apply, smul_eq_mul, eq_intCast,
      Matrix.one_apply_ne (show ((a, 0) : ι × Fin 2) ≠ (b, 1) by simp)]
    push_cast
    ring
  show map_int_to_rat (φ i) ∈ _
  rw [this]
  exact Submodule.sum_mem _ fun e _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨finProdFinEquiv (i, e), by
    have := finProdFinEquiv.symm_apply_apply (i, e)
    simp only [show (finProdFinEquiv (i, e)).divNat = i from congrArg Prod.fst this,
      show (finProdFinEquiv (i, e)).modNat = e from congrArg Prod.snd this]⟩)
end theta_series_lie_algebra.lie_algebra_height_and_submodule
end
section
namespace theta_series_lie_algebra.lie_algebra_height_and_submodule
open Matrix Complex NumberField theta_series_lie_algebra.height_bounds_and_theta_series_approximation
open bilinear_form_shift_operator (alternating_bilinear_form_siegel_parabolic_covering norm_sq_of_bounded_degree evaluate_over_D apply_group_element_at_index structure_morphism_data section_retraction_structure truncated_composition_in_kernel)
theorem diagonal_nonzero_weight_equal (f1 : bilinear_form_shift_operator.solve_linear_system) : prop_linear_map_continuity := by
  intro ι _ _ R₀ hB₀ β
  refine ⟨3 * (Fintype.card ι * Fintype.card ι + Fintype.card ι + 1), (approximation_growth_bounds.approximate_function (k := 0) hB₀ (by repeat' first | (apply approximation_growth_bounds.Le.mu_applied_to_base; with_reducible assumption) | (apply approximation_growth_bounds.Le.le_transitive_in_level; with_reducible assumption; decide) | (apply approximation_growth_bounds.Le.self_2; decide) | (with_reducible first | apply approximation_growth_bounds.Le.add | apply approximation_growth_bounds.Le.mul | apply approximation_growth_bounds.Le.pow | apply approximation_growth_bounds.Le.le_factorial | apply approximation_growth_bounds.Le.le_fin_card | apply approximation_growth_bounds.Le.le_sum_card_x | apply approximation_growth_bounds.Le.le_prod_card | apply approximation_growth_bounds.Le.le_option_card | apply approximation_growth_bounds.Le.le_subtype_card | apply approximation_growth_bounds.Le.le_fun_card | apply approximation_growth_bounds.Le.apply_group_element_at_index))), fun E J θ k _ w N T h hσ => ?_⟩
  clear β hB₀
  classical
  haveI : NeZero (2 * N ^ 2) := ⟨by positivity⟩
  let G : (ι → ℤ) → (ι → ℤ) → ℂ := fun y b => bilinear_form_shift_operator.exp_decay_factor (alternating_bilinear_form_siegel_parabolic_covering E (apply_group_element_at_index N y) (apply_group_element_at_index N b) / 2) * structure_morphism_data E (apply_group_element_at_index N (b + y)) θ w
  let F : (ι → ι → ZMod (2 * N ^ 2)) × (ι → ZMod (2 * N ^ 2)) → (ι → Fin N) → ℂ := fun p a =>
    G ((of fun i j => ((p.1 i j).cast : ℤ)) *ᵥ fun i => ((a i : ℕ) : ℤ)) fun i => (p.2 i).cast
  obtain ⟨k', h1, h2, h3, h4⟩ := f1 k _ (fun p : (ι → Fin N) × (ι → Fin N) => definable_x E θ N w p.1 / definable_x E θ N w p.2)
    (insert 0 (Finset.univ.image fun p q => F p q.1 / F p q.2)) fun σ hk => by
      obtain ⟨u, b, H, -⟩ := hσ σ hk
      obtain ⟨s, hs⟩ := H N
      rw [Int.cast_natCast, div_self (Nat.cast_ne_zero.2 h.ne'), one_smul, one_smul] at hs
      have e : ∀ a, σ (definable_x E θ N w a) = s / bilinear_form_shift_operator.exp_decay_factor (alternating_bilinear_form_siegel_parabolic_covering E (evaluate_over_D b) w / 2) * F (fun i j => u i j, truncated_composition_in_kernel N (N • b)) a := fun a => by
        have e1 := congrFun (gaussian_shift_composition (E := E) (apply_group_element_at_index N (N • b)) (apply_group_element_at_index N (u *ᵥ fun i => ((a i : ℕ) : ℤ))) θ) w
        have r1 : truncated_composition_in_kernel N (u *ᵥ fun i => ((a i : ℕ) : ℤ)) =
            truncated_composition_in_kernel N ((of fun i j => ((u i j : ZMod (2 * N ^ 2)).cast : ℤ)) *ᵥ fun i => ((a i : ℕ) : ℤ)) := funext fun i => by
          simp only [truncated_composition_in_kernel, mulVec, dotProduct, Int.cast_sum, Int.cast_mul, of_apply, ZMod.intCast_zmod_cast]
        have r2 : truncated_composition_in_kernel N (N • b) = truncated_composition_in_kernel N fun i => (truncated_composition_in_kernel N (N • b) i).cast := funext fun i => (ZMod.intCast_zmod_cast _).symm
        rw [← scaling_additive_bilinear_form_shift_operator, root_of_unity_congruence_mod_N h r1 r2, gaussian_congruence_mod_N T h (a := N • b + u *ᵥ fun i => ((a i : ℕ) : ℤ)) (a' := (fun i => (truncated_composition_in_kernel N (N • b) i).cast) +
          (of fun i j => ((u i j : ZMod (2 * N ^ 2)).cast : ℤ)) *ᵥ fun i => ((a i : ℕ) : ℤ)) (funext fun i =>
            (Int.cast_add _ _).trans ((congrArg₂ (· + ·) (congrFun r2 i) (congrFun r1 i)).trans (Int.cast_add _ _).symm)),
          scaling_N_times_N_is_identity h] at e1
        rw [definable_x, hs, div_mul_eq_mul_div, mul_div_assoc]
        exact congrArg _ (eq_div_of_mul_eq (ne_zero_graded_complex_eigenspace _) ((mul_comm _ _).trans e1))
      simp only [map_div₀, e]
      by_cases h0 : s / bilinear_form_shift_operator.exp_decay_factor (alternating_bilinear_form_siegel_parabolic_covering E (evaluate_over_D b) w / 2) = 0
      · exact Finset.mem_insert.2 (.inl (funext fun q => by simp [h0]))
      · exact Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨_, Finset.mem_univ _, funext fun q => (mul_div_mul_left _ _ h0).symm⟩)
  refine ⟨k', h1, h2, h3.trans (Nat.mul_le_mul_left _ ((Finset.card_insert_le _ _).trans
    ((Nat.succ_le_succ Finset.card_image_le).trans ?_))), fun i j => h4 (i, j)⟩
  simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fun, ZMod.card, ← pow_mul, ← pow_add]
  rw [pow_mul, pow_succ ((N + 2) ^ 3)]
  have h5 : 2 * N ^ 2 ≤ (N + 2) ^ 3 := by nlinarith [Nat.zero_le (N ^ 3)]
  have reduction_coordinate_height_dichotomy := Nat.pow_le_pow_left h5 (Fintype.card ι * Fintype.card ι + Fintype.card ι)
  have h7 : 0 < ((N + 2) ^ 3) ^ (Fintype.card ι * Fintype.card ι + Fintype.card ι) := by positivity
  have z_sub_x_ne_zero : 2 ≤ (N + 2) ^ 3 := by nlinarith [Nat.zero_le (N ^ 3), Nat.zero_le (N ^ 2)]
  exact (Nat.add_le_add reduction_coordinate_height_dichotomy h7).trans ((mul_two _).ge.trans (Nat.mul_le_mul_left _ z_sub_x_ne_zero))
end theta_series_lie_algebra.lie_algebra_height_and_submodule
end
section
namespace theta_series_lie_algebra.lie_algebra_height_and_submodule
open Matrix Complex NumberField theta_series_lie_algebra.height_bounds_and_theta_series_approximation
open bilinear_form_shift_operator (alternating_bilinear_form_siegel_parabolic_covering norm_sq_of_bounded_degree evaluate_over_D apply_group_element_at_index structure_morphism_data section_retraction_structure hermitian_complex_structure Std four_theta_identity_degree_g unit_factor_two IsRat map_int_to_rat map_to_real_x commutant_of_J choice_admissibility truncated_composition_in_kernel)
theorem standard_submodule_bound_lie_algebra_height_and_submodule_3 (h0 : quotient_ker_one_minus_sigma_mod_range) (h1 : main_conjugation_result) (n1 : submodule_growth_bound_height_bounds_and_theta_series_approximation) (shift_two : range_el_three_inr) (nz : hypothesis_bundle_lie_algebra_height_and_submodule) (pow_four_le_two_pow : least_value_vanishing) (pm_identity : approximation_to_algebraic_relation_lie_algebra_height_and_submodule_2) (ev_negation_identity : bounded_rational_combination) : standard_submodule_bound_lie_algebra_height_and_submodule_2 := by
  intro ι _ _ M r galois_division_valuation M0 R₀ hB₀ β β' h_beta_3
  obtain ⟨c₁, h_beta_le_iterate, n1⟩ := n1 ι M galois_division_valuation M0 R₀ hB₀ β β'
  obtain ⟨A, beta_plus_one_le_iter, hA⟩ : ∃ A : ℕ, A ≤ approximation_growth_bounds.E 1 R₀ ∧ c₁ ≤ A := ⟨_, le_rfl, h_beta_le_iterate⟩
  obtain ⟨c₂, eval_rename_sum_exists, pm_identity⟩ := pm_identity ι R₀ hB₀ β
  obtain ⟨c₃, h_a_le_t, rel⟩ := integer_to_real_norm_bounds.norm_torsion_bound_placeholder r R₀ hB₀ h_beta_3
  obtain ⟨η, hη⟩ : ∃ η : ℕ → ℕ, η = fun x => 1 + 2 * (A * (x + 1)) + x := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R : ℕ → ℕ, R = fun x => (c₂ * x * (η x + 4) + 2) ^ 2 := ⟨_, rfl⟩
  obtain ⟨N', hN⟩ : ∃ N' : ℕ → ℕ, N' = fun x => M * (2 * (4 * R x + 3)) := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : ℕ → ℕ, Q = fun x => (60 * R x * (Fintype.card ι ^ 3 * x) + 1) * N' x := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : ℕ → ℕ, Y = fun x => R x * N' x * Q x ^ Fintype.card ι + η x := ⟨_, rfl⟩
  obtain ⟨c, k_le_bound, hc⟩ := prime_property_type.exp_action_on_X (k := 1) hB₀ (f := fun x => (Y x + 1) ^ c₃ + Y x) (by subst hY hQ hN hR hη; beta_reduce; repeat' first | (with_reducible first | exact theta_series_lie_algebra.prime_property_type.identity_is_polynomial_growth | apply theta_series_lie_algebra.prime_property_type.const | apply theta_series_lie_algebra.prime_property_type.add | apply theta_series_lie_algebra.prime_property_type.mul | apply theta_series_lie_algebra.prime_property_type.pow) | (apply approximation_growth_bounds.Le.mu_applied_to_base; with_reducible assumption) | (apply approximation_growth_bounds.Le.le_transitive_in_level; with_reducible assumption; decide) | (apply approximation_growth_bounds.Le.self_2; decide) | (with_reducible first | apply approximation_growth_bounds.Le.add | apply approximation_growth_bounds.Le.mul | apply approximation_growth_bounds.Le.pow | apply approximation_growth_bounds.Le.le_factorial | apply approximation_growth_bounds.Le.le_fin_card | apply approximation_growth_bounds.Le.le_sum_card_x | apply approximation_growth_bounds.Le.le_prod_card | apply approximation_growth_bounds.Le.le_option_card | apply approximation_growth_bounds.Le.le_subtype_card | apply approximation_growth_bounds.Le.le_fun_card | apply approximation_growth_bounds.Le.apply_group_element_at_index))
  refine ⟨c, k_le_bound, fun E J θ g k _ X v T Q_represented_by_vector shifted_finsupp_construction hE dX left_kernel_of_one_minus_eps mem_A_zero_iff hX boolean_component_weight lo G => projection_pair_data.mono ?_ (hc X ((Nat.cast_nonneg _).trans dX))⟩
  clear β β' h_beta_3 h_beta_le_iterate beta_plus_one_le_iter eval_rename_sum_exists h_a_le_t k_le_bound hB₀
  have combined_left_adjustment := Nat.le_ceil X
  replace hη := congrFun hη ⌈X⌉₊
  replace hR := congrFun hR ⌈X⌉₊
  replace hN := congrFun hN ⌈X⌉₊
  replace hQ := congrFun hQ ⌈X⌉₊
  replace hY := congrFun hY ⌈X⌉₊
  beta_reduce at *
  clear hc
  generalize η ⌈X⌉₊ = η at *
  generalize R ⌈X⌉₊ = R at *
  generalize N' ⌈X⌉₊ = N' at *
  generalize Q ⌈X⌉₊ = Q at *
  generalize Y ⌈X⌉₊ = Y at *
  generalize ⌈X⌉₊ = x at *
  have pair_relation_def : 0 < R := hR ▸ by positivity
  have triangular_action_conditions : 0 < N' := hN ▸ by positivity
  have Q_nonneg_diagonal : 0 < Q := hQ ▸ by positivity
  have p0 : ∀ {P}, polynomial_data_structure (definable_x E θ M P) → 0 ≤ minimal_height_height_bounds_and_theta_series_approximation (definable_x E θ M P) := fun ⟨t, h⟩ =>
    ((h0.1 _ _).1 t h).2.trans_eq ((h0.1 _ _).1 t h).1.symm
  obtain ⟨𝒜, a1, a2, a3⟩ := n1 E J θ g T Q_represented_by_vector shifted_finsupp_construction mem_A_zero_iff
  have hC : c₁ * (minimal_height_height_bounds_and_theta_series_approximation (definable_x E θ M 0) + 1) ≤ A * (x + 1) :=
    mul_le_mul hA (by linarith) (by linarith [p0 mem_A_zero_iff]) (Nat.cast_nonneg _)
  have C0 : (0 : ℝ) ≤ A * (x + 1) := by positivity
  have x0 : (0 : ℝ) ≤ x := Nat.cast_nonneg _
  replace hη : (η : ℝ) = 1 + 2 * (A * (x + 1)) + x := by exact_mod_cast hη
  obtain ⟨B, witt_trunc_lift, hB⟩ := shift_two 𝒜 (fun P => minimal_height_height_bounds_and_theta_series_approximation (definable_x E θ M P)) _ (fun P => p0 ((a1 _).1 P.2)) fun P P' =>
    ((a3 _ P.2).2 _ P'.2).trans hC
  have energy_vector : ∀ (l : ι → ℤ) y, B ⟨evaluate_over_D l, a2 l⟩ y = 0 := fun l y => by
    suffices B ⟨evaluate_over_D l, a2 l⟩ ⟨evaluate_over_D l, a2 l⟩ = 0 by simpa [this] using cauchy_schwarz_pos_def witt_trunc_lift (fun x => (hB x).1) ⟨evaluate_over_D l, a2 l⟩ y
    refine ((hB _).1.eq_or_lt.resolve_right fun h => ?_).symm
    obtain ⟨t, ht⟩ := exists_nat_gt (η / B ⟨evaluate_over_D l, a2 l⟩ ⟨evaluate_over_D l, a2 l⟩)
    have e : (⟨evaluate_over_D (t • l), a2 _⟩ : 𝒜) = t • ⟨evaluate_over_D l, a2 l⟩ := Subtype.ext (funext fun i => by simp [evaluate_over_D])
    have bound_iterated := (abs_le.1 (hB ⟨evaluate_over_D (t • l), a2 _⟩).2).2
    have k_leq_R_bound := ((h1.1 _ _ (definable_x E θ M (evaluate_over_D (t • l))) _ 0 (le_of_factored_as_root_of_unity_times fun a => by
      obtain ⟨z, c, integer_matrix_one, e⟩ := gaussian_decomposition_root_of_unity T M0 (M • t • l + fun i => ((a i : ℕ) : ℤ))
      refine ⟨bilinear_form_shift_operator.exp_decay_factor (alternating_bilinear_form_siegel_parabolic_covering E (apply_group_element_at_index M fun i => (a i : ℕ)) (apply_group_element_at_index 1 (t • l)) / 2) * z, 2 * (M * 1), c, by positivity, by
        rw [mul_pow, bilinear_form_shift_operator.D.unit_circle_char_power_rule E M0 one_pos, mul_one, integer_matrix_one, one_mul], ?_⟩
      rw [mul_assoc, ← e 0, scaling_additive_bilinear_form_shift_operator, scaling_N_times_N_is_identity M0, identity_coeff_at_index]
      simp [definable_x, structure_morphism_data, alternating_bilinear_form_siegel_parabolic_covering, theta_zero_x])).2 mem_A_zero_iff (nondegenerate_implies_nonzero_and_normalized ((a1 _).1 (a2 _))).1).2
    rw [div_lt_iff₀ h] at ht
    nth_rw 1 2 [e] at bound_iterated
    simp only [map_nsmul, LinearMap.smul_apply, nsmul_eq_mul, Nat.cast_zero, add_zero] at bound_iterated k_leq_R_bound
    nlinarith [mul_le_mul_of_nonneg_right (show (t : ℝ) ≤ t * t by exact_mod_cast Nat.le_mul_self t) h.le]
  obtain ⟨φ, hφ⟩ : ∃ φ : (Fin r → ℤ) →ₗ[ℤ] 𝒜, ∀ n, (φ n : ι → ℝ) = v *ᵥ evaluate_over_D n :=
    ⟨Fintype.linearCombination ℤ fun j => ⟨vᵀ j, (a1 _).2 (boolean_component_weight j).1⟩, fun n => funext fun i => by
      simp [Fintype.linearCombination_apply, mulVec, dotProduct, evaluate_over_D, mul_comm]⟩
  have tor : ∀ n (e : ℕ) a, 0 < e → e • (v *ᵥ evaluate_over_D n) = evaluate_over_D a → √(B (φ n) (φ n)) = 0 := fun n e a e0 h => by
    have := energy_vector a (φ n)
    rw [show (⟨evaluate_over_D a, a2 a⟩ : 𝒜) = e • φ n from Subtype.ext (h.symm.trans (by rw [← hφ]; rfl)), map_nsmul, LinearMap.smul_apply,
      smul_eq_zero] at this
    rw [this.resolve_left e0.ne', Real.sqrt_zero]
  have val_power_bound : ∀ n, √(B (φ n) (φ n)) * Y < 1 → ∃ (e : ℕ) (a : ι → ℤ), 0 < e ∧ e ≤ Y ∧ e • (v *ᵥ evaluate_over_D n) = evaluate_over_D a := by
    intro n hn
    obtain ⟨q, l, q0, h_extended_model_3, hq⟩ := exists_integer_approximation_lie_algebra_height_and_submodule (v *ᵥ evaluate_over_D n) Q_nonneg_diagonal
    refine ⟨q, -l, q0, h_extended_model_3.trans (hY ▸ (Nat.le_mul_of_pos_left _ (by positivity)).trans (Nat.le_add_right _ _)), ?_⟩
    obtain ⟨c1, c2, abs_le_one_cases⟩ := ev_negation_identity ι E J θ T
    obtain ⟨W, hW⟩ := abs_le_one_cases ((N' : ℝ) • ((q : ℝ) • v *ᵥ evaluate_over_D n + evaluate_over_D l))
    by_contra ne
    obtain ⟨y, hy⟩ := c2 (nz ι E J θ g T Q_represented_by_vector) W (4 * R + 3) hW.1.1 (by
      rintro rfl
      refine ne ?_
      rw [← Nat.cast_smul_eq_nsmul ℝ, eq_neg_of_add_eq_zero_left ((smul_eq_zero.1 hW.1.2.2).resolve_left (by positivity))]
      exact funext fun i => (Int.cast_neg _).symm)
    have matrix_auxiliary_linear_relation_existence := pm_identity E J θ k η N' R ((N' : ℝ) • ((q : ℝ) • v *ᵥ evaluate_over_D n + evaluate_over_D l)) (fun i => M • y i) T triangular_action_conditions (by linarith) ?_
      (fun σ hσ N triangular_action_conditions => ?_) (fun N triangular_action_conditions diagonal_twist t ht => ?_) (fun P z => ?_) ?_
    · obtain ⟨ξ, h_k_witness_3, h⟩ := pow_four_le_two_pow ι E J _ _ (nsmulAddMonoidHom N').range N' _ W triangular_action_conditions (fun a => ⟨a, rfl⟩)
        (fun i => (bilinear_form_shift_operator.index_type_main_holds ι E J).2.1 _ _ T.jet_implies) hW fun m => (matrix_auxiliary_linear_relation_existence m).imp fun ξ h => ⟨h.1, by
          rintro j hj _ ⟨a, rfl⟩
          exact h.2 j (hj.trans (le_mul_of_one_le_left (by positivity) (by exact_mod_cast pair_relation_def))) a⟩
      exact h_k_witness_3 (hy ξ (by simpa only [hN, composition_action_on_element M0] using h))
    · have b := trilinear_form_bound hE (fun i j => (left_kernel_of_one_minus_eps i j).trans combined_left_adjustment) (b := 1 / (60 * R * (Fintype.card ι ^ 3 * x) + 1))
        (w := (N' : ℝ) • ((q : ℝ) • v *ᵥ evaluate_over_D n + evaluate_over_D l)) fun i => by
          rw [Pi.smul_apply, smul_eq_mul, abs_mul, Nat.abs_cast, le_div_iff₀ (by positivity)]
          refine le_of_eq_of_le ?_ (hq i)
          rw [hQ]
          push_cast
          ring
      refine (mul_le_mul_of_nonneg_left b (by positivity)).trans ?_
      rw [← mul_assoc, div_pow, one_pow, mul_one_div, div_le_one (by positivity)]
      nlinarith [show (0 : ℝ) ≤ 60 * R * (Fintype.card ι ^ 3 * x) by positivity]
    · obtain ⟨u, c, h⟩ := G σ hσ N triangular_action_conditions n
      refine ⟨u, (q : ℤ) • c + (u *ᵥ l - l), ?_⟩
      simpa [show evaluate_over_D (0 : ι → ℤ) = 0 from funext fun _ => Int.cast_zero, -nsmul_eq_mul, -zsmul_eq_mul, -smul_add] using
        c1 N σ u _ _ triangular_action_conditions (c1 N σ u _ c triangular_action_conditions h q l) N' 0
    · have e : (t : ℝ) • (N' : ℝ) • ((q : ℝ) • v *ᵥ evaluate_over_D n + evaluate_over_D l) = (t • N' • (q • φ n + ⟨evaluate_over_D l, a2 l⟩) : 𝒜) := by
        simp [← hφ, Rat.cast_smul_eq_qsmul, Nat.cast_smul_eq_nsmul, -nsmul_eq_mul]
      rw [e]
      refine ((a3 _ (Subtype.prop _)).1 N triangular_action_conditions ((hN ▸ dvd_mul_right _ _).trans diagonal_twist)).imp_right fun h => h.trans ?_
      have bound_iterated := (abs_le.1 (hB (t • N' • (q • φ n + ⟨evaluate_over_D l, a2 l⟩))).2).1
      generalize minimal_height_height_bounds_and_theta_series_approximation (definable_x E θ M (Subtype.val _)) = z at bound_iterated ⊢
      simp only [map_smul, map_nsmul, map_add, LinearMap.smul_apply, LinearMap.add_apply, energy_vector, witt_trunc_lift _ ⟨evaluate_over_D l, _⟩,
        nsmul_eq_mul, Rat.smul_def, add_zero, mul_zero] at bound_iterated
      have k_leq_R_bound : |(t : ℝ)| * N' * q ≤ Y := by
        exact_mod_cast (show |t| * N' * q ≤ R * N' * (Q ^ Fintype.card ι : ℕ) by gcongr).trans (by exact_mod_cast hY ▸ Nat.le_add_right _ _)
      have card_le_two_pow_T := pow_le_one₀ (n := 2) (by positivity) ((mul_le_mul_of_nonneg_left k_leq_R_bound (Real.sqrt_nonneg _)).trans hn.le)
      rw [mul_pow, mul_pow, mul_pow, sq_abs, Real.sq_sqrt (hB _).1] at card_le_two_pow_T
      nlinarith
    · obtain ⟨a, ha⟩ := lo P z
      refine ⟨(2 * (4 * R + 3)) • fun i => ((a i : ℕ) : ℤ), ha.trans ?_⟩
      rw [hN, mul_comm M, composition_action_on_element (by positivity)]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by linarith)) (norm_nonneg _)
    · have := log_polynomial_inequality_lie_algebra_height_and_submodule (a := c₂ * x) (η := η)
      rw [← hR, Nat.cast_mul] at this
      refine lt_of_le_of_lt ?_ this
      have := Real.log_nonneg (show (1 : ℝ) ≤ R + 1 by simp)
      gcongr
      exact_mod_cast dX.trans combined_left_adjustment
  clear n1 pm_identity a3 hR hN hQ lo G p0 energy_vector
  have teichmuller_lift_one_teichmuller_lift_aggregation : (η : ℝ) ≤ Y := by exact_mod_cast hY ▸ Nat.le_add_left _ _
  rintro n ⟨e, a, e0, he⟩
  refine (rel (fun n => √(B (φ n) (φ n))) Y (by linarith) (fun a b => ?_) (fun t a => ?_) (fun j => ?_)
    (fun n h => (val_power_bound n h).elim fun e ⟨a, h⟩ => tor n e a h.1 h.2.2) n (tor n e a e0 he)).imp fun q h =>
      ⟨h.1, Submodule.span_mono (fun b hb => ?_) h.2⟩
  · rw [Real.sqrt_le_left (by positivity), add_sq, Real.sq_sqrt (hB _).1, Real.sq_sqrt (hB _).1, mul_assoc,
      ← Real.sqrt_mul (hB _).1]
    simp only [map_add, LinearMap.add_apply, witt_trunc_lift (φ b) (φ a)]
    linarith [Real.le_sqrt_of_sq_le (cauchy_schwarz_pos_def witt_trunc_lift (fun x => (hB x).1) (φ a) (φ b))]
  · simp only [map_zsmul, LinearMap.smul_apply]
    rw [zsmul_eq_mul, zsmul_eq_mul, ← mul_assoc, Real.sqrt_mul (mul_self_nonneg _), Real.sqrt_mul_self_eq_abs]
  · have bound_iterated := (abs_le.1 (hB (φ (Pi.single j 1))).2).2
    rw [hφ, show v *ᵥ evaluate_over_D (Pi.single j 1) = vᵀ j from funext fun i => by
      simp [mulVec, dotProduct, evaluate_over_D, Pi.single_apply]] at bound_iterated
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith [(boolean_component_weight j).2]
  · obtain ⟨e, a, e0, h⟩ := val_power_bound b (by rw [hb.1, zero_mul]; exact one_pos)
    exact ⟨fun j => (hb.2 j).trans (by push_cast; linarith), e, a, e0,
      by exact_mod_cast h.1.trans (Nat.le_add_left _ _), h.2⟩
end theta_series_lie_algebra.lie_algebra_height_and_submodule
end
