import Proofs.bounded_growth_conditions
import Proofs.matrix_entry_bounds_2
import Proofs.matrix_height_bounds
set_option autoImplicit false
noncomputable section
section
namespace theta_series_lie_algebra.orthogonal_complement_main
open Matrix
theorem rational_orthogonal_complement_bound_orthogonal_complement_main (hC : theta_series_lie_algebra.derivation_eval_structure.linear_systems_statement) : theta_series_lie_algebra.lie_algebra_height_and_submodule.rational_orthogonal_complement_bound_lie_algebra_height_and_submodule := by
  intro m n _ _ R₀ hB₀ β β'
  obtain ⟨e, h_beta_le_iterate, he⟩ := hC (m × n) _ (hB₀.E 1) (approximation_growth_bounds.approximate_function (k := 0) hB₀ (by repeat' first | (apply approximation_growth_bounds.Le.mu_applied_to_base; with_reducible assumption) | (apply approximation_growth_bounds.Le.le_transitive_in_level; with_reducible assumption; decide) | (apply approximation_growth_bounds.Le.self_2; decide) | (with_reducible first | apply approximation_growth_bounds.Le.add | apply approximation_growth_bounds.Le.mul | apply approximation_growth_bounds.Le.pow | apply approximation_growth_bounds.Le.le_factorial | apply approximation_growth_bounds.Le.le_fin_card | apply approximation_growth_bounds.Le.le_sum_card_x | apply approximation_growth_bounds.Le.le_prod_card | apply approximation_growth_bounds.Le.le_option_card | apply approximation_growth_bounds.Le.le_subtype_card | apply approximation_growth_bounds.Le.le_fun_card | apply approximation_growth_bounds.Le.apply_group_element_at_index)))
  rw [approximation_growth_bounds.E_add_cancel] at h_beta_le_iterate
  have beta_plus_one_le_iter : Fintype.card m * Fintype.card n ≤ approximation_growth_bounds.E 1 R₀ := (approximation_growth_bounds.approximate_function (k := 0) hB₀ (by repeat' first | (apply approximation_growth_bounds.Le.mu_applied_to_base; with_reducible assumption) | (apply approximation_growth_bounds.Le.le_transitive_in_level; with_reducible assumption; decide) | (apply approximation_growth_bounds.Le.self_2; decide) | (with_reducible first | apply approximation_growth_bounds.Le.add | apply approximation_growth_bounds.Le.mul | apply approximation_growth_bounds.Le.pow | apply approximation_growth_bounds.Le.le_factorial | apply approximation_growth_bounds.Le.le_fin_card | apply approximation_growth_bounds.Le.le_sum_card_x | apply approximation_growth_bounds.Le.le_prod_card | apply approximation_growth_bounds.Le.le_option_card | apply approximation_growth_bounds.Le.le_subtype_card | apply approximation_growth_bounds.Le.le_fun_card | apply approximation_growth_bounds.Le.apply_group_element_at_index)))
  set s := Fintype.card m * Fintype.card n with hs
  refine ⟨(s + 4) * e, (approximation_growth_bounds.approximate_function (k := 2) hB₀ (by repeat' first | (apply approximation_growth_bounds.Le.mu_applied_to_base; with_reducible assumption) | (apply approximation_growth_bounds.Le.le_transitive_in_level; with_reducible assumption; decide) | (apply approximation_growth_bounds.Le.self_2; decide) | (with_reducible first | apply approximation_growth_bounds.Le.add | apply approximation_growth_bounds.Le.mul | apply approximation_growth_bounds.Le.pow | apply approximation_growth_bounds.Le.le_factorial | apply approximation_growth_bounds.Le.le_fin_card | apply approximation_growth_bounds.Le.le_sum_card_x | apply approximation_growth_bounds.Le.le_prod_card | apply approximation_growth_bounds.Le.le_option_card | apply approximation_growth_bounds.Le.le_subtype_card | apply approximation_growth_bounds.Le.le_fun_card | apply approximation_growth_bounds.Le.apply_group_element_at_index))), ?_⟩
  clear β β' h_beta_le_iterate beta_plus_one_le_iter hB₀
  intro X 𝒮 x hx hS
  choose hab E Z h_e_eq_zero h_eval_ne_prob h_indep_15 using hS
  set N : ℕ := (s + 1) * (X + 1) ^ 3 with hN
  let A : 𝒮 → m × n → ℤ := fun i k => (E i.1 i.2 : ℤ) * i.1 k.1 k.2
  let B : 𝒮 → ℤ := fun i => Z i.1 i.2
  have hasFDeriv_re_of_hasDerivAt : ∀ a (ha : a ∈ 𝒮), (E a ha : ℝ) * ∑ i, ∑ j, (a i j : ℝ) * (x i j).re = Z a ha := by
    intro a ha
    have h := congrArg Complex.re (h_indep_15 a ha)
    simpa [Complex.re_sum, Complex.mul_re] using h
  have hNX : (N + 2) ^ e ≤ (X + 2) ^ ((s + 4) * e) := by
    rw [pow_mul]
    apply Nat.pow_le_pow_left
    calc N + 2 ≤ (s + 2) * (X + 2) ^ 3 := by
          have h1 : (X + 1) ^ 3 ≤ (X + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
          have h2 : 2 ^ 3 ≤ (X + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
          have h3 := Nat.mul_le_mul_left (s + 1) h1
          rw [hN]
          nlinarith
      _ ≤ (X + 2) ^ (s + 1) * (X + 2) ^ 3 := by
          apply Nat.mul_le_mul_right
          calc s + 2 ≤ 2 ^ (s + 1) := Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := s + 1))
            _ ≤ (X + 2) ^ (s + 1) := Nat.pow_le_pow_left (by omega) _
      _ = (X + 2) ^ (s + 4) := by rw [← pow_add]
  have h_idempotent_eq : X * X ≤ N := by
    rw [hN]
    calc X * X ≤ (X + 1) ^ 3 := by nlinarith [Nat.zero_le X]
      _ ≤ (s + 1) * (X + 1) ^ 3 := Nat.le_mul_of_pos_left _ (by omega)
  have poly_sum_expr : s * (X * X * X) ≤ N := by
    rw [hN]
    apply Nat.mul_le_mul (Nat.le_succ s)
    calc X * X * X = X ^ 3 := by ring
      _ ≤ (X + 1) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have homogeneous_poly_eval_bound_galois_valuation_analytic_structure : ∀ i, |B i| ≤ N ∧ ∀ k, |A i k| ≤ N := by
    rintro ⟨a, ha⟩
    constructor
    · have hS1 : |∑ i, ∑ j, (a i j : ℝ) * (x i j).re| ≤ ∑ i : m, ∑ j : n, (X : ℝ) * X := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        rw [abs_mul]
        have hai : |(a i j : ℝ)| ≤ (X : ℝ) := by exact_mod_cast hab a ha i j
        exact mul_le_mul hai (hx i j) (abs_nonneg _) (Nat.cast_nonneg _)
      have hS2 : ∑ i : m, ∑ j : n, (X : ℝ) * X = (s : ℝ) * (X * X) := by
        simp [Finset.sum_const, hs]; ring
      have hR : |(Z a ha : ℝ)| ≤ (N : ℝ) := by
        rw [← hasFDeriv_re_of_hasDerivAt a ha, abs_mul, Nat.abs_cast]
        have hE : (E a ha : ℝ) ≤ X := by exact_mod_cast h_eval_ne_prob a ha
        calc (E a ha : ℝ) * |∑ i, ∑ j, (a i j : ℝ) * (x i j).re| ≤ (X : ℝ) * ((s : ℝ) * (X * X)) := by
              rw [← hS2]; exact mul_le_mul hE hS1 (abs_nonneg _) (Nat.cast_nonneg _)
          _ = ((s * (X * X * X) : ℕ) : ℝ) := by push_cast; ring
          _ ≤ N := by exact_mod_cast poly_sum_expr
      exact_mod_cast hR
    · intro k
      simp only [A, abs_mul, Nat.abs_cast]
      have h1 : (E a ha : ℤ) ≤ X := by exact_mod_cast h_eval_ne_prob a ha
      have h2 := hab a ha k.1 k.2
      calc (E a ha : ℤ) * |a k.1 k.2| ≤ (X : ℤ) * X :=
            mul_le_mul h1 h2 (abs_nonneg _) (Nat.cast_nonneg _)
        _ ≤ N := by exact_mod_cast h_idempotent_eq
  obtain ⟨existence_of_differentiable_determinant_function, h_solution_exists⟩ := he 𝒮 N A B homogeneous_poly_eval_bound_galois_valuation_analytic_structure
  obtain ⟨q, z', zero_character_bounded_denominator, hq, h_denom_bound, hz'⟩ := h_solution_exists ⟨fun k => (x k.1 k.2).re, by
    rintro ⟨a, ha⟩
    simp only [A, B, Fintype.sum_prod_type, Int.cast_mul, Int.cast_natCast]
    rw [← hasFDeriv_re_of_hasDerivAt a ha, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring⟩
  let U : Submodule ℚ (Matrix m n ℚ) :=
    { carrier := {w | ∀ a ∈ 𝒮, ∑ i, ∑ j, (a i j : ℚ) * w i j = 0}
      add_mem' := by
        intro u v hu boolean_component_weight a ha
        simp [mul_add, Finset.sum_add_distrib, hu a ha, boolean_component_weight a ha]
      zero_mem' := by
        intro a ha
        simp
      smul_mem' := by
        intro c u hu a ha
        have h := hu a ha
        simp only [Matrix.smul_apply, smul_eq_mul]
        calc ∑ i, ∑ j, (a i j : ℚ) * (c * u i j) = c * ∑ i, ∑ j, (a i j : ℚ) * u i j := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => ?_
              ring
          _ = 0 := by rw [h, mul_zero] }
  have c_le_x : ((N : ℤ) + 2) ^ e ≤ ((X : ℤ) + 2) ^ ((s + 4) * e) := by exact_mod_cast hNX
  have h_val_det_bounds : theta_series_lie_algebra.bounded_rational_submodule U ((X + 2) ^ ((s + 4) * e)) := by
    intro w hw
    let φ : (m × n → ℚ) →ₗ[ℚ] Matrix m n ℚ :=
      { toFun := fun y => Matrix.of fun i j => y (i, j)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hw' : (fun k : m × n => w k.1 k.2) ∈ Submodule.span ℚ
        {y | ∃ z : m × n → ℤ, (∀ k, |z k| ≤ ((N : ℤ) + 2) ^ e) ∧ (∀ i, ∑ k, A i k * z k = 0) ∧
          y = fun k => (z k : ℚ)} := by
      apply existence_of_differentiable_determinant_function
      rintro ⟨a, ha⟩
      have h : ∑ i, ∑ j, (a i j : ℚ) * w i j = 0 := hw a ha
      simp only [A, Fintype.sum_prod_type, Int.cast_mul, Int.cast_natCast, mul_assoc, ← Finset.mul_sum, h,
        mul_zero]
    have hφ : φ (fun k : m × n => w k.1 k.2) = w := by ext i j; rfl
    have h2 := Submodule.mem_map_of_mem (f := φ) hw'
    rw [← Submodule.span_image, hφ] at h2
    refine Submodule.span_mono ?_ h2
    rintro _ ⟨y, ⟨z, hzb, norm_nonneg_z, rfl⟩, rfl⟩
    refine ⟨?_, Matrix.of fun i j => z (i, j), ?_, ?_⟩
    · intro a ha
      have h := norm_nonneg_z ⟨a, ha⟩
      simp only [A, Fintype.sum_prod_type, mul_assoc, ← Finset.mul_sum] at h
      have h' := (mul_eq_zero.mp h).resolve_left (by exact_mod_cast (h_e_eq_zero a ha).ne')
      have h'' := congrArg (Int.cast : ℤ → ℚ) h'
      push_cast at h''
      exact h''
    · intro i j
      have := hzb (i, j)
      simp only [Matrix.of_apply]
      push_cast
      exact this.trans c_le_x
    · ext i j
      rfl
  refine ⟨q, fun i j => -z' (i, j), U, zero_character_bounded_denominator, hq.trans hNX, ?_, h_val_det_bounds, fun w => Iff.rfl, ?_, ?_⟩
  · intro i j
    rw [abs_neg]
    exact (h_denom_bound (i, j)).trans c_le_x
  · intro a ha
    have h1 := h_indep_15 a ha
    have h2 := congrArg (Int.cast : ℤ → ℂ) (hz' ⟨a, ha⟩)
    simp only [A, B, Fintype.sum_prod_type] at h2
    push_cast at h2
    have hE : (E a ha : ℂ) ≠ 0 := by exact_mod_cast (h_e_eq_zero a ha).ne'
    have hq' : (q : ℂ) ≠ 0 := by exact_mod_cast zero_character_bounded_denominator.ne'
    set S1 := ∑ i, ∑ j, (a i j : ℂ) * x i j with hS1
    set extended_structure_polynomial_ring_hom_triangulation := ∑ i, ∑ j, (a i j : ℂ) * (z' (i, j) : ℂ) with hS2
    have h2' : (E a ha : ℂ) * extended_structure_polynomial_ring_hom_triangulation = q * Z a ha := by
      rw [← h2, hS2, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    have hsplit : ∑ i, ∑ j, (a i j : ℂ) * (x i j + ((-z' (i, j) : ℤ) : ℂ) / (q : ℂ)) = S1 - extended_structure_polynomial_ring_hom_triangulation / q := by
      rw [hS1, hS2, Finset.sum_div, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_div, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      push_cast
      ring
    rw [hsplit]
    have key : (E a ha : ℂ) * (S1 - extended_structure_polynomial_ring_hom_triangulation / q) = 0 := by
      rw [mul_sub, ← mul_div_assoc, h1, h2']
      field_simp
      ring
    exact (mul_eq_zero.mp key).resolve_left hE
  · intro K _ _ w
    constructor
    · intro hw a ha
      refine Submodule.span_induction (p := fun w _ => ∑ i, ∑ j, (a i j : K) * w i j = 0) ?_ ?_ ?_ ?_ hw
      · rintro _ ⟨u, hu, rfl⟩
        have h : ∑ i, ∑ j, (a i j : ℚ) * u i j = 0 := hu a ha
        have h' := congrArg (Rat.cast : ℚ → K) h
        push_cast at h'
        simpa [Matrix.map_apply] using h'
      · simp
      · intro u v _ _ hu boolean_component_weight
        simp [mul_add, Finset.sum_add_distrib, hu, boolean_component_weight]
      · intro c u _ hu
        simp only [Matrix.smul_apply, smul_eq_mul]
        calc ∑ i, ∑ j, (a i j : K) * (c * u i j) = c * ∑ i, ∑ j, (a i j : K) * u i j := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => ?_
              ring
          _ = 0 := by rw [hu, mul_zero]
    · intro hw
      classical
      let b := Module.Basis.ofVectorSpace ℚ K
      let T : Finset (Module.Basis.ofVectorSpaceIndex ℚ K) :=
        Finset.univ.biUnion fun i => Finset.univ.biUnion fun j => (b.repr (w i j)).support
      have hrep : ∀ i j, w i j = ∑ l ∈ T, b l * ((b.repr (w i j) l : ℚ) : K) := by
        intro i j
        have hsub : (b.repr (w i j)).support ⊆ T := by
          intro l hl
          exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hl⟩⟩
        conv_lhs => rw [← b.linearCombination_repr (w i j)]
        rw [Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset _ hsub (fun l (c : ℚ) => c • b l) (fun l _ => zero_smul ℚ _)]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [Rat.smul_def, mul_comm]
      let v : Module.Basis.ofVectorSpaceIndex ℚ K → Matrix m n ℚ := fun l => Matrix.of fun i j => b.repr (w i j) l
      have boolean_component_weight : ∀ l, v l ∈ U := by
        intro l a ha
        have h0 : ∑ i, ∑ j, (a i j : ℚ) • w i j = 0 := by
          rw [← hw a ha]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          rw [Rat.smul_def]
          push_cast
          rfl
        have h1 := congrArg (fun y => b.repr y l) h0
        simp only [map_sum, map_smul, Finsupp.coe_finset_sum, Finset.sum_apply, Finsupp.smul_apply, smul_eq_mul,
          map_zero, Finsupp.coe_zero, Pi.zero_apply] at h1
        simpa [v] using h1
      have exists_lift_with_decomposition : w = ∑ l ∈ T, b l • (v l).map (Rat.cast : ℚ → K) := by
        ext i j
        rw [hrep i j, Matrix.sum_apply]
        refine Finset.sum_congr rfl fun l _ => ?_
        simp [v]
      rw [exists_lift_with_decomposition]
      exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨v l, boolean_component_weight l, rfl⟩)
end theta_series_lie_algebra.orthogonal_complement_main
end
section
namespace theta_series_lie_algebra.orthogonal_approximation_stability
open Matrix theta_series_lie_algebra theta_series_lie_algebra.lie_algebra_height_and_submodule theta_series_lie_algebra.matrix_entry_bounds_2 matrix_quadratic_form_bounds
theorem orthogonal_complement_integral_approximation (choice_cp_log_q_bound : matrix_quadratic_form_bounds.analytic_coordinate_subalgebra) (hA : theta_series_lie_algebra.lie_algebra_height_and_submodule.rational_orthogonal_complement_bound_lie_algebra_height_and_submodule) : theta_series_lie_algebra.lie_algebra_height_and_submodule.group_action_T_set_property := by
  intro g r m R₀ hB₀ β β' beta_plus_one_le_iter
  obtain ⟨c, h_beta_le_iterate, hc⟩ := hA (fin_g_coproduct g) (Fin r) _ (hB₀.E 1) (approximation_growth_bounds.approximate_function (k := 0) hB₀ (by repeat' first | (apply approximation_growth_bounds.Le.mu_applied_to_base; with_reducible assumption) | (apply approximation_growth_bounds.Le.le_transitive_in_level; with_reducible assumption; decide) | (apply approximation_growth_bounds.Le.self_2; decide) | (with_reducible first | apply approximation_growth_bounds.Le.add | apply approximation_growth_bounds.Le.mul | apply approximation_growth_bounds.Le.pow | apply approximation_growth_bounds.Le.le_factorial | apply approximation_growth_bounds.Le.le_fin_card | apply approximation_growth_bounds.Le.le_sum_card_x | apply approximation_growth_bounds.Le.le_prod_card | apply approximation_growth_bounds.Le.le_option_card | apply approximation_growth_bounds.Le.le_subtype_card | apply approximation_growth_bounds.Le.le_fun_card | apply approximation_growth_bounds.Le.apply_group_element_at_index))) (approximation_growth_bounds.approximate_function (k := 0) hB₀ (by repeat' first | (apply approximation_growth_bounds.Le.mu_applied_to_base; with_reducible assumption) | (apply approximation_growth_bounds.Le.le_transitive_in_level; with_reducible assumption; decide) | (apply approximation_growth_bounds.Le.self_2; decide) | (with_reducible first | apply approximation_growth_bounds.Le.add | apply approximation_growth_bounds.Le.mul | apply approximation_growth_bounds.Le.pow | apply approximation_growth_bounds.Le.le_factorial | apply approximation_growth_bounds.Le.le_fin_card | apply approximation_growth_bounds.Le.le_sum_card_x | apply approximation_growth_bounds.Le.le_prod_card | apply approximation_growth_bounds.Le.le_option_card | apply approximation_growth_bounds.Le.le_subtype_card | apply approximation_growth_bounds.Le.le_fun_card | apply approximation_growth_bounds.Le.apply_group_element_at_index)))
  rw [approximation_growth_bounds.E_add_cancel] at h_beta_le_iterate
  refine ⟨(m * r + 3 + 2 + m) * c, (approximation_growth_bounds.approximate_function (k := 4) hB₀ (by repeat' first | (apply approximation_growth_bounds.Le.mu_applied_to_base; with_reducible assumption) | (apply approximation_growth_bounds.Le.le_transitive_in_level; with_reducible assumption; decide) | (apply approximation_growth_bounds.Le.self_2; decide) | (with_reducible first | apply approximation_growth_bounds.Le.add | apply approximation_growth_bounds.Le.mul | apply approximation_growth_bounds.Le.pow | apply approximation_growth_bounds.Le.le_factorial | apply approximation_growth_bounds.Le.le_fin_card | apply approximation_growth_bounds.Le.le_sum_card_x | apply approximation_growth_bounds.Le.le_prod_card | apply approximation_growth_bounds.Le.le_option_card | apply approximation_growth_bounds.Le.le_subtype_card | apply approximation_growth_bounds.Le.le_fun_card | apply approximation_growth_bounds.Le.apply_group_element_at_index))), fun τ hτ v ψ D X boolean_component_weight hψ hE hR => ?_⟩
  clear β β' h_beta_le_iterate beta_plus_one_le_iter hB₀
  have hasFDeriv_re_of_hasDerivAt := fun b => linear_combination_real_formula ψ D (fun l => (hψ l).1) b v
  generalize (of fun p : Fin (m * r) => (D p.divNat : ℝ)⁻¹ • toR (omega_is_good (ψ p.divNat)) *ᵥ vᵀ p.modNat)ᵀ = V at hR hasFDeriv_re_of_hasDerivAt
  obtain ⟨B, hB⟩ : ∃ B, B = {b : Fin (m * r) → ℤ | (∀ j, |(b j : ℝ)| ≤ X) ∧ ∃ (e : ℕ) (a : fin_g_coproduct g → ℤ), 0 < e ∧ (e : ℝ) ≤ X ∧
    e • (V *ᵥ fun j => (b j : ℝ)) = fun i => (a i : ℝ)} := ⟨_, rfl⟩
  obtain ⟨q, z, U, q0, q_bracket_bound, integer_matrix_one, beta_representation_prop, derivation_integrality, submonoid_of_integrality, non_integer_endomorphism_implies_property⟩ := hc (m * r * (X * ((X + 2) ^ m * X)) + X + 1)
    {a | ∃ b ∈ B, ∃ i, a = matrix_entry_from_coefficients ψ D b i} (real_cast_bound_at_level v) (fun i j => (boolean_component_weight i j).trans (by exact_mod_cast Nat.le_add_left 1 _)) (by
      rintro _ ⟨b, hb, i, rfl⟩
      rw [hB] at hb
      obtain ⟨bound_iterated, e, a, e0, e1, e2⟩ := hb
      have g_inverse_lipschitz : e ≤ X := by exact_mod_cast e1
      refine ⟨fun k j => (matrix_entry_bound_matrix_entry_bounds ψ D b i (fun p => by exact_mod_cast bound_iterated p) (fun l => (hψ l).2.2.2) (fun l => (hψ l).2.1)
        k j).trans ?_, e, (∏ l, D l : ℕ) * a i, e0, by omega, ?_⟩
      · push_cast
        linarith [Int.natCast_nonneg X]
      · have h1 : (e : ℝ) * ∑ k, ∑ j, ((matrix_entry_from_coefficients ψ D b i k j : ℤ) : ℝ) * v k j = (∏ l, D l : ℕ) * (a i : ℝ) := by
          rw [matrix_entry_sum_eq_linear_combination, hasFDeriv_re_of_hasDerivAt, mul_left_comm, ← congrFun e2 i, Pi.smul_apply, nsmul_eq_mul]
        have h2 := congrArg Complex.ofReal h1
        simp only [real_cast_bound_at_level, map_apply]
        push_cast at h2 ⊢
        exact h2)
  have hb : (m * r * (X * ((X + 2) ^ m * X)) + X + 1 + 2) ^ c ≤ (X + 2) ^ ((m * r + 3 + 2 + m) * c) := by
    rw [pow_mul, pow_add _ _ m]
    exact Nat.pow_le_pow_left (power_bound_from_linear _ _ _ (Nat.one_le_pow _ _ (by omega))) _
  have hU : ∀ w, w ∈ U ↔ ∀ b ∈ B, ∀ i, linear_combination_eval_matrix_entry_bounds ψ D b w i = 0 := fun w => (derivation_integrality w).trans
    ⟨fun h b hb i => (matrix_entry_sum_eq_linear_combination ψ D b w i).symm.trans (h _ ⟨b, hb, i, rfl⟩), by
      rintro h _ ⟨b, hb, i, rfl⟩
      exact (matrix_entry_sum_eq_linear_combination ψ D b w i).trans (h b hb i)⟩
  refine ⟨q, z, U, q0, q_bracket_bound.trans hb, fun i j => (integer_matrix_one i j).trans (by exact_mod_cast hb), bound_matrix_monotone beta_representation_prop hb, fun a ha w hw => ?_,
    (non_integer_endomorphism_implies_property ℝ _).2 fun a ha => ?_, fun φ hφ ⟨b, hb⟩ w hw => ?_⟩
  · obtain ⟨𝔷, h1, h2⟩ := (choice_cp_log_q_bound g).2.2.2.1 (Set.range fun l => omega_is_good (ψ l))
    have h3 := (h1 a).1 (((choice_cp_log_q_bound g).2.2.2.2 τ hτ).2 𝔷 ((h2 _).2 (by
      rintro _ ⟨l, rfl⟩
      have : -cast_to_complex τ * toR (omega_is_good (ψ l)) = toR (omega_is_good (ψ l)) * -cast_to_complex τ := (hψ l).2.2.1
      rwa [neg_mul, mul_neg, neg_inj] at this)) ha)
    refine (hU _).2 fun b hb i => ?_
    rw [linear_combination_left_mult ψ D b a fun l => h3 _ ⟨l, rfl⟩]
    exact Finset.sum_eq_zero fun i' _ => by rw [(hU w).1 hw b hb, mul_zero]
  · have h1 := submonoid_of_integrality a ha
    have h2 : ∀ i j, (v + map_to_real_x (scale_integer_matrix q z)) i j = v i j + z i j / q := fun i j => by
      simp [map_to_real_x, scale_integer_matrix, div_eq_inv_mul]
    simp only [real_cast_bound_at_level, map_apply] at h1
    simp only [h2]
    exact_mod_cast h1
  · choose t ht using fun j => (Submodule.mem_span_range_iff_exists_fun ℚ).1 (hE (hφ j))
    have h1 : ∀ j i k, φ j i k = ∑ l, t j l * (ψ l i k : ℚ) := fun j i k => by
      rw [← ht j, Matrix.sum_apply]
      rfl
    obtain ⟨N, triangular_action_conditions, n, hn⟩ := common_denominator_for_rationals fun p : Fin (m * r) => t p.modNat p.divNat * D p.divNat
    obtain ⟨e, e0, a, ha⟩ := common_denominator_for_rationals fun i => N * b i
    have P0 : (∏ l, D l) ≠ 0 := Finset.prod_ne_zero_iff.2 fun l _ => (hψ l).1.ne'
    obtain ⟨s, s0, hs⟩ := hR n ⟨e, a, e0, funext fun i => by
      have h2 : ∑ j, ∑ k, ((φ j i k : ℚ) : ℝ) * v k j = b i := by
        rw [← congrFun hb i, Finset.sum_apply]
        rfl
      have h3 := (hasFDeriv_re_of_hasDerivAt n i).symm.trans (linear_combination_rational_scaling ψ D φ t h1 N n hn v i)
      rw [h2, mul_assoc, mul_left_comm] at h3
      rw [Pi.smul_apply, nsmul_eq_mul, mul_left_cancel₀ (Nat.cast_ne_zero.2 P0) h3]
      exact_mod_cast ha i⟩
    rw [← hB] at hs
    funext i
    have h2 : ∀ x ∈ Submodule.span ℤ B, linear_combination_eval_matrix_entry_bounds ψ D x w i = 0 := fun x hx => by
      induction hx using Submodule.span_induction with
      | mem x hx => exact (hU w).1 hw x hx i
      | zero => simp [linear_combination_eval_matrix_entry_bounds]
      | add _ _ _ _ p p' => rw [linear_combination_additive, p, p', add_zero]
      | smul _ _ _ p => rw [linear_combination_smul, p, mul_zero]
    have h3 := h2 _ hs
    rw [linear_combination_smul, linear_combination_rational_scaling ψ D φ t h1 N n hn w i] at h3
    rw [Finset.sum_apply]
    exact (mul_eq_zero.1 ((mul_eq_zero.1 h3).resolve_left (Int.cast_ne_zero.2 s0))).resolve_left
      (mul_ne_zero (Nat.cast_ne_zero.2 triangular_action_conditions.ne') (Nat.cast_ne_zero.2 P0))
end theta_series_lie_algebra.orthogonal_approximation_stability
end
section
namespace theta_series_lie_algebra.matrix_entry_bounds_2
open Matrix theta_series_lie_algebra theta_series_lie_algebra.lie_algebra_height_and_submodule matrix_quadratic_form_bounds
open theta_series_lie_algebra.height_bounds_and_theta_series_approximation (automorphic_data_structure_automorphic_equivariance_bounds)
theorem property_from_matrix_entry_bounds (hA : theta_series_lie_algebra.lie_algebra_height_and_submodule.rational_orthogonal_complement_bound_lie_algebra_height_and_submodule) : theta_series_lie_algebra.lie_algebra_height_and_submodule.submodule_character_bound := by
  intro g r R₀ hB₀ β β'
  obtain ⟨combined_param, h_beta_le_iterate, hermitian_matrix_eq⟩ := hA (Fin r) (Fin r) _ (hB₀.E 1) (approximation_growth_bounds.approximate_function (k := 0) hB₀ (by repeat' first | (apply approximation_growth_bounds.Le.mu_applied_to_base; with_reducible assumption) | (apply approximation_growth_bounds.Le.le_transitive_in_level; with_reducible assumption; decide) | (apply approximation_growth_bounds.Le.self_2; decide) | (with_reducible first | apply approximation_growth_bounds.Le.add | apply approximation_growth_bounds.Le.mul | apply approximation_growth_bounds.Le.pow | apply approximation_growth_bounds.Le.le_factorial | apply approximation_growth_bounds.Le.le_fin_card | apply approximation_growth_bounds.Le.le_sum_card_x | apply approximation_growth_bounds.Le.le_prod_card | apply approximation_growth_bounds.Le.le_option_card | apply approximation_growth_bounds.Le.le_subtype_card | apply approximation_growth_bounds.Le.le_fun_card | apply approximation_growth_bounds.Le.apply_group_element_at_index))) (approximation_growth_bounds.approximate_function (k := 0) hB₀ (by repeat' first | (apply approximation_growth_bounds.Le.mu_applied_to_base; with_reducible assumption) | (apply approximation_growth_bounds.Le.le_transitive_in_level; with_reducible assumption; decide) | (apply approximation_growth_bounds.Le.self_2; decide) | (with_reducible first | apply approximation_growth_bounds.Le.add | apply approximation_growth_bounds.Le.mul | apply approximation_growth_bounds.Le.pow | apply approximation_growth_bounds.Le.le_factorial | apply approximation_growth_bounds.Le.le_fin_card | apply approximation_growth_bounds.Le.le_sum_card_x | apply approximation_growth_bounds.Le.le_prod_card | apply approximation_growth_bounds.Le.le_option_card | apply approximation_growth_bounds.Le.le_subtype_card | apply approximation_growth_bounds.Le.le_fun_card | apply approximation_growth_bounds.Le.apply_group_element_at_index)))
  rw [approximation_growth_bounds.E_add_cancel] at h_beta_le_iterate
  obtain ⟨m₀, hm₀⟩ : ∃ m₀ : ℕ, m₀ = Fintype.card (fin_g_coproduct g) := ⟨_, rfl⟩
  obtain ⟨k₁, hk₁⟩ : ∃ k₁ : ℕ, k₁ = 2 * m₀ * m₀ + 3 + 2 := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ℕ, c = (r * r + 3 + 2 + k₁ * combined_param) * combined_param + k₁ * combined_param := ⟨_, rfl⟩
  refine ⟨c, approximation_growth_bounds.approximate_function (k := 4) hB₀ (by rw [hc, hk₁, hm₀]; repeat' first | (apply approximation_growth_bounds.Le.mu_applied_to_base; with_reducible assumption) | (apply approximation_growth_bounds.Le.le_transitive_in_level; with_reducible assumption; decide) | (apply approximation_growth_bounds.Le.self_2; decide) | (with_reducible first | apply approximation_growth_bounds.Le.add | apply approximation_growth_bounds.Le.mul | apply approximation_growth_bounds.Le.pow | apply approximation_growth_bounds.Le.le_factorial | apply approximation_growth_bounds.Le.le_fin_card | apply approximation_growth_bounds.Le.le_sum_card_x | apply approximation_growth_bounds.Le.le_prod_card | apply approximation_growth_bounds.Le.le_option_card | apply approximation_growth_bounds.Le.le_subtype_card | apply approximation_growth_bounds.Le.le_fun_card | apply approximation_growth_bounds.Le.apply_group_element_at_index)), ?_⟩
  clear β β' h_beta_le_iterate hB₀
  intro U X hU
  obtain ⟨X₁, hX₁⟩ : ∃ X₁ : ℕ, X₁ = 2 * (m₀ * (m₀ * X * X)) + 1 := ⟨_, rfl⟩
  have h_x1_ge_one : 1 ≤ X₁ := by rw [hX₁]; exact Nat.le_add_left 1 _
  let S₀ : Set (Matrix (Fin r) (Fin r) ℤ) := {a | (∃ B B' : theta_series_lie_algebra.is_product_function g r ℤ, B.map (Int.cast : ℤ → ℚ) ∈ U ∧
      B'.map (Int.cast : ℤ → ℚ) ∈ U ∧ (∀ i j, |B i j| ≤ X) ∧ (∀ i j, |B' i j| ≤ X) ∧ a = commutator_form_matrix B B') ∨
      ∃ i j, a = sc_from_ack i j}
  have h_regulator_bound : ∀ a ∈ S₀, ∀ i j, |a i j| ≤ (X₁ : ℤ) := by
    rintro a (⟨B, B', -, -, hB, hB', rfl⟩ | ⟨i', j', rfl⟩) i j
    · have left_kernel_of_one_minus_eps : ∀ i j, |J (Fin g) ℤ i j| ≤ 1 := all_ones_entry_bounded
      have h1 := matrix_product_entry_bound_matrix_entry_bounds (B'ᵀ * J (Fin g) ℤ) B _ (X : ℤ)
        (matrix_product_entry_bound_matrix_entry_bounds B'ᵀ (J (Fin g) ℤ) (X : ℤ) 1 (fun i j => hB' j i) left_kernel_of_one_minus_eps) hB i j
      have h2 := matrix_product_entry_bound_matrix_entry_bounds (Bᵀ * J (Fin g) ℤ) B' _ (X : ℤ)
        (matrix_product_entry_bound_matrix_entry_bounds Bᵀ (J (Fin g) ℤ) (X : ℤ) 1 (fun i j => hB j i) left_kernel_of_one_minus_eps) hB' i j
      rw [← hm₀] at h1 h2
      simp only [mul_one] at h1 h2
      have : (X₁ : ℤ) = 2 * ((m₀ : ℤ) * ((m₀ : ℤ) * (X : ℤ) * X)) + 1 := by rw [hX₁]; push_cast; ring
      rw [this, commutator_form_matrix, Matrix.sub_apply]
      rw [abs_le] at h1 h2 ⊢
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    · exact antisym_unit_entry_bounded i' j' i j (by exact_mod_cast h_x1_ge_one)
  obtain ⟨-, -, W, -, -, -, h_key_estimate, hW, -, -⟩ := hermitian_matrix_eq X₁ S₀ 0 (fun i j => by simp) fun a ha =>
    ⟨h_regulator_bound a ha, 1, 0, one_pos, h_x1_ge_one, by simp⟩
  have h_vanishing_ext : ∀ χ' : Matrix (Fin r) (Fin r) ℤ, χ'.map (Int.cast : ℤ → ℚ) ∈ W → is_orthogonal_family χ' U := by
    intro χ' hχ'
    rw [hW] at hχ'
    have hsym : χ'.IsSymm := Matrix.IsSymm.ext fun i j => by
      have h := hχ' (sc_from_ack i j) (Or.inr ⟨i, j, rfl⟩)
      rw [antisym_unit_contraction_gives_difference] at h
      simp only [Matrix.map_apply] at h
      exact_mod_cast (sub_eq_zero.mp h).symm
    refine ⟨hsym, ?_⟩
    have hgen : ∀ w ∈ {A ∈ U | ∃ B : theta_series_lie_algebra.is_product_function g r ℤ, (∀ i j, |B i j| ≤ X) ∧ B.map (Int.cast : ℤ → ℚ) = A},
        ∀ w' ∈ {A ∈ U | ∃ B : theta_series_lie_algebra.is_product_function g r ℤ, (∀ i j, |B i j| ≤ X) ∧ B.map (Int.cast : ℤ → ℚ) = A},
        (χ'.map (Int.cast : ℤ → ℚ) * make_tuple w w').trace = 0 := by
      rintro _ ⟨hw, B, hB, rfl⟩ _ ⟨hw', B', hB', rfl⟩
      rw [← commutator_form_cast_compat, int_symm_trace_product_cast _ hsym]
      have h := hχ' (commutator_form_matrix B B') (Or.inl ⟨B, B', hw, hw', hB, hB', rfl⟩)
      simp only [Matrix.map_apply] at h ⊢
      exact (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _).trans h
    exact fun w hw w' hw' => trace_orthogonality_span _ _ hgen w (hU hw) w' (hU hw')
  obtain ⟨χ, hχ, h_deformation⟩ := height_bind_le W h_key_estimate
  have all_chars_symmetric : ∀ l, (χ l).IsSymm := fun l => (h_vanishing_ext _ (hχ l).1).1
  have x1_pow_le_x_pow : (X₁ + 2) ^ combined_param ≤ (X + 2) ^ (k₁ * combined_param) := by
    rw [pow_mul]
    refine Nat.pow_le_pow_left ?_ combined_param
    rw [hX₁, hk₁]; exact nat_plus_one_le_pow_of_two_le m₀ X
  refine ⟨χ, fun l => ⟨h_vanishing_ext _ (hχ l).1, fun i j => ?_⟩, ?_⟩
  · have h1 := (hχ l).2 i j
    have h2 : (X₁ + 2) ^ combined_param ≤ (X + 2) ^ c :=
      x1_pow_le_x_pow.trans (Nat.pow_le_pow_right (by omega) (by rw [hc]; exact Nat.le_add_left _ _))
    calc |χ l i j| ≤ (((X₁ + 2) ^ combined_param : ℕ) : ℤ) := h1
      _ ≤ (((X + 2) ^ c : ℕ) : ℤ) := by exact_mod_cast h2
      _ = ((X : ℤ) + 2) ^ c := by push_cast; ring
  intro s Y n hn h_sep hs hXY hsY polynomial_evaluation_main_result
  obtain ⟨N₁, hN₁⟩ : ∃ N₁ : ℕ, N₁ = (X₁ + 2) ^ combined_param := ⟨_, rfl⟩
  obtain ⟨X₂, hX₂⟩ : ∃ X₂ : ℕ, X₂ = r * r * (Y * N₁) + Y * Y + Y + 1 := ⟨_, rfl⟩
  have h_x2_ge_one : 1 ≤ X₂ := by rw [hX₂]; exact Nat.le_add_left 1 _
  have h_leq_2 : Y ≤ X₂ := by
    rw [hX₂]; exact (Nat.le_add_left Y _).trans (Nat.le_add_right _ 1)
  let S : Set (Matrix (Fin r) (Fin r) ℤ) := {A | (∃ b : Fin (r * r) → ℤ, (∀ j, |(b j : ℝ)| ≤ Y) ∧
      (∃ (e : ℕ) (a : Unit → ℤ), 0 < e ∧ (e : ℝ) ≤ Y ∧
        e • ((replicateRow Unit fun l => (n : ℂ) * ((χ l).map Int.cast * s).trace) *ᵥ fun j => (b j : ℂ)) =
          fun i => (a i : ℂ)) ∧ A = ∑ l, b l • χ l) ∨ ∃ i j, A = sc_from_ack i j}
  have hS : ∀ A ∈ S, ∀ i j, |A i j| ≤ (X₂ : ℤ) := by
    rintro A (⟨b, hb, -, rfl⟩ | ⟨i', j', rfl⟩) i j
    · have h := bound_linear_combination_matrix_entry b χ (Y : ℤ) (N₁ : ℤ) (fun l => by exact_mod_cast hb l)
        (fun l i j => by rw [hN₁]; exact_mod_cast (hχ l).2 i j) i j
      have : ((r * r : ℕ) : ℤ) * ((Y : ℤ) * N₁) ≤ X₂ := by
        exact_mod_cast (show r * r * (Y * N₁) ≤ X₂ by
          rw [hX₂]; exact ((Nat.le_add_right _ (Y * Y)).trans (Nat.le_add_right _ Y)).trans (Nat.le_add_right _ 1))
      exact h.trans this
    · exact antisym_unit_entry_bounded i' j' i j (by exact_mod_cast h_x2_ge_one)
  have h_house_bound_13 : ∀ A ∈ S, ∃ (e : ℕ) (z : ℤ), 0 < e ∧ e ≤ X₂ ∧ (e : ℂ) * ∑ i, ∑ j, (A i j : ℂ) * s i j = z := by
    rintro A (⟨b, -, ⟨e, a, he, ramification_idx_eq, h_remainder_9⟩, rfl⟩ | ⟨i, j, rfl⟩)
    · refine ⟨e * n, a (), Nat.mul_pos he hn, ?_, ?_⟩
      · have h_e_le_y : e ≤ Y := by exact_mod_cast ramification_idx_eq
        calc e * n ≤ Y * Y := Nat.mul_le_mul h_e_le_y h_sep
          _ ≤ X₂ := by
            rw [hX₂]; exact ((Nat.le_add_left _ _).trans (Nat.le_add_right _ Y)).trans (Nat.le_add_right _ 1)
      · have h := congrFun h_remainder_9 ()
        simp only [Pi.smul_apply, nsmul_eq_mul, Matrix.mulVec, dotProduct, Matrix.replicateRow_apply] at h
        rw [inner_product_linear_combination_swap, ← h]
        push_cast
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [int_symm_trace_product_cast _ (all_chars_symmetric l)]
        ring
    · exact ⟨1, 0, one_pos, h_x2_ge_one, by rw [antisym_unit_contraction_gives_difference, symm_matrix_entry_swap hs i j]; simp⟩
  obtain ⟨q, z, L, hq, hqb, hzb, h_q_bound_4, hL, log_height_upper_bound_height_bounds_and_monotonicity, hK⟩ := hermitian_matrix_eq X₂ S s
    (fun i j => (hsY i j).trans (by exact_mod_cast h_leq_2)) (fun A hA => ⟨hS A hA, h_house_bound_13 A hA⟩)
  have h_power_inequality : (X₂ + 2) ^ combined_param ≤ (Y + 2) ^ c := by
    have hN1 : 1 ≤ N₁ := by rw [hN₁]; exact Nat.one_le_pow _ _ (by omega)
    have h_card_bijection : N₁ ≤ (Y + 2) ^ (k₁ * combined_param) := by
      rw [hN₁]; exact x1_pow_le_x_pow.trans (Nat.pow_le_pow_left (by omega) _)
    have h1 : X₂ + 2 ≤ (Y + 2) ^ (r * r + 3 + 2 + k₁ * combined_param) := by
      rw [pow_add, hX₂]
      exact (pow_le_pow_bound (r * r) Y N₁ hN1).trans (Nat.mul_le_mul le_rfl h_card_bijection)
    calc (X₂ + 2) ^ combined_param ≤ ((Y + 2) ^ (r * r + 3 + 2 + k₁ * combined_param)) ^ combined_param := Nat.pow_le_pow_left h1 combined_param
      _ = (Y + 2) ^ ((r * r + 3 + 2 + k₁ * combined_param) * combined_param) := by rw [← pow_mul]
      _ ≤ (Y + 2) ^ c := Nat.pow_le_pow_right (by omega) (by rw [hc]; exact Nat.le_add_right _ _)
  have zero_character_bounded_denominator : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have h_symm_x : ∀ i j, z j i = z i j := by
    intro i j
    have h := log_height_upper_bound_height_bounds_and_monotonicity (sc_from_ack i j) (Or.inr ⟨i, j, rfl⟩)
    have h' : s i j + (z i j : ℂ) / q - (s j i + (z j i : ℂ) / q) = 0 :=
      (antisym_unit_contraction_gives_difference (R := ℂ) i j (fun a b => s a b + (z a b : ℂ) / q)).symm.trans h
    rw [symm_matrix_entry_swap hs i j] at h'
    have h'' : (z i j : ℂ) / q = z j i / q := by linear_combination h'
    rw [div_left_inj' zero_character_bounded_denominator] at h''
    exact_mod_cast h''.symm
  refine ⟨q, z, L, hq, hqb.trans h_power_inequality, fun i j => (hzb i j).trans (by exact_mod_cast h_power_inequality),
    bound_matrix_monotone h_q_bound_4 h_power_inequality, ?_, ?_, ?_, ?_, ?_⟩
  · exact Matrix.IsSymm.ext fun i j => by simp only [scale_integer_matrix, Matrix.smul_apply, Matrix.map_apply, h_symm_x i j]
  · intro S' hS'
    exact Matrix.IsSymm.ext fun i j => by
      have h := (hL S').1 hS' (sc_from_ack i j) (Or.inr ⟨i, j, rfl⟩)
      rw [antisym_unit_contraction_gives_difference] at h
      exact (sub_eq_zero.mp h).symm
  · intro w hw w' hw'
    refine (hL _).2 ?_
    rintro a (⟨b, -, -, rfl⟩ | ⟨i, j, rfl⟩)
    · rw [inner_product_linear_combination_swap]
      exact Finset.sum_eq_zero fun l _ => by
        rw [← int_symm_trace_product_cast _ (all_chars_symmetric l), (h_vanishing_ext _ (hχ l).1).2 w hw w' hw', mul_zero]
    · rw [antisym_unit_contraction_gives_difference, symm_matrix_entry_swap (bracket_is_symmetric w w') i j, sub_self]
  · have matrix_eq_entrywise : ∀ i j, (s + real_cast_bound_at_level (map_to_real_x (scale_integer_matrix q z))) i j = s i j + (z i j : ℂ) / q := fun i j => by
      simp [real_cast_bound_at_level, map_to_real_x, scale_integer_matrix, div_eq_inv_mul]
    refine (hK ℂ _).2 fun a ha => ?_
    simp only [matrix_eq_entrywise]
    exact log_height_upper_bound_height_bounds_and_monotonicity a ha
  · rintro χ' hP ⟨β, hβ⟩ S' hS'
    have hW' : χ'.map (Int.cast : ℤ → ℚ) ∈ W := by
      rw [hW]
      rintro a (⟨B, B', hw, hw', -, -, rfl⟩ | ⟨i, j, rfl⟩)
      · have := hP.2 _ hw _ hw'
        rw [← commutator_form_cast_compat, int_symm_trace_product_cast _ hP.1] at this
        simp only [Matrix.map_apply] at this ⊢
        exact (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _).trans this
      · rw [antisym_unit_contraction_gives_difference]; simp only [Matrix.map_apply]; rw [symm_matrix_entry_swap hP.1 i j]; simp
    obtain ⟨t, ht⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 (h_deformation hW')
    obtain ⟨N, hN, m, hm⟩ := rational_finite_set_common_denominator t
    have chi_sum_eq : ∀ i j, ∑ l, m l * χ l i j = (N : ℤ) * χ' i j := by
      intro i j
      have := congrFun (congrFun ht i) j
      simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul] at this
      have h2 : ((∑ l, m l * χ l i j : ℤ) : ℚ) = ((N * χ' i j : ℤ) : ℚ) := by
        push_cast
        simp only [← hm, mul_assoc, ← Finset.mul_sum, this]
      exact_mod_cast h2
    have h_p_divides : ∀ (R : Type) [CommRing R] (i j : Fin r),
        (((∑ l, m l • χ l) i j : ℤ) : R) = (N : R) * (χ' i j : R) := by
      intro R _ i j
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      rw [chi_sum_eq i j]; push_cast; ring
    have key : ∑ l, (m l : ℂ) * ((χ l).map Int.cast * s).trace = (N : ℂ) * β := by
      have e1 : ∀ l, ((χ l).map (Int.cast : ℤ → ℂ) * s).trace = ∑ i, ∑ j, (χ l i j : ℂ) * s i j :=
        fun l => int_symm_trace_product_cast _ (all_chars_symmetric l) s
      simp only [e1]
      rw [← inner_product_linear_combination_swap m χ s, ← hβ, int_symm_trace_product_cast _ hP.1, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [h_p_divides ℂ i j, mul_assoc]
    obtain ⟨q', hq', hmem⟩ := polynomial_evaluation_main_result m (by
      refine ⟨β.den, fun _ => n * N * β.num, β.den_pos, ?_⟩
      funext u
      simp only [Pi.smul_apply, nsmul_eq_mul, Matrix.mulVec, dotProduct, Matrix.replicateRow_apply]
      have e2 : ∑ x, (n : ℂ) * ((χ x).map Int.cast * s).trace * (m x : ℂ) =
          n * ∑ x, (m x : ℂ) * ((χ x).map Int.cast * s).trace := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring
      rw [e2, key]
      have hb : ((β * β.den : ℚ) : ℂ) = ((β.num : ℚ) : ℂ) := by rw [Rat.mul_den_eq_num]
      push_cast at hb ⊢
      linear_combination ((n : ℂ) * N) * hb)
    have hz : ∑ l, (((q' • m) l : ℤ) : ℚ) * ∑ i, ∑ j, (χ l i j : ℚ) * S' i j = 0 :=
      Submodule.span_induction (p := fun x _ => ∑ l, ((x l : ℤ) : ℚ) * ∑ i, ∑ j, (χ l i j : ℚ) * S' i j = 0)
        (fun x hx => by
          obtain ⟨hxb, e, a, he, ramification_idx_eq, h_remainder_9⟩ := hx
          rw [← inner_product_linear_combination_swap x χ S']
          exact (hL S').1 hS' _ (Or.inl ⟨x, hxb, ⟨e, a, he, ramification_idx_eq, h_remainder_9⟩, rfl⟩))
        (by simp)
        (fun x y _ _ hx hy => by
          simp only [Pi.add_apply, Int.cast_add, add_mul, Finset.sum_add_distrib, hx, hy, add_zero])
        (fun c x _ hx => by
          simp only [Pi.smul_apply, smul_eq_mul, Int.cast_mul, mul_assoc, ← Finset.mul_sum, hx, mul_zero])
        hmem
    simp only [Pi.smul_apply, smul_eq_mul, Int.cast_mul, mul_assoc, ← Finset.mul_sum] at hz
    rw [← inner_product_linear_combination_swap m χ S'] at hz
    simp only [h_p_divides ℚ] at hz
    rw [int_symm_trace_product_cast _ hP.1]
    simp only [mul_assoc, ← Finset.mul_sum] at hz
    rcases mul_eq_zero.1 hz with h | h
    · exact absurd (by exact_mod_cast h) hq'
    rcases mul_eq_zero.1 h with h | h
    · exact absurd (by exact_mod_cast h) hN.ne'
    exact h
end theta_series_lie_algebra.matrix_entry_bounds_2
end
section
namespace theta_series_lie_algebra.lie_algebra_height_and_submodule
open Matrix matrix_quadratic_form_bounds
theorem matrix_kernel_span_bound (bounded_integer_linear_systems_result : derivation_eval_structure.linear_systems_statement) (κ : Type) [Fintype κ] (k : ℕ) {R₀ : ℕ} (hB₀ : approximation_growth_bounds.growth_param_conditions R₀)
    (β : Fintype.card κ ≤ R₀) (β' : k ≤ R₀) : ∃ c, c ≤ approximation_growth_bounds.E 2 R₀ ∧ ∀ (ε : Type) (X : ℕ) (A : Matrix ε κ ℚ), bounded_rational_matrix_lie_algebra_height_and_submodule X k A →
    ∀ x, A *ᵥ x = 0 → x ∈ Submodule.span ℚ {y | A *ᵥ y = 0 ∧ ∀ i, ∃ z : ℤ, |z| ≤ (X + 2) ^ c ∧ (z : ℚ) = y i} := by
  obtain ⟨e, h_beta_le_iterate, he⟩ := bounded_integer_linear_systems_result κ R₀ hB₀ β
  refine ⟨(k + 2) * e, (approximation_growth_bounds.approximate_function (k := 1) hB₀ (by repeat' first | (apply approximation_growth_bounds.Le.mu_applied_to_base; with_reducible assumption) | (apply approximation_growth_bounds.Le.le_transitive_in_level; with_reducible assumption; decide) | (apply approximation_growth_bounds.Le.self_2; decide) | (with_reducible first | apply approximation_growth_bounds.Le.add | apply approximation_growth_bounds.Le.mul | apply approximation_growth_bounds.Le.pow | apply approximation_growth_bounds.Le.le_factorial | apply approximation_growth_bounds.Le.le_fin_card | apply approximation_growth_bounds.Le.le_sum_card_x | apply approximation_growth_bounds.Le.le_prod_card | apply approximation_growth_bounds.Le.le_option_card | apply approximation_growth_bounds.Le.le_subtype_card | apply approximation_growth_bounds.Le.le_fun_card | apply approximation_growth_bounds.Le.apply_group_element_at_index))), fun ε X A hA x hx => ?_⟩
  clear β β' h_beta_le_iterate hB₀
  choose B h1 h2 using hA
  refine Submodule.span_mono ?_ ((he ε ((X + 2) ^ k) B 0 fun i => ⟨abs_zero.trans_le (Int.natCast_nonneg _),
    fun j => by exact_mod_cast h1 i j⟩).1 x
    fun i => by simp only [h2]; exact congrFun hx i)
  rintro _ ⟨z, h3, h4, rfl⟩
  refine ⟨funext fun i => ?_, fun i => ⟨z i, (h3 i).trans ?_, rfl⟩⟩
  · simp only [mulVec, dotProduct, ← h2, Pi.zero_apply]
    exact_mod_cast h4 i
  · rw [pow_mul]
    refine pow_le_pow_left₀ (by positivity) ?_ e
    have h5 : (1 : ℤ) ≤ (X + 2) ^ k := one_le_pow₀ (by omega)
    have reduction_coordinate_height_dichotomy : (3 : ℤ) ≤ (X + 2) ^ 2 := by nlinarith [Int.natCast_nonneg X]
    push_cast
    rw [pow_add]
    nlinarith
theorem submodule_element_span_bound (bounded_integer_linear_systems_result : derivation_eval_structure.linear_systems_statement) (g r : ℕ) {R₀ : ℕ} (hB₀ : approximation_growth_bounds.growth_param_conditions R₀)
    (h_beta_3 : g ≤ R₀) (β' : r ≤ R₀) : ∃ c, c ≤ approximation_growth_bounds.E 4 R₀ ∧ ∀ (𝔩 : Submodule ℚ (matrix_over g ℚ)) (U : Submodule ℚ (theta_series_lie_algebra.is_product_function g r ℚ)) (X : ℕ),
    bounded_rational_submodule 𝔩 X → bounded_rational_submodule U X → ∀ a ∈ 𝔩, anti_commutes_with_J a → (∀ w ∈ U, a * w ∈ U) →
      a ∈ Submodule.span ℚ {a | (a ∈ 𝔩 ∧ anti_commutes_with_J a ∧ ∀ w ∈ U, a * w ∈ U) ∧ bounded_rational_matrix_lie_algebra_height_and_submodule X c a} := by
  obtain ⟨c, h_beta_le_iterate, hc⟩ := matrix_kernel_span_bound bounded_integer_linear_systems_result (Fin (Module.finrank ℚ (matrix_over g ℚ)) ⊕
    Fin (Module.finrank ℚ (theta_series_lie_algebra.is_product_function g r ℚ)) × Fin (Module.finrank ℚ (theta_series_lie_algebra.is_product_function g r ℚ))) (Fintype.card (fin_g_coproduct g) + 3) (hB₀.E 1) (approximation_growth_bounds.approximate_function (k := 0) hB₀ (by repeat' first | (apply approximation_growth_bounds.Le.mu_applied_to_base; with_reducible assumption) | (apply approximation_growth_bounds.Le.le_transitive_in_level; with_reducible assumption; decide) | (apply approximation_growth_bounds.Le.self_2; decide) | (with_reducible first | apply approximation_growth_bounds.Le.add | apply approximation_growth_bounds.Le.mul | apply approximation_growth_bounds.Le.pow | apply approximation_growth_bounds.Le.le_factorial | apply approximation_growth_bounds.Le.le_fin_card | apply approximation_growth_bounds.Le.le_sum_card_x | apply approximation_growth_bounds.Le.le_prod_card | apply approximation_growth_bounds.Le.le_option_card | apply approximation_growth_bounds.Le.le_subtype_card | apply approximation_growth_bounds.Le.le_fun_card | apply approximation_growth_bounds.Le.apply_group_element_at_index))) (approximation_growth_bounds.approximate_function (k := 0) hB₀ (by repeat' first | (apply approximation_growth_bounds.Le.mu_applied_to_base; with_reducible assumption) | (apply approximation_growth_bounds.Le.le_transitive_in_level; with_reducible assumption; decide) | (apply approximation_growth_bounds.Le.self_2; decide) | (with_reducible first | apply approximation_growth_bounds.Le.add | apply approximation_growth_bounds.Le.mul | apply approximation_growth_bounds.Le.pow | apply approximation_growth_bounds.Le.le_factorial | apply approximation_growth_bounds.Le.le_fin_card | apply approximation_growth_bounds.Le.le_sum_card_x | apply approximation_growth_bounds.Le.le_prod_card | apply approximation_growth_bounds.Le.le_option_card | apply approximation_growth_bounds.Le.le_subtype_card | apply approximation_growth_bounds.Le.le_fun_card | apply approximation_growth_bounds.Le.apply_group_element_at_index)))
  rw [approximation_growth_bounds.E_add_cancel] at h_beta_le_iterate
  refine ⟨Fintype.card (Fin (Module.finrank ℚ (matrix_over g ℚ))) + (c + 1), (approximation_growth_bounds.approximate_function (k := 3) hB₀ (by repeat' first | (apply approximation_growth_bounds.Le.mu_applied_to_base; with_reducible assumption) | (apply approximation_growth_bounds.Le.le_transitive_in_level; with_reducible assumption; decide) | (apply approximation_growth_bounds.Le.self_2; decide) | (with_reducible first | apply approximation_growth_bounds.Le.add | apply approximation_growth_bounds.Le.mul | apply approximation_growth_bounds.Le.pow | apply approximation_growth_bounds.Le.le_factorial | apply approximation_growth_bounds.Le.le_fin_card | apply approximation_growth_bounds.Le.le_sum_card_x | apply approximation_growth_bounds.Le.le_prod_card | apply approximation_growth_bounds.Le.le_option_card | apply approximation_growth_bounds.Le.le_subtype_card | apply approximation_growth_bounds.Le.le_fun_card | apply approximation_growth_bounds.Le.apply_group_element_at_index))), fun 𝔩 U X h1 h2 a ha h3 h4 => ?_⟩
  clear h_beta_3 β' h_beta_le_iterate hB₀
  obtain ⟨β, hβ, hβ'⟩ := exists_small_basis h1
  obtain ⟨ω, hω, h_omega_ge_half⟩ := exists_small_basis h2
  obtain ⟨x, rfl⟩ := hβ' a ha
  choose y hy using fun j => h_omega_ge_half _ (h4 _ (hω j).1)
  have hA := block_matrix_kernel_characterization β ω
  refine linear_map_preserves_span_lie_algebra_height_and_submodule _ (fun z : _ ⊕ _ × _ → ℚ => ∑ i, z (.inl i) • β i) (fun z z' t => by
    simp only [Finset.smul_sum, ← Finset.sum_add_distrib, Pi.add_apply, Pi.smul_apply, add_smul, smul_assoc]) ?_
    (Sum.elim x fun q => y q.1 q.2) (hc _ X (extend_negative_coefficient β ω) ?_ _ ((hA _).2 ⟨h3, hy⟩))
  · rintro z ⟨h5, reduction_coordinate_height_dichotomy⟩
    obtain ⟨h7, z_sub_x_ne_zero⟩ := (hA z).1 h5
    refine Submodule.subset_span ⟨⟨𝔩.sum_mem fun i _ => 𝔩.smul_mem _ (hβ i).1, h7, fun w hw => ?_⟩, bounded_rational_matrix_lie_algebra_height_and_submodule.height_sum_le_bounded_arithmetic_instances_3 fun i => ?_⟩
    · obtain ⟨t, rfl⟩ := h_omega_ge_half w hw
      rw [Matrix.mul_sum]
      refine U.sum_mem fun j _ => ?_
      rw [Matrix.mul_smul, ← z_sub_x_ne_zero]
      exact U.smul_mem _ (U.sum_mem fun l _ => U.smul_mem _ (hω l).1)
    · obtain ⟨u, h_sub_ne_zero, e⟩ := reduction_coordinate_height_dichotomy (.inl i)
      exact e ▸ bounded_rational_matrix_lie_algebra_height_and_submodule.smul h_sub_ne_zero (hβ i).2
  · rintro (p | p) (i | q)
    · exact (((hβ i).2.transpose_2.mul (bounded_rational_matrix_lie_algebra_height_and_submodule.J g)).add ((bounded_rational_matrix_lie_algebra_height_and_submodule.J g).mul (hβ i).2)).mono (by (try simp only [Fintype.card_sum, Fintype.card_fin]) <;> omega) p.1 p.2
    · exact bounded_rational_matrix_lie_algebra_height_and_submodule.integrable_zero_2 p q
    · exact ((hβ i).2.mul (hω p.1).2).mono (by (try simp only [Fintype.card_sum, Fintype.card_fin]) <;> omega) p.2.1 p.2.2
    · change ∃ z : ℤ, _ ∧ _ = if p.1 = q.1 then -ω q.2 p.2.1 p.2.2 else 0
      split_ifs
      exacts [(hω _).2.neg_2.mono (by omega) _ _, bounded_rational_matrix_lie_algebra_height_and_submodule.integrable_zero_2 p q]
theorem lie_subalgebra_height_composition (bounded_integer_linear_systems_result : derivation_eval_structure.linear_systems_statement) (m1 : seminorm_axioms) (double_poly_map : symplectic_embedding_axioms) : lie_subalgebra_height_bound := by
  intro g r R₀ hB₀ β β'
  obtain ⟨c, h_beta_le_iterate, hc⟩ := submodule_element_span_bound bounded_integer_linear_systems_result g r hB₀ β β'
  refine ⟨Fintype.card (fin_g_coproduct (g + r)) + (Fintype.card (fin_g_coproduct (g + r)) + (2 * Fintype.card (fin_g_coproduct g) + 7 + (Fintype.card (fin_g_coproduct g) + c + 1)) +
    (2 * Fintype.card (fin_g_coproduct g) + 7)), (approximation_growth_bounds.approximate_function (k := 4) hB₀ (by repeat' first | (apply approximation_growth_bounds.Le.mu_applied_to_base; with_reducible assumption) | (apply approximation_growth_bounds.Le.le_transitive_in_level; with_reducible assumption; decide) | (apply approximation_growth_bounds.Le.self_2; decide) | (with_reducible first | apply approximation_growth_bounds.Le.add | apply approximation_growth_bounds.Le.mul | apply approximation_growth_bounds.Le.pow | apply approximation_growth_bounds.Le.le_factorial | apply approximation_growth_bounds.Le.le_fin_card | apply approximation_growth_bounds.Le.le_sum_card_x | apply approximation_growth_bounds.Le.le_prod_card | apply approximation_growth_bounds.Le.le_option_card | apply approximation_growth_bounds.Le.le_subtype_card | apply approximation_growth_bounds.Le.le_fun_card | apply approximation_growth_bounds.Le.apply_group_element_at_index))), fun 𝔩 𝔢 U L X q q' v₀ s₀ 𝔥 h1 h2 h3 h4 h5 reduction_coordinate_height_dichotomy h7 z_sub_x_ne_zero h_sub_ne_zero eval_sum_result _ h A hA => ?_⟩
  clear β β' h_beta_le_iterate hB₀
  have g1 := bounded_rational_matrix_lie_algebra_height_and_submodule.six_zero_instance h5 reduction_coordinate_height_dichotomy h7 z_sub_x_ne_zero h_sub_ne_zero eval_sum_result
  have g2 := bounded_rational_matrix_lie_algebra_height_and_submodule.six_zero_instance (v := -v₀) (s := -s₀) h5 reduction_coordinate_height_dichotomy h7 z_sub_x_ne_zero (by simpa using h_sub_ne_zero) (by simpa using eval_sum_result)
  have e1 : six_zero_instance 1 (scale_integer_matrix q v₀) (scale_integer_matrix q' s₀) * six_zero_instance 1 (scale_integer_matrix q (-v₀)) (scale_integer_matrix q' (-s₀)) = 1 := by
    rw [(((double_poly_map g r).1 ℚ).2.2 1 (one_mem _) _ _).2.1, ← ((double_poly_map g r).1 ℚ).2.1]
    simp [matrix_function_negation, make_tuple]
  rw [inv_eq_right_inv e1] at h
  generalize six_zero_instance 1 (scale_integer_matrix q v₀) (scale_integer_matrix q' s₀) = G at *
  generalize six_zero_instance 1 (scale_integer_matrix q (-v₀)) (scale_integer_matrix q' (-s₀)) = G' at *
  have e2 : G' * G = 1 := mul_eq_one_comm.1 e1
  have d0 : (2 * q * q * q' : ℚ) ≠ 0 := by positivity
  generalize hW : Submodule.span ℚ (_ : Set (matrix_over (g + r) ℚ)) = W
  clear h5 reduction_coordinate_height_dichotomy h7 z_sub_x_ne_zero h_sub_ne_zero eval_sum_result bounded_integer_linear_systems_result double_poly_map
  have lin : ∀ (t t' u : ℚ) a a' (v v' : theta_series_lie_algebra.is_product_function g r ℚ) S S', G' * submodule_of_sub t a v S * G + u • (G' * submodule_of_sub t' a' v' S' * G) =
      G' * submodule_of_sub (t + u * t') (a + u • a') (v + u • v') (S + u • S') * G := fun t t' u a a' v v' S S' => by
    rw [← ((m1 g r).1 ℚ t t' u a a' v v' S S').1, mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
  have base : ∀ (t : ℤ) (a : matrix_over g ℚ), ∀ v ∈ U, ∀ S ∈ L, |t| ≤ 1 → (a ∈ 𝔩 ⊔ 𝔢 ∧ anti_commutes_with_J a ∧ ∀ w ∈ U, a * w ∈ U) → bounded_rational_matrix_lie_algebra_height_and_submodule X c a → bounded_rational_matrix_lie_algebra_height_and_submodule X 1 v →
      bounded_rational_matrix_lie_algebra_height_and_submodule X 1 S → G' * submodule_of_sub (t : ℚ) a v S * G ∈ W := fun t a v boolean_component_weight S hS ht ha bound_iterated k_leq_R_bound card_le_two_pow_T => by
    have block_matrix_assembly : bounded_rational_matrix_lie_algebra_height_and_submodule X (Fintype.card (fin_g_coproduct g) + c + 1) ((1 : ℚ) • submodule_of_sub (t : ℚ) a v S) := by
      refine bounded_rational_matrix_lie_algebra_height_and_submodule.fromBlocks_2 1 ?_ ?_ ?_ ?_ ?_ ?_ <;> rw [one_smul]
      exacts [bound_iterated.mono (by (try simp only [Fintype.card_sum, Fintype.card_fin]) <;> omega), k_leq_R_bound.mono (by (try simp only [Fintype.card_sum, Fintype.card_fin]) <;> omega), (k_leq_R_bound.transpose_2.mul (bounded_rational_matrix_lie_algebra_height_and_submodule.J g)).neg_2.mono (by (try simp only [Fintype.card_sum, Fintype.card_fin]) <;> omega), card_le_two_pow_T.mono (by (try simp only [Fintype.card_sum, Fintype.card_fin]) <;> omega),
        by rw [neg_smul]; exact (bounded_rational_matrix_lie_algebra_height_and_submodule.smul (a := 0) ht bounded_rational_matrix_lie_algebra_height_and_submodule.one_2).neg_2.mono (by (try simp only [Fintype.card_sum, Fintype.card_fin]) <;> omega), (bounded_rational_matrix_lie_algebra_height_and_submodule.smul (a := 0) ht bounded_rational_matrix_lie_algebra_height_and_submodule.one_2).mono (by (try simp only [Fintype.card_sum, Fintype.card_fin]) <;> omega)]
    choose B le_two_pow_T poly_struct_invariance using (g2.mul block_matrix_assembly).mul g1
    rw [one_smul, smul_mul_assoc, smul_mul_assoc, mul_smul_comm] at poly_struct_invariance
    obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.1 ha.1
    rw [← W.smul_mem_iff d0, ← W.smul_mem_iff d0, ← hW]
    refine Submodule.subset_span ⟨Submodule.smul_mem _ _ (Submodule.smul_mem _ _ ((h _).2
      ⟨t, _, v, boolean_component_weight, S, hS, ?_, ha.2.1, ⟨x, hx, by rwa [add_sub_cancel_left]⟩, ha.2.2⟩)), of B,
      fun i j => by exact_mod_cast le_two_pow_T i j, Matrix.ext poly_struct_invariance⟩
    rw [← mul_assoc, ← mul_assoc, e1, one_mul, mul_assoc, e1, mul_one]
  have z0 : (0 : matrix_over g ℚ) ∈ 𝔩 ⊔ 𝔢 ∧ anti_commutes_with_J (0 : matrix_over g ℚ) ∧ ∀ w ∈ U, (0 : matrix_over g ℚ) * w ∈ U :=
    ⟨zero_mem _, by simp [anti_commutes_with_J], fun w _ => by simp⟩
  obtain ⟨t, a, v, boolean_component_weight, S, hS, e, p1, ⟨b, hb, p2⟩, two_pow_le_ack_three⟩ := (h A).1 hA
  have w_of_EE_identity := linear_map_preserves_span_lie_algebra_height_and_submodule W (fun a => G' * submodule_of_sub 0 a (0 : theta_series_lie_algebra.is_product_function g r ℚ) 0 * G) (fun x y u => by simp [lin])
    (fun x hx => by simpa using base 0 x 0 U.zero_mem 0 L.zero_mem (by simp) hx.1 hx.2 bounded_rational_matrix_lie_algebra_height_and_submodule.integrable_zero_2 bounded_rational_matrix_lie_algebra_height_and_submodule.integrable_zero_2) a
    (hc (𝔩 ⊔ 𝔢) U X (sup_le (le_trans h1 (Submodule.span_mono fun x hx => And.intro (Submodule.mem_sup_left hx.1) hx.2))
      (le_trans h2 (Submodule.span_mono fun x hx => And.intro (Submodule.mem_sup_right hx.1) hx.2))) h3 a
      (Submodule.mem_sup.2 ⟨b, hb, _, p2, add_sub_cancel _ _⟩) p1 two_pow_le_ack_three)
  have w_of_WEx_identity := linear_map_preserves_span_lie_algebra_height_and_submodule W (fun v => G' * submodule_of_sub 0 0 v 0 * G) (fun x y u => by simp [lin]) (by
    rintro _ ⟨hx, B, hB, rfl⟩
    simpa using base 0 0 _ hx 0 L.zero_mem (by simp) z0 bounded_rational_matrix_lie_algebra_height_and_submodule.integrable_zero_2 (bounded_rational_matrix_lie_algebra_height_and_submodule.int hB) bounded_rational_matrix_lie_algebra_height_and_submodule.integrable_zero_2) v (h3 boolean_component_weight)
  have W_cubed_zero := linear_map_preserves_span_lie_algebra_height_and_submodule W (fun S => G' * submodule_of_sub 0 0 (0 : theta_series_lie_algebra.is_product_function g r ℚ) S * G) (fun x y u => by simp [lin]) (by
    rintro _ ⟨hx, B, hB, rfl⟩
    simpa using base 0 0 0 U.zero_mem _ hx (by simp) z0 bounded_rational_matrix_lie_algebra_height_and_submodule.integrable_zero_2 bounded_rational_matrix_lie_algebra_height_and_submodule.integrable_zero_2 (bounded_rational_matrix_lie_algebra_height_and_submodule.int hB)) S (h4 hS)
  have := W.add_mem (W.add_mem (W.add_mem w_of_EE_identity (W.smul_mem 1 w_of_WEx_identity)) (W.smul_mem 1 W_cubed_zero))
    (W.smul_mem t (base 1 0 0 U.zero_mem 0 L.zero_mem (by simp) z0 bounded_rational_matrix_lie_algebra_height_and_submodule.integrable_zero_2 bounded_rational_matrix_lie_algebra_height_and_submodule.integrable_zero_2 bounded_rational_matrix_lie_algebra_height_and_submodule.integrable_zero_2))
  simp only [lin] at this
  simp only [mul_zero, add_zero, zero_add, smul_zero, one_smul, Int.cast_one, mul_one, ← e] at this
  rwa [← mul_assoc, ← mul_assoc, e2, one_mul, mul_assoc, e2, mul_one] at this
end theta_series_lie_algebra.lie_algebra_height_and_submodule
end
