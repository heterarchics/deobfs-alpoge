import Proofs.tower_equidistribution_conjectures
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds

namespace bounded_height_framework_2.power_of_two_bounds_2

open entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions (tree_node_tree_pullback_submodule)

private def equiv_fin_prod_succ {ι : Type} (dep : ι → ℕ) : tree_node_tree_pullback_submodule dep ≃ Σ l, Fin (dep l) where
  toFun v := ⟨v.1.1, v.1.2, v.2⟩
  invFun s := ⟨(s.1, s.2), s.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem card_dependent_sigma_eq_sum {ι : Type} [Fintype ι] (dep : ι → ℕ) :
    Fintype.card (tree_node_tree_pullback_submodule dep) = ∑ l, dep l := by
  rw [Fintype.card_congr (equiv_fin_prod_succ dep), Fintype.card_sigma]
  simp

private theorem sum_dependent_sigma_reindex {ι : Type} [Fintype ι] (dep : ι → ℕ) (g : ℕ → ℝ) :
    ∑ β : tree_node_tree_pullback_submodule dep, g β.1.2 = ∑ l, ∑ j ∈ Finset.range (dep l), g j := by
  refine (Fintype.sum_equiv (equiv_fin_prod_succ dep) _ (fun s => g s.2.1) fun _ => rfl).trans ?_
  rw [Fintype.sum_sigma]
  simp [Fin.sum_univ_eq_sum_range (fun j => g j)]

private theorem harmonic_le_log_two_plus_two (n : ℕ) : (harmonic n : ℝ) ≤ Nat.log 2 n + 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have h2 : ((n : ℕ) : ℝ) < (2 : ℝ) ^ (Nat.log 2 n + 1) := by
    exact_mod_cast Nat.lt_pow_succ_log_self one_lt_two n
  have h3 : Real.log n < ((Nat.log 2 n + 1 : ℕ) : ℝ) * Real.log 2 := by
    rw [← Real.log_pow]
    exact Real.log_lt_log (by exact_mod_cast hn) h2
  have h4 := Real.log_two_lt_d9
  have h5 := harmonic_le_one_add_log n
  push_cast at h3
  have hk : (0 : ℝ) ≤ Nat.log 2 n := Nat.cast_nonneg _
  nlinarith

private theorem exp_half_le_two_pow (m : ℕ) : Real.exp ((m : ℝ) / 2) ≤ 2 ^ m := by
  have h : Real.exp (1 / 2) ≤ 2 := by
    have := Real.log_two_gt_d9
    calc Real.exp (1 / 2) ≤ Real.exp (Real.log 2) := Real.exp_le_exp.mpr (by linarith)
      _ = 2 := Real.exp_log two_pos
  calc Real.exp ((m : ℝ) / 2) = Real.exp (1 / 2) ^ m := by rw [← Real.exp_nat_mul]; ring_nf
    _ ≤ 2 ^ m := pow_le_pow_left₀ (Real.exp_pos _).le h m

private theorem two_pow_n_le_exp_n_algebraic_number_theory_minkowski (m : ℕ) : (2 : ℝ) ^ m ≤ Real.exp m := by
  have h : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  calc (2 : ℝ) ^ m ≤ Real.exp 1 ^ m := pow_le_pow_left₀ two_pos.le h m
    _ = Real.exp m := by rw [← Real.exp_nat_mul, mul_one]

private theorem six_b_le_exp_squared_over_four (m b : ℕ) (hb : b ≤ m) :
    6 * (b : ℝ) ≤ Real.exp (((auxiliary_bound_param m : ℕ) - 1 : ℝ) ^ 2 / 4) := by
  set s := Nat.sqrt (Nat.log 2 (6 * m) + 1)
  have hs : Nat.log 2 (6 * m) + 1 < (s + 1) ^ 2 := Nat.sqrt_lt'.mp (Nat.lt_succ_self s)
  have reduction_coordinate_height_dichotomy : 6 * m < 2 ^ (Nat.log 2 (6 * m) + 1) := Nat.lt_pow_succ_log_self one_lt_two _
  have house_pow_le_pow_house : 6 * b ≤ 2 ^ ((s + 1) ^ 2) :=
    (Nat.mul_le_mul_left 6 hb).trans (reduction_coordinate_height_dichotomy.le.trans (Nat.pow_le_pow_right two_pos hs.le))
  have heq : (((auxiliary_bound_param m : ℕ) - 1 : ℝ) ^ 2 / 4) = (((s + 1) ^ 2 : ℕ) : ℝ) := by
    simp only [auxiliary_bound_param]
    push_cast
    ring
  rw [heq]
  calc 6 * (b : ℝ) ≤ ((2 ^ ((s + 1) ^ 2) : ℕ) : ℝ) := by exact_mod_cast house_pow_le_pow_house
    _ ≤ _ := by
      have h := two_pow_n_le_exp_n_algebraic_number_theory_minkowski ((s + 1) ^ 2)
      push_cast at h ⊢
      exact h

theorem parameter_inequality_system_holds : parameter_inequality_system_power_of_two_bounds := by
  intro ι _ dep n c E a b F kernel_nonzero not_indep_x hc hE ha hb hF
  obtain ⟨l₀⟩ := kernel_nonzero
  set A := auxiliary_bound_param (c * n)
  set B := Fintype.card (tree_node_tree_pullback_submodule dep) with b_def
  set L := Nat.log 2 n
  have hn : 1 ≤ n := lt_of_lt_of_le (not_indep_x l₀).1 (not_indep_x l₀).2
  have hc₁ : 1 ≤ c := lt_of_lt_of_le (Fintype.card_pos_iff.mpr ⟨l₀⟩) hc
  have card_eq_sum_dep : B = ∑ l, dep l := card_dependent_sigma_eq_sum dep
  have derivation_valuation_transfer_from_hypotheses : 1 ≤ c * n := Nat.mul_le_mul hc₁ hn
  have hB : B ≤ c * n := by
    rw [card_eq_sum_dep]
    calc ∑ l, dep l ≤ ∑ _l : ι, n := Finset.sum_le_sum fun l _ => (not_indep_x l).2
      _ = Fintype.card ι * n := by simp
      _ ≤ c * n := Nat.mul_le_mul_right _ hc
  have hB₁ : 1 ≤ B := by
    rw [card_eq_sum_dep]
    exact lt_of_lt_of_le (not_indep_x l₀).1
      (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ l₀))
  have hA : 3 ≤ A := Nat.le_add_left 3 _
  subst ha hb hF
  refine ⟨by exact_mod_cast hA, six_b_le_exp_squared_over_four _ _ hB, ?_, ?_⟩
  · set X := c * (L + 2) * n ^ 2 * A ^ 2
    set Q := 128 * n ^ 3 * A ^ 2 * (c * n) ^ 4 * E ^ 4
    have affine_theta_formula : error_bound_expression_power_of_two_bounds c n E = 4 * 2 ^ X * Q ^ (c * n) := rfl
    have hQ : 0 < Q := by
      simp only [Q]
      apply Nat.pos_of_ne_zero
      simp
      omega
    have hQ' : (0 : ℝ) < Q := by exact_mod_cast hQ
    have b_pos_2 : (0 : ℝ) < B := by exact_mod_cast hB₁
    have h_num_ne_zero : (0 : ℝ) < A := by exact_mod_cast (by omega : 0 < A)
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
    have hEpos : (0 : ℝ) < E := by exact_mod_cast (by omega : 0 < E)
    have hB0 := b_pos_2.ne'
    have h_poly_coeff_nonneg := h_num_ne_zero.ne'
    have quadratic_form_real_part_nonnegativity := hnpos.ne'
    have h_e_eq_zero := hEpos.ne'
    set K : ℝ := ((1 / (E : ℝ) / (2 * (B : ℝ))) ^ 2 / ((n : ℝ) * (A : ℝ))) ^ 2 with h_k_def_2
    have hK : ∀ j : ℕ, j + 1 ≤ n → 1 / (Q : ℝ) ≤ K / (8 * ((j : ℝ) + 1)) := by
      intro j hj
      have hj' : (j : ℝ) + 1 ≤ n := by exact_mod_cast hj
      have h_b_le_c_n : (B : ℝ) ≤ c * n := by exact_mod_cast hB
      have hD : K / (8 * ((j : ℝ) + 1)) =
          1 / (128 * (B : ℝ) ^ 4 * (E : ℝ) ^ 4 * (n : ℝ) ^ 2 * (A : ℝ) ^ 2 * ((j : ℝ) + 1)) := by
        rw [h_k_def_2]
        field_simp
        ring
      rw [hD]
      apply one_div_le_one_div_of_le
      · have : (0 : ℝ) < (j : ℝ) + 1 := by positivity
        exact mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (by norm_num) (pow_pos b_pos_2 4))
          (pow_pos hEpos 4)) (pow_pos hnpos 2)) (pow_pos h_num_ne_zero 2)) this
      calc (128 : ℝ) * (B : ℝ) ^ 4 * (E : ℝ) ^ 4 * (n : ℝ) ^ 2 * (A : ℝ) ^ 2 * ((j : ℝ) + 1)
          ≤ 128 * ((c : ℝ) * n) ^ 4 * (E : ℝ) ^ 4 * (n : ℝ) ^ 2 * (A : ℝ) ^ 2 * n := by gcongr
        _ = (Q : ℝ) := by simp only [Q]; push_cast; ring
    have H_product_rule : (1 / (Q : ℝ)) ^ (c * n) ≤ ∏ β : tree_node_tree_pullback_submodule dep, K / (8 * ((β.1.2 : ℝ) + 1)) := by
      calc (1 / (Q : ℝ)) ^ (c * n) ≤ (1 / (Q : ℝ)) ^ B :=
            pow_le_pow_of_le_one (by positivity) ((div_le_one hQ').mpr (by exact_mod_cast hQ)) hB
        _ = ∏ _β : tree_node_tree_pullback_submodule dep, 1 / (Q : ℝ) := by rw [Finset.prod_const, Finset.card_univ]
        _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => by positivity) fun β _ =>
            hK β.1.2 (by have := β.2; have := (not_indep_x β.1.1).2; omega)
    have hH : ∑ β : tree_node_tree_pullback_submodule dep, 1 / ((β.1.2 : ℝ) + 1) ≤ c * (L + 2) := by
      refine (sum_dependent_sigma_reindex dep fun j : ℕ => 1 / ((j : ℝ) + 1)).trans_le ?_
      calc ∑ l, ∑ j ∈ Finset.range (dep l), 1 / ((j : ℝ) + 1) ≤ ∑ _l : ι, ((L : ℝ) + 2) := by
            refine Finset.sum_le_sum fun l _ => ?_
            have h1 : ∑ j ∈ Finset.range (dep l), 1 / ((j : ℝ) + 1) = harmonic (dep l) := by
              simp [harmonic]
            rw [h1]
            refine (harmonic_le_log_two_plus_two _).trans ?_
            have h2 : Nat.log 2 (dep l) ≤ L := Nat.log_mono_right (not_indep_x l).2
            have h3 : (Nat.log 2 (dep l) : ℝ) ≤ L := by exact_mod_cast h2
            linarith
        _ = Fintype.card ι * ((L : ℝ) + 2) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ ≤ c * (L + 2) := by
            have : (Fintype.card ι : ℝ) ≤ c := by exact_mod_cast hc
            gcongr
    have hsum : ∑ β : tree_node_tree_pullback_submodule dep, -((n : ℝ) * A) ^ 2 / (2 * (β.1.2 + 1)) =
        -(((n : ℝ) * A) ^ 2 / 2) * ∑ β : tree_node_tree_pullback_submodule dep, 1 / ((β.1.2 : ℝ) + 1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [← div_div]
      ring
    have exp_nilpotent_intertiner : ((2 : ℝ) ^ X)⁻¹ ≤
        Real.exp (∑ β : tree_node_tree_pullback_submodule dep, -((n : ℝ) * A) ^ 2 / (2 * (β.1.2 + 1))) := by
      rw [hsum]
      have hX : (X : ℝ) = c * (L + 2) * n ^ 2 * A ^ 2 := by simp only [X]; push_cast; ring
      calc ((2 : ℝ) ^ X)⁻¹ ≤ (Real.exp ((X : ℝ) / 2))⁻¹ := by
            gcongr
            exact exp_half_le_two_pow X
        _ = Real.exp (-((X : ℝ) / 2)) := (Real.exp_neg _).symm
        _ ≤ _ := by
          apply Real.exp_le_exp.mpr
          rw [hX]
          have hnA : 0 ≤ ((n : ℝ) * A) ^ 2 / 2 := by positivity
          nlinarith [hH]
    have homogeneous_component_mul_of_homogeneous : compute_bound_expression_power_of_two_bounds dep n A (1 / E) =
        Real.exp (∑ β : tree_node_tree_pullback_submodule dep, -((n : ℝ) * A) ^ 2 / (2 * (β.1.2 + 1))) *
          (∏ β : tree_node_tree_pullback_submodule dep, K / (8 * ((β.1.2 : ℝ) + 1))) / 2 := by
      unfold compute_bound_expression_power_of_two_bounds
      rw [← b_def, ← h_k_def_2, Real.exp_sum, ← Finset.prod_mul_distrib]
      congr 1
      refine Finset.prod_congr rfl fun β _ => ?_
      ring
    rw [homogeneous_component_mul_of_homogeneous, affine_theta_formula]
    push_cast
    calc (2 : ℝ)
        = 4 * 2 ^ X * (Q : ℝ) ^ (c * n) * (((2 : ℝ) ^ X)⁻¹ * (1 / (Q : ℝ)) ^ (c * n) / 2) := by
          rw [one_div_pow]
          field_simp
          norm_num
      _ ≤ _ := by gcongr
  · have h1 : B ^ 3 ≤ (c * n) ^ 4 :=
      (Nat.pow_le_pow_left hB 3).trans (Nat.pow_le_pow_right derivation_valuation_transfer_from_hypotheses (by norm_num))
    have h2 : n ≤ n ^ 3 := Nat.le_self_pow (by norm_num) n
    have h3 : A ≤ A ^ 2 := Nat.le_self_pow (by norm_num) A
    have h4 : E ^ 2 ≤ E ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
    have h5 : 128 * n ^ 3 * A ^ 2 * (c * n) ^ 4 * E ^ 4 ≤
        (128 * n ^ 3 * A ^ 2 * (c * n) ^ 4 * E ^ 4) ^ (c * n) := Nat.le_self_pow (by omega) _
    have reduction_coordinate_height_dichotomy : 1 ≤ 2 ^ (c * (L + 2) * n ^ 2 * A ^ 2) := Nat.one_le_two_pow
    have key : 320 * B ^ 3 * n * A * E ^ 2 ≤ error_bound_expression_power_of_two_bounds c n E := by
      calc 320 * B ^ 3 * n * A * E ^ 2 ≤ 4 * (128 * n ^ 3 * A ^ 2 * (c * n) ^ 4 * E ^ 4) := by
            calc 320 * B ^ 3 * n * A * E ^ 2 ≤ 512 * (c * n) ^ 4 * n ^ 3 * A ^ 2 * E ^ 4 :=
                  Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
                    (Nat.mul_le_mul (by norm_num) h1) h2) h3) h4
              _ = _ := by ring
        _ ≤ 4 * 2 ^ (c * (L + 2) * n ^ 2 * A ^ 2) *
              (128 * n ^ 3 * A ^ 2 * (c * n) ^ 4 * E ^ 4) ^ (c * n) := by
            exact (Nat.mul_le_mul_left 4 (h5.trans (Nat.le_mul_of_pos_left _ reduction_coordinate_height_dichotomy))).trans_eq
              (mul_assoc _ _ _).symm
    exact_mod_cast key

end bounded_height_framework_2.power_of_two_bounds_2
