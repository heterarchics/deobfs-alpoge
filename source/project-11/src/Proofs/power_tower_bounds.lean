import Proofs.separation_variable_elimination
import Proofs.alg_closure_complex_embedding
import Proofs.explicit_height_formula

section

noncomputable section

namespace multivariate_polynomial_homogeneous.minimal_poly_height_bounds.tower_data_probabilistic_independence_bounds.power_tower_growth_bounds
open _root_.diophantine_approximation_height_bounds

theorem tower_add_subadditive (h y c : ℕ) : sub_fin_succ h y + c ≤ sub_fin_succ h (y + c) := by
  induction h with
  | zero => exact le_rfl
  | succ h ih =>
    show 2 ^ sub_fin_succ h y + c ≤ 2 ^ sub_fin_succ h (y + c)
    have key : ∀ a b : ℕ, 0 < a → c + 1 ≤ b → a + c ≤ a * b := fun a b ha hb => by nlinarith
    calc 2 ^ sub_fin_succ h y + c ≤ 2 ^ sub_fin_succ h y * 2 ^ c :=
          key _ _ (Nat.two_pow_pos _) Nat.lt_two_pow_self
      _ = 2 ^ (sub_fin_succ h y + c) := (pow_add _ _ _).symm
      _ ≤ 2 ^ sub_fin_succ h (y + c) := Nat.pow_le_pow_right two_pos ih

theorem tower_function_monotone_in_second_arg (h : ℕ) {y y' : ℕ} (hy : y ≤ y') : sub_fin_succ h y ≤ sub_fin_succ h y' := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hy
  exact (Nat.le_add_right _ c).trans (tower_add_subadditive h y c)

theorem pow_pow_le_pow_mul (g : ℕ) : g ^ g ≤ 2 ^ (g * g) := by
  rw [pow_mul]
  exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le g

theorem explicit_height_bound_by_double_exponential (g : ℕ) : minimal_poly_height_bounds.explicit_height_formula.explicit_height_bound_formula_explicit_height_formula g < 2 ^ (g + 4) ^ 2 := by
  unfold minimal_poly_height_bounds.explicit_height_formula.explicit_height_bound_formula_explicit_height_formula number_field_height_witt.cubic_degree_bound_number_field_height_witt
  have hP : g + 1 ≤ 2 ^ g := Nat.lt_two_pow_self
  have hQ : g ^ g ≤ (2 ^ g) ^ g := Nat.pow_le_pow_left Nat.lt_two_pow_self.le g
  have hsq : (g + 4) ^ 2 = g * g + g * 8 + 16 := by ring
  have exp_nilpotent_intertiner : 2 ^ (g + 4) ^ 2 = (2 ^ g) ^ g * (2 ^ g) ^ 8 * 2 ^ 16 := by
    rw [hsq, pow_add, pow_add, pow_mul, pow_mul]
  rw [exp_nilpotent_intertiner]
  generalize 2 ^ g = P at hP hQ ⊢
  have hP1 : 1 ≤ P := by omega
  have h_q_plus_one_bound : 1 ≤ P ^ g := Nat.one_le_pow _ _ hP1
  have h3 : (g + 1) ^ 3 ≤ P ^ 8 := (Nat.pow_le_pow_left hP 3).trans
      (Nat.pow_le_pow_right hP1 (by norm_num))
  have one_le_pow_eighteen : P ≤ P ^ 8 := by simpa using Nat.pow_le_pow_right hP1 (show 1 ≤ 8 by norm_num)
  have h1 : g ^ g * (g + 1) ≤ P ^ g * P ^ 8 := Nat.mul_le_mul hQ (hP.trans one_le_pow_eighteen)
  have z_sub_x_ne_zero : P ^ 8 ≤ P ^ g * P ^ 8 := Nat.le_mul_of_pos_left _ h_q_plus_one_bound
  have pow_k_eq_16 : (2 : ℕ) ^ 16 = 65536 := by norm_num
  rw [pow_k_eq_16]
  generalize g ^ g * (g + 1) = a at h1 ⊢
  generalize (g + 1) ^ 3 = b at h3 ⊢
  generalize P ^ g * P ^ 8 = X at h1 z_sub_x_ne_zero ⊢
  omega

theorem triple_exponential_bound_via_power_tower (g A : ℕ) (hA : A = sub_fin_succ 5 (6 * (g + 4) ^ 4 + 24)) :
    (3 ^ A + 1) ^ (g ^ g) ≤ sub_fin_succ 6 (7 * (g + 4) ^ 4) := by
  have hy : 6 * (g + 4) ^ 4 + 24 + (1 + g * g) ≤ 7 * (g + 4) ^ 4 := by
    have h4 : (g + 4) ^ 4 = (g + 4) ^ 2 * (g + 4) ^ 2 := by ring
    have h2 : g * g + 16 ≤ (g + 4) ^ 2 := by nlinarith
    have pow_k_eq_16 : 16 * (g + 4) ^ 2 ≤ (g + 4) ^ 2 * (g + 4) ^ 2 := Nat.mul_le_mul_right _ (by omega)
    rw [h4]
    generalize (g + 4) ^ 2 = Z at h2 pow_k_eq_16 ⊢
    generalize Z * Z = W at pow_k_eq_16 ⊢
    omega
  generalize 6 * (g + 4) ^ 4 + 24 = y at hy hA
  generalize 7 * (g + 4) ^ 4 = y' at hy
  have bounded_height_and_index_main_implication : A = 2 ^ sub_fin_succ 4 y := hA
  have nonzero_weight_existence_main_implication_chains_2 : sub_fin_succ 6 y' = 2 ^ sub_fin_succ 5 y' := rfl
  have h_growth_bound_2 : sub_fin_succ 5 y' = 2 ^ sub_fin_succ 4 y' := rfl
  have hT : sub_fin_succ 4 y + (1 + g * g) ≤ sub_fin_succ 4 y' := (tower_add_subadditive 4 y _).trans (tower_function_monotone_in_second_arg 4 hy)
  rw [nonzero_weight_existence_main_implication_chains_2, h_growth_bound_2, bounded_height_and_index_main_implication]
  generalize sub_fin_succ 4 y = B at hT
  generalize sub_fin_succ 4 y' = B' at hT
  have im_lower_bound_relaxation : 3 ^ 2 ^ B + 1 ≤ 4 ^ 2 ^ B :=
    Nat.pow_lt_pow_left (by norm_num : 3 < 4) (Nat.two_pow_pos B).ne'
  have h4 : (4 ^ 2 ^ B) ^ (g ^ g) = 2 ^ (2 * (2 ^ B * g ^ g)) := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_mul]
  have hgg : 2 * (2 ^ B * g ^ g) ≤ 2 ^ B' := by
    calc 2 * (2 ^ B * g ^ g) ≤ 2 ^ 1 * (2 ^ B * 2 ^ (g * g)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (pow_pow_le_pow_mul g))
      _ = 2 ^ (B + (1 + g * g)) := by rw [← pow_add, ← pow_add]; ring_nf
      _ ≤ 2 ^ B' := Nat.pow_le_pow_right two_pos hT
  calc (3 ^ 2 ^ B + 1) ^ (g ^ g) ≤ (4 ^ 2 ^ B) ^ (g ^ g) := Nat.pow_le_pow_left im_lower_bound_relaxation _
    _ = 2 ^ (2 * (2 ^ B * g ^ g)) := h4
    _ ≤ 2 ^ 2 ^ B' := Nat.pow_le_pow_right two_pos hgg

end multivariate_polynomial_homogeneous.minimal_poly_height_bounds.tower_data_probabilistic_independence_bounds.power_tower_growth_bounds

namespace multivariate_polynomial_homogeneous.minimal_poly_height_bounds.tower_data_probabilistic_independence_bounds
open _root_.NumberField Module malle_conjecture_number_field_counting _root_.diophantine_approximation_height_bounds
  minimal_poly_height_bounds.tower_data_probabilistic_independence_bounds.power_tower_growth_bounds

theorem witt_vector_main_result_variable_elimination_step_group : power_tower_growth_bounds := by
  intro discriminant generated count g d main_theorem_assembly_3 m M hm hmM
  classical
  cases d with
  | zero =>
    have hS : {K : finite_dim_number_field | finrank ℚ K.1 = 0 ∧ (discr K.1).natAbs ≤ M ∧
        ∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr K.1 → p ∣ m} = ∅ := by
      ext K
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro h
      exact absurd h (Module.finrank_pos).ne'
    rw [hS]
    refine ⟨Set.finite_empty, ?_⟩
    rw [Set.ncard_empty, Nat.cast_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  | succ n =>
    set N : ℕ := Fintype.card (Fin (n + 1) → Fin (n + 1)) with hN
    have hg0 : 0 < g := by omega
    have hn : n ≤ g := by omega
    have h_param_bound_4 : N ≤ g ^ g := by
      have hN' : N = (n + 1) ^ (n + 1) := by
        simp only [hN, Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [hN']
      exact (Nat.pow_le_pow_left main_theorem_assembly_3 _).trans (Nat.pow_le_pow_right hg0 main_theorem_assembly_3)
    have hcs : minimal_poly_height_bounds.explicit_height_formula.explicit_height_bound_formula_explicit_height_formula g < 2 ^ (g + 4) ^ 2 :=
        power_tower_growth_bounds.explicit_height_bound_by_double_exponential g
    have h_contradiction : N * (g + 1) < 2 ^ (g + 4) ^ 2 := by
      have : N * (g + 1) ≤ minimal_poly_height_bounds.explicit_height_formula.explicit_height_bound_formula_explicit_height_formula g := by
        unfold minimal_poly_height_bounds.explicit_height_formula.explicit_height_bound_formula_explicit_height_formula
        exact (Nat.mul_le_mul_right _ h_param_bound_4).trans
            ((Nat.le_add_right _ (2 * g)).trans (Nat.le_add_right _ _))
      omega
    have degree_bound_eq : number_field_height_witt.cubic_degree_bound_number_field_height_witt (n + 1) ≤
        number_field_height_witt.cubic_degree_bound_number_field_height_witt g := by
      unfold number_field_height_witt.cubic_degree_bound_number_field_height_witt
      exact Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left (by omega) 3)
    have h_local_property : 2 * (n + 1) + number_field_height_witt.cubic_degree_bound_number_field_height_witt (n + 1) < 2 ^ (g + 4) ^ 2 :=
        by
      have : 2 * (n + 1) + number_field_height_witt.cubic_degree_bound_number_field_height_witt (n + 1) ≤
          minimal_poly_height_bounds.explicit_height_formula.explicit_height_bound_formula_explicit_height_formula g := by
        unfold minimal_poly_height_bounds.explicit_height_formula.explicit_height_bound_formula_explicit_height_formula
        omega
      omega
    have map_r_eq_s : ((2 ^ (g + 4) ^ 2 : ℕ) : ℝ) = (2 : ℝ) ^ (g + 4) ^ 2 := by push_cast; rfl
    have hS1 : (1 : ℝ) ≤ (2 : ℝ) ^ (g + 4) ^ 2 := one_le_pow₀ (by norm_num)
    obtain ⟨A, hA⟩ : ∃ A, A = sub_fin_succ 5 (6 * (g + 4) ^ 4 + 24) := ⟨_, rfl⟩
    have h_one_le_a : 1 ≤ A := by
      rw [hA, show sub_fin_succ 5 (6 * (g + 4) ^ 4 + 24) = 2 ^ sub_fin_succ 4 (6 * (g + 4) ^ 4 + 24) from rfl]
      exact Nat.one_le_two_pow
    have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast (le_trans hm hmM)
    have omega1_relation : (0 : ℝ) < M := by linarith
    have h_log_nonneg_4 : 0 ≤ Real.log M := Real.log_nonneg hM1
    set J : ℝ := (A : ℝ) + Real.log M with left_kernel_of_one_minus_eps
    have hA1 : (1 : ℝ) ≤ A := by exact_mod_cast h_one_le_a
    have h_nonneg_product_2 : 1 + Real.log M ≤ J := by rw [left_kernel_of_one_minus_eps]; linarith
    have a_prod_dvd_j : ((sub_fin_succ 5 (6 * (g + 4) ^ 4 + 24) : ℕ) : ℝ) ≤ J := by
      rw [← hA, left_kernel_of_one_minus_eps]; linarith
    have cardinality_bound_3 : (m : ℝ) ≤ Real.exp J := by
      have h1 : (m : ℝ) ≤ M := by exact_mod_cast hmM
      have h2 : Real.exp (Real.log M) = M := Real.exp_log omega1_relation
      have h3 : Real.exp (Real.log M) ≤ Real.exp J := Real.exp_le_exp.mpr (by linarith)
      linarith
    set P : finite_dim_number_field → Prop := fun K => finrank ℚ K.1 = n + 1 ∧ (discr K.1).natAbs ≤ M ∧
      ∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr K.1 → p ∣ m with hP
    have hgen : ∀ K : finite_dim_number_field, P K → ∃ α : (Fin (n + 1) → Fin (n + 1)) → K.1,
        IntermediateField.adjoin ℚ (Set.range α) = ⊤ ∧ ∀ π, α π = 0 ∨
          ∃ z, valuation_radical_condition.good_tuple_structure_density_approximation_conditions m π z ∧ ‖z‖ ≤ Real.exp ((2 : ℝ) ^ (g + 4) ^ 2 * J) ∧
            z 0 = valuation_radical_condition.derivation_extension_lattice_reduction.flatness_restrict K (α π) := by
      intro K hK
      obtain ⟨hd, hD, hp⟩ := hK
      obtain ⟨α, hα, exists_orthogonal_nilpotent_element⟩ := generated n K.1 (valuation_radical_condition.derivation_extension_lattice_reduction.flatness_restrict K) m hd
        (fun x => discriminant K.1 (valuation_radical_condition.derivation_extension_lattice_reduction.flatness_restrict K) m x hp)
      refine ⟨α, hα, fun π => ?_⟩
      rcases exists_orthogonal_nilpotent_element π with h0 | ⟨z, hz, h_z_eq_neg_sum, norm_nonneg_z⟩
      · exact Or.inl h0
      · refine Or.inr ⟨z, hz, le_trans h_z_eq_neg_sum (Real.exp_le_exp.mpr ?_), norm_nonneg_z⟩
        have hD1 := valuation_radical_condition.derivation_extension_lattice_reduction.discriminant_abs_ge_one K.1
        have h_mult_jacobian : |(discr K.1 : ℝ)| ≤ M := by
          rw [← Int.cast_abs, Int.abs_eq_natAbs]
          exact_mod_cast hD
        have nonvanishing_log_representation : Real.log |(discr K.1 : ℝ)| ≤ Real.log M := Real.log_le_log (by linarith) h_mult_jacobian
        have h_log_nonneg_14 : 0 ≤ Real.log |(discr K.1 : ℝ)| := Real.log_nonneg hD1
        have k_lt_s : ((2 * (n + 1) + number_field_height_witt.cubic_degree_bound_number_field_height_witt (n + 1) : ℕ) : ℝ) ≤ (2
            : ℝ) ^ (g + 4) ^ 2 := by
          rw [← map_r_eq_s]; exact_mod_cast h_local_property.le
        calc ((2 * (n + 1) + number_field_height_witt.cubic_degree_bound_number_field_height_witt (n + 1) : ℕ) : ℝ) * (1 +
            Real.log |(discr K.1 : ℝ)|)
            ≤ (2 : ℝ) ^ (g + 4) ^ 2 * (1 + Real.log |(discr K.1 : ℝ)|) :=
              mul_le_mul_of_nonneg_right k_lt_s (by linarith)
          _ ≤ (2 : ℝ) ^ (g + 4) ^ 2 * J := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    choose α h_adjoin_top h_alpha_prop using hgen
    let γ : finite_dim_number_field → (Fin (n + 1) → Fin (n + 1)) → ℂ := fun K π =>
      if h : P K then valuation_radical_condition.derivation_extension_lattice_reduction.flatness_restrict K (α K h π) else 0
    have hinj : Set.InjOn γ {K | P K} := by
      intro K₁ h₁ K₂ h₂ hg
      have h₁' : P K₁ := h₁
      have h₂' : P K₂ := h₂
      have complex_sign_to_zmod2 : (fun π => (α K₁ h₁' π : AlgebraicClosure ℚ)) = fun π =>
          (α K₂ h₂' π : AlgebraicClosure ℚ) := by
        funext π
        have := congrFun hg π
        have e₁ : γ K₁ π = valuation_radical_condition.derivation_extension_lattice_reduction.flatness_restrict K₁ (α K₁ h₁' π) := dite_eq_left h₁'
        have e₂ : γ K₂ π = valuation_radical_condition.derivation_extension_lattice_reduction.flatness_restrict K₂ (α K₂ h₂' π) := dite_eq_left h₂'
        rw [e₁, e₂] at this
        exact valuation_radical_condition.derivation_extension_lattice_reduction.alg_closure_to_complex_lift.toRingHom.injective this
      apply Subtype.ext
      rw [valuation_radical_condition.derivation_extension_lattice_reduction.adjoin_range_lift_eq_top K₁ _ (h_adjoin_top K₁ h₁'),
          valuation_radical_condition.derivation_extension_lattice_reduction.adjoin_range_lift_eq_top K₂ _ (h_adjoin_top K₂ h₂'), complex_sign_to_zmod2]
    set E : ℝ := Real.exp (J / (2 : ℝ) ^ (g + 4) ^ 2) with hE
    have hbound : ∀ t : Finset finite_dim_number_field, ↑t ⊆ {K | P K} → (t.card : ℝ) ≤ (E + 1) ^ N := by
      intro t ht
      let T : (Fin (n + 1) → Fin (n + 1)) → Finset ℂ := fun π => (t.image fun K => γ K π).erase 0
      have hT : ∀ π, ((T π).card : ℝ) ≤ E := by
        intro π
        refine count g n m π J (T π) hn a_prod_dvd_j hm cardinality_bound_3 fun y hy => ?_
        simp only [T, Finset.mem_erase, Finset.mem_image] at hy
        obtain ⟨hy0, K, hK, rfl⟩ := hy
        have hPK : P K := ht hK
        simp only [γ, dite_eq_left hPK] at hy0 ⊢
        rcases h_alpha_prop K hPK π with h0 | ⟨z, hz, h_z_eq_neg_sum, norm_nonneg_z⟩
        · exact absurd (by rw [h0, map_zero] :
                             valuation_radical_condition.derivation_extension_lattice_reduction.flatness_restrict K (α K hPK π) = 0) hy0
        · exact ⟨z, hz, h_z_eq_neg_sum, norm_nonneg_z⟩
      have hsub : t.image γ ⊆ Fintype.piFinset fun π => insert 0 (T π) := by
        intro y hy
        obtain ⟨K, hK, rfl⟩ := Finset.mem_image.mp hy
        rw [Fintype.mem_piFinset]
        intro π
        by_cases h0 : γ K π = 0
        · rw [h0]; exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨h0, Finset.mem_image_of_mem _ hK⟩)
      have hcard : t.card = (t.image γ).card :=
        (Finset.card_image_of_injOn (fun K₁ h₁ K₂ h₂ => hinj (ht h₁) (ht h₂))).symm
      have h1 : ((t.image γ).card : ℝ) ≤ ∏ π, ((insert 0 (T π)).card : ℝ) := by
        have := Finset.card_le_card hsub
        rw [Fintype.card_piFinset] at this
        exact_mod_cast this
      have h2 : ∏ π, ((insert 0 (T π)).card : ℝ) ≤ ∏ h_perm : Fin (n + 1) → Fin (n + 1), (E + 1) := by
        refine Finset.prod_le_prod₀ (fun π _ => Nat.cast_nonneg _) fun π _ => ?_
        have := Finset.card_insert_le (0 : ℂ) (T π)
        have h3 : ((insert 0 (T π)).card : ℝ) ≤ (T π).card + 1 := by exact_mod_cast this
        linarith [hT π]
      rw [Finset.prod_const, Finset.card_univ, ← hN] at h2
      rw [hcard]
      linarith
    set R : ℝ := (M : ℝ) ^ (1 / (2 : ℝ) ^ (g + 4) ^ 2) with hR
    have hR1 : 1 ≤ R := Real.one_le_rpow hM1 (by positivity)
    have h_exp_le_pow : Real.exp A ≤ (3 : ℝ) ^ A := by
      rw [← mul_one (A : ℝ), Real.exp_nat_mul]
      exact pow_le_pow_left₀ (Real.exp_pos 1).le (Real.exp_one_lt_d9.le.trans (by norm_num)) A
    have eval_depth_eq : E + 1 ≤ ((3 : ℝ) ^ A + 1) * R := by
      have hsplit : J / (2 : ℝ) ^ (g + 4) ^ 2 =
          A / (2 : ℝ) ^ (g + 4) ^ 2 + Real.log M * (1 / (2 : ℝ) ^ (g + 4) ^ 2) := by
        rw [left_kernel_of_one_minus_eps, add_div, mul_one_div]
      have h_obtained_triple : Real.exp (Real.log M * (1 / (2 : ℝ) ^ (g + 4) ^ 2)) = R := by
        rw [hR, Real.rpow_def_of_pos omega1_relation]
      have hAs : (A : ℝ) / (2 : ℝ) ^ (g + 4) ^ 2 ≤ A := div_le_self (by linarith) hS1
      have h1 : E ≤ (3 : ℝ) ^ A * R := by
        rw [hE, hsplit, Real.exp_add, h_obtained_triple]
        exact mul_le_mul_of_nonneg_right ((Real.exp_le_exp.mpr hAs).trans h_exp_le_pow) (by linarith)
      have h2 : ((3 : ℝ) ^ A + 1) * R = (3 : ℝ) ^ A * R + R := by ring
      rw [h2]
      exact add_le_add h1 hR1
    have exp_nilpotent_intertiner : (1 / (2 : ℝ) ^ (g + 4) ^ 2) * N ≤ 1 / ((g : ℝ) + 1) := by
      have h_n_mul_g_bound : (N : ℝ) * ((g : ℝ) + 1) ≤ (2 : ℝ) ^ (g + 4) ^ 2 := by
        rw [← map_r_eq_s]; exact_mod_cast h_contradiction.le
      rw [one_div_mul_eq_div, div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    have h_s_eq : R ^ N ≤ (M : ℝ) ^ (1 / ((g : ℝ) + 1)) := by
      rw [hR, ← Real.rpow_natCast, ← Real.rpow_mul omega1_relation.le]
      exact Real.rpow_le_rpow_of_exponent_le hM1 exp_nilpotent_intertiner
    have hconst : ((3 : ℝ) ^ A + 1) ^ N ≤ (sub_fin_succ 6 (7 * (g + 4) ^ 4) : ℕ) := by
      have h1 : (3 ^ A + 1) ^ N ≤ (3 ^ A + 1) ^ (g ^ g) := Nat.pow_le_pow_right (Nat.succ_pos _) h_param_bound_4
      have h2 : (3 ^ A + 1) ^ N ≤ sub_fin_succ 6 (7 * (g + 4) ^ 4) := h1.trans
          (power_tower_growth_bounds.triple_exponential_bound_via_power_tower g A hA)
      exact_mod_cast h2
    apply valuation_radical_condition.derivation_extension_lattice_reduction.finite_finite_set_bounded
    intro t ht
    refine le_trans (hbound t ht) ?_
    calc (E + 1) ^ N ≤ (((3 : ℝ) ^ A + 1) * R) ^ N := pow_le_pow_left₀ (by positivity) eval_depth_eq N
      _ = ((3 : ℝ) ^ A + 1) ^ N * R ^ N := mul_pow _ _ _
      _ ≤ (sub_fin_succ 6 (7 * (g + 4) ^ 4) : ℕ) * (M : ℝ) ^ (1 / ((g : ℝ) + 1)) :=
          mul_le_mul hconst h_s_eq (pow_nonneg (zero_le_one.trans hR1) N) (Nat.cast_nonneg _)

end multivariate_polynomial_homogeneous.minimal_poly_height_bounds.tower_data_probabilistic_independence_bounds
