import Proofs.number_field_counting_bounds_2
import Proofs.alg_closure_complex_embedding

section

noncomputable section
namespace multivariate_polynomial_homogeneous.minimal_poly_height_bounds.number_field_counting_bounds_2
open NumberField Module malle_conjecture_number_field_counting

namespace recursive_exponential_cardinality

theorem card_functions_fin_succ (n : ℕ) : Fintype.card (Fin (n + 1) → Fin (n + 1)) = (n + 1) ^ (n + 1) := by
  simp

theorem nat_sub_one_plus_one_eq (N g : ℕ) (hN : 0 < N) : ((N * (g + 1) - 1 : ℕ) : ℝ) + 1 = N * (g + 1) := by
  have h : N * (g + 1) - 1 + 1 = N * (g + 1) := Nat.sub_add_cancel (Nat.mul_pos hN (Nat.succ_pos g))
  rw [← Nat.cast_add_one, h]
  push_cast
  ring

theorem exp_le_three_pow_recursive_exponential_cardinality (k : ℕ) : Real.exp k ≤ 3 ^ k := by
  rw [← Real.exp_one_pow]
  exact pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) k

theorem exp_plus_one_pow_bound (N g k : ℕ) (M J : ℝ) (hN : 0 < N) (hM : 1 ≤ M) (left_kernel_of_one_minus_eps : 0 ≤ J)
    (h_left_kernel_3 : J ≤ k + 1 + Real.log M) :
    (Real.exp (J / (N * (g + 1))) + 1) ^ N ≤ 2 ^ N * 3 ^ (k + 1) * M ^ (1 / (g + 1 : ℝ)) := by
  have term_ebckvh : (0 : ℝ) < N := by exact_mod_cast hN
  have hg : (1 : ℝ) ≤ g + 1 := by linarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)]
  have hx : 1 ≤ Real.exp (J / (N * (g + 1))) := Real.one_le_exp (div_nonneg left_kernel_of_one_minus_eps (by positivity))
  have h1 : (Real.exp (J / (N * (g + 1))) + 1) ^ N ≤ (2 * Real.exp (J / (N * (g + 1)))) ^ N :=
    pow_le_pow_left₀ (by positivity) (by linarith) N
  have h2 : (2 * Real.exp (J / (N * (g + 1)))) ^ N = 2 ^ N * Real.exp (J / (g + 1)) := by
    rw [mul_pow, ← Real.exp_nat_mul]
    congr 2
    field_simp
  have h3 : Real.exp (J / (g + 1)) ≤ Real.exp (k + 1) * M ^ (1 / (g + 1 : ℝ)) := by
    rw [Real.rpow_def_of_pos (by linarith), ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hk : ((k : ℝ) + 1) / (g + 1) ≤ k + 1 := div_le_self (by positivity) hg
    have hs : J / (g + 1) ≤ (k + 1 + Real.log M) / (g + 1) :=
        div_le_div_of_nonneg_right h_left_kernel_3 (by positivity)
    have he : (k + 1 + Real.log M) / (g + 1) =
        ((k : ℝ) + 1) / (g + 1) + Real.log M * (1 / (g + 1)) := by
      field_simp
    linarith
  have h4 : Real.exp (k + 1) ≤ 3 ^ (k + 1) := by
    have := exp_le_three_pow_recursive_exponential_cardinality (k + 1)
    push_cast at this
    exact this
  have h5 : (0 : ℝ) ≤ M ^ (1 / (g + 1 : ℝ)) := Real.rpow_nonneg (by linarith) _
  calc (Real.exp (J / (N * (g + 1))) + 1) ^ N ≤ 2 ^ N * Real.exp (J / (g + 1)) := h2 ▸ h1
    _ ≤ 2 ^ N * (Real.exp (k + 1) * M ^ (1 / (g + 1 : ℝ))) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
    _ ≤ 2 ^ N * (3 ^ (k + 1) * M ^ (1 / (g + 1 : ℝ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h4 h5) (by positivity)
    _ = 2 ^ N * 3 ^ (k + 1) * M ^ (1 / (g + 1 : ℝ)) := by ring

theorem recursive_bound_succ (c : ℕ → ℕ) (J₀ : ℕ → ℕ → ℕ → ℕ) (n g : ℕ) :
    (exponent_bound_formula_number_field_counting_bounds_2 c J₀ (n + 1) g : ℝ) = 2 ^ ((n + 1) ^ (n + 1)) *
      3 ^ (J₀ n (c n) ((n + 1) ^ (n + 1) * (g + 1) - 1) + 1) := by
  simp only [exponent_bound_formula_number_field_counting_bounds_2, Nat.add_sub_cancel]
  push_cast
  ring

end recursive_exponential_cardinality

open recursive_exponential_cardinality in
theorem main_hypothesis_bundle : main_hypothesis_bundle_number_field_counting_bounds_2 := by
  intro c J₀ discriminant generated count d g m M hm hmM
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
    positivity
  | succ n =>
    set N : ℕ := Fintype.card (Fin (n + 1) → Fin (n + 1)) with hN
    have iterate_ideal : N = (n + 1) ^ (n + 1) := card_functions_fin_succ n
    have h_pos_n : 0 < N := Fintype.card_pos
    set e : ℕ := N * (g + 1) - 1
    have he1 : (e : ℝ) + 1 = N * (g + 1) := nat_sub_one_plus_one_eq N g h_pos_n
    set k : ℕ := J₀ n (c n) e
    have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast (le_trans hm hmM)
    have omega1_relation : (0 : ℝ) < M := by linarith
    have h_log_nonneg_4 : 0 ≤ Real.log M := Real.log_nonneg hM1
    set J : ℝ := max (k : ℝ) (1 + Real.log M)
    have h_left_kernel_3 : (k : ℝ) ≤ J := le_max_left _ _
    have h_nonneg_product_2 : 1 + Real.log M ≤ J := le_max_right _ _
    have cardinality_bound_3 : (m : ℝ) ≤ Real.exp J := by
      have h1 : (m : ℝ) ≤ M := by exact_mod_cast hmM
      have h2 : Real.exp (Real.log M) = M := Real.exp_log omega1_relation
      have h3 : Real.exp (Real.log M) ≤ Real.exp J := Real.exp_le_exp.mpr (by linarith)
      linarith
    set P : finite_dim_number_field → Prop := fun K => finrank ℚ K.1 = n + 1 ∧ (discr K.1).natAbs ≤ M ∧
      ∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr K.1 → p ∣ m
    have hgen : ∀ K : finite_dim_number_field, P K → ∃ α : (Fin (n + 1) → Fin (n + 1)) → K.1,
        IntermediateField.adjoin ℚ (Set.range α) = ⊤ ∧ ∀ π, α π = 0 ∨
          ∃ z, valuation_radical_condition.good_tuple_structure_density_approximation_conditions m π z ∧ ‖z‖ ≤ Real.exp ((c n : ℕ) * J) ∧ z 0 =
              valuation_radical_condition.derivation_extension_lattice_reduction.flatness_restrict K (α π) := by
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
        exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
    choose α h_adjoin_top h_alpha_prop using hgen
    let tuple : finite_dim_number_field → (Fin (n + 1) → Fin (n + 1)) → ℂ := fun K π =>
      if h : P K then valuation_radical_condition.derivation_extension_lattice_reduction.flatness_restrict K (α K h π) else 0
    have hinj : Set.InjOn tuple {K | P K} := by
      intro K₁ h₁ K₂ h₂ hg
      have h₁' : P K₁ := h₁
      have h₂' : P K₂ := h₂
      have complex_sign_to_zmod2 : (fun π => (α K₁ h₁' π : AlgebraicClosure ℚ)) = fun π =>
          (α K₂ h₂' π : AlgebraicClosure ℚ) := by
        funext π
        have := congrFun hg π
        have e₁ : tuple K₁ π = valuation_radical_condition.derivation_extension_lattice_reduction.flatness_restrict K₁ (α K₁ h₁' π) := dite_eq_left h₁'
        have e₂ : tuple K₂ π = valuation_radical_condition.derivation_extension_lattice_reduction.flatness_restrict K₂ (α K₂ h₂' π) := dite_eq_left h₂'
        rw [e₁, e₂] at this
        exact valuation_radical_condition.derivation_extension_lattice_reduction.alg_closure_to_complex_lift.toRingHom.injective this
      apply Subtype.ext
      rw [valuation_radical_condition.derivation_extension_lattice_reduction.adjoin_range_lift_eq_top K₁ _ (h_adjoin_top K₁ h₁'), valuation_radical_condition.derivation_extension_lattice_reduction.adjoin_range_lift_eq_top K₂
          _ (h_adjoin_top K₂ h₂'), complex_sign_to_zmod2]
    have hbound : ∀ t : Finset finite_dim_number_field, ↑t ⊆ {K | P K} →
        (t.card : ℝ) ≤ (Real.exp (J / (e + 1)) + 1) ^ N := by
      intro t ht
      let T : (Fin (n + 1) → Fin (n + 1)) → Finset ℂ :=
          fun π => (t.image fun K => tuple K π).erase 0
      have hT : ∀ π, ((T π).card : ℝ) ≤ Real.exp (J / (e + 1)) := by
        intro π
        refine count n (c n) e π J h_left_kernel_3 m (T π) hm cardinality_bound_3 fun y hy => ?_
        simp only [T, Finset.mem_erase, Finset.mem_image] at hy
        obtain ⟨hy0, K, hK, rfl⟩ := hy
        have hPK : P K := ht hK
        simp only [tuple, dite_eq_left hPK] at hy0 ⊢
        rcases h_alpha_prop K hPK π with h0 | ⟨z, hz, h_z_eq_neg_sum, norm_nonneg_z⟩
        · exact absurd (by rw [h0, map_zero] :
                             valuation_radical_condition.derivation_extension_lattice_reduction.flatness_restrict K (α K hPK π) = 0) hy0
        · exact ⟨z, hz, h_z_eq_neg_sum, norm_nonneg_z⟩
      have hsub : t.image tuple ⊆ Fintype.piFinset fun π => insert 0 (T π) := by
        intro y hy
        obtain ⟨K, hK, rfl⟩ := Finset.mem_image.mp hy
        rw [Fintype.mem_piFinset]
        intro π
        by_cases h0 : tuple K π = 0
        · rw [h0]; exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨h0, Finset.mem_image_of_mem _ hK⟩)
      have hcard : t.card = (t.image tuple).card :=
        (Finset.card_image_of_injOn (fun K₁ h₁ K₂ h₂ => hinj (ht h₁) (ht h₂))).symm
      have h1 : ((t.image tuple).card : ℝ) ≤ ∏ π, ((insert 0 (T π)).card : ℝ) := by
        have := Finset.card_le_card hsub
        rw [Fintype.card_piFinset] at this
        exact_mod_cast this
      have h2 : ∏ π, ((insert 0 (T π)).card : ℝ) ≤
          ∏ h_perm : Fin (n + 1) → Fin (n + 1), (Real.exp (J / (e + 1)) + 1) := by
        refine Finset.prod_le_prod₀ (fun π _ => Nat.cast_nonneg _) fun π _ => ?_
        have := Finset.card_insert_le (0 : ℂ) (T π)
        have h3 : ((insert 0 (T π)).card : ℝ) ≤ (T π).card + 1 := by exact_mod_cast this
        linarith [hT π]
      rw [Finset.prod_const, Finset.card_univ, ← hN] at h2
      rw [hcard]
      linarith
    apply valuation_radical_condition.derivation_extension_lattice_reduction.finite_finite_set_bounded
    intro t ht
    refine le_trans (hbound t ht) ?_
    have j_squared_eq_neg_one : 0 ≤ J := by linarith
    have h_j_le_integral : J ≤ k + 1 + Real.log M := max_le (by linarith) (by linarith)
    rw [he1, recursive_bound_succ, ← iterate_ideal]
    exact exp_plus_one_pow_bound N g k M J h_pos_n hM1 j_squared_eq_neg_one h_j_le_integral

end multivariate_polynomial_homogeneous.minimal_poly_height_bounds.number_field_counting_bounds_2

end

end
