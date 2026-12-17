module
public import Proofs.height_bound_predicates
public import Proofs.height_discriminant_bounds

@[expose] public section

namespace computable_height_bounds_2

open NumberField Module diophantine_approximation_height_bounds valuation_height_bounds_4 Polynomial

def bounding_expression_definition (A : ℕ → ℕ → ℕ) (d n N : ℕ) : ℕ :=
  2 * (24 * explicit_constant_bound_computable_height_bounds_2 d n + 6) +
    (∑ k ∈ Finset.range (d * n ^ 3 + 1), A k N) * (1 + explicit_constant_bound_computable_height_bounds_2 d n) +
    15 * explicit_constant_bound_computable_height_bounds_2 d n + 5

theorem bounding_expression_monotone {A A' : ℕ → ℕ → ℕ} (h : ∀ d n, A d n ≤ A' d n) (d n N : ℕ) :
    bounding_expression_definition A d n N ≤ bounding_expression_definition A' d n N := by
  unfold bounding_expression_definition
  gcongr with k
  exact h k N

theorem bounding_expression_computable {A : ℕ → ℕ → ℕ} (hA : Computable₂ A) :
    Computable (fun p : ℕ × ℕ × ℕ => bounding_expression_definition A p.1 p.2.1 p.2.2) := by
  have add : Computable₂ ((· + ·) : ℕ → ℕ → ℕ) := Primrec.nat_add.to_comp
  have mul : Computable₂ ((· * ·) : ℕ → ℕ → ℕ) := Primrec.nat_mul.to_comp
  have hd : Computable (fun p : ℕ × ℕ × ℕ => p.1) := Computable.fst
  have hn : Computable (fun p : ℕ × ℕ × ℕ => p.2.1) := Computable.fst.comp Computable.snd
  have hN : Computable (fun p : ℕ × ℕ × ℕ => p.2.2) := Computable.snd.comp Computable.snd
  have house_pow_le_pow_house : ∀ k : ℕ, Computable (fun p : ℕ × ℕ × ℕ => p.2.1 ^ k) := by
    intro k
    induction k with
    | zero => simpa using Computable.const 1
    | succ k ih => simpa [pow_succ] using mul.comp ih hn
  have hC : Computable (fun p : ℕ × ℕ × ℕ => explicit_constant_bound_computable_height_bounds_2 p.1 p.2.1) := by
    have c := fun m : ℕ => (Computable.const m : Computable fun _ : ℕ × ℕ × ℕ => m)
    unfold explicit_constant_bound_computable_height_bounds_2
    exact add.comp (add.comp (house_pow_le_pow_house 3) (mul.comp (add.comp (add.comp (house_pow_le_pow_house 2) hn) (c 1))
      (mul.comp (mul.comp (mul.comp (c 2) hd) (house_pow_le_pow_house 4)) (add.comp (mul.comp (add.comp
        (mul.comp hd (house_pow_le_pow_house 3)) (c 1)) (add.comp hn (c 2))) (c 1))))) (add.comp hn (c 2))
  have hS : Computable (fun p : ℕ × ℕ × ℕ =>
      ∑ k ∈ Finset.range (p.1 * p.2.1 ^ 3 + 1), A k p.2.2) := by
    refine (Computable.nat_rec (add.comp (mul.comp hd (house_pow_le_pow_house 3)) (Computable.const 1))
      (Computable.const 0) (h := fun p q => q.2 + A q.1 p.2.2) ?_).of_eq fun p => ?_
    · exact (add.comp (Computable.snd.comp Computable.snd)
        (hA.comp (Computable.fst.comp Computable.snd) (hN.comp Computable.fst))).to₂
    · induction p.1 * p.2.1 ^ 3 + 1 with
      | zero => simp
      | succ m ih => simp [Finset.sum_range_succ, ih]
  have c := fun m : ℕ => (Computable.const m : Computable fun _ : ℕ × ℕ × ℕ => m)
  unfold bounding_expression_definition
  exact add.comp (add.comp (add.comp (mul.comp (c 2) (add.comp (mul.comp (c 24) hC) (c 6)))
    (mul.comp hS (add.comp (c 1) hC))) (mul.comp (c 15) hC)) (c 5)

private theorem discr_nonneg_log (K : Type) [Field K] [NumberField K] :
    0 ≤ Real.log |(discr K : ℝ)| :=
  Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero K))

theorem bounding_expression_satisfies_asymptotic_bound {A : ℕ → ℕ → ℕ} (hA : diophantine_approximation_bound_computable_height_bounds_2 A) :
    asymptotic_bound_property_def (bounding_expression_definition A) := by
  intro d n N ε hn hε F _ _ h_g_bound_4 f bilinear_form_neg_left hroots h_deg S μ w x z hμ hw hz hx h_witness_3 hF
  obtain ⟨L, _, _, _, p, q, degree_of_bound, eigenvalue_property, h_approx_bound_12, eigvec_exists, existence_special_eigenvector⟩ :=
    three_independent_roots_explicit_bound d n F h_g_bound_4 f bilinear_form_neg_left hroots h_deg
  set ε' : ℝ := 1 / ((N : ℝ) + 1) with hε'
  have hε'0 : 0 ≤ ε' := by positivity
  have h_eps_identity : ε' ≤ 1 := by
    rw [hε', div_le_one (by positivity)]
    linarith [(N.cast_nonneg : (0 : ℝ) ≤ N)]
  set C : ℝ := (explicit_constant_bound_computable_height_bounds_2 d n : ℝ) with h_c_def_2
  have valuation_compat_3 : 0 ≤ C := Nat.cast_nonneg _
  set A' : ℝ := ((∑ k ∈ Finset.range (d * n ^ 3 + 1), A k N : ℕ) : ℝ) with hA'
  have h_decode_nonzero : 0 ≤ A' := Nat.cast_nonneg _
  have h_single_le_sum : ∀ k ≤ d * n ^ 3, (A k N : ℝ) ≤ A' := fun k hk => by
    rw [hA']
    exact_mod_cast Finset.single_le_sum (f := fun k => A k N) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 (by omega))
  have hDL := discr_nonneg_log L
  have a_jl_decomposition : ∀ y : L, y ≠ 0 → y ≠ 1 →
      ht y ≤ (1 + ε') * normalized_varying_places_height y + A' * (1 + Real.log |(discr L : ℝ)|) := fun y hy0 hy1 =>
    (hA _ N L rfl y hy0 hy1).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right (h_single_le_sum _ degree_of_bound) (by linarith)))
  have hg : (f.map (algebraMap F L)).natDegree ≤ n := natDegree_map_le.trans bilinear_form_neg_left
  have h_bound_37 : ∀ i, IsIntegral ℤ ((f.map (algebraMap F L)).coeff i) := fun i => by
    rw [coeff_map]
    exact (h_deg i).map (IsScalarTower.toAlgHom ℤ F L)
  have h_witt_cond : ∀ i, (q i = 1 ∧ (f.map (algebraMap F L)).IsRoot (p i)) ∨
      (p i = 1 ∧ q i = 0 ∧ (f.map (algebraMap F L)).natDegree < n) := fun i =>
    (existence_special_eigenvector i).imp id fun h => ⟨h.1, h.2.1, natDegree_map_le.trans_lt h.2.2⟩
  have hF' : eval_two_var_poly n (f.map (algebraMap F L)) (algebraMap F L x) (algebraMap F L z) =
      algebraMap F L μ * algebraMap F L w := by
    rw [homogenized_commutes_with_ring_hom, hF, map_mul]
  have key := height_ratio_bound_computable_height_bounds_2 a_jl_decomposition hε'0 hg h_bound_37 p q eigvec_exists h_witt_cond (primes_over_finite_set_valuation_height_bounds_5 L S)
    (algebraMap F L μ) (algebraMap F L w) (algebraMap F L x) (algebraMap F L z)
    ((_root_.map_ne_zero _).2 hμ) hw.preserved_under_extension_valuation_height_bounds_5_4 ((_root_.map_ne_zero _).2 hz) hx.preserved_under_extension_valuation_height_bounds_5_4
    h_witness_3.preserved_under_extension_valuation_height_bounds_5_4 hF'
  rw [← map_div₀, height_invariant_under_extension, height_invariant_under_extension] at key
  have sl_condition := card_primes_over_le_card_S (L := L) S
  have h_val_nonneg_2 := nonneg_valuation_height_bounds_5_2 (primes_over_finite_set_valuation_height_bounds_5 L S)
  have hμ0 := height_elem_nonneg μ
  have pm_intertwining : 0 ≤ poly_height f := Finset.sum_nonneg fun i _ => height_elem_nonneg _
  have vec_val_nonneg := discr_nonneg_log F
  set X := 1 + poly_height f + Real.log |(discr F : ℝ)| with hX
  have hX1 : 1 ≤ X := by linarith
  have hH : ∑ i, (ht (p i) + ht (q i)) ≤ 3 * C * X := by
    have h : ∀ i, ht (p i) + ht (q i) ≤ C * X := fun i =>
      (h_approx_bound_12 i).trans (mul_le_mul_of_nonneg_left (by linarith) valuation_compat_3)
    have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h i
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_ofNat] at this
    linarith
  have h_alg_indep_apply : 0 ≤ ∑ i, (ht (p i) + ht (q i)) :=
    Finset.sum_nonneg fun i _ => add_nonneg (height_elem_nonneg _) (height_elem_nonneg _)
  have e1 : (1 + ε') * (8 * ∑ i, (ht (p i) + ht (q i)) + 6) ≤ 2 * ((24 * C + 6) * X) :=
    mul_le_mul (by linarith) (by nlinarith) (by linarith) (by norm_num)
  have e2 : A' * (1 + Real.log |(discr L : ℝ)|) ≤ A' * ((1 + C) * X) :=
    mul_le_mul_of_nonneg_left (by nlinarith) h_decode_nonzero
  have eval_rename_sum_inr_eq_aeval_map : (1 + ε') * (sum_log_abs_norm_valuation_height_bounds_5 (primes_over_finite_set_valuation_height_bounds_5 L S) + ht μ) ≤ (1 + ε) * (sum_log_abs_norm_valuation_height_bounds_5 S + ht μ) :=
    mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  have bounded_rational_projection_from_linear_map : ((bounding_expression_definition A d n N : ℕ) : ℝ) * X =
      2 * ((24 * C + 6) * X) + A' * ((1 + C) * X) + 15 * C * X + 5 * X := by
    simp only [bounding_expression_definition, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, hA',
      h_c_def_2]
    ring
  rw [bounded_rational_projection_from_linear_map]
  nlinarith

end computable_height_bounds_2
