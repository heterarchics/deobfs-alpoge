import Proofs.local_height_telescoping

section

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
open entropy_decomposition_determinant normed_smul_metric_space

namespace height_cross_inequality

private theorem indicator_integral_min {c c' : ℝ} (hc : 0 ≤ c) (hc' : 0 ≤ c') :
    ∫ t, (Set.Ioc 0 c).indicator (1 : ℝ → ℝ) t * (Set.Ioc 0 c').indicator 1 t = min c c' := by
  have h : (fun t => (Set.Ioc 0 c).indicator (1 : ℝ → ℝ) t * (Set.Ioc 0 c').indicator 1 t) =
      (Set.Ioc 0 c ∩ Set.Ioc 0 c').indicator 1 := by
    rw [Set.inter_indicator_one]; rfl
  rw [h, integral_indicator_one (measurableSet_Ioc.inter measurableSet_Ioc), Set.Ioc_inter_Ioc,
      measureReal_def,
    Real.volume_Ioc, max_self, sub_zero, ENNReal.toReal_ofReal (le_min hc hc')]

private theorem indicator_product_integrable_step_function_variance_bounds (c c' : ℝ) :
    Integrable fun t => (Set.Ioc 0 c).indicator (1 : ℝ → ℝ) t * (Set.Ioc 0 c').indicator 1 t := by
  have h : (fun t => (Set.Ioc 0 c).indicator (1 : ℝ → ℝ) t * (Set.Ioc 0 c').indicator 1 t) =
      (Set.Ioc 0 c ∩ Set.Ioc 0 c').indicator 1 := by
    rw [Set.inter_indicator_one]; rfl
  rw [h, integrable_indicator_iff (measurableSet_Ioc.inter measurableSet_Ioc)]
  exact integrableOn_const (by rw [Set.Ioc_inter_Ioc, Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)

private theorem double_sum_min_nonneg_step_function_variance_bounds_3 {α : Type*} (s : Finset α) (u c : α → ℝ) (hc : ∀ k, 0 ≤ c k) :
    0 ≤ ∑ k ∈ s, ∑ l ∈ s, u k * u l * min (c k) (c l) := by
  let f : α → ℝ → ℝ := fun k => (Set.Ioc 0 (c k)).indicator 1
  calc (0 : ℝ) ≤ ∫ t, (∑ k ∈ s, u k * f k t) * (∑ l ∈ s, u l * f l t) :=
        integral_nonneg fun t => mul_self_nonneg _
    _ = ∑ k ∈ s, ∑ l ∈ s, u k * u l * min (c k) (c l) := by
      simp_rw [Finset.sum_mul_sum]
      rw [integral_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ =>
        ((indicator_product_integrable_step_function_variance_bounds (c k) (c l)).const_mul (u k * u l)).congr
            (Filter.Eventually.of_forall fun t => by
          simp only [f]; ring)]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [integral_finsetSum _ fun l _ =>
        ((indicator_product_integrable_step_function_variance_bounds (c k) (c l)).const_mul (u k * u l)).congr
            (Filter.Eventually.of_forall fun t => by
          simp only [f]; ring)]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [← indicator_integral_min (hc k) (hc l), ← integral_const_mul]
      congr 1; ext t; simp only [f]; ring

private theorem cross_variance_bound_setup (a b : ℕ → ℝ) (n m : ℕ) (ha : ∀ j, a j ≤ 1) (hb : ∀ i, b i ≤ 1)
    (t : ℝ) :
    let u : Option (ℕ ⊕ ℕ) → ℝ := fun k =>
        k.elim (-(∑ j ∈ Finset.range n, a j + t * ∑ i ∈ Finset.range m, b i))
      (Sum.elim (fun _ => 1) fun _ => t)
    let c : Option (ℕ ⊕ ℕ) → ℝ := fun k => k.elim 1 (Sum.elim a b)
    ∑ k ∈ ((Finset.range n).disjSum (Finset.range m)).insertNone,
      ∑ l ∈ ((Finset.range n).disjSum (Finset.range m)).insertNone, u k * u l * min (c k) (c l) =
    (∑ j ∈ Finset.range n, ∑ j' ∈ Finset.range n,
        min (a j) (a j') - (∑ j ∈ Finset.range n, a j) ^ 2) +
      2 * t * (∑ j ∈ Finset.range n, ∑ i ∈ Finset.range m, min (a j) (b i) -
        (∑ j ∈ Finset.range n, a j) * ∑ i ∈ Finset.range m, b i) +
      t ^ 2 * (∑ i ∈ Finset.range m, ∑ i' ∈ Finset.range m,
          min (b i) (b i') - (∑ i ∈ Finset.range m, b i) ^ 2) := by
  intro u c
  have ha' : ∀ j, min 1 (a j) = a j := fun j => min_eq_right (ha j)
  have ha'' : ∀ j, min (a j) 1 = a j := fun j => min_eq_left (ha j)
  have hb' : ∀ j, min 1 (b j) = b j := fun j => min_eq_right (hb j)
  have h_b_elem : ∀ j, min (b j) 1 = b j := fun j => min_eq_left (hb j)
  have comm : ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range n, min (b i) (a j) =
      ∑ j ∈ Finset.range n, ∑ i ∈ Finset.range m, min (a j) (b i) := by
    rw [Finset.sum_comm]; simp_rw [min_comm]
  simp only [Finset.sum_insertNone, Finset.sum_disjSum, u, c, Option.elim, Sum.elim_inl,
      Sum.elim_inr, ha', ha'', hb',
    h_b_elem, min_self, mul_one, one_mul]
  simp only [← Finset.mul_sum, Finset.sum_add_distrib, comm]
  ring

private theorem cross_variance_cauchy_schwarz (a b : ℕ → ℝ) (n m : ℕ) (ha0 : ∀ j, 0 ≤ a j) (ha : ∀ j, a j ≤ 1)
    (corollary_Q : ∀ i, 0 ≤ b i)
    (hb : ∀ i, b i ≤ 1) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hvx : x ^ 2 = ∑ j ∈ Finset.range n, ∑ j' ∈ Finset.range n,
        min (a j) (a j') - (∑ j ∈ Finset.range n, a j) ^ 2)
    (hvy : y ^ 2 = ∑ i ∈ Finset.range m, ∑ i' ∈ Finset.range m,
        min (b i) (b i') - (∑ i ∈ Finset.range m, b i) ^ 2) :
    ∑ j ∈ Finset.range n, ∑ i ∈ Finset.range m, min (a j) (b i) -
      (∑ j ∈ Finset.range n, a j) * ∑ i ∈ Finset.range m, b i ≤ x * y := by
  set C := ∑ j ∈ Finset.range n, ∑ i ∈ Finset.range m, min (a j) (b i) -
      (∑ j ∈ Finset.range n, a j) * ∑ i ∈ Finset.range m, b i
  have product_upper_set : ∀ t : ℝ, 0 ≤ y ^ 2 * (t * t) + 2 * C * t + x ^ 2 := fun t => by
    have h := double_sum_min_nonneg_step_function_variance_bounds_3 ((Finset.range n).disjSum (Finset.range m)).insertNone
      (fun k => k.elim (-(∑ j ∈ Finset.range n, a j + t * ∑ i ∈ Finset.range m, b i))
        (Sum.elim (fun _ => 1) fun _ => t)) (fun k => k.elim 1 (Sum.elim a b))
      (fun k => by rcases k with _ | k | k <;> simp [ha0, corollary_Q])
    rw [cross_variance_bound_setup a b n m ha hb t, ← hvx, ← hvy] at h
    linarith
  have d := discrim_le_zero product_upper_set
  rw [discrim] at d
  nlinarith [mul_nonneg hx hy]

private theorem double_sum_min_monotone {a : ℕ → ℝ} (ha : Monotone a) (n : ℕ) :
    ∑ j ∈ Finset.range n, ∑ j' ∈ Finset.range n, min (a j) (a j') =
      ∑ j ∈ Finset.range n, (2 * ((n : ℝ) - j) - 1) * a j := by
  induction n with
  | zero => simp
  | succ n ih =>
    have left : ∑ j ∈ Finset.range n, min (a j) (a n) = ∑ j ∈ Finset.range n, a j :=
      Finset.sum_congr rfl fun j hj => min_eq_left (ha (Finset.mem_range.1 hj).le)
    have right : ∑ j ∈ Finset.range n, min (a n) (a j) = ∑ j ∈ Finset.range n, a j :=
      Finset.sum_congr rfl fun j hj => min_eq_right (ha (Finset.mem_range.1 hj).le)
    have shift : ∑ j ∈ Finset.range n, (2 * (((n + 1 : ℕ) : ℝ) - j) - 1) * a j =
        ∑ j ∈ Finset.range n, (2 * ((n : ℝ) - j) - 1) * a j + 2 * ∑ j ∈ Finset.range n, a j := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      push_cast
      ring
    simp only [Finset.sum_range_succ, Finset.sum_add_distrib, left, right, ih, min_self, shift]
    push_cast
    ring

private theorem max_sub_zero_eq_sub_min (p q : ℝ) : max (p - q) 0 = p - min p q := by
  rcases le_total p q with h | h
  · rw [max_eq_right (sub_nonpos.2 h), min_eq_left h, sub_self]
  · rw [max_eq_left (sub_nonneg.2 h), min_eq_right h]

variable {A : masking_structure}

private theorem step_function_in_unit_interval (y : A.M.F) (s : ℝ) : 0 ≤ finite_strict_complete_distance.log_cubed_bound (y.step s) ∧
    finite_strict_complete_distance.log_cubed_bound (y.step s) ≤ 1 := by
  refine ⟨ENNReal.toReal_nonneg, (finite_strict_complete_distance.val_strictMono_x.monotone le_top).trans_eq ?_⟩
  rw [finite_strict_complete_distance.val_top_formula, A.top_val]
  simp

private theorem step_function_monotone_step_function_variance_bounds_3 (y : A.M.F) (R : ℕ) : Monotone fun j : ℕ =>
    finite_strict_complete_distance.log_cubed_bound (y.step ((R : ℝ) - j)) :=
  fun _ _ h => finite_strict_complete_distance.val_strictMono_x.monotone (y.anti (by gcongr))

private theorem variance_identity_for_step {y : A.M.F} {R : ℕ} (hy : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y R) :
    norm_from_origin y.shift_by_neg_mean ^ 2 = ∑ j ∈ Finset.range (2 * R), ∑ j' ∈ Finset.range (2 * R),
                     min (finite_strict_complete_distance.log_cubed_bound (y.step ((R : ℝ) - j))) (finite_strict_complete_distance.log_cubed_bound (y.step ((R : ℝ) - j'))) -
      (∑ j ∈ Finset.range (2 * R), finite_strict_complete_distance.log_cubed_bound (y.step ((R : ℝ) - j))) ^ 2 := by
  have mean := hy.F_image_has_zero_mean
  have norm := hy.rep_norm_squared
  rw [A.top_val] at mean norm
  have coeff : ∑ j ∈ Finset.range (2 * R),
      (2 * (((2 * R : ℕ) : ℝ) - j) - 1) * finite_strict_complete_distance.log_cubed_bound (y.step ((R : ℝ) - j)) =
      ∑ j ∈ Finset.range (2 * R), (2 * ((R : ℝ) - j) - 1) * finite_strict_complete_distance.log_cubed_bound (y.step ((R : ℝ) - j)) +
        2 * R * ∑ j ∈ Finset.range (2 * R), finite_strict_complete_distance.log_cubed_bound (y.step ((R : ℝ) - j)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    push_cast
    ring
  rw [step_function_structure_entropy_decomposition_determinant.proj_norm_sq_decomposition (show entropy_decomposition_determinant.top_val (A.M.Sub Unit) = 1 from A.top_val),
      double_sum_min_monotone (step_function_monotone_step_function_variance_bounds_3 y R),
    coeff, ← mean, norm]
  ring

end height_cross_inequality

open height_cross_inequality in
theorem main_theorem_main_estimates_and_descent_4 : height_cross_inequality := by
  intro A y z R' R hy hz
  have my := hy.F_image_has_zero_mean
  have substitution_preserves_property := hz.F_image_has_zero_mean
  rw [A.top_val, mul_one] at my substitution_preserves_property
  have block_to_move_alt := cross_variance_cauchy_schwarz (fun j => finite_strict_complete_distance.log_cubed_bound (y.step ((R' : ℝ) - j)))
      (fun i => finite_strict_complete_distance.log_cubed_bound (z.step ((R : ℝ) - i)))
    (2 * R') (2 * R) (fun j => (step_function_in_unit_interval y _).1) (fun j => (step_function_in_unit_interval y _).2)
        (fun i => (step_function_in_unit_interval z _).1)
    (fun i => (step_function_in_unit_interval z _).2) (norm_nonneg_normed_cone_structure_2 y.shift_by_neg_mean) (norm_nonneg_normed_cone_structure_2 z.shift_by_neg_mean) (variance_identity_for_step hy)
        (variance_identity_for_step hz)
  simp only [max_sub_zero_eq_sub_min, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul]
  rw [← my, ← substitution_preserves_property] at block_to_move_alt
  rw [← Finset.mul_sum, ← my]
  push_cast
  linarith [block_to_move_alt]

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent

end

end

section

open scoped ENNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
open entropy_decomposition_determinant NumberField

private abbrev const_matrix_unit {R : Type} (c : R) : Matrix Unit Unit R := Matrix.of fun _ _ => c

private theorem valuation_mul_main_estimates_and_descent {R : Type} [CommRing R] (a b : R) : const_matrix_unit (a * b) =
    const_matrix_unit a * const_matrix_unit b := by
  ext i j
  simp [Matrix.mul_apply]

private theorem valuation_add_main_estimates_and_descent {R : Type} [CommRing R] (a b : R) : const_matrix_unit (a + b) =
    const_matrix_unit a + const_matrix_unit b := by
  ext i j
  simp

private theorem op_monotone_x (A : masking_structure) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ]
    (t : Matrix κ ι A.computable_with_exp_bound)
    {S S' : (A.prime_subgroup ℓ).T.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι} (h : S ≤ S') : A.B.op ℓ t S ≤ A.B.op ℓ t S' := by
  rw [← sup_eq_right.2 h, A.B.op_sup]
  exact le_sup_left

private theorem op_le_identity (A : masking_structure) (ℓ : Nat.Primes) (c : A.computable_with_exp_bound) (U : A.M.Sub Unit) :
    A.B.op ℓ (const_matrix_unit c) (A.B.map_stab ℓ U) ≤ A.B.map_stab ℓ U := by
  refine (A.B.tate_data ℓ _ U).trans ((A.B.map_stab ℓ).mono ?_)
  have e : matrix_map_algebra_map_algebraic_number_theory_minkowski_3 (const_matrix_unit c) = ((c : A.F)) • (1 : Matrix Unit Unit A.F) := by
    ext i j
    simp
  rw [e]
  exact (matroid_structure_entropy_decomposition_determinant_2.Sub.submodule_map_smul_monotone _ _ U).trans (matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_one U).le

private theorem op_top_equals_o (A : masking_structure) (ℓ : Nat.Primes) : A.B.map_stab ℓ (⊤ : A.M.Sub Unit) =
    (A.prime_subgroup ℓ).T.o := by
  rw [A.B.uniform_avg_eq]
  exact (A.prime_subgroup ℓ).matrix_sub_top_eq_pow

private theorem op_bounded_by_o (A : masking_structure) (ℓ : Nat.Primes) (U : A.M.Sub Unit) : A.B.map_stab ℓ U ≤
    (A.prime_subgroup ℓ).T.o := by
  rw [← op_top_equals_o A ℓ]
  exact (A.B.map_stab ℓ).mono le_top

private theorem op_const_le_top (A : masking_structure) (ℓ : Nat.Primes) (c : A.computable_with_exp_bound) :
    A.B.op ℓ (const_matrix_unit c) (A.prime_subgroup ℓ).T.o ≤ (A.prime_subgroup ℓ).T.o := by
  rw [← op_top_equals_o A ℓ]
  exact op_le_identity A ℓ c ⊤

private theorem op_fixes_canonical_element (A : masking_structure) (ℓ : Nat.Primes) (m : ℕ) (hm : ¬ (ℓ : ℕ) ∣ m)
    (U : A.M.Sub Unit) :
    A.B.op ℓ (const_matrix_unit (m : A.computable_with_exp_bound)) (A.B.map_stab ℓ U) = A.B.map_stab ℓ U := by
  have e : const_matrix_unit (m : A.computable_with_exp_bound) = matrix_map_int_to_ring A.computable_with_exp_bound ((m : ℤ) • (1 : Matrix Unit Unit ℤ)) := by
    ext ⟨⟩ ⟨⟩
    simp [Matrix.natCast_apply]
  have hC : A.B.map_stab ℓ U ∈ (A.prime_subgroup ℓ).T.C Unit := (A.B.approx_dual_basis ℓ U).1.1
  have hm0 : (m : ℤ) ≠ 0 := by
    rintro h
    exact hm (by rw [Int.natCast_eq_zero.1 h]; exact dvd_zero _)
  have boolean_component_weight : padicValInt ℓ (m : ℤ) = 0 := by
    refine padicValInt.eq_zero_of_not_dvd ?_
    exact_mod_cast hm
  rw [e, A.B.op_matrix_map_eq, A.B.cross_rel ℓ _ hC _ hm0, boolean_component_weight, Nat.cast_zero]
  exact ring_like_structure_on_relation.shift_zero_eq_id_shift_lift_convexity hC

private theorem op_const_monotone_sub (A : masking_structure) (ℓ : Nat.Primes) (c : A.computable_with_exp_bound) {S : (A.prime_subgroup ℓ).T.tomatroid_structure_entropy_decomposition_determinant_2.Sub Unit}
    (h : S ≤ (A.prime_subgroup ℓ).T.o) : A.B.op ℓ (const_matrix_unit c) S ≤ A.B.op ℓ (const_matrix_unit c) (A.prime_subgroup ℓ).T.o :=
  op_monotone_x A ℓ _ h

private theorem op_meet_join_inequality (A : masking_structure) (ℓ : Nat.Primes) (α β : A.computable_with_exp_bound) (hαβ : not_divisible_linear_combination ℓ α β)
    (Y Z : (A.prime_subgroup ℓ).T.tomatroid_structure_entropy_decomposition_determinant_2.Sub Unit) (hY : A.B.op ℓ (const_matrix_unit α) (A.prime_subgroup ℓ).T.o ≤ Y)
    (morphism_evaluation_at_points : A.B.op ℓ (const_matrix_unit β) (A.prime_subgroup ℓ).T.o ≤ Z) (U : A.M.Sub Unit) :
    A.B.map_stab ℓ U ≤ (A.B.map_stab ℓ U ⊓ Y) ⊔ (A.B.map_stab ℓ U ⊓ Z) := by
  obtain ⟨x, y, m, hm, hxy⟩ := hαβ
  have part : ∀ (c d : A.computable_with_exp_bound) (W : (A.prime_subgroup ℓ).T.tomatroid_structure_entropy_decomposition_determinant_2.Sub Unit), A.B.op ℓ (const_matrix_unit c) (A.prime_subgroup ℓ).T.o ≤ W →
      A.B.op ℓ (const_matrix_unit (d * c)) (A.B.map_stab ℓ U) ≤ A.B.map_stab ℓ U ⊓ W := by
    intro c d W hW
    refine le_inf (op_le_identity A ℓ _ U) ?_
    rw [mul_comm, valuation_mul_main_estimates_and_descent, A.B.op_mul]
    exact (op_const_monotone_sub A ℓ c ((op_le_identity A ℓ d U).trans (op_bounded_by_o A ℓ U))).trans hW
  calc A.B.map_stab ℓ U = A.B.op ℓ (const_matrix_unit (m : A.computable_with_exp_bound)) (A.B.map_stab ℓ U) := (op_fixes_canonical_element A ℓ m hm U).symm
    _ = A.B.op ℓ (const_matrix_unit (x * α) + const_matrix_unit (y * β)) (A.B.map_stab ℓ U) := by rw [← valuation_add_main_estimates_and_descent, hxy]
    _ ≤ _ := (A.B.op_add ℓ _ _ _).trans (sup_le_sup (part α x Y hY) (part β y Z morphism_evaluation_at_points))

private theorem rel_distributes_over_meet (A : masking_structure) (ℓ : Nat.Primes) (α β : A.computable_with_exp_bound) (hαβ : not_divisible_linear_combination ℓ α β)
    (Y Z : (A.prime_subgroup ℓ).T.tomatroid_structure_entropy_decomposition_determinant_2.Sub Unit) (hY : A.B.op ℓ (const_matrix_unit α) (A.prime_subgroup ℓ).T.o ≤ Y)
    (morphism_evaluation_at_points : A.B.op ℓ (const_matrix_unit β) (A.prime_subgroup ℓ).T.o ≤ Z) (U : A.M.Sub Unit) :
    (A.prime_subgroup ℓ).T.rel (A.B.map_stab ℓ U) Y + (A.prime_subgroup ℓ).T.rel (A.B.map_stab ℓ U) Z =
      (A.prime_subgroup ℓ).T.rel (A.B.map_stab ℓ U) (Y ⊓ Z) := by
  have val_add_lattice := (A.prime_subgroup ℓ).T.rel_modular_law_pair (A := A.B.map_stab ℓ U) (B := A.B.map_stab ℓ U)
      (a := A.B.map_stab ℓ U ⊓ Y)
    (b := A.B.map_stab ℓ U ⊓ Z) inf_le_left inf_le_left
  rw [(A.prime_subgroup ℓ).T.rel_inf_eq_rel, (A.prime_subgroup ℓ).T.rel_inf_eq_rel, sup_idem, inf_idem,
    (A.prime_subgroup ℓ).T.rel_eq_zero_of_le_modular_lattice_metric (op_meet_join_inequality A ℓ α β hαβ Y Z hY morphism_evaluation_at_points U), zero_add] at val_add_lattice
  rw [val_add_lattice, ← (A.prime_subgroup ℓ).T.rel_inf_eq_rel (A.B.map_stab ℓ U) (Y ⊓ Z)]
  congr 1
  rw [inf_inf_inf_comm, inf_idem]

private theorem coprime_mul_right_main_estimates_and_descent_3 {R : Type} [CommRing R] (ℓ : Nat.Primes) {a b c : R}
    (hb : not_divisible_linear_combination ℓ a b)
    (hc : not_divisible_linear_combination ℓ a c) : not_divisible_linear_combination ℓ a (b * c) := by
  obtain ⟨x, y, m, hm, h⟩ := hb
  obtain ⟨x', y', m', hm', h'⟩ := hc
  refine ⟨x * x' * a + x * y' * c + y * b * x', y * y', m * m', fun hd => ?_, ?_⟩
  · rcases (Nat.Prime.dvd_mul ℓ.2).1 hd with hd | hd
    exacts [hm hd, hm' hd]
  · push_cast
    rw [← h, ← h']
    ring

private theorem coprime_one_right_x {R : Type} [CommRing R] (ℓ : Nat.Primes) (a : R) : not_divisible_linear_combination ℓ a 1 :=
  ⟨0, 1, 1, ℓ.2.one_lt.ne' ∘ Nat.eq_one_of_dvd_one, by simp⟩

theorem pairwise_coprime_lattice_sum_main_estimates_and_descent_3 : pairwise_coprime_lattice_sum_main_estimates_and_descent_2 := by
  intro A ℓ k a Y X U co_intertwining hY
  classical
  have main : ∀ s : Finset (Fin k), ∑ v ∈ s, (A.prime_subgroup ℓ).T.rel (A.B.map_stab ℓ U) (Y v) =
      (A.prime_subgroup ℓ).T.rel (A.B.map_stab ℓ U) (s.inf Y) ∧ A.B.op ℓ (const_matrix_unit (∏ v ∈ s, a v)) (A.prime_subgroup ℓ).T.o ≤
          s.inf Y := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨by simp [(A.prime_subgroup ℓ).T.rel_eq_zero_of_le_modular_lattice_metric le_top], le_top⟩
    | insert v s boolean_component_weight ih =>
      have hcop : not_divisible_linear_combination ℓ (a v) (∏ w ∈ s, a w) :=
        Finset.prod_induction _ _ (fun _ _ => coprime_mul_right_main_estimates_and_descent_3 ℓ) (coprime_one_right_x ℓ _)
          fun w hw => co_intertwining (fun e => boolean_component_weight (e ▸ hw))
      rw [Finset.sum_insert boolean_component_weight, Finset.inf_insert, Finset.prod_insert boolean_component_weight, ih.1]
      refine ⟨rel_distributes_over_meet A ℓ _ _ hcop _ _ (hY v).1 ih.2 U, le_inf ?_ ?_⟩
      · rw [valuation_mul_main_estimates_and_descent, A.B.op_mul]
        exact (op_monotone_x A ℓ _ (op_const_le_top A ℓ _)).trans (hY v).1
      · rw [mul_comm, valuation_mul_main_estimates_and_descent, A.B.op_mul]
        exact (op_monotone_x A ℓ _ (op_const_le_top A ℓ _)).trans ih.2
  rw [(main Finset.univ).1]
  exact (A.prime_subgroup ℓ).T.rel_antimono_right _ (Finset.le_inf fun v _ => (hY v).2)

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent

end

end

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
open entropy_decomposition_determinant

namespace matrix_annihilation_property

def hilbert_bunke_matrix {R : Type} [CommRing R] (s Q : R) (e : ℕ) : Matrix (Fin e) (Fin (e + 1)) R :=
  fun i j => if (i : ℕ) < j then s ^ ((j : ℕ) - i - 1) * Q ^ (e - 1 - ((j : ℕ) - i - 1)) else 0

theorem matrix_mul_companion_entry {R : Type} [CommRing R] {m e : ℕ} (r : Matrix (Fin m) (Fin (e + 1)) R)
    (α β : R) (i : Fin m) (k : Fin e) :
    (r * matrix_step_filtration_foundations.bidiagonal_matrix α β e) i k = r i k.succ * α + r i k.castSucc * β := by
  have h₁ : ∀ j : Fin (e + 1), ((j : ℕ) = k + 1) ↔ j = k.succ := fun j => by simp [Fin.ext_iff]
  have h₂ : ∀ j : Fin (e + 1), ((j : ℕ) = k) ↔ j = k.castSucc := fun j => by simp [Fin.ext_iff]
  simp only [Matrix.mul_apply, matrix_step_filtration_foundations.bidiagonal_matrix, mul_add, Finset.sum_add_distrib, mul_ite,
      mul_zero, h₁, h₂,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

end matrix_annihilation_property

open matrix_annihilation_property in
theorem matrix_annihilator_existence_theorem : matrix_annihilation_property := by
  intro R _ s Q e
  refine ⟨hilbert_bunke_matrix s Q e, ?_, ?_⟩
  · ext i k
    rw [matrix_mul_companion_entry]
    simp only [hilbert_bunke_matrix, Fin.val_succ, Fin.val_castSucc, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul]
    rcases lt_trichotomy (i : ℕ) k with h | h | h
    · have kernel_nonzero : i ≠ k := fun h' => by rw [h'] at h; exact lt_irrefl _ h
      obtain ⟨c, hc⟩ : ∃ c, (k : ℕ) = i + c + 1 := ⟨k - i - 1, by omega⟩
      have hk := k.isLt
      have h₁ : (k : ℕ) + 1 - i - 1 = c + 1 := by omega
      have h₂ : (k : ℕ) - i - 1 = c := by omega
      have h₃ : e - 1 - c = (e - 1 - (c + 1)) + 1 := by omega
      rw [ite_eq_left (by omega), ite_eq_left h, ite_eq_right kernel_nonzero, h₁, h₂, h₃]
      ring
    · have hik : i = k := Fin.ext h
      have hk := k.isLt
      have h₃ : e = (e - 1) + 1 := by omega
      rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left hik]
      simp only [h, Nat.add_sub_cancel_left, Nat.sub_self, pow_zero, one_mul, Nat.sub_zero, mul_one]
      conv_rhs => rw [h₃]
      ring
    · have kernel_nonzero : i ≠ k := fun h' => by rw [h'] at h; exact lt_irrefl _ h
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right kernel_nonzero]
      ring
  · intro i j
    by_cases h : (i : ℕ) < j
    · have hj := j.isLt
      exact Or.inr ⟨(j : ℕ) - i - 1, by omega, by simp only [hilbert_bunke_matrix, ite_eq_left h]⟩
    · exact Or.inl (by simp only [hilbert_bunke_matrix, ite_eq_right h])

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent

end
