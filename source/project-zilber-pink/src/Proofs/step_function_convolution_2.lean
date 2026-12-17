module

public import Proofs.step_filtration_bounds
import Proofs.step_function_convolution
import Proofs.step_function_lipschitz_2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace entropy_decomposition_determinant.measure_minkowski_constructions.step_refinement_convolution
open normed_smul_metric_space

section Order
variable {L : Type*} [Lattice L] [OrderBot L] [IsModularLattice L] {r : ℕ} {Y Z : ℤ → L}

private theorem convolution_sum_decomposition (hY : ideal_norm_height_bounds.antitone_bounded_sequence r Y) (one_point_weighted_sum_probabilistic_independence_bounds : ideal_norm_height_bounds.antitone_bounded_sequence r Z)
    (h0 : Y (-r) = Z (-r)) (hc : ∀ i j, Y i ≤ Z j ∨ Z j ≤ Y i) (χ : L → ℝ) (h₀ : χ ⊥ = 0) :
    ∑ i ∈ Finset.Ioc (-(2 * r : ℤ)) (2 * r), χ (ideal_norm_height_bounds.conv r Y Z i) =
      ∑ i ∈ Finset.Ioc (-(r : ℤ)) r, (χ (Y i) + χ (Z i)) := by
  let P : L → Prop := fun a => a = ⊥ ∨ ∃ j, a = Y j ∨ a = Z j
  have cmp : ∀ a b, P a → P b → a ≤ b ∨ b ≤ a := by
    rintro a b (rfl | ⟨i, rfl | rfl⟩) (rfl | ⟨j, rfl | rfl⟩)
    all_goals first
      | exact Or.inl bot_le | exact Or.inr bot_le | exact hc i j | exact (hc j i).symm
      | exact ((le_total i j).imp (hY.anti ·) (hY.anti ·)).symm
      | exact ((le_total i j).imp (one_point_weighted_sum_probabilistic_independence_bounds.anti ·) (one_point_weighted_sum_probabilistic_independence_bounds.anti ·)).symm
  obtain ⟨q, hq⟩ : ∃ q : ℕ, 2 * r ≤ 2 ^ q := ⟨2 * r, Nat.lt_two_pow_self.le⟩
  have key (χ : L → ℝ) (h₀ : χ ⊥ = 0) := ideal_norm_height_bounds.conv_subadditivity_bound hY one_point_weighted_sum_probabilistic_independence_bounds hq h0 P
    (fun j => ⟨.inr ⟨j, .inl rfl⟩, .inr ⟨j, .inr rfl⟩⟩)
    (fun a b ha hb => (cmp a b ha hb).elim (fun h => (sup_eq_right.2 h).symm ▸ hb)
      fun h => (sup_eq_left.2 h).symm ▸ ha)
    (fun a b ha hb => (cmp a b ha hb).elim (fun h => (inf_eq_left.2 h).symm ▸ ha)
      fun h => (inf_eq_right.2 h).symm ▸ hb)
    χ h₀ 0 fun a b ha hb => by
      rcases cmp a b ha hb with h | h
      · rw [sup_eq_right.2 h, inf_eq_left.2 h]; linarith
      · rw [sup_eq_left.2 h, inf_eq_right.2 h]; linarith
  have h₁ := key (-χ ·) (by simp [h₀])
  simp only [mul_zero, sub_zero, ← neg_add, Finset.sum_neg_distrib, neg_le_neg_iff] at h₁
  exact le_antisymm h₁ (by simpa using key χ h₀)

end Order

section admissible_sequence_structure
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} {y y' : M.F} {ρ ρ' : ℕ}

private theorem ioc_sum_additivity (f : ℤ → ℝ) {a b c : ℤ} (h₁ : a ≤ b) (h₂ : b ≤ c) :
    ∑ i ∈ Finset.Ioc a b, f i + ∑ i ∈ Finset.Ioc b c, f i = ∑ i ∈ Finset.Ioc a c, f i := by
  rw [← Finset.sum_union (Finset.disjoint_left.2 fun i hi hi' => by
    simp only [Finset.mem_Ioc] at hi hi'; omega)]
  congr 1; ext i; simp only [Finset.mem_union, Finset.mem_Ioc]; omega

private theorem step_is_top_below_bound (h : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y ρ) {i : ℤ} (hi : i ≤ -(ρ : ℤ)) : y.step i = ⊤ := by
  have le := y.anti (show (i : ℝ) ≤ -(ρ : ℝ) by exact_mod_cast hi)
  rw [h.2.1] at le
  exact top_unique le

private theorem step_above_support_is_bot (h : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y ρ) {i : ℤ} (hi : (ρ : ℤ) < i) : y.step i = ⊥ := by
  have le := y.anti (show (ρ : ℝ) + 1 ≤ i by exact_mod_cast Int.add_one_le_iff.2 hi)
  rw [h.2.2] at le
  exact le_bot_iff.1 le

private theorem step_sum_extension (h : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y ρ) (φ : M.Sub Unit → ℝ) (k : ℕ) :
    ∑ i ∈ Finset.Ioc (-((ρ + k : ℕ) : ℤ)) (ρ + k : ℕ), φ (y.step i) =
      ∑ i ∈ Finset.Ioc (-(ρ : ℤ)) ρ, φ (y.step i) + k * (φ ⊤ + φ ⊥) := by
  have e1 := ioc_sum_additivity (fun i : ℤ => φ (y.step i))
    (show -((ρ + k : ℕ) : ℤ) ≤ -(ρ : ℤ) by omega) (show -(ρ : ℤ) ≤ ρ by omega)
  have e2 := ioc_sum_additivity (fun i : ℤ => φ (y.step i))
    (show -((ρ + k : ℕ) : ℤ) ≤ ρ by omega) (show (ρ : ℤ) ≤ (ρ + k : ℕ) by omega)
  have t1 : ∑ i ∈ Finset.Ioc (-((ρ + k : ℕ) : ℤ)) (-(ρ : ℤ)), φ (y.step i) = k * φ ⊤ := by
    rw [Finset.sum_congr rfl fun i hi => by rw [step_is_top_below_bound h (Finset.mem_Ioc.1 hi).2],
      Finset.sum_const,
      Int.card_Ioc, nsmul_eq_mul, show (-(ρ : ℤ) - -((ρ + k : ℕ) : ℤ)).toNat = k by omega]
  have t2 : ∑ i ∈ Finset.Ioc (ρ : ℤ) (ρ + k : ℕ), φ (y.step i) = k * φ ⊥ := by
    rw [Finset.sum_congr rfl fun i hi => by rw [step_above_support_is_bot h (Finset.mem_Ioc.1 hi).1],
      Finset.sum_const,
      Int.card_Ioc, nsmul_eq_mul, show (((ρ + k : ℕ) : ℤ) - ρ).toNat = k by omega]
  linarith

private theorem step_of_binary_op (h : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y ρ) (h' : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y' ρ') (c : ℝ) :
    (y ⊞₂ y').step c =
      ideal_norm_height_bounds.conv (ρ + ρ') (fun j : ℤ => y.step j) (fun j : ℤ => y'.step j) ⌈c⌉ := by
  have hy : step_function_is_staircase y 1 ((ρ + ρ' : ℕ) : ℝ) := bounded_at_one_iff.2 (h.Le_antitone (Nat.le_add_right ρ ρ'))
  have hy' : step_function_is_staircase y' 1 ((ρ + ρ' : ℕ) : ℝ) := bounded_at_one_iff.2 (h'.Le_antitone (Nat.le_add_left ρ' ρ))
  rw [step_function_is_staircase.convolution_step_as_discrete_conv one_pos hy hy' c]
  simp only [div_one, mul_one, Nat.floor_natCast]

private theorem binary_op_preserves_step_class (h : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y ρ) (h' : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y' ρ') :
    matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (y ⊞₂ y') (ρ + ρ') := by
  refine ⟨fun a => by rw [step_of_binary_op h h', step_of_binary_op h h', Int.ceil_intCast], ?_, ?_⟩
  · have le := step_function_structure_entropy_decomposition_determinant.step_inf_le_binary_sup_step y y' (-(ρ : ℝ)) (-(ρ' : ℝ))
    rw [h.2.1, h'.2.1, top_inf_eq,
      show -(ρ : ℝ) + -(ρ' : ℝ) = -((ρ + ρ' : ℕ) : ℝ) by push_cast; ring] at le
    exact top_unique le
  · rw [step_of_binary_op h h', show ((ρ + ρ' : ℕ) : ℝ) + 1 = ((ρ + ρ' + 1 : ℤ) : ℝ) by push_cast; ring,
      Int.ceil_intCast]
    refine le_bot_iff.1 (Finset.sup_le fun j _ => ?_)
    dsimp only
    rcases le_or_gt j ρ with hj | hj
    · rw [step_above_support_is_bot h' (show (ρ' : ℤ) < ρ + ρ' + 1 - j by omega)]; exact inf_le_right
    · rw [step_above_support_is_bot h hj]; exact inf_le_left

theorem step_sum_additivity_step_refinement_convolution (h : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y ρ) (h' : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y' ρ') (hc : step_comparability y y')
    (φ : M.Sub Unit → ℝ) :
    ∑ i ∈ Finset.Ioc (-((ρ + ρ' : ℕ) : ℤ)) (ρ + ρ' : ℕ), φ ((y ⊞₂ y').step i) =
      ∑ i ∈ Finset.Ioc (-(ρ : ℤ)) ρ, φ (y.step i) +
        ∑ i ∈ Finset.Ioc (-(ρ' : ℤ)) ρ', φ (y'.step i) := by
  obtain ⟨r, hr⟩ : ∃ r, r = ρ + ρ' := ⟨_, rfl⟩
  rw [← hr]
  have hb : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (y ⊞₂ y') r := hr ▸ binary_op_preserves_step_class h h'
  have hconv : ∀ x : ℤ,
      ideal_norm_height_bounds.conv r (fun j : ℤ => y.step j) (fun j : ℤ => y'.step j) x = (y ⊞₂ y').step x :=
    fun x => by rw [hr, step_of_binary_op h h', Int.ceil_intCast]
  have hy := (step_function_is_staircase.step_function_finite_support_bound_step_function_discretization_3 one_pos (bounded_at_one_iff.2 (h.Le_antitone (Nat.le_add_right ρ ρ'))) (r := r)
    (by rw [div_one, Nat.floor_natCast, hr])).1
  have hy' := (step_function_is_staircase.step_function_finite_support_bound_step_function_discretization_3 one_pos (bounded_at_one_iff.2 (h'.Le_antitone (Nat.le_add_left ρ' ρ))) (r := r)
    (by rw [div_one, Nat.floor_natCast, hr])).1
  simp only [mul_one] at hy hy'
  have h0 : y.step ((-(r : ℤ) : ℤ) : ℝ) = y'.step ((-(r : ℤ) : ℤ) : ℝ) := by
    rw [step_is_top_below_bound (h.Le_antitone (hr ▸ Nat.le_add_right ρ ρ')) le_rfl,
      step_is_top_below_bound (h'.Le_antitone (hr ▸ Nat.le_add_left ρ' ρ)) le_rfl]
  have main := convolution_sum_decomposition hy hy' h0 (fun i j => hc i j) (fun S => φ S - φ ⊥) (sub_self _)
  simp only [hconv, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_const, Int.card_Ioc, nsmul_eq_mul] at main
  have a1 := step_sum_extension hb φ r
  have a2 := step_sum_extension h φ ρ'
  have a3 := step_sum_extension h' φ ρ
  rw [← hr] at a2
  rw [show ρ' + ρ = r by omega] at a3
  have hrR : (r : ℝ) = ρ + ρ' := by rw [hr]; push_cast; ring
  rw [show -((r + r : ℕ) : ℤ) = -(2 * r : ℤ) by push_cast; ring,
    show ((r + r : ℕ) : ℤ) = 2 * r by push_cast; ring] at a1
  rw [show (2 * (r : ℤ) - -(2 * r)).toNat = 4 * r by omega,
    show ((r : ℤ) - -r).toNat = 2 * r by omega] at main
  push_cast at main
  linear_combination -a1 + main + a2 + a3 - (φ ⊤ + φ ⊥) * hrR

theorem sub_unit_property (U : M.Sub Unit) : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (step_function_structure_entropy_decomposition_determinant.lift_equiv U : M.F) 1 := by
  refine ⟨fun a => ?_, step_function_structure_entropy_decomposition_determinant.step_eq_top_when_a_nonpos U (by norm_num),
    step_function_structure_entropy_decomposition_determinant.step_eq_bot_when_a_gt_one U (by norm_num)⟩
  have h0 : ((⌈a⌉ : ℤ) : ℝ) ≤ 0 ↔ a ≤ 0 := by rw [Int.cast_nonpos, Int.ceil_nonpos]
  have h1 : ((⌈a⌉ : ℤ) : ℝ) ≤ 1 ↔ a ≤ 1 := by
    rw [show (1 : ℝ) = ((1 : ℤ) : ℝ) by norm_num, Int.cast_le, Int.ceil_le]
  simp only [step_function_structure_entropy_decomposition_determinant.indicator_step_value, h0, h1]

end admissible_sequence_structure

section relation_path_of_length
variable {L : Type*} [valued_complete_lattice L] {y y' w w' : step_function_structure_entropy_decomposition_determinant L}

def step_in_W_iff (w y : step_function_structure_entropy_decomposition_determinant L) : Prop := ∀ a, w.step a = ⊤ ∨ w.step a = ⊥ ∨ ∃ b, w.step a = y.step b

theorem step_in_W_iff.equivalence_respects_relation (h : step_in_W_iff w y) (h' : step_in_W_iff w' y') (hc : step_comparability y y') : step_comparability w w' := by
  intro a b
  rcases h a with ha | ha | ⟨c, hca⟩
  · exact Or.inr (by rw [ha]; exact le_top)
  · exact Or.inl (by rw [ha]; exact bot_le)
  rcases h' b with hb | hb | ⟨e, h_remainder_18⟩
  · exact Or.inl (by rw [hb]; exact le_top)
  · exact Or.inr (by rw [hb]; exact bot_le)
  · rw [hca, h_remainder_18]; exact hc c e

theorem step_in_W_iff.translate_step (h : step_in_W_iff w y) (c : ℝ) : step_in_W_iff (w.translate_step c) y := fun a => by
  rw [step_function_structure_entropy_decomposition_determinant.shift_step_eq_translate]; exact h (a - c)

theorem scaled_element_relation (y : step_function_structure_entropy_decomposition_determinant L) (a : ℝ≥0) : step_in_W_iff (y.is_rat_trunc a) y := fun b => by
  rw [step_function_structure_entropy_decomposition_determinant.restrict_step_eq_ite]
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr (Or.inr ⟨b, rfl⟩)
  · exact Or.inr (Or.inl rfl)

theorem scalar_multiple_relation (y : step_function_structure_entropy_decomposition_determinant L) (t : ℝ≥0) : step_in_W_iff (t • y) y := fun b => by
  rcases eq_or_ne t 0 with rfl | ht
  · rw [normed_smul_metric_space.zero_smul', step_function_structure_entropy_decomposition_determinant.zero_step_in_distinguished_subset]
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr ⟨b / t, step_function_structure_entropy_decomposition_determinant.smul_step_eq_apply ht y b⟩)

theorem sub_unit_order_implies_equivalence {U U' : L} (h : U' ≤ U) : step_comparability (step_function_structure_entropy_decomposition_determinant.lift_equiv U) (step_function_structure_entropy_decomposition_determinant.lift_equiv U') := by
  intro a b
  simp only [step_function_structure_entropy_decomposition_determinant.indicator_step_value]
  split_ifs <;> simp [h]

end relation_path_of_length

section measure_minkowski_constructions
variable {A : matroid_structure_entropy_decomposition_determinant_3} (d : entropy_structure A) {y y' : A.M.F} {ρ ρ' : ℕ}

private theorem derivative_as_step_sum (h : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y ρ) :
    d.D y = -∑ i ∈ Finset.Ioc (-(ρ : ℤ)) ρ, d.deg (y.step i) := by
  rw [entropy_structure.D,
    (bounded_at_one_iff.2 h).integral_equals_finite_sum one_pos d.deg d.algebraic_independence_from_number_field d.degree_top_eq_zero_height_and_prime_bounds_2 (r := ρ) (by simp)]
  simp

theorem D_add_le (successor_x : A.finite_step_range_condition y) (h_exists_3 : A.finite_step_range_condition y') (h : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y ρ) (h' : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y' ρ')
    (hc : step_comparability y y') :
    d.D (y ⊞₂ y') = d.D y + d.D y' := by
  rw [derivative_as_step_sum d (binary_op_preserves_step_class h h'), derivative_as_step_sum d h, derivative_as_step_sum d h', step_sum_additivity_step_refinement_convolution h h' hc d.deg]
  ring

theorem additivity_step_refinement_convolution (h : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y ρ) (h' : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y' ρ') (hc : step_comparability y y') (z : A.M.F) (r : ℕ)
    (t : ℚ) :
    d.cross_entropy_sum (y ⊞₂ y') z (ρ + ρ') r t = d.cross_entropy_sum y z ρ r t + d.cross_entropy_sum y' z ρ' r t := by
  simp only [entropy_structure.cross_entropy_sum]
  exact step_sum_additivity_step_refinement_convolution h h' hc fun S =>
    d.entropy_with_trivial_index (matroid_structure_entropy_decomposition_determinant_3.step_submodule_from_function z r) (power_matrix_unit_fin t r) S - finite_strict_complete_distance.theta_log_map S * (z.step_mean * Real.log |(t : ℝ)|)

theorem equals_step_refinement_convolution (ℓ : Nat.Primes) (U U' : A.M.Sub Unit) :
    A.vec_single_of_vanishing ℓ (step_function_structure_entropy_decomposition_determinant.lift_equiv U) (step_function_structure_entropy_decomposition_determinant.lift_equiv U') = A.prime_join_defect ℓ U U' := by
  have hU : step_function_is_staircase (step_function_structure_entropy_decomposition_determinant.lift_equiv U : A.M.F) 1 ((1 : ℕ) : ℝ) := bounded_at_one_iff.2 (sub_unit_property U)
  have hU' : step_function_is_staircase (step_function_structure_entropy_decomposition_determinant.lift_equiv U' : A.M.F) 1 ((1 : ℕ) : ℝ) := bounded_at_one_iff.2 (sub_unit_property U')
  rw [matroid_structure_entropy_decomposition_determinant_3.discrete_sum_with_lattice ℓ one_pos hU hU']
  simp only [step_function_is_staircase.add_step_in_D one_pos hU hU']
  simp only [Nat.cast_one, div_one, Nat.floor_one, mul_one, one_mul]
  rw [show Finset.Ioc (-2 : ℤ) 2 = {-1, 0, 1, 2} by decide,
    show Finset.Icc (-(1 : ℤ)) 1 = {-1, 0, 1} by decide]
  have r1 : (A.pl ℓ).T.rel (A.conjugate_tau ℓ (⊤ : A.M.Sub Unit)) (A.conjugate_tau ℓ ⊤ ⊔ A.conjugate_tau ℓ U) = 0 :=
    (A.pl ℓ).T.rel_zero_of_le le_sup_left
  have r2 :
      (A.pl ℓ).T.rel (A.conjugate_tau ℓ (⊤ : A.M.Sub Unit)) (A.conjugate_tau ℓ U' ⊔ (A.conjugate_tau ℓ ⊤ ⊔ A.conjugate_tau ℓ U)) = 0 :=
    (A.pl ℓ).T.rel_zero_of_le (le_sup_left.trans le_sup_right)
  have minimum_exponential_sum_implies_zero_derivative : ∀ S : A.M.Sub Unit, (A.pl ℓ).T.rel (A.conjugate_tau ℓ S) (A.conjugate_tau ℓ S) = 0 := fun S =>
    (A.pl ℓ).T.rel_zero_of_le le_rfl
  simp [step_function_structure_entropy_decomposition_determinant.indicator_step_value]
  rw [r1, r2, ite_eq_left (by norm_num), matroid_structure_entropy_decomposition_determinant_3.lattice_map_bot_is_bot, bot_sup_eq, bot_sup_eq, minimum_exponential_sum_implies_zero_derivative, sup_comm U' U,
    sup_comm (A.conjugate_tau ℓ U') (A.conjugate_tau ℓ U)]
  simp [matroid_structure_entropy_decomposition_determinant_3.prime_join_defect]

theorem formula_step_refinement_convolution {U U' : A.M.Sub Unit} (h : A.sub_module_closure_inductive U) (h' : A.sub_module_closure_inductive U') (t : ℝ≥0) (c c' : ℝ) :
    d.joint_deficiency ((t • step_function_structure_entropy_decomposition_determinant.lift_equiv U).translate_step c) ((t • step_function_structure_entropy_decomposition_determinant.lift_equiv U').translate_step c') =
      t * (d.deg (U ⊔ U') + d.deg (U ⊓ U') -
      d.deg U - d.deg U' - ∑' ℓ : Nat.Primes, Real.log ℓ * A.prime_join_defect ℓ U U') := by
  have height_product_bound_height_invariance_and_dependence : (t • step_function_structure_entropy_decomposition_determinant.lift_equiv U).translate_step c ⊞₂ (t • step_function_structure_entropy_decomposition_determinant.lift_equiv U').translate_step c' =
      (t • (step_function_structure_entropy_decomposition_determinant.lift_equiv (U ⊔ U') ⊞₂ step_function_structure_entropy_decomposition_determinant.lift_equiv (U ⊓ U'))).translate_step (c' + c) := by
    rw [step_function_structure_entropy_decomposition_determinant.shift_convolution_commute, normed_smul_metric_space.op_commutativity (t • step_function_structure_entropy_decomposition_determinant.lift_equiv U) ((t • step_function_structure_entropy_decomposition_determinant.lift_equiv U').translate_step c'),
      step_function_structure_entropy_decomposition_determinant.shift_convolution_commute, step_function_structure_entropy_decomposition_determinant.step_add_compose, normed_smul_metric_space.op_commutativity (t • step_function_structure_entropy_decomposition_determinant.lift_equiv U') (t • step_function_structure_entropy_decomposition_determinant.lift_equiv U),
      ← normed_smul_metric_space.box_equivariant, step_function_structure_entropy_decomposition_determinant.binary_sup_inf_step_identity]
  have hsup := matroid_structure_entropy_decomposition_determinant_3.is_unit_submodule_sup h h'
  have hinf := matroid_structure_entropy_decomposition_determinant_3.good_closed_under_meet h h'
  have hD : d.D ((t • step_function_structure_entropy_decomposition_determinant.lift_equiv U).translate_step c ⊞₂ (t • step_function_structure_entropy_decomposition_determinant.lift_equiv U').translate_step c') =
      -(t * (d.deg (U ⊔ U') + d.deg (U ⊓ U'))) := by
    rw [height_product_bound_height_invariance_and_dependence, d.D_smul_eq,
      D_add_le d (matroid_structure_entropy_decomposition_determinant_3.finite_step_range_condition.lift_equiv hsup) (matroid_structure_entropy_decomposition_determinant_3.finite_step_range_condition.lift_equiv hinf) (sub_unit_property _) (sub_unit_property _)
      (sub_unit_order_implies_equivalence inf_le_sup), d.D_of_lifted_sub, d.D_of_lifted_sub]
    ring
  have hcol : ∀ ℓ : Nat.Primes,
      A.vec_single_of_vanishing ℓ ((t • step_function_structure_entropy_decomposition_determinant.lift_equiv U).translate_step c) ((t • step_function_structure_entropy_decomposition_determinant.lift_equiv U').translate_step c') =
      t * A.prime_join_defect ℓ U U' := fun ℓ => by rw [matroid_structure_entropy_decomposition_determinant_3.shift_invariance_submodule_elimination_and_entropy, matroid_structure_entropy_decomposition_determinant_3.scalar_homogeneity_submodule_elimination_and_entropy_3, equals_step_refinement_convolution]
  simp only [entropy_structure.joint_deficiency, hD, d.D_smul_eq, d.D_of_lifted_sub, hcol, mul_left_comm _ (t : ℝ), tsum_mul_left]
  ring

theorem approximation_existence_step_refinement_convolution_3 (successor_x : A.finite_step_range_condition y) (hy : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y ρ) (a : ℝ≥0) : ∃ w, A.finite_step_range_condition w ∧ d.D w ≤ d.D y ∧
    dist w (y.is_rat_trunc a).is_rat_of ≤ 2 ∧ matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations w (2 * ⌈(a : ℝ)⌉₊) ∧ step_in_W_iff w y := by
  have hm := asymptotic_bounds_and_scaling.sub_unit_trivial A
  set n := ⌈(a : ℝ)⌉₊
  have hx : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (y.is_rat_trunc n) n := asymptotic_bounds_and_scaling.step_preserves_bounded hy n
  set m := (y.is_rat_trunc n).step_mean with h_m_def_2
  have hmn : |m| ≤ n := asymptotic_bounds_and_scaling.norm_bound_from_radius_asymptotic_bounds_and_scaling hm hx.scaled_component_has (Nat.cast_nonneg _)
  have k₁ : -m ≤ (⌈-m⌉ : ℤ) := Int.le_ceil _
  have k₂ : ((⌈-m⌉ : ℤ) : ℝ) < -m + 1 := Int.ceil_lt_add_one _
  refine ⟨(y.is_rat_trunc n).translate_step (⌈-m⌉ : ℤ), (successor_x.is_rat_trunc n).translate_step _, ?_, ?_, ?_,
    (scaled_element_relation y n).translate_step _⟩
  · rw [asymptotic_bounds_and_scaling.d_invariant_under]; exact d.distance_nonnegative_scaling_bound successor_x n
  · have e₁ : dist ((y.is_rat_trunc n).translate_step (⌈-m⌉ : ℤ)) (y.is_rat_trunc n).is_rat_of ≤ 1 := by
      rw [← step_function_structure_entropy_decomposition_determinant.valuation_scalar_invariant hm (y.is_rat_trunc n) (⌈-m⌉ : ℤ), asymptotic_bounds_and_scaling.dist_eq_abs_val hm]
      simp only [step_function_structure_entropy_decomposition_determinant.shift_mean_adds_constant, hm, mul_one, ← h_m_def_2]
      rw [abs_le]; constructor <;> linarith
    have e₂ : dist (y.is_rat_trunc n).is_rat_of (y.is_rat_trunc a).is_rat_of ≤ 1 := by
      refine (step_function_structure_entropy_decomposition_determinant.proj_dist_le_dist hm _ _).trans ((asymptotic_bounds_and_scaling.step_lipschitz_in_parameter hm y _ _).trans ?_)
      have c₁ : (a : ℝ) ≤ n := Nat.le_ceil _
      have c₂ : (n : ℝ) < a + 1 := Nat.ceil_lt_add_one a.coe_nonneg
      push_cast
      rw [abs_le]; constructor <;> linarith
    linarith [dist_triangle ((y.is_rat_trunc n).translate_step (⌈-m⌉ : ℤ)) (y.is_rat_trunc n).is_rat_of (y.is_rat_trunc a).is_rat_of]
  · refine (hx.translate_step _).Le_antitone ?_
    rw [abs_le] at hmn
    have v₁ : -(n : ℤ) ≤ ⌈-m⌉ := by exact_mod_cast (show -(n : ℝ) ≤ (⌈-m⌉ : ℤ) by linarith)
    have v₂ : ⌈-m⌉ < (n : ℤ) + 1 := by exact_mod_cast (show ((⌈-m⌉ : ℤ) : ℝ) < n + 1 by linarith)
    omega

end measure_minkowski_constructions

end entropy_decomposition_determinant.measure_minkowski_constructions.step_refinement_convolution
