module
public import Proofs.vandermonde_power_basis
public import Proofs.valuation_height_properties

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.heights_valuations_kahler
open NumberField Module Polynomial bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding diophantine_approximation_height_bounds

section parameter_inequality_chain_weight_bound_inductive_estimates
variable {F : Type} [Field F] [NumberField F]

private theorem log_two_le_one_heights_valuations_kahler_2 : Real.log 2 ≤ 1 := by
  have := Real.log_two_lt_d9
  norm_num at this
  linarith

private theorem ht_sum_le_sum_ht_plus_log2 {ι : Type} (s : Finset ι) (f : ι → F) :
    ht (∑ i ∈ s, f i) ≤ ∑ i ∈ s, (ht (f i) + Real.log 2) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    linarith [ht_add_le_valuation_height_bounds_5 (f a) (∑ i ∈ s, f i)]

private theorem ht_natCast_le (n : ℕ) : ht (n : F) ≤ n := by
  have h := ht_int_eq_log_max (F := F) (n : ℤ)
  rw [Int.cast_natCast] at h
  rw [h]
  have h1 : (0 : ℝ) < max |((n : ℤ) : ℝ)| 1 := lt_max_of_lt_right one_pos
  refine (Real.log_le_sub_one_of_pos h1).trans ?_
  push_cast
  rw [abs_of_nonneg (Nat.cast_nonneg n)]
  rcases le_total (n : ℝ) 1 with h2 | h2
  · rw [max_eq_right h2]; simp
  · rw [max_eq_left h2]; linarith

private def poly_height_bound_heights_valuations_kahler_2 (H : ℝ) (p : F[X]) (s : ℕ) : Prop :=
  p.natDegree ≤ s ∧ ∀ j, ht (p.coeff j) ≤ s * (1 + H)

private theorem poly_height_bound_heights_valuations_kahler_2.mono {H : ℝ} (hH : 0 ≤ H) {p : F[X]} {s s' : ℕ} (h : poly_height_bound_heights_valuations_kahler_2 H p s)
    (hs : s ≤ s') : poly_height_bound_heights_valuations_kahler_2 H p s' :=
  ⟨h.1.trans hs, fun j => (h.2 j).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hs) (by linarith))⟩

private theorem poly_height_bound_heights_valuations_kahler_2.C {H : ℝ} {x : F} {s : ℕ} (hx : ht x ≤ s * (1 + H)) :
    poly_height_bound_heights_valuations_kahler_2 H (Polynomial.C x) s := by
  refine ⟨by simp, fun j => ?_⟩
  rw [coeff_C]
  split_ifs
  · exact hx
  · rw [ht_zero_valuation_height_bounds_5]; exact (height_nonneg_height_reduction_main_theorem x).trans hx

private theorem poly_height_bound_heights_valuations_kahler_2.tag_negate {H : ℝ} {p : F[X]} {s : ℕ} (h : poly_height_bound_heights_valuations_kahler_2 H p s) : poly_height_bound_heights_valuations_kahler_2 H (-p) s :=
  ⟨by rw [natDegree_neg]; exact h.1, fun j => by rw [coeff_neg, ht_neg_valuation_height_bounds_5]; exact h.2 j⟩

private theorem poly_height_bound_heights_valuations_kahler_2.add {H : ℝ} (hH : 0 ≤ H) {p q : F[X]} {a b : ℕ} (hp : poly_height_bound_heights_valuations_kahler_2 H p a)
    (hq : poly_height_bound_heights_valuations_kahler_2 H q b) : poly_height_bound_heights_valuations_kahler_2 H (p + q) (a + b + 1) := by
  refine ⟨(natDegree_add_le _ _).trans (max_le (by have := hp.1; omega) (by have := hq.1; omega)),
    fun j => ?_⟩
  rw [coeff_add]
  have h1 := ht_add_le_valuation_height_bounds_5 (p.coeff j) (q.coeff j)
  have h2 := log_two_le_one_heights_valuations_kahler_2
  have h3 := hp.2 j
  have h4 := hq.2 j
  push_cast
  nlinarith

private theorem poly_height_bound_heights_valuations_kahler_2.sub_2 {H : ℝ} (hH : 0 ≤ H) {p q : F[X]} {a b : ℕ} (hp : poly_height_bound_heights_valuations_kahler_2 H p a)
    (hq : poly_height_bound_heights_valuations_kahler_2 H q b) : poly_height_bound_heights_valuations_kahler_2 H (p - q) (a + b + 1) := by
  rw [sub_eq_add_neg]
  exact hp.add hH hq.tag_negate

private theorem poly_height_bound_heights_valuations_kahler_2.mul {H : ℝ} (hH : 0 ≤ H) {p q : F[X]} {a b : ℕ} (hp : poly_height_bound_heights_valuations_kahler_2 H p a)
    (hq : poly_height_bound_heights_valuations_kahler_2 H q b) : poly_height_bound_heights_valuations_kahler_2 H (p * q) ((a + b + 1) ^ 2) := by
  have hpd := hp.1
  have h_fourth_component_2 := hq.1
  refine ⟨?_, fun j => ?_⟩
  · calc (p * q).natDegree ≤ p.natDegree + q.natDegree := natDegree_mul_le
      _ ≤ a + b := by omega
      _ ≤ (a + b + 1) ^ 2 := by nlinarith
  · rcases le_or_gt j (a + b) with hj | hj
    · rw [coeff_mul]
      refine (ht_sum_le_sum_ht_plus_log2 _ _).trans ?_
      have hcard : ((Finset.HasAntidiagonal.antidiagonal j).card : ℝ) ≤ a + b + 1 := by
        rw [Finset.Nat.card_antidiagonal]
        exact_mod_cast (by omega : j + 1 ≤ a + b + 1)
      have log_height_bound_2 : ∀ x ∈ Finset.HasAntidiagonal.antidiagonal j,
          ht (p.coeff x.1 * q.coeff x.2) + Real.log 2 ≤ (a + b + 1 : ℝ) * (1 + H) := by
        intro x _
        have h1 := ht_mul_le_valuation_height_bounds_5 (p.coeff x.1) (q.coeff x.2)
        have h2 := hp.2 x.1
        have h3 := hq.2 x.2
        have h4 := log_two_le_one_heights_valuations_kahler_2
        nlinarith
      have hpos : (0 : ℝ) ≤ (a + b + 1 : ℝ) * (1 + H) := by positivity
      calc _ ≤ ∑ x ∈ Finset.HasAntidiagonal.antidiagonal j, ((a + b + 1 : ℝ) * (1 + H)) :=
            Finset.sum_le_sum log_height_bound_2
        _ = (Finset.HasAntidiagonal.antidiagonal j).card * ((a + b + 1 : ℝ) * (1 + H)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (a + b + 1 : ℝ) * ((a + b + 1 : ℝ) * (1 + H)) :=
          mul_le_mul_of_nonneg_right hcard hpos
        _ = (((a + b + 1) ^ 2 : ℕ) : ℝ) * (1 + H) := by push_cast; ring
    · rw [coeff_eq_zero_of_natDegree_lt (by
        calc (p * q).natDegree ≤ p.natDegree + q.natDegree := natDegree_mul_le
          _ < j := by omega), ht_zero_valuation_height_bounds_5]
      positivity

private theorem poly_height_bound_heights_valuations_kahler_2.poly_height_bound_derivative {H : ℝ} (hH : 0 ≤ H) {p : F[X]} {a : ℕ} (hp : poly_height_bound_heights_valuations_kahler_2 H p a) :
    poly_height_bound_heights_valuations_kahler_2 H (Polynomial.derivative p) (2 * a) := by
  have hpd := hp.1
  refine ⟨(natDegree_derivative_le p).trans (by omega), fun j => ?_⟩
  rw [coeff_derivative]
  rcases le_or_gt (j + 1) a with hj | hj
  · have h1 := ht_mul_le_valuation_height_bounds_5 (p.coeff (j + 1)) ((j : F) + 1)
    have h2 : ht ((j : F) + 1) ≤ a := by
      have := ht_natCast_le (F := F) (j + 1)
      push_cast at this
      exact this.trans (by exact_mod_cast hj)
    have h3 := hp.2 (j + 1)
    have h4 : (a : ℝ) ≤ a * (1 + H) := by nlinarith
    push_cast
    linarith
  · rw [coeff_eq_zero_of_natDegree_lt (by omega), zero_mul, ht_zero_valuation_height_bounds_5]
    positivity

private theorem poly_height_bound_heights_valuations_kahler_2.finsum_x {H : ℝ} (hH : 0 ≤ H) {ι : Type} (s : Finset ι) (f : ι → F[X]) {a : ℕ}
    (hf : ∀ i ∈ s, poly_height_bound_heights_valuations_kahler_2 H (f i) a) : poly_height_bound_heights_valuations_kahler_2 H (∑ i ∈ s, f i) (s.card * (a + 1)) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨by simp, fun j => by simp⟩
  | insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.card_insert_of_notMem hx]
    have h1 := hf x (Finset.mem_insert_self _ _)
    have h2 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    exact (h1.add hH h2).mono hH (by nlinarith)

private theorem poly_height_bound_heights_valuations_kahler_2.finset_prod_x {H : ℝ} (hH : 0 ≤ H) {ι : Type} (s : Finset ι) (f : ι → F[X]) {a : ℕ}
    (hf : ∀ i ∈ s, poly_height_bound_heights_valuations_kahler_2 H (f i) a) : poly_height_bound_heights_valuations_kahler_2 H (∏ i ∈ s, f i) ((a + 4) ^ (3 ^ s.card)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.card_empty, pow_zero, pow_one]
    rw [← Polynomial.C_1]
    exact poly_height_bound_heights_valuations_kahler_2.C (by rw [ht_one_valuation_height_bounds_5]; positivity)
  | insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.card_insert_of_notMem hx]
    have h1 := hf x (Finset.mem_insert_self _ _)
    have h2 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    refine (h1.mul hH h2).mono hH ?_
    set X := (a + 4) ^ (3 ^ s.card) with h_ratio_quantity_eq
    have hX : a + 4 ≤ X := Nat.le_self_pow (by positivity) _
    have h_x_cubed_le : (a + 4) ^ (3 ^ (s.card + 1)) = X ^ 3 := by
      rw [h_ratio_quantity_eq, ← pow_mul, pow_succ]
    rw [h_x_cubed_le]
    have h5 : a + X + 1 ≤ 2 * X := by omega
    calc (a + X + 1) ^ 2 ≤ (2 * X) ^ 2 := Nat.pow_le_pow_left h5 2
      _ = 4 * X ^ 2 := by ring
      _ ≤ X * X ^ 2 := Nat.mul_le_mul_right _ (by omega)
      _ = X ^ 3 := by ring

private theorem poly_height_bound_heights_valuations_kahler_2.det {H : ℝ} (hH : 0 ≤ H) {n : ℕ} (M : Matrix (Fin n) (Fin n) F[X]) {a : ℕ}
    (hM : ∀ i j, poly_height_bound_heights_valuations_kahler_2 H (M i j) a) :
    poly_height_bound_heights_valuations_kahler_2 H M.det (n.factorial * ((a + 4) ^ (3 ^ n) + 1)) := by
  rw [Matrix.det_apply]
  have h := poly_height_bound_heights_valuations_kahler_2.finsum_x hH Finset.univ
    (fun σ : Equiv.Perm (Fin n) => Equiv.Perm.sign σ • ∏ i, M (σ i) i) (a := (a + 4) ^ (3 ^ n))
    (fun σ _ => by
      have hp := poly_height_bound_heights_valuations_kahler_2.finset_prod_x hH Finset.univ (fun i => M (σ i) i) (fun i _ => hM _ _)
      rw [Finset.card_univ, Fintype.card_fin] at hp
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
      · rw [h, one_smul]; exact hp
      · rw [h, Units.neg_smul, one_smul]; exact hp.tag_negate)
  rwa [Finset.card_univ, Fintype.card_perm, Fintype.card_fin] at h

private theorem poly_height_bound_heights_valuations_kahler_2.poly_height_bound_adjugate {H : ℝ} (hH : 0 ≤ H) {n : ℕ} (M : Matrix (Fin n) (Fin n) F[X])
    {a : ℕ} (hM : ∀ i j, poly_height_bound_heights_valuations_kahler_2 H (M i j) a) (i j : Fin n) :
    poly_height_bound_heights_valuations_kahler_2 H (M.adjugate i j) (n.factorial * ((a + 4) ^ (3 ^ n) + 1)) := by
  classical
  rw [Matrix.adjugate_apply]
  refine poly_height_bound_heights_valuations_kahler_2.det hH _ (fun i' j' => ?_)
  rw [Matrix.updateRow_apply]
  split_ifs
  · rw [Pi.single_apply]
    split_ifs
    · rw [← Polynomial.C_1]; exact poly_height_bound_heights_valuations_kahler_2.C (by rw [ht_one_valuation_height_bounds_5]; positivity)
    · rw [← Polynomial.C_0]; exact poly_height_bound_heights_valuations_kahler_2.C (by rw [ht_zero_valuation_height_bounds_5]; positivity)
  · exact hM i' j'

private theorem poly_height_bound_heights_valuations_kahler_2.poly_height_bound_eval {H : ℝ} (hH : 0 ≤ H) {p : F[X]} {s : ℕ} (hp : poly_height_bound_heights_valuations_kahler_2 H p s) {c : F}
    (hc : ht c ≤ H) : ht (p.eval c) ≤ (((s + 1) * (2 * s + 1) : ℕ) : ℝ) * (1 + H) := by
  rw [eval_eq_sum_range' (n := s + 1) (by have := hp.1; omega)]
  refine (ht_sum_le_sum_ht_plus_log2 _ _).trans ?_
  have log_height_bound_2 : ∀ i ∈ Finset.range (s + 1),
      ht (p.coeff i * c ^ i) + Real.log 2 ≤ (2 * s + 1 : ℝ) * (1 + H) := by
    intro i hi
    have hi' : (i : ℝ) ≤ s := by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have h1 := ht_mul_le_valuation_height_bounds_5 (p.coeff i) (c ^ i)
    rw [ht_pow] at h1
    have h2 := hp.2 i
    have h0 := height_nonneg_height_reduction_main_theorem c
    have h3 : (i : ℝ) * ht c ≤ s * (1 + H) := by nlinarith
    have := log_two_le_one_heights_valuations_kahler_2
    nlinarith
  calc _ ≤ ∑ i ∈ Finset.range (s + 1), ((2 * s + 1 : ℝ) * (1 + H)) := Finset.sum_le_sum log_height_bound_2
    _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring

end parameter_inequality_chain_weight_bound_inductive_estimates

section section_property
variable {F : Type} [Field F] [NumberField F]

private def degree_growth_coefficient (A n s₀ : ℕ) : ℕ → ℕ
  | 0 => s₀
  | k + 1 => ((2 * degree_growth_coefficient A n s₀ k + A + 1) ^ 2 +
      ((k + 1 + degree_growth_coefficient A n s₀ k + 1) ^ 2 + 2 * A + 1) ^ 2 + 1) +
      n * ((degree_growth_coefficient A n s₀ k + A + 1) ^ 2 + 1) + 1

private theorem tensor_sequence_bound {H : ℝ} (hH : 0 ≤ H) (m : ℕ)
    (T : Fin (m + 1) → Fin (m + 1) → Fin (m + 1) → F[X]) (A s₀ : ℕ) (l : Fin (m + 1))
    (hΔ : poly_height_bound_heights_valuations_kahler_2 H (determinant_of_matrix_form m T) A) (hQ : ∀ b a, poly_height_bound_heights_valuations_kahler_2 H (derivative_table_times_adjugate m T b a) A)
    (h0 : ∀ a, poly_height_bound_heights_valuations_kahler_2 H (inverse_vandermonde_matrix m T l a) s₀) (k : ℕ) :
    ∀ a, poly_height_bound_heights_valuations_kahler_2 H (iterated_derivative_coefficient m T l k a) (degree_growth_coefficient A (m + 1) s₀ k) := by
  induction k with
  | zero => intro a; simpa [iterated_derivative_coefficient, degree_growth_coefficient] using h0 a
  | succ k ih =>
    intro a
    simp only [iterated_derivative_coefficient, degree_growth_coefficient]
    have hcast : ((k + 1 : ℕ) : F[X]) = Polynomial.C ((k + 1 : ℕ) : F) :=
      (map_natCast Polynomial.C (k + 1)).symm
    have hk : poly_height_bound_heights_valuations_kahler_2 H (((k + 1 : ℕ) : F[X])) (k + 1) := by
      rw [hcast]
      refine poly_height_bound_heights_valuations_kahler_2.C ((ht_natCast_le _).trans ?_)
      have : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by positivity
      nlinarith
    have t1 := ((ih a).poly_height_bound_derivative hH).mul hH hΔ
    have t2 := (hk.mul hH (ih a)).mul hH (hΔ.poly_height_bound_derivative hH)
    have bound_on_bind_one_pow_lie_lattice_entry_bounds := poly_height_bound_heights_valuations_kahler_2.finsum_x hH Finset.univ
      (fun b => iterated_derivative_coefficient m T l k b * derivative_table_times_adjugate m T b a)
      (fun b _ => (ih b).mul hH (hQ b a))
    rw [Finset.card_univ, Fintype.card_fin] at bound_on_bind_one_pow_lie_lattice_entry_bounds
    exact (t1.sub_2 hH t2).add hH bound_on_bind_one_pow_lie_lattice_entry_bounds

private theorem iterate_bound_tower (A n s₀ K W : ℕ) (hn : n ≤ A) (hA : A + K + 2 ≤ W) (hs : s₀ ≤ W)
    (hW : 32768 ≤ W) : ∀ k ≤ K, degree_growth_coefficient A n s₀ k ≤ W ^ (6 ^ k) := by
  intro k
  induction k with
  | zero => intro _; simpa [degree_growth_coefficient] using hs
  | succ k ih =>
    intro hk
    have hs' := ih (by omega)
    have hX : W ≤ W ^ (6 ^ k) := Nat.le_self_pow (by positivity) _
    have h_entropy_subadd : W ^ (6 ^ (k + 1)) = (W ^ (6 ^ k)) ^ 6 := by rw [← pow_mul, pow_succ]
    rw [degree_growth_coefficient, h_entropy_subadd]
    generalize W ^ (6 ^ k) = X at hs' hX
    generalize degree_growth_coefficient A n s₀ k = s at hs'
    have e1 : 2 * s + A + 1 ≤ 8 * X := by omega
    have e2 : k + 1 + s + 1 ≤ 8 * X := by omega
    have eval_rename_sum_inr_eq_aeval_map : 2 * A ≤ 8 * X := by omega
    have bounded_rational_projection_from_linear_map : n ≤ 8 * X := by omega
    have bounded_height_and_index_main_implication : s + A + 1 ≤ 8 * X := by omega
    have nonzero_weight_existence_main_implication_chains_2 : 1 ≤ 8 * X := by omega
    have hU : 32768 ≤ 8 * X := by omega
    generalize pairwise_disjoint_x : 8 * X = U at e1 e2 eval_rename_sum_inr_eq_aeval_map bounded_rational_projection_from_linear_map bounded_height_and_index_main_implication nonzero_weight_existence_main_implication_chains_2 hU
    have step : ((2 * s + A + 1) ^ 2 + ((k + 1 + s + 1) ^ 2 + 2 * A + 1) ^ 2 + 1) +
        n * ((s + A + 1) ^ 2 + 1) + 1 ≤
          (U ^ 2 + (U ^ 2 + U + U) ^ 2 + 1) + U * (U ^ 2 + 1) + 1 := by
      gcongr
    have a1 : U ≤ U ^ 2 := Nat.le_self_pow (by norm_num) U
    have a2 : U ^ 2 ≤ U ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
    have a3 : U ^ 3 ≤ U ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
    have a_le_t_minus_invR_times_J_with_Q : 32 * U ^ 4 ≤ U ^ 5 := by
      calc 32 * U ^ 4 ≤ U * U ^ 4 := Nat.mul_le_mul_right _ (by omega)
        _ = U ^ 5 := by ring
    have p1 : (U ^ 2 + U + U) ^ 2 ≤ 4 * U ^ 4 := by
      have h : U ^ 2 + U + U ≤ 2 * U ^ 2 := by
        have : 2 * U ≤ U ^ 2 := by
          calc 2 * U ≤ U * U := Nat.mul_le_mul_right _ (by omega)
            _ = U ^ 2 := by ring
        omega
      calc (U ^ 2 + U + U) ^ 2 ≤ (2 * U ^ 2) ^ 2 := Nat.pow_le_pow_left h 2
        _ = 4 * U ^ 4 := by ring
    have p2 : U * (U ^ 2 + 1) = U ^ 3 + U := by ring
    have coefficients_realizable_as_mvpolynomials : (U ^ 2 + (U ^ 2 + U + U) ^ 2 + 1) + U * (U ^ 2 + 1) + 1 ≤ U ^ 5 := by
      rw [p2]
      have : 1 ≤ U ^ 4 := le_trans (by omega) (a1.trans (a2.trans a3))
      linarith
    have hfin : U ^ 5 ≤ X ^ 6 := by
      rw [← pairwise_disjoint_x]
      have : 8 ^ 5 * X ^ 5 ≤ X * X ^ 5 := Nat.mul_le_mul_right _ (by norm_num; omega)
      calc (8 * X) ^ 5 = 8 ^ 5 * X ^ 5 := by ring
        _ ≤ X * X ^ 5 := this
        _ = X ^ 6 := by ring
    exact le_trans step (le_trans coefficients_realizable_as_mvpolynomials hfin)

private theorem iterate_succ_le {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (i b : ℕ) : G^[i] b ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  refine le_trans ?_ (hG.2 _)
  set Y := G^[i] b
  calc Y ≤ Y + 2 := by omega
    _ = (Y + 2) ^ 1 := (pow_one _).symm
    _ ≤ (Y + 2) ^ (Y + 2) := Nat.pow_le_pow_right (by omega) (by omega)

private theorem iterate_le_of_le_heights_valuations_kahler {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {i j : ℕ} (h : i ≤ j) (b : ℕ) :
    G^[i] b ≤ G^[j] b := by
  induction j with
  | zero => rw [Nat.le_zero.mp h]
  | succ j ih =>
    rcases Nat.lt_or_ge i (j + 1) with h' | h'
    · exact (ih (by omega)).trans (iterate_succ_le hG j b)
    · rw [le_antisymm h h']

private theorem iterate_bound_transitive_heights_valuations_kahler {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {x i j b : ℕ} (hx : x ≤ G^[i] b) (h : i ≤ j) :
    x ≤ G^[j] b :=
  hx.trans (iterate_le_of_le_heights_valuations_kahler hG h b)

private theorem iterate_pow_bound {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {x y i j b : ℕ} (hx : x ≤ G^[i] b)
    (hy : y ≤ G^[j] b) : x ^ y ≤ G^[max i j + 1] b := by
  rw [Function.iterate_succ_apply']
  refine le_trans ?_ (hG.2 _)
  have hx' := iterate_bound_transitive_heights_valuations_kahler hG hx (le_max_left i j)
  have hy' := iterate_bound_transitive_heights_valuations_kahler hG hy (le_max_right i j)
  set Y := G^[max i j] b
  calc x ^ y ≤ (Y + 2) ^ y := Nat.pow_le_pow_left (by omega) _
    _ ≤ (Y + 2) ^ (Y + 2) := Nat.pow_le_pow_right (by omega) (by omega)

private theorem iterate_mul_bound {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {x y i j b : ℕ} (hx : x ≤ G^[i] b)
    (hy : y ≤ G^[j] b) : x * y ≤ G^[max i j + 1] b := by
  rw [Function.iterate_succ_apply']
  refine le_trans ?_ (hG.2 _)
  have hx' := iterate_bound_transitive_heights_valuations_kahler hG hx (le_max_left i j)
  have hy' := iterate_bound_transitive_heights_valuations_kahler hG hy (le_max_right i j)
  set Y := G^[max i j] b
  calc x * y ≤ (Y + 2) * (Y + 2) := Nat.mul_le_mul (by omega) (by omega)
    _ = (Y + 2) ^ 2 := by ring
    _ ≤ (Y + 2) ^ (Y + 2) := Nat.pow_le_pow_right (by omega) (by omega)

private theorem iterate_add_bound {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {x y i j b : ℕ} (hx : x ≤ G^[i] b)
    (hy : y ≤ G^[j] b) : x + y ≤ G^[max i j + 1] b := by
  rw [Function.iterate_succ_apply']
  refine le_trans ?_ (hG.2 _)
  have hx' := iterate_bound_transitive_heights_valuations_kahler hG hx (le_max_left i j)
  have hy' := iterate_bound_transitive_heights_valuations_kahler hG hy (le_max_right i j)
  set Y := G^[max i j] b
  calc x + y ≤ (Y + 2) * (Y + 2) := by nlinarith
    _ = (Y + 2) ^ 2 := by ring
    _ ≤ (Y + 2) ^ (Y + 2) := Nat.pow_le_pow_right (by omega) (by omega)

private theorem iterate_two_le_const {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {c : ℕ} (hc : c ≤ 46656) (b : ℕ) :
    c ≤ G^[2] b := by
  have h1 : 4 ≤ G^[1] b := by
    rw [Function.iterate_one]
    refine le_trans ?_ (hG.2 b)
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ (b + 2) ^ 2 := Nat.pow_le_pow_left (by omega) _
      _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  rw [Function.iterate_succ_apply']
  refine le_trans ?_ (hG.2 _)
  calc c ≤ 6 ^ 6 := hc.trans (by norm_num)
    _ ≤ (G^[1] b + 2) ^ 6 := Nat.pow_le_pow_left (by omega) _
    _ ≤ (G^[1] b + 2) ^ (G^[1] b + 2) := Nat.pow_le_pow_right (by omega) (by omega)

end section_property

section approximation_condition_weighted_triple_approximation
variable {F : Type} [Field F] [NumberField F]

theorem taylor_coefficient_bound_heights_valuations_kahler {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (m : ℕ)
    (T : Fin (m + 1) → Fin (m + 1) → Fin (m + 1) → F[X]) (g : ℕ) (H : ℝ) (c : F)
    (w : Fin (m + 1) → F) (hm : m + 1 ≤ g) (hd : ∀ l l' a, (T l l' a).natDegree ≤ 2 * g)
    (hT : ∀ l l' a j, ht ((T l l' a).coeff j) ≤ H) (hc : ht c ≤ H) (hw : ∀ a, ht (w a) ≤ H)
    (l : Fin (m + 1)) (k : ℕ) :
    ht ((∑ a, (iterated_derivative_coefficient m T l k a).eval c * w a) / (determinant_of_matrix_form m T).eval c ^ (k + 1) /
      k.factorial) ≤ (G^[99] (g + k) : ℝ) * (1 + H) := by
  classical
  have hH : 0 ≤ H := (height_nonneg_height_reduction_main_theorem c).trans hc
  have hg1 : 1 ≤ g := by omega
  have h_g_le_n_3 : (1 : ℝ) ≤ g := by exact_mod_cast hg1
  have hTs : ∀ l l' a, poly_height_bound_heights_valuations_kahler_2 H (T l l' a) (2 * g) := fun l l' a =>
    ⟨(hd l l' a), fun j => (hT l l' a j).trans (by push_cast; nlinarith)⟩
  have alt_path_symplectic : ∀ i j, poly_height_bound_heights_valuations_kahler_2 H (matrix_from_bilinear_form m T i j) (2 * g) := fun i j => hTs i j 0
  have hΔ : poly_height_bound_heights_valuations_kahler_2 H (determinant_of_matrix_form m T) ((m + 1).factorial * ((2 * g + 4) ^ (3 ^ (m + 1)) + 1)) :=
    poly_height_bound_heights_valuations_kahler_2.det hH _ alt_path_symplectic
  have hadj : ∀ i j, poly_height_bound_heights_valuations_kahler_2 H ((matrix_from_bilinear_form m T).adjugate i j)
      ((m + 1).factorial * ((2 * g + 4) ^ (3 ^ (m + 1)) + 1)) := poly_height_bound_heights_valuations_kahler_2.poly_height_bound_adjugate hH _ alt_path_symplectic
  generalize h_diff_det_2 : (m + 1).factorial * ((2 * g + 4) ^ (3 ^ (m + 1)) + 1) = approximation_admissibility at hΔ hadj
  have hc0 : poly_height_bound_heights_valuations_kahler_2 H (Polynomial.C ((m + 1 : F)⁻¹)) g := poly_height_bound_heights_valuations_kahler_2.C (by
    rw [ht_inv_valuation_height_bounds_5]
    have h1 := ht_natCast_le (F := F) (m + 1)
    push_cast at h1
    have h2 : ((m : ℝ) + 1) ≤ g := by exact_mod_cast hm
    nlinarith)
  have h_matrix_identity_2 : ∀ a, poly_height_bound_heights_valuations_kahler_2 H (inverse_vandermonde_matrix m T l a) ((g + approximation_admissibility + 1) ^ 2) := fun a => by
    simp only [inverse_vandermonde_matrix, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul]
    exact hc0.mul hH (hadj a l)
  have hN : ∀ l j, poly_height_bound_heights_valuations_kahler_2 H (∑ a, ∑ b, Polynomial.derivative (T l a b) * T j b a)
      ((m + 1) * ((m + 1) * ((2 * (2 * g) + 2 * g + 1) ^ 2 + 1) + 1)) := fun l j => by
    have h := poly_height_bound_heights_valuations_kahler_2.finsum_x hH Finset.univ (fun a => ∑ b, Polynomial.derivative (T l a b) * T j b a)
      (a := (m + 1) * ((2 * (2 * g) + 2 * g + 1) ^ 2 + 1)) (fun a _ => by
        have h' := poly_height_bound_heights_valuations_kahler_2.finsum_x hH Finset.univ (fun b => Polynomial.derivative (T l a b) * T j b a)
          (fun b _ => ((hTs l a b).poly_height_bound_derivative hH).mul hH (hTs j b a))
        rwa [Finset.card_univ, Fintype.card_fin] at h')
    rwa [Finset.card_univ, Fintype.card_fin] at h
  generalize hSn : (m + 1) * ((m + 1) * ((2 * (2 * g) + 2 * g + 1) ^ 2 + 1) + 1) = scaled_bounded_def at hN
  have hQ : ∀ b a, poly_height_bound_heights_valuations_kahler_2 H (derivative_table_times_adjugate m T b a)
      ((g + (m + 1) * ((scaled_bounded_def + approximation_admissibility + 1) ^ 2 + 1) + 1) ^ 2) :=
    fun b a => by
      simp only [derivative_table_times_adjugate, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.of_apply]
      refine hc0.mul hH ?_
      have h := poly_height_bound_heights_valuations_kahler_2.finsum_x hH Finset.univ (fun j => (∑ a', ∑ b',
        Polynomial.derivative (T b a' b') * T j b' a') * (matrix_from_bilinear_form m T).adjugate j a)
        (fun j _ => (hN b j).mul hH (hadj j a))
      rwa [Finset.card_univ, Fintype.card_fin] at h
  generalize h_bilinear_bound_2 : (g + (m + 1) * ((scaled_bounded_def + approximation_admissibility + 1) ^ 2 + 1) + 1) ^ 2 = degree_bound_structure at hQ
  have tower_growth_result := tensor_sequence_bound hH m T (approximation_admissibility + degree_bound_structure + (m + 1) + 16) ((g + approximation_admissibility + 1) ^ 2) l
    (hΔ.mono hH (by omega)) (fun b a => (hQ b a).mono hH (by omega)) h_matrix_identity_2 k
  have h_log_sum_bound := iterate_bound_tower (approximation_admissibility + degree_bound_structure + (m + 1) + 16) (m + 1) ((g + approximation_admissibility + 1) ^ 2) k
    ((approximation_admissibility + degree_bound_structure + (m + 1) + 16) + (g + approximation_admissibility + 1) ^ 2 + k + 32768) (by omega) (by omega) (by omega)
    (by omega) k le_rfl
  generalize degree_growth_coefficient (approximation_admissibility + degree_bound_structure + (m + 1) + 16) (m + 1) ((g + approximation_admissibility + 1) ^ 2) k = s at tower_growth_result h_log_sum_bound
  have hnum : ht (∑ a, (iterated_derivative_coefficient m T l k a).eval c * w a) ≤
      (((m + 1) * ((s + 1) * (2 * s + 1) + 2) : ℕ) : ℝ) * (1 + H) := by
    refine (ht_sum_le_sum_ht_plus_log2 _ _).trans ?_
    calc _ ≤ ∑ _a : Fin (m + 1), ((((s + 1) * (2 * s + 1) + 2 : ℕ) : ℝ) * (1 + H)) :=
          Finset.sum_le_sum fun a _ => by
            have h1 := ht_mul_le_valuation_height_bounds_5 ((iterated_derivative_coefficient m T l k a).eval c) (w a)
            have h2 := (tower_growth_result a).poly_height_bound_eval hH hc
            have h3 := hw a
            have h4 := log_two_le_one_heights_valuations_kahler_2
            push_cast at h2 ⊢
            nlinarith
      _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast; ring
  have hden : ht ((determinant_of_matrix_form m T).eval c ^ (k + 1)) ≤
      (((k + 1) * ((approximation_admissibility + 1) * (2 * approximation_admissibility + 1)) : ℕ) : ℝ) * (1 + H) := by
    rw [ht_pow]
    have h1 := hΔ.poly_height_bound_eval hH hc
    have h2 : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by positivity
    have h3 := mul_le_mul_of_nonneg_left h1 h2
    calc _ ≤ _ := h3
      _ = _ := by push_cast; ring
  have hfac : ht ((k.factorial : ℕ) : F) ≤ ((k.factorial : ℕ) : ℝ) * (1 + H) :=
    (ht_natCast_le _).trans (by
      have : (0 : ℝ) ≤ ((k.factorial : ℕ) : ℝ) := by positivity
      nlinarith)
  have hsum : ht ((∑ a, (iterated_derivative_coefficient m T l k a).eval c * w a) /
      (determinant_of_matrix_form m T).eval c ^ (k + 1) /
      k.factorial) ≤ (((m + 1) * ((s + 1) * (2 * s + 1) + 2) + (k + 1) * ((approximation_admissibility + 1) * (2 * approximation_admissibility + 1)) +
        k.factorial : ℕ) : ℝ) * (1 + H) := by
    have h1 := ht_div_le ((∑ a, (iterated_derivative_coefficient m T l k a).eval c * w a) /
      (determinant_of_matrix_form m T).eval c ^ (k + 1)) (k.factorial : F)
    have h2 := ht_div_le (∑ a, (iterated_derivative_coefficient m T l k a).eval c * w a)
      ((determinant_of_matrix_form m T).eval c ^ (k + 1))
    push_cast at hnum hden hfac ⊢
    nlinarith
  refine hsum.trans (mul_le_mul_of_nonneg_right ?_ (by linarith))
  have hb : ∀ x, x ≤ g + k → x ≤ G^[0] (g + k) := fun x hx => by
    rw [Function.iterate_zero_apply]; exact hx
  have quadratic_form_real_part_nonnegativity := hb (m + 1) (by omega)
  have hg0 := hb g (by omega)
  have transition_matrix_existence := hb k (by omega)
  have c1 := iterate_two_le_const hG (c := 1) (by norm_num) (g + k)
  have c2 := iterate_two_le_const hG (c := 2) (by norm_num) (g + k)
  have matrix_divisibility_implies_subspace_preservation := iterate_two_le_const hG (c := 3) (by norm_num) (g + k)
  have four_element_fin_vector := iterate_two_le_const hG (c := 4) (by norm_num) (g + k)
  have main_result_50 := iterate_two_le_const hG (c := 6) (by norm_num) (g + k)
  have h_level7 := iterate_two_le_const hG (c := 16) (by norm_num) (g + k)
  have iterate_const_bound := iterate_two_le_const hG (c := 32768) (by norm_num) (g + k)
  have h_log_factorial_bound := (Nat.factorial_le_pow (m + 1)).trans (iterate_pow_bound hG quadratic_form_real_part_nonnegativity quadratic_form_real_part_nonnegativity)
  have transcendence_bound : approximation_admissibility ≤ _ := h_diff_det_2 ▸ iterate_mul_bound hG h_log_factorial_bound
    (iterate_add_bound hG (iterate_pow_bound hG (iterate_add_bound hG (iterate_mul_bound hG c2 hg0) four_element_fin_vector) (iterate_pow_bound hG matrix_divisibility_implies_subspace_preservation quadratic_form_real_part_nonnegativity)) c1)
  have h_scaled_bound_7 : scaled_bounded_def ≤ _ := hSn ▸ iterate_mul_bound hG quadratic_form_real_part_nonnegativity (iterate_add_bound hG (iterate_mul_bound hG quadratic_form_real_part_nonnegativity (iterate_add_bound hG
    (iterate_pow_bound hG (iterate_add_bound hG (iterate_add_bound hG (iterate_mul_bound hG c2 (iterate_mul_bound hG c2 hg0)) (iterate_mul_bound hG c2 hg0)) c1)
      c2) c1)) c1)
  have degree_bound_le : degree_bound_structure ≤ _ := h_bilinear_bound_2 ▸ iterate_pow_bound hG (iterate_add_bound hG (iterate_add_bound hG hg0 (iterate_mul_bound hG quadratic_form_real_part_nonnegativity (iterate_add_bound hG
    (iterate_pow_bound hG (iterate_add_bound hG (iterate_add_bound hG h_scaled_bound_7 transcendence_bound) c1) c2) c1))) c1) c2
  have last_witness := iterate_add_bound hG (iterate_add_bound hG (iterate_add_bound hG transcendence_bound degree_bound_le) quadratic_form_real_part_nonnegativity) h_level7
  have h_iterate_pow_bound := iterate_pow_bound hG (iterate_add_bound hG (iterate_add_bound hG hg0 transcendence_bound) c1) c2
  have hWl := iterate_add_bound hG (iterate_add_bound hG (iterate_add_bound hG last_witness h_iterate_pow_bound) transition_matrix_existence) iterate_const_bound
  have group_action_jet_smoothness := h_log_sum_bound.trans (iterate_pow_bound hG hWl (iterate_pow_bound hG main_result_50 transition_matrix_existence))
  have h_applied := iterate_add_bound hG (iterate_add_bound hG (iterate_mul_bound hG quadratic_form_real_part_nonnegativity (iterate_add_bound hG (iterate_mul_bound hG (iterate_add_bound hG group_action_jet_smoothness c1)
    (iterate_add_bound hG (iterate_mul_bound hG c2 group_action_jet_smoothness) c1)) c2)) (iterate_mul_bound hG (iterate_add_bound hG transition_matrix_existence c1)
      (iterate_mul_bound hG (iterate_add_bound hG transcendence_bound c1) (iterate_add_bound hG (iterate_mul_bound hG c2 transcendence_bound) c1))))
    ((Nat.factorial_le_pow k).trans (iterate_pow_bound hG transition_matrix_existence transition_matrix_existence))
  exact_mod_cast iterate_bound_transitive_heights_valuations_kahler hG h_applied (by norm_num)

end approximation_condition_weighted_triple_approximation

end valuation_height_bounds_4.heights_valuations_kahler
