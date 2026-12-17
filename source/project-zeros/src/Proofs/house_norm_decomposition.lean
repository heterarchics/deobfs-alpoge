module
public import Proofs.evaluation_subspace_matrix

@[expose] public section

noncomputable section
open Polynomial Finset
open scoped BigOperators NumberField

namespace spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.evaluation_subspace_2.house_norm_bounded_decomposition

variable {L : Type} [Field L] [NumberField L]

def house_norm (x : 𝓞 L) : ℝ := NumberField.house (x : L)

theorem house_norm_nonneg_house_norm_bounded_decomposition (x : 𝓞 L) : 0 ≤ house_norm x := NumberField.house_nonneg _

theorem house_norm_zero_house_norm_bounded_decomposition : house_norm (0 : 𝓞 L) = 0 := by
  simp [house_norm, NumberField.house]

theorem house_norm_one : house_norm (1 : 𝓞 L) = 1 := by
  simpa [house_norm] using NumberField.house_pow (0 : L) 0

theorem house_norm_mul_le_house_norm_bounded_decomposition (x y : 𝓞 L) : house_norm (x * y) ≤ house_norm x * house_norm y := by
  simpa [house_norm] using NumberField.house_mul_le (x : L) (y : L)

theorem house_norm_add_le_house_norm_bounded_decomposition (x y : 𝓞 L) : house_norm (x + y) ≤ house_norm x + house_norm y := by
  simpa [house_norm] using NumberField.house_add_le (x : L) (y : L)

theorem house_norm_neg_house_norm_bounded_decomposition (x : 𝓞 L) : house_norm (-x) = house_norm x := by
  simp [house_norm, NumberField.house]

def basis_poly_term (P : (𝓞 L)[X]) (k D m : ℕ) : (𝓞 L)[X] := P ^ ((D - m) / k) * X ^ m

def bounded_decomposition_house_norm_bounded_decomposition (P : (𝓞 L)[X]) (k D : ℕ) (B : ℝ) (G : (𝓞 L)[X]) : Prop :=
  ∃ q : ℕ → 𝓞 L, G = ∑ m ∈ range (D + 1), C (q m) * basis_poly_term P k D m ∧ ∑ m ∈ range (D + 1), house_norm (q m) ≤ B

variable {P : (𝓞 L)[X]} {k D : ℕ}

theorem bounded_decomposition_house_norm_bounded_decomposition.mono {B B' : ℝ} {G : (𝓞 L)[X]} (h : bounded_decomposition_house_norm_bounded_decomposition P k D B G) (hB : B ≤ B') : bounded_decomposition_house_norm_bounded_decomposition P k D B' G := by
  obtain ⟨q, hq, hb⟩ := h
  exact ⟨q, hq, hb.trans hB⟩

theorem bounded_decomposition_zero : bounded_decomposition_house_norm_bounded_decomposition P k D 0 0 :=
  ⟨fun _ => 0, by simp, by simp [house_norm_zero_house_norm_bounded_decomposition]⟩

theorem bounded_decomposition_house_norm_bounded_decomposition.add {B₁ B₂ : ℝ} {G₁ G₂ : (𝓞 L)[X]} (h₁ : bounded_decomposition_house_norm_bounded_decomposition P k D B₁ G₁) (h₂ : bounded_decomposition_house_norm_bounded_decomposition P k D B₂ G₂) :
    bounded_decomposition_house_norm_bounded_decomposition P k D (B₁ + B₂) (G₁ + G₂) := by
  obtain ⟨q₁, e₁, b₁⟩ := h₁
  obtain ⟨q₂, e₂, b₂⟩ := h₂
  refine ⟨fun m => q₁ m + q₂ m, ?_, ?_⟩
  · rw [e₁, e₂, ← sum_add_distrib]
    exact sum_congr rfl fun m _ => by rw [C_add, add_mul]
  · calc ∑ m ∈ range (D + 1), house_norm (q₁ m + q₂ m) ≤ ∑ m ∈ range (D + 1), (house_norm (q₁ m) + house_norm (q₂ m)) :=
          sum_le_sum fun m _ => house_norm_add_le_house_norm_bounded_decomposition _ _
      _ = ∑ m ∈ range (D + 1), house_norm (q₁ m) + ∑ m ∈ range (D + 1), house_norm (q₂ m) := sum_add_distrib
      _ ≤ B₁ + B₂ := add_le_add b₁ b₂

theorem bounded_decomposition_house_norm_bounded_decomposition.smul {B : ℝ} {G : (𝓞 L)[X]} (c : 𝓞 L) (h : bounded_decomposition_house_norm_bounded_decomposition P k D B G) :
    bounded_decomposition_house_norm_bounded_decomposition P k D (house_norm c * B) (C c * G) := by
  obtain ⟨q, e, b⟩ := h
  refine ⟨fun m => c * q m, ?_, ?_⟩
  · rw [e, mul_sum]
    exact sum_congr rfl fun m _ => by rw [C_mul, mul_assoc]
  · calc ∑ m ∈ range (D + 1), house_norm (c * q m) ≤ ∑ m ∈ range (D + 1), house_norm c * house_norm (q m) :=
          sum_le_sum fun m _ => house_norm_mul_le_house_norm_bounded_decomposition _ _
      _ = house_norm c * ∑ m ∈ range (D + 1), house_norm (q m) := (mul_sum _ _ _).symm
      _ ≤ house_norm c * B := mul_le_mul_of_nonneg_left b (house_norm_nonneg_house_norm_bounded_decomposition c)

theorem bounded_decomposition_basis_term {m : ℕ} (hm : m ≤ D) : bounded_decomposition_house_norm_bounded_decomposition P k D 1 (basis_poly_term P k D m) := by
  refine ⟨fun m' => if m' = m then 1 else 0, ?_, ?_⟩
  · rw [sum_eq_single m]
    · simp
    · intro m' _ hm'
      simp [hm']
    · intro h
      exact absurd (mem_range.2 (by omega)) h
  · rw [sum_eq_single m]
    · simp [house_norm_one]
    · intro m' _ hm'
      simp [hm', house_norm_zero_house_norm_bounded_decomposition]
    · intro h
      exact absurd (mem_range.2 (by omega)) h

theorem bounded_decomposition_house_norm_bounded_decomposition.marginalize {ι : Type*} (s : Finset ι) {B : ι → ℝ} {G : ι → (𝓞 L)[X]}
    (h : ∀ i ∈ s, bounded_decomposition_house_norm_bounded_decomposition P k D (B i) (G i)) : bounded_decomposition_house_norm_bounded_decomposition P k D (∑ i ∈ s, B i) (∑ i ∈ s, G i) := by
  classical
  revert h
  refine Finset.induction_on s ?_ ?_
  · intro _
    simpa using (bounded_decomposition_zero : bounded_decomposition_house_norm_bounded_decomposition P k D 0 0)
  · intro a s ha ih h
    rw [sum_insert ha, sum_insert ha]
    exact (h a (mem_insert_self a s)).add (ih fun i hi => h i (mem_insert_of_mem hi))

theorem nat_div_step_property {k t : ℕ} (hk : 0 < k) (h : (t + 1) / k ≠ t / k) :
    (t + 1) / k = t / k + 1 ∧ ∀ l < k, (t - l) / k = t / k := by
  have hd : k ∣ t + 1 := by
    by_contra hd
    exact h (by rw [Nat.succ_div]; simp [hd])
  obtain ⟨c, hc⟩ := hd
  have hc0 : c ≠ 0 := by
    rintro rfl
    simp at hc
  obtain ⟨c', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hc0
  rw [Nat.mul_succ] at hc
  have e : t = k * c' + (k - 1) := by omega
  have hq : t / k = c' := by
    rw [e, Nat.mul_add_div hk, Nat.div_eq_of_lt (by omega), add_zero]
  refine ⟨?_, fun l hl => ?_⟩
  · rw [hc, hq, show k * c' + k = k * (c' + 1) by ring, Nat.mul_div_cancel_left _ hk]
  · rw [show t - l = k * c' + (k - 1 - l) by omega, Nat.mul_add_div hk, Nat.div_eq_of_lt (by omega), hq,
      add_zero]

theorem predicate_step_linear_factor (hk : 1 ≤ k) {π₀ : 𝓞 L} {lam : ℕ → 𝓞 L}
    (hP : P = C π₀ + X * ∑ l ∈ range k, C (lam l) * X ^ l) {m : ℕ} (hm : m ≤ D) (a b : 𝓞 L) :
    bounded_decomposition_house_norm_bounded_decomposition P k (D + 1) (house_norm π₀ * house_norm a + house_norm b * (house_norm π₀ + 1 + ∑ l ∈ range k, house_norm (lam l)))
      (C π₀ * basis_poly_term P k D m * (C a * X + C b)) := by
  have e1 : basis_poly_term P k (D + 1) (m + 1) = P ^ ((D - m) / k) * X ^ (m + 1) := by
    simp only [basis_poly_term, show D + 1 - (m + 1) = D - m by omega]
  have split : C π₀ * basis_poly_term P k D m * (C a * X + C b) =
      C (π₀ * a) * basis_poly_term P k (D + 1) (m + 1) + C b * (C π₀ * basis_poly_term P k D m) := by
    rw [e1]
    simp only [basis_poly_term, C_mul, pow_succ]
    ring
  rw [split]
  have h1 : bounded_decomposition_house_norm_bounded_decomposition P k (D + 1) (house_norm (π₀ * a) * 1) (C (π₀ * a) * basis_poly_term P k (D + 1) (m + 1)) :=
    (bounded_decomposition_basis_term (by omega)).smul _
  have hS : 0 ≤ ∑ l ∈ range k, house_norm (lam l) := sum_nonneg fun l _ => house_norm_nonneg_house_norm_bounded_decomposition (lam l)
  have cylinder_indicator : D + 1 - m = D - m + 1 := by omega
  by_cases hj : (D - m + 1) / k = (D - m) / k
  · have e2 : C b * (C π₀ * basis_poly_term P k D m) = C (b * π₀) * basis_poly_term P k (D + 1) m := by
      simp only [basis_poly_term, cylinder_indicator, hj, C_mul]
      ring
    rw [e2]
    refine (h1.add ((bounded_decomposition_basis_term (by omega)).smul (b * π₀))).mono ?_
    have := house_norm_mul_le_house_norm_bounded_decomposition π₀ a
    have := house_norm_mul_le_house_norm_bounded_decomposition b π₀
    have := house_norm_nonneg_house_norm_bounded_decomposition b
    have := house_norm_nonneg_house_norm_bounded_decomposition π₀
    nlinarith
  · obtain ⟨bound_monotone_exponent, ideal_restriction_norm_bound⟩ := nat_div_step_property (by omega) hj
    have independent_on_Z : k ≤ D - m + 1 := by
      by_contra hlt
      have h0 : (D - m + 1) / k = 0 := Nat.div_eq_of_lt (by omega)
      rw [h0] at bound_monotone_exponent
      exact absurd bound_monotone_exponent.symm (Nat.succ_ne_zero _)
    have hπ : C π₀ = P - X * ∑ l ∈ range k, C (lam l) * X ^ l := by
      rw [hP]
      ring
    have hsum : ∑ l ∈ range k, C (-lam l) * basis_poly_term P k (D + 1) (m + 1 + l) =
        -((X * ∑ l ∈ range k, C (lam l) * X ^ l) * (P ^ ((D - m) / k) * X ^ m)) := by
      rw [mul_sum, sum_mul, ← sum_neg_distrib]
      refine sum_congr rfl fun l hl => ?_
      have hl' : l < k := mem_range.1 hl
      simp only [basis_poly_term, show D + 1 - (m + 1 + l) = D - m - l by omega, ideal_restriction_norm_bound l hl', C_neg]
      ring
    have eval_rename_sum_inr_eq_aeval_map : C π₀ * basis_poly_term P k D m =
        basis_poly_term P k (D + 1) m + ∑ l ∈ range k, C (-lam l) * basis_poly_term P k (D + 1) (m + 1 + l) := by
      rw [hsum]
      simp only [basis_poly_term, cylinder_indicator, bound_monotone_exponent]
      rw [hπ]
      ring
    rw [eval_rename_sum_inr_eq_aeval_map]
    have h2 : bounded_decomposition_house_norm_bounded_decomposition P k (D + 1) (1 + ∑ l ∈ range k, house_norm (-lam l) * 1)
        (basis_poly_term P k (D + 1) m + ∑ l ∈ range k, C (-lam l) * basis_poly_term P k (D + 1) (m + 1 + l)) :=
      (bounded_decomposition_basis_term (by omega)).add (bounded_decomposition_house_norm_bounded_decomposition.marginalize _ fun l hl =>
        (bounded_decomposition_basis_term (by have := mem_range.1 hl; omega)).smul _)
    refine (h1.add (h2.smul b)).mono ?_
    simp only [mul_one, house_norm_neg_house_norm_bounded_decomposition]
    have := house_norm_mul_le_house_norm_bounded_decomposition π₀ a
    have := house_norm_nonneg_house_norm_bounded_decomposition b
    have := house_norm_nonneg_house_norm_bounded_decomposition π₀
    nlinarith

theorem bounded_decomposition_house_norm_bounded_decomposition.nat_cast_shift (hk : 1 ≤ k) {π₀ : 𝓞 L} {lam : ℕ → 𝓞 L}
    (hP : P = C π₀ + X * ∑ l ∈ range k, C (lam l) * X ^ l) {B K : ℝ} {G : (𝓞 L)[X]}
    (h : bounded_decomposition_house_norm_bounded_decomposition P k D B G) (a b : 𝓞 L)
    (hK : house_norm π₀ * house_norm a + house_norm b * (house_norm π₀ + 1 + ∑ l ∈ range k, house_norm (lam l)) ≤ K) :
    bounded_decomposition_house_norm_bounded_decomposition P k (D + 1) (B * K) (C π₀ * G * (C a * X + C b)) := by
  obtain ⟨q, e, hb⟩ := h
  have hK0 : 0 ≤ K := le_trans (add_nonneg (mul_nonneg (house_norm_nonneg_house_norm_bounded_decomposition _) (house_norm_nonneg_house_norm_bounded_decomposition _))
    (mul_nonneg (house_norm_nonneg_house_norm_bounded_decomposition _) (add_nonneg (add_nonneg (house_norm_nonneg_house_norm_bounded_decomposition _) zero_le_one)
      (sum_nonneg fun l _ => house_norm_nonneg_house_norm_bounded_decomposition (lam l))))) hK
  have e' : C π₀ * G * (C a * X + C b) =
      ∑ m ∈ range (D + 1), C (q m) * (C π₀ * basis_poly_term P k D m * (C a * X + C b)) := by
    rw [e, mul_sum, sum_mul]
    exact sum_congr rfl fun m _ => by ring
  rw [e']
  refine (bounded_decomposition_house_norm_bounded_decomposition.marginalize _ fun m hm =>
    ((predicate_step_linear_factor hk hP (Nat.lt_succ_iff.mp (mem_range.mp hm)) a b).mono hK).smul (q m)).mono ?_
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right hb hK0

def homogeneous_eval_membership_relation (P : (𝓞 L)[X]) (k D : ℕ) (π₀ : 𝓞 L) (B : ℝ) (F : (𝓞 L)[X]) : Prop :=
  bounded_decomposition_house_norm_bounded_decomposition P k D B (C π₀ ^ D * F)

theorem predicate_base_case_house_norm_bounded_decomposition (π₀ : 𝓞 L) : homogeneous_eval_membership_relation P k 0 π₀ 1 1 := by
  have := bounded_decomposition_basis_term (P := P) (k := k) (D := 0) (m := 0) le_rfl
  simpa [homogeneous_eval_membership_relation, basis_poly_term] using this

theorem homogeneous_eval_membership_relation.integral_step_smul (hk : 1 ≤ k) {π₀ : 𝓞 L} {lam : ℕ → 𝓞 L}
    (hP : P = C π₀ + X * ∑ l ∈ range k, C (lam l) * X ^ l) {B K : ℝ} {F : (𝓞 L)[X]}
    (h : homogeneous_eval_membership_relation P k D π₀ B F) (a b : 𝓞 L)
    (hK : house_norm π₀ * house_norm a + house_norm b * (house_norm π₀ + 1 + ∑ l ∈ range k, house_norm (lam l)) ≤ K) :
    homogeneous_eval_membership_relation P k (D + 1) π₀ (B * K) (F * (C a * X + C b)) := by
  have := bounded_decomposition_house_norm_bounded_decomposition.nat_cast_shift hk hP h a b hK
  unfold homogeneous_eval_membership_relation
  convert this using 1
  rw [pow_succ]
  ring

theorem homogeneous_eval_membership_relation.predicate_iterate_n_steps (hk : 1 ≤ k) {π₀ : 𝓞 L} {lam : ℕ → 𝓞 L}
    (hP : P = C π₀ + X * ∑ l ∈ range k, C (lam l) * X ^ l) {B K : ℝ} {F : (𝓞 L)[X]}
    (h : homogeneous_eval_membership_relation P k D π₀ B F) (a b : 𝓞 L)
    (hK : house_norm π₀ * house_norm a + house_norm b * (house_norm π₀ + 1 + ∑ l ∈ range k, house_norm (lam l)) ≤ K) (n : ℕ) :
    homogeneous_eval_membership_relation P k (D + n) π₀ (B * K ^ n) (F * (C a * X + C b) ^ n) := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    have := ih.integral_step_smul hk hP a b hK
    rw [← add_assoc, pow_succ, pow_succ, ← mul_assoc, ← mul_assoc]
    exact this

theorem homogeneous_eval_membership_relation.predicate_finite_product_bound (hk : 1 ≤ k) {π₀ : 𝓞 L} {lam : ℕ → 𝓞 L}
    (hP : P = C π₀ + X * ∑ l ∈ range k, C (lam l) * X ^ l) {K : ℝ} {ι : Type*} (s : Finset ι)
    (a b : ι → 𝓞 L)
    (hK : ∀ i ∈ s, house_norm π₀ * house_norm (a i) + house_norm (b i) * (house_norm π₀ + 1 + ∑ l ∈ range k, house_norm (lam l)) ≤ K)
    (n : ℕ) {B : ℝ} {F : (𝓞 L)[X]} (h : homogeneous_eval_membership_relation P k D π₀ B F) :
    homogeneous_eval_membership_relation P k (D + s.card * n) π₀ (B * K ^ (s.card * n)) (F * ∏ i ∈ s, (C (a i) * X + C (b i)) ^ n) := by
  classical
  revert hK
  refine Finset.induction_on s ?_ ?_
  · intro _
    simpa using h
  · intro i s hi ih hK
    have h' := (ih fun j hj => hK j (mem_insert_of_mem hj)).predicate_iterate_n_steps hk hP (a i) (b i)
      (hK i (mem_insert_self i s)) n
    have e1 : D + (s.card + 1) * n = D + s.card * n + n := by ring
    have e2 : B * K ^ ((s.card + 1) * n) = B * K ^ (s.card * n) * K ^ n := by ring
    have eval_rename_sum_inr_eq_aeval_map : F * ((C (a i) * X + C (b i)) ^ n * ∏ j ∈ s, (C (a j) * X + C (b j)) ^ n) =
        F * (∏ j ∈ s, (C (a j) * X + C (b j)) ^ n) * (C (a i) * X + C (b i)) ^ n := by ring
    rw [Finset.card_insert_of_notMem hi, prod_insert hi, e1, e2, eval_rename_sum_inr_eq_aeval_map]
    exact h'

theorem coeff_bound_product_linear {ι : Type*} (s : Finset ι) (a b : ι → 𝓞 L) {H : ℝ} (hH : 0 ≤ H)
    (ha : ∀ i ∈ s, house_norm (a i) ≤ H) (hb : ∀ i ∈ s, house_norm (b i) ≤ H) (l : ℕ) :
    house_norm ((∏ i ∈ s, (C (a i) * X + C (b i))).coeff l) ≤ (2 * H) ^ s.card := by
  classical
  revert ha hb l
  refine Finset.induction_on s ?_ ?_
  · intro _ _ l
    rcases l with _ | l
    · simp [house_norm_one]
    · simp [coeff_one, house_norm_zero_house_norm_bounded_decomposition]
  · intro i s hi ih ha hb l
    have hG := ih (fun j hj => ha j (mem_insert_of_mem hj)) (fun j hj => hb j (mem_insert_of_mem hj))
    rw [prod_insert hi, Finset.card_insert_of_notMem hi, pow_succ]
    have hM : 0 ≤ (2 * H) ^ s.card := pow_nonneg (by linarith) _
    have e : ((C (a i) * X + C (b i)) * ∏ j ∈ s, (C (a j) * X + C (b j))).coeff l =
        a i * (X * ∏ j ∈ s, (C (a j) * X + C (b j))).coeff l +
          b i * (∏ j ∈ s, (C (a j) * X + C (b j))).coeff l := by
      rw [add_mul, mul_assoc, coeff_add, coeff_C_mul, coeff_C_mul]
    have hX : house_norm ((X * ∏ j ∈ s, (C (a j) * X + C (b j))).coeff l) ≤ (2 * H) ^ s.card := by
      rcases l with _ | l
      · rw [coeff_X_mul_zero, house_norm_zero_house_norm_bounded_decomposition]
        exact hM
      · rw [coeff_X_mul]
        exact hG l
    rw [e]
    have boolean_component_weight := hG l
    generalize (X * ∏ j ∈ s, (C (a j) * X + C (b j))).coeff l = u at hX ⊢
    generalize (∏ j ∈ s, (C (a j) * X + C (b j))).coeff l = v at boolean_component_weight ⊢
    calc house_norm (a i * u + b i * v) ≤ house_norm (a i * u) + house_norm (b i * v) := house_norm_add_le_house_norm_bounded_decomposition _ _
      _ ≤ house_norm (a i) * house_norm u + house_norm (b i) * house_norm v := add_le_add (house_norm_mul_le_house_norm_bounded_decomposition _ _) (house_norm_mul_le_house_norm_bounded_decomposition _ _)
      _ ≤ H * (2 * H) ^ s.card + H * (2 * H) ^ s.card :=
          add_le_add (mul_le_mul (ha i (mem_insert_self i s)) hX (house_norm_nonneg_house_norm_bounded_decomposition _) hH)
            (mul_le_mul (hb i (mem_insert_self i s)) boolean_component_weight (house_norm_nonneg_house_norm_bounded_decomposition _) hH)
      _ = (2 * H) ^ s.card * (2 * H) := by ring

theorem nat_degree_product_linear {ι : Type*} (s : Finset ι) (a b : ι → 𝓞 L) :
    (∏ i ∈ s, (C (a i) * X + C (b i))).natDegree ≤ s.card := by
  classical
  refine Finset.induction_on s (by simp) ?_
  intro i s hi ih
  rw [prod_insert hi, Finset.card_insert_of_notMem hi]
  have h1 := natDegree_linear_le (a := a i) (b := b i)
  exact natDegree_mul_le.trans (by omega)

theorem poly_decompose_degree_le_k {p : (𝓞 L)[X]} (hp : p.natDegree ≤ k) :
    p = C (p.coeff 0) + X * ∑ l ∈ range k, C (p.coeff (l + 1)) * X ^ l := by
  conv_lhs => rw [p.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hp)]
  rw [sum_range_succ', pow_zero, mul_one, add_comm, mul_sum]
  congr 1
  exact sum_congr rfl fun l _ => by ring

def valuation_bound_formula (H : ℝ) (k : ℕ) : ℝ := H * (2 * (2 * H) ^ k + 1 + k * (2 * H) ^ k)

theorem difference_lower_bound {ι : Type*} (s : Finset ι) (a b : ι → 𝓞 L) {H : ℝ} (hH : 0 ≤ H)
    (ha : ∀ i ∈ s, house_norm (a i) ≤ H) (hb : ∀ i ∈ s, house_norm (b i) ≤ H) {a' b' : 𝓞 L} (ha' : house_norm a' ≤ H)
    (hb' : house_norm b' ≤ H) :
    house_norm ((∏ i ∈ s, (C (a i) * X + C (b i))).coeff 0) * house_norm a' + house_norm b' *
                (house_norm ((∏ i ∈ s, (C (a i) * X + C (b i))).coeff 0) + 1 +
                  ∑ l ∈ range s.card, house_norm ((∏ i ∈ s, (C (a i) * X + C (b i))).coeff (l + 1))) ≤
      valuation_bound_formula H s.card := by
  have hc := coeff_bound_product_linear s a b hH ha hb
  have hsum : ∑ l ∈ range s.card, house_norm ((∏ i ∈ s, (C (a i) * X + C (b i))).coeff (l + 1)) ≤
      s.card * (2 * H) ^ s.card := by
    calc _ ≤ ∑ _l ∈ range s.card, (2 * H) ^ s.card := sum_le_sum fun l _ => hc (l + 1)
      _ = s.card * (2 * H) ^ s.card := by simp
  have h0 := hc 0
  have hM : 0 ≤ (2 * H) ^ s.card := pow_nonneg (by linarith) _
  have hnn : 0 ≤ house_norm ((∏ i ∈ s, (C (a i) * X + C (b i))).coeff 0) + 1 +
      ∑ l ∈ range s.card, house_norm ((∏ i ∈ s, (C (a i) * X + C (b i))).coeff (l + 1)) :=
    add_nonneg (add_nonneg (house_norm_nonneg_house_norm_bounded_decomposition _) zero_le_one) (sum_nonneg fun l _ => house_norm_nonneg_house_norm_bounded_decomposition _)
  calc _ ≤ (2 * H) ^ s.card * H + H * ((2 * H) ^ s.card + 1 + s.card * (2 * H) ^ s.card) :=
        add_le_add (mul_le_mul h0 ha' (house_norm_nonneg_house_norm_bounded_decomposition _) hM)
          (mul_le_mul hb' (by linarith) hnn hH)
    _ = valuation_bound_formula H s.card := by unfold valuation_bound_formula; ring

end spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.evaluation_subspace_2.house_norm_bounded_decomposition
