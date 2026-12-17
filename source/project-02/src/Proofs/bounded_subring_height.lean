module
public import Proofs.height_function_properties

@[expose] public section

noncomputable section

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

open NumberField diophantine_approximation_height_bounds

variable {Ω : Type*} (F : Ω → Type) [∀ o, Field (F o)] [∀ o, NumberField (F o)] (H : Ω → ℝ)

def bounded_subring_linear_recurrence_and_polynomial_bounds : Subring (∀ o, F o) where
  carrier := {x | ∃ C : ℝ, ∀ o, ht (x o) ≤ C * max 1 (H o)}
  zero_mem' := ⟨0, fun o => by simp⟩
  one_mem' := ⟨0, fun o => by simp⟩
  neg_mem' := fun ⟨C, h⟩ => ⟨C, fun o => by simpa using h o⟩
  mul_mem' := fun {x y} ⟨C, h⟩ ⟨C', h'⟩ => ⟨C + C', fun o =>
    (height_mul_le_add_height_bound_algebraic_independence (x o) (y o)).trans (by linarith [h o, h' o])⟩
  add_mem' := fun {x y} ⟨C, h⟩ ⟨C', h'⟩ => ⟨Real.log 2 + C + C', fun o =>
    (height_add_le_log2_add_height_bound_algebraic_independence (x o) (y o)).trans (by
      have := mul_le_mul_of_nonneg_left (le_max_left 1 (H o)) (Real.log_nonneg one_le_two)
      linarith [h o, h' o])⟩

namespace bounded_subring_linear_recurrence_and_polynomial_bounds

variable {F H}

def gen_element_of_index_schanuel_main_existence (o : Ω) : bounded_subring_linear_recurrence_and_polynomial_bounds F H →+* F o := (Pi.evalRingHom F o).comp (bounded_subring_linear_recurrence_and_polynomial_bounds F H).subtype

@[simp] theorem eval_at_apply (o : Ω) (x : bounded_subring_linear_recurrence_and_polynomial_bounds F H) : gen_element_of_index_schanuel_main_existence o x = x.1 o := rfl

theorem mem_R_iff_zero {x : ∀ o, F o} : x ∈ bounded_subring_linear_recurrence_and_polynomial_bounds F H ↔ ∃ C : ℝ, ∀ o, ht (x o) ≤ C * max 1 (H o) := Iff.rfl

theorem mem_bounded_iff_H (hH : ∀ o, 1 ≤ H o) {x : ∀ o, F o} :
    x ∈ bounded_subring_linear_recurrence_and_polynomial_bounds F H ↔ ∃ C : ℝ, ∀ o, ht (x o) ≤ C * H o := by
  rw [mem_R_iff_zero]
  exact exists_congr fun C => forall_congr' fun o => by rw [max_eq_right (hH o)]

theorem mem_filtration_monotone {x : ∀ o, F o} (C : ℝ) (hC : 0 ≤ C) (h : ∀ o, ht (x o) ≤ C * (H o + 1)) :
    x ∈ bounded_subring_linear_recurrence_and_polynomial_bounds F H :=
  mem_R_iff_zero.mpr ⟨2 * C, fun o => (h o).trans <| by
    nlinarith [le_max_left 1 (H o), le_max_right 1 (H o)]⟩

theorem inverse_in_R {x : ∀ o, F o} (hx : x ∈ bounded_subring_linear_recurrence_and_polynomial_bounds F H) : (fun o => (x o)⁻¹) ∈ bounded_subring_linear_recurrence_and_polynomial_bounds F H := by
  obtain ⟨C, hC⟩ := mem_R_iff_zero.mp hx
  exact mem_R_iff_zero.mpr ⟨C, fun o => by simpa using hC o⟩

private theorem mul_le_sum_max_zero {α : Type*} (s : Finset α) (C : α → ℝ) {i : α} (hi : i ∈ s) {m : ℝ}
    (hm : 0 ≤ m) : C i * m ≤ (∑ j ∈ s, max 0 (C j)) * m :=
  mul_le_mul_of_nonneg_right ((le_max_right 0 (C i)).trans
    (Finset.single_le_sum (fun j _ => le_max_left 0 (C j)) hi)) hm

private theorem sum_max_zero_nonneg {α : Type*} (s : Finset α) (C : α → ℝ) : 0 ≤ ∑ j ∈ s, max 0 (C j) :=
  Finset.sum_nonneg fun _ _ => le_max_left _ _

private theorem finite_support_bounded_bounded_subring_height {α : Type*} (s : Finset α) (x : α → ∀ o, F o)
    (hx : ∀ i ∈ s, x i ∈ bounded_subring_linear_recurrence_and_polynomial_bounds F H) (h0 : ∀ i ∉ s, ∀ o, x i o = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i o, ht (x i o) ≤ C * max 1 (H o) := by
  classical
  choose! C hC using fun i hi => mem_R_iff_zero.mp (hx i hi)
  refine ⟨∑ j ∈ s, max 0 (C j), sum_max_zero_nonneg s C, fun i o => ?_⟩
  have hM : (0 : ℝ) ≤ max 1 (H o) := zero_le_one.trans (le_max_left _ _)
  by_cases hi : i ∈ s
  · exact (hC i hi o).trans (mul_le_sum_max_zero s C hi hM)
  · rw [h0 i hi o, height_zero_height_bound_algebraic_independence]
    exact mul_nonneg (sum_max_zero_nonneg s C) hM

theorem inverse_bounded {α : Type*} [Finite α] (x : α → bounded_subring_linear_recurrence_and_polynomial_bounds F H) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i o, ht ((x i).1 o) ≤ C * max 1 (H o) := by
  obtain ⟨_⟩ := nonempty_fintype α
  exact finite_support_bounded_bounded_subring_height Finset.univ (fun i => (x i).1) (fun i _ => (x i).2) (by simp)

theorem choice_function_in_family {α : Type*} [Finite α] (x : α → bounded_subring_linear_recurrence_and_polynomial_bounds F H) (c : Ω → α) :
    (fun o => (x (c o)).1 o) ∈ bounded_subring_linear_recurrence_and_polynomial_bounds F H := by
  obtain ⟨C, -, hC⟩ := inverse_bounded x
  exact mem_R_iff_zero.mpr ⟨C, fun o => hC (c o) o⟩

theorem select_bounded {α : Type*} [Finite α] (x : α → bounded_subring_linear_recurrence_and_polynomial_bounds F H) {y : ∀ o, F o}
    (h : ∀ o, y o = 0 ∨ ∃ i, y o = (x i).1 o) : y ∈ bounded_subring_linear_recurrence_and_polynomial_bounds F H := by
  obtain ⟨C, valuation_compat_4, hC⟩ := inverse_bounded x
  refine mem_R_iff_zero.mpr ⟨C, fun o => ?_⟩
  rcases h o with h | ⟨i, h⟩
  · rw [h, height_zero_height_bound_algebraic_independence]
    exact mul_nonneg valuation_compat_4 (zero_le_one.trans (le_max_left _ _))
  · rw [h]
    exact hC i o

theorem nat_log_bounded (N : Ω → ℕ) (C : ℝ) (h : ∀ o, Real.log (N o) ≤ C * max 1 (H o)) :
    (fun o => (N o : F o)) ∈ bounded_subring_linear_recurrence_and_polynomial_bounds F H :=
  mem_R_iff_zero.mpr ⟨C, fun o => (height_nat_le_n_height_bound_transcendence (N o)).trans (h o)⟩

theorem pullback_bounded {Ω' : Type*} (φ : Ω' → Ω) {H' : Ω' → ℝ} (C : ℝ) (hH : ∀ o, H (φ o) ≤ C * max 1 (H' o))
    {x : ∀ o, F o} (hx : x ∈ bounded_subring_linear_recurrence_and_polynomial_bounds F H) :
    (fun o => x (φ o)) ∈ bounded_subring_linear_recurrence_and_polynomial_bounds (fun o => F (φ o)) H' := by
  obtain ⟨C₀, hC₀⟩ := mem_R_iff_zero.mp hx
  refine mem_R_iff_zero.mpr ⟨max C₀ 0 * max 1 C, fun o => ?_⟩
  have hM : 1 ≤ max 1 (H' o) := le_max_left _ _
  have h1 : max 1 (H (φ o)) ≤ max 1 C * max 1 (H' o) :=
    max_le (one_le_mul_of_one_le_of_one_le (le_max_left _ _) hM)
      ((hH o).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (zero_le_one.trans hM)))
  calc ht (x (φ o)) ≤ C₀ * max 1 (H (φ o)) := hC₀ (φ o)
    _ ≤ max C₀ 0 * max 1 (H (φ o)) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (zero_le_one.trans (le_max_left _ _))
    _ ≤ max C₀ 0 * (max 1 C * max 1 (H' o)) := mul_le_mul_of_nonneg_left h1 (le_max_right _ _)
    _ = max C₀ 0 * max 1 C * max 1 (H' o) := (mul_assoc _ _ _).symm

theorem exists_polynomial_lift (P : ∀ o, Polynomial (F o)) (D : ℕ) (hD : ∀ o, (P o).natDegree ≤ D)
    (hP : ∀ i, (fun o => (P o).coeff i) ∈ bounded_subring_linear_recurrence_and_polynomial_bounds F H) :
    ∃ Q : Polynomial (bounded_subring_linear_recurrence_and_polynomial_bounds F H), Q.natDegree ≤ D ∧ ∀ o, Q.map (gen_element_of_index_schanuel_main_existence o) = P o := by
  refine ⟨∑ i ∈ Finset.range (D + 1), Polynomial.monomial i ⟨_, hP i⟩,
    Polynomial.natDegree_sum_le_of_forall_le _ _ fun i hi =>
      (Polynomial.natDegree_monomial_le _).trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)), fun o => ?_⟩
  conv_rhs => rw [(P o).as_sum_range' (D + 1) (Nat.lt_succ_of_le (hD o))]
  simp [Polynomial.map_sum]

theorem lift_mvpolynomial_coefficientwise {σ : Type*} [Finite σ] (P : ∀ o, MvPolynomial σ (F o)) (D : ℕ)
    (hD : ∀ o, (P o).totalDegree ≤ D) (hP : ∀ m, (fun o => (P o).coeff m) ∈ bounded_subring_linear_recurrence_and_polynomial_bounds F H) :
    ∃ Q : MvPolynomial σ (bounded_subring_linear_recurrence_and_polynomial_bounds F H), Q.totalDegree ≤ D ∧ ∀ o, Q.map (gen_element_of_index_schanuel_main_existence o) = P o := by
  classical
  set S := (Finsupp.finite_of_degree_le (σ := σ) D).toFinset
  refine ⟨∑ m ∈ S, MvPolynomial.monomial m ⟨_, hP m⟩,
    (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_), fun o => ?_⟩
  · exact (MvPolynomial.totalDegree_monomial_le _ _).trans (by simpa [S, Finsupp.sum, Finsupp.degree_apply] using hm)
  · ext m
    rw [MvPolynomial.coeff_map, MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_monomial, Finset.sum_ite_eq']
    split_ifs with hm
    · rfl
    · rw [MvPolynomial.notMem_support_iff.mp fun hs => hm (by
        simpa [S, Finsupp.sum, Finsupp.degree_apply] using (MvPolynomial.le_totalDegree hs).trans (hD o))]
      simp

theorem lift_bivariate_polynomial_coefficientwise (P : ∀ o, Polynomial (Polynomial (F o))) (D : ℕ) (hD : ∀ o, (P o).natDegree ≤ D)
    (hD' : ∀ o j, ((P o).coeff j).natDegree ≤ D)
    (hP : ∀ i j, (fun o => ((P o).coeff j).coeff i) ∈ bounded_subring_linear_recurrence_and_polynomial_bounds F H) :
    ∃ Q : Polynomial (Polynomial (bounded_subring_linear_recurrence_and_polynomial_bounds F H)), Q.natDegree ≤ D ∧ (∀ j, (Q.coeff j).natDegree ≤ D) ∧
      ∀ o, Q.map (Polynomial.mapRingHom (gen_element_of_index_schanuel_main_existence o)) = P o := by
  choose Q hQ hQP using fun j =>
    exists_polynomial_lift (fun o => (P o).coeff j) D (fun o => hD' o j) (fun i => hP i j)
  refine ⟨∑ j ∈ Finset.range (D + 1), Polynomial.monomial j (Q j),
    Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj =>
      (Polynomial.natDegree_monomial_le _).trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)),
    fun j => ?_, fun o => ?_⟩
  · simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq']
    split_ifs
    exacts [hQ j, by simp]
  · conv_rhs => rw [(P o).as_sum_range' (D + 1) (Nat.lt_succ_of_le (hD o))]
    simp [Polynomial.map_sum, hQP]

theorem univariate_coefficient_height_bound (Q : Polynomial (bounded_subring_linear_recurrence_and_polynomial_bounds F H)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i o, ht ((Q.map (gen_element_of_index_schanuel_main_existence o)).coeff i) ≤ C * max 1 (H o) := by
  obtain ⟨C, valuation_compat_4, hC⟩ := finite_support_bounded_bounded_subring_height Q.support (fun i => (Q.coeff i).1)
    (fun i _ => (Q.coeff i).2) (fun i hi o => by simp [Polynomial.notMem_support_iff.mp hi])
  exact ⟨C, valuation_compat_4, fun i o => by simpa using hC i o⟩

theorem mvpolynomial_coefficient_height_bound {σ : Type*} (Q : MvPolynomial σ (bounded_subring_linear_recurrence_and_polynomial_bounds F H)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m o, ht ((Q.map (gen_element_of_index_schanuel_main_existence o)).coeff m) ≤ C * max 1 (H o) := by
  obtain ⟨C, valuation_compat_4, hC⟩ := finite_support_bounded_bounded_subring_height Q.support (fun m => (Q.coeff m).1)
    (fun m _ => (Q.coeff m).2) (fun m hm o => by simp [MvPolynomial.notMem_support_iff.mp hm])
  exact ⟨C, valuation_compat_4, fun m o => by simpa [MvPolynomial.coeff_map] using hC m o⟩

theorem bivariate_coefficient_height_bound (Q : Polynomial (Polynomial (bounded_subring_linear_recurrence_and_polynomial_bounds F H))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i j o,
      ht (((Q.map (Polynomial.mapRingHom (gen_element_of_index_schanuel_main_existence o))).coeff j).coeff i) ≤ C * max 1 (H o) := by
  classical
  choose C valuation_compat_4 hC using fun j => univariate_coefficient_height_bound (Q.coeff j)
  refine ⟨∑ j ∈ Q.support, max 0 (C j), sum_max_zero_nonneg _ _, fun i j o => ?_⟩
  have hM : (0 : ℝ) ≤ max 1 (H o) := zero_le_one.trans (le_max_left _ _)
  rw [Polynomial.coeff_map, Polynomial.coe_mapRingHom]
  by_cases hj : j ∈ Q.support
  · exact (hC j i o).trans (mul_le_sum_max_zero _ _ hj hM)
  · rw [Polynomial.notMem_support_iff.mp hj, Polynomial.map_zero, Polynomial.coeff_zero, height_zero_height_bound_algebraic_independence]
    exact mul_nonneg (sum_max_zero_nonneg _ C) hM

end bounded_subring_linear_recurrence_and_polynomial_bounds

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
