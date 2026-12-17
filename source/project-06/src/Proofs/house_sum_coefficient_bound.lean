import Proofs.transcendence_valuation_bounds

noncomputable section
namespace bounded_height_framework.height_bound_transcendence
open NumberField Polynomial IntermediateField Module WithZero D

variable {K : Type} [Field K] [NumberField K]

def total_house (P : (𝓞 K)[X][X]) : ℝ :=
  ∑ i ∈ P.support, ∑ j ∈ (P.coeff i).support, house (((P.coeff i).coeff j : 𝓞 K) : K)

section section_name_2
variable {R : Type*} [Semiring R] (f : R → ℝ)

private def sum_nat_abs_coeffs_height_bounds_transfer (p : R[X]) : ℝ := ∑ j ∈ p.support, f (p.coeff j)

variable {f}

private theorem sum_nat_abs_coeffs_extend_finset (h0 : f 0 = 0) {p : R[X]} {s : Finset ℕ} (hs : p.support ⊆ s) :
    sum_nat_abs_coeffs_height_bounds_transfer f p = ∑ j ∈ s, f (p.coeff j) :=
  Finset.sum_subset hs fun _ _ hj => by rw [notMem_support_iff.mp hj, h0]

private theorem coeff_sum_nonneg (hnn : ∀ a, 0 ≤ f a) (p : R[X]) : 0 ≤ sum_nat_abs_coeffs_height_bounds_transfer f p :=
  Finset.sum_nonneg fun _ _ => hnn _

private theorem coeff_sum_geq_single_coeff (h0 : f 0 = 0) (hnn : ∀ a, 0 ≤ f a) (p : R[X]) (j : ℕ) :
    f (p.coeff j) ≤ sum_nat_abs_coeffs_height_bounds_transfer f p := by
  by_cases hj : j ∈ p.support
  · exact Finset.single_le_sum (f := fun i => f (p.coeff i)) (fun i _ => hnn _) hj
  · rw [notMem_support_iff.mp hj, h0]
    exact coeff_sum_nonneg hnn p

private theorem coeff_sum_zero_poly : sum_nat_abs_coeffs_height_bounds_transfer f (0 : R[X]) = 0 := by
  simp [sum_nat_abs_coeffs_height_bounds_transfer]

private theorem height_monomial_eq_nat_abs (h0 : f 0 = 0) (n : ℕ) (c : R) : sum_nat_abs_coeffs_height_bounds_transfer f (monomial n c) = f c := by
  rw [sum_nat_abs_coeffs_extend_finset h0 (support_monomial_subset n c), Finset.sum_singleton, coeff_monomial_same]

private theorem mvpoly_coeff_sum_triangle (h0 : f 0 = 0) (bound_add_diophantine_approximation_bounds_7 : ∀ a b, f (a + b) ≤ f a + f b) (p q : R[X]) :
    sum_nat_abs_coeffs_height_bounds_transfer f (p + q) ≤ sum_nat_abs_coeffs_height_bounds_transfer f p + sum_nat_abs_coeffs_height_bounds_transfer f q := by
  rw [sum_nat_abs_coeffs_extend_finset h0 (support_add (p := p) (q := q)),
    sum_nat_abs_coeffs_extend_finset h0 (Finset.subset_union_left (s₂ := q.support)),
    sum_nat_abs_coeffs_extend_finset h0 (Finset.subset_union_right (s₁ := p.support)), ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun j _ => by rw [coeff_add]; exact bound_add_diophantine_approximation_bounds_7 _ _

private theorem l1_norm_sum_triangle_inequality (h0 : f 0 = 0) (bound_add_diophantine_approximation_bounds_7 : ∀ a b, f (a + b) ≤ f a + f b) {ι : Type*}
    (s : Finset ι) (g : ι → R[X]) : sum_nat_abs_coeffs_height_bounds_transfer f (∑ i ∈ s, g i) ≤ ∑ i ∈ s, sum_nat_abs_coeffs_height_bounds_transfer f (g i) :=
  Finset.le_sum_of_subadditive (sum_nat_abs_coeffs_height_bounds_transfer f) coeff_sum_zero_poly.le (mvpoly_coeff_sum_triangle h0 bound_add_diophantine_approximation_bounds_7) s g

private theorem nat_abs_sum_submultiplicative (h0 : f 0 = 0) (bound_add_diophantine_approximation_bounds_7 : ∀ a b, f (a + b) ≤ f a + f b)
    (hmul : ∀ a b, f (a * b) ≤ f a * f b) (p q : R[X]) :
    sum_nat_abs_coeffs_height_bounds_transfer f (p * q) ≤ sum_nat_abs_coeffs_height_bounds_transfer f p * sum_nat_abs_coeffs_height_bounds_transfer f q := by
  calc sum_nat_abs_coeffs_height_bounds_transfer f (p * q)
      = sum_nat_abs_coeffs_height_bounds_transfer f (∑ i ∈ p.support, ∑ j ∈ q.support, monomial (i + j) (p.coeff i * q.coeff j)) := by
        rw [mul_eq_sum_sum]; rfl
    _ ≤ ∑ i ∈ p.support, sum_nat_abs_coeffs_height_bounds_transfer f (∑ j ∈ q.support, monomial (i + j) (p.coeff i * q.coeff j)) :=
        l1_norm_sum_triangle_inequality h0 bound_add_diophantine_approximation_bounds_7 _ _
    _ ≤ ∑ i ∈ p.support, ∑ j ∈ q.support, sum_nat_abs_coeffs_height_bounds_transfer f (monomial (i + j) (p.coeff i * q.coeff j)) :=
        Finset.sum_le_sum fun i _ => l1_norm_sum_triangle_inequality h0 bound_add_diophantine_approximation_bounds_7 _ _
    _ ≤ ∑ i ∈ p.support, ∑ j ∈ q.support, f (p.coeff i) * f (q.coeff j) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
          rw [height_monomial_eq_nat_abs h0]; exact hmul _ _
    _ = sum_nat_abs_coeffs_height_bounds_transfer f p * sum_nat_abs_coeffs_height_bounds_transfer f q := by rw [sum_nat_abs_coeffs_height_bounds_transfer, sum_nat_abs_coeffs_height_bounds_transfer, Finset.sum_mul_sum]

private theorem coeff_sum_nsmul_le (h0 : f 0 = 0) (bound_add_diophantine_approximation_bounds_7 : ∀ a b, f (a + b) ≤ f a + f b) (m : ℕ) (a : R) :
    f (m • a) ≤ m * f a := by
  induction m with
  | zero => simp [h0]
  | succ m ih =>
    rw [succ_nsmul]
    push_cast
    linarith [bound_add_diophantine_approximation_bounds_7 (m • a) a]

private theorem house_derivative_bound_height_bound_transcendence (h0 : f 0 = 0) (bound_add_diophantine_approximation_bounds_7 : ∀ a b, f (a + b) ≤ f a + f b)
    (hnn : ∀ a, 0 ≤ f a) (p : R[X]) : sum_nat_abs_coeffs_height_bounds_transfer f (derivative p) ≤ p.natDegree * sum_nat_abs_coeffs_height_bounds_transfer f p := by
  calc sum_nat_abs_coeffs_height_bounds_transfer f (derivative p)
      = sum_nat_abs_coeffs_height_bounds_transfer f (∑ n ∈ p.support, C (p.coeff n * n) * X ^ (n - 1)) := by
        rw [derivative_apply]; rfl
    _ ≤ ∑ n ∈ p.support, sum_nat_abs_coeffs_height_bounds_transfer f (C (p.coeff n * n) * X ^ (n - 1)) := l1_norm_sum_triangle_inequality h0 bound_add_diophantine_approximation_bounds_7 _ _
    _ ≤ ∑ n ∈ p.support, (p.natDegree : ℝ) * f (p.coeff n) := Finset.sum_le_sum fun n hn => by
        rw [C_mul_X_pow_eq_monomial, height_monomial_eq_nat_abs h0, ← nsmul_eq_mul']
        exact (coeff_sum_nsmul_le h0 bound_add_diophantine_approximation_bounds_7 n _).trans <| mul_le_mul_of_nonneg_right
          (Nat.cast_le.mpr (le_natDegree_of_mem_supp n hn)) (hnn _)
    _ = p.natDegree * sum_nat_abs_coeffs_height_bounds_transfer f p := by rw [sum_nat_abs_coeffs_height_bounds_transfer, Finset.mul_sum]

end section_name_2

private def house_on_ring_of_integers (a : 𝓞 K) : ℝ := house (a : K)

private theorem house_zero_eq_zero_height_bound_transcendence_3 : house_on_ring_of_integers (0 : 𝓞 K) = 0 := by
  simp [house_on_ring_of_integers, house]

private theorem house_nonneg_height_bound_transcendence (a : 𝓞 K) : 0 ≤ house_on_ring_of_integers a := house_nonneg _

private theorem house_add_le_height_bound_transcendence (a b : 𝓞 K) : house_on_ring_of_integers (a + b) ≤ house_on_ring_of_integers a + house_on_ring_of_integers b := by
  simpa [house_on_ring_of_integers] using house_add_le (a : K) b

private theorem house_mul_le_height_bound_transcendence (a b : 𝓞 K) : house_on_ring_of_integers (a * b) ≤ house_on_ring_of_integers a * house_on_ring_of_integers b := by
  simpa [house_on_ring_of_integers] using house_mul_le (a : K) b

private def house_poly (p : (𝓞 K)[X]) : ℝ := sum_nat_abs_coeffs_height_bounds_transfer house_on_ring_of_integers p

private theorem house_poly_zero_eq_zero : house_poly (0 : (𝓞 K)[X]) = 0 := coeff_sum_zero_poly

private theorem house_poly_nonneg (p : (𝓞 K)[X]) : 0 ≤ house_poly p :=
  coeff_sum_nonneg house_nonneg_height_bound_transcendence p

private theorem house_poly_add_le_height_bound_transcendence (p q : (𝓞 K)[X]) :
    house_poly (p + q) ≤ house_poly p + house_poly q :=
  mvpoly_coeff_sum_triangle house_zero_eq_zero_height_bound_transcendence_3 house_add_le_height_bound_transcendence p q

private theorem house_poly_mul_le_height_bound_transcendence (p q : (𝓞 K)[X]) :
    house_poly (p * q) ≤ house_poly p * house_poly q :=
  nat_abs_sum_submultiplicative house_zero_eq_zero_height_bound_transcendence_3 house_add_le_height_bound_transcendence house_mul_le_height_bound_transcendence p q

private theorem iterated_house_eq_sum (P : (𝓞 K)[X][X]) : total_house P = sum_nat_abs_coeffs_height_bounds_transfer house_poly P := rfl

theorem iterated_house_nonneg (P : (𝓞 K)[X][X]) : 0 ≤ total_house P :=
  coeff_sum_nonneg house_poly_nonneg P

theorem house_coeff_le_house_norm (P : (𝓞 K)[X][X]) (i j : ℕ) :
    house (((P.coeff i).coeff j : 𝓞 K) : K) ≤ total_house P :=
  (coeff_sum_geq_single_coeff house_zero_eq_zero_height_bound_transcendence_3 house_nonneg_height_bound_transcendence (P.coeff i) j).trans
    ((coeff_sum_geq_single_coeff house_poly_zero_eq_zero house_poly_nonneg P i).trans_eq (iterated_house_eq_sum P).symm)

theorem house_of_constant_poly (p : (𝓞 K)[X]) :
    total_house (C p) = ∑ j ∈ p.support, house ((p.coeff j : 𝓞 K) : K) := by
  rw [iterated_house_eq_sum, ← monomial_zero_left, height_monomial_eq_nat_abs house_poly_zero_eq_zero]
  rfl

theorem iterated_house_add_le (P Q : (𝓞 K)[X][X]) : total_house (P + Q) ≤ total_house P + total_house Q :=
  mvpoly_coeff_sum_triangle house_poly_zero_eq_zero house_poly_add_le_height_bound_transcendence P Q

theorem house_norm_mul_le_root_height_bounds_3 (P Q : (𝓞 K)[X][X]) : total_house (P * Q) ≤ total_house P * total_house Q :=
  nat_abs_sum_submultiplicative house_poly_zero_eq_zero house_poly_add_le_height_bound_transcendence house_poly_mul_le_height_bound_transcendence P Q

theorem norm_le_pow_of_pow (P : (𝓞 K)[X][X]) (n : ℕ) : total_house (P ^ n) ≤ max 1 (total_house P) ^ n := by
  induction n with
  | zero =>
    have h1 : house (1 : K) = 1 := by simpa using house_pow (1 : K) 0
    rw [pow_zero, pow_zero, iterated_house_eq_sum, ← C_1, ← monomial_zero_left,
      height_monomial_eq_nat_abs house_poly_zero_eq_zero, house_poly, ← C_1, ← monomial_zero_left,
      height_monomial_eq_nat_abs house_zero_eq_zero_height_bound_transcendence_3, house_on_ring_of_integers]
    simp [h1]
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (house_norm_mul_le_root_height_bounds_3 _ _).trans <| mul_le_mul ih (le_max_right _ _) (iterated_house_nonneg P)
      (pow_nonneg (zero_le_one.trans (le_max_left _ _)) n)

theorem house_derivative_le_degree_mul_house (P : (𝓞 K)[X][X]) :
    total_house (derivative P) ≤ P.natDegree * total_house P :=
  house_derivative_bound_height_bound_transcendence house_poly_zero_eq_zero house_poly_add_le_height_bound_transcendence house_poly_nonneg P

theorem house_coeff_derivative_sum_le (P : (𝓞 K)[X][X]) (n : ℕ) (hn : ∀ i, (P.coeff i).natDegree ≤ n) :
    total_house (P.sum fun i p => monomial i (derivative p)) ≤ n * total_house P := by
  rw [iterated_house_eq_sum, iterated_house_eq_sum, Polynomial.sum_def]
  calc sum_nat_abs_coeffs_height_bounds_transfer house_poly (∑ i ∈ P.support, monomial i (derivative (P.coeff i)))
      ≤ ∑ i ∈ P.support, sum_nat_abs_coeffs_height_bounds_transfer house_poly (monomial i (derivative (P.coeff i))) :=
        l1_norm_sum_triangle_inequality house_poly_zero_eq_zero house_poly_add_le_height_bound_transcendence _ _
    _ ≤ ∑ i ∈ P.support, (n : ℝ) * house_poly (P.coeff i) := Finset.sum_le_sum fun i _ => by
        rw [height_monomial_eq_nat_abs house_poly_zero_eq_zero]
        exact (house_derivative_bound_height_bound_transcendence house_zero_eq_zero_height_bound_transcendence_3 house_add_le_height_bound_transcendence house_nonneg_height_bound_transcendence _).trans <|
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hn i)) (house_poly_nonneg _)
    _ = n * sum_nat_abs_coeffs_height_bounds_transfer house_poly P := by rw [sum_nat_abs_coeffs_height_bounds_transfer, Finset.mul_sum]

private theorem coeff_house_le_exp {P : (𝓞 K)[X][X]} {n : ℕ} {Λ : ℝ} (h : field_extension_data P n Λ) (i j : ℕ) :
    house (((P.coeff i).coeff j : 𝓞 K) : K) ≤ Real.exp Λ := by
  have hl := (h.2 i).2 j
  rw [Real.log_le_iff_le_exp (lt_of_lt_of_le zero_lt_one (le_max_left _ _))] at hl
  exact (le_max_right _ _).trans hl

theorem house_le_poly_exp {P : (𝓞 K)[X][X]} {n : ℕ} {Λ : ℝ} (h : field_extension_data P n Λ) :
    total_house P ≤ (n + 1) ^ 2 * Real.exp Λ := by
  rw [iterated_house_eq_sum, sum_nat_abs_coeffs_extend_finset house_poly_zero_eq_zero (supp_subset_range (Nat.lt_succ_of_le h.1))]
  calc ∑ i ∈ Finset.range (n + 1), house_poly (P.coeff i)
      ≤ ∑ i ∈ Finset.range (n + 1), ((n + 1) * Real.exp Λ : ℝ) := Finset.sum_le_sum fun i _ => by
        rw [house_poly, sum_nat_abs_coeffs_extend_finset house_zero_eq_zero_height_bound_transcendence_3
          (supp_subset_range (Nat.lt_succ_of_le (h.2 i).1))]
        calc ∑ j ∈ Finset.range (n + 1), house_on_ring_of_integers ((P.coeff i).coeff j)
            ≤ ∑ j ∈ Finset.range (n + 1), Real.exp Λ :=
              Finset.sum_le_sum fun j _ => coeff_house_le_exp h i j
          _ = (n + 1) * Real.exp Λ := by simp
    _ = (n + 1) ^ 2 * Real.exp Λ := by simp; ring

theorem of_house_le_exp {P : (𝓞 K)[X][X]} {n : ℕ} {Λ : ℝ} (hΛ : 0 ≤ Λ) (total_coeff_degree : P.natDegree ≤ n)
    (h_deriv_degree_le : ∀ i, (P.coeff i).natDegree ≤ n) (h : total_house P ≤ Real.exp Λ) : field_extension_data P n Λ := by
  refine ⟨total_coeff_degree, fun i => ⟨h_deriv_degree_le i, fun j => ?_⟩⟩
  rw [Real.log_le_iff_le_exp (lt_of_lt_of_le zero_lt_one (le_max_left _ _))]
  exact max_le (Real.one_le_exp hΛ) ((house_coeff_le_house_norm P i j).trans h)

end bounded_height_framework.height_bound_transcendence
