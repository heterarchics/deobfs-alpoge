module
public import Proofs.primitive_element_height_bounds
public import Proofs.polynomial_l1_norm_height

@[expose] public section

noncomputable section
namespace bounded_height_framework.height_bound_implications.algebraic_height_bounds_4
open MvPolynomial

def four_times_factorial_cubed (d : ℕ) : ℕ := 4 * d.factorial ^ 3

section
variable {d : ℕ}

def basic_triple_polynomial (u : Fin 3) (i : Fin d) : MvPolynomial (Option (Fin d × Bool)) ℤ :=
  ![X (some (i, false)), 1 - X (some (i, false)), X (some (i, true))] u

def block_polynomial (b : branch_data d) : MvPolynomial (Option (Fin d × Bool)) ℤ :=
  (∑ j ∈ Finset.range d.factorial, X none ^ (j * (b.normalize_coupling : ℕ)) * basic_triple_polynomial b.coord ((b.perm ^ j) b.start)) +
    if b.shift then 1 else 0

theorem basic_triple_eval_correctness {K : Type} [Field K] (ζ : K) (x : Fin d → K) (u : Fin 3) (i : Fin d) :
    aeval (fun o : Option (Fin d × Bool) => o.elim ζ fun p => if p.2 then (x p.1)⁻¹ else x p.1) (basic_triple_polynomial u i) =
      mobius_transforms u (x i) := by
  fin_cases u <;> simp [basic_triple_polynomial, mobius_transforms]

theorem block_polynomial_eval_correctness {K : Type} [Field K] (ζ : K) (x : Fin d → K) (b : branch_data d) :
    aeval (fun o : Option (Fin d × Bool) => o.elim ζ fun p => if p.2 then (x p.1)⁻¹ else x p.1) (block_polynomial b) =
      b.pair_def ζ x := by
  cases h : b.shift <;> simp [block_polynomial, branch_data.pair_def, h, basic_triple_eval_correctness]

theorem basic_triple_total_degree_le_one (u : Fin 3) (i : Fin d) : (basic_triple_polynomial u i).totalDegree ≤ 1 := by
  fin_cases u
  · simp [basic_triple_polynomial, totalDegree_X]
  · exact (totalDegree_sub _ _).trans (by simp [totalDegree_X])
  · simp [basic_triple_polynomial, totalDegree_X]

theorem basic_triple_polynomial_l1_norm_bound (u : Fin 3) (i : Fin d) : mv_polynomial_l1_norm_polynomial_l1_norm_height (basic_triple_polynomial u i) ≤ 2 := by
  have hX : ∀ v : Option (Fin d × Bool), mv_polynomial_l1_norm_polynomial_l1_norm_height (X v : MvPolynomial (Option (Fin d × Bool)) ℤ) = 1 := fun v => by
    rw [X, mv_polynomial_l1_norm_monomial]; rfl
  fin_cases u
  · simp [basic_triple_polynomial, hX]
  · show mv_polynomial_l1_norm_polynomial_l1_norm_height (1 - X (some (i, false))) ≤ 2
    rw [sub_eq_add_neg]
    refine (mv_polynomial_l1_norm_add_le _ _).trans ?_
    rw [mv_polynomial_l1_norm_neg, max_coeff_one_polynomial_l1_norm_height, hX]
  · simp [basic_triple_polynomial, hX]

theorem block_polynomial_total_degree_bound (b : branch_data d) : (block_polynomial b).totalDegree ≤ d.factorial ^ 2 := by
  refine (totalDegree_add _ _).trans (max_le ((totalDegree_finsetSum _ _).trans (Finset.sup_le fun j hj => ?_)) ?_)
  · have hj' : j < d.factorial := Finset.mem_range.1 hj
    have hk : (b.normalize_coupling : ℕ) < d.factorial := b.normalize_coupling.2
    have hjk : j * (b.normalize_coupling : ℕ) < d.factorial * d.factorial := Nat.mul_lt_mul'' hj' hk
    refine (totalDegree_mul _ _).trans ?_
    have h1 := basic_triple_total_degree_le_one b.coord ((b.perm ^ j) b.start)
    have h2 : (X none ^ (j * (b.normalize_coupling : ℕ)) : MvPolynomial (Option (Fin d × Bool)) ℤ).totalDegree ≤ j * (b.normalize_coupling : ℕ) :=
      (totalDegree_pow _ _).trans (by simp [totalDegree_X])
    rw [sq]
    omega
  · split_ifs <;> simp

theorem block_polynomial_l1_norm_bound (b : branch_data d) : mv_polynomial_l1_norm_polynomial_l1_norm_height (block_polynomial b) ≤ 3 * d.factorial := by
  have hX : mv_polynomial_l1_norm_polynomial_l1_norm_height (X none : MvPolynomial (Option (Fin d × Bool)) ℤ) = 1 := by rw [X, mv_polynomial_l1_norm_monomial]; rfl
  have log_height_bound : ∀ j, mv_polynomial_l1_norm_polynomial_l1_norm_height (X none ^ (j * (b.normalize_coupling : ℕ)) * basic_triple_polynomial b.coord ((b.perm ^ j) b.start)) ≤ 2 := fun j =>
    (mv_polynomial_l1_norm_mul_le _ _).trans (by
      have := (max_coeff_pow_le_pow_polynomial_l1_norm_height (X none : MvPolynomial (Option (Fin d × Bool)) ℤ) (j * (b.normalize_coupling : ℕ)))
      rw [hX, one_pow] at this
      nlinarith [basic_triple_polynomial_l1_norm_bound b.coord ((b.perm ^ j) b.start)])
  have hsum : mv_polynomial_l1_norm_polynomial_l1_norm_height (∑ j ∈ Finset.range d.factorial,
      X none ^ (j * (b.normalize_coupling : ℕ)) * basic_triple_polynomial b.coord ((b.perm ^ j) b.start)) ≤ 2 * d.factorial :=
    (mv_polynomial_l1_norm_finset_sum_le _ _).trans ((Finset.sum_le_sum fun j _ => log_height_bound j).trans (by simp [mul_comm]))
  have hc : mv_polynomial_l1_norm_polynomial_l1_norm_height (if b.shift then (1 : MvPolynomial (Option (Fin d × Bool)) ℤ) else 0) ≤ 1 := by
    split_ifs <;> simp [max_coeff_one_polynomial_l1_norm_height, mv_polynomial_l1_norm_zero]
  have hpos := d.factorial_pos
  refine (mv_polynomial_l1_norm_add_le _ _).trans ?_
  omega

theorem three_n_le_two_pow_two_n (n : ℕ) : 3 * n ≤ 2 ^ (2 * n) := by
  have h : n + 1 ≤ 2 ^ n := Nat.lt_two_pow_self
  have h2 : (n + 1) * (n + 1) ≤ 2 ^ n * 2 ^ n := Nat.mul_le_mul h h
  rw [pow_mul', sq]
  nlinarith [h2, Nat.le_mul_self n]

theorem block_polynomial_2_adic_bound (b : branch_data d) : choice_admissibility 2 (four_times_factorial_cubed d) (block_polynomial b) := by
  have hpos := d.factorial_pos
  have h_poly_ineq : d.factorial ^ 2 ≤ 4 * d.factorial ^ 3 := by
    rw [pow_succ]; nlinarith [Nat.zero_le (d.factorial ^ 2)]
  refine ⟨(block_polynomial_total_degree_bound b).trans h_poly_ineq, (block_polynomial_l1_norm_bound b).trans
    ((three_n_le_two_pow_two_n _).trans (Nat.pow_le_pow_right (by norm_num) ?_))⟩
  unfold four_times_factorial_cubed
  nlinarith [Nat.pow_le_pow_left hpos 2, Nat.pow_le_pow_left hpos 3]

theorem block_polynomial_power_2_adic_bound (b : branch_data d) : choice_admissibility 2 (four_times_factorial_cubed d) (block_polynomial b ^ d.factorial) := by
  have hpos := d.factorial_pos
  refine ⟨(totalDegree_pow _ _).trans ?_, (max_coeff_pow_le_pow_polynomial_l1_norm_height _ _).trans ?_⟩
  · have h := Nat.mul_le_mul_left d.factorial (block_polynomial_total_degree_bound b)
    unfold four_times_factorial_cubed
    nlinarith [Nat.zero_le (d.factorial ^ 3)]
  · refine (Nat.pow_le_pow_left ((block_polynomial_l1_norm_bound b).trans (three_n_le_two_pow_two_n _)) _).trans ?_
    rw [← pow_mul]
    refine Nat.pow_le_pow_right (by norm_num) ?_
    unfold four_times_factorial_cubed
    nlinarith [Nat.pow_le_pow_left hpos 2, Nat.pow_le_pow_left hpos 3]

theorem choice_admissibility.monotone_increasing_algebraic_height_bounds_5 {σ : Type} {P : MvPolynomial σ ℤ} {m n : ℕ} (h : choice_admissibility 2 m P) (hmn : m ≤ n) :
    choice_admissibility 2 n P :=
  ⟨h.1.trans hmn, h.2.trans (Nat.pow_le_pow_right (by norm_num) hmn)⟩

end

theorem minimal_growth_implies_polynomial_conjugate_property : minimal_growth_property polynomial_conjugate_expression_property :=
  ⟨four_times_factorial_cubed, fun _ _ hG d b => ⟨block_polynomial b, block_polynomial b ^ d.factorial, (block_polynomial_2_adic_bound b).monotone_increasing_algebraic_height_bounds_5 (hG d),
    (block_polynomial_power_2_adic_bound b).monotone_increasing_algebraic_height_bounds_5 (hG d), fun K _ ζ x =>
      ⟨block_polynomial_eval_correctness ζ x b, by rw [map_pow, block_polynomial_eval_correctness]; rfl⟩⟩⟩

end bounded_height_framework.height_bound_implications.algebraic_height_bounds_4
