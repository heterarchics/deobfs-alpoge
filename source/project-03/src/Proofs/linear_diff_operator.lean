import Proofs.bivariate_univariate_hom
import Proofs.graded_polynomial_condition
import Proofs.monomial_degree_bound

noncomputable section
namespace bounded_height_framework.D
open NumberField Polynomial entropy_decomposition_determinant
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_2)

section Derivative
variable {R : Type} [CommRing R]

def partial_derivative_coeff_root_height_bounds_3 (i : Fin 2) (G : (MvPolynomial (Fin 2) R)[X]) : (MvPolynomial (Fin 2) R)[X] :=
  ∑ j ∈ G.support, monomial j (MvPolynomial.pderiv i (G.coeff j))

def linear_differential_operator (G : (MvPolynomial (Fin 2) R)[X]) (α β : R) (lam : MvPolynomial (Fin 2) R) :
    (MvPolynomial (Fin 2) R)[X] :=
  C (MvPolynomial.C α) * partial_derivative_coeff_root_height_bounds_3 0 G + C (MvPolynomial.C β) * partial_derivative_coeff_root_height_bounds_3 1 G + C lam * derivative G

theorem linear_diff_op_eq_abstract {K : Type} [Field K] (G : (analytic_growth_bounds K)[X]) (α β : K) (lam : analytic_growth_bounds K) : linear_differential_operator G α β lam = weighted_derivative_combination G α β lam :=
  rfl

theorem partial_deriv_coeff_coeff (i : Fin 2) (G : (MvPolynomial (Fin 2) R)[X]) (j : ℕ) :
    (partial_derivative_coeff_root_height_bounds_3 i G).coeff j = MvPolynomial.pderiv i (G.coeff j) := by
  rw [partial_derivative_coeff_root_height_bounds_3, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [Polynomial.notMem_support_iff.1 h, map_zero]

theorem linear_diff_op_coeff_formula (G : (MvPolynomial (Fin 2) R)[X]) (α β : R) (lam : MvPolynomial (Fin 2) R) (j : ℕ) :
    (linear_differential_operator G α β lam).coeff j = MvPolynomial.C α * MvPolynomial.pderiv 0 (G.coeff j) +
      MvPolynomial.C β * MvPolynomial.pderiv 1 (G.coeff j) + lam * (G.coeff (j + 1) * ((j : MvPolynomial (Fin 2) R) + 1)) := by
  simp only [linear_differential_operator, Polynomial.coeff_add, Polynomial.coeff_C_mul, partial_deriv_coeff_coeff, Polynomial.coeff_derivative]

theorem linear_diff_op_commutes_with_map {S : Type} [CommRing S] (f : R →+* S) (G : (MvPolynomial (Fin 2) R)[X]) (α β : R)
    (lam : MvPolynomial (Fin 2) R) :
    (linear_differential_operator G α β lam).map (MvPolynomial.map f) =
      linear_differential_operator (G.map (MvPolynomial.map f)) (f α) (f β) (MvPolynomial.map f lam) := by
  ext1 j
  simp only [Polynomial.coeff_map, linear_diff_op_coeff_formula, map_add, map_mul, MvPolynomial.map_C, MvPolynomial.pderiv_map,
    map_natCast, map_one]

private theorem derivative_coeff_homogeneous {a N : ℕ} {G : (MvPolynomial (Fin 2) R)[X]} (hG : monic_homogeneous_degree_structure a N G) (i : ℕ) :
    ((derivative G).coeff i).IsHomogeneous (a * (N - 1) - a * i) := by
  rw [Polynomial.coeff_derivative]
  by_cases hi : i + 1 ≤ N
  · have hc : ((i : MvPolynomial (Fin 2) R) + 1) = MvPolynomial.C ((i : R) + 1) := by simp
    rw [hc]
    have := (hG.hom (i + 1) hi).mul (MvPolynomial.isHomogeneous_C (Fin 2) ((i : R) + 1))
    rw [add_zero, show N - (i + 1) = N - 1 - i by omega, Nat.mul_sub] at this
    exact this
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; omega), zero_mul]
    exact MvPolynomial.isHomogeneous_zero _ _ _

private theorem derivative_coeff_vanishes_high {a N : ℕ} {G : (MvPolynomial (Fin 2) R)[X]} (hG : monic_homogeneous_degree_structure a N G) {i : ℕ}
    (hi : N ≤ i) : (derivative G).coeff i = 0 := by
  rw [Polynomial.coeff_derivative, Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; omega), zero_mul]

theorem linear_diff_op_coeff_vanishes_above_degree {a N : ℕ} {G : (MvPolynomial (Fin 2) R)[X]} (hG : monic_homogeneous_degree_structure a N G) {α β : R}
    {lam : MvPolynomial (Fin 2) R} {i : ℕ} (hi : N ≤ i) : (linear_differential_operator G α β lam).coeff i = 0 := by
  have hc0 : G.coeff (i + 1) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; omega)
  have hp : ∀ k : Fin 2, MvPolynomial.pderiv k (G.coeff i) = 0 := by
    intro k
    rcases eq_or_lt_of_le hi with h | h
    · rw [← h, ← hG.deg, hG.monic.coeff_natDegree]
      exact Derivation.map_one_eq_zero _
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; exact h), map_zero]
  rw [linear_diff_op_coeff_formula, hp 0, hp 1, hc0]
  simp

private theorem homogeneous_degree_rewrite_root_height_bounds_3 {φ : MvPolynomial (Fin 2) R} {m n : ℕ} (h : φ.IsHomogeneous m) (e : m = n) :
    φ.IsHomogeneous n :=
  e ▸ h

theorem linear_diff_op_coeff_homogeneous {a N : ℕ} {G : (MvPolynomial (Fin 2) R)[X]} (hG : monic_homogeneous_degree_structure a N G) (ha : 1 ≤ a)
    {lam : MvPolynomial (Fin 2) R} (is_homogeneous_3 : lam.IsHomogeneous (a - 1)) (α β : R) (i : ℕ) :
    ((linear_differential_operator G α β lam).coeff i).IsHomogeneous (a * N - 1 - a * i) := by
  rw [linear_diff_op_coeff_formula]
  by_cases hi : i < N
  · obtain ⟨q, rfl⟩ : ∃ q, N = i + 1 + q := ⟨N - i - 1, by omega⟩
    have e1 : a * (i + 1 + q - i) = a * i + a + a * q - a * i := by
      rw [show i + 1 + q - i = q + 1 by omega]
      ring_nf
      omega
    have e2 : a * (i + 1 + q) = a * i + a + a * q := by ring
    have eval_rename_sum_inr_eq_aeval_map : a * (i + 1 + q - (i + 1)) = a * q := by rw [show i + 1 + q - (i + 1) = q by omega]
    have coeff_zero_ne := hG.hom i (by omega)
    have wronskian_valuation_bounds_2 := hG.hom (i + 1) (by omega)
    rw [eval_rename_sum_inr_eq_aeval_map] at wronskian_valuation_bounds_2
    rw [e1] at coeff_zero_ne
    have hc : ((i : MvPolynomial (Fin 2) R) + 1) = MvPolynomial.C ((i : R) + 1) := by simp
    rw [hc, e2]
    generalize a * i = x at *
    generalize a * q = y at *
    have t1 := homogeneous_degree_rewrite_root_height_bounds_3 ((MvPolynomial.isHomogeneous_C _ α).mul (coeff_zero_ne.pderiv (i := 0)))
      (show 0 + (x + a + y - x - 1) = x + a + y - 1 - x by omega)
    have t2 := homogeneous_degree_rewrite_root_height_bounds_3 ((MvPolynomial.isHomogeneous_C _ β).mul (coeff_zero_ne.pderiv (i := 1)))
      (show 0 + (x + a + y - x - 1) = x + a + y - 1 - x by omega)
    have bound_on_bind_one_pow_lie_lattice_entry_bounds := homogeneous_degree_rewrite_root_height_bounds_3 (is_homogeneous_3.mul (wronskian_valuation_bounds_2.mul (MvPolynomial.isHomogeneous_C _ ((i : R) + 1))))
      (show a - 1 + (y + 0) = x + a + y - 1 - x by omega)
    exact (t1.add t2).add bound_on_bind_one_pow_lie_lattice_entry_bounds
  · rw [← linear_diff_op_coeff_formula, linear_diff_op_coeff_vanishes_above_degree hG (not_lt.1 hi)]
    exact MvPolynomial.isHomogeneous_zero _ _ _

theorem field_condition_implies_grading {K : Type} [Field K] {a N : ℕ} {G : (analytic_growth_bounds K)[X]} (hG : monic_homogeneous_degree_condition a N G) : monic_homogeneous_degree_structure a N G :=
  ⟨hG.monic, hG.deg, hG.hom⟩

theorem derivative_is_homogeneous {K : Type} [Field K] {a N : ℕ} {G : (analytic_growth_bounds K)[X]} (hG : monic_homogeneous_degree_condition a N G) :
    (project_x G (derivative G)).IsHomogeneous (N * (a * (N - 1))) :=
  resultant_is_homogeneous_root_height_bounds_3 hG (derivative_coeff_homogeneous (field_condition_implies_grading hG))
    (fun i hi => derivative_coeff_vanishes_high (field_condition_implies_grading hG) (by have := Nat.lt_of_mul_lt_mul_left hi; omega))

theorem derivative_of_transformed_is_homogeneous {K : Type} [Field K] {a N : ℕ} {G : (analytic_growth_bounds K)[X]} (hG : monic_homogeneous_degree_condition a N G) (ha : 1 ≤ a)
    {lam : analytic_growth_bounds K} (is_homogeneous_3 : lam.IsHomogeneous (a - 1)) (α β : K) :
    (project_x G (weighted_derivative_combination G α β lam)).IsHomogeneous (N * (a * N - 1)) := by
  rw [← linear_diff_op_eq_abstract]
  refine resultant_is_homogeneous_root_height_bounds_3 hG (linear_diff_op_coeff_homogeneous (field_condition_implies_grading hG) ha is_homogeneous_3 α β) (fun i hi => ?_)
  refine linear_diff_op_coeff_vanishes_above_degree (field_condition_implies_grading hG) ?_
  by_contra h
  have h1 := Nat.mul_le_mul_left a (show i + 1 ≤ N by omega)
  rw [Nat.mul_add, mul_one] at h1
  generalize a * i = x at *
  generalize a * N = y at *
  omega

end Derivative

section approximation_condition_weighted_triple_approximation
variable {F : Type} [Field F] [NumberField F]

private theorem house_zero_eq_zero_root_height_bounds_3 : house (0 : F) = 0 := by simp [house]

private theorem house_sum_le_sum {ι : Type} (s : Finset ι) (f : ι → F) : house (∑ i ∈ s, f i) ≤ ∑ i ∈ s, house (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [house_zero_eq_zero_root_height_bounds_3]
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    exact (house_add_le _ _).trans (add_le_add_right ih _)

private theorem house_coe_le_nat (n : ℕ) : house (n : F) ≤ n := by
  refine (pi_norm_le_iff_of_nonneg (Nat.cast_nonneg n)).2 fun φ => ?_
  have : (canonicalEmbedding F (n : F)) φ = (n : ℂ) := by simp
  rw [this, Complex.norm_natCast]

private theorem log_bound_implies_house_exp {x : F} {b : ℝ} (h : Real.log (max 1 (house x)) ≤ b) : house x ≤ Real.exp b := by
  calc house x ≤ max 1 (house x) := le_max_right _ _
    _ = Real.exp (Real.log (max 1 (house x))) := (Real.exp_log (by positivity)).symm
    _ ≤ Real.exp b := Real.exp_le_exp.2 h

theorem house_mul_log_bound (x y : F) :
    Real.log (max 1 (house (x * y))) ≤ Real.log (max 1 (house x)) + Real.log (max 1 (house y)) := by
  rw [← Real.log_mul (by positivity) (by positivity)]
  refine Real.log_le_log (by positivity) (max_le ?_ ?_)
  · exact one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _)
  · exact (house_mul_le x y).trans (mul_le_mul (le_max_right _ _) (le_max_right _ _) (house_nonneg _) (by positivity))

theorem house_sum_log_bound {ι : Type} (s : Finset ι) (f : ι → F) {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ i ∈ s, Real.log (max 1 (house (f i))) ≤ b) :
    Real.log (max 1 (house (∑ i ∈ s, f i))) ≤ b + s.card := by
  have h1 : house (∑ i ∈ s, f i) ≤ s.card * Real.exp b := by
    refine (house_sum_le_sum s f).trans ?_
    calc ∑ i ∈ s, house (f i) ≤ ∑ _i ∈ s, Real.exp b := Finset.sum_le_sum fun i hi => log_bound_implies_house_exp (h i hi)
      _ = s.card * Real.exp b := by rw [Finset.sum_const, nsmul_eq_mul]
  have h2 : max 1 (house (∑ i ∈ s, f i)) ≤ (s.card + 1) * Real.exp b := by
    have := Real.one_le_exp hb
    refine max_le ?_ ?_ <;> nlinarith [Real.exp_pos b]
  calc Real.log (max 1 (house (∑ i ∈ s, f i))) ≤ Real.log ((s.card + 1) * Real.exp b) :=
        Real.log_le_log (by positivity) h2
    _ = Real.log (s.card + 1) + b := by rw [Real.log_mul (by positivity) (Real.exp_pos b).ne', Real.log_exp]
    _ ≤ b + s.card := by
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < s.card + 1 by positivity)
        linarith

theorem house_add_log_bound {x y : F} {b : ℝ} (hb : 0 ≤ b) (hx : Real.log (max 1 (house x)) ≤ b)
    (hy : Real.log (max 1 (house y)) ≤ b) : Real.log (max 1 (house (x + y))) ≤ b + 2 := by
  have := house_sum_log_bound (Finset.univ : Finset (Fin 2)) ![x, y] hb (fun i _ => by fin_cases i <;> simpa)
  simpa [Fin.sum_univ_two] using this

theorem house_nat_log_bound (n : ℕ) : Real.log (max 1 (house (n : F))) ≤ n := by
  have h := house_coe_le_nat (F := F) n
  calc Real.log (max 1 (house (n : F))) ≤ Real.log (max 1 (n : ℝ)) :=
        Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) (max_le_max le_rfl h)
    _ ≤ max 1 (n : ℝ) - 1 := Real.log_le_sub_one_of_pos (lt_of_lt_of_le one_pos (le_max_left _ _))
    _ ≤ n := by rcases le_total (1 : ℝ) n with h' | h' <;> simp [h']

private theorem multivariate_polynomial_support_card_bound {R : Type} [CommRing R] {P : MvPolynomial (Fin 2) R} {n : ℕ} (hP : P.IsHomogeneous n) :
    P.support.card ≤ n + 1 := by
  have hsub : P.support ⊆ (Finset.range (n + 1)).image (fun j => Finsupp.single 0 (n - j) + Finsupp.single 1 j) := by
    intro m hm
    have h := homogeneous_degree_sum_root_height_bounds_3 hP hm
    rw [Finset.mem_image]
    refine ⟨m 1, Finset.mem_range.2 (by omega), ?_⟩
    ext i
    fin_cases i <;> simp <;> omega
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))

theorem support_degree_bound_fin2 {R : Type} [CommRing R] {a N : ℕ} {G : (MvPolynomial (Fin 2) R)[X]}
    (hG : monic_homogeneous_degree_structure a N G) (i : ℕ) {m : Fin 2 →₀ ℕ} (hm : m ∈ (G.coeff i).support) : m 0 + m 1 ≤ a * N := by
  by_cases hi : i ≤ N
  · rw [homogeneous_degree_sum_root_height_bounds_3 (hG.hom i hi) hm]
    exact Nat.mul_le_mul_left a (Nat.sub_le N i)
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; omega)] at hm
    simp at hm

theorem derivative_coeff_house_log_bound {a N : ℕ} {index_type_b_index_type_construction : (MvPolynomial (Fin 2) (𝓞 F))[X]} (hG : monic_homogeneous_degree_structure a N index_type_b_index_type_construction) {Λ : ℝ}
    (hΛ : 0 ≤ Λ) (power_series_homogenized_eval : ∀ i m, Real.log (max 1 (house (((index_type_b_index_type_construction.coeff i).coeff m : 𝓞 F) : F))) ≤ Λ) (i : ℕ)
    (m : Fin 2 →₀ ℕ) :
    Real.log (max 1 (house ((((derivative index_type_b_index_type_construction).coeff i).coeff m : 𝓞 F) : F))) ≤ Λ + N := by
  have hc : ((i : MvPolynomial (Fin 2) (𝓞 F)) + 1) = MvPolynomial.C ((i : 𝓞 F) + 1) := by simp
  rw [Polynomial.coeff_derivative, hc, mul_comm, MvPolynomial.coeff_C_mul]
  by_cases hi : i + 1 ≤ N
  · have h1 := house_mul_log_bound ((i : F) + 1) (((index_type_b_index_type_construction.coeff (i + 1)).coeff m : 𝓞 F) : F)
    have h3 : Real.log (max 1 (house ((i : F) + 1))) ≤ N := by
      have := house_nat_log_bound (F := F) (i + 1)
      push_cast at this
      exact this.trans (by exact_mod_cast hi)
    push_cast
    linarith [power_series_homogenized_eval (i + 1) m]
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; omega)]
    have h0 : Real.log (max 1 (house ((0 : 𝓞 F) : F))) = 0 := by simp [house_zero_eq_zero_root_height_bounds_3]
    simp only [MvPolynomial.coeff_zero, Finsupp.coe_zero, Pi.zero_apply, mul_zero]
    rw [h0]
    positivity

theorem house_integral_zero_log : Real.log (max 1 (house ((0 : 𝓞 F) : F))) = 0 := by simp [house_zero_eq_zero_root_height_bounds_3]

theorem house_integral_mul_log (x y : 𝓞 F) : Real.log (max 1 (house ((x * y : 𝓞 F) : F))) ≤
    Real.log (max 1 (house ((x : 𝓞 F) : F))) + Real.log (max 1 (house ((y : 𝓞 F) : F))) := by
  have h : ((x * y : 𝓞 F) : F) = (x : F) * (y : F) := map_mul (algebraMap (𝓞 F) F) x y
  rw [h]
  exact house_mul_log_bound _ _

theorem house_integral_add_log {x y : 𝓞 F} {b : ℝ} (hb : 0 ≤ b) (hx : Real.log (max 1 (house ((x : 𝓞 F) : F))) ≤ b)
    (hy : Real.log (max 1 (house ((y : 𝓞 F) : F))) ≤ b) : Real.log (max 1 (house ((x + y : 𝓞 F) : F))) ≤ b + 2 := by
  have h : ((x + y : 𝓞 F) : F) = (x : F) + (y : F) := map_add (algebraMap (𝓞 F) F) x y
  rw [h]
  exact house_add_log_bound hb hx hy

theorem log_house_sum_bound {ι : Type} (s : Finset ι) (f : ι → 𝓞 F) {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ i ∈ s, Real.log (max 1 (house ((f i : 𝓞 F) : F))) ≤ b) :
    Real.log (max 1 (house ((∑ i ∈ s, f i : 𝓞 F) : F))) ≤ b + s.card := by
  have h' : ((∑ i ∈ s, f i : 𝓞 F) : F) = ∑ i ∈ s, ((f i : 𝓞 F) : F) := map_sum (algebraMap (𝓞 F) F) f s
  rw [h']
  exact house_sum_log_bound s _ hb h

theorem log_house_nat_plus_one_bound (n : ℕ) : Real.log (max 1 (house (((n : 𝓞 F) + 1 : 𝓞 F) : F))) ≤ n + 1 := by
  have h : (((n : 𝓞 F) + 1 : 𝓞 F) : F) = ((n + 1 : ℕ) : F) := by
    rw [← Nat.cast_succ]
    exact map_natCast (algebraMap (𝓞 F) F) (n + 1)
  rw [h]
  exact_mod_cast house_nat_log_bound (F := F) (n + 1)

theorem log_house_coefficient_bound {a N : ℕ} {index_type_b_index_type_construction : (MvPolynomial (Fin 2) (𝓞 F))[X]} (hG : monic_homogeneous_degree_structure a N index_type_b_index_type_construction) (ha : 1 ≤ a)
    {α β : 𝓞 F} {lam : MvPolynomial (Fin 2) (𝓞 F)} (is_homogeneous_3 : lam.IsHomogeneous (a - 1)) {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (power_series_homogenized_eval : ∀ i m, Real.log (max 1 (house (((index_type_b_index_type_construction.coeff i).coeff m : 𝓞 F) : F))) ≤ Λ)
    (hα : Real.log (max 1 (house ((α : 𝓞 F) : F))) ≤ Λ) (hβ : Real.log (max 1 (house ((β : 𝓞 F) : F))) ≤ Λ)
    (hl : ∀ m, Real.log (max 1 (house ((lam.coeff m : 𝓞 F) : F))) ≤ Λ) (i : ℕ) (m : Fin 2 →₀ ℕ) :
    Real.log (max 1 (house ((((linear_differential_operator index_type_b_index_type_construction α β lam).coeff i).coeff m : 𝓞 F) : F))) ≤
      2 * Λ + (a * N + N + a + 4 : ℕ) := by
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have ha' : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  set b : ℝ := 2 * Λ + ((a : ℝ) * N + N + a) with hb
  have corollary_Q : 0 ≤ b := by positivity
  have haN : 0 ≤ (a : ℝ) * N := by positivity
  have hT : ∀ (k : Fin 2) (γ : 𝓞 F), Real.log (max 1 (house ((γ : 𝓞 F) : F))) ≤ Λ →
      Real.log (max 1 (house (((MvPolynomial.C γ * MvPolynomial.pderiv k (index_type_b_index_type_construction.coeff i)).coeff m : 𝓞 F) : F))) ≤ b := by
    intro k γ hγ
    rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_pderiv]
    by_cases hc : (index_type_b_index_type_construction.coeff i).coeff (m + Finsupp.single k 1) = 0
    · rw [hc, zero_mul, mul_zero, house_integral_zero_log]
      exact corollary_Q
    · have hmem : m + Finsupp.single k 1 ∈ (index_type_b_index_type_construction.coeff i).support := MvPolynomial.mem_support_iff.2 hc
      have total_coeff_degree := support_degree_bound_fin2 hG i hmem
      have main_conjunction_third_group_holds : m k + 1 ≤ a * N := by
        fin_cases k <;> simp at total_coeff_degree ⊢ <;> omega
      have h1 := house_integral_mul_log γ ((index_type_b_index_type_construction.coeff i).coeff (m + Finsupp.single k 1) * ((m k : 𝓞 F) + 1))
      have h2 := house_integral_mul_log ((index_type_b_index_type_construction.coeff i).coeff (m + Finsupp.single k 1)) ((m k : 𝓞 F) + 1)
      have h3 := log_house_nat_plus_one_bound (F := F) (m k)
      have h4 : ((m k : ℕ) : ℝ) + 1 ≤ (a : ℝ) * N := by exact_mod_cast main_conjunction_third_group_holds
      linarith [power_series_homogenized_eval i (m + Finsupp.single k 1)]
  have hL : Real.log (max 1 (house (((lam * (index_type_b_index_type_construction.coeff (i + 1) * ((i : MvPolynomial (Fin 2) (𝓞 F)) + 1))).coeff m :
      𝓞 F) : F))) ≤ b + 2 := by
    have hc : ((i : MvPolynomial (Fin 2) (𝓞 F)) + 1) = MvPolynomial.C ((i : 𝓞 F) + 1) := by simp
    rw [hc]
    conv_lhs => rw [← MvPolynomial.support_sum_monomial_coeff lam, Finset.sum_mul, MvPolynomial.coeff_sum]
    have hcard : (lam.support.card : ℝ) ≤ a := by
      have := multivariate_polynomial_support_card_bound is_homogeneous_3
      exact_mod_cast (show lam.support.card ≤ a by omega)
    have hs := log_house_sum_bound lam.support
      (fun v => (MvPolynomial.monomial v (lam.coeff v) * (index_type_b_index_type_construction.coeff (i + 1) * MvPolynomial.C ((i : 𝓞 F) + 1))).coeff m)
      (b := 2 * Λ + N) (by positivity) (fun v _ => ?_)
    · linarith
    rw [MvPolynomial.coeff_monomial_mul']
    split_ifs with boolean_component_weight
    · rw [mul_comm (index_type_b_index_type_construction.coeff (i + 1)), MvPolynomial.coeff_C_mul]
      by_cases hi : i + 1 ≤ N
      · have h1 := house_integral_mul_log (lam.coeff v) (((i : 𝓞 F) + 1) * (index_type_b_index_type_construction.coeff (i + 1)).coeff (m - v))
        have h2 := house_integral_mul_log ((i : 𝓞 F) + 1) ((index_type_b_index_type_construction.coeff (i + 1)).coeff (m - v))
        have h3 := log_house_nat_plus_one_bound (F := F) i
        have h4 : (i : ℝ) + 1 ≤ N := by exact_mod_cast hi
        linarith [hl v, power_series_homogenized_eval (i + 1) (m - v)]
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; omega)]
        simp only [MvPolynomial.coeff_zero, Finsupp.coe_zero, Pi.zero_apply, mul_zero]
        rw [house_integral_zero_log]
        positivity
    · rw [house_integral_zero_log]
      positivity
  rw [linear_diff_op_coeff_formula, MvPolynomial.coeff_add, MvPolynomial.coeff_add]
  have h12 := house_integral_add_log corollary_Q (hT 0 α hα) (hT 1 β hβ)
  have h_integral_add_log := house_integral_add_log (by positivity) h12 hL
  have hcast : ((a * N + N + a + 4 : ℕ) : ℝ) = (a : ℝ) * N + N + a + 4 := by push_cast; ring
  rw [hcast]
  linarith

end approximation_condition_weighted_triple_approximation

section Main

private theorem homogeneous_under_injective_map {R S : Type} [CommRing R] [CommRing S] {f : R →+* S}
    (hf : Function.Injective f) {φ : MvPolynomial (Fin 2) R} {n : ℕ} (h : (MvPolynomial.map f φ).IsHomogeneous n) :
    φ.IsHomogeneous n := fun d hd => h (by rwa [MvPolynomial.coeff_map, ne_eq, map_eq_zero_iff f hf])

private theorem witt_map_commutes_with_polynomial_map {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
    (σ : 𝓞 F →+* WittVector p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (G : (MvPolynomial (Fin 2) (𝓞 F))[X]) :
    reduce_mod_p_witt σ G = G.map (MvPolynomial.map (witt_vector_constant_coeff.comp σ)) := by
  rw [reduce_mod_p_witt, Polynomial.map_map]
  congr 1
  ext <;> simp

def degree_count_formula (a N : ℕ) : ℕ := N * (a * N - 1) + N * (a * (N - 1))

def composite_degree_bound_root_height_bounds_3 (cr : ℕ → ℕ → ℕ → ℕ) (a N d : ℕ) : ℕ :=
  d * (2 * degree_count_formula a N + 2) * (cr a N d * (a * N + N + a + 6) + 2 * degree_count_formula a N + 3)

theorem main_growth_bound_root_height_bounds_3 {cr : ℕ → ℕ → ℕ → ℕ} (hrk : rank_preservation_statement) (is_unit_preserved_under_ring_map : resultant_map_commutes_statement) (log_height_upper_bound_height_bounds_and_monotonicity : resultant_height_bound_statement cr) :
    p_adic_gcd_degree_bound_statement (composite_degree_bound_root_height_bounds_3 cr) := by
  intro a N d F _ _ hd index_type_b_index_type_construction α₁ β₁ h_aux_5 Λ hΛ h_ring h_nonvanishing_3 height_zero_one_bound power_series_homogenized_eval nonvanishing_persists_2 h_conjugation_transfer nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat
  classical
  have h_injective_8 : Function.Injective (algebraMap (𝓞 F) F) := IsFractionRing.injective (𝓞 F) F
  obtain ⟨e, he⟩ : ∃ e, N * (a * N - 1) = e := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, N * (a * (N - 1)) = D := ⟨_, rfl⟩
  have hS : degree_count_formula a N = e + D := by rw [degree_count_formula, he, hD]
  have h_resultant_map : ∀ (K : Type) [Field K] (f : 𝓞 F →+* K), MvPolynomial.map f (resultant_norm_root_height_bounds_3 index_type_b_index_type_construction (derivative index_type_b_index_type_construction)) =
      project_x (index_type_b_index_type_construction.map (MvPolynomial.map f)) (derivative (index_type_b_index_type_construction.map (MvPolynomial.map f))) := by
    intro K _ f
    rw [is_unit_preserved_under_ring_map (𝓞 F) K f index_type_b_index_type_construction (derivative index_type_b_index_type_construction) h_ring.monic, Polynomial.derivative_map]
    rfl
  have h_map_resultant : ∀ (K : Type) [Field K] (f : 𝓞 F →+* K), MvPolynomial.map f (resultant_norm_root_height_bounds_3 index_type_b_index_type_construction (linear_differential_operator index_type_b_index_type_construction α₁ β₁ h_aux_5)) =
      project_x (index_type_b_index_type_construction.map (MvPolynomial.map f)) (weighted_derivative_combination (index_type_b_index_type_construction.map (MvPolynomial.map f)) (f α₁) (f β₁) (MvPolynomial.map f h_aux_5)) := by
    intro K _ f
    rw [is_unit_preserved_under_ring_map (𝓞 F) K f index_type_b_index_type_construction _ h_ring.monic, linear_diff_op_commutes_with_map]
    rfl
  have h_alg_map_apply := h_resultant_map F (algebraMap (𝓞 F) F)
  have h_indep_pair_9 := h_map_resultant F (algebraMap (𝓞 F) F)
  have h_derivative_hom := derivative_is_homogeneous h_nonvanishing_3.form
  have h_derivative_homogeneous := derivative_of_transformed_is_homogeneous h_nonvanishing_3.form h_nonvanishing_3.a1 h_nonvanishing_3.is_homogeneous_3 (α₁ : F) (β₁ : F)
  rw [hD] at h_derivative_hom
  rw [he] at h_derivative_homogeneous
  have h_homogeneous_3 : (resultant_norm_root_height_bounds_3 index_type_b_index_type_construction (derivative index_type_b_index_type_construction)).IsHomogeneous D := homogeneous_under_injective_map h_injective_8 (by rw [h_alg_map_apply]; exact h_derivative_hom)
  have h_homogeneous_5 : (resultant_norm_root_height_bounds_3 index_type_b_index_type_construction (linear_differential_operator index_type_b_index_type_construction α₁ β₁ h_aux_5)).IsHomogeneous e :=
    homogeneous_under_injective_map h_injective_8 (by rw [h_indep_pair_9]; exact h_derivative_homogeneous)
  have h_is_homogeneous : h_aux_5.IsHomogeneous (a - 1) := homogeneous_under_injective_map h_injective_8 h_nonvanishing_3.is_homogeneous_3
  have valuation_bound_submodule_2 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hB0 : (0 : ℝ) ≤ ((a * N + N + a + 4 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hBN : (N : ℝ) ≤ ((a * N + N + a + 4 : ℕ) : ℝ) := by exact_mod_cast (show N ≤ a * N + N + a + 4 by omega)
  set L : ℝ := 2 * Λ + ((a * N + N + a + 4 : ℕ) : ℝ) with hL
  have l_pos : 0 ≤ L := by positivity
  have h_house_log_bound : ∀ i m, Real.log (max 1 (house (((index_type_b_index_type_construction.coeff i).coeff m : 𝓞 F) : F))) ≤ L := fun i m => by
    have := power_series_homogenized_eval i m
    linarith
  have log_height_upper_bound := log_height_upper_bound_height_bounds_and_monotonicity a N d F hd index_type_b_index_type_construction (derivative index_type_b_index_type_construction) L l_pos h_ring
    ((Polynomial.natDegree_derivative_le index_type_b_index_type_construction).trans (by rw [h_ring.deg]; omega))
    (fun i => (derivative_coeff_homogeneous h_ring i).totalDegree_le.trans
      ((Nat.sub_le _ _).trans (Nat.mul_le_mul_left a (Nat.sub_le N 1))))
    h_house_log_bound (fun i m => by have := derivative_coeff_house_log_bound h_ring hΛ power_series_homogenized_eval i m; linarith)
  have h_log_height_bound_13 := log_height_upper_bound_height_bounds_and_monotonicity a N d F hd index_type_b_index_type_construction (linear_differential_operator index_type_b_index_type_construction α₁ β₁ h_aux_5) L l_pos h_ring
    (Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun i hi => linear_diff_op_coeff_vanishes_above_degree h_ring hi.le)
    (fun i => (linear_diff_op_coeff_homogeneous h_ring h_nonvanishing_3.a1 h_is_homogeneous α₁ β₁ i).totalDegree_le.trans
      ((Nat.sub_le _ _).trans (Nat.sub_le _ _)))
    h_house_log_bound (fun i m => by have := log_house_coefficient_bound h_ring h_nonvanishing_3.a1 h_is_homogeneous hΛ power_series_homogenized_eval nonvanishing_persists_2 h_conjugation_transfer nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat i m; linarith)
  set l : ℝ := (cr a N d : ℝ) * (1 + L) with hl
  have h_last_bound : 0 ≤ l := by positivity
  have hentry : ∀ P : MvPolynomial (Fin 2) (𝓞 F), ∀ n, P.IsHomogeneous n →
      (∀ m, Real.log (max 1 (house ((P.coeff m : 𝓞 F) : F))) ≤ l) →
      ∀ k, Real.log (max 1 (house (((bivariate_to_univariate_hom P).coeff k : 𝓞 F) : F))) ≤ l := by
    intro P n hP hb k
    obtain ⟨m, hm⟩ := coeff_exists_monomial_homogeneous hP k
    rw [hm]
    exact hb m
  set A := sylvester_matrix_root_height_bounds_3 e D (bivariate_to_univariate_hom (resultant_norm_root_height_bounds_3 index_type_b_index_type_construction (derivative index_type_b_index_type_construction))) (bivariate_to_univariate_hom (resultant_norm_root_height_bounds_3 index_type_b_index_type_construction (linear_differential_operator index_type_b_index_type_construction α₁ β₁ h_aux_5)))
    with hA
  have prod_in_weight_submodule : ∀ i j, Real.log (max 1 (house ((A i j : 𝓞 F) : F))) ≤ l := by
    intro i j
    induction j using Fin.addCases with
    | left j =>
      simp only [hA, sylvester_matrix_root_height_bounds_3, Matrix.of_apply, shifted_monomial_family, Fin.addCases_left]
      rw [Polynomial.coeff_X_pow_mul']
      split_ifs
      · exact hentry _ _ h_homogeneous_3 log_height_upper_bound _
      · rw [house_integral_zero_log]
        exact h_last_bound
    | right j =>
      simp only [hA, sylvester_matrix_root_height_bounds_3, Matrix.of_apply, shifted_monomial_family, Fin.addCases_right]
      rw [Polynomial.coeff_X_pow_mul']
      split_ifs
      · exact hentry _ _ h_homogeneous_5 h_log_height_bound_13 _
      · rw [house_integral_zero_log]
        exact h_last_bound
  obtain ⟨E₁, h_approx_condition, extension_membership, h_e_witness⟩ := hrk d F hd (e + D) (e + D) A l h_last_bound prod_in_weight_submodule
  set A₀ : Matrix (Fin 1) (Fin 1) (𝓞 F) := Matrix.of fun _ _ => (bivariate_to_univariate_hom (resultant_norm_root_height_bounds_3 index_type_b_index_type_construction (derivative index_type_b_index_type_construction))).coeff D
    with hA₀
  obtain ⟨E₂, h_prob_indep_bound, h_embed_cond, w_eisenstein_result⟩ := hrk d F hd 1 1 A₀ l h_last_bound (fun _ _ => hentry _ _ h_homogeneous_3 log_height_upper_bound D)
  refine ⟨E₁ * E₂, mul_ne_zero h_approx_condition h_prob_indep_bound, ?_, ?_⟩
  ·
    have hw : (1 : ℝ) ≤ 1 + Λ := by linarith
    have moller_character_formula : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    have omega1_relation : (0 : ℝ) ≤ ((e + D : ℕ) : ℝ) := Nat.cast_nonneg _
    have h_cast_nonneg_3 : (0 : ℝ) ≤ (cr a N d : ℝ) := Nat.cast_nonneg _
    set C : ℝ := (cr a N d : ℝ) * (((a * N + N + a + 4 : ℕ) : ℝ) + 2) with hC
    have valuation_compat_3 : 0 ≤ C := by positivity
    have h_kernel_2 : l ≤ C * (1 + Λ) := by
      have h1 : (1 : ℝ) + L ≤ (((a * N + N + a + 4 : ℕ) : ℝ) + 2) * (1 + Λ) := by
        rw [hL]
        nlinarith
      calc l = (cr a N d : ℝ) * (1 + L) := rfl
        _ ≤ (cr a N d : ℝ) * ((((a * N + N + a + 4 : ℕ) : ℝ) + 2) * (1 + Λ)) :=
          mul_le_mul_of_nonneg_left h1 h_cast_nonneg_3
        _ = C * (1 + Λ) := by rw [hC]; ring
    have h_log_nonneg_12 : Real.log (((e + D : ℕ) : ℝ) + ((e + D : ℕ) : ℝ) + 1) ≤ (2 * ((e + D : ℕ) : ℝ) + 3) * (1 + Λ) := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < ((e + D : ℕ) : ℝ) + ((e + D : ℕ) : ℝ) + 1 by positivity)
      nlinarith
    have h_log_two_nonneg : Real.log (((1 : ℕ) : ℝ) + ((1 : ℕ) : ℝ) + 1) ≤ (2 * ((e + D : ℕ) : ℝ) + 3) * (1 + Λ) := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < ((1 : ℕ) : ℝ) + ((1 : ℕ) : ℝ) + 1 by positivity)
      push_cast at this ⊢
      nlinarith
    have h1 : negation_vector E₁ ≤ (d : ℝ) * (((e + D : ℕ) : ℝ) + ((e + D : ℕ) : ℝ)) *
        ((C + (2 * ((e + D : ℕ) : ℝ) + 3)) * (1 + Λ)) :=
      extension_membership.trans (mul_le_mul_of_nonneg_left (by nlinarith) (by positivity))
    have h2 : negation_vector E₂ ≤ (d : ℝ) * (((1 : ℕ) : ℝ) + ((1 : ℕ) : ℝ)) * ((C + (2 * ((e + D : ℕ) : ℝ) + 3)) * (1 + Λ)) :=
      h_embed_cond.trans (mul_le_mul_of_nonneg_left (by nlinarith) (by positivity))
    have hG : ((composite_degree_bound_root_height_bounds_3 cr a N d : ℕ) : ℝ) = (d : ℝ) * (2 * ((e + D : ℕ) : ℝ) + 2) *
        ((cr a N d : ℝ) * (((a * N + N + a + 4 : ℕ) : ℝ) + 2) + 2 * ((e + D : ℕ) : ℝ) + 3) := by
      simp only [composite_degree_bound_root_height_bounds_3, hS]
      push_cast
      ring
    calc negation_vector (E₁ * E₂) ≤ negation_vector E₁ + negation_vector E₂ := height_bound_monomial_system.log_height_mul_le_add_gaussian_theta_transformations_3 _ _
      _ ≤ _ := add_le_add h1 h2
      _ = ((composite_degree_bound_root_height_bounds_3 cr a N d : ℕ) : ℝ) * (1 + Λ) := by
        rw [hG, hC]
        push_cast
        ring
  ·
    intro p _ σ h_mul_ne_zero_2 _ h norm_le_one_2 h_infimum
    set φp : 𝓞 F →+* algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p := witt_vector_constant_coeff.comp σ with h_phi_p
    have h_e1_ne_zero : ((E₁ : ℤ) : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) ≠ 0 := by
      intro h0
      rw [CharP.intCast_eq_zero_iff (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) p] at h0
      exact h_mul_ne_zero_2 (dvd_mul_of_dvd_left h0 _)
    have h_e2_ne_zero : ((E₂ : ℤ) : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) ≠ 0 := by
      intro h0
      rw [CharP.intCast_eq_zero_iff (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) p] at h0
      exact h_mul_ne_zero_2 (dvd_mul_of_dvd_right h0 _)
    have h_main_bound_3 := witt_map_commutes_with_polynomial_map σ index_type_b_index_type_construction
    have h_aeval_eq_eval : MvPolynomial.map φp (resultant_norm_root_height_bounds_3 index_type_b_index_type_construction (derivative index_type_b_index_type_construction)) =
        project_x (reduce_mod_p_witt σ index_type_b_index_type_construction) (derivative (reduce_mod_p_witt σ index_type_b_index_type_construction)) := by
      rw [h_main_bound_3]
      exact h_resultant_map (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) φp
    have h_extra_55 : MvPolynomial.map φp (resultant_norm_root_height_bounds_3 index_type_b_index_type_construction (linear_differential_operator index_type_b_index_type_construction α₁ β₁ h_aux_5)) = project_x (reduce_mod_p_witt σ index_type_b_index_type_construction)
        (weighted_derivative_combination (reduce_mod_p_witt σ index_type_b_index_type_construction) (witt_vector_constant_coeff (σ α₁)) (witt_vector_constant_coeff (σ β₁)) (h_aux_5.map (witt_vector_constant_coeff.comp σ))) := by
      rw [h_main_bound_3]
      exact h_map_resultant (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) φp
    rw [← h_aeval_eq_eval] at norm_le_one_2
    rw [← h_extra_55] at h_infimum
    have map_phi_p := h_homogeneous_3.map φp
    have h_mapped := h_homogeneous_5.map φp
    have coeff_nonzero_2 : algebraMap (𝓞 F) F ((bivariate_to_univariate_hom (resultant_norm_root_height_bounds_3 index_type_b_index_type_construction (derivative index_type_b_index_type_construction))).coeff D) ≠ 0 := by
      rw [← Polynomial.coeff_map, map_commutes_with_univariate_hom, h_alg_map_apply, ← eval_at_zero_one_gives_top_coeff h_derivative_hom]
      exact height_zero_one_bound
    have h_eval_ne_zero_10 : MvPolynomial.eval ![0, 1] (MvPolynomial.map φp (resultant_norm_root_height_bounds_3 index_type_b_index_type_construction (derivative index_type_b_index_type_construction))) ≠ 0 := by
      rw [eval_at_zero_one_gives_top_coeff map_phi_p, ← map_commutes_with_univariate_hom, Polynomial.coeff_map]
      intro h0
      have hr := w_eisenstein_result (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) φp h_e2_ne_zero
      have hz : A₀.map φp = 0 := by
        ext i j
        simp [hA₀, h0]
      rw [hz, Matrix.rank_zero] at hr
      have hunit : IsUnit (A₀.map (algebraMap (𝓞 F) F)) := by
        rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_unique]
        exact isUnit_iff_ne_zero.2 (by simpa [hA₀] using coeff_nonzero_2)
      rw [Matrix.rank_of_isUnit _ hunit] at hr
      simp at hr
    have from_membership := factor_degree_bound_homogeneous map_phi_p h_eval_ne_zero_10 norm_le_one_2
    have mapped_resultant_ne_zero : bivariate_to_univariate_hom (MvPolynomial.map φp (resultant_norm_root_height_bounds_3 index_type_b_index_type_construction (derivative index_type_b_index_type_construction))) ≠ 0 := by
      intro h0
      apply h_eval_ne_zero_10
      rw [eval_at_zero_one_gives_top_coeff map_phi_p, h0, Polynomial.coeff_zero]
    have hD1 := common_divisor_degree_rank_bound (e := e) ((natDegree_le_totalDegree_root_height_bounds_3 _).trans map_phi_p.totalDegree_le) mapped_resultant_ne_zero
      ((natDegree_le_totalDegree_root_height_bounds_3 _).trans h_mapped.totalDegree_le) (map_dvd bivariate_to_univariate_hom norm_le_one_2) (map_dvd bivariate_to_univariate_hom h_infimum)
    have lt_max_right : A.map φp = sylvester_matrix_root_height_bounds_3 e D (bivariate_to_univariate_hom (MvPolynomial.map φp (resultant_norm_root_height_bounds_3 index_type_b_index_type_construction (derivative index_type_b_index_type_construction))))
        (bivariate_to_univariate_hom (MvPolynomial.map φp (resultant_norm_root_height_bounds_3 index_type_b_index_type_construction (linear_differential_operator index_type_b_index_type_construction α₁ β₁ h_aux_5)))) := by
      rw [hA, sylvester_matrix_map, map_commutes_with_univariate_hom, map_commutes_with_univariate_hom]
    have hAF : A.map (algebraMap (𝓞 F) F) = sylvester_matrix_root_height_bounds_3 e D
        (bivariate_to_univariate_hom (project_x (lift_to_field index_type_b_index_type_construction) (derivative (lift_to_field index_type_b_index_type_construction))))
        (bivariate_to_univariate_hom (project_x (lift_to_field index_type_b_index_type_construction) (weighted_derivative_combination (lift_to_field index_type_b_index_type_construction) (α₁ : F) (β₁ : F) (h_aux_5.map (algebraMap (𝓞 F) F))))) := by
      rw [hA, sylvester_matrix_map, map_commutes_with_univariate_hom, map_commutes_with_univariate_hom, h_alg_map_apply, h_indep_pair_9]
    have hcF : (bivariate_to_univariate_hom (project_x (lift_to_field index_type_b_index_type_construction) (derivative (lift_to_field index_type_b_index_type_construction)))).coeff D ≠ 0 := by
      rw [← eval_at_zero_one_gives_top_coeff h_derivative_hom]
      exact height_zero_one_bound
    have h_det_eq_5 : (bivariate_to_univariate_hom (project_x (lift_to_field index_type_b_index_type_construction) (derivative (lift_to_field index_type_b_index_type_construction)))).natDegree = D :=
      Polynomial.natDegree_eq_of_le_of_coeff_ne_zero ((natDegree_le_totalDegree_root_height_bounds_3 _).trans h_derivative_hom.totalDegree_le) hcF
    have h_hom_nonzero_2 : bivariate_to_univariate_hom (project_x (lift_to_field index_type_b_index_type_construction) (derivative (lift_to_field index_type_b_index_type_construction))) ≠ 0 := by
      intro h0
      rw [h0, Polynomial.coeff_zero] at hcF
      exact hcF rfl
    have local_cont_diff_congruence_2 := gcd_degree_rank_lower_bound (e := e) h_det_eq_5 h_hom_nonzero_2 ((natDegree_le_totalDegree_root_height_bounds_3 _).trans h_derivative_homogeneous.totalDegree_le)
    have hC := gcd_degree_bound h_derivative_hom h_derivative_homogeneous h_nonvanishing_3.R h_hom_nonzero_2
    have hrank := h_e_witness (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) φp h_e1_ne_zero
    rw [lt_max_right, hAF] at hrank
    omega

end Main

end bounded_height_framework.D
