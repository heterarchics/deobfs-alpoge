module
public import Proofs.witt_vector_teichmuller_transfer
public import Proofs.fast_growing_iterate_bounds
public import Proofs.polynomial_l1_norm_height
public import Proofs.polynomial_divisibility_lift

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.algebraic_independence_bounding.matrix_word_data
open MvPolynomial bounded_height_framework.V.number_field_p_adic_transfer
open bounded_height_framework.height_bound_implications.algebraic_height_bounds_4 (mv_polynomial_coefficient_sum_abs mv_polynomial_l1_norm_mul_le mv_polynomial_l1_norm_finset_sum_le mv_polynomial_l1_norm_monomial mv_polynomial_l1_norm_add_le mv_polynomial_l1_norm_neg)
open Fintype (card)

namespace lift_implies_property_j

def pad_with_one (γ ι φ : Type) : γ ⊕ ι → Option γ ⊕ independent_pair_structure ι φ :=
  Sum.elim (fun g => .inl (some g)) fun l => .inr (.inl (some l))

def gamma_degree_sum {γ ι : Type} (s : γ ⊕ ι →₀ ℕ) : ℕ := s.sum fun v n => Sum.elim (fun _ => n) (fun _ => 0) v

def iota_degree_sum {γ ι : Type} (s : γ ⊕ ι →₀ ℕ) : ℕ := s.sum fun v n => Sum.elim (fun _ => 0) (fun _ => n) v

theorem degree_sum_decomposition {γ ι : Type} (s : γ ⊕ ι →₀ ℕ) :
    gamma_degree_sum s + iota_degree_sum s = s.sum fun _ n => n := by
  unfold gamma_degree_sum iota_degree_sum
  rw [← Finsupp.sum_add]
  congr 1
  funext v n
  cases v <;> simp

theorem prod_split_with_scalars {γ ι R : Type} [CommRing R] (u w : R) (c : γ → R) (t : ι → R) (s : γ ⊕ ι →₀ ℕ) :
    (s.prod fun v n => Sum.elim (fun g => u * c g) (fun l => w * t l) v ^ n) =
      u ^ gamma_degree_sum s * w ^ iota_degree_sum s * s.prod fun v n => Sum.elim c t v ^ n := by
  unfold gamma_degree_sum iota_degree_sum Finsupp.prod Finsupp.sum
  rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun v _ => ?_
  cases v <;> simp [mul_pow]

def homogenize_witt_vector_ghost_component_ball_bounds {γ ι : Type} (φ : Type) (K : ℕ) (P : MvPolynomial (γ ⊕ ι) ℤ) : MvPolynomial (Option γ ⊕ independent_pair_structure ι φ) ℤ :=
  ∑ s ∈ P.support, C (P.coeff s) * rename (pad_with_one γ ι φ) (monomial s 1) * X (.inl none) ^ (K - gamma_degree_sum s) *
    X (.inr (.inl none)) ^ (K - iota_degree_sum s)

theorem evaluation_homogenized_polynomial {γ ι φ R : Type} [CommRing R] {K : ℕ} (P : MvPolynomial (γ ⊕ ι) ℤ)
    (hK : P.totalDegree ≤ K) (c' : Option γ → R) (x : independent_pair_structure ι φ → R) (c : γ → R) (t : ι → R)
    (hc : ∀ g, c' (some g) = c' none * c g) (hx : ∀ l, x (.inl (some l)) = x (.inl none) * t l) :
    ring_hom_from_pq c' x (homogenize_witt_vector_ghost_component_ball_bounds φ K P) = (c' none * x (.inl none)) ^ K * ring_hom_from_pq c t P := by
  conv_rhs => rw [P.as_sum]
  simp only [homogenize_witt_vector_ghost_component_ball_bounds, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hd := degree_sum_decomposition s
  have hs' := (le_totalDegree hs).trans hK
  have h_sum_elim_eq : (Sum.elim c' x ∘ pad_with_one γ ι φ) = Sum.elim (fun g => c' none * c g) fun l => x (.inl none) * t l := by
    funext v
    cases v <;> simp [pad_with_one, hc, hx]
  have h1 : c' none ^ K = c' none ^ gamma_degree_sum s * c' none ^ (K - gamma_degree_sum s) := by rw [← pow_add]; congr 1; omega
  have h2 : x (.inl none) ^ K = x (.inl none) ^ iota_degree_sum s * x (.inl none) ^ (K - iota_degree_sum s) := by
    rw [← pow_add]; congr 1; omega
  simp only [ring_hom_from_pq, map_mul, map_pow, coe_eval₂Hom, eval₂_C, eval₂_X, eval₂_rename, h_sum_elim_eq, eval₂_monomial,
    prod_split_with_scalars, Sum.elim_inl, Sum.elim_inr, mul_pow, h1, h2, map_one]
  ring

theorem integrality_degree_monotone_polynomial_homogenization_lift {σ : Type} {a b : ℕ} {P : MvPolynomial σ ℤ} (h : a ≤ b) (hP : main_estimates_and_descent a P) : main_estimates_and_descent b P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

theorem homogenized_degree_bound {γ ι : Type} (φ : Type) {b K : ℕ} {P : MvPolynomial (γ ⊕ ι) ℤ} (hP : main_estimates_and_descent b P)
    (hK : b ≤ K) : main_estimates_and_descent (2 * K) (homogenize_witt_vector_ghost_component_ball_bounds φ K P) := by
  refine ⟨(totalDegree_finsetSum _ _).trans (Finset.sup_le fun s hs => ?_), (mv_polynomial_l1_norm_finset_sum_le _ _).trans ?_⟩
  · have hd := degree_sum_decomposition s
    have hs' := (le_totalDegree hs).trans hP.1
    have h4 := totalDegree_mul (C (P.coeff s) * rename (pad_with_one γ ι φ) (monomial s 1) * X (.inl none) ^
      (K - gamma_degree_sum s)) (X (.inr (.inl none)) ^ (K - iota_degree_sum s) : MvPolynomial (Option γ ⊕ independent_pair_structure ι φ) ℤ)
    have h3 := totalDegree_mul (C (P.coeff s) * rename (pad_with_one γ ι φ) (monomial s 1))
      (X (.inl none) ^ (K - gamma_degree_sum s) : MvPolynomial (Option γ ⊕ independent_pair_structure ι φ) ℤ)
    have h2 := totalDegree_mul (C (P.coeff s) : MvPolynomial (Option γ ⊕ independent_pair_structure ι φ) ℤ)
      (rename (pad_with_one γ ι φ) (monomial s 1))
    have hr := totalDegree_rename_le (pad_with_one γ ι φ) (monomial s (1 : ℤ))
    rw [totalDegree_C] at h2
    rw [totalDegree_X_pow] at h3 h4
    rw [totalDegree_monomial _ one_ne_zero] at hr
    omega
  · calc _ ≤ ∑ s ∈ P.support, (P.coeff s).natAbs := Finset.sum_le_sum fun s _ => by
          have four_k_eq : ∀ (v : Option γ ⊕ independent_pair_structure ι φ) (k : ℕ), mv_polynomial_coefficient_sum_abs (X v ^ k : MvPolynomial _ ℤ) = 1 := by
            intro v k
            rw [X_pow_eq_monomial, mv_polynomial_l1_norm_monomial]
            rfl
          refine (mv_polynomial_l1_norm_mul_le _ _).trans ?_
          rw [four_k_eq, mul_one]
          refine (mv_polynomial_l1_norm_mul_le _ _).trans ?_
          rw [four_k_eq, mul_one]
          refine (mv_polynomial_l1_norm_mul_le _ _).trans ?_
          rw [C_apply, mv_polynomial_l1_norm_monomial, rename_monomial, mv_polynomial_l1_norm_monomial]
          simp
      _ ≤ 2 ^ b := hP.2
      _ ≤ 2 ^ (2 * K) := Nat.pow_le_pow_right (by norm_num) (by omega)

theorem mvpoly_variable_satisfies {σ : Type} (i : σ) : main_estimates_and_descent 1 (X i : MvPolynomial σ ℤ) :=
  ⟨(totalDegree_X i).le, by rw [show (∑ a ∈ (X i : MvPolynomial σ ℤ).support, ((X i : MvPolynomial σ ℤ).coeff a).natAbs)
    = mv_polynomial_coefficient_sum_abs (X i : MvPolynomial σ ℤ) from rfl, X, mv_polynomial_l1_norm_monomial]; norm_num⟩

theorem product_degree_bound_homogenization_degree_bounds_2 {σ : Type} {a b : ℕ} {P Q : MvPolynomial σ ℤ} (hP : main_estimates_and_descent a P) (hQ : main_estimates_and_descent b Q) :
    main_estimates_and_descent (a + b) (P * Q) :=
  ⟨(totalDegree_mul P Q).trans (add_le_add hP.1 hQ.1),
    (mv_polynomial_l1_norm_mul_le P Q).trans (by rw [pow_add]; exact Nat.mul_le_mul hP.2 hQ.2)⟩

theorem pow_bounded_complexity_framework {σ : Type} {a : ℕ} {P : MvPolynomial σ ℤ} (hP : main_estimates_and_descent a P) (k : ℕ) :
    main_estimates_and_descent (k * a) (P ^ k) := by
  induction k with
  | zero => exact ⟨by simp, by simp⟩
  | succ k ih => rw [pow_succ, Nat.succ_mul]; exact product_degree_bound_homogenization_degree_bounds_2 ih hP

theorem mv_poly_degree_prod {σ ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) {k : ℕ} (hf : ∀ i ∈ s, main_estimates_and_descent k (f i)) :
    main_estimates_and_descent (s.card * k) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨by simp, by simp⟩
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, Nat.succ_mul, add_comm]
    exact product_degree_bound_homogenization_degree_bounds_2 (hf a (by simp)) (ih fun i hi => hf i (by simp [hi]))

theorem vgt_sum_finite {σ ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) {k : ℕ} (hf : ∀ i ∈ s, main_estimates_and_descent k (f i)) :
    main_estimates_and_descent (k + s.card) (∑ i ∈ s, f i) := by
  refine ⟨(totalDegree_finsetSum _ _).trans (Finset.sup_le fun i hi => (hf i hi).1.trans (by omega)),
    (mv_polynomial_l1_norm_finset_sum_le _ _).trans ?_⟩
  calc ∑ i ∈ s, mv_polynomial_coefficient_sum_abs (f i) ≤ ∑ _i ∈ s, 2 ^ k := Finset.sum_le_sum fun i hi => (hf i hi).2
    _ = s.card * 2 ^ k := by simp
    _ ≤ 2 ^ s.card * 2 ^ k := Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
    _ = 2 ^ (k + s.card) := by rw [pow_add, mul_comm]

theorem degree_neg_height_degree_bounds_2 {σ : Type} {a : ℕ} {P : MvPolynomial σ ℤ} (hP : main_estimates_and_descent a P) : main_estimates_and_descent a (-P) :=
  ⟨(totalDegree_neg P).le.trans hP.1, (mv_polynomial_l1_norm_neg P).le.trans hP.2⟩

theorem difference_increases_degree_bound {σ : Type} {a : ℕ} {P Q : MvPolynomial σ ℤ} (hP : main_estimates_and_descent a P) (hQ : main_estimates_and_descent a Q) :
    main_estimates_and_descent (a + 1) (P - Q) := by
  refine ⟨(totalDegree_sub P Q).trans (max_le (hP.1.trans (by omega)) (hQ.1.trans (by omega))), ?_⟩
  rw [sub_eq_add_neg]
  refine (mv_polynomial_l1_norm_add_le _ _).trans ?_
  rw [mv_polynomial_l1_norm_neg, pow_succ, mul_two]
  exact Nat.add_le_add hP.2 hQ.2

theorem eval_divisibility_bound {σ : Type} {g : ℕ} {q : Polynomial (MvPolynomial σ ℤ)} {y : MvPolynomial σ ℤ}
    (hq : bounded_univariate_poly_of_mv g q) (hy : main_estimates_and_descent g y) : main_estimates_and_descent ((g + 1) ^ 2) (q.eval y) := by
  rw [Polynomial.eval_eq_sum_range]
  have h := vgt_sum_finite (Finset.range (q.natDegree + 1)) (fun i => q.coeff i * y ^ i) (k := g + g * g)
    fun i hi => integrality_degree_monotone_polynomial_homogenization_lift (Nat.add_le_add_left (Nat.mul_le_mul_right _
      ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)).trans hq.1)) _) (product_degree_bound_homogenization_degree_bounds_2 (hq.2 i) (pow_bounded_complexity_framework hy i))
  rw [Finset.card_range] at h
  exact integrality_degree_monotone_polynomial_homogenization_lift (by nlinarith [hq.1]) h

variable {γ ι ζ φ : Type} [Fintype φ]

def construct_main_polynomial (A K : ℕ) (complexified_derivative_map : MvPolynomial (Option γ ⊕ independent_pair_structure ι φ) ℤ) (germ_at_zero poly_map : φ → MvPolynomial (Option γ ⊕ independent_pair_structure ι φ) ℤ) :
    MvPolynomial (Option γ ⊕ independent_pair_structure ι φ) ℤ :=
  (X (.inl none) * X (.inr (.inl none))) ^ (K + 1) *
    (X (.inr (.inl none)) ^ A * complexified_derivative_map * (∏ f, germ_at_zero f) *
      (∏ f, (X (.inr (independent_pair_structure.mk_n_pair f true)) * X (.inr (independent_pair_structure.mk_n_pair f false)))) *
      X (.inr (.inr (.inr 0))) * X (.inr (.inr (.inr 1))) *
      ∑ f, X (.inr (.inr (.inl (f, 2)))) * X (.inr (independent_pair_structure.mk_n_pair f true)) ^ A * poly_map f)

def construct_secondary_polynomial (e K : ℕ) (complexified_derivative_map is_real_differentiable : MvPolynomial (Option γ ⊕ independent_pair_structure ι φ) ℤ) (germ_at_zero : φ → MvPolynomial (Option γ ⊕ independent_pair_structure ι φ) ℤ) :
    MvPolynomial (Option γ ⊕ independent_pair_structure ι φ) ℤ :=
  X (.inl none) * X (.inr (.inl none)) * is_real_differentiable * complexified_derivative_map * (∏ f, germ_at_zero f) *
    (∏ f, (X (.inr (independent_pair_structure.mk_n_pair f true)) * X (.inr (independent_pair_structure.mk_n_pair f false)))) *
    X (.inr (.inr (.inr 0))) * (X (.inl none) * X (.inr (.inl none))) ^ K * X (.inr (.inl none)) ^ e

def construct_family_polynomials (A K : ℕ) (complexified_derivative_map : MvPolynomial (Option γ ⊕ independent_pair_structure ι φ) ℤ) (germ_at_zero poly_map : φ → MvPolynomial (Option γ ⊕ independent_pair_structure ι φ) ℤ)
    (modular_family_torsion : φ × ζ → MvPolynomial (Option γ ⊕ independent_pair_structure ι φ) ℤ) : germ_implicit_function ζ φ → MvPolynomial (Option γ ⊕ independent_pair_structure ι φ) ℤ :=
  fun l => Option.elim l
    ((X (.inl none) * X (.inr (.inl none))) ^ (K + 1) *
      (X (.inr (.inl none)) ^ A * complexified_derivative_map * (∏ f, germ_at_zero f) *
        (∏ f, (X (.inr (independent_pair_structure.mk_n_pair f true)) * X (.inr (independent_pair_structure.mk_n_pair f false)))) *
        X (.inr (.inr (.inr 1)))) *
      (X (.inr (.inr (.inr 1))) *
          ∑ f, X (.inr (.inr (.inl (f, 2)))) * X (.inr (independent_pair_structure.mk_n_pair f true)) ^ A * poly_map f -
        X (.inr (.inr (.inr 0))) *
          ∑ f, X (.inr (.inr (.inl (f, 3)))) * X (.inr (independent_pair_structure.mk_n_pair f false)) ^ A * poly_map f))
    fun h_hyp => (X (.inl none) * X (.inr (.inl none))) ^ (K + 1) *
      (X (.inr (.inl none)) ^ A * (∏ f, germ_at_zero f) *
        (∏ f, (X (.inr (independent_pair_structure.mk_n_pair f true)) * X (.inr (independent_pair_structure.mk_n_pair f false)))) *
        X (.inr (.inr (.inr 0))) * X (.inr (.inr (.inr 1))) *
        ∑ f, X (.inr (.inr (.inl (f, 2)))) * X (.inr (independent_pair_structure.mk_n_pair f true)) ^ A * poly_map f) *
      (X (.inr (independent_pair_structure.mk_n_pair h_hyp.1 h_hyp.2.1)) * modular_family_torsion (h_hyp.1, h_hyp.2.2))

open bounded_height_framework.V.number_field_p_adic_transfer.valuation_ring_generation Classical in
theorem main_congruence_theorem (𝒜 : auxiliary_decomposition_data_height_bound_specialization γ ι ζ φ) (A e K : ℕ) (hW : 𝒜.W.natDegree = 1)
    (complexified_derivative_map is_real_differentiable : MvPolynomial (Option γ ⊕ independent_pair_structure ι φ) ℤ) (germ_at_zero poly_map : φ → MvPolynomial (Option γ ⊕ independent_pair_structure ι φ) ℤ)
    (modular_family_torsion : φ × ζ → MvPolynomial (Option γ ⊕ independent_pair_structure ι φ) ℤ)
    (hD : ∀ (R : Type) [CommRing R] (c' : Option γ → R) (x : independent_pair_structure ι φ → R) (c : γ → R) (t : ι → R),
      (∀ g, c' (some g) = c' none * c g) → (∀ l, x (.inl (some l)) = x (.inl none) * t l) →
        ring_hom_from_pq c' x complexified_derivative_map = (c' none * x (.inl none)) ^ K * ring_hom_from_pq c t 𝒜.D)
    (hP : ∀ (R : Type) [CommRing R] (c' : Option γ → R) (x : independent_pair_structure ι φ → R) (c : γ → R) (t : ι → R),
      (∀ g, c' (some g) = c' none * c g) → (∀ l, x (.inl (some l)) = x (.inl none) * t l) →
        ring_hom_from_pq c' x is_real_differentiable = (c' none * x (.inl none)) ^ K * ring_hom_from_pq c t (∏ f, (𝒜.β f).eval (-𝒜.W.coeff 0)))
    (hB : ∀ (R : Type) [CommRing R] (c' : Option γ → R) (x : independent_pair_structure ι φ → R) (c : γ → R) (t : ι → R),
      (∀ g, c' (some g) = c' none * c g) → (∀ l, x (.inl (some l)) = x (.inl none) * t l) →
        ∀ f, ring_hom_from_pq c' x (germ_at_zero f) = (c' none * x (.inl none)) ^ K * ring_hom_from_pq c t ((𝒜.β f).eval (-𝒜.W.coeff 0)))
    (morphism_evaluation_at_points : ∀ (R : Type) [CommRing R] (c' : Option γ → R) (x : independent_pair_structure ι φ → R) (c : γ → R) (t : ι → R),
      (∀ g, c' (some g) = c' none * c g) → (∀ l, x (.inl (some l)) = x (.inl none) * t l) →
        ∀ proper_subgroup_existence : φ × ζ, ring_hom_from_pq c' x (modular_family_torsion proper_subgroup_existence) =
          (c' none * x (.inl none)) ^ K * ring_hom_from_pq c t ((𝒜.z proper_subgroup_existence.1 proper_subgroup_existence.2).eval (-𝒜.W.coeff 0)))
    (hE : ∀ (R : Type) [CommRing R] (c' : Option γ → R) (x : independent_pair_structure ι φ → R) (c : γ → R) (t : ι → R),
      (∀ g, c' (some g) = c' none * c g) → (∀ l, x (.inl (some l)) = x (.inl none) * t l) →
        ∀ f, ring_hom_from_pq c' x (poly_map f) = (c' none * x (.inl none)) ^ K *
          ring_hom_from_pq c t (𝒜.D * ∏ f' ∈ Finset.univ.erase f, (𝒜.β f').eval (-𝒜.W.coeff 0))) :
    unit_criterion_property 𝒜 A e (construct_main_polynomial A K complexified_derivative_map germ_at_zero poly_map) (construct_secondary_polynomial e K complexified_derivative_map is_real_differentiable germ_at_zero) (construct_family_polynomials A K complexified_derivative_map germ_at_zero poly_map modular_family_torsion) := by
  unfold construct_main_polynomial construct_secondary_polynomial construct_family_polynomials
  refine fun R _ c' x => ⟨fun hu => ?_, fun c t Θ hc hx hΘ => ?_⟩
  · simp only [map_mul, map_pow, aeval_sum_var, Sum.elim_inl, Sum.elim_inr] at hu
    have h := (IsUnit.mul_iff.mp hu).1
    rw [isUnit_pow_succ_iff, IsUnit.mul_iff] at h
    exact h
  · have bounded_integral_power_and_root := linear_polynomial_evaluation 𝒜 hW c t Θ hΘ
    have h_tau_2 : ∀ j s, ring_hom_from_pq c' x (∑ f, X (.inr (.inr (.inl (f, j)))) * X (.inr (independent_pair_structure.mk_n_pair f s)) ^ A * poly_map f) =
        (c' none * x (.inl none)) ^ K *
          weighted_sum_expression_number_field_p_adic_transfer A x (ring_hom_from_pq c t 𝒜.D) (fun f => ring_hom_from_pq c t ((𝒜.β f).eval (-𝒜.W.coeff 0))) j s := by
      intro j s
      simp only [map_sum, map_mul, map_pow, aeval_sum_var, Sum.elim_inr, hE R c' x c t hc hx, map_prod, weighted_sum_expression_number_field_p_adic_transfer,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun f _ => ?_
      ring
    simp only [bounded_integral_power_and_root, map_mul, map_pow, map_prod, aeval_sum_var, Sum.elim_inl, Sum.elim_inr,
      hD R c' x c t hc hx, hP R c' x c t hc hx, hB R c' x c t hc hx, h_tau_2]
    have hN := fun (h₁ : IsUnit (c' none)) (h₂ : IsUnit (x (.inl none))) => (h₁.mul h₂).pow K
    refine ⟨?_, by ring, ?_⟩
    · rw [IsUnit.mul_iff, isUnit_pow_succ_iff, IsUnit.mul_iff]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        simp only [IsUnit.mul_iff, IsUnit.prod_iff, Finset.mem_univ, true_implies, hN h1 h2, h2.pow A,
          true_and] at h3
        obtain ⟨⟨⟨⟨⟨hD', hB'⟩, hn'⟩, hU'⟩, hM'⟩, hW'⟩ := h3
        refine ⟨h1, h2, hD', hB', fun f s => ?_, fun j => ?_, hW'⟩
        · cases s
          exacts [(hn' f).2, (hn' f).1]
        · fin_cases j
          exacts [hU', hM']
      · rintro ⟨h1, h2, hD', hB', hn', hU', hW'⟩
        refine ⟨⟨h1, h2⟩, ?_⟩
        simp only [IsUnit.mul_iff, IsUnit.prod_iff, Finset.mem_univ, true_implies, hN h1 h2, h2.pow A, true_and]
        exact ⟨⟨⟨⟨⟨hD', hB'⟩, fun f => ⟨hn' f true, hn' f false⟩⟩, hU' 0⟩, hU' 1⟩, hW'⟩
    · intro hu w
      have h := hu
      rw [IsUnit.mul_iff, isUnit_pow_succ_iff, IsUnit.mul_iff] at h
      obtain ⟨⟨h1, h2⟩, h3⟩ := h
      simp only [IsUnit.mul_iff, IsUnit.prod_iff, Finset.mem_univ, true_implies, hN h1 h2, h2.pow A,
        true_and] at h3
      obtain ⟨⟨⟨⟨⟨hD', -⟩, -⟩, hU'⟩, -⟩, hW'⟩ := h3
      constructor
      · intro h
        refine ⟨fun f s i => ?_, ?_⟩
        · have h' := h (some (f, s, i))
          dsimp only [Option.elim] at h'
          simp only [map_mul, map_pow, map_prod, aeval_sum_var, Sum.elim_inl, Sum.elim_inr, hB R c' x c t hc hx,
            morphism_evaluation_at_points R c' x c t hc hx, h_tau_2] at h'
          exact (unit_scaling_equivalence hu hD' (by ring)).mp h'
        · have h' := h none
          dsimp only [Option.elim] at h'
          simp only [map_mul, map_pow, map_prod, map_sub, aeval_sum_var, Sum.elim_inl, Sum.elim_inr,
            hD R c' x c t hc hx, hB R c' x c t hc hx, h_tau_2] at h'
          exact (unit_scaling_equation_rearrangement hu (hU'.mul hW') (by ring)).mp h'
      · rintro ⟨hs, hn⟩ l
        rcases l with _ | ⟨f, s, i⟩
        · dsimp only [Option.elim]
          simp only [map_mul, map_pow, map_prod, map_sub, aeval_sum_var, Sum.elim_inl, Sum.elim_inr,
            hD R c' x c t hc hx, hB R c' x c t hc hx, h_tau_2]
          exact (unit_scaling_equation_rearrangement hu (hU'.mul hW') (by ring)).mpr hn
        · dsimp only [Option.elim]
          simp only [map_mul, map_pow, map_prod, aeval_sum_var, Sum.elim_inl, Sum.elim_inr, hB R c' x c t hc hx,
            morphism_evaluation_at_points R c' x c t hc hx, h_tau_2]
          exact (unit_scaling_equivalence hu hD' (by ring)).mpr (hs f s i)


theorem power_max_bound {G G' : ℕ → ℕ} (hG : Lift G G') (g : ℕ) :
    20 * ((2 * (g + 1) ^ 3 + 2) * (2 * (g + 1) ^ 3 + 2)) ≤ G' g := by
  have h_finrank_bound_4 : 1000 ≤ G^[2] g := hG.1.thousand_le_double_iterate g
  have a1 : g + 1 ≤ G^[1] g := hG.1.lower_tail_sup g
  have a2 : g + 1 ≤ G^[2] g := hG.1.up a1 (by norm_num)
  have a3 : (g + 1) ^ 3 ≤ G^[3] g := hG.1.two_pow_q_le_C a2 ((by norm_num : 3 ≤ 1000).trans h_finrank_bound_4)
  have card_le_two_pow_threshold : 2 ≤ G^[3] g := hG.1.up ((by norm_num : 2 ≤ 1000).trans h_finrank_bound_4) (by norm_num)
  have a_le_t_minus_invR_times_J_with_Q : 2 * (g + 1) ^ 3 ≤ G^[4] g := hG.1.entropy_subadditive card_le_two_pow_threshold a3
  have ackermann_bound_by_A : 2 * (g + 1) ^ 3 + 2 ≤ G^[5] g := hG.1.c_plus_8_le_C a_le_t_minus_invR_times_J_with_Q (hG.1.up card_le_two_pow_threshold (by norm_num))
  have iterate_ack_four_le_ack_six := hG.1.entropy_subadditive ackermann_bound_by_A ackermann_bound_by_A
  have a7 : 20 * ((2 * (g + 1) ^ 3 + 2) * (2 * (g + 1) ^ 3 + 2)) ≤ G^[7] g :=
    hG.1.entropy_subadditive (hG.1.up ((by norm_num : 20 ≤ 1000).trans h_finrank_bound_4) (by norm_num)) iterate_ack_four_le_ack_six
  exact hG.le a7 (by norm_num)

end lift_implies_property_j

open lift_implies_property_j in
theorem namespace_main_result_teichmuller_lift_construction : lift_implies_property_j := by
  intro G G' hG γ ι ζ φ _ _ 𝒜 A e g hW hg hS
  classical
  obtain ⟨h_param_power_bound, h_bound_58, hzb, h_bounded_height_3⟩ := hS
  have hw := degree_neg_height_degree_bounds_2 (h_bound_58.2 0)
  have hφ : card φ ≤ g := by omega
  have h2 : (g + 1) ^ 2 ≤ (g + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
  have h_le_add : g ≤ (g + 1) ^ 3 := by nlinarith
  have H_product_rule : ∀ s : Finset φ, s.card ≤ g → g + s.card * (g + 1) ^ 2 ≤ (g + 1) ^ 3 := fun s hs => by
    have := Nat.mul_le_mul_right ((g + 1) ^ 2) hs
    nlinarith
  have hβ' := fun f => eval_divisibility_bound (h_bounded_height_3 f) hw
  have total_index_bound : main_estimates_and_descent ((g + 1) ^ 3) 𝒜.D := integrality_degree_monotone_polynomial_homogenization_lift h_le_add h_param_power_bound
  have identity_in_set : ∀ f, main_estimates_and_descent ((g + 1) ^ 3) ((𝒜.β f).eval (-𝒜.W.coeff 0)) := fun f => integrality_degree_monotone_polynomial_homogenization_lift h2 (hβ' f)
  have iZ : ∀ proper_subgroup_existence : φ × ζ, main_estimates_and_descent ((g + 1) ^ 3) ((𝒜.z proper_subgroup_existence.1 proper_subgroup_existence.2).eval (-𝒜.W.coeff 0)) := fun proper_subgroup_existence =>
    integrality_degree_monotone_polynomial_homogenization_lift h2 (eval_divisibility_bound (hzb proper_subgroup_existence.1 proper_subgroup_existence.2) hw)
  have fintype_instance : main_estimates_and_descent ((g + 1) ^ 3) (∏ f, (𝒜.β f).eval (-𝒜.W.coeff 0)) :=
    integrality_degree_monotone_polynomial_homogenization_lift ((Nat.le_add_left _ g).trans (H_product_rule _ (by simpa using hφ))) (mv_poly_degree_prod _ _ fun f _ => hβ' f)
  have residue_field_alg_instance : ∀ f, main_estimates_and_descent ((g + 1) ^ 3) (𝒜.D * ∏ f' ∈ Finset.univ.erase f, (𝒜.β f').eval (-𝒜.W.coeff 0)) := fun f =>
    integrality_degree_monotone_polynomial_homogenization_lift (H_product_rule _ (Finset.card_erase_le.trans (by simpa using hφ)))
      (product_degree_bound_homogenization_degree_bounds_2 h_param_power_bound (mv_poly_degree_prod _ _ fun f _ => hβ' f))
  set K := (g + 1) ^ 3 with hK
  set M := 2 * K + 2 with hM
  have hX : ∀ v : Option γ ⊕ independent_pair_structure ι φ, main_estimates_and_descent M (X v) := fun v => integrality_degree_monotone_polynomial_homogenization_lift (by omega) (mvpoly_variable_satisfies v)
  have hH : ∀ {P : MvPolynomial (γ ⊕ ι) ℤ}, main_estimates_and_descent K P → main_estimates_and_descent M (homogenize_witt_vector_ghost_component_ball_bounds φ K P) := fun hP =>
    integrality_degree_monotone_polynomial_homogenization_lift (by omega) (homogenized_degree_bound φ hP le_rfl)
  have hfin := power_max_bound hG g
  rw [← hK, ← hM] at hfin
  have hc : (Finset.univ : Finset φ).card ≤ M := by rw [Finset.card_univ]; omega
  have hA : A ≤ M := by omega
  have he : e ≤ M := by omega
  have hK1 : K + 1 ≤ M := by omega
  have h1 : 1 ≤ M := by omega
  refine ⟨construct_main_polynomial A K (homogenize_witt_vector_ghost_component_ball_bounds φ K 𝒜.D) (fun f => homogenize_witt_vector_ghost_component_ball_bounds φ K ((𝒜.β f).eval (-𝒜.W.coeff 0)))
      (fun f => homogenize_witt_vector_ghost_component_ball_bounds φ K (𝒜.D * ∏ f' ∈ Finset.univ.erase f, (𝒜.β f').eval (-𝒜.W.coeff 0))),
    construct_secondary_polynomial e K (homogenize_witt_vector_ghost_component_ball_bounds φ K 𝒜.D) (homogenize_witt_vector_ghost_component_ball_bounds φ K (∏ f, (𝒜.β f).eval (-𝒜.W.coeff 0)))
      (fun f => homogenize_witt_vector_ghost_component_ball_bounds φ K ((𝒜.β f).eval (-𝒜.W.coeff 0))),
    construct_family_polynomials A K (homogenize_witt_vector_ghost_component_ball_bounds φ K 𝒜.D) (fun f => homogenize_witt_vector_ghost_component_ball_bounds φ K ((𝒜.β f).eval (-𝒜.W.coeff 0)))
      (fun f => homogenize_witt_vector_ghost_component_ball_bounds φ K (𝒜.D * ∏ f' ∈ Finset.univ.erase f, (𝒜.β f').eval (-𝒜.W.coeff 0)))
      (fun proper_subgroup_existence => homogenize_witt_vector_ghost_component_ball_bounds φ K ((𝒜.z proper_subgroup_existence.1 proper_subgroup_existence.2).eval (-𝒜.W.coeff 0))), ?_, ?_, ?_,
    main_congruence_theorem 𝒜 A e K hW _ _ _ _ _
      (fun R _ c' x c t hc hx => evaluation_homogenized_polynomial _ total_index_bound.1 c' x c t hc hx)
      (fun R _ c' x c t hc hx => evaluation_homogenized_polynomial _ fintype_instance.1 c' x c t hc hx)
      (fun R _ c' x c t hc hx f => evaluation_homogenized_polynomial _ (identity_in_set f).1 c' x c t hc hx)
      (fun R _ c' x c t hc hx proper_subgroup_existence => evaluation_homogenized_polynomial _ (iZ proper_subgroup_existence).1 c' x c t hc hx)
      (fun R _ c' x c t hc hx f => evaluation_homogenized_polynomial _ (residue_field_alg_instance f).1 c' x c t hc hx)⟩
  · unfold construct_main_polynomial
    refine integrality_degree_monotone_polynomial_homogenization_lift (le_trans ?_ hfin) (product_degree_bound_homogenization_degree_bounds_2 (pow_bounded_complexity_framework (product_degree_bound_homogenization_degree_bounds_2 (hX _) (hX _)) _)
      (product_degree_bound_homogenization_degree_bounds_2 (product_degree_bound_homogenization_degree_bounds_2 (product_degree_bound_homogenization_degree_bounds_2 (product_degree_bound_homogenization_degree_bounds_2 (product_degree_bound_homogenization_degree_bounds_2 (product_degree_bound_homogenization_degree_bounds_2 (pow_bounded_complexity_framework (hX _) _) (hH total_index_bound))
        (mv_poly_degree_prod _ _ fun f _ => hH (identity_in_set f))) (mv_poly_degree_prod _ _ fun f _ => product_degree_bound_homogenization_degree_bounds_2 (hX _) (hX _))) (hX _)) (hX _))
        (vgt_sum_finite _ _ fun f _ => product_degree_bound_homogenization_degree_bounds_2 (product_degree_bound_homogenization_degree_bounds_2 (hX _) (pow_bounded_complexity_framework (hX _) _)) (hH (residue_field_alg_instance f)))))
    nlinarith [Nat.mul_le_mul_right M hK1, Nat.mul_le_mul_right M hA, Nat.mul_le_mul_right M hc]
  · unfold construct_secondary_polynomial
    refine integrality_degree_monotone_polynomial_homogenization_lift (le_trans ?_ hfin) (product_degree_bound_homogenization_degree_bounds_2 (product_degree_bound_homogenization_degree_bounds_2 (product_degree_bound_homogenization_degree_bounds_2 (product_degree_bound_homogenization_degree_bounds_2 (product_degree_bound_homogenization_degree_bounds_2
      (product_degree_bound_homogenization_degree_bounds_2 (product_degree_bound_homogenization_degree_bounds_2 (product_degree_bound_homogenization_degree_bounds_2 (hX _) (hX _)) (hH fintype_instance)) (hH total_index_bound)) (mv_poly_degree_prod _ _ fun f _ => hH (identity_in_set f)))
      (mv_poly_degree_prod _ _ fun f _ => product_degree_bound_homogenization_degree_bounds_2 (hX _) (hX _))) (hX _)) (pow_bounded_complexity_framework (product_degree_bound_homogenization_degree_bounds_2 (hX _) (hX _)) _))
      (pow_bounded_complexity_framework (hX _) _))
    nlinarith [Nat.mul_le_mul_right M hK1, Nat.mul_le_mul_right M he, Nat.mul_le_mul_right M hc]
  · rintro (_ | h_hyp)
    · refine integrality_degree_monotone_polynomial_homogenization_lift (le_trans ?_ hfin) (product_degree_bound_homogenization_degree_bounds_2 (product_degree_bound_homogenization_degree_bounds_2 (pow_bounded_complexity_framework (product_degree_bound_homogenization_degree_bounds_2 (hX _) (hX _)) _)
        (product_degree_bound_homogenization_degree_bounds_2 (product_degree_bound_homogenization_degree_bounds_2 (product_degree_bound_homogenization_degree_bounds_2 (product_degree_bound_homogenization_degree_bounds_2 (pow_bounded_complexity_framework (hX _) _) (hH total_index_bound))
          (mv_poly_degree_prod _ _ fun f _ => hH (identity_in_set f))) (mv_poly_degree_prod _ _ fun f _ => product_degree_bound_homogenization_degree_bounds_2 (hX _) (hX _))) (hX _)))
        (difference_increases_degree_bound (product_degree_bound_homogenization_degree_bounds_2 (hX _) (vgt_sum_finite _ _ fun f _ =>
            product_degree_bound_homogenization_degree_bounds_2 (product_degree_bound_homogenization_degree_bounds_2 (hX _) (pow_bounded_complexity_framework (hX _) _)) (hH (residue_field_alg_instance f))))
          (product_degree_bound_homogenization_degree_bounds_2 (hX _) (vgt_sum_finite _ _ fun f _ =>
            product_degree_bound_homogenization_degree_bounds_2 (product_degree_bound_homogenization_degree_bounds_2 (hX _) (pow_bounded_complexity_framework (hX _) _)) (hH (residue_field_alg_instance f))))))
      nlinarith [Nat.mul_le_mul_right M hK1, Nat.mul_le_mul_right M hA, Nat.mul_le_mul_right M hc]
    · refine integrality_degree_monotone_polynomial_homogenization_lift (le_trans ?_ hfin) (product_degree_bound_homogenization_degree_bounds_2 (product_degree_bound_homogenization_degree_bounds_2 (pow_bounded_complexity_framework (product_degree_bound_homogenization_degree_bounds_2 (hX _) (hX _)) _)
        (product_degree_bound_homogenization_degree_bounds_2 (product_degree_bound_homogenization_degree_bounds_2 (product_degree_bound_homogenization_degree_bounds_2 (product_degree_bound_homogenization_degree_bounds_2 (product_degree_bound_homogenization_degree_bounds_2 (pow_bounded_complexity_framework (hX _) _)
          (mv_poly_degree_prod _ _ fun f _ => hH (identity_in_set f))) (mv_poly_degree_prod _ _ fun f _ => product_degree_bound_homogenization_degree_bounds_2 (hX _) (hX _))) (hX _))
          (hX _)) (vgt_sum_finite _ _ fun f _ => product_degree_bound_homogenization_degree_bounds_2 (product_degree_bound_homogenization_degree_bounds_2 (hX _) (pow_bounded_complexity_framework (hX _) _)) (hH (residue_field_alg_instance f)))))
        (product_degree_bound_homogenization_degree_bounds_2 (hX _) (hH (iZ _))))
      nlinarith [Nat.mul_le_mul_right M hK1, Nat.mul_le_mul_right M hA, Nat.mul_le_mul_right M hc]
end bounded_height_framework.V.algebraic_independence_bounding.matrix_word_data
