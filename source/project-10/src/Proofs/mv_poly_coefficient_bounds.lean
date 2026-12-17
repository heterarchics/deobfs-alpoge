module
public import Proofs.local_embedding_approximation

@[expose] public section

noncomputable section
namespace bounded_height_framework.height_bound_implications.Loc
open MvPolynomial bounded_height_framework.height_bound_implications.Core

variable {γ ι : Type}

def loc_right_component (m : γ ⊕ ι →₀ ℕ) : ι →₀ ℕ :=
  Finsupp.comapDomain Sum.inr m (Set.injOn_of_injective Sum.inr_injective)

def loc_gamma_part_product [Fintype γ] (c : γ → ℤ) (m : γ ⊕ ι →₀ ℕ) : ℤ := ∏ g, c g ^ m (Sum.inl g)

def sum_abs_coeffs_bounded_complexity_framework {σ : Type} (F : MvPolynomial σ ℤ) : ℕ := ∑ m ∈ F.support, (F.coeff m).natAbs

def mv_poly_bound_Q {σ : Type} (F : MvPolynomial σ ℤ) (Q : ℕ) : ℕ := 2 * Q * (sum_abs_coeffs_bounded_complexity_framework F + 1)

def bound_degree_coeff (γ : Type) [Fintype γ] {σ : Type} (F : MvPolynomial σ ℤ) (Q : ℕ) : ℕ :=
  2 * Q * F.totalDegree * Fintype.card γ + 1

@[simp] theorem restrict_inr_eq (m : γ ⊕ ι →₀ ℕ) (i : ι) : loc_right_component m i = m (Sum.inr i) := rfl

theorem restrict_additive_local_embedding_approximation (m m' : γ ⊕ ι →₀ ℕ) : loc_right_component (m + m') = loc_right_component m + loc_right_component m' := by
  ext i; simp

theorem eval_monomial_local_embedding_approximation [Fintype γ] (c : γ → ℤ) (m : γ ⊕ ι →₀ ℕ) (r : ℤ) :
    mv_eval_with_integer_and_ring_vars c (X : ι → MvPolynomial ι ℤ) (monomial m r) = monomial (loc_right_component m) (r * loc_gamma_part_product c m) := by
  classical
  induction m using Finsupp.induction generalizing r with
  | zero =>
    have h0 : loc_right_component (0 : γ ⊕ ι →₀ ℕ) = 0 := by ext i; simp
    simp [mv_eval_with_integer_and_ring_vars, loc_gamma_part_product, h0]
  | single_add a b f _ _ ih =>
    rw [show monomial (Finsupp.single a b + f) r = X a ^ b * monomial f r by
      rw [X_pow_eq_monomial, monomial_mul, one_mul], map_mul, ih, map_pow, restrict_additive_local_embedding_approximation]
    have hw : loc_gamma_part_product c (Finsupp.single a b + f) = loc_gamma_part_product c (Finsupp.single a b) * loc_gamma_part_product c f := by
      simp only [loc_gamma_part_product, Finsupp.add_apply, pow_add, Finset.prod_mul_distrib]
    rw [hw]
    rcases a with g | i
    · have h1 : loc_right_component (Finsupp.single (Sum.inl g : γ ⊕ ι) b) = 0 := by ext i; simp
      have h2 : loc_gamma_part_product c (Finsupp.single (Sum.inl g : γ ⊕ ι) b) = c      g ^ b := by
        simp only [loc_gamma_part_product, Finsupp.single_apply, Sum.inl.injEq]
        rw [Finset.prod_eq_single g (fun g' _ h => by simp [Ne.symm h]) (by simp)]
        simp
      rw [h1, h2, zero_add]
      simp only [mv_eval_with_integer_and_ring_vars, coe_eval₂Hom, eval₂_X, Sum.elim_inl]
      rw [show ((c g : MvPolynomial ι ℤ)) ^ b = C (c g ^ b) by simp, C_mul_monomial]
      congr 1; ring
    · have h1 : loc_right_component (Finsupp.single (Sum.inr i : γ ⊕ ι) b) = Finsupp.single i b := by
        ext j; simp [Finsupp.single_apply]
      have h2 : loc_gamma_part_product c (Finsupp.single (Sum.inr i : γ ⊕ ι) b) = 1 := by
        simp [loc_gamma_part_product, Finsupp.single_apply]
      rw [h1, h2]
      simp only [mv_eval_with_integer_and_ring_vars, coe_eval₂Hom, eval₂_X, Sum.elim_inr]
      rw [X_pow_eq_monomial, monomial_mul]
      congr 1; ring

theorem eval_expand_support_local_embedding_approximation [Fintype γ] (c : γ → ℤ) (F : MvPolynomial (γ ⊕ ι) ℤ) :
    mv_eval_with_integer_and_ring_vars c (X : ι → MvPolynomial ι ℤ) F =
      ∑ m ∈ F.support, monomial (loc_right_component m) (F.coeff m * loc_gamma_part_product c m) := by
  conv_lhs => rw [F.as_sum]
  rw [map_sum]
  exact Finset.sum_congr rfl fun m _ => eval_monomial_local_embedding_approximation c m _

theorem restrict_total_degree_le (m : γ ⊕ ι →₀ ℕ) : ((loc_right_component m).sum fun _ e => e) ≤ m.sum fun _ e => e := by
  classical
  change ∑ i ∈ m.support.preimage Sum.inr (Set.injOn_of_injective Sum.inr_injective), m (Sum.inr i) ≤
    ∑ x ∈ m.support, m x
  rw [Finset.sum_preimage']
  exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

theorem finsupp_single_le_total_local_embedding_approximation {σ : Type} (m : σ →₀ ℕ) (v : σ) : m v ≤ m.sum fun _ e => e := by
  by_cases h : m v = 0
  · rw [h]; exact Nat.zero_le _
  · exact Finset.single_le_sum (f := fun v => m v) (fun _ _ => Nat.zero_le _) (Finsupp.mem_support_iff.2 h)

theorem eval_total_degree_le [Fintype γ] (c : γ → ℤ) (F : MvPolynomial (γ ⊕ ι) ℤ) :
    (mv_eval_with_integer_and_ring_vars c (X : ι → MvPolynomial ι ℤ) F).totalDegree ≤ F.totalDegree := by
  rw [eval_expand_support_local_embedding_approximation]
  refine (totalDegree_finset_sum _ _).trans (Finset.sup_le fun m hm => ?_)
  exact (totalDegree_monomial_le _ _).trans ((restrict_total_degree_le m).trans (le_totalDegree hm))

theorem eval_coeff_bound_real [Fintype γ] (c : γ → ℤ) {F : MvPolynomial (γ ⊕ ι) ℤ} {m : γ ⊕ ι →₀ ℕ}
    (hm : m ∈ F.support) :
    |(loc_gamma_part_product c m : ℝ)| ≤ ∏ g, max 1 |(c g : ℝ)| ^ F.totalDegree := by
  rw [loc_gamma_part_product, Int.cast_prod, Finset.abs_prod]
  gcongr with g
  rw [Int.cast_pow, abs_pow]
  calc |(c g : ℝ)| ^ m (Sum.inl g) ≤ max 1 |(c g : ℝ)| ^ m (Sum.inl g) :=
        pow_le_pow_left₀ (abs_nonneg _) (le_max_right _ _) _
    _ ≤ max 1 |(c g : ℝ)| ^ F.totalDegree :=
        pow_le_pow_right₀ (le_max_left _ _) ((finsupp_single_le_total_local_embedding_approximation m _).trans (le_totalDegree hm))

theorem eval_coeff_bound_with_norm [Fintype γ] (c : γ → ℤ) (F : MvPolynomial (γ ⊕ ι) ℤ) (a : ι →₀ ℕ) :
    |((mv_eval_with_integer_and_ring_vars c (X : ι → MvPolynomial ι ℤ) F).coeff a : ℝ)| ≤
      (sum_abs_coeffs_bounded_complexity_framework F : ℝ) * ∏ g, max 1 |(c g : ℝ)| ^ F.totalDegree := by
  classical
  rw [eval_expand_support_local_embedding_approximation, coeff_sum, Int.cast_sum, sum_abs_coeffs_bounded_complexity_framework, Nat.cast_sum, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m hm => ?_)
  rw [coeff_monomial]
  split_ifs
  · rw [Int.cast_mul, abs_mul, Nat.cast_natAbs, Int.cast_abs]
    exact mul_le_mul_of_nonneg_left (eval_coeff_bound_real c hm) (abs_nonneg _)
  · simp only [Int.cast_zero, abs_zero]
    positivity

theorem eval_coeff_padic_bound [Fintype γ] (c : γ → ℤ) (F : MvPolynomial (γ ⊕ ι) ℤ) (a : ι →₀ ℕ) :
    negation_vector ((mv_eval_with_integer_and_ring_vars c (X : ι → MvPolynomial ι ℤ) F).coeff a) ≤
      (sum_abs_coeffs_bounded_complexity_framework F : ℝ) + F.totalDegree * ∑ g, negation_vector (c g) := by
  set P := ∏ g, max 1 |(c g : ℝ)| ^ F.totalDegree with hP
  have hP1 : 1 ≤ P := Finset.prod_induction _ (fun t : ℝ => 1 ≤ t)
    (fun _ _ ha hb => one_le_mul_of_one_le_of_one_le ha hb) le_rfl fun g _ => one_le_pow₀ (le_max_left _ _)
  have hL : (0 : ℝ) ≤ sum_abs_coeffs_bounded_complexity_framework F := Nat.cast_nonneg _
  have hmax : max 1 |((mv_eval_with_integer_and_ring_vars c (X : ι → MvPolynomial ι ℤ) F).coeff a : ℝ)| ≤ (sum_abs_coeffs_bounded_complexity_framework F + 1) * P := by
    refine max_le (by nlinarith) ((eval_coeff_bound_with_norm c F a).trans ?_)
    nlinarith
  have hpos : (0 : ℝ) < sum_abs_coeffs_bounded_complexity_framework F + 1 := by linarith
  calc negation_vector ((mv_eval_with_integer_and_ring_vars c (X : ι → MvPolynomial ι ℤ) F).coeff a)
      ≤ Real.log ((sum_abs_coeffs_bounded_complexity_framework F + 1) * P) :=
        Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) hmax
    _ = Real.log (sum_abs_coeffs_bounded_complexity_framework F + 1) + F.totalDegree * ∑ g, negation_vector (c g) := by
        rw [Real.log_mul hpos.ne' (by linarith), hP, Real.log_prod (fun g _ =>
          (pow_pos (lt_of_lt_of_le one_pos (le_max_left _ _)) _).ne'), Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [Real.log_pow, negation_vector]
    _ ≤ (sum_abs_coeffs_bounded_complexity_framework F : ℝ) + F.totalDegree * ∑ g, negation_vector (c g) := by
        have := Real.log_le_sub_one_of_pos hpos
        linarith

private theorem valuation_nonneg_witt_vector_weight_filtration (z : ℤ) : 0 ≤ negation_vector z := Real.log_nonneg (le_max_left _ _)

theorem eval_height_bound_local_embedding_approximation [Fintype γ] (F : MvPolynomial (γ ⊕ ι) ℤ) (Q : ℕ) (J : ℝ) (c : γ → ℤ)
    (left_kernel_of_one_minus_eps : (mv_poly_bound_Q F Q : ℝ) ≤ J) (hc : ∀ g, (bound_degree_coeff γ F Q : ℝ) * negation_vector (c g) ≤ J) :
    height_bound_algebraic_independence F.totalDegree Q J (mv_eval_with_integer_and_ring_vars c MvPolynomial.X F) := by
  refine ⟨eval_total_degree_le c F, fun a => ?_⟩
  have hQ : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
  have hd : (0 : ℝ) ≤ F.totalDegree := Nat.cast_nonneg _
  have hS : (0 : ℝ) ≤ ∑ g, negation_vector (c g) := Finset.sum_nonneg fun g _ => valuation_nonneg_witt_vector_weight_filtration _
  have hstart : 2 * Q * ((sum_abs_coeffs_bounded_complexity_framework F : ℝ) + 1) ≤ J := by
    simpa [mv_poly_bound_Q] using left_kernel_of_one_minus_eps
  have embed_extended_into_augmented : 2 * Q * F.totalDegree * ∑ g, negation_vector (c g) ≤ J := by
    rcases Nat.eq_zero_or_pos (Fintype.card γ) with hn | hn
    · rw [Fintype.card_eq_zero_iff] at hn
      simp only [Finset.univ_eq_empty, Finset.sum_empty, mul_zero]
      nlinarith
    · have hn' : (0 : ℝ) < Fintype.card γ := Nat.cast_pos.2 hn
      have hsum : ∑ g, (2 * Q * F.totalDegree * Fintype.card γ : ℝ) * negation_vector (c g) ≤ ∑ _g : γ, J := by
        refine Finset.sum_le_sum fun g _ => ?_
        have h1 := hc g
        simp only [bound_degree_coeff, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at h1
        nlinarith [valuation_nonneg_witt_vector_weight_filtration (c g)]
      rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
      nlinarith
  have h := eval_coeff_padic_bound c F a
  calc (Q : ℝ) * negation_vector ((mv_eval_with_integer_and_ring_vars c MvPolynomial.X F).coeff a)
      ≤ Q * ((sum_abs_coeffs_bounded_complexity_framework F : ℝ) + F.totalDegree * ∑ g, negation_vector (c g)) :=
        mul_le_mul_of_nonneg_left h hQ
    _ ≤ J := by nlinarith

end bounded_height_framework.height_bound_implications.Loc

theorem bounded_height_framework.height_bound_implications.Loc.main_result_polynomial_height_growth_bound : bounded_height_framework.height_bound_implications.Loc.polynomial_height_growth_bound := fun γ _ _ F =>
  ⟨F.totalDegree, fun Q => ⟨bounded_height_framework.height_bound_implications.Loc.mv_poly_bound_Q F Q, bounded_height_framework.height_bound_implications.Loc.bound_degree_coeff γ F Q,
    fun J c left_kernel_of_one_minus_eps hc => bounded_height_framework.height_bound_implications.Loc.eval_height_bound_local_embedding_approximation F Q J c left_kernel_of_one_minus_eps hc⟩⟩
