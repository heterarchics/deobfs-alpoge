module
public import Proofs.witt_vector_polynomials_2
public import Proofs.graded_ideal_witt_constructions
public import Proofs.witt_vector_evaluation
public import Proofs.witt_vector_variables

@[expose] public section

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.height_bound_implications.derivation_on_polynomial_ring.ghost_component_valuation_bounds
open entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework.height_bound_implications.shift_invariance_bounds

theorem coeff_nonzero_divisibility {p : ℕ} [Fact p.Prime] {R σ : Type} [CommRing R] [CharP R p] (k : ℕ)
    (Y : MvPolynomial σ R) {J : σ →₀ ℕ} (h : (Y ^ p ^ k).coeff J ≠ 0) : ∃ m, J = p ^ k • m := by
  classical
  rw [Y.as_sum, sum_pow_char_pow] at h
  simp only [monomial_pow, coeff_sum, coeff_monomial] at h
  obtain ⟨m, -, hm⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  by_cases e : p ^ k • m = J
  · exact ⟨m, e.symm⟩
  · exact absurd (if_neg e) hm

theorem submodule_mul_monotone_ghost_component_valuation_bounds {R A : Type} [CommRing R] [CommRing A] [Algebra R A] {M N P Q : Submodule R A}
    (h₁ : M ≤ P) (h₂ : N ≤ Q) : M * N ≤ P * Q :=
  Submodule.mul_le.2 fun _ hm _ hn => Submodule.mul_mem_mul (h₁ hm) (h₂ hn)

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {ι : Type}

theorem weight_one_nonneg (a : grid_index_type fun _ : ι => n) : 0 ≤ dual_vector_sum_formula p 1 a :=
  weighted_sum_nonneg_graded_ideal_witt_constructions (fun _ => zero_le_one) a

theorem power_identity_real (hn : 0 < n) (j : ℕ) :
    (p : ℝ) ^ (n - 1) * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) = (p : ℝ) ^ j := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have e : (p : ℝ) ^ n = (p : ℝ) ^ (n - 1) * p := by rw [← pow_succ, Nat.sub_add_cancel hn]
  rw [e, pow_succ, mul_div_assoc', div_eq_iff (mul_ne_zero (pow_ne_zero _ hp0) hp0)]
  ring

theorem ghost_component_lower_bound (hn : 0 < n) {m : grid_index_type fun _ : ι => n} (hm : m ≠ 0) :
    1 ≤ (p : ℝ) ^ (n - 1) * dual_vector_sum_formula p 1 m := by
  obtain ⟨v, boolean_component_weight⟩ : ∃ v, m v ≠ 0 := by
    by_contra h
    push_neg at h
    exact hm (Finsupp.ext h)
  have hle : Finsupp.single v 1 ≤ m := Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 boolean_component_weight)
  have hs : dual_vector_sum_formula p 1 (Finsupp.single v 1 : grid_index_type fun _ : ι => n) = (p : ℝ) ^ (v.1.2 + 1) / (p : ℝ) ^ n := by
    simp [dual_vector_sum_formula, Finsupp.weight_single, monomial_weight]
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  rw [← add_tsub_cancel_of_le hle, weighted_sum_additive_in_finsupp, hs, mul_add, power_identity_real hn]
  have h1 : (1 : ℝ) ≤ (p : ℝ) ^ v.1.2 := one_le_pow₀ hp1
  have h2 : 0 ≤ (p : ℝ) ^ (n - 1) * dual_vector_sum_formula p 1 (m - Finsupp.single v 1) :=
    mul_nonneg (pow_nonneg (by linarith) _) (weight_one_nonneg _)
  linarith

theorem ghost_component_bound_from_derivative [CharP K p] (hn : 0 < n) (Z : computable_with_exp_bound K fun _ : ι => n) {J : grid_index_type fun _ : ι => n}
    (left_kernel_of_one_minus_eps : J ≠ 0) (h : D p K J (Z ^ p ^ (n - 1)) ≠ 0) : 1 ≤ dual_vector_sum_formula p 1 J := by
  rw [D_eq_coeff, map_pow] at h
  obtain ⟨m, rfl⟩ := coeff_nonzero_divisibility (n - 1) _ h
  have hm : m ≠ 0 := by
    rintro rfl
    exact left_kernel_of_one_minus_eps (smul_zero _)
  have e : dual_vector_sum_formula p 1 (p ^ (n - 1) • m) = (p : ℝ) ^ (n - 1) * dual_vector_sum_formula p 1 m := by
    rw [dual_vector_sum_formula, map_nsmul, nsmul_eq_mul]
    push_cast
    rfl
  rw [e]
  exact ghost_component_lower_bound hn hm

theorem ghost_norm_monotone {γ γ' : ℝ} (h : γ ≤ γ') :
    weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K 1 γ ≤ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K 1 γ' :=
  fun _ hQ => mem_closed_sublevel_iff.2 fun a ha => (mem_closed_sublevel_iff.1 hQ a ha).trans h

theorem eval2_ghost_norm_bound {σ : Type} (φ : WittVector p K →+* computable_with_exp_bound K fun _ : ι => n)
    (hφ : ∀ a, φ a ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K 1 0) (x : σ → computable_with_exp_bound K fun _ : ι => n) {δ : ℝ} (hδ : 0 ≤ δ)
    (hx : ∀ l, x l ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K 1 δ) (F : MvPolynomial σ (WittVector p K)) :
    eval₂Hom φ x F ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K 1 (F.totalDegree * δ) := by
  classical
  have hsum : eval₂Hom φ x F = ∑ s ∈ F.support, eval₂Hom φ x (monomial s (F.coeff s)) := by
    conv_lhs => rw [F.as_sum]
    rw [map_sum]
  rw [hsum]
  refine Submodule.sum_mem _ fun s hs => ?_
  rw [eval₂Hom_monomial]
  have H_product_rule : ∀ t : Finset σ, (∏ i ∈ t, x i ^ s i) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K 1 (((∑ i ∈ t, s i : ℕ) : ℝ) * δ) := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      rw [Finset.prod_empty, Finset.sum_empty, Nat.cast_zero, zero_mul]
      simpa using hφ 1
    | insert i t hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi, Nat.cast_add, add_mul]
      exact mul_mem_valuation_set_graded_ideal_witt_constructions_2 (pow_mem_valuation_set_graded_ideal_witt_constructions_2 (hx i) (s i)) ih
  refine ghost_norm_monotone ?_ (mul_mem_valuation_set_graded_ideal_witt_constructions_2 (hφ (F.coeff s)) (H_product_rule s.support))
  rw [zero_add]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (le_totalDegree hs)) hδ

theorem constant_coeff_ghost_bound [CharP K p] (hn : 0 < n) (F : MvPolynomial ι (WittVector p K)) {c : ℕ}
    (hF : F.totalDegree ≤ c) :
    (witt_eval_hom_witt_vector_polynomial_idioms p K (teichm_ller_lift p (fun _ : ι => n) K) F).coeff 0 ^ p ^ (n - 1) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K 1 c := by
  classical
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hx : ∀ l, WittVector.constantCoeff (teichm_ller_lift p (fun _ : ι => n) K l) ∈
      weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K 1 ((p : ℝ) ^ (0 + 1) / (p : ℝ) ^ n) := fun l => by
    refine mem_closed_sublevel_iff.2 fun a ha => ?_
    rw [show WittVector.constantCoeff (teichm_ller_lift p (fun _ : ι => n) K l) = (teichm_ller_lift p (fun _ : ι => n) K l).coeff 0 from rfl,
      variable_filtration_witt_coefficient.artin_schreier_polynomial_coeff (h := hn), support_X, Finset.mem_singleton] at ha
    subst ha
    rw [dual_vector_sum_formula, Finsupp.weight_single]
    simp [monomial_weight, variable_filtration_witt_coefficient.mk_variable]
  have hφ : ∀ a, (WittVector.constantCoeff.comp (WittVector.map (algebraMap K (computable_with_exp_bound K fun _ : ι => n)))) a ∈
      weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K 1 0 := fun a => by
    refine mem_closed_sublevel_iff.2 fun m hm => ?_
    rw [RingHom.comp_apply, show ∀ y : WittVector p (computable_with_exp_bound K fun _ : ι => n), WittVector.constantCoeff y = y.coeff 0
      from fun _ => rfl, WittVector.map_coeff, MvPolynomial.algebraMap_eq, mem_support_iff, coeff_C] at hm
    split_ifs at hm with h0
    · subst h0
      simp [dual_vector_sum_formula]
    · exact absurd rfl hm
  have hF' := eval2_ghost_norm_bound _ hφ _ (by positivity) hx F
  rw [← comp_eval₂Hom] at hF'
  refine ghost_norm_monotone ?_ (pow_mem_valuation_set_graded_ideal_witt_constructions_2 hF' (p ^ (n - 1)))
  rw [Nat.cast_pow, mul_left_comm, power_identity_real hn 0, pow_zero, mul_one]
  exact_mod_cast hF

variable [Fintype ι] [DecidableEq ι]

theorem mul_mem_span_mul_ball_add {N : Submodule K (computable_with_exp_bound K fun _ : ι => n)} {x y : computable_with_exp_bound K fun _ : ι => n} {γ δ : ℝ}
    (hx : x ∈ N * weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K 1 γ) (hy : y ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K 1 δ) :
    x * y ∈ N * weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K 1 (γ + δ) := by
  have h := Submodule.mul_mem_mul hx hy
  rw [mul_assoc] at h
  exact submodule_mul_monotone_ghost_component_valuation_bounds le_rfl (Submodule.mul_le.2 fun a ha b hb => mul_mem_valuation_set_graded_ideal_witt_constructions_2 ha hb) h

theorem mem_span_mul_smul_mem {s t x : computable_with_exp_bound K fun _ : ι => n} {M : Submodule K (computable_with_exp_bound K fun _ : ι => n)}
    (hx : x ∈ Submodule.span K {s} * M) : t * x ∈ Submodule.span K {t * s} * M := by
  have h := Submodule.mul_mem_mul (Submodule.mem_span_singleton_self t) hx
  rwa [← mul_assoc, Submodule.span_mul_span, Set.singleton_mul_singleton] at h

theorem mem_ball_subset_span_one_mul_ball {y : computable_with_exp_bound K fun _ : ι => n} {γ : ℝ} (hy : y ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K 1 γ) :
    y ∈ Submodule.span K {(1 : computable_with_exp_bound K fun _ : ι => n)} * weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K 1 γ := by
  have h := Submodule.mul_mem_mul (Submodule.mem_span_singleton_self (1 : computable_with_exp_bound K fun _ : ι => n)) hy
  rwa [one_mul] at h

theorem span_mul_valuation_inequality {s t : computable_with_exp_bound K fun _ : ι => n} {γ δ : ℝ} (ht : t ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K 1 δ) :
    Submodule.span K {s * t} * weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K 1 γ ≤
      Submodule.span K {s} * weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K 1 (δ + γ) := by
  rw [← Set.singleton_mul_singleton, ← Submodule.span_mul_span, mul_assoc]
  exact submodule_mul_monotone_ghost_component_valuation_bounds le_rfl (Submodule.mul_le.2 fun a ha b hb =>
    mul_mem_valuation_set_graded_ideal_witt_constructions_2 ((Submodule.span_le.2 (Set.singleton_subset_iff.2 ht)) ha) hb)

variable {g : computable_with_exp_bound K fun _ : ι => n} {c : ℕ}

theorem deriv_pow_mem_span_mul_ball (hg : g ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K 1 c)
    (hD : ∀ J : grid_index_type fun _ : ι => n, J ≠ 0 → D p K J g ≠ 0 → 1 ≤ dual_vector_sum_formula p 1 J) :
    ∀ (N k : ℕ) (I : grid_index_type fun _ : ι => n), k ≤ N → dual_vector_sum_formula p 1 I < k + 1 →
      D p K I (g ^ N) ∈ Submodule.span K {g ^ (N - k)} * weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K 1 (c * k) := by
  intro N
  induction N with
  | zero =>
    intro k I hk _
    obtain rfl : k = 0 := by omega
    rw [pow_zero, Nat.cast_zero, mul_zero]
    have h1 : (1 : computable_with_exp_bound K fun _ : ι => n) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K 1 0 := by simpa using pow_mem_valuation_set_graded_ideal_witt_constructions_2 hg 0
    exact mem_ball_subset_span_one_mul_ball (ghost_norm_monotone (sub_le_self _ (weight_one_nonneg I)) (derivative_mem_valuation_set_graded_ideal_witt_constructions_2 I h1))
  | succ N ih =>
    intro k I hk hI
    rw [pow_succ', hasse_derivative_mul]
    refine Submodule.sum_mem _ fun q hq => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
    have total_coeff_degree : dual_vector_sum_formula p 1 I = dual_vector_sum_formula p 1 q.1 + dual_vector_sum_formula p 1 q.2 := by rw [← hq, weighted_sum_additive_in_finsupp]
    by_cases h0 : q.1 = 0
    · have h2 : q.2 = I := by rw [← hq, h0, zero_add]
      rw [h0, h2, diameter_zero, Module.End.one_apply]
      rcases Nat.lt_or_ge k (N + 1) with hk' | hk'
      · have h3 := mem_span_mul_smul_mem     (t := g) (ih k I (by omega) hI)
        rwa [← pow_succ', show N - k + 1 = N + 1 - k by omega] at h3
      · obtain rfl : k = N + 1 := by omega
        rw [Nat.sub_self, pow_zero]
        refine mem_ball_subset_span_one_mul_ball         (ghost_norm_monotone ?_ (mul_mem_valuation_set_graded_ideal_witt_constructions_2 hg (derivative_mem_valuation_set_graded_ideal_witt_constructions_2 I (pow_mem_valuation_set_graded_ideal_witt_constructions_2 hg N))))
        have := weight_one_nonneg        (p := p) I
        push_cast
        nlinarith
    · by_cases hz : D p K q.1 g = 0
      · rw [hz, zero_mul]
        exact Submodule.zero_mem _
      · have h1 := hD q.1 h0 hz
        have h2 := weight_one_nonneg (p := p) q.2
        have from_membership : 1 ≤ k := by
          have : (0 : ℝ) < k := by linarith
          have : 0 < k := by exact_mod_cast this
          omega
        have hI2 : dual_vector_sum_formula p 1 q.2 < ((k - 1 : ℕ) : ℝ) + 1 := by
          rw [Nat.cast_sub from_membership, Nat.cast_one]
          linarith
        have h4 := ih (k - 1) q.2 (by omega) hI2
        rw [show N - (k - 1) = N + 1 - k by omega] at h4
        have h5 := mul_mem_span_mul_ball_add h4 (derivative_mem_valuation_set_graded_ideal_witt_constructions_2 q.1 hg)
        have hle : (c : ℝ) * ((k - 1 : ℕ) : ℝ) + ((c : ℝ) - dual_vector_sum_formula p 1 q.1) ≤ c * k := by
          rw [Nat.cast_sub from_membership, Nat.cast_one]
          linarith [show (c : ℝ) * ((k : ℝ) - 1) = c * k - c by ring]
        rw [mul_comm (D p K q.1 g)]
        exact submodule_mul_monotone_ghost_component_valuation_bounds le_rfl (ghost_norm_monotone hle) h5

theorem deriv_pow_add_mul_mem_span_mul_ball (hg : g ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K 1 c)
    (hD : ∀ J : grid_index_type fun _ : ι => n, J ≠ 0 → D p K J g ≠ 0 → 1 ≤ dual_vector_sum_formula p 1 J) (a e : ℕ) (b : ℝ)
    {A : computable_with_exp_bound K fun _ : ι => n} (hA : A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K 1 b) (I : grid_index_type fun _ : ι => n)
    (hI : dual_vector_sum_formula p 1 I < e) :
    D p K I (g ^ (a + e) * A) ∈ Submodule.span K {g ^ a} * weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K 1 (b + c * e) := by
  obtain ⟨k, rfl⟩ : ∃ k, e = k + 1 := by
    have h0 : (0 : ℝ) < e := lt_of_le_of_lt (weight_one_nonneg I) hI
    have : 0 < e := by exact_mod_cast h0
    exact ⟨e - 1, by omega⟩
  rw [hasse_derivative_mul]
  refine Submodule.sum_mem _ fun q hq => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
  have total_coeff_degree : dual_vector_sum_formula p 1 I = dual_vector_sum_formula p 1 q.1 + dual_vector_sum_formula p 1 q.2 := by rw [← hq, weighted_sum_additive_in_finsupp]
  have h0 := weight_one_nonneg (p := p) q.2
  have integral_valued_implies_bounded_denominator : dual_vector_sum_formula p 1 q.1 < k + 1 := by push_cast at hI; linarith
  have h1 := deriv_pow_mem_span_mul_ball hg hD (a + (k + 1)) k q.1 (by omega) integral_valued_implies_bounded_denominator
  rw [show a + (k + 1) - k = a + 1 by omega, pow_succ] at h1
  have h3 := mul_mem_span_mul_ball_add (span_mul_valuation_inequality hg h1) (derivative_mem_valuation_set_graded_ideal_witt_constructions_2 q.2 hA)
  refine submodule_mul_monotone_ghost_component_valuation_bounds le_rfl (ghost_norm_monotone ?_) h3
  push_cast
  linarith [show (c : ℝ) * ((k : ℝ) + 1) = c * k + c by ring]

theorem pow_mul_deriv_mem_span_deriv_mul_ball (hg : g ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K 1 c)
    (hD : ∀ J : grid_index_type fun _ : ι => n, J ≠ 0 → D p K J g ≠ 0 → 1 ≤ dual_vector_sum_formula p 1 J) (A : computable_with_exp_bound K fun _ : ι => n) :
    ∀ (e : ℕ) (I : grid_index_type fun _ : ι => n), dual_vector_sum_formula p 1 I < e →
      g ^ e * D p K I A ∈ Submodule.span K {x | ∃ I', dual_vector_sum_formula p 1 I' ≤ dual_vector_sum_formula p 1 I ∧ x = D p K I' (g * A)} *
        weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K 1 (c * e) := by
  intro e
  induction e with
  | zero =>
    intro I hI
    exact absurd hI (not_lt.2 (by rw [Nat.cast_zero]; exact weight_one_nonneg (p := p) I))
  | succ e ih =>
    intro I hI
    have key := hasse_derivative_mul (p := p) I g A
    have hmem : ((0 : grid_index_type fun _ : ι => n), I) ∈ Finset.HasAntidiagonal.antidiagonal I :=
      Finset.HasAntidiagonal.mem_antidiagonal.2 (zero_add I)
    rw [← Finset.add_sum_erase _ _ hmem] at key
    dsimp only at key
    rw [diameter_zero, Module.End.one_apply] at key
    have h_prod_bound := eq_sub_of_add_eq key.symm
    rw [pow_succ, mul_assoc, h_prod_bound, mul_sub, Finset.mul_sum]
    refine Submodule.sub_mem _ ?_ (Submodule.sum_mem _ fun q hq => ?_)
    · rw [mul_comm (g ^ e)]
      refine Submodule.mul_mem_mul (Submodule.subset_span (show D p K I (g * A) ∈
        {x | ∃ I', dual_vector_sum_formula p 1 I' ≤ dual_vector_sum_formula p 1 I ∧ x = D p K I' (g * A)} from ⟨I, le_rfl, rfl⟩)) (ghost_norm_monotone ?_ (pow_mem_valuation_set_graded_ideal_witt_constructions_2 hg e))
      push_cast
      nlinarith
    · obtain ⟨kernel_nonzero, hq⟩ := Finset.mem_erase.1 hq
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
      have total_coeff_degree : dual_vector_sum_formula p 1 I = dual_vector_sum_formula p 1 q.1 + dual_vector_sum_formula p 1 q.2 := by rw [← hq, weighted_sum_additive_in_finsupp]
      have h0 : q.1 ≠ 0 := by
        intro h
        apply kernel_nonzero
        have h2 : q.2 = I := by rw [← hq, h, zero_add]
        exact Prod.ext h h2
      by_cases hz : D p K q.1 g = 0
      · rw [hz, zero_mul, mul_zero]
        exact Submodule.zero_mem _
      · have h1 := hD q.1 h0 hz
        have h4 := ih q.2 (by push_cast at hI; linarith)
        have h5 : Submodule.span K {x | ∃ I', dual_vector_sum_formula p 1 I' ≤ dual_vector_sum_formula p 1 q.2 ∧ x = D p K I' (g * A)} ≤
            Submodule.span K {x | ∃ I', dual_vector_sum_formula p 1 I' ≤ dual_vector_sum_formula p 1 I ∧ x = D p K I' (g * A)} :=
          Submodule.span_mono fun x ⟨I', hI', hx⟩ => ⟨I', by linarith, hx⟩
        rw [show g ^ e * (D p K q.1 g * D p K q.2 A) = (g ^ e * D p K q.2 A) * D p K q.1 g by ring]
        refine submodule_mul_monotone_ghost_component_valuation_bounds le_rfl (ghost_norm_monotone ?_)
          (mul_mem_span_mul_ball_add (submodule_mul_monotone_ghost_component_valuation_bounds h5 le_rfl h4) (derivative_mem_valuation_set_graded_ideal_witt_constructions_2 q.1 hg))
        push_cast
        linarith [show (c : ℝ) * ((e : ℝ) + 1) = c * e + c by ring]

end
end bounded_height_framework.height_bound_implications.derivation_on_polynomial_ring.ghost_component_valuation_bounds

open bounded_height_framework.height_bound_implications.derivation_on_polynomial_ring.ghost_component_valuation_bounds entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions in
theorem bounded_height_framework.height_bound_implications.derivation_on_polynomial_ring.witt_vector_differential_divisibility_instance : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ),
    bounded_height_framework.height_bound_implications.shift_invariance_bounds.witt_differential_divisibility p K n := by
  intro p _ K _ _ n ι _ F c e A I hn hF hI g
  classical
  have hg : g ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K 1 c := constant_coeff_ghost_bound hn F hF
  have hD : ∀ J : grid_index_type fun _ : ι => n, J ≠ 0 → D p K J g ≠ 0 → 1 ≤ dual_vector_sum_formula p 1 J :=
    fun J left_kernel_of_one_minus_eps h => ghost_component_bound_from_derivative hn _ left_kernel_of_one_minus_eps h
  refine ⟨?_, fun a b hA => deriv_pow_add_mul_mem_span_mul_ball hg hD a e b hA I hI⟩
  have h := pow_mul_deriv_mem_span_deriv_mul_ball hg hD A e I hI
  rwa [← Nat.cast_mul] at h
