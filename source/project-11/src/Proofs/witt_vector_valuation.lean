import Proofs.bounded_weight_finset
import Proofs.witt_vector_evaluation_3
import Proofs.witt_vector_variables

open scoped BigOperators
noncomputable section

namespace multivariate_polynomial_homogeneous.witt_vector_filtered_ring

open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {ι : Type}

private theorem frobenius_coefficient_divisibility_witt_vector_filtered_ring {R σ : Type} [CommRing R] [CharP R p]
    (k : ℕ) (Y : MvPolynomial σ R) {J : σ →₀ ℕ} (h : (Y ^ p ^ k).coeff J ≠ 0) :
    ∃ m, J = p ^ k • m := by
  classical
  rw [Y.as_sum, sum_pow_char_pow] at h
  simp only [monomial_pow, coeff_sum, coeff_monomial] at h
  obtain ⟨m, -, hm⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨m, (ite_ne_right_iff.1 hm).1.symm⟩

private theorem pow_mul_div_pow_eq_one (hn : 0 < n) :
    (p : ℝ) ^ (n - 1) * ((p : ℝ) / (p : ℝ) ^ n) = 1 := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [← Nat.sub_add_cancel hn, pow_succ, Nat.add_sub_cancel]
  field_simp

private theorem weight_one_nonneg (I : grid_index_type fun _ : ι => n) : 0 ≤ field_extension_degree p 1 I :=
  finsupp_nonneg_degree_nonneg (fun _ => zero_le_one) I

private theorem valuation_ge_one_for_nonzero (hn : 0 < n) {m : grid_index_type fun _ : ι => n} (hm : m ≠ 0) :
    1 ≤ (p : ℝ) ^ (n - 1) * field_extension_degree p 1 m := by
  have hw : 1 ≤ weight_of_element p m := by
    obtain ⟨v, boolean_component_weight⟩ := Finsupp.ne_iff.1 hm
    calc 1 ≤ p ^ v.1.2 * m v := Nat.one_le_iff_ne_zero.2
          (mul_ne_zero (pow_ne_zero _ (Fact.out : p.Prime).ne_zero) boolean_component_weight)
      _ ≤ weight_of_element p m := by
        rw [weight_of_element, Finsupp.weight_apply, mul_comm]
        exact Finset.single_le_sum (f := fun v ↦ m v • p ^ v.1.2) (fun _ _ ↦ Nat.zero_le _)
          (Finsupp.mem_support_iff.2 boolean_component_weight)
  rw [norm_equals_weight_times_p_ratio, mul_left_comm, pow_mul_div_pow_eq_one hn, mul_one]
  exact_mod_cast hw

private theorem derivative_valuation_bound_witt_vector_filtered_ring [CharP K p] (hn : 0 < n) (Z : computable_with_exp_bound K fun _ : ι => n)
    {J : grid_index_type fun _ : ι => n} (left_kernel_of_one_minus_eps : J ≠ 0) (h : D p K J (Z ^ p ^ (n - 1)) ≠ 0) :
    1 ≤ field_extension_degree p 1 J := by
  rw [D_eq_coeff, map_pow] at h
  obtain ⟨m, rfl⟩ := frobenius_coefficient_divisibility_witt_vector_filtered_ring (n - 1) _ h
  have hm : m ≠ 0 := by
    rintro rfl
    exact left_kernel_of_one_minus_eps (smul_zero _)
  have e : field_extension_degree p 1 (p ^ (n - 1) • m) = (p : ℝ) ^ (n - 1) * field_extension_degree p 1 m := by
    rw [field_extension_degree, map_nsmul, nsmul_eq_mul]
    push_cast
    rfl
  rw [e]
  exact valuation_ge_one_for_nonzero hn hm

private theorem eval2_hom_preserves_ideal_bound {σ : Type} (φ : WittVector p K →+* computable_with_exp_bound K fun _ : ι => n)
    (hφ : ∀ a, φ a ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K 1 0) (x : σ → computable_with_exp_bound K fun _ : ι => n) {δ : ℝ}
    (hδ : 0 ≤ δ) (hx : ∀ l, x l ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K 1 δ)
    (F : MvPolynomial σ (WittVector p K)) :
    eval₂Hom φ x F ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K 1 (F.totalDegree * δ) := by
  classical
  have hsum : eval₂Hom φ x F = ∑ s ∈ F.support, eval₂Hom φ x (monomial s (F.coeff s)) := by
    conv_lhs => rw [F.as_sum]
    exact map_sum _ _ _
  rw [hsum]
  refine Submodule.sum_mem _ fun s hs ↦ ?_
  rw [eval₂Hom_monomial]
  have H_product_rule : ∀ t : Finset σ,
      ∏ i ∈ t, x i ^ s i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K 1 ((∑ i ∈ t, s i : ℕ) * δ) := by
    intro t
    induction t using Finset.induction_on with
    | empty => simpa using hφ 1
    | insert i t hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi, Nat.cast_add, add_mul]
      exact mul_mem_valuation_set_graded_ideal_witt_constructions_2 (pow_mem_valuation_set_graded_ideal_witt_constructions_2 (hx i) (s i)) ih
  refine ball_monotone_inclusion ?_ (mul_mem_valuation_set_graded_ideal_witt_constructions_2 (hφ (F.coeff s)) (H_product_rule s.support))
  rw [zero_add]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (le_totalDegree hs)) hδ

private theorem coeff_zero_pow_in_ideal [CharP K p] (hn : 0 < n)
    (F : MvPolynomial ι (WittVector p K)) {c : ℕ} (hF : F.totalDegree ≤ c) :
    (number_field_height_closure.witt_eval_hom_number_field_height_closure p K (teichm_ller_lift p (fun _ : ι => n) K) F).coeff 0 ^ p ^ (n - 1) ∈
      weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K 1 c := by
  classical
  have hx : ∀ l, WittVector.constantCoeff (teichm_ller_lift p (fun _ : ι => n) K l) ∈
      weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K 1 ((p : ℝ) / (p : ℝ) ^ n) := fun l ↦ by
    refine mem_closed_sublevel_iff.2 fun a ha ↦ ?_
    rw [show WittVector.constantCoeff (teichm_ller_lift p (fun _ : ι => n) K l) =
        (teichm_ller_lift p (fun _ : ι => n) K l).coeff 0 from rfl,
      variable_filtration_witt_coefficient.artin_schreier_polynomial_coeff (h := hn), support_X, Finset.mem_singleton] at ha
    subst ha
    rw [field_extension_degree, Finsupp.weight_single]
    simp [monomial_weight, variable_filtration_witt_coefficient.mk_variable]
  have hφ : ∀ a, (WittVector.constantCoeff.comp
      (WittVector.map (algebraMap K (computable_with_exp_bound K fun _ : ι => n)))) a ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K 1 0 :=
    fun a ↦ by
      refine mem_closed_sublevel_iff.2 fun m hm ↦ ?_
      rw [RingHom.comp_apply, show ∀ y : WittVector p (computable_with_exp_bound K fun _ : ι => n),
          WittVector.constantCoeff y = y.coeff 0 from fun _ ↦ rfl, WittVector.map_coeff,
        MvPolynomial.algebraMap_eq] at hm
      simp [constant_polynomial_support hm, valuation_of_zero_valuation_filtration_graded_ring]
  have hF' := eval2_hom_preserves_ideal_bound _ hφ _ (by positivity) hx F
  rw [← comp_eval₂Hom] at hF'
  refine ball_monotone_inclusion ?_ (pow_mem_valuation_set_graded_ideal_witt_constructions_2 hF' (p ^ (n - 1)))
  rw [Nat.cast_pow, mul_left_comm, pow_mul_div_pow_eq_one hn, mul_one]
  exact_mod_cast hF

private theorem submodule_ideal_mul_add {N : Submodule K (computable_with_exp_bound K fun _ : ι => n)} {x y : computable_with_exp_bound K fun _ : ι => n}
    {γ δ : ℝ} (hx : x ∈ N * weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K 1 γ)
    (hy : y ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K 1 δ) :
    x * y ∈ N * weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K 1 (γ + δ) := by
  have h := Submodule.mul_mem_mul hx hy
  rw [mul_assoc] at h
  exact mul_le_mul' le_rfl (Submodule.mul_le.2 fun _ ha _ hb ↦ mul_mem_valuation_set_graded_ideal_witt_constructions_2 ha hb) h

omit [Fact p.Prime] in
private theorem element_in_span_one_ideal {y : computable_with_exp_bound K fun _ : ι => n} {γ : ℝ}
    (hy : y ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K 1 γ) :
    y ∈ Submodule.span K {(1 : computable_with_exp_bound K fun _ : ι => n)} * weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K 1 γ := by
  rwa [← Submodule.one_eq_span, one_mul]

variable [Finite ι] {g : computable_with_exp_bound K fun _ : ι => n} {c : ℕ}

private theorem divided_power_operator_power_in_span (hg : g ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K 1 c)
    (hD : ∀ J : grid_index_type fun _ : ι => n, J ≠ 0 → D p K J g ≠ 0 → 1 ≤ field_extension_degree p 1 J) :
    ∀ (N k : ℕ) (I : grid_index_type fun _ : ι => n), k ≤ N → field_extension_degree p 1 I < k + 1 →
      D p K I (g ^ N) ∈ Submodule.span K {g ^ (N - k)} * weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K 1 (c * k) := by
  classical
  have := Fintype.ofFinite ι
  intro N
  induction N with
  | zero =>
    intro k I hk _
    obtain rfl : k = 0 := by omega
    rw [pow_zero, Nat.cast_zero, mul_zero]
    exact element_in_span_one_ideal (ball_monotone_inclusion (sub_le_self _ (weight_one_nonneg I))
      (derivative_mem_valuation_set_graded_ideal_witt_constructions_2 I (one_in_filtered_module_at_zero le_rfl)))
  | succ N ih =>
    intro k I hk hI
    rw [pow_succ', hasse_derivative_mul]
    refine Submodule.sum_mem _ fun q hq ↦ ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
    have total_coeff_degree : field_extension_degree p 1 I = field_extension_degree p 1 q.1 + field_extension_degree p 1 q.2 := by rw [← hq, weighted_sum_additive_in_finsupp]
    by_cases h0 : q.1 = 0
    · have h2 : q.2 = I := by rw [← hq, h0, zero_add]
      rw [h0, h2, diameter_zero, Module.End.one_apply]
      rcases Nat.lt_or_ge k (N + 1) with hk' | hk'
      · have h3 := Submodule.mul_mem_mul (Submodule.mem_span_singleton_self g)
          (ih k I (by omega) hI)
        rwa [← mul_assoc, Submodule.span_mul_span, Set.singleton_mul_singleton, ← pow_succ',
          show N - k + 1 = N + 1 - k by omega] at h3
      · obtain rfl : k = N + 1 := by omega
        rw [Nat.sub_self, pow_zero]
        refine element_in_span_one_ideal         (ball_monotone_inclusion ?_ (mul_mem_valuation_set_graded_ideal_witt_constructions_2 hg (derivative_mem_valuation_set_graded_ideal_witt_constructions_2 I (pow_mem_valuation_set_graded_ideal_witt_constructions_2 hg N))))
        have := weight_one_nonneg        (p := p) I
        push_cast
        nlinarith
    · by_cases hz : D p K q.1 g = 0
      · rw [hz, zero_mul]
        exact Submodule.zero_mem _
      have h1 := hD q.1 h0 hz
      have h2 := weight_one_nonneg (p := p) q.2
      obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := by
        refine Nat.exists_eq_add_one.2 ((Nat.cast_pos (α := ℝ)).1 ?_)
        linarith
      have h4 := ih k q.2 (by omega) (by push_cast at hI; linarith)
      rw [show N - k = N + 1 - (k + 1) by omega] at h4
      rw [mul_comm (D p K q.1 g)]
      refine mul_le_mul' le_rfl (ball_monotone_inclusion ?_) (submodule_ideal_mul_add h4 (derivative_mem_valuation_set_graded_ideal_witt_constructions_2 q.1 hg))
      push_cast
      linarith

private theorem derivative_power_mul_divisibility (hg : g ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K 1 c)
    (hD : ∀ J : grid_index_type fun _ : ι => n, J ≠ 0 → D p K J g ≠ 0 → 1 ≤ field_extension_degree p 1 J) (a e : ℕ) (b : ℝ)
    {A : computable_with_exp_bound K fun _ : ι => n} (hA : A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K 1 b) (I : grid_index_type fun _ : ι => n)
    (hI : field_extension_degree p 1 I < e) :
    D p K I (g ^ (a + e) * A) ∈
      Submodule.span K {g ^ a} * weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K 1 (b + c * e) := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨k, rfl⟩ : ∃ k, e = k + 1 :=
    Nat.exists_eq_add_one.2 ((Nat.cast_pos (α := ℝ)).1 ((weight_one_nonneg I).trans_lt hI))
  rw [hasse_derivative_mul]
  refine Submodule.sum_mem _ fun q hq ↦ ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
  have total_coeff_degree : field_extension_degree p 1 I = field_extension_degree p 1 q.1 + field_extension_degree p 1 q.2 := by rw [← hq, weighted_sum_additive_in_finsupp]
  have h0 := weight_one_nonneg (p := p) q.2
  have h1 := divided_power_operator_power_in_span hg hD (a + (k + 1)) k q.1 (by omega) (by push_cast at hI; linarith)
  rw [show a + (k + 1) - k = a + 1 by omega, pow_succ, ← Set.singleton_mul_singleton,
    ← Submodule.span_mul_span, mul_assoc] at h1
  have h2 := mul_le_mul' le_rfl
    (Submodule.mul_le.2 fun _ hx _ hy ↦ mul_mem_valuation_set_graded_ideal_witt_constructions_2
      (Submodule.span_le.2 (Set.singleton_subset_iff.2 hg) hx) hy) h1
  refine mul_le_mul' le_rfl (ball_monotone_inclusion ?_) (submodule_ideal_mul_add h2 (derivative_mem_valuation_set_graded_ideal_witt_constructions_2 q.2 hA))
  push_cast
  linarith

private theorem derivative_leibniz_ideal_bound (hg : g ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K 1 c)
    (hD : ∀ J : grid_index_type fun _ : ι => n, J ≠ 0 → D p K J g ≠ 0 → 1 ≤ field_extension_degree p 1 J)
    (A : computable_with_exp_bound K fun _ : ι => n) :
    ∀ (e : ℕ) (I : grid_index_type fun _ : ι => n), field_extension_degree p 1 I < e →
      g ^ e * D p K I A ∈ Submodule.span K {x | ∃ I', field_extension_degree p 1 I' ≤ field_extension_degree p 1 I ∧
        x = D p K I' (g * A)} * weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K 1 (c * e) := by
  classical
  have := Fintype.ofFinite ι
  intro e
  induction e with
  | zero =>
    intro I hI
    exact absurd hI (not_lt.2 (by rw [Nat.cast_zero]; exact weight_one_nonneg I))
  | succ e ih =>
    intro I hI
    have key := hasse_derivative_mul (p := p) I g A
    have hmem : ((0 : grid_index_type fun _ : ι => n), I) ∈ Finset.HasAntidiagonal.antidiagonal I :=
      Finset.HasAntidiagonal.mem_antidiagonal.2 (zero_add I)
    rw [← Finset.add_sum_erase _ _ hmem] at key
    dsimp only at key
    rw [diameter_zero, Module.End.one_apply] at key
    rw [pow_succ, mul_assoc, eq_sub_of_add_eq key.symm, mul_sub, Finset.mul_sum]
    refine Submodule.sub_mem _ ?_ (Submodule.sum_mem _ fun q hq ↦ ?_)
    · rw [mul_comm (g ^ e)]
      refine Submodule.mul_mem_mul (Submodule.subset_span ⟨I, le_rfl, rfl⟩)
        (ball_monotone_inclusion ?_ (pow_mem_valuation_set_graded_ideal_witt_constructions_2 hg e))
      push_cast
      nlinarith
    obtain ⟨kernel_nonzero, hq⟩ := Finset.mem_erase.1 hq
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
    have total_coeff_degree : field_extension_degree p 1 I = field_extension_degree p 1 q.1 + field_extension_degree p 1 q.2 := by rw [← hq, weighted_sum_additive_in_finsupp]
    have h0 : q.1 ≠ 0 := fun h ↦ kernel_nonzero (Prod.ext h (by rw [← hq, h, zero_add]))
    by_cases hz : D p K q.1 g = 0
    · rw [hz, zero_mul, mul_zero]
      exact Submodule.zero_mem _
    have h1 := hD q.1 h0 hz
    have h4 := ih q.2 (by push_cast at hI; linarith)
    have h5 : Submodule.span K {x | ∃ I', field_extension_degree p 1 I' ≤ field_extension_degree p 1 q.2 ∧ x = D p K I' (g * A)} ≤
        Submodule.span K {x | ∃ I', field_extension_degree p 1 I' ≤ field_extension_degree p 1 I ∧ x = D p K I' (g * A)} :=
      Submodule.span_mono fun x ⟨I', hI', hx⟩ ↦ ⟨I', by linarith, hx⟩
    rw [show g ^ e * (D p K q.1 g * D p K q.2 A) = g ^ e * D p K q.2 A * D p K q.1 g by ring]
    refine mul_le_mul' le_rfl (ball_monotone_inclusion ?_)
      (submodule_ideal_mul_add (mul_le_mul' h5 le_rfl h4) (derivative_mem_valuation_set_graded_ideal_witt_constructions_2 q.1 hg))
    push_cast
    linarith

theorem main_teckel_theorem (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) :
    number_field_height_closure.differential_coefficient_span p K n := by
  intro ι _ F c e A I hn hF hI g
  classical
  have hg : g ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K 1 c := coeff_zero_pow_in_ideal hn F hF
  have hD : ∀ J : grid_index_type fun _ : ι => n, J ≠ 0 → D p K J g ≠ 0 → 1 ≤ field_extension_degree p 1 J :=
    fun J left_kernel_of_one_minus_eps h ↦ derivative_valuation_bound_witt_vector_filtered_ring hn _ left_kernel_of_one_minus_eps h
  refine ⟨?_, fun a b hA ↦ derivative_power_mul_divisibility hg hD a e b hA I hI⟩
  exact_mod_cast derivative_leibniz_ideal_bound hg hD A e I hI

end multivariate_polynomial_homogeneous.witt_vector_filtered_ring
