import Proofs.witt_vector_coefficient
import Proofs.homogeneous_poly_decomposition

noncomputable section
namespace multivariate_polynomial_homogeneous.heights_valuations_kahler
open MvPolynomial entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions

section degrees
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}

private theorem ball_monotonicity {ω : ι → ℝ} {x y : ℝ} {Q : computable_with_exp_bound K dep} (h : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω x)
    (hxy : x ≤ y) : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω y :=
  mem_closed_sublevel_iff.2 fun a ha => (mem_closed_sublevel_iff.1 h a ha).trans hxy

private theorem constant_in_valuation_filter (ω : ι → ℝ) (c : K) : (C c : computable_with_exp_bound K dep) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω 0 := by
  classical
  refine mem_closed_sublevel_iff.2 fun a ha => ?_
  rw [mem_support_iff, coeff_C] at ha
  split_ifs at ha with h
  · simp [← h, field_extension_degree]
  · exact absurd rfl ha

private theorem monomial_power_valuation_bound (v : tree_node_tree_pullback_submodule dep) (e : ℕ) :
    (X v ^ e : computable_with_exp_bound K dep) ∈ weight_eq_submodule p dep K 1 (e * monomial_weight p v) := by
  refine mem_valuation_set_iff_val_eq.2 fun a ha => ?_
  rw [X_pow_eq_monomial] at ha
  rw [Finset.mem_singleton.1 (support_monomial_subset ha), field_extension_degree,
    Finsupp.weight_single, nsmul_eq_mul, Pi.one_apply, one_mul]

private theorem aeval_in_valued_set {σ : Type} (f : σ → computable_with_exp_bound K dep) {γ : ℝ}
    (hf : ∀ i, f i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 γ) {F : MvPolynomial σ K} {d : ℕ} (hF : F.IsHomogeneous d) :
    aeval f F ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 (d * γ) := by
  classical
  rw [F.as_sum, map_sum]
  refine Submodule.sum_mem _ fun s hs => ?_
  rw [aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  refine Submodule.smul_mem _ _ ?_
  have hd : (d : ℝ) = ∑ i ∈ s.support, (s i : ℝ) := by
    rw [← hF (mem_support_iff.1 hs)]
    simp [Finsupp.weight_apply, Finsupp.sum]
  rw [Finsupp.prod, hd, Finset.sum_mul]
  induction s.support using Finset.induction_on with
  | empty => simpa using constant_in_valuation_filter (p := p) (dep := dep) 1 (1 : K)
  | insert i S hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact mul_mem_valuation_set_graded_ideal_witt_constructions_2 (pow_mem_valuation_set_graded_ideal_witt_constructions_2 (hf i) _) ih

end degrees

section construct_jacket_instance
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

private theorem variable_valuation_one_over_p (l : Fin 5) :
    (X (pair_index_construction_root_height_bound_homogenization l 0) : computable_with_exp_bound K constant_two_weight) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p constant_two_weight K 1 (1 / p) := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have h := monomial_power_valuation_bound (p := p) (K := K) (pair_index_construction_root_height_bound_homogenization l 0) 1
  refine mem_closed_sublevel_iff.2 fun a ha => (mem_valuation_set_iff_val_eq.1 (by simpa using h) a ha).le.trans_eq ?_
  simp only [monomial_weight, pair_index_construction_root_height_bound_homogenization, constant_two_weight, Fin.val_zero, zero_add, pow_one]
  field_simp

private theorem nat_mul_inv_cancel_root_height_bound_homogenization (x : ℕ) : ((p * x : ℕ) : ℝ) * (1 / p) = x := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  push_cast
  field_simp

omit [Fact p.Prime] in
private theorem frobenius_on_zero_variable :
    map_stab p constant_two_weight K (X 0) = X (pair_index_construction_root_height_bound_homogenization 0 0) ^ p := by
  simp [map_stab, teichm_ller_lift, pair_index_construction_root_height_bound_homogenization, WittVector.coeff_mk]

private theorem coeff_zero_p_and_coeff_one_in_ideal (r : Fin 2 → WittVector p (computable_with_exp_bound K constant_two_weight)) {k : ℕ} (hk : 1 ≤ k)
    (q : Fin 2) :
    (r q).coeff 0 ^ p ∈ bounded_height_framework.evaluation_submodule_bounded_height_framework p K 2 k r ∧ (r q).coeff 1 ∈ bounded_height_framework.evaluation_submodule_bounded_height_framework p K 2 k r :=
        by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have key : ∀ (v : tree_node_tree_pullback_submodule (fun _ : Fin 2 => 2)) (e : ℕ), (e : ℝ) * monomial_weight p v = 1 →
      (r v.1.1).coeff v.1.2 ^ e ∈ bounded_height_framework.evaluation_submodule_bounded_height_framework p K 2 k r := by
    intro v e he
    have h := monomial_power_valuation_bound (p := p) (K := K) v e
    rw [he] at h
    rw [bounded_height_framework.evaluation_submodule_bounded_height_framework, Submodule.mem_map]
    refine ⟨X v ^ e, Submodule.mem_inf.2 ⟨mem_closed_superlevel_iff.2 fun a ha => (mem_valuation_set_iff_val_eq.1 h a ha).ge,
      mem_closed_sublevel_iff.2 fun a ha => (mem_valuation_set_iff_val_eq.1 h a ha).trans_le (by exact_mod_cast hk)⟩, ?_⟩
    simp [ev]
  refine ⟨key ⟨(q, 0), by norm_num⟩ p ?_, ?_⟩
  · simp only [monomial_weight, zero_add, pow_one]
    field_simp
  · simpa using key ⟨(q, 1), by norm_num⟩ 1 (by simp [monomial_weight, hp0])

private theorem monomial_decomposition_via_homogeneous {Δ : MvPolynomial (Fin 2) K} {δ T n : ℕ}
    (hΔ : Δ.IsHomogeneous δ) (height_zero_one_bound : eval ![0, 1] Δ ≠ 0) {i j : ℕ}
    (hij : i + j = p * (T * δ + n + 1)) :
    ∃ a b : computable_with_exp_bound K constant_two_weight, X (pair_index_construction_root_height_bound_homogenization 0 0) ^ i * X (pair_index_construction_root_height_bound_homogenization 2 0) ^ j =
      a * aeval ![X (pair_index_construction_root_height_bound_homogenization 0 0), X (pair_index_construction_root_height_bound_homogenization 2 0)] Δ ^ (p * T) +
        b * map_stab p constant_two_weight K (X 0) ^ (n + 1) ∧
      a ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p constant_two_weight K 1 ((n + 1 : ℕ) : ℝ) ∧ b ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p constant_two_weight K 1 ((T * δ : ℕ) : ℝ) := by
  have h1 : 1 ≤ p * (n + 1) := Nat.mul_pos (Fact.out : p.Prime).pos n.succ_pos
  have hF : (X 0 ^ i * X 1 ^ j : MvPolynomial (Fin 2) K).IsHomogeneous (p * (T * δ + n + 1)) :=
    hij ▸ (isHomogeneous_X_pow 0 i).mul (isHomogeneous_X_pow 1 j)
  obtain ⟨A, B, hAB, hA, hB⟩ := multivariate_polynomial_homogeneous.homogeneous_division_by_delta (T := p * T)
    (n := p * (n + 1) - 1) hΔ height_zero_one_bound ((Nat.add_le_add_left (Nat.sub_le _ 1) _).trans_eq (by ring)) hF
  rw [Nat.sub_add_cancel h1] at hAB hB
  have eA : p * (T * δ + n + 1) - p * T * δ = p * (n + 1) := Nat.sub_eq_of_eq_add (by ring)
  have eB : p * (T * δ + n + 1) - p * (n + 1) = p * (T * δ) := Nat.sub_eq_of_eq_add (by ring)
  rw [eA] at hA
  rw [eB] at hB
  have hf : ∀ l, (![X (pair_index_construction_root_height_bound_homogenization 0 0), X (pair_index_construction_root_height_bound_homogenization 2 0)] : Fin 2 → computable_with_exp_bound K constant_two_weight) l ∈
      weight_le_submodule_graded_ideal_witt_constructions_2 p constant_two_weight K 1 (1 / p) := by
    intro l
    fin_cases l <;> exact variable_valuation_one_over_p _
  refine ⟨aeval ![X (pair_index_construction_root_height_bound_homogenization 0 0), X (pair_index_construction_root_height_bound_homogenization 2 0)] A,
    aeval ![X (pair_index_construction_root_height_bound_homogenization 0 0), X (pair_index_construction_root_height_bound_homogenization 2 0)] B, ?_, ?_, ?_⟩
  · have := congrArg (aeval ![X (pair_index_construction_root_height_bound_homogenization 0 0), X (pair_index_construction_root_height_bound_homogenization 2 0)] :
      MvPolynomial (Fin 2) K →ₐ[K] computable_with_exp_bound K constant_two_weight) hAB
    simp only [map_mul, map_pow, map_add, aeval_X, Matrix.cons_val_zero,
      Matrix.cons_val_one] at this
    rw [this, frobenius_on_zero_variable, ← pow_mul]
  · exact nat_mul_inv_cancel_root_height_bound_homogenization (p := p) (n + 1) ▸ aeval_in_valued_set _ hf hA
  · exact nat_mul_inv_cancel_root_height_bound_homogenization (p := p) (T * δ) ▸ aeval_in_valued_set _ hf hB

private theorem cross_term_decomposition {Δ : MvPolynomial (Fin 2) K} {δ T n : ℕ}
    (hΔ : Δ.IsHomogeneous δ) (height_zero_one_bound : eval ![0, 1] Δ ≠ 0) :
    ∃ a b : computable_with_exp_bound K constant_two_weight, (X (pair_index_construction_root_height_bound_homogenization 3 0) * X (pair_index_construction_root_height_bound_homogenization 0 0) +
        X (pair_index_construction_root_height_bound_homogenization 4 0) * X (pair_index_construction_root_height_bound_homogenization 2 0)) ^ (p * (T * δ + n + 1)) =
      a * aeval ![X (pair_index_construction_root_height_bound_homogenization 0 0), X (pair_index_construction_root_height_bound_homogenization 2 0)] Δ ^ (p * T) +
        b * map_stab p constant_two_weight K (X 0) ^ (n + 1) ∧
      a ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p constant_two_weight K 1 (((T * δ + n + 1 : ℕ) : ℝ) + ((n + 1 : ℕ) : ℝ)) ∧
      b ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p constant_two_weight K 1 (((T * δ + n + 1 : ℕ) : ℝ) + ((T * δ : ℕ) : ℝ)) := by
  rw [add_pow]
  refine Finset.sum_induction _ (fun y => ∃ a b : computable_with_exp_bound K constant_two_weight,
      y = a * aeval ![X (pair_index_construction_root_height_bound_homogenization 0 0), X (pair_index_construction_root_height_bound_homogenization 2 0)] Δ ^ (p * T) +
        b * map_stab p constant_two_weight K (X 0) ^ (n + 1) ∧
      a ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p constant_two_weight K 1 (((T * δ + n + 1 : ℕ) : ℝ) + ((n + 1 : ℕ) : ℝ)) ∧
      b ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p constant_two_weight K 1 (((T * δ + n + 1 : ℕ) : ℝ) + ((T * δ : ℕ) : ℝ))) ?_ ?_ ?_
  · rintro _ _ ⟨a, b, rfl, ha, hb⟩ ⟨a', b', rfl, ha', hb'⟩
    exact ⟨a + a', b + b', by ring, add_mem ha ha', add_mem hb hb'⟩
  · exact ⟨0, 0, by ring, zero_mem _, zero_mem _⟩
  · intro i hi
    have hi' : i ≤ p * (T * δ + n + 1) := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    obtain ⟨a, b, hab, ha, hb⟩ := monomial_decomposition_via_homogeneous (p := p) hΔ height_zero_one_bound (Nat.add_sub_of_le hi')
    have hch : (((p * (T * δ + n + 1)).choose i : ℕ) : computable_with_exp_bound K constant_two_weight) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p constant_two_weight K 1 0 := by
      rw [← map_natCast (C : K →+* computable_with_exp_bound K constant_two_weight)]
      exact constant_in_valuation_filter 1 _
    have hc := mul_mem_valuation_set_graded_ideal_witt_constructions_2 (mul_mem_valuation_set_graded_ideal_witt_constructions_2 hch (pow_mem_valuation_set_graded_ideal_witt_constructions_2 (variable_valuation_one_over_p (p := p) (K := K) 3) i))
      (pow_mem_valuation_set_graded_ideal_witt_constructions_2 (variable_valuation_one_over_p (p := p) (K := K) 4) (p * (T * δ + n + 1) - i))
    rw [zero_add, ← add_mul, ← Nat.cast_add, Nat.add_sub_of_le hi', nat_mul_inv_cancel_root_height_bound_homogenization] at hc
    refine ⟨_ * a, _ * b, ?_, mul_mem_valuation_set_graded_ideal_witt_constructions_2 hc ha, mul_mem_valuation_set_graded_ideal_witt_constructions_2 hc hb⟩
    linear_combination ((((p * (T * δ + n + 1)).choose i : ℕ) : computable_with_exp_bound K constant_two_weight) *
      X (pair_index_construction_root_height_bound_homogenization 3 0) ^ i * X (pair_index_construction_root_height_bound_homogenization 4 0) ^ (p * (T * δ + n + 1) - i)) * hab

private theorem geometric_sum_valuation_bound_root_height_bound_homogenization (m : K) (L : ℕ) :
    ∑ i ∈ Finset.range L, ((C m : computable_with_exp_bound K constant_two_weight) ^ p) ^ i *
      ((X (pair_index_construction_root_height_bound_homogenization 3 0) * X (pair_index_construction_root_height_bound_homogenization 0 0) +
        X (pair_index_construction_root_height_bound_homogenization 4 0) * X (pair_index_construction_root_height_bound_homogenization 2 0)) ^ p) ^ (L - 1 - i) ∈
      weight_le_submodule_graded_ideal_witt_constructions_2 p constant_two_weight K 1 (2 * (L : ℝ)) := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hη : (X (pair_index_construction_root_height_bound_homogenization 3 0) * X (pair_index_construction_root_height_bound_homogenization 0 0) +
      X (pair_index_construction_root_height_bound_homogenization 4 0) * X (pair_index_construction_root_height_bound_homogenization 2 0) : computable_with_exp_bound K constant_two_weight) ∈
      weight_le_submodule_graded_ideal_witt_constructions_2 p constant_two_weight K 1 (1 / p + 1 / p) :=
    add_mem (mul_mem_valuation_set_graded_ideal_witt_constructions_2 (variable_valuation_one_over_p 3) (variable_valuation_one_over_p 0))
      (mul_mem_valuation_set_graded_ideal_witt_constructions_2 (variable_valuation_one_over_p 4) (variable_valuation_one_over_p 2))
  refine Submodule.sum_mem _ fun i hi => ?_
  have hm : ((C m : computable_with_exp_bound K constant_two_weight) ^ p) ^ i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p constant_two_weight K 1 0 := by
    rw [← map_pow, ← map_pow]
    exact constant_in_valuation_filter 1 _
  refine ball_monotonicity (mul_mem_valuation_set_graded_ideal_witt_constructions_2 hm (pow_mem_valuation_set_graded_ideal_witt_constructions_2 (pow_mem_valuation_set_graded_ideal_witt_constructions_2 hη p) (L - 1 - i))) ?_
  have : ((L - 1 - i : ℕ) : ℝ) ≤ L := Nat.cast_le.2 (by omega)
  have h2 : (p : ℝ) * (1 / p + 1 / p) = 2 := by field_simp; ring
  rw [h2]
  linarith

end construct_jacket_instance

theorem main_membership_result_root_height_bound_homogenization {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p]
    {r : Fin 2 → WittVector p (computable_with_exp_bound K constant_two_weight)} {m : K} {Δ : MvPolynomial (Fin 2) K}
    {P A schwarz_lemma_monotonicity modular_form_fourier_parity : computable_with_exp_bound K constant_two_weight} {δ T n c k : ℕ} (hm : m ≠ 0)
    (hr : (r 1).coeff 0 = MvPolynomial.C m - (MvPolynomial.X (pair_index_construction_root_height_bound_homogenization 3 0) *
      MvPolynomial.X (pair_index_construction_root_height_bound_homogenization 0 0) + MvPolynomial.X (pair_index_construction_root_height_bound_homogenization 4 0) *
        MvPolynomial.X (pair_index_construction_root_height_bound_homogenization 2 0)))
    (hΔ : Δ.IsHomogeneous δ) (height_zero_one_bound : MvPolynomial.eval ![0, 1] Δ ≠ 0)
    (hP : P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p constant_two_weight K 1 n) (hA : A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p constant_two_weight K 1 c)
    (h_e_eq_zero : schwarz_lemma_monotonicity ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p constant_two_weight K 1 c) (fourier_parity : modular_form_fourier_parity ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p constant_two_weight K 1 c)
    (heq : MvPolynomial.aeval ![MvPolynomial.X (pair_index_construction_root_height_bound_homogenization 0 0),
        MvPolynomial.X (pair_index_construction_root_height_bound_homogenization 2 0)] Δ ^ (p * T) * P =
      A * map_stab p constant_two_weight K (MvPolynomial.X 0) ^ (n + 1) + schwarz_lemma_monotonicity * (r 0).coeff 0 ^ p +
        modular_form_fourier_parity * (r 0).coeff 1)
    (hk : 1 ≤ k) (main_result_q_submodule_and_formal_series : 2 * T * δ + 3 * n + 2 + c ≤ k) :
    P ∈ (Submodule.span K {map_stab p constant_two_weight K (MvPolynomial.X 0) ^ (n + 1)} ⊔ bounded_height_framework.evaluation_submodule_bounded_height_framework p K 2
        k r) *
      weight_le_submodule_graded_ideal_witt_constructions_2 p constant_two_weight K 1 k := by
  obtain ⟨a, b, hη, ha, hb⟩ := cross_term_decomposition (p := p) (K := K) (T := T) (n := n) hΔ height_zero_one_bound
  have hg := geometric_sum_valuation_bound_root_height_bound_homogenization (p := p) m (T * δ + n + 1)
  set η : computable_with_exp_bound K constant_two_weight := X (pair_index_construction_root_height_bound_homogenization 3 0) * X (pair_index_construction_root_height_bound_homogenization 0 0) +
    X (pair_index_construction_root_height_bound_homogenization 4 0) * X (pair_index_construction_root_height_bound_homogenization 2 0)
  set g := ∑ i ∈ Finset.range (T * δ + n + 1), ((C m : computable_with_exp_bound K constant_two_weight) ^ p) ^ i *
    (η ^ p) ^ (T * δ + n + 1 - 1 - i)
  have exp_nilpotent_intertiner : (C m : computable_with_exp_bound K constant_two_weight) ^ (p * (T * δ + n + 1)) =
      η ^ (p * (T * δ + n + 1)) + (r 1).coeff 0 ^ p * g := by
    rw [pow_mul, pow_mul, hr, sub_pow_char]
    linear_combination -geom_sum₂_mul ((C m : computable_with_exp_bound K constant_two_weight) ^ p) (η ^ p) (T * δ + n + 1)
  have fiber_product_construction : (C m : computable_with_exp_bound K constant_two_weight) ^ (p * (T * δ + n + 1)) * P =
      map_stab p constant_two_weight K (X 0) ^ (n + 1) * (a * A + b * P) + (r 0).coeff 0 ^ p * (a * schwarz_lemma_monotonicity) +
        (r 0).coeff 1 * (a * modular_form_fourier_parity) + (r 1).coeff 0 ^ p * (g * P) := by
    linear_combination P * exp_nilpotent_intertiner + P * hη + a * heq
  have hk' : 2 * ((T * δ : ℕ) : ℝ) + 3 * n + 2 + c ≤ k := by
    rw [mul_assoc] at main_result_q_submodule_and_formal_series
    exact_mod_cast main_result_q_submodule_and_formal_series
  have : (0 : ℝ) ≤ ((T * δ : ℕ) : ℝ) := Nat.cast_nonneg _
  push_cast at ha hb hg hk' this
  obtain ⟨hw0, hw1⟩ := coeff_zero_p_and_coeff_one_in_ideal r hk 0
  have hmem : (C m : computable_with_exp_bound K constant_two_weight) ^ (p * (T * δ + n + 1)) * P ∈
      (Submodule.span K {map_stab p constant_two_weight K (X 0) ^ (n + 1)} ⊔ bounded_height_framework.evaluation_submodule_bounded_height_framework p K 2 k r) *
        weight_le_submodule_graded_ideal_witt_constructions_2 p constant_two_weight K 1 k := by
    rw [fiber_product_construction]
    refine add_mem (add_mem (add_mem ?_ ?_) ?_) ?_
    · refine Submodule.mul_mem_mul (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _))
        (add_mem (ball_monotonicity (mul_mem_valuation_set_graded_ideal_witt_constructions_2 ha hA) ?_) (ball_monotonicity (mul_mem_valuation_set_graded_ideal_witt_constructions_2 hb hP) ?_)) <;>
      linarith
    · exact Submodule.mul_mem_mul (Submodule.mem_sup_right hw0)
        (ball_monotonicity (mul_mem_valuation_set_graded_ideal_witt_constructions_2 ha h_e_eq_zero) (by linarith))
    · exact Submodule.mul_mem_mul (Submodule.mem_sup_right hw1)
        (ball_monotonicity (mul_mem_valuation_set_graded_ideal_witt_constructions_2 ha fourier_parity) (by linarith))
    · exact Submodule.mul_mem_mul (Submodule.mem_sup_right (coeff_zero_p_and_coeff_one_in_ideal r hk 1).1)
        (ball_monotonicity (mul_mem_valuation_set_graded_ideal_witt_constructions_2 hg hP) (by linarith))
  have hu : (m ^ (p * (T * δ + n + 1)))⁻¹ • ((C m : computable_with_exp_bound K constant_two_weight) ^ (p * (T * δ + n + 1)) * P) =
      P := by
    rw [← C_mul', ← mul_assoc, ← map_pow, ← map_mul, inv_mul_cancel₀ (pow_ne_zero _ hm), map_one,
      one_mul]
  exact hu ▸ Submodule.smul_mem _ _ hmem

end multivariate_polynomial_homogeneous.heights_valuations_kahler
