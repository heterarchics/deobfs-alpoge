import Proofs.witt_vector_valuation_filtration

section

namespace multivariate_polynomial_homogeneous.valuation_filtration_witt_vectors

open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions

private theorem valuation_of_single_finsupp_valuation_filtration_witt_vectors {p : ℕ} {ι : Type} {dep : ι → ℕ} (w : tree_node_tree_pullback_submodule dep) (e : ℕ) :
    field_extension_degree p (1 : ι → ℝ) (Finsupp.single w e) = e * monomial_weight p w := by
  simp [field_extension_degree, Finsupp.weight_apply, Finsupp.sum_single_index]

private theorem evaluation_monomial_single_power {p : ℕ} {K : Type} [Field K] {ι S : Type} [CommRing S]
    [Algebra K S] {dep : ι → ℕ} (z : ι → WittVector p S) (w : tree_node_tree_pullback_submodule dep) (e : ℕ) (a : grid_index_type dep) :
    ev K dep z (MvPolynomial.monomial (Finsupp.single w e + a) 1) =
      (z w.1.1).coeff w.1.2 ^ e * ev K dep z (MvPolynomial.monomial a 1) := by
  rw [MvPolynomial.monomial_single_add, map_mul, map_pow]
  simp [ev]

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {η S : Type} [CommRing S]
  [Algebra K S]

private theorem teichmuller_monomial_valuation_bound (x : η → WittVector p S) {v u : S} {c : ℕ}
    (hvu : v * u = 1) (boolean_component_weight : v ∈ witt_vector_weight_submodule p K n x (c * (p / p ^ n))) (a : grid_index_type fun _ : Option η => n)
    (N : ℕ) (hN : field_extension_degree p 1 a ≤ N * (p / p ^ n)) :
    v ^ N * ev K _ (fun o : Option η => o.elim (WittVector.teichmuller p u) x)
        (MvPolynomial.monomial a 1) ∈ witt_vector_weight_submodule p K n x (c * N * (p / p ^ n) + field_extension_degree p 1 a) := by
  have hq : (0 : ℝ) < p / p ^ n := by have := (Fact.out : p.Prime).pos; positivity
  induction a using Finsupp.induction generalizing N with
  | zero =>
    have h := pow_mem_valuation_valuation_filtration_witt_vectors boolean_component_weight N
    rw [show (N : ℝ) * (c * (p / p ^ n)) = c * N * (p / p ^ n) by ring] at h
    simpa [field_extension_degree] using h
  | single_add w e a _ he ih =>
    rw [evaluation_monomial_single_power]
    rw [weighted_sum_additive_in_finsupp, valuation_of_single_finsupp_valuation_filtration_witt_vectors] at hN ⊢
    have ha : 0 ≤ field_extension_degree p 1 a := finsupp_nonneg_degree_nonneg (fun _ => zero_le_one) a
    obtain ⟨⟨_ | l, j⟩, hj⟩ := w
    · obtain rfl | hj0 := j.eq_zero_or_pos
      swap
      · simp [WittVector.teichmuller_coeff_pos (p := p) u j hj0, zero_pow he]
      have h_forall_k_j : monomial_weight (dep := fun _ : Option η => n) p ⟨(none, 0), hj⟩ = p / p ^ n := by simp [monomial_weight]
      rw [h_forall_k_j] at hN ⊢
      have heN : (e : ℝ) * (p / p ^ n) ≤ N * (p / p ^ n) := by linarith
      obtain ⟨N, rfl⟩ := Nat.exists_eq_add_of_le (by exact_mod_cast le_of_mul_le_mul_right heN hq)
      simp only [Option.elim_none, WittVector.teichmuller_coeff_zero]
      rw [pow_add, mul_mul_mul_comm, ← mul_pow, hvu, one_pow, one_mul]
      refine valuation_monotone_witt_vector_valuation_filtration_2 p K n x ?_ (ih N (by push_cast at hN; linarith))
      have : 0 ≤ (c : ℝ) * e * (p / p ^ n) + e * (p / p ^ n) := by positivity
      push_cast
      linarith
    · have h_forall_k_j : monomial_weight (dep := fun _ : η => n) p ⟨(l, j), hj⟩ =
          monomial_weight (dep := fun _ : Option η => n) p ⟨(some l, j), hj⟩ := rfl
      have := weight_positive_graded_ideal_witt_constructions (dep := fun _ : η => n) (p := p) ⟨(l, j), hj⟩
      have hx := pow_mem_valuation_valuation_filtration_witt_vectors (coeff_in_finite_support_ideal K x (⟨(l, j), hj⟩ : tree_node_tree_pullback_submodule fun _ : η => n)) e
      rw [mul_left_comm]
      convert mul_mem_valuation hx (ih N (by nlinarith)) using 2
      · rw [h_forall_k_j]
        ring
      · rfl

variable (p K n) in
theorem teichmuller_monomial_evaluation_decomposition (x : η → WittVector p S) (u : S) (a : grid_index_type fun _ : Option η => n) :
    ev K _ (fun o : Option η => o.elim (WittVector.teichmuller p u) x)
        (MvPolynomial.monomial a 1) = 0 ∨
      ∃ (m : ℕ) (b : grid_index_type fun _ : η => n),
        ev K _ (fun o : Option η => o.elim (WittVector.teichmuller p u) x)
            (MvPolynomial.monomial a 1) = u ^ m * ev K _ x (MvPolynomial.monomial b 1) ∧
        field_extension_degree p 1 a = m * ((p : ℝ) / p ^ n) + field_extension_degree p 1 b := by
  induction a using Finsupp.induction with
  | zero => exact Or.inr ⟨0, 0, by simp, by simp [field_extension_degree]⟩
  | single_add w e a _ he ih =>
    rw [evaluation_monomial_single_power, weighted_sum_additive_in_finsupp, valuation_of_single_finsupp_valuation_filtration_witt_vectors]
    rcases ih with h | ⟨m, b, h, hd⟩
    · exact Or.inl (by rw [h, mul_zero])
    obtain ⟨⟨_ | l, j⟩, hj⟩ := w
    · obtain rfl | hpos := j.eq_zero_or_pos
      · refine Or.inr ⟨e + m, b, ?_, ?_⟩
        · simp only [Option.elim_none, WittVector.teichmuller_coeff_zero]
          rw [h]
          ring
        · have h_forall_k_j : monomial_weight (dep := fun _ : Option η => n) p ⟨(none, 0), hj⟩ = p / p ^ n := by
            simp [monomial_weight]
          rw [h_forall_k_j, hd]
          push_cast
          ring
      · left
        simp [WittVector.teichmuller_coeff_pos (p := p) u j hpos, zero_pow he]
    · have hj' : j < n := hj
      let w : tree_node_tree_pullback_submodule fun _ : η => n := ⟨(l, j), hj'⟩
      refine Or.inr ⟨m, Finsupp.single w e + b, ?_, ?_⟩
      · calc _ = (x l).coeff j ^ e * (u ^ m * ev K _ x (MvPolynomial.monomial b 1)) :=
              congrArg (fun t => (x l).coeff j ^ e * t) h
          _ = u ^ m * ((x l).coeff j ^ e * ev K _ x (MvPolynomial.monomial b 1)) := by ring
          _ = _ := congrArg (fun t => u ^ m * t) (evaluation_monomial_single_power x w e b).symm
      · rw [weighted_sum_additive_in_finsupp, valuation_of_single_finsupp_valuation_filtration_witt_vectors, hd]
        have h_forall_k_j : monomial_weight p w = monomial_weight (dep := fun _ : Option η => n) p ⟨(some l, j), hj⟩ := rfl
        rw [h_forall_k_j]
        ring

theorem inverse_teichmuller_submodule_bound_holds : inverse_teichmuller_submodule_bound := by
  intro p _ K _ _ n η S _ _ x v u c k hn hvu boolean_component_weight y hy
  obtain ⟨Q, hQ, rfl⟩ := Submodule.mem_map.1 hy
  have cons_le_sum_pairs : v ∈ witt_vector_weight_submodule p K n x (c * (p / p ^ n)) := by simpa [mul_div_assoc] using boolean_component_weight 0 hn
  have hk : ((k * p ^ (n - 1) : ℕ) : ℝ) * (p / p ^ n) = k := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_lt hn
    have := (Fact.out : p.Prime).pos
    rw [Nat.add_sub_cancel, Nat.cast_mul, Nat.cast_pow, pow_succ]
    field_simp
  rw [AlgHom.toLinearMap_apply, ← Q.support_sum_monomial_coeff, map_sum, Finset.mul_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  have total_coeff_degree : field_extension_degree p 1 a ≤ k := mem_closed_sublevel_iff.1 hQ a ha
  rw [show MvPolynomial.monomial a (Q.coeff a) = Q.coeff a • MvPolynomial.monomial a 1 by
    rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one], map_smul, mul_smul_comm]
  refine Submodule.smul_mem _ _ (valuation_monotone_witt_vector_valuation_filtration_2 p K n x ?_ (teichmuller_monomial_valuation_bound x hvu cons_le_sum_pairs a
    (k * p ^ (n - 1)) (by rwa [hk])))
  rw [mul_assoc, hk]
  push_cast
  linarith

end multivariate_polynomial_homogeneous.valuation_filtration_witt_vectors
