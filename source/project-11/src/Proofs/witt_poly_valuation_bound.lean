import Proofs.witt_vector_filtration_bounds_2
import Proofs.witt_vector_renaming

open scoped BigOperators
noncomputable section

namespace multivariate_polynomial_homogeneous.witt_vector_filtered_ring

open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ} {α β : Type}
  [Finite α] [Finite β] (den : MvPolynomial α (WittVector p K))
  (num : β → MvPolynomial α (WittVector p K))

omit [CharP K p] [Finite α] [Finite β] in
private theorem ev_monomial_inl_coeff_zero {I : grid_index_type fun _ : α ⊕ β => n}
    {v : tree_node_tree_pullback_submodule fun _ : α ⊕ β => n} (boolean_component_weight : v ∈ I.support) {a : α} (ha : v.1.1 = .inl a) :
    ev K _ (num_den_witt_vector p K n den num) (monomial I 1) = 0 := by
  rw [ev, aeval_monomial, map_one, one_mul, Finsupp.prod]
  refine Finset.prod_eq_zero boolean_component_weight ?_
  rw [ha]
  simp [num_den_witt_vector, Finsupp.mem_support_iff.1 boolean_component_weight]

omit [CharP K p] in
private theorem derivative_inr_support_zero (N : number_field_height_closure.witt_polynomial_ring K n α) {J : grid_index_type fun _ : α ⊕ β => n}
    {v : tree_node_tree_pullback_submodule fun _ : α ⊕ β => n} (boolean_component_weight : v ∈ J.support) {l : β} (hl : v.1.1 = .inr l) :
    D p K J (number_field_height_closure.witt_poly_algebra_map p K n .inl N) = 0 := by
  classical
  have := Fintype.ofFinite α
  have := Fintype.ofFinite β
  let ω : α ⊕ β → ℝ := Sum.elim 0 1
  have hω : ∀ x, 0 ≤ ω x := by rintro (_ | _) <;> simp [ω]
  have hN : number_field_height_closure.witt_poly_algebra_map p K n .inl N ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K ω 0 := by
    rw [is_rename]
    exact rename_preserves_bounded_set p K Sum.inl_injective ω 0
      (mem_closed_sublevel_iff.2 fun a _ => by simp [ω, field_extension_degree, Finsupp.weight_apply])
  have left_kernel_of_one_minus_eps : 0 < field_extension_degree p ω J := by
    rw [field_extension_degree, Finsupp.weight_apply, Finsupp.sum]
    refine Finset.sum_pos' (fun u _ => smul_nonneg (Nat.zero_le _)
      (mul_nonneg (hω _) (weight_positive_graded_ideal_witt_constructions u).le)) ⟨v, boolean_component_weight, ?_⟩
    rw [hl]
    exact smul_pos (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 boolean_component_weight))
      (by simpa [ω] using weight_positive_graded_ideal_witt_constructions v)
  rw [← support_eq_empty, Finset.eq_empty_iff_forall_notMem]
  intro a ha
  linarith [mem_closed_sublevel_iff.1 (derivative_mem_valuation_set_graded_ideal_witt_constructions_2 J hN) a ha, finsupp_nonneg_degree_nonneg (p := p) hω a]

theorem witt_poly_map_mul_inl (t : ℕ) (N : number_field_height_closure.witt_polynomial_ring K n α) (A :
    number_field_height_closure.witt_polynomial_ring K n (α ⊕ β)) :
    frobenius_sum_linear_map p K n den num t (number_field_height_closure.witt_poly_algebra_map p K n .inl N * A) =
      number_field_height_closure.witt_poly_algebra_map p K n .inl N * frobenius_sum_linear_map p K n den num t A := by
  classical
  rw [frobenius_sum_expansion, frobenius_sum_expansion, Finset.mul_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  by_cases hI : ∃ v ∈ I.support, ∃ a, v.1.1 = .inl a
  · obtain ⟨v, boolean_component_weight, a, ha⟩ := hI
    simp [ev_monomial_inl_coeff_zero den num boolean_component_weight ha]
  simp only [not_exists, not_and] at hI
  rw [← mul_assoc, hasse_derivative_mul, Finset.sum_eq_single (0, I), diameter_zero, Module.End.one_apply]
  · dsimp only
    ring
  · rintro ⟨J, J'⟩ hq kernel_nonzero
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
    obtain ⟨v, boolean_component_weight⟩ : J.support.Nonempty := by
      rw [Finsupp.support_nonempty_iff]
      rintro rfl
      simp_all
    have h_v_exists : v ∈ I.support := by
      simp only [← hq, Finsupp.mem_support_iff, Finsupp.add_apply] at boolean_component_weight ⊢
      omega
    rcases h : v.1.1 with a | l
    · exact absurd h (hI v h_v_exists a)
    · rw [derivative_inr_support_zero N boolean_component_weight h, zero_mul]
  · intro h
    exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.2 (zero_add I)) h

theorem witt_poly_map_one {t : ℕ} (hn : 0 < n) (ht : 0 < t) :
    frobenius_sum_linear_map p K n den num t 1 = number_field_height_closure.witt_poly_invertibility_element p K n (β := β) den ^ (n * t) :=
        by
  classical
  rw [frobenius_sum_expansion, Finset.sum_eq_single 0]
  · simp only [diameter_zero, Module.End.one_apply, weight_of_element, map_zero, Nat.sub_zero, ← one_def,
      map_one, mul_one, one_mul, number_field_height_closure.witt_poly_invertibility_element, witt_vector_of_denominator, ← pow_mul]
    ring_nf
  · intro I _ hI
    simp [D_eq_coeff, coeff_one, Ne.symm hI]
  · intro h
    exact absurd (mem_strictly_bounded_weight_iff.2 (by rw [valuation_of_zero_valuation_filtration_graded_ring]; exact_mod_cast ht)) h

omit [CharP K p] in
private theorem evaluation_in_filtration_module {ι κ : Type} {τ : ι → ℝ} (z : witt_vector_family p κ (number_field_height_closure.witt_polynomial_ring K n
    ι)) (a : ℝ)
    (hz : ∀ v : tree_node_tree_pullback_submodule fun _ : κ => n, (z v.1.1).coeff v.1.2 ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K τ (a * monomial_weight p v))
    (I : grid_index_type fun _ : κ => n) : ev K _ z (monomial I 1) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K τ (a * field_extension_degree p 1 I) := by
  classical
  have key (s : Finset (tree_node_tree_pullback_submodule fun _ : κ => n)) : ∏ v ∈ s, (z v.1.1).coeff v.1.2 ^ I v ∈
      weight_le_submodule_graded_ideal_witt_constructions_2 p _ K τ (∑ v ∈ s, (I v : ℝ) * (a * monomial_weight p v)) := by
    induction s using Finset.induction_on with
    | empty => simpa using one_in_filtered_module_at_zero (p := p) (K := K) (ω := τ) le_rfl
    | insert v s boolean_component_weight ih =>
      rw [Finset.prod_insert boolean_component_weight, Finset.sum_insert boolean_component_weight]
      exact mul_mem_valuation_set_graded_ideal_witt_constructions_2 (pow_mem_valuation_set_graded_ideal_witt_constructions_2 (hz v) _) ih
  have e : a * field_extension_degree p 1 I = ∑ v ∈ I.support, (I v : ℝ) * (a * monomial_weight p v) := by
    simp only [field_extension_degree, Finsupp.weight_apply, Finsupp.sum, Pi.one_apply, one_mul, nsmul_eq_mul,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ => by ring
  rw [e, ev, aeval_monomial, map_one, one_mul, Finsupp.prod]
  exact key _

omit [Finite α] [Finite β] in
private theorem witt_poly_coeff_valuation_bound {c : ℕ} (hden : den.totalDegree ≤ c)
    (hnum : ∀ l, (num l).totalDegree ≤ c) {τ : α ⊕ β → ℝ} {t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    (hτ : ∀ l, 0 ≤ τ l ∧ τ l ≤ t₀) (v : tree_node_tree_pullback_submodule fun _ : α ⊕ β => n) :
    (num_den_witt_vector p K n den num v.1.1).coeff v.1.2 ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K τ (t₀ * (n * c + 1) * monomial_weight p v) := by
  have boolean_component_weight : v.1.2 < n := v.2
  rcases h : v.1.1 with a | l
  · simp [num_den_witt_vector]
  let u : ℝ := t₀ * p / (p : ℝ) ^ n
  have hrel : valuation_weight_filtration.coeff_in_filter_scaled (graded_filter_by_scaled_valuation p K n τ u) ((c : ℤ) + 1) (n - 1)
      (number_field_height_closure.witt_poly_element p K n den num l) := by
    intro j hj
    have hb := numerator_coeff_bound (n := n) den num hden hnum ht₀ hτ l (j := j) (by omega)
    rw [graded_filter_membership_iff]
    convert hb using 2
    simp only [u]
    push_cast
    ring
  have hinv : valuation_weight_filtration.coeff_in_filter_scaled (graded_filter_by_scaled_valuation p K n τ u) (((n : ℤ) - 1) * c) (n - 1)
      (-witt_frobenius_factor n (witt_vector_of_denominator p K n (β := β) den)) := by
    intro j hj
    have hb := neg_trunc_coeff_bound
      (fun j hj => denominator_coeff_bound (n := n) den hden ht₀ hτ hj) (j := j) (by omega)
    rw [graded_filter_membership_iff]
    convert hb using 2
    simp only [u]
    push_cast
    ring
  have hb := valuation_weight_filtration.coeff_in_filter_scaled.mul hrel hinv v.1.2 (by omega)
  rw [graded_filter_membership_iff] at hb
  simp only [num_den_witt_vector, Sum.elim_inr]
  convert hb using 2
  simp only [u, monomial_weight]
  push_cast
  ring

theorem witt_poly_map_valuation_bound {c t : ℕ} (hn : 0 < n) (hden : den.totalDegree ≤ c)
    (hnum : ∀ l, (num l).totalDegree ≤ c) {τ : α ⊕ β → ℝ} {t₀ γ : ℝ} {A : number_field_height_closure.witt_polynomial_ring K n
        (α ⊕ β)}
    (ht₀ : 0 ≤ t₀) (hτ : ∀ l, 0 ≤ τ l ∧ τ l ≤ t₀) (hA : A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K τ γ) :
    frobenius_sum_linear_map p K n den num t A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K τ (γ + t₀ * ((n * c + c + 1) * t : ℕ)) := by
  classical
  have := Fintype.ofFinite α
  have := Fintype.ofFinite β
  rw [frobenius_sum_expansion]
  refine Submodule.sum_mem _ fun I hI => ?_
  have hd := mem_strictly_bounded_weight_iff.1 hI
  have hL := weight_bound_by_norm hn hd.le
  have h_regularity := pow_mem_valuation_set_graded_ideal_witt_constructions_2 (denominator_coeff_bound den hden ht₀ hτ hn)
    (n * (p ^ (n - 1) * t - weight_of_element p I))
  have h_coeff_bound_15 := evaluation_in_filtration_module (num_den_witt_vector p K n den num) (t₀ * (n * c + 1))
    (witt_poly_coeff_valuation_bound den num hden hnum ht₀ hτ) I
  refine ball_monotone_inclusion ?_ (mul_mem_valuation_set_graded_ideal_witt_constructions_2 (derivative_mem_valuation_set_graded_ideal_witt_constructions_2 I hA) (mul_mem_valuation_set_graded_ideal_witt_constructions_2 h_regularity h_coeff_bound_15))
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hpn : ((p ^ (n - 1) : ℕ) : ℝ) * ((p : ℝ) / (p : ℝ) ^ n) = 1 := by
    rw [Nat.cast_pow, ← mul_div_assoc, ← pow_succ, Nat.sub_add_cancel hn,
      div_self (pow_ne_zero _ hp.ne')]
  have total_coeff_degree := norm_equals_weight_times_p_ratio (p := p) I
  have he : ((n * (p ^ (n - 1) * t - weight_of_element p I) : ℕ) : ℝ) *
      (t₀ * c * ((p : ℝ) ^ (0 + 1) / (p : ℝ) ^ n)) = n * t₀ * c * (t - field_extension_degree p 1 I) := by
    rw [Nat.cast_mul, Nat.cast_sub hL, Nat.cast_mul, zero_add, pow_one, total_coeff_degree]
    linear_combination (n * t₀ * c * t) * hpn
  rw [he]
  have h1 : t₀ * field_extension_degree p 1 I ≤ t₀ * t := mul_le_mul_of_nonneg_left hd.le ht₀
  have h2 : 0 ≤ t₀ * c * t := by positivity
  have h3 := finsupp_nonneg_degree_nonneg (p := p) (fun l => (hτ l).1) I
  push_cast
  nlinarith

end multivariate_polynomial_homogeneous.witt_vector_filtered_ring
