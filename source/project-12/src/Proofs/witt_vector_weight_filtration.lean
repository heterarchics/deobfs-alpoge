module
public import Proofs.witt_vector_filtration_4

@[expose] public section

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.height_bound_implications.derivation_on_polynomial_ring
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework.height_bound_implications.shift_invariance_bounds

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {α β : Type}

omit [Fact p.Prime] in
theorem weight_formula_witt_vector_filtration_and_weighted_graded {ι : Type} (I : grid_index_type fun _ : ι => n) :
    dual_vector_sum_formula p 1 I = weight_power_map p I * (p : ℝ) / (p : ℝ) ^ n := by
  simp only [dual_vector_sum_formula, weight_power_map, Finsupp.weight_apply, Finsupp.sum, monomial_weight, Pi.one_apply, one_mul, Nat.cast_sum,
    Finset.sum_mul, Finset.sum_div, smul_eq_mul, nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow]
  exact Finset.sum_congr rfl fun v _ => by rw [pow_succ]; ring

theorem evaluation_vanishes_on_inl_support (den : MvPolynomial α (WittVector p K))
    (num : β → MvPolynomial α (WittVector p K)) {I : grid_index_type fun _ : α ⊕ β => n} {v : tree_node_tree_pullback_submodule fun _ : α ⊕ β => n}
    (boolean_component_weight : v ∈ I.support) {a : α} (ha : v.1.1 = Sum.inl a) :
    ev K _ (witt_vector_right_component p K n den num) (monomial I 1) = 0 := by
  rw [ev, aeval_monomial, map_one, one_mul, Finsupp.prod]
  refine Finset.prod_eq_zero boolean_component_weight ?_
  rw [ha]
  simp [witt_vector_right_component, Finsupp.mem_support_iff.1 boolean_component_weight]

omit [Fact p.Prime] in
theorem pull_as_rename (N : witt_mv_polynomial K n α) :
    pull p K n (Sum.inl : α → α ⊕ β) N =
      rename (fun v : tree_node_tree_pullback_submodule fun _ : α => n => (⟨(Sum.inl v.1.1, v.1.2), v.2⟩ : tree_node_tree_pullback_submodule fun _ : α ⊕ β => n)) N := by
  refine congrArg (fun f : witt_mv_polynomial K n α →ₐ[K] witt_mv_polynomial K n (α ⊕ β) => f N) (MvPolynomial.algHom_ext fun v => ?_)
  rw [pull, ev_X_eq_coeff]
  erw [rename_X]
  simp [teichm_ller_lift, v.2]
  rfl

theorem derivative_vanishes_on_inr_support_witt_vector_filtration_and_weighted_graded_2 [Fintype α] [Fintype β] (N : witt_mv_polynomial K n α) {J : grid_index_type fun _ : α ⊕ β => n} {v : tree_node_tree_pullback_submodule fun _ : α ⊕ β => n}
    (boolean_component_weight : v ∈ J.support) {l : β} (hl : v.1.1 = Sum.inr l) :
    D p K J (pull p K n Sum.inl N) = 0 := by
  classical
  let ω : α ⊕ β → ℝ := Sum.elim (fun _ => 0) fun _ => 1
  have hω : ∀ x, 0 ≤ ω x := by intro x; cases x <;> simp [ω]
  have h0 : pull p K n Sum.inl N ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K ω 0 := by
    rw [pull_as_rename]
    refine mem_closed_sublevel_iff.2 fun b hb => ?_
    have h_generic : ∀ u ∈ b.support, ω u.1.1 = 0 := by
      intro u hu
      obtain ⟨w, -, rfl⟩ := Finset.mem_image.1 (vars_rename _ _ ((mem_vars_iff_mem_support u).2 ⟨b, hb, hu⟩))
      simp [ω]
    simp only [dual_vector_sum_formula, Finsupp.weight_apply, Finsupp.sum]
    exact (Finset.sum_eq_zero fun u hu => by rw [h_generic u hu, zero_mul, smul_zero]).le
  have h1 := derivative_mem_valuation_set_graded_ideal_witt_constructions_2 J h0
  have hpos : 0 < dual_vector_sum_formula p ω J := by
    simp only [dual_vector_sum_formula, Finsupp.weight_apply, Finsupp.sum]
    refine Finset.sum_pos' (fun u _ => smul_nonneg (Nat.zero_le _) (mul_nonneg (hω _) (weight_positive_graded_ideal_witt_constructions u).le))
      ⟨v, boolean_component_weight, ?_⟩
    rw [hl]
    exact smul_pos (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 boolean_component_weight)) (by simpa [ω] using weight_positive_graded_ideal_witt_constructions v)
  rw [← MvPolynomial.support_eq_empty]
  by_contra kernel_nonzero_3
  obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.2 kernel_nonzero_3
  have := (mem_closed_sublevel_iff.1 h1) a ha
  have := weighted_sum_nonneg_graded_ideal_witt_constructions (p := p) hω a
  linarith

theorem derivative_of_one_vanishes {ι : Type} {dep : ι → ℕ} {I : grid_index_type dep} (hI : I ≠ 0) : D p K I 1 = 0 := by
  classical
  rw [D_eq_coeff, map_one, coeff_one]
  exact ite_eq_right_iff.2 fun h => absurd h (Ne.symm hI)

theorem expansion_formula_witt_vector_filtration_and_weighted_graded [Fintype α] [Fintype β] (den : MvPolynomial α (WittVector p K))
    (num : β → MvPolynomial α (WittVector p K)) (t : ℕ) (A : witt_mv_polynomial K n (α ⊕ β)) :
    frobenius_like_linear_map p K n den num t A = ∑ I ∈ strict_weight_filter p (fun _ : α ⊕ β => n) t, D p K I A *
      ((witt_vector_inl_embedding p K n den).coeff 0 ^ (n * (p ^ (n - 1) * t - weight_power_map p I)) *
        ev K _ (witt_vector_right_component p K n den num) (monomial I 1)) := by
  simp [frobenius_like_linear_map, LinearMap.sum_apply, mul_assoc]

theorem membership_in_iff_weight_lt {ι : Type} [Finite ι] {t : ℝ} {I : grid_index_type fun _ : ι => n} :
    I ∈ strict_weight_filter p (fun _ : ι => n) t ↔ dual_vector_sum_formula p 1 I < t := by
  simp only [strict_weight_filter, bounded_weight_finset_witt_vector_filtration_and_weighted_graded, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  exact ⟨fun h => h.2, fun h => ⟨h.le, h⟩⟩

end

theorem main_theorem_9 : pull_compatibility := by
  intro p _ K _ _ n α β _ _ den num t N A
  classical
  rw [expansion_formula_witt_vector_filtration_and_weighted_graded, expansion_formula_witt_vector_filtration_and_weighted_graded, Finset.mul_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  by_cases hI : ∃ v ∈ I.support, ∃ a, v.1.1 = Sum.inl a
  · obtain ⟨v, boolean_component_weight, a, ha⟩ := hI
    rw [evaluation_vanishes_on_inl_support den num boolean_component_weight ha]
    simp
  simp only [not_exists, not_and] at hI
  have hD : D p K I (pull p K n Sum.inl N * A) = pull p K n Sum.inl N * D p K I A := by
    rw [hasse_derivative_mul, Finset.sum_eq_single (0, I)]
    · rw [diameter_zero]
      rfl
    · intro q hq kernel_nonzero_3
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
      have integral_valued_implies_bounded_denominator : q.1 ≠ 0 := by
        intro h
        apply kernel_nonzero_3
        ext1
        · exact h
        · simpa [h] using hq
      obtain ⟨v, boolean_component_weight⟩ := Finsupp.support_nonempty_iff.2 integral_valued_implies_bounded_denominator
      have h_v_exists : v ∈ I.support := by
        rw [Finsupp.mem_support_iff] at boolean_component_weight ⊢
        rw [← hq, Finsupp.add_apply]
        omega
      rcases h : v.1.1 with a | l
      · exact absurd h (hI v h_v_exists a)
      · rw [derivative_vanishes_on_inr_support_witt_vector_filtration_and_weighted_graded_2 N boolean_component_weight h, zero_mul]
    · intro h
      exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.2 (zero_add I)) h
  rw [hD]
  ring

theorem corollary_pull_power_identity : pull_power_identity := by
  intro p _ K _ _ n α β _ _ den num t hn ht
  rw [expansion_formula_witt_vector_filtration_and_weighted_graded, Finset.sum_eq_single 0]
  · rw [diameter_zero]
    simp only [Module.End.one_apply, weight_power_map, map_zero, Nat.sub_zero, ← one_def, map_one, mul_one,
      one_mul, witt_denominator_power, witt_vector_inl_embedding]
    rw [← pow_mul]
    congr 1
    ring
  · intro I _ hI
    rw [derivative_of_one_vanishes hI, zero_mul]
  · intro h
    exact absurd (membership_in_iff_weight_lt.2 (by simp [dual_vector_sum_formula]; exact_mod_cast ht)) h

section degree
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ}

theorem norm_set_monotone_in_threshold {ι : Type} {ω : ι → ℝ} {γ γ' : ℝ} {Q : witt_mv_polynomial K n ι} (h : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K ω γ)
    (hγ : γ ≤ γ') : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K ω γ' :=
  mem_closed_sublevel_iff.2 fun a ha => (mem_closed_sublevel_iff.1 h a ha).trans hγ

theorem one_in_norm_set {ι : Type} {ω : ι → ℝ} {γ : ℝ} (hγ : 0 ≤ γ) : (1 : witt_mv_polynomial K n ι) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K ω γ := by
  classical
  refine mem_closed_sublevel_iff.2 fun a ha => ?_
  rw [MvPolynomial.mem_support_iff, coeff_one] at ha
  have h0 : a = 0 := by
    by_contra h
    exact ha (ite_eq_right_iff.2 fun h' => absurd h' (Ne.symm h))
  subst h0
  simpa [dual_vector_sum_formula] using hγ

def filtration_from_scaling {ι : Type} (τ : ι → ℝ) (u : ℝ) : valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant (witt_mv_polynomial K n ι) where
  F x := (weight_le_submodule_graded_ideal_witt_constructions_2 p _ K τ (x * u)).toAddSubgroup
  one := by
    show (1 : witt_mv_polynomial K n ι) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K τ (((0 : ℤ) : ℝ) * u)
    rw [Int.cast_zero, zero_mul]
    exact one_in_norm_set le_rfl
  mul := fun {x y a b} ha hb => by
    show a * b ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K τ (((x + y : ℤ) : ℝ) * u)
    rw [Int.cast_add, add_mul]
    exact mul_mem_valuation_set_graded_ideal_witt_constructions_2 ha hb

theorem eval_monomial_coeff_bound_witt_vector_filtration_and_weighted_graded_2 {ι κ : Type} {τ : ι → ℝ} (z : main_hypothesis_structure_valuation_geometric_conditions_2 p κ (witt_mv_polynomial K n ι)) (a : ℝ)
    (hz : ∀ v : tree_node_tree_pullback_submodule fun _ : κ => n, (z v.1.1).coeff v.1.2 ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K τ (a * monomial_weight p v)) (I : grid_index_type fun _ : κ => n) :
    ev K _ z (monomial I 1) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K τ (a * dual_vector_sum_formula p 1 I) := by
  classical
  have key : ∀ s : Finset (tree_node_tree_pullback_submodule fun _ : κ => n), (∏ v ∈ s, (z v.1.1).coeff v.1.2 ^ I v) ∈
      weight_le_submodule_graded_ideal_witt_constructions_2 p _ K τ (∑ v ∈ s, (I v : ℝ) * (a * monomial_weight p v)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using one_in_norm_set (p := p) (K := K) (n := n) (ω := τ) le_rfl
    | insert v s boolean_component_weight ih =>
      rw [Finset.prod_insert boolean_component_weight, Finset.sum_insert boolean_component_weight]
      exact mul_mem_valuation_set_graded_ideal_witt_constructions_2 (pow_mem_valuation_set_graded_ideal_witt_constructions_2 (hz v) _) ih
  have e : a * dual_vector_sum_formula p 1 I = ∑ v ∈ I.support, (I v : ℝ) * (a * monomial_weight p v) := by
    simp only [dual_vector_sum_formula, Finsupp.weight_apply, Finsupp.sum, Pi.one_apply, one_mul, nsmul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ => by ring
  rw [e, ev, aeval_monomial, map_one, one_mul, Finsupp.prod]
  exact key _

theorem rational_function_coeff_bound [CharP K p] {α β : Type} (hID : frobenius_coefficient_bound_witt_vector_filtration_and_weighted_graded_2) (h_nm : homogeneous_degree_bounds_2)
    (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) {c : ℕ}
    (hden : den.totalDegree ≤ c) (hnum : ∀ l, (num l).totalDegree ≤ c) {τ : α ⊕ β → ℝ} {t₀ : ℝ}
    (h0 : 0 ≤ t₀) (hτ : ∀ l, 0 ≤ τ l ∧ τ l ≤ t₀) (v : tree_node_tree_pullback_submodule fun _ : α ⊕ β => n) :
    (witt_vector_right_component p K n den num v.1.1).coeff v.1.2 ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K τ (t₀ * (n * c + 1) * monomial_weight p v) := by
  have boolean_component_weight : v.1.2 < n := v.2
  rcases h : v.1.1 with a | l
  · simp [witt_vector_right_component]
  have hR := h_nm p K n α β den num c τ t₀ hden hnum h0 hτ
  let u : ℝ := t₀ * p / (p : ℝ) ^ n
  have hrel : valuation_weight_filtration.coeff_in_filter_scaled (filtration_from_scaling (p := p) (K := K) (n := n) τ u) ((c : ℤ) + 1) (n - 1) (rel p K n den num l) := by
    intro j hj
    have hb := (hR j (by omega)).2 l
    show _ ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K τ (((((c : ℤ) + 1) * (p : ℤ) ^ j : ℤ) : ℝ) * u)
    have e : t₀ * (c + 1) * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) = ((((c : ℤ) + 1) * (p : ℤ) ^ j : ℤ) : ℝ) * u := by
      simp only [u]
      push_cast
      ring
    rwa [e] at hb
  have hinv : valuation_weight_filtration.coeff_in_filter_scaled (filtration_from_scaling (p := p) (K := K) (n := n) τ u) (((n : ℤ) - 1) * c) (n - 1)
      (-witt_partial_sum n (witt_vector_inl_embedding p K n (β := β) den)) := by
    intro j hj
    have hb := (hID p K n (α ⊕ β) τ (t₀ * c) (witt_vector_inl_embedding p K n den) (fun j hj => (hR j hj).1) j (by omega)).2
    show _ ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K τ (((((n : ℤ) - 1) * c * (p : ℤ) ^ j : ℤ) : ℝ) * u)
    have e : ((n : ℝ) - 1) * (t₀ * c) * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) =
        ((((n : ℤ) - 1) * c * (p : ℤ) ^ j : ℤ) : ℝ) * u := by
      simp only [u]
      push_cast
      ring
    rwa [e] at hb
  have hb := valuation_weight_filtration.coeff_in_filter_scaled.mul hrel hinv v.1.2 (by omega)
  have e : (((((c : ℤ) + 1) + ((n : ℤ) - 1) * c) * (p : ℤ) ^ v.1.2 : ℤ) : ℝ) * u = t₀ * (n * c + 1) * monomial_weight p v := by
    simp only [u, monomial_weight]
    push_cast
    ring
  change (rel p K n den num l * -witt_partial_sum n (witt_vector_inl_embedding p K n den)).coeff v.1.2 ∈ _
  exact e ▸ hb

end degree

theorem witt_vector_ring_homomorphism : combined_pullback_lemmas := by
  intro hID h_nm p _ K _ _ n α β _ _ den num c t hn hden hnum τ t₀ γ A h0 hτ hA
  classical
  rw [expansion_formula_witt_vector_filtration_and_weighted_graded]
  refine Submodule.sum_mem _ fun I hI => ?_
  have hd := membership_in_iff_weight_lt.1 hI
  have hR := h_nm p K n α β den num c τ t₀ hden hnum h0 hτ
  set L := weight_power_map p I with hL
  set q : ℝ := (p : ℝ) / (p : ℝ) ^ n with hq
  have zero_character_bounded_denominator : 0 < q := by
    have : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
    positivity
  have h_pow_bound_2 : ((p ^ (n - 1) : ℕ) : ℝ) * q = 1 := by
    have : ((p ^ (n - 1) : ℕ) : ℝ) * p = (p : ℝ) ^ n := by
      rw [Nat.cast_pow, ← pow_succ, Nat.sub_add_cancel hn]
    rw [hq, ← mul_div_assoc, this, div_self (pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero))]
  have h_l_exists : (L : ℝ) * q = dual_vector_sum_formula p 1 I := by
    rw [weight_formula_witt_vector_filtration_and_weighted_graded, hq, mul_div_assoc]
  have h_exp_growth : L ≤ p ^ (n - 1) * t := by
    have h1 : (L : ℝ) * q < ((p ^ (n - 1) * t : ℕ) : ℝ) * q := by
      rw [h_l_exists, Nat.cast_mul, mul_comm (((p ^ (n - 1) : ℕ) : ℝ)), mul_assoc, h_pow_bound_2, mul_one]
      exact hd
    exact_mod_cast (lt_of_mul_lt_mul_right h1 zero_character_bounded_denominator.le).le
  have h_denom_witness := pow_mem_valuation_set_graded_ideal_witt_constructions_2 (hR 0 hn).1 (n * (p ^ (n - 1) * t - L))
  have h_coeff_bound_8 := eval_monomial_coeff_bound_witt_vector_filtration_and_weighted_graded_2 (witt_vector_right_component p K n den num) (t₀ * (n * c + 1))
    (rational_function_coeff_bound hID h_nm den num hden hnum h0 hτ) I
  refine norm_set_monotone_in_threshold (mul_mem_valuation_set_graded_ideal_witt_constructions_2 (derivative_mem_valuation_set_graded_ideal_witt_constructions_2 I hA) (mul_mem_valuation_set_graded_ideal_witt_constructions_2 h_denom_witness h_coeff_bound_8)) ?_
  have he : ((n * (p ^ (n - 1) * t - L) : ℕ) : ℝ) * (t₀ * c * ((p : ℝ) ^ (0 + 1) / (p : ℝ) ^ n)) =
      n * t₀ * c * (t - dual_vector_sum_formula p 1 I) := by
    rw [Nat.cast_mul, Nat.cast_sub h_exp_growth, Nat.cast_mul, zero_add, pow_one, ← hq]
    linear_combination (n * t₀ * c * t) * h_pow_bound_2 - (n * t₀ * c) * h_l_exists
  rw [he]
  have h1 : t₀ * dual_vector_sum_formula p 1 I ≤ t₀ * t := mul_le_mul_of_nonneg_left hd.le h0
  have h2 : 0 ≤ t₀ * c * t := by positivity
  have h3 := weighted_sum_nonneg_graded_ideal_witt_constructions (p := p) (fun l => (hτ l).1) I
  push_cast
  nlinarith

section perturbed_point
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ}

theorem one_in_zero_radius_ball {ι : Type} {ω : ι → ℝ} : (1 : witt_mv_polynomial K n ι) ∈ weight_eq_submodule p _ K ω 0 := by
  classical
  refine mem_valuation_set_iff_val_eq.2 fun a ha => ?_
  rw [MvPolynomial.mem_support_iff, coeff_one] at ha
  have h0 : a = 0 := by
    by_contra h
    exact ha (ite_eq_right_iff.2 fun h' => absurd h' (Ne.symm h))
  subst h0
  simp [dual_vector_sum_formula]

theorem gauss_norm_ball_submultiplicative {ι : Type} {ω : ι → ℝ} (a a' : ℝ) :
    weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K ω a * weight_le_submodule_graded_ideal_witt_constructions_2 p _ K ω a' ≤ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K ω (a + a') :=
  Submodule.mul_le.2 fun _ hx _ hy => mul_mem_valuation_set_graded_ideal_witt_constructions_2 hx hy

theorem scaled_gauss_ball_submultiplicative {ι κ : Type} (r : main_hypothesis_structure_valuation_geometric_conditions_2 p κ (witt_mv_polynomial K n ι)) (w w' : ℝ) :
    evaluation_submodule_witt_vector_filtration_and_weighted_graded p K n w r * evaluation_submodule_witt_vector_filtration_and_weighted_graded p K n w' r ≤ evaluation_submodule_witt_vector_filtration_and_weighted_graded p K n (w + w') r := by
  refine Submodule.mul_le.2 fun x hx y hy => ?_
  obtain ⟨X, hX, rfl⟩ := Submodule.mem_map.1 hx
  obtain ⟨Y, hY, rfl⟩ := Submodule.mem_map.1 hy
  exact Submodule.mem_map.2 ⟨X * Y, mul_mem_valuation_set_graded_ideal_witt_constructions_4 hX hY, by simp only [AlgHom.toLinearMap_apply, map_mul]⟩

theorem scaled_ball_product_containment {ι κ : Type} (r : main_hypothesis_structure_valuation_geometric_conditions_2 p κ (witt_mv_polynomial K n ι)) (a : ℝ) {w w' : ℝ} {x y : witt_mv_polynomial K n ι}
    (hx : x ∈ evaluation_submodule_witt_vector_filtration_and_weighted_graded p K n w r * weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 (a * w)) (hy : y ∈ evaluation_submodule_witt_vector_filtration_and_weighted_graded p K n w' r * weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 (a * w')) :
    x * y ∈ evaluation_submodule_witt_vector_filtration_and_weighted_graded p K n (w + w') r * weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 (a * (w + w')) := by
  have h := Submodule.mul_mem_mul hx hy
  rw [mul_mul_mul_comm] at h
  rw [mul_add]
  exact mul_le_mul' (scaled_gauss_ball_submultiplicative r w w') (gauss_norm_ball_submultiplicative _ _) h

theorem one_in_zero_scaled_ball {ι κ : Type} (r : main_hypothesis_structure_valuation_geometric_conditions_2 p κ (witt_mv_polynomial K n ι)) (a : ℝ) :
    (1 : witt_mv_polynomial K n ι) ∈ evaluation_submodule_witt_vector_filtration_and_weighted_graded p K n 0 r * weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 (a * 0) := by
  rw [← mul_one (1 : witt_mv_polynomial K n ι), mul_zero]
  exact Submodule.mul_mem_mul (Submodule.mem_map.2 ⟨1, one_in_zero_radius_ball, by simp only [AlgHom.toLinearMap_apply, map_one]⟩) (one_in_norm_set le_rfl)

theorem eval_monomial_scaled_ball_bound {ι κ σ : Type} (r : main_hypothesis_structure_valuation_geometric_conditions_2 p κ (witt_mv_polynomial K n ι)) (z : main_hypothesis_structure_valuation_geometric_conditions_2 p σ (witt_mv_polynomial K n ι)) (a : ℝ)
    (hz : ∀ v : tree_node_tree_pullback_submodule fun _ : σ => n, (z v.1.1).coeff v.1.2 ∈ evaluation_submodule_witt_vector_filtration_and_weighted_graded p K n (monomial_weight p v) r * weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 (a * monomial_weight p v))
    (I : grid_index_type fun _ : σ => n) :
    ev K _ z (monomial I 1) ∈ evaluation_submodule_witt_vector_filtration_and_weighted_graded p K n (dual_vector_sum_formula p 1 I) r * weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 (a * dual_vector_sum_formula p 1 I) := by
  classical
  have house_pow_le_pow_house : ∀ (v : tree_node_tree_pullback_submodule fun _ : σ => n) (k : ℕ), (z v.1.1).coeff v.1.2 ^ k ∈
      evaluation_submodule_witt_vector_filtration_and_weighted_graded p K n (k * monomial_weight p v) r * weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 (a * (k * monomial_weight p v)) := by
    intro v k
    induction k with
    | zero => simpa using one_in_zero_scaled_ball r a
    | succ k ih =>
      rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
      exact scaled_ball_product_containment r a ih (hz v)
  have key : ∀ s : Finset (tree_node_tree_pullback_submodule fun _ : σ => n), (∏ v ∈ s, (z v.1.1).coeff v.1.2 ^ I v) ∈
      evaluation_submodule_witt_vector_filtration_and_weighted_graded p K n (∑ v ∈ s, (I v : ℝ) * monomial_weight p v) r * weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 (a * ∑ v ∈ s, (I v : ℝ) * monomial_weight p v) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using one_in_zero_scaled_ball r a
    | insert v s boolean_component_weight ih =>
      rw [Finset.prod_insert boolean_component_weight, Finset.sum_insert boolean_component_weight]
      exact scaled_ball_product_containment r a (house_pow_le_pow_house v (I v)) ih
  have e : dual_vector_sum_formula p 1 I = ∑ v ∈ I.support, (I v : ℝ) * monomial_weight p v := by
    simp only [dual_vector_sum_formula, Finsupp.weight_apply, Finsupp.sum, Pi.one_apply, one_mul, nsmul_eq_mul]
  rw [e, ev, aeval_monomial, map_one, one_mul, Finsupp.prod]
  exact key _

theorem power_coefficient_bound_witt_vector_filtration_and_weighted_graded {ι κ : Type} {τ : ι → ℝ} {a : ℝ} {Q : witt_mv_polynomial K n ι} (hn : 0 < n)
    {I : grid_index_type fun _ : κ => n} {x : ℕ} (hI : dual_vector_sum_formula p 1 I ≤ x)
    (hQ : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K τ (a * ((p : ℝ) ^ (0 + 1) / (p : ℝ) ^ n))) :
    weight_power_map p I ≤ p ^ (n - 1) * x ∧
      Q ^ (n * (p ^ (n - 1) * x - weight_power_map p I)) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K τ (n * a * (x - dual_vector_sum_formula p 1 I)) := by
  set L := weight_power_map p I
  set q : ℝ := (p : ℝ) / (p : ℝ) ^ n with hq
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have zero_character_bounded_denominator : 0 < q := by positivity
  have h_pow_bound_2 : ((p ^ (n - 1) : ℕ) : ℝ) * q = 1 := by
    have : ((p ^ (n - 1) : ℕ) : ℝ) * p = (p : ℝ) ^ n := by
      rw [Nat.cast_pow, ← pow_succ, Nat.sub_add_cancel hn]
    rw [hq, ← mul_div_assoc, this, div_self (pow_ne_zero _ hp0.ne')]
  have h_l_exists : (L : ℝ) * q = dual_vector_sum_formula p 1 I := by
    rw [weight_formula_witt_vector_filtration_and_weighted_graded, hq, mul_div_assoc]
  have l_x_prime_eq : L ≤ p ^ (n - 1) * x := by
    have h1 : (L : ℝ) * q ≤ ((p ^ (n - 1) * x : ℕ) : ℝ) * q := by
      rw [h_l_exists, Nat.cast_mul, mul_comm (((p ^ (n - 1) : ℕ) : ℝ)), mul_assoc, h_pow_bound_2, mul_one]
      exact hI
    exact_mod_cast le_of_mul_le_mul_right h1 zero_character_bounded_denominator
  refine ⟨l_x_prime_eq, ?_⟩
  have he : ((n * (p ^ (n - 1) * x - L) : ℕ) : ℝ) * (a * ((p : ℝ) ^ (0 + 1) / (p : ℝ) ^ n)) =
      n * a * (x - dual_vector_sum_formula p 1 I) := by
    rw [Nat.cast_mul, Nat.cast_sub l_x_prime_eq, Nat.cast_mul, zero_add, pow_one, ← hq]
    linear_combination (n * a * x) * h_pow_bound_2 - (n * a) * h_l_exists
  have h := pow_mem_valuation_set_graded_ideal_witt_constructions_2 hQ (n * (p ^ (n - 1) * x - L))
  rwa [he] at h

end perturbed_point

theorem witt_vector_property : composite_prop_witt_vector := by
  intro twisted_period_cond cone_element_from_finset h_nm p _ K _ _ n α β _ _ den num c t hn ht hden hnum scaled_eval_bound b A product_valuation_bound_relation_valuation_construction hA hV
  classical
  have htb' : (t : ℝ) ≤ b := by exact_mod_cast product_valuation_bound_relation_valuation_construction
  have hR1 := h_nm p K n α β den num c 1 1 hden hnum zero_le_one fun _ => ⟨zero_le_one, le_rfl⟩
  have h_denom_witness := (hR1 0 hn).1
  set f : grid_index_type (fun _ : α ⊕ β => n) → witt_mv_polynomial K n (α ⊕ β) := fun I => D p K I A *
    ((witt_vector_inl_embedding p K n (β := β) den).coeff 0 ^ (n * (p ^ (n - 1) * b - weight_power_map p I)) *
      ev K _ (witt_vector_right_component p K n den num) (monomial I 1)) with hf
  have ideal_restriction_norm_bound : witt_denominator_power p K n (β := β) den ^ (n * (b - t)) * frobenius_like_linear_map p K n den num t A =
      ∑ I ∈ strict_weight_filter p (fun _ : α ⊕ β => n) t, f I := by
    rw [expansion_formula_witt_vector_filtration_and_weighted_graded, Finset.mul_sum]
    refine Finset.sum_congr rfl fun I hI => ?_
    have hL := (power_coefficient_bound_witt_vector_filtration_and_weighted_graded hn (membership_in_iff_weight_lt.1 hI).le h_denom_witness).1
    have h_good_structure_bound : weight_power_map p I ≤ p ^ (n - 1) * b := hL.trans (Nat.mul_le_mul_left _ product_valuation_bound_relation_valuation_construction)
    have e : p ^ (n - 1) * (n * (b - t)) + n * (p ^ (n - 1) * t - weight_power_map p I) =
        n * (p ^ (n - 1) * b - weight_power_map p I) := by
      zify [product_valuation_bound_relation_valuation_construction, hL, h_good_structure_bound]
      ring
    simp only [hf, witt_denominator_power, witt_vector_inl_embedding]
    rw [← e, pow_add, pow_mul]
    ring
  have hsplit := Finset.sum_filter_add_sum_filter_not (bounded_weight_finset_witt_vector_filtration_and_weighted_graded p (fun _ : α ⊕ β => n) b)
    (fun I => dual_vector_sum_formula p 1 I < t) f
  have weight_filter_eq : (bounded_weight_finset_witt_vector_filtration_and_weighted_graded p (fun _ : α ⊕ β => n) b).filter (fun I => dual_vector_sum_formula p 1 I < t) = strict_weight_filter p _ t := by
    ext I
    simp only [strict_weight_filter, bounded_weight_finset_witt_vector_filtration_and_weighted_graded, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨-, h⟩
      exact ⟨h.le, h⟩
    · rintro ⟨-, h⟩
      exact ⟨h.le.trans htb', h⟩
  have sum_f_eq_zero : ∑ I ∈ bounded_weight_finset_witt_vector_filtration_and_weighted_graded p (fun _ : α ⊕ β => n) b, f I = 0 := twisted_period_cond p K n α β den num b A hn scaled_eval_bound hA hV
  rw [weight_filter_eq, sum_f_eq_zero] at hsplit
  rw [ideal_restriction_norm_bound, eq_neg_of_add_eq_zero_left hsplit]
  refine Submodule.neg_mem _ (Submodule.sum_mem _ fun I hI => ?_)
  rw [Finset.mem_filter] at hI
  have pairing_le_b : dual_vector_sum_formula p 1 I ≤ b := by
    have := hI.1
    simp only [bounded_weight_finset_witt_vector_filtration_and_weighted_graded, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at this
    exact this
  have h_index : (t : ℝ) ≤ dual_vector_sum_formula p 1 I := not_lt.1 hI.2
  have moller_character_formula : 0 ≤ dual_vector_sum_formula p 1 I := weighted_sum_nonneg_graded_ideal_witt_constructions (fun _ => zero_le_one) I
  have hm := eval_monomial_scaled_ball_bound (rel p K n den num) (witt_vector_right_component p K n den num) (((n : ℝ) - 1) * c)
    (fun v => by
      rcases h : v.1.1 with a | l
      · simp [witt_vector_right_component]
      · have := cone_element_from_finset p K n α β den num c hden hnum l v.1.2 v.2
        simpa [monomial_weight, mul_assoc] using this) I
  have h_eval_le_perturbed : evaluation_submodule_witt_vector_filtration_and_weighted_graded p K n (dual_vector_sum_formula p 1 I) (rel p K n den num) ≤ perturbed_point p K n t b (rel p K n den num) :=
    Submodule.map_mono fun Q hQ => ⟨mem_closed_superlevel_iff.2 fun a ha => (mem_valuation_set_iff_val_eq.1 hQ a ha).symm ▸ h_index,
      mem_closed_sublevel_iff.2 fun a ha => (mem_valuation_set_iff_val_eq.1 hQ a ha).symm ▸ pairing_le_b⟩
  have house_pow_le_pow_house := (power_coefficient_bound_witt_vector_filtration_and_weighted_graded hn pairing_le_b h_denom_witness).2
  have hy := mul_mem_valuation_set_graded_ideal_witt_constructions_2 (derivative_mem_valuation_set_graded_ideal_witt_constructions_2 I hA) house_pow_le_pow_house
  have hx := Submodule.mul_mem_mul (mul_le_mul' h_eval_le_perturbed le_rfl hm) hy
  rw [mul_assoc] at hx
  have hle : ((n : ℝ) - 1) * c * dual_vector_sum_formula p 1 I + ((b : ℝ) - dual_vector_sum_formula p 1 I + n * (1 * c) * (b - dual_vector_sum_formula p 1 I)) ≤
      ((b + n * c * b : ℕ) : ℝ) := by
    push_cast
    have : 0 ≤ (c : ℝ) * dual_vector_sum_formula p 1 I := by positivity
    nlinarith
  have hfI : f I = ev K _ (witt_vector_right_component p K n den num) (monomial I 1) * (D p K I A *
      (witt_vector_inl_embedding p K n (β := β) den).coeff 0 ^ (n * (p ^ (n - 1) * b - weight_power_map p I))) := by
    simp only [hf]
    ring
  rw [hfI]
  exact mul_le_mul' le_rfl ((gauss_norm_ball_submultiplicative _ _).trans fun Q hQ => norm_set_monotone_in_threshold hQ hle) hx

end bounded_height_framework.height_bound_implications.derivation_on_polynomial_ring
