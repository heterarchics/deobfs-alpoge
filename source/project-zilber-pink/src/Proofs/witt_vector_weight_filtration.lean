module
public import Proofs.witt_vector_filtration_6

@[expose] public section

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.height_bound_implications.principal_element_conditions
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework.height_bound_implications.rational_point_def

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {α β : Type}

omit [Fact p.Prime] in
theorem weight_formula_witt_vector_filtration_and_weighted_graded {ι : Type} (I : spanning_communicator_condition fun _ : ι => n) :
    degree_2 p 1 I = finsupp_p_weight p I * (p : ℝ) / (p : ℝ) ^ n := by
  simp only [degree_2, finsupp_p_weight, Finsupp.weight_apply, Finsupp.sum, dvd_map, Pi.one_apply, one_mul, Nat.cast_sum,
    Finset.sum_mul, Finset.sum_div, smul_eq_mul, nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow]
  exact Finset.sum_congr rfl fun v _ => by rw [pow_succ]; ring

theorem evaluation_vanishes_on_inl_support (den : MvPolynomial α (WittVector p K))
    (num : β → MvPolynomial α (WittVector p K)) {I : spanning_communicator_condition fun _ : α ⊕ β => n} {v : tree_node_tree_pullback_submodule fun _ : α ⊕ β => n}
    (boolean_component_weight : v ∈ I.support) {a : α} (ha : v.1.1 = Sum.inl a) :
    ev K _ (witt_vector_right_component p K n den num) (monomial I 1) = 0 := by
  rw [ev, aeval_monomial, map_one, one_mul, Finsupp.prod]
  refine Finset.prod_eq_zero boolean_component_weight ?_
  rw [ha]
  simp [witt_vector_right_component, Finsupp.mem_support_iff.1 boolean_component_weight]

omit [Fact p.Prime] in
theorem pull_as_rename (N : local_chart_data_theta_series_lie_algebra K n α) :
    pull p K n (Sum.inl : α → α ⊕ β) N =
      rename (fun v : tree_node_tree_pullback_submodule fun _ : α => n => (⟨(Sum.inl v.1.1, v.1.2), v.2⟩ : tree_node_tree_pullback_submodule fun _ : α ⊕ β => n)) N := by
  refine congrArg (fun f : local_chart_data_theta_series_lie_algebra K n α →ₐ[K] local_chart_data_theta_series_lie_algebra K n (α ⊕ β) => f N) (MvPolynomial.algHom_ext fun v => ?_)
  rw [pull, ev_coeff]
  erw [rename_X]
  simp [teichm_ller_lift, v.2]
  rfl

theorem derivative_vanishes_on_inr_support_witt_vector_filtration_and_weighted_graded_2 [Fintype α] [Fintype β] (N : local_chart_data_theta_series_lie_algebra K n α) {J : spanning_communicator_condition fun _ : α ⊕ β => n} {v : tree_node_tree_pullback_submodule fun _ : α ⊕ β => n}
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
    simp only [degree_2, Finsupp.weight_apply, Finsupp.sum]
    exact (Finset.sum_eq_zero fun u hu => by rw [h_generic u hu, zero_mul, smul_zero]).le
  have h1 := mem_set_div_grade J h0
  have hpos : 0 < degree_2 p ω J := by
    simp only [degree_2, Finsupp.weight_apply, Finsupp.sum]
    refine Finset.sum_pos' (fun u _ => smul_nonneg (Nat.zero_le _) (mul_nonneg (hω _) (weight_positive_graded_ideal_witt_constructions u).le))
      ⟨v, boolean_component_weight, ?_⟩
    rw [hl]
    exact smul_pos (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 boolean_component_weight)) (by simpa [ω] using weight_positive_graded_ideal_witt_constructions v)
  rw [← MvPolynomial.support_eq_empty]
  by_contra kernel_nonzero
  obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.2 kernel_nonzero
  have := (mem_closed_sublevel_iff.1 h1) a ha
  have := weighted_sum_nonneg_graded_ideal_witt_constructions (p := p) hω a
  linarith

theorem derivative_of_one_vanishes {ι : Type} {dep : ι → ℕ} {I : spanning_communicator_condition dep} (hI : I ≠ 0) : D p K I 1 = 0 := by
  classical
  rw [d_eq_coeff_of, map_one, coeff_one]
  exact ite_eq_right_iff.2 fun h => absurd h (Ne.symm hI)

theorem expansion_formula_witt_vector_filtration_and_weighted_graded [Fintype α] [Fintype β] (den : MvPolynomial α (WittVector p K))
    (num : β → MvPolynomial α (WittVector p K)) (t : ℕ) (A : local_chart_data_theta_series_lie_algebra K n (α ⊕ β)) :
    frobenius_like_linear_map p K n den num t A = ∑ I ∈ strict_weight_filter p (fun _ : α ⊕ β => n) t, D p K I A *
      ((witt_vector_inl_embedding p K n den).coeff 0 ^ (n * (p ^ (n - 1) * t - finsupp_p_weight p I)) *
        ev K _ (witt_vector_right_component p K n den num) (monomial I 1)) := by
  simp [frobenius_like_linear_map, LinearMap.sum_apply, mul_assoc]

theorem membership_in_iff_weight_lt {ι : Type} [Finite ι] {t : ℝ} {I : spanning_communicator_condition fun _ : ι => n} :
    I ∈ strict_weight_filter p (fun _ : ι => n) t ↔ degree_2 p 1 I < t := by
  simp only [strict_weight_filter, bounded_weight_finset_witt_vector_filtration_and_weighted_graded, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  exact ⟨fun h => h.2, fun h => ⟨h.le, h⟩⟩

end

theorem main_theorem_20 : pull_compatibility := by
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
    rw [D_mul_eq_sum_antidiagonal, Finset.sum_eq_single (0, I)]
    · rw [D_zero]
      rfl
    · intro q hq kernel_nonzero
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
      have integral_valued_implies_bounded_denominator : q.1 ≠ 0 := by
        intro h
        apply kernel_nonzero
        ext1
        · exact h
        · simpa [h] using hq
      obtain ⟨v, boolean_component_weight⟩ := Finsupp.support_nonempty_iff.2 integral_valued_implies_bounded_denominator
      have h_v_exists_3 : v ∈ I.support := by
        rw [Finsupp.mem_support_iff] at boolean_component_weight ⊢
        rw [← hq, Finsupp.add_apply]
        omega
      rcases h : v.1.1 with a | l
      · exact absurd h (hI v h_v_exists_3 a)
      · rw [derivative_vanishes_on_inr_support_witt_vector_filtration_and_weighted_graded_2 N boolean_component_weight h, zero_mul]
    · intro h
      exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.2 (zero_add I)) h
  rw [hD]
  ring

theorem corollary_pull_power_identity : pull_power_identity := by
  intro p _ K _ _ n α β _ _ den num t hn ht
  rw [expansion_formula_witt_vector_filtration_and_weighted_graded, Finset.sum_eq_single 0]
  · rw [D_zero]
    simp only [Module.End.one_apply, finsupp_p_weight, map_zero, Nat.sub_zero, ← one_def, map_one, mul_one,
      one_mul, witt_denominator_power, witt_vector_inl_embedding]
    rw [← pow_mul]
    congr 1
    ring
  · intro I _ hI
    rw [derivative_of_one_vanishes hI, zero_mul]
  · intro h
    exact absurd (membership_in_iff_weight_lt.2 (by simp [degree_2]; exact_mod_cast ht)) h

section degree
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ}

theorem norm_set_monotone_in_threshold {ι : Type} {ω : ι → ℝ} {γ γ' : ℝ} {Q : local_chart_data_theta_series_lie_algebra K n ι} (h : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K ω γ)
    (hγ : γ ≤ γ') : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K ω γ' :=
  mem_closed_sublevel_iff.2 fun a ha => (mem_closed_sublevel_iff.1 h a ha).trans hγ

theorem unit_in_weighted_set {ι : Type} {ω : ι → ℝ} {γ : ℝ} (hγ : 0 ≤ γ) : (1 : local_chart_data_theta_series_lie_algebra K n ι) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K ω γ := by
  classical
  refine mem_closed_sublevel_iff.2 fun a ha => ?_
  rw [MvPolynomial.mem_support_iff, coeff_one] at ha
  have h0 : a = 0 := by
    by_contra h
    exact ha (ite_eq_right_iff.2 fun h' => absurd h' (Ne.symm h))
  subst h0
  simpa [degree_2] using hγ

def filtration_from_scaling {ι : Type} (τ : ι → ℝ) (u : ℝ) : valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant (local_chart_data_theta_series_lie_algebra K n ι) where
  F x := (weight_le_submodule_graded_ideal_witt_constructions_2 p _ K τ (x * u)).toAddSubgroup
  one := by
    show (1 : local_chart_data_theta_series_lie_algebra K n ι) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K τ (((0 : ℤ) : ℝ) * u)
    rw [Int.cast_zero, zero_mul]
    exact unit_in_weighted_set le_rfl
  mul := fun {x y a b} ha hb => by
    show a * b ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K τ (((x + y : ℤ) : ℝ) * u)
    rw [Int.cast_add, add_mul]
    exact mem_set_mul_add_grade ha hb

theorem eval_monomial_coeff_bound_witt_vector_filtration_and_weighted_graded_2 {ι κ : Type} {τ : ι → ℝ} (z : triplet_structure p κ (local_chart_data_theta_series_lie_algebra K n ι)) (a : ℝ)
    (hz : ∀ v : tree_node_tree_pullback_submodule fun _ : κ => n, (z v.1.1).coeff v.1.2 ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K τ (a * dvd_map p v)) (I : spanning_communicator_condition fun _ : κ => n) :
    ev K _ z (monomial I 1) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K τ (a * degree_2 p 1 I) := by
  classical
  have key : ∀ s : Finset (tree_node_tree_pullback_submodule fun _ : κ => n), (∏ v ∈ s, (z v.1.1).coeff v.1.2 ^ I v) ∈
      weight_le_submodule_graded_ideal_witt_constructions_2 p _ K τ (∑ v ∈ s, (I v : ℝ) * (a * dvd_map p v)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using unit_in_weighted_set (p := p) (K := K) (n := n) (ω := τ) le_rfl
    | insert v s boolean_component_weight ih =>
      rw [Finset.prod_insert boolean_component_weight, Finset.sum_insert boolean_component_weight]
      exact mem_set_mul_add_grade (mem_set_mul_pow_grade (hz v) _) ih
  have e : a * degree_2 p 1 I = ∑ v ∈ I.support, (I v : ℝ) * (a * dvd_map p v) := by
    simp only [degree_2, Finsupp.weight_apply, Finsupp.sum, Pi.one_apply, one_mul, nsmul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ => by ring
  rw [e, ev, aeval_monomial, map_one, one_mul, Finsupp.prod]
  exact key _

theorem rational_function_coeff_bound [CharP K p] {α β : Type} (hID : frobenius_coefficient_bound_witt_vector_filtration_and_weighted_graded_2) (h_nm : schwartz_lemma_statement)
    (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) {c : ℕ}
    (hden : den.totalDegree ≤ c) (hnum : ∀ l, (num l).totalDegree ≤ c) {τ : α ⊕ β → ℝ} {t₀ : ℝ}
    (h0 : 0 ≤ t₀) (hτ : ∀ l, 0 ≤ τ l ∧ τ l ≤ t₀) (v : tree_node_tree_pullback_submodule fun _ : α ⊕ β => n) :
    (witt_vector_right_component p K n den num v.1.1).coeff v.1.2 ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K τ (t₀ * (n * c + 1) * dvd_map p v) := by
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
  have e : (((((c : ℤ) + 1) + ((n : ℤ) - 1) * c) * (p : ℤ) ^ v.1.2 : ℤ) : ℝ) * u = t₀ * (n * c + 1) * dvd_map p v := by
    simp only [u, dvd_map]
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
  set L := finsupp_p_weight p I with hL
  set q : ℝ := (p : ℝ) / (p : ℝ) ^ n with hq
  have zero_character_bounded_denominator : 0 < q := by
    have : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
    positivity
  have h_pow_bound_3 : ((p ^ (n - 1) : ℕ) : ℝ) * q = 1 := by
    have : ((p ^ (n - 1) : ℕ) : ℝ) * p = (p : ℝ) ^ n := by
      rw [Nat.cast_pow, ← pow_succ, Nat.sub_add_cancel hn]
    rw [hq, ← mul_div_assoc, this, div_self (pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero))]
  have h_l_exists_3 : (L : ℝ) * q = degree_2 p 1 I := by
    rw [weight_formula_witt_vector_filtration_and_weighted_graded, hq, mul_div_assoc]
  have h_exp_growth : L ≤ p ^ (n - 1) * t := by
    have h1 : (L : ℝ) * q < ((p ^ (n - 1) * t : ℕ) : ℝ) * q := by
      rw [h_l_exists_3, Nat.cast_mul, mul_comm (((p ^ (n - 1) : ℕ) : ℝ)), mul_assoc, h_pow_bound_3, mul_one]
      exact hd
    exact_mod_cast (lt_of_mul_lt_mul_right h1 zero_character_bounded_denominator.le).le
  have h_denom_witness := mem_set_mul_pow_grade (hR 0 hn).1 (n * (p ^ (n - 1) * t - L))
  have h_coeff_bound_16 := eval_monomial_coeff_bound_witt_vector_filtration_and_weighted_graded_2 (witt_vector_right_component p K n den num) (t₀ * (n * c + 1))
    (rational_function_coeff_bound hID h_nm den num hden hnum h0 hτ) I
  refine norm_set_monotone_in_threshold (mem_set_mul_add_grade (mem_set_div_grade I hA) (mem_set_mul_add_grade h_denom_witness h_coeff_bound_16)) ?_
  have he : ((n * (p ^ (n - 1) * t - L) : ℕ) : ℝ) * (t₀ * c * ((p : ℝ) ^ (0 + 1) / (p : ℝ) ^ n)) =
      n * t₀ * c * (t - degree_2 p 1 I) := by
    rw [Nat.cast_mul, Nat.cast_sub h_exp_growth, Nat.cast_mul, zero_add, pow_one, ← hq]
    linear_combination (n * t₀ * c * t) * h_pow_bound_3 - (n * t₀ * c) * h_l_exists_3
  rw [he]
  have h1 : t₀ * degree_2 p 1 I ≤ t₀ * t := mul_le_mul_of_nonneg_left hd.le h0
  have h2 : 0 ≤ t₀ * c * t := by positivity
  have h3 := weighted_sum_nonneg_graded_ideal_witt_constructions (p := p) (fun l => (hτ l).1) I
  push_cast
  nlinarith

section perturbed_point
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ}

theorem one_in_zero_radius_ball {ι : Type} {ω : ι → ℝ} : (1 : local_chart_data_theta_series_lie_algebra K n ι) ∈ weight_eq_submodule p _ K ω 0 := by
  classical
  refine mem_gr_bner_basis_criterion.2 fun a ha => ?_
  rw [MvPolynomial.mem_support_iff, coeff_one] at ha
  have h0 : a = 0 := by
    by_contra h
    exact ha (ite_eq_right_iff.2 fun h' => absurd h' (Ne.symm h))
  subst h0
  simp [degree_2]

theorem norm_set_submultiplicative {ι : Type} {ω : ι → ℝ} (a a' : ℝ) :
    weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K ω a * weight_le_submodule_graded_ideal_witt_constructions_2 p _ K ω a' ≤ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K ω (a + a') :=
  Submodule.mul_le.2 fun _ hx _ hy => mem_set_mul_add_grade hx hy

theorem scaled_gauss_ball_submultiplicative {ι κ : Type} (r : triplet_structure p κ (local_chart_data_theta_series_lie_algebra K n ι)) (w w' : ℝ) :
    evaluation_submodule_witt_vector_filtration_and_weighted_graded p K n w r * evaluation_submodule_witt_vector_filtration_and_weighted_graded p K n w' r ≤ evaluation_submodule_witt_vector_filtration_and_weighted_graded p K n (w + w') r := by
  refine Submodule.mul_le.2 fun x hx y hy => ?_
  obtain ⟨X, hX, rfl⟩ := Submodule.mem_map.1 hx
  obtain ⟨Y, hY, rfl⟩ := Submodule.mem_map.1 hy
  exact Submodule.mem_map.2 ⟨X * Y, mem_set5_mul_add_grade hX hY, by simp only [AlgHom.toLinearMap_apply, map_mul]⟩

theorem scaled_ball_product_containment {ι κ : Type} (r : triplet_structure p κ (local_chart_data_theta_series_lie_algebra K n ι)) (a : ℝ) {w w' : ℝ} {x y : local_chart_data_theta_series_lie_algebra K n ι}
    (hx : x ∈ evaluation_submodule_witt_vector_filtration_and_weighted_graded p K n w r * weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 (a * w)) (hy : y ∈ evaluation_submodule_witt_vector_filtration_and_weighted_graded p K n w' r * weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 (a * w')) :
    x * y ∈ evaluation_submodule_witt_vector_filtration_and_weighted_graded p K n (w + w') r * weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 (a * (w + w')) := by
  have h := Submodule.mul_mem_mul hx hy
  rw [mul_mul_mul_comm] at h
  rw [mul_add]
  exact mul_le_mul' (scaled_gauss_ball_submultiplicative r w w') (norm_set_submultiplicative _ _) h

theorem one_in_zero_scaled_ball {ι κ : Type} (r : triplet_structure p κ (local_chart_data_theta_series_lie_algebra K n ι)) (a : ℝ) :
    (1 : local_chart_data_theta_series_lie_algebra K n ι) ∈ evaluation_submodule_witt_vector_filtration_and_weighted_graded p K n 0 r * weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 (a * 0) := by
  rw [← mul_one (1 : local_chart_data_theta_series_lie_algebra K n ι), mul_zero]
  exact Submodule.mul_mem_mul (Submodule.mem_map.2 ⟨1, one_in_zero_radius_ball, by simp only [AlgHom.toLinearMap_apply, map_one]⟩) (unit_in_weighted_set le_rfl)

theorem eval_monomial_scaled_ball_bound {ι κ σ : Type} (r : triplet_structure p κ (local_chart_data_theta_series_lie_algebra K n ι)) (z : triplet_structure p σ (local_chart_data_theta_series_lie_algebra K n ι)) (a : ℝ)
    (hz : ∀ v : tree_node_tree_pullback_submodule fun _ : σ => n, (z v.1.1).coeff v.1.2 ∈ evaluation_submodule_witt_vector_filtration_and_weighted_graded p K n (dvd_map p v) r * weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 (a * dvd_map p v))
    (I : spanning_communicator_condition fun _ : σ => n) :
    ev K _ z (monomial I 1) ∈ evaluation_submodule_witt_vector_filtration_and_weighted_graded p K n (degree_2 p 1 I) r * weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 (a * degree_2 p 1 I) := by
  classical
  have house_pow_le_pow_house : ∀ (v : tree_node_tree_pullback_submodule fun _ : σ => n) (k : ℕ), (z v.1.1).coeff v.1.2 ^ k ∈
      evaluation_submodule_witt_vector_filtration_and_weighted_graded p K n (k * dvd_map p v) r * weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 (a * (k * dvd_map p v)) := by
    intro v k
    induction k with
    | zero => simpa using one_in_zero_scaled_ball r a
    | succ k ih =>
      rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
      exact scaled_ball_product_containment r a ih (hz v)
  have key : ∀ s : Finset (tree_node_tree_pullback_submodule fun _ : σ => n), (∏ v ∈ s, (z v.1.1).coeff v.1.2 ^ I v) ∈
      evaluation_submodule_witt_vector_filtration_and_weighted_graded p K n (∑ v ∈ s, (I v : ℝ) * dvd_map p v) r * weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 (a * ∑ v ∈ s, (I v : ℝ) * dvd_map p v) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using one_in_zero_scaled_ball r a
    | insert v s boolean_component_weight ih =>
      rw [Finset.prod_insert boolean_component_weight, Finset.sum_insert boolean_component_weight]
      exact scaled_ball_product_containment r a (house_pow_le_pow_house v (I v)) ih
  have e : degree_2 p 1 I = ∑ v ∈ I.support, (I v : ℝ) * dvd_map p v := by
    simp only [degree_2, Finsupp.weight_apply, Finsupp.sum, Pi.one_apply, one_mul, nsmul_eq_mul]
  rw [e, ev, aeval_monomial, map_one, one_mul, Finsupp.prod]
  exact key _

theorem power_coefficient_bound_witt_vector_filtration_and_weighted_graded {ι κ : Type} {τ : ι → ℝ} {a : ℝ} {Q : local_chart_data_theta_series_lie_algebra K n ι} (hn : 0 < n)
    {I : spanning_communicator_condition fun _ : κ => n} {x : ℕ} (hI : degree_2 p 1 I ≤ x)
    (hQ : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K τ (a * ((p : ℝ) ^ (0 + 1) / (p : ℝ) ^ n))) :
    finsupp_p_weight p I ≤ p ^ (n - 1) * x ∧
      Q ^ (n * (p ^ (n - 1) * x - finsupp_p_weight p I)) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K τ (n * a * (x - degree_2 p 1 I)) := by
  set L := finsupp_p_weight p I
  set q : ℝ := (p : ℝ) / (p : ℝ) ^ n with hq
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have zero_character_bounded_denominator : 0 < q := by positivity
  have h_pow_bound_3 : ((p ^ (n - 1) : ℕ) : ℝ) * q = 1 := by
    have : ((p ^ (n - 1) : ℕ) : ℝ) * p = (p : ℝ) ^ n := by
      rw [Nat.cast_pow, ← pow_succ, Nat.sub_add_cancel hn]
    rw [hq, ← mul_div_assoc, this, div_self (pow_ne_zero _ hp0.ne')]
  have h_l_exists_3 : (L : ℝ) * q = degree_2 p 1 I := by
    rw [weight_formula_witt_vector_filtration_and_weighted_graded, hq, mul_div_assoc]
  have l_x_prime_eq : L ≤ p ^ (n - 1) * x := by
    have h1 : (L : ℝ) * q ≤ ((p ^ (n - 1) * x : ℕ) : ℝ) * q := by
      rw [h_l_exists_3, Nat.cast_mul, mul_comm (((p ^ (n - 1) : ℕ) : ℝ)), mul_assoc, h_pow_bound_3, mul_one]
      exact hI
    exact_mod_cast le_of_mul_le_mul_right h1 zero_character_bounded_denominator
  refine ⟨l_x_prime_eq, ?_⟩
  have he : ((n * (p ^ (n - 1) * x - L) : ℕ) : ℝ) * (a * ((p : ℝ) ^ (0 + 1) / (p : ℝ) ^ n)) =
      n * a * (x - degree_2 p 1 I) := by
    rw [Nat.cast_mul, Nat.cast_sub l_x_prime_eq, Nat.cast_mul, zero_add, pow_one, ← hq]
    linear_combination (n * a * x) * h_pow_bound_3 - (n * a) * h_l_exists_3
  have h := mem_set_mul_pow_grade hQ (n * (p ^ (n - 1) * x - L))
  rwa [he] at h

end perturbed_point

theorem witt_vector_property : composite_prop_witt_vector := by
  intro twisted_period_cond cone_element_from_finset h_nm p _ K _ _ n α β _ _ den num c t hn ht hden hnum scaled_eval_bound b A product_valuation_bound_relation_valuation_construction hA hV
  classical
  have htb' : (t : ℝ) ≤ b := by exact_mod_cast product_valuation_bound_relation_valuation_construction
  have hR1 := h_nm p K n α β den num c 1 1 hden hnum zero_le_one fun _ => ⟨zero_le_one, le_rfl⟩
  have h_denom_witness := (hR1 0 hn).1
  set f : spanning_communicator_condition (fun _ : α ⊕ β => n) → local_chart_data_theta_series_lie_algebra K n (α ⊕ β) := fun I => D p K I A *
    ((witt_vector_inl_embedding p K n (β := β) den).coeff 0 ^ (n * (p ^ (n - 1) * b - finsupp_p_weight p I)) *
      ev K _ (witt_vector_right_component p K n den num) (monomial I 1)) with hf
  have diag_conjugator_low_eigenvalue : witt_denominator_power p K n (β := β) den ^ (n * (b - t)) * frobenius_like_linear_map p K n den num t A =
      ∑ I ∈ strict_weight_filter p (fun _ : α ⊕ β => n) t, f I := by
    rw [expansion_formula_witt_vector_filtration_and_weighted_graded, Finset.mul_sum]
    refine Finset.sum_congr rfl fun I hI => ?_
    have hL := (power_coefficient_bound_witt_vector_filtration_and_weighted_graded hn (membership_in_iff_weight_lt.1 hI).le h_denom_witness).1
    have h_good_structure_bound : finsupp_p_weight p I ≤ p ^ (n - 1) * b := hL.trans (Nat.mul_le_mul_left _ product_valuation_bound_relation_valuation_construction)
    have e : p ^ (n - 1) * (n * (b - t)) + n * (p ^ (n - 1) * t - finsupp_p_weight p I) =
        n * (p ^ (n - 1) * b - finsupp_p_weight p I) := by
      zify [product_valuation_bound_relation_valuation_construction, hL, h_good_structure_bound]
      ring
    simp only [hf, witt_denominator_power, witt_vector_inl_embedding]
    rw [← e, pow_add, pow_mul]
    ring
  have hsplit := Finset.sum_filter_add_sum_filter_not (bounded_weight_finset_witt_vector_filtration_and_weighted_graded p (fun _ : α ⊕ β => n) b)
    (fun I => degree_2 p 1 I < t) f
  have weight_filter_eq : (bounded_weight_finset_witt_vector_filtration_and_weighted_graded p (fun _ : α ⊕ β => n) b).filter (fun I => degree_2 p 1 I < t) = strict_weight_filter p _ t := by
    ext I
    simp only [strict_weight_filter, bounded_weight_finset_witt_vector_filtration_and_weighted_graded, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨-, h⟩
      exact ⟨h.le, h⟩
    · rintro ⟨-, h⟩
      exact ⟨h.le.trans htb', h⟩
  have sum_f_eq_zero : ∑ I ∈ bounded_weight_finset_witt_vector_filtration_and_weighted_graded p (fun _ : α ⊕ β => n) b, f I = 0 := twisted_period_cond p K n α β den num b A hn scaled_eval_bound hA hV
  rw [weight_filter_eq, sum_f_eq_zero] at hsplit
  rw [diag_conjugator_low_eigenvalue, eq_neg_of_add_eq_zero_left hsplit]
  refine Submodule.neg_mem _ (Submodule.sum_mem _ fun I hI => ?_)
  rw [Finset.mem_filter] at hI
  have pairing_le_b : degree_2 p 1 I ≤ b := by
    have := hI.1
    simp only [bounded_weight_finset_witt_vector_filtration_and_weighted_graded, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at this
    exact this
  have h_index_2 : (t : ℝ) ≤ degree_2 p 1 I := not_lt.1 hI.2
  have moller_character_formula : 0 ≤ degree_2 p 1 I := weighted_sum_nonneg_graded_ideal_witt_constructions (fun _ => zero_le_one) I
  have hm := eval_monomial_scaled_ball_bound (rel p K n den num) (witt_vector_right_component p K n den num) (((n : ℝ) - 1) * c)
    (fun v => by
      rcases h : v.1.1 with a | l
      · simp [witt_vector_right_component]
      · have := cone_element_from_finset p K n α β den num c hden hnum l v.1.2 v.2
        simpa [dvd_map, mul_assoc] using this) I
  have h_eval_le_perturbed : evaluation_submodule_witt_vector_filtration_and_weighted_graded p K n (degree_2 p 1 I) (rel p K n den num) ≤ perturbed_point p K n t b (rel p K n den num) :=
    Submodule.map_mono fun Q hQ => ⟨mem_closed_superlevel_iff.2 fun a ha => (mem_gr_bner_basis_criterion.1 hQ a ha).symm ▸ h_index_2,
      mem_closed_sublevel_iff.2 fun a ha => (mem_gr_bner_basis_criterion.1 hQ a ha).symm ▸ pairing_le_b⟩
  have house_pow_le_pow_house := (power_coefficient_bound_witt_vector_filtration_and_weighted_graded hn pairing_le_b h_denom_witness).2
  have hy := mem_set_mul_add_grade (mem_set_div_grade I hA) house_pow_le_pow_house
  have hx := Submodule.mul_mem_mul (mul_le_mul' h_eval_le_perturbed le_rfl hm) hy
  rw [mul_assoc] at hx
  have hle : ((n : ℝ) - 1) * c * degree_2 p 1 I + ((b : ℝ) - degree_2 p 1 I + n * (1 * c) * (b - degree_2 p 1 I)) ≤
      ((b + n * c * b : ℕ) : ℝ) := by
    push_cast
    have : 0 ≤ (c : ℝ) * degree_2 p 1 I := by positivity
    nlinarith
  have hfI : f I = ev K _ (witt_vector_right_component p K n den num) (monomial I 1) * (D p K I A *
      (witt_vector_inl_embedding p K n (β := β) den).coeff 0 ^ (n * (p ^ (n - 1) * b - finsupp_p_weight p I))) := by
    simp only [hf]
    ring
  rw [hfI]
  exact mul_le_mul' le_rfl ((norm_set_submultiplicative _ _).trans fun Q hQ => norm_set_monotone_in_threshold hQ hle) hx

end bounded_height_framework.height_bound_implications.principal_element_conditions
