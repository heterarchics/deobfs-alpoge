module
public import Proofs.graded_ideal_witt_constructions
public import Proofs.bounded_vector_construction

@[expose] public section

noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions
open MvPolynomial

abbrev const_fin_fun (d n : ℕ) : Fin d → ℕ := fun _ => n

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (m : ℕ)

def sig_pair_from_fin3 (v : Fin 3) (e : ℕ) : main_hypothesis_structure_valuation_geometric_conditions_2 p (Fin 2) (computable_with_exp_bound K (const_fin_fun 3 (m + 1))) :=
  ![sig v e (teichm_ller_lift p (const_fin_fun 3 (m + 1)) K) 0, sig v e (teichm_ller_lift p (const_fin_fun 3 (m + 1)) K) 1]

def canonical_index_one_zero : tree_node_tree_pullback_submodule (const_fin_fun 3 (m + 1)) := ⟨(1, 0), Nat.succ_pos m⟩

def support_growth_submodule (s : ℝ) : Submodule K (computable_with_exp_bound K (const_fin_fun 3 (m + 1))) := restrictSupport K {a | s ≤ (a (canonical_index_one_zero m) : ℝ) / (p : ℝ) ^ m}

def derivative_constraint_submodule (v : Fin 3) (e : ℕ) (g : ℝ) : Submodule K (computable_with_exp_bound K (const_fin_fun 2 (m + 1))) :=
  ⨅ I : grid_index_type (const_fin_fun 2 (m + 1)), (support_growth_submodule p K m (g - (e + m + 1) * dual_vector_sum_formula p 1 I)).comap
    ((ev K _ (sig_pair_from_fin3 p K m v e)).toLinearMap ∘ₗ D p K I)

def expressible_by_small_circuit (r : ℕ) (l T s : ℝ) : Submodule K (computable_with_exp_bound K (const_fin_fun 2 (m + 1))) :=
  (⨅ i : Fin 2, weight_le_submodule_graded_ideal_witt_constructions_2 p _ K (indicator_function_graded_ideal_witt_constructions {i}) (T * (l + s))) ⊓
    ⨅ (v : Fin 3) (e : ℕ) (_ : 1 ≤ e) (_ : e ≤ r), derivative_constraint_submodule p K m v e (T * ((e - 1) * l - s * e))

def span_product_submodule (r : ℕ) (l T s δ : ℝ) : Submodule K (computable_with_exp_bound K (const_fin_fun 2 (m + 1))) :=
  Submodule.span K {x | ∃ P ∈ expressible_by_small_circuit p K m r l T s, ∃ A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 δ, x = P * A}

variable {p K m} {r : ℕ} {l T T' s s' δ δ' : ℝ} {P P' : computable_with_exp_bound K (const_fin_fun 2 (m + 1))}

theorem mem_derivative_constraint_iff {v : Fin 3} {e : ℕ} {g : ℝ} : P ∈ derivative_constraint_submodule p K m v e g ↔
    ∀ I, ev K _ (sig_pair_from_fin3 p K m v e) (D p K I P) ∈ support_growth_submodule p K m (g - (e + m + 1) * dual_vector_sum_formula p 1 I) := by
  simp [derivative_constraint_submodule, Submodule.mem_iInf]

theorem mem_iff_conjunction : P ∈ expressible_by_small_circuit p K m r l T s ↔ (∀ i : Fin 2, P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K (indicator_function_graded_ideal_witt_constructions {i}) (T * (l + s))) ∧
    ∀ (v : Fin 3) (e : ℕ), 1 ≤ e → e ≤ r → P ∈ derivative_constraint_submodule p K m v e (T * ((e - 1) * l - s * e)) := by
  simp [expressible_by_small_circuit, Submodule.mem_iInf]

omit [Fact p.Prime] in
private theorem mem_iff_support_bound {Q : computable_with_exp_bound K (const_fin_fun 3 (m + 1))} :
    Q ∈ support_growth_submodule p K m s ↔ ∀ a ∈ Q.support, s ≤ (a (canonical_index_one_zero m) : ℝ) / (p : ℝ) ^ m := Iff.rfl

omit [Fact p.Prime] in
private theorem mem_monotone_decrease_graded_ideal_witt_constructions_2 {Q : computable_with_exp_bound K (const_fin_fun 3 (m + 1))} (h : Q ∈ support_growth_submodule p K m s) (hs : s' ≤ s) :
    Q ∈ support_growth_submodule p K m s' :=
  mem_iff_support_bound.2 fun a ha => hs.trans (mem_iff_support_bound.1 h a ha)

omit [Fact p.Prime] in
private theorem mem_nonpositive_param (Q : computable_with_exp_bound K (const_fin_fun 3 (m + 1))) (hs : s ≤ 0) : Q ∈ support_growth_submodule p K m s :=
  mem_iff_support_bound.2 fun _ _ => hs.trans (by positivity)

omit [Fact p.Prime] in
private theorem mem_mul_graded_ideal_witt_constructions_2 {Q R : computable_with_exp_bound K (const_fin_fun 3 (m + 1))} (h : Q ∈ support_growth_submodule p K m s) (h' : R ∈ support_growth_submodule p K m s') :
    Q * R ∈ support_growth_submodule p K m (s + s') := by
  refine mem_iff_support_bound.2 fun a ha => ?_
  obtain ⟨b, hb, c, hc, rfl⟩ := support_mul_decomposition ha
  rw [Finsupp.add_apply, Nat.cast_add, add_div]
  exact add_le_add (mem_iff_support_bound.1 h b hb) (mem_iff_support_bound.1 h' c hc)

private theorem valuation_set_monotone_upper {ι : Type} {dep : ι → ℕ} {ω : ι → ℝ} {γ γ' : ℝ} {Q : computable_with_exp_bound K dep}
    (h : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω γ) (hγ : γ ≤ γ') : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω γ' :=
  mem_closed_sublevel_iff.2 fun a ha => (mem_closed_sublevel_iff.1 h a ha).trans hγ

private theorem one_in_nonneg_valuation_set {ι : Type} {dep : ι → ℕ} {ω : ι → ℝ} : (1 : computable_with_exp_bound K dep) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω 0 := by
  simpa using pow_mem_valuation_set_graded_ideal_witt_constructions_2 (p := p) (ω := ω) (γ := 0) (Q := (0 : computable_with_exp_bound K dep)) (zero_mem _) 0

private theorem weight_one_nonneg {ι : Type} {dep : ι → ℕ} (a : grid_index_type dep) : 0 ≤ dual_vector_sum_formula p 1 a :=
  weighted_sum_nonneg_graded_ideal_witt_constructions (fun _ => zero_le_one) a

private theorem mem_monotone_decrease_graded_ideal_witt_constructions_4 {v : Fin 3} {e : ℕ} {g g' : ℝ} (h : P ∈ derivative_constraint_submodule p K m v e g) (hg : g' ≤ g) :
    P ∈ derivative_constraint_submodule p K m v e g' :=
  mem_derivative_constraint_iff.2 fun I => mem_monotone_decrease_graded_ideal_witt_constructions_2 (mem_derivative_constraint_iff.1 h I) (by linarith)

private theorem mem_zero_x (v : Fin 3) (e : ℕ) (P : computable_with_exp_bound K (const_fin_fun 2 (m + 1))) : P ∈ derivative_constraint_submodule p K m v e 0 := by
  refine mem_derivative_constraint_iff.2 fun I => mem_nonpositive_param _ ?_
  have : 0 ≤ ((e : ℝ) + m + 1) * dual_vector_sum_formula p 1 I := mul_nonneg (by positivity) (weight_one_nonneg I)
  linarith

theorem mem_mul_graded_ideal_witt_constructions_3 {v : Fin 3} {e : ℕ} {g g' : ℝ} (h : P ∈ derivative_constraint_submodule p K m v e g) (h' : P' ∈ derivative_constraint_submodule p K m v e g') :
    P * P' ∈ derivative_constraint_submodule p K m v e (g + g') := by
  refine mem_derivative_constraint_iff.2 fun I => ?_
  rw [hasse_derivative_mul, map_sum]
  refine Submodule.sum_mem _ fun q hq => ?_
  have hI : dual_vector_sum_formula p 1 I = dual_vector_sum_formula p 1 q.1 + dual_vector_sum_formula p 1 q.2 := by
    rw [← support_sum_bound_add, Finset.HasAntidiagonal.mem_antidiagonal.1 hq]
  rw [map_mul]
  refine mem_monotone_decrease_graded_ideal_witt_constructions_2 (mem_mul_graded_ideal_witt_constructions_2 (mem_derivative_constraint_iff.1 h q.1) (mem_derivative_constraint_iff.1 h' q.2)) (le_of_eq ?_)
  rw [hI]; ring

theorem mem_derivative_graded_ideal_witt_constructions_2 {v : Fin 3} {e : ℕ} {g : ℝ} (h : P ∈ derivative_constraint_submodule p K m v e g) (I : grid_index_type (const_fin_fun 2 (m + 1))) :
    D p K I P ∈ derivative_constraint_submodule p K m v e (g - (e + m + 1) * dual_vector_sum_formula p 1 I) := by
  refine mem_derivative_constraint_iff.2 fun J => ?_
  rw [← Module.End.mul_apply, hasse_derivative_product_formula, LinearMap.sum_apply, map_sum]
  refine Submodule.sum_mem _ fun L hL => ?_
  rw [LinearMap.smul_apply, map_smul]
  refine Submodule.smul_mem _ _ (mem_monotone_decrease_graded_ideal_witt_constructions_2 (mem_derivative_constraint_iff.1 h L) (le_of_eq ?_))
  have h_const_apply : level_weight p L = level_weight p J + level_weight p I := by simpa using hL
  have total_coeff_degree : dual_vector_sum_formula p 1 L = dual_vector_sum_formula p 1 J + dual_vector_sum_formula p 1 I := by
    simp only [weighted_sum_fintype_formula, h_const_apply, Pi.add_apply, Nat.cast_add, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ => by ring
  rw [total_coeff_degree]; ring

theorem one_mem_zero_graded_ideal_witt_constructions_3 : (1 : computable_with_exp_bound K (const_fin_fun 2 (m + 1))) ∈ expressible_by_small_circuit p K m r l 0 s := by
  refine mem_iff_conjunction.2 ⟨fun i => ?_, fun v e _ _ => ?_⟩
  · rw [zero_mul]; exact one_in_nonneg_valuation_set
  · rw [zero_mul]; exact mem_zero_x v e 1

theorem mem_mul_graded_ideal_witt_constructions_4 (h : P ∈ expressible_by_small_circuit p K m r l T s) (h' : P' ∈ expressible_by_small_circuit p K m r l T' s) : P * P' ∈ expressible_by_small_circuit p K m r l (T + T') s := by
  obtain ⟨hd, boolean_component_weight⟩ := mem_iff_conjunction.1 h
  obtain ⟨hd', hv'⟩ := mem_iff_conjunction.1 h'
  refine mem_iff_conjunction.2 ⟨fun i => ?_, fun v e he positive_definite_lattice_reduction_holds => ?_⟩
  · rw [add_mul]; exact mul_mem_valuation_set_graded_ideal_witt_constructions_2 (hd i) (hd' i)
  · rw [add_mul]; exact mem_mul_graded_ideal_witt_constructions_3 (boolean_component_weight v e he positive_definite_lattice_reduction_holds) (hv' v e he positive_definite_lattice_reduction_holds)

theorem mem_derivative_graded_ideal_witt_constructions_3 (h : P ∈ expressible_by_small_circuit p K m r l T s) {I : grid_index_type (const_fin_fun 2 (m + 1))} (hI : 2 * (m + 1) * dual_vector_sum_formula p 1 I ≤ T) :
    D p K I P ∈ expressible_by_small_circuit p K m r l T (s + 1) := by
  obtain ⟨hd, boolean_component_weight⟩ := mem_iff_conjunction.1 h
  have hI0 : 0 ≤ dual_vector_sum_formula p 1 I := weight_one_nonneg I
  have hT : 0 ≤ T := le_trans (by positivity) hI
  refine mem_iff_conjunction.2 ⟨fun i => valuation_set_monotone_upper (derivative_mem_valuation_set_graded_ideal_witt_constructions_2 I (hd i)) ?_, fun v e he positive_definite_lattice_reduction_holds => mem_monotone_decrease_graded_ideal_witt_constructions_4 (mem_derivative_graded_ideal_witt_constructions_2 (boolean_component_weight v e he positive_definite_lattice_reduction_holds) I) ?_⟩
  · have : 0 ≤ dual_vector_sum_formula p (indicator_function_graded_ideal_witt_constructions {i}) I := weighted_sum_nonneg_graded_ideal_witt_constructions (fun l => by unfold indicator_function_graded_ideal_witt_constructions; split_ifs <;> norm_num) I
    linarith
  · have coroot_commutes_with_other_e : (1 : ℝ) ≤ e := by exact_mod_cast he
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have h1 : (e : ℝ) + m + 1 ≤ 2     * (m + 1) * e := by nlinarith
    have h2 : ((e : ℝ) + m + 1) *     dual_vector_sum_formula p 1 I ≤ 2 * (m + 1) * e * dual_vector_sum_formula p 1 I := mul_le_mul_of_nonneg_right h1 hI0
    have h3 : 2 * (m + 1) * dual_vector_sum_formula p 1 I * e ≤ T * e := mul_le_mul_of_nonneg_right hI (by linarith)
    linarith

theorem inclusion_decrease_T (hl : 0 ≤ l) (hs : 0 ≤ s) (h0 : 0 ≤ T') (hT : T' ≤ T) (hd : (T - T') * l ≤ T) :
    expressible_by_small_circuit p K m r l T' s ≤ expressible_by_small_circuit p K m r l T (s + 1) := by
  intro P h
  obtain ⟨total_coeff_degree, boolean_component_weight⟩ := mem_iff_conjunction.1 h
  refine mem_iff_conjunction.2 ⟨fun i => valuation_set_monotone_upper (total_coeff_degree i) ?_, fun v e he positive_definite_lattice_reduction_holds => mem_monotone_decrease_graded_ideal_witt_constructions_4 (boolean_component_weight v e he positive_definite_lattice_reduction_holds) ?_⟩
  · have : T' * (l + s) ≤ T * (l + s) := mul_le_mul_of_nonneg_right hT (by linarith)
    linarith
  · have coroot_commutes_with_other_e : (1 : ℝ) ≤ e := by exact_mod_cast he
    have h1 : (T - T') * l * (e -     1) ≤ T * (e - 1) := mul_le_mul_of_nonneg_right hd (by linarith)
    have h2 : 0 ≤ (T - T') * s * e    := mul_nonneg (mul_nonneg (by linarith) hs) (by linarith)
    linarith

theorem polynomial_degree_bound_graded_ideal_witt_constructions : expressible_by_small_circuit p K m r l T s ≤ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 (2 * (T * (l + s))) := by
  intro P h
  obtain ⟨hd, -⟩ := mem_iff_conjunction.1 h
  refine mem_closed_sublevel_iff.2 fun a ha => ?_
  have hsum : dual_vector_sum_formula p 1 a = dual_vector_sum_formula p (indicator_function_graded_ideal_witt_constructions {0}) a + dual_vector_sum_formula p (indicator_function_graded_ideal_witt_constructions {1}) a := by
    simp [weighted_sum_fintype_formula, indicator_function_graded_ideal_witt_constructions, Fin.sum_univ_two]
  have h0 := mem_closed_sublevel_iff.1 (hd 0) a ha
  have h1 := mem_closed_sublevel_iff.1 (hd 1) a ha
  linarith

variable (p m) in
private def ghost_component_weight_2 (v : tree_node_tree_pullback_submodule (const_fin_fun 3 (m + 1))) : ℤ := if v.1.1 = 1 then 0 else (p : ℤ) ^ v.1.2

omit [Fact p.Prime] in
private theorem witt_poly_component_bound (σ : ℤ) (t : Fin 3) :
    valuation_weight_filtration.coeff_in_filter_scaled (valuation_weight_filtration.weight_filtration_valuation_weight_filtration K fun v => σ * ghost_component_weight_2 p m v) (if t = 1 then 0 else σ) m (teichm_ller_lift p (const_fin_fun 3 (m + 1)) K t) := by
  intro j hj
  have hj' : j < const_fin_fun 3 (m + 1) t := Nat.lt_succ_of_le hj
  let w : tree_node_tree_pullback_submodule (const_fin_fun 3 (m + 1)) := ⟨(t, j), hj'⟩
  have hc : (teichm_ller_lift p (const_fin_fun 3 (m + 1)) K t).coeff j = X w := by
    rw [teichm_ller_lift, WittVector.coeff_mk, dite_eq_left hj']
  have hw : (if t = 1 then 0 else σ) * (p : ℤ) ^ j = σ * ghost_component_weight_2 p m w := by
    by_cases ht : t = 1 <;> simp [ghost_component_weight_2, w, ht]
  rw [hc, hw]
  exact valuation_weight_filtration.variable_in_weight_filtration_valuation_weight_filtration (R := K) (fun v => σ * ghost_component_weight_2 p m v) w

private theorem evaluation_membership_graded_ideal_witt_constructions (σ : ℤ) (v : Fin 3) (e : ℕ) (i : Fin 2) :
    valuation_weight_filtration.coeff_in_filter_scaled (valuation_weight_filtration.weight_filtration_valuation_weight_filtration K fun v => σ * ghost_component_weight_2 p m v) σ m (sig_pair_from_fin3 p K m v e i) := by
  have h0 := witt_poly_component_bound (p := p) (K := K) (m := m) σ 0
  have h1 := witt_poly_component_bound (p := p) (K := K) (m := m) σ 1
  have h2 := witt_poly_component_bound (p := p) (K := K) (m := m) σ 2
  rw [ite_eq_right (by decide)] at h0 h2
  rw [ite_eq_left rfl] at h1
  have hl := ((h1.pow e).mul h2).approx_eq_gamma (δ := σ) (by ring)
  have hsub := hl.add h0.val_le_neg
  rw [← sub_eq_add_neg] at hsub
  fin_cases v <;> fin_cases i
  exacts [hl, h0, h0, hl, hsub, h0]

private theorem weight_of_support_equals_sum {v : Fin 3} {e : ℕ} {a : grid_index_type (const_fin_fun 2 (m + 1))} {c : K}
    {b : grid_index_type (const_fin_fun 3 (m + 1))} (hb : b ∈ (ev K _ (sig_pair_from_fin3 p K m v e) (monomial a c)).support) :
    Finsupp.weight (ghost_component_weight_2 p m) b = ∑ i, (level_weight p a i : ℤ) := by
  have key : ∀ σ : ℤ, σ * Finsupp.weight (ghost_component_weight_2 p m) b ≤ σ * ∑ i, (level_weight p a i : ℤ) := by
    intro σ
    have homogeneous_form_eval_diophantine_approximation_main_2 : ev K _ (sig_pair_from_fin3 p K m v e) (monomial a c) ∈
        (valuation_weight_filtration.weight_filtration_valuation_weight_filtration K fun v => σ * ghost_component_weight_2 p m v).F (σ * ∑ i, (level_weight p a i : ℤ)) := by
      refine filtration_bound_from_coefficients (K := K) (dep := const_fin_fun 2 (m + 1)) (valuation_weight_filtration.weight_filtration_valuation_weight_filtration K fun v => σ * ghost_component_weight_2 p m v) (valuation_weight_filtration.weight_filtration_monotone _)
        (fun c => ?_) (z := sig_pair_from_fin3 p K m v e) (g := fun _ => σ) (fun i j hj => ?_) fun a' ha' => ?_
      · rw [algebraMap_eq]; exact valuation_weight_filtration.constant_in_weight_filtration_zero _ c
      · exact evaluation_membership_graded_ideal_witt_constructions σ v e i j (Nat.le_of_lt_succ hj)
      · rw [Finset.mem_singleton.1 (support_monomial_subset ha'), Finset.mul_sum]
    have hle := valuation_weight_filtration.weight_filtration_mem_iff.1 homogeneous_form_eval_diophantine_approximation_main_2 b hb
    have hσ : Finsupp.weight (fun v => σ * ghost_component_weight_2 p m v) b = σ * Finsupp.weight (ghost_component_weight_2 p m) b := by
      simp only [Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, mul_smul_comm]
    rwa [hσ] at hle
  have h1 := key 1
  have h2 := key (-1)
  linarith

private theorem support_weight_decomposition {v : Fin 3} {e : ℕ} {I : grid_index_type (const_fin_fun 2 (m + 1))} {b : grid_index_type (const_fin_fun 3 (m + 1))}
    (hb : b ∈ (ev K _ (sig_pair_from_fin3 p K m v e) (D p K I P)).support) :
    ∃ a ∈ P.support, dual_vector_sum_formula p 1 a = (Finsupp.weight (ghost_component_weight_2 p m) b : ℤ) * ((p : ℝ) / (p : ℝ) ^ (m + 1)) + dual_vector_sum_formula p 1 I := by
  classical
  rw [(D p K I P).as_sum, map_sum] at hb
  obtain ⟨a', ha', hb'⟩ := Finset.mem_biUnion.1 (support_sum hb)
  obtain ⟨a, ha, h_const_apply⟩ := hasse_derivative_support_weight_bound ha'
  refine ⟨a, ha, ?_⟩
  rw [weight_of_support_equals_sum hb']
  simp only [weighted_sum_fintype_formula, h_const_apply, Pi.add_apply, Pi.one_apply, Fin.sum_univ_two]
  push_cast
  ring

private theorem support_split_by_gamma {v : Fin 3} {e : ℕ} {g γ : ℝ} (h : P + P' ∈ derivative_constraint_submodule p K m v e g)
    (hP : ∀ a ∈ P.support, dual_vector_sum_formula p 1 a = γ) (hP' : ∀ a ∈ P'.support, dual_vector_sum_formula p 1 a ≠ γ) : P ∈ derivative_constraint_submodule p K m v e g := by
  refine mem_derivative_constraint_iff.2 fun I => mem_iff_support_bound.2 fun b hb => mem_iff_support_bound.1 (mem_derivative_constraint_iff.1 h I) b ?_
  have hb' : b ∉ (ev K _ (sig_pair_from_fin3 p K m v e) (D p K I P')).support := fun hb' => by
    obtain ⟨a, ha, hd⟩ := support_weight_decomposition hb
    obtain ⟨a', ha', hd'⟩ := support_weight_decomposition hb'
    exact hP' a' ha' (by rw [hd', ← hd, hP a ha])
  rw [map_add, map_add, mem_support_iff, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
    notMem_support_iff.1 hb', add_zero]
  exact mem_support_iff.1 hb

theorem exists_nonzero_in_gamma_set (h : P ∈ expressible_by_small_circuit p K m r l T s) (h0 : P ≠ 0) :
    ∃ P₁ γ, P₁ ≠ 0 ∧ P₁ ∈ expressible_by_small_circuit p K m r l T s ∧ P₁ ∈ weight_eq_submodule p _ K 1 γ := by
  classical
  obtain ⟨hd, boolean_component_weight⟩ := mem_iff_conjunction.1 h
  obtain ⟨a₀, ha₀⟩ := support_nonempty.2 h0
  set P₁ := weightedHomogeneousComponent (fun v => (1 : Fin 2 → ℝ) v.1.1 * monomial_weight p v) (dual_vector_sum_formula p 1 a₀) P
  have hc : ∀ a, P₁.coeff a = if dual_vector_sum_formula p 1 a = dual_vector_sum_formula p 1 a₀ then P.coeff a else 0 := fun a =>
    coeff_weightedHomogeneousComponent _ _ _
  have hsupp : ∀ a ∈ P₁.support, dual_vector_sum_formula p 1 a = dual_vector_sum_formula p 1 a₀ ∧ a ∈ P.support := fun a ha => by
    rw [mem_support_iff, hc] at ha
    simpa using ha
  have h_prod_bound : ∀ a ∈ (P - P₁).support, dual_vector_sum_formula p 1 a ≠ dual_vector_sum_formula p 1 a₀ := fun a ha total_coeff_degree => by
    rw [mem_support_iff, coeff_sub, hc, ite_eq_left total_coeff_degree, sub_self] at ha
    exact ha rfl
  refine ⟨P₁, dual_vector_sum_formula p 1 a₀, fun hz => ?_, mem_iff_conjunction.2 ⟨fun i => ?_, fun v e he positive_definite_lattice_reduction_holds => ?_⟩,
    mem_valuation_set_iff_val_eq.2 fun a ha => (hsupp a ha).1⟩
  · have := hc a₀
    rw [hz, ite_eq_left rfl, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at this
    exact mem_support_iff.1 ha₀ this.symm
  · exact mem_closed_sublevel_iff.2 fun a ha => mem_closed_sublevel_iff.1 (hd i) a (hsupp a ha).2
  · refine support_split_by_gamma (P' := P - P₁) ?_ (fun a ha => (hsupp a ha).1) h_prod_bound
    rw [add_sub_cancel]
    exact boolean_component_weight v e he positive_definite_lattice_reduction_holds

theorem product_in_delta_set (h : P ∈ span_product_submodule p K m r l T s δ) (h' : P' ∈ span_product_submodule p K m r l T' s δ') :
    P * P' ∈ span_product_submodule p K m r l (T + T') s (δ + δ') := by
  have hmul : span_product_submodule p K m r l T s δ * span_product_submodule p K m r l T' s δ' ≤ span_product_submodule p K m r l (T + T') s (δ + δ') := by
    rw [span_product_submodule, span_product_submodule, Submodule.span_mul_span]
    refine Submodule.span_mono ?_
    rintro _ ⟨_, ⟨Q, hQ, A, hA, rfl⟩, _, ⟨Q', hQ', A', hA', rfl⟩, rfl⟩
    exact ⟨Q * Q', mem_mul_graded_ideal_witt_constructions_4 hQ hQ', A * A', mul_mem_valuation_set_graded_ideal_witt_constructions_2 hA hA', by ring⟩
  exact hmul (Submodule.mul_mem_mul h h')

theorem power_in_delta_set (h : P ∈ span_product_submodule p K m r l T s δ) (k : ℕ) : P ^ k ∈ span_product_submodule p K m r l (k * T) s (k * δ) := by
  induction k with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul, zero_mul]
    exact Submodule.subset_span ⟨1, one_mem_zero_graded_ideal_witt_constructions_3, 1, one_in_nonneg_valuation_set, (mul_one 1).symm⟩
  | succ k ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, add_mul, one_mul, one_mul]
    exact product_in_delta_set ih h

theorem delta_set_monotone_graded_ideal_witt_constructions (h : expressible_by_small_circuit p K m r l T s ≤ expressible_by_small_circuit p K m r l T' s') (hδ : δ ≤ δ') :
    span_product_submodule p K m r l T s δ ≤ span_product_submodule p K m r l T' s' δ' := by
  refine Submodule.span_mono ?_
  rintro _ ⟨Q, hQ, A, hA, rfl⟩
  exact ⟨Q, h hQ, A, valuation_set_monotone_upper hA hδ, rfl⟩

end entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions
