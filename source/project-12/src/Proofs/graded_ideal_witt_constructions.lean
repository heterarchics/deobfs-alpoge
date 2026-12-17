module
public import Proofs.witt_vector_evaluation
public import Auxiliary.witt_vector_teichmuller

@[expose] public section

noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ}

private theorem prime_pos : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos

omit [Fact p.Prime] in
private theorem witt_vector_single_valuation (ω : ι → ℝ) (v : tree_node_tree_pullback_submodule dep) (k : ℕ) :
    dual_vector_sum_formula p ω (Finsupp.single v k) = k * (ω v.1.1 * monomial_weight p v) := by
  rw [dual_vector_sum_formula, Finsupp.weight_single, nsmul_eq_mul]

omit [Fact p.Prime] in
private theorem zero_is_zero_graded_ideal_witt_constructions (ω : ι → ℝ) : dual_vector_sum_formula p ω (0 : grid_index_type dep) = 0 := map_zero _

omit [Fact p.Prime] in
private theorem weighted_sum_expansion_graded_ideal_witt_constructions (ω : ι → ℝ) (a : grid_index_type dep) :
    dual_vector_sum_formula p ω a = ∑ v ∈ a.support, (a v : ℝ) * (ω v.1.1 * monomial_weight p v) := by
  simp only [dual_vector_sum_formula, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul]

omit [Fact p.Prime] in
private theorem weighted_sum_additive_in_weights (ω₁ ω₂ : ι → ℝ) (a : grid_index_type dep) :
    dual_vector_sum_formula p (fun l => ω₁ l + ω₂ l) a = dual_vector_sum_formula p ω₁ a + dual_vector_sum_formula p ω₂ a := by
  simp only [weighted_sum_expansion_graded_ideal_witt_constructions, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun v _ => by ring

omit [Fact p.Prime] in
private theorem weight_zero_is_zero [DecidableEq ι] (l : ι) : level_weight p (0 : grid_index_type dep) l = 0 := map_zero _

omit [Fact p.Prime] in
private theorem map_additive_on_ideal [DecidableEq ι] (a b : grid_index_type dep) (l : ι) : level_weight p (a + b) l = level_weight p a l + level_weight p b l :=
  map_add _ _ _

omit [Fact p.Prime] in
private theorem map_single_ideal [DecidableEq ι] (v : tree_node_tree_pullback_submodule dep) (k : ℕ) (l : ι) :
    level_weight p (Finsupp.single v k) l = if v.1.1 = l then k * p ^ v.1.2 else 0 := by
  rw [level_weight, Finsupp.weight_single, smul_eq_mul, mul_ite, mul_zero]

theorem weight_positive_graded_ideal_witt_constructions (v : tree_node_tree_pullback_submodule dep) : 0 < monomial_weight p v := by
  exact div_pos (pow_pos prime_pos _) (pow_pos prime_pos _)
theorem weight_le_one (v : tree_node_tree_pullback_submodule dep) : monomial_weight p v ≤ 1 := by
  rw [monomial_weight, div_le_one (pow_pos prime_pos _)]
  exact pow_le_pow_right₀ (Nat.one_le_cast.2 (Fact.out : p.Prime).one_le) v.2
theorem support_sum_bound_add (ω : ι → ℝ) (a b : grid_index_type dep) : dual_vector_sum_formula p ω (a + b) = dual_vector_sum_formula p ω a + dual_vector_sum_formula p ω b := map_add _ _ _
theorem weighted_sum_nonneg_graded_ideal_witt_constructions {ω : ι → ℝ} (h : ∀ l, 0 ≤ ω l) (a : grid_index_type dep) : 0 ≤ dual_vector_sum_formula p ω a := by
  rw [weighted_sum_expansion_graded_ideal_witt_constructions]
  exact Finset.sum_nonneg fun v _ => mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (h _) (weight_positive_graded_ideal_witt_constructions v).le)
theorem weighted_sum_monotone_in_weights {ω ω' : ι → ℝ} (h : ∀ l, ω l ≤ ω' l) (a : grid_index_type dep) : dual_vector_sum_formula p ω a ≤ dual_vector_sum_formula p ω' a := by
  rw [weighted_sum_expansion_graded_ideal_witt_constructions, weighted_sum_expansion_graded_ideal_witt_constructions]
  exact Finset.sum_le_sum fun v _ =>
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (h _) (weight_positive_graded_ideal_witt_constructions v).le) (Nat.cast_nonneg _)
theorem weighted_sum_fintype_formula [Fintype ι] [DecidableEq ι] (ω : ι → ℝ) (a : grid_index_type dep) :
    dual_vector_sum_formula p ω a = ∑ l, ω l * ((level_weight p a l : ℝ) * p / (p : ℝ) ^ dep l) := by
  induction a using Finsupp.induction_linear with
  | zero => simp [zero_is_zero_graded_ideal_witt_constructions, weight_zero_is_zero]
  | add a b ha hb =>
    rw [support_sum_bound_add, ha, hb, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_additive_on_ideal]; push_cast; ring
  | single v k =>
    rw [witt_vector_single_valuation, Finset.sum_eq_single v.1.1]
    · rw [map_single_ideal, ite_eq_left rfl, monomial_weight]; push_cast; ring
    · intro l _ hl
      rw [map_single_ideal, ite_eq_right hl.symm]; simp
    · simp
theorem sublevel_set_finite_graded_ideal_witt_constructions_3 [Finite ι] (γ : ℝ) : {a : grid_index_type dep | dual_vector_sum_formula p 1 a ≤ γ}.Finite := by
  classical
  let b : grid_index_type dep := Finsupp.equivFunOnFinite.symm fun v => ⌈γ / monomial_weight p v⌉₊
  refine (Set.finite_Iic b).subset fun a ha v => ?_
  have hsplit : dual_vector_sum_formula p 1 a = dual_vector_sum_formula p 1 (a.erase v) + dual_vector_sum_formula p 1 (Finsupp.single v (a v)) := by
    rw [← support_sum_bound_add, Finsupp.erase_add_single]
  have h_prod_bound : 0 ≤ dual_vector_sum_formula p 1 (a.erase v) := weighted_sum_nonneg_graded_ideal_witt_constructions (fun _ => zero_le_one) _
  have boolean_component_weight : (a v : ℝ) * monomial_weight p v ≤ γ := by
    have ha' : dual_vector_sum_formula p 1 a ≤ γ := ha
    rw [hsplit, witt_vector_single_valuation, Pi.one_apply, one_mul] at ha'
    linarith
  have hceil : (a v : ℝ) ≤ (⌈γ / monomial_weight p v⌉₊ : ℕ) := ((le_div_iff₀ (weight_positive_graded_ideal_witt_constructions v)).2 boolean_component_weight).trans (Nat.le_ceil _)
  exact_mod_cast hceil

section ring
variable {K : Type} [CommRing K] {ω : ι → ℝ} {γ γ' : ℝ} {Q R : computable_with_exp_bound K dep}

theorem mem_closed_sublevel_iff : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω γ ↔ ∀ a ∈ Q.support, dual_vector_sum_formula p ω a ≤ γ := Iff.rfl
theorem mem_open_sublevel_iff : Q ∈ weight_lt_submodule_graded_ideal_witt_constructions_2 p dep K ω γ ↔ ∀ a ∈ Q.support, dual_vector_sum_formula p ω a < γ := Iff.rfl
theorem mem_closed_superlevel_iff : Q ∈ weight_ge_submodule_graded_ideal_witt_constructions_2 p dep K ω γ ↔ ∀ a ∈ Q.support, γ ≤ dual_vector_sum_formula p ω a := Iff.rfl
theorem mem_open_superlevel_iff : Q ∈ weight_gt_submodule p dep K ω γ ↔ ∀ a ∈ Q.support, γ < dual_vector_sum_formula p ω a := Iff.rfl
theorem mem_valuation_set_iff_val_eq : Q ∈ weight_eq_submodule p dep K ω γ ↔ ∀ a ∈ Q.support, dual_vector_sum_formula p ω a = γ := Iff.rfl

theorem support_mul_decomposition {a : grid_index_type dep} (ha : a ∈ (Q * R).support) :
    ∃ b ∈ Q.support, ∃ c ∈ R.support, a = b + c := by
  classical
  obtain ⟨b, hb, c, hc, rfl⟩ := Finset.mem_add.mp (support_mul Q R ha)
  exact ⟨b, hb, c, hc, rfl⟩
theorem mul_mem_valuation_set_graded_ideal_witt_constructions_2 (h : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω γ) (h' : R ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω γ') : Q * R ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (γ + γ') := by
  intro a ha
  obtain ⟨b, hb, c, hc, rfl⟩ := support_mul_decomposition ha
  exact (support_sum_bound_add ω b c).trans_le (add_le_add (mem_closed_sublevel_iff.1 h b hb) (mem_closed_sublevel_iff.1 h' c hc))
theorem mul_mem_valuation_set_mixed_graded_ideal_witt_constructions_2 (h : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω γ) (h' : R ∈ weight_lt_submodule_graded_ideal_witt_constructions_2 p dep K ω γ') : Q * R ∈ weight_lt_submodule_graded_ideal_witt_constructions_2 p dep K ω (γ + γ') := by
  intro a ha
  obtain ⟨b, hb, c, hc, rfl⟩ := support_mul_decomposition ha
  exact (support_sum_bound_add ω b c).trans_lt (add_lt_add_of_le_of_lt (mem_closed_sublevel_iff.1 h b hb) (mem_open_sublevel_iff.1 h' c hc))
theorem mul_mem_valuation_set_graded_ideal_witt_constructions_3 (h : Q ∈ weight_ge_submodule_graded_ideal_witt_constructions_2 p dep K ω γ) (h' : R ∈ weight_ge_submodule_graded_ideal_witt_constructions_2 p dep K ω γ') : Q * R ∈ weight_ge_submodule_graded_ideal_witt_constructions_2 p dep K ω (γ + γ') := by
  intro a ha
  obtain ⟨b, hb, c, hc, rfl⟩ := support_mul_decomposition ha
  exact (add_le_add (mem_closed_superlevel_iff.1 h b hb) (mem_closed_superlevel_iff.1 h' c hc)).trans_eq (support_sum_bound_add ω b c).symm
theorem mul_mem_valuation_set_mixed_graded_ideal_witt_constructions_3 (h : Q ∈ weight_gt_submodule p dep K ω γ) (h' : R ∈ weight_ge_submodule_graded_ideal_witt_constructions_2 p dep K ω γ') : Q * R ∈ weight_gt_submodule p dep K ω (γ + γ') := by
  intro a ha
  obtain ⟨b, hb, c, hc, rfl⟩ := support_mul_decomposition ha
  exact (add_lt_add_of_lt_of_le (mem_open_superlevel_iff.1 h b hb) (mem_closed_superlevel_iff.1 h' c hc)).trans_eq (support_sum_bound_add ω b c).symm
theorem mul_mem_valuation_set_graded_ideal_witt_constructions_4 (h : Q ∈ weight_eq_submodule p dep K ω γ) (h' : R ∈ weight_eq_submodule p dep K ω γ') : Q * R ∈ weight_eq_submodule p dep K ω (γ + γ') := by
  intro a ha
  obtain ⟨b, hb, c, hc, rfl⟩ := support_mul_decomposition ha
  exact (support_sum_bound_add ω b c).trans (congrArg₂ (· + ·) (mem_valuation_set_iff_val_eq.1 h b hb) (mem_valuation_set_iff_val_eq.1 h' c hc))

omit [Fact p.Prime] in
private theorem one_support_val_zero {a : grid_index_type dep} (ha : a ∈ (1 : computable_with_exp_bound K dep).support) : dual_vector_sum_formula p ω a = 0 := by
  rw [← C_1] at ha
  rw [valuation_weight_filtration.weighted_grading_homomorphism.constant_poly_support_is_zero ha, zero_is_zero_graded_ideal_witt_constructions]

theorem pow_mem_valuation_set_graded_ideal_witt_constructions_2 (h : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω γ) (k : ℕ) : Q ^ k ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (k * γ) := by
  induction k with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul]
    exact mem_closed_sublevel_iff.2 fun a ha => (one_support_val_zero ha).le
  | succ k ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact mul_mem_valuation_set_graded_ideal_witt_constructions_2 ih h
theorem pow_mem_valuation_set_graded_ideal_witt_constructions_3 (h : Q ∈ weight_ge_submodule_graded_ideal_witt_constructions_2 p dep K ω γ) (k : ℕ) : Q ^ k ∈ weight_ge_submodule_graded_ideal_witt_constructions_2 p dep K ω (k * γ) := by
  induction k with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul]
    exact mem_closed_superlevel_iff.2 fun a ha => (one_support_val_zero ha).ge
  | succ k ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact mul_mem_valuation_set_graded_ideal_witt_constructions_3 ih h
theorem pow_mem_valuation_set_graded_ideal_witt_constructions_4 (h : Q ∈ weight_eq_submodule p dep K ω γ) (k : ℕ) : Q ^ k ∈ weight_eq_submodule p dep K ω (k * γ) := by
  induction k with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul]
    exact mem_valuation_set_iff_val_eq.2 fun a ha => one_support_val_zero ha
  | succ k ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact mul_mem_valuation_set_graded_ideal_witt_constructions_4 ih h

variable [Fintype ι] [DecidableEq ι]

private theorem derivative_support_val_bound {I a : grid_index_type dep} (ha : a ∈ (D p K I Q).support) (ω : ι → ℝ) :
    ∃ b ∈ Q.support, dual_vector_sum_formula p ω a = dual_vector_sum_formula p ω b - dual_vector_sum_formula p ω I := by
  obtain ⟨b, hb, e⟩ := hasse_derivative_support_weight_bound ha
  refine ⟨b, hb, eq_sub_of_add_eq ?_⟩
  simp only [weighted_sum_fintype_formula, e, ← Finset.sum_add_distrib, Pi.add_apply]
  exact Finset.sum_congr rfl fun l _ => by push_cast; ring

private theorem shifted_support_val_le (hω : ∀ l, 0 ≤ ω l) {y : main_hypothesis_structure_valuation_geometric_conditions_2 p ι K} {a : grid_index_type dep} (ha : a ∈ (alg_ev_map dep K y Q).support) :
    ∃ b ∈ Q.support, dual_vector_sum_formula p ω a ≤ dual_vector_sum_formula p ω b := by
  obtain ⟨b, hb, e, -⟩ := teichmuller_support_bound ha
  refine ⟨b, hb, ?_⟩
  rw [weighted_sum_fintype_formula, weighted_sum_fintype_formula]
  refine Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left ?_ (hω l)
  have hl : (level_weight p a l : ℝ) ≤ level_weight p b l := Nat.cast_le.2 (e l)
  have hp : (0 : ℝ) < p := prime_pos
  gcongr

private theorem shifted_support_val_eq {y : main_hypothesis_structure_valuation_geometric_conditions_2 p ι K} (hy : ∀ l, ω l ≠ 0 → y l = 0) {a : grid_index_type dep}
    (ha : a ∈ (alg_ev_map dep K y Q).support) : ∃ b ∈ Q.support, dual_vector_sum_formula p ω a = dual_vector_sum_formula p ω b := by
  obtain ⟨b, hb, -, e⟩ := teichmuller_support_bound ha
  refine ⟨b, hb, ?_⟩
  rw [weighted_sum_fintype_formula, weighted_sum_fintype_formula]
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases hl : ω l = 0
  · rw [hl, zero_mul, zero_mul]
  · rw [e l (hy l hl)]

theorem derivative_mem_valuation_set_graded_ideal_witt_constructions_2 (I : grid_index_type dep) (h : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω γ) : D p K I Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (γ - dual_vector_sum_formula p ω I) := by
  refine mem_closed_sublevel_iff.2 fun a ha => ?_
  obtain ⟨b, hb, e⟩ := derivative_support_val_bound ha ω
  linarith [mem_closed_sublevel_iff.1 h b hb]
theorem derivative_mem_valuation_set_graded_ideal_witt_constructions_3 (I : grid_index_type dep) (h : Q ∈ weight_eq_submodule p dep K ω γ) : D p K I Q ∈ weight_eq_submodule p dep K ω (γ - dual_vector_sum_formula p ω I) := by
  refine mem_valuation_set_iff_val_eq.2 fun a ha => ?_
  obtain ⟨b, hb, e⟩ := derivative_support_val_bound ha ω
  rw [e, mem_valuation_set_iff_val_eq.1 h b hb]
theorem shift_preserves_weighted_ideal_membership (hω : ∀ l, 0 ≤ ω l) (y : main_hypothesis_structure_valuation_geometric_conditions_2 p ι K) (h : Q ∈ weight_lt_submodule_graded_ideal_witt_constructions_2 p dep K ω γ) : alg_ev_map dep K y Q ∈ weight_lt_submodule_graded_ideal_witt_constructions_2 p dep K ω γ := by
  refine mem_open_sublevel_iff.2 fun a ha => ?_
  obtain ⟨b, hb, e⟩ := shifted_support_val_le hω ha
  exact e.trans_lt (mem_open_sublevel_iff.1 h b hb)

omit [Fintype ι] [DecidableEq ι] in
private theorem ideal_membership_iff_shifted_membership {y : main_hypothesis_structure_valuation_geometric_conditions_2 p ι K} : Q ∈ comap_submodule_graded_ideal_witt_constructions dep K y ω γ ↔ alg_ev_map dep K y Q ∈ weight_gt_submodule p dep K ω γ := Iff.rfl

theorem ideal_membership_iff_vanishing_derivatives {y : main_hypothesis_structure_valuation_geometric_conditions_2 p ι K} :
    Q ∈ comap_submodule_graded_ideal_witt_constructions dep K y ω γ ↔ ∀ I : grid_index_type dep, dual_vector_sum_formula p ω I ≤ γ → ev K dep y (D p K I Q) = 0 := by
  rw [ideal_membership_iff_shifted_membership, mem_open_superlevel_iff]
  refine forall_congr' fun I => ?_
  rw [mem_support_iff, teichmuller_coeff_equals_ev, ← not_le, not_imp_not]
theorem ideal_at_zero_equals_base : comap_submodule_graded_ideal_witt_constructions dep K (0 : main_hypothesis_structure_valuation_geometric_conditions_2 p ι K) ω γ = weight_gt_submodule p dep K ω γ := by
  ext Q
  rw [ideal_membership_iff_shifted_membership, teichmuller_zero_is_identity_graded_ideal_witt_constructions, AlgHom.id_apply]
theorem ideal_closed_under_multiplication_graded_ideal_witt_constructions (hω : ∀ l, 0 ≤ ω l) {y : main_hypothesis_structure_valuation_geometric_conditions_2 p ι K} (h : Q ∈ comap_submodule_graded_ideal_witt_constructions dep K y ω γ) (R : computable_with_exp_bound K dep) :
    Q * R ∈ comap_submodule_graded_ideal_witt_constructions dep K y ω γ := by
  rw [ideal_membership_iff_shifted_membership, map_mul, ← add_zero γ]
  exact mul_mem_valuation_set_mixed_graded_ideal_witt_constructions_3 (ideal_membership_iff_shifted_membership.1 h) (mem_closed_superlevel_iff.2 fun a _ => weighted_sum_nonneg_graded_ideal_witt_constructions hω a)
theorem derivative_reduces_weight {y : main_hypothesis_structure_valuation_geometric_conditions_2 p ι K} (I : grid_index_type dep) (h : Q ∈ comap_submodule_graded_ideal_witt_constructions dep K y ω γ) :
    D p K I Q ∈ comap_submodule_graded_ideal_witt_constructions dep K y ω (γ - dual_vector_sum_formula p ω I) := by
  rw [ideal_membership_iff_shifted_membership, teichmuller_D_commutes]
  refine mem_open_superlevel_iff.2 fun a ha => ?_
  obtain ⟨b, hb, e⟩ := derivative_support_val_bound ha ω
  linarith [mem_open_superlevel_iff.1 (ideal_membership_iff_shifted_membership.1 h) b hb]

private theorem ideal_monotone_in_truncation {y y' : main_hypothesis_structure_valuation_geometric_conditions_2 p ι K}
    (h : ∀ l, ω l ≠ 0 → WittVector.truncate (dep l) (y l) = WittVector.truncate (dep l) (y' l)) :
    comap_submodule_graded_ideal_witt_constructions dep K y ω γ ≤ comap_submodule_graded_ideal_witt_constructions dep K y' ω γ := by
  classical
  intro Q hQ
  let δ : main_hypothesis_structure_valuation_geometric_conditions_2 p ι K := fun l => if ω l = 0 then y' l - y l else 0
  have hδ : alg_ev_map dep K y' = alg_ev_map dep K (δ + y) := by
    refine teichmuller_injective_on_truncations fun l => ?_
    by_cases hl : ω l = 0
    · simp [δ, hl]
    · simp [δ, hl, h l hl]
  rw [ideal_membership_iff_shifted_membership, hδ, teichmuller_add_composition]
  refine mem_open_superlevel_iff.2 fun a ha => ?_
  obtain ⟨b, hb, e⟩ := shifted_support_val_eq (ω := ω) (fun l hl => ite_eq_right hl) ha
  exact (mem_open_superlevel_iff.1 (ideal_membership_iff_shifted_membership.1 hQ) b hb).trans_eq e.symm

theorem ideal_eq_under_truncation_agreement {y y' : main_hypothesis_structure_valuation_geometric_conditions_2 p ι K}
    (h : ∀ l, ω l ≠ 0 → WittVector.truncate (dep l) (y l) = WittVector.truncate (dep l) (y' l)) :
    comap_submodule_graded_ideal_witt_constructions dep K y ω γ = comap_submodule_graded_ideal_witt_constructions dep K y' ω γ := by
  exact le_antisymm (ideal_monotone_in_truncation h) (ideal_monotone_in_truncation fun l hl => (h l hl).symm)
theorem ideal_decomposition_inequality {y : main_hypothesis_structure_valuation_geometric_conditions_2 p ι K} {ω₁ ω₂ : ι → ℝ} (h₂ : ∀ l, 0 ≤ ω₂ l) (hω : ∀ l, ω l ≤ ω₁ l + ω₂ l)
    (h : Q ∈ comap_submodule_graded_ideal_witt_constructions dep K y ω (γ + γ')) (h' : Q ∈ weight_lt_submodule_graded_ideal_witt_constructions_2 p dep K ω₂ γ') : Q ∈ comap_submodule_graded_ideal_witt_constructions dep K y ω₁ γ := by
  refine ideal_membership_iff_shifted_membership.2 (mem_open_superlevel_iff.2 fun a ha => ?_)
  have h1 : γ + γ' < dual_vector_sum_formula p ω a := mem_open_superlevel_iff.1 (ideal_membership_iff_shifted_membership.1 h) a ha
  have h2 : dual_vector_sum_formula p ω₂ a < γ' := mem_open_sublevel_iff.1 (shift_preserves_weighted_ideal_membership h₂ y h') a ha
  have h3 : dual_vector_sum_formula p ω a ≤ dual_vector_sum_formula p ω₁ a + dual_vector_sum_formula p ω₂ a := (weighted_sum_monotone_in_weights hω a).trans_eq (weighted_sum_additive_in_weights ω₁ ω₂ a)
  linarith

variable (p) in
def indicator_nonneg_real (n : ℕ) (T : Finset ι) (v : tree_node_tree_pullback_submodule dep) : ℕ := if v.1.1 ∈ T then p ^ (v.1.2 + (n - dep v.1.1)) else 0

omit [Fintype ι] in
theorem weight_finsupp_identity {n : ℕ} (hn : ∀ l, dep l ≤ n) (T : Finset ι) (a : grid_index_type dep) :
    (Finsupp.weight (indicator_nonneg_real p n T) a : ℝ) * p = dual_vector_sum_formula p (indicator_function_graded_ideal_witt_constructions T) a * (p : ℝ) ^ n := by
  induction a using Finsupp.induction_linear with
  | zero => simp [zero_is_zero_graded_ideal_witt_constructions]
  | add a b ha hb => rw [map_add, support_sum_bound_add, Nat.cast_add, add_mul, add_mul, ha, hb]
  | single v k =>
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (hn v.1.1)
    have hp : (p : ℝ) ≠ 0 := prime_pos.ne'
    rw [Finsupp.weight_single, witt_vector_single_valuation, indicator_nonneg_real, indicator_function_graded_ideal_witt_constructions, monomial_weight, hd, Nat.add_sub_cancel_left]
    split_ifs
    · simp only [smul_eq_mul]
      push_cast
      field_simp
      ring
    · simp

variable (p dep K) in
def graded_ideal_generator (n : ℕ) (T : Finset ι) : valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant (computable_with_exp_bound K dep) := valuation_weight_filtration.weight_filtration_valuation_weight_filtration K fun v => (indicator_nonneg_real p n T v : ℤ)

variable (dep K) in
def twisted_ideal_by_witt_vector (n : ℕ) (T : Finset ι) (y : main_hypothesis_structure_valuation_geometric_conditions_2 p ι K) : valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant (computable_with_exp_bound K dep) where
  F x := ((valuation_weight_filtration.weight_filtration_valuation_weight_filtration K fun v : tree_node_tree_pullback_submodule dep => -(indicator_nonneg_real p n T v : ℤ)).F x).comap (alg_ev_map dep K y : computable_with_exp_bound K dep →+* computable_with_exp_bound K dep).toAddMonoidHom
  one := by simpa using (valuation_weight_filtration.weight_filtration_valuation_weight_filtration K fun v : tree_node_tree_pullback_submodule dep => -(indicator_nonneg_real p n T v : ℤ)).one
  mul := fun ha hb => by
    simpa using (valuation_weight_filtration.weight_filtration_valuation_weight_filtration K fun v : tree_node_tree_pullback_submodule dep => -(indicator_nonneg_real p n T v : ℤ)).mul ha hb

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
private theorem coeff_of_p_eq_X (l : ι) {j : ℕ} (hj : j < dep l) :
    (teichm_ller_lift p dep K l).coeff j = X (⟨(l, j), hj⟩ : tree_node_tree_pullback_submodule dep) :=
  dite_eq_left hj

omit [Fact p.Prime] [Fintype ι] in
private theorem weight_exponent_explicit_formula (n : ℕ) (T : Finset ι) (l : ι) {j : ℕ} (hj : j < dep l) :
    (indicator_nonneg_real p n T (⟨(l, j), hj⟩ : tree_node_tree_pullback_submodule dep) : ℤ) = (if l ∈ T then (p : ℤ) ^ (n - dep l) else 0) * (p : ℤ) ^ j := by
  by_cases hl : l ∈ T
  · simp [indicator_nonneg_real, hl, pow_add, mul_comm]
  · simp [indicator_nonneg_real, hl]

theorem graded_ideal_coefficient_property {n : ℕ} (T : Finset ι) (l : ι) (m : ℕ) :
    valuation_weight_filtration.coeff_in_filter_scaled (graded_ideal_generator p dep K n T) (if l ∈ T then (p : ℤ) ^ (n - dep l) else 0) m (teichm_ller_lift p dep K l) := by
  intro j _
  by_cases hj : j < dep l
  · rw [coeff_of_p_eq_X l hj, ← weight_exponent_explicit_formula n T l hj]
    exact valuation_weight_filtration.variable_in_weight_filtration_valuation_weight_filtration (fun v => (indicator_nonneg_real p n T v : ℤ)) _
  · have h0 : (teichm_ller_lift p dep K l).coeff j = 0 := by simp [teichm_ller_lift, hj]
    rw [h0]
    exact zero_mem _

omit [Fintype ι] [DecidableEq ι] in
private theorem coeff_eval_eq_X (y : main_hypothesis_structure_valuation_geometric_conditions_2 p ι K) (l : ι) {j : ℕ} (hj : j < dep l) :
    alg_ev_map dep K y ((teichm_ller_lift p dep K l - main_hypothesis_structure_valuation_geometric_conditions_2.map (C : K →+* computable_with_exp_bound K dep) y l).coeff j) = X (⟨(l, j), hj⟩ : tree_node_tree_pullback_submodule dep) := by
  have hC : WittVector.map (alg_ev_map dep K y : computable_with_exp_bound K dep →+* computable_with_exp_bound K dep) (main_hypothesis_structure_valuation_geometric_conditions_2.map (C : K →+* computable_with_exp_bound K dep) y l) =
      main_hypothesis_structure_valuation_geometric_conditions_2.map (C : K →+* computable_with_exp_bound K dep) y l := by
    ext1 i
    simp only [main_hypothesis_structure_valuation_geometric_conditions_2.map, WittVector.map_coeff]
    exact (alg_ev_map dep K y).commutes _
  have hu : WittVector.truncate (dep l) (WittVector.map (alg_ev_map dep K y : computable_with_exp_bound K dep →+* computable_with_exp_bound K dep) (teichm_ller_lift p dep K l)) =
      WittVector.truncate (dep l) (main_hypothesis_structure_valuation_geometric_conditions_2.map (C : K →+* computable_with_exp_bound K dep) y l + teichm_ller_lift p dep K l) :=
    truncate_map_ev_teichmuller (main_hypothesis_structure_valuation_geometric_conditions_2.map (C : K →+* computable_with_exp_bound K dep) y + teichm_ller_lift p dep K) l
  have pred_trace : WittVector.truncate (dep l) (WittVector.map (alg_ev_map dep K y : computable_with_exp_bound K dep →+* computable_with_exp_bound K dep)
      (teichm_ller_lift p dep K l - main_hypothesis_structure_valuation_geometric_conditions_2.map (C : K →+* computable_with_exp_bound K dep) y l)) = WittVector.truncate (dep l) (teichm_ller_lift p dep K l) := by
    rw [map_sub, map_sub, hC, hu, map_add, add_sub_cancel_left]
  have hj' := congrArg (TruncatedWittVector.coeff ⟨j, hj⟩) pred_trace
  rw [WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.map_coeff, coeff_of_p_eq_X l hj] at hj'
  exact hj'

theorem coeff_neg_pow_eval {n : ℕ} (T : Finset ι) (y : main_hypothesis_structure_valuation_geometric_conditions_2 p ι K) (l : ι) {m : ℕ} (hm : m < dep l) :
    valuation_weight_filtration.coeff_in_filter_scaled (twisted_ideal_by_witt_vector dep K n T y) (if l ∈ T then -(p : ℤ) ^ (n - dep l) else 0) m
      (teichm_ller_lift p dep K l - main_hypothesis_structure_valuation_geometric_conditions_2.map (C : K →+* computable_with_exp_bound K dep) y l) := by
  intro j hjm
  have hj : j < dep l := hjm.trans_lt hm
  have hw : (if l ∈ T then -(p : ℤ) ^ (n - dep l) else 0) * (p : ℤ) ^ j =
      -(indicator_nonneg_real p n T (⟨(l, j), hj⟩ : tree_node_tree_pullback_submodule dep) : ℤ) := by
    rw [weight_exponent_explicit_formula]
    split_ifs <;> ring
  have hX := valuation_weight_filtration.variable_in_weight_filtration_valuation_weight_filtration (R := K) (fun v : tree_node_tree_pullback_submodule dep => -(indicator_nonneg_real p n T v : ℤ)) ⟨(l, j), hj⟩
  rw [hw]
  change alg_ev_map dep K y _ ∈ (valuation_weight_filtration.weight_filtration_valuation_weight_filtration K fun v : tree_node_tree_pullback_submodule dep => -(indicator_nonneg_real p n T v : ℤ)).F _
  rw [coeff_eval_eq_X y l hj]
  exact hX

omit [Fact p.Prime] in
private theorem finsupp_weight_sum_formula (g : ι → ℤ) (a : grid_index_type dep) :
    Finsupp.weight (fun v : tree_node_tree_pullback_submodule dep => g v.1.1 * (p : ℤ) ^ v.1.2) a = ∑ l, g l * (level_weight p a l : ℤ) := by
  induction a using Finsupp.induction_linear with
  | zero => simp [weight_zero_is_zero]
  | add a b ha hb =>
    rw [map_add, ha, hb, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_additive_on_ideal]; push_cast; ring
  | single v k =>
    rw [Finsupp.weight_single, Finset.sum_eq_single v.1.1]
    · rw [map_single_ideal, ite_eq_left rfl, nsmul_eq_mul]; push_cast; ring
    · intro l _ hl
      rw [map_single_ideal, ite_eq_right hl.symm]; simp
    · simp

theorem filtration_bound_from_coefficients {S : Type} [CommRing S] [Algebra K S] (Φ : valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant S) (hm : Monotone Φ.F)
    (hK : ∀ c : K, algebraMap K S c ∈ Φ.F 0) {z : main_hypothesis_structure_valuation_geometric_conditions_2 p ι S} {g : ι → ℤ}
    (hz : ∀ l, ∀ j < dep l, (z l).coeff j ∈ Φ.F (g l * (p : ℤ) ^ j)) {x : ℤ}
    (hQ : ∀ a ∈ Q.support, ∑ l, g l * (level_weight p a l : ℤ) ≤ x) : ev K dep z Q ∈ Φ.F x := by
  refine Φ.aeval_in_filtered_ring_bounded_weight hm hK (fun v : tree_node_tree_pullback_submodule dep => g v.1.1 * (p : ℤ) ^ v.1.2) _ x Q (fun v _ => hz _ _ v.2) fun a ha => ?_
  rw [finsupp_weight_sum_formula]
  exact hQ a ha
end ring

section field
variable {K : Type} [Field K] [Finite ι] {N : ℝ}

theorem trunc_at_N_finite_dim (N : ℝ) : Module.Finite K (filtration_submodule_graded_ideal_witt_constructions p dep K N) := by
  have hfin : {a : grid_index_type dep | dual_vector_sum_formula p 1 a < N}.Finite :=
    (sublevel_set_finite_graded_ideal_witt_constructions_3 (p := p) N).subset fun a (ha : dual_vector_sum_formula p 1 a < N) => ha.le
  have := hfin.to_subtype
  exact Module.Finite.of_basis (basisRestrictSupport K {a : grid_index_type dep | dual_vector_sum_formula p 1 a < N})

instance (N : ℝ) : Module.Finite K (filtration_submodule_graded_ideal_witt_constructions p dep K N) := trunc_at_N_finite_dim N

variable (p dep K) in
def coannihilator_map_to_series (N : ℝ) (b : Submodule K (filtration_dual p dep K N)) : Submodule K (computable_with_exp_bound K dep) :=
  b.dualCoannihilator.map (filtration_submodule_graded_ideal_witt_constructions p dep K N).subtype

theorem coannihilator_galois_upper (M : Submodule K (computable_with_exp_bound K dep)) : coannihilator_map_to_series p dep K N (dual_annihilator_of_submodule p dep K N M) = M ⊓ filtration_submodule_graded_ideal_witt_constructions p dep K N := by
  rw [coannihilator_map_to_series, dual_annihilator_of_submodule, Subspace.dualAnnihilator_dualCoannihilator_eq, Submodule.map_comap_subtype, inf_comm]
theorem coannihilator_sup_to_inf (a b : Submodule K (filtration_dual p dep K N)) : coannihilator_map_to_series p dep K N (a ⊔ b) = coannihilator_map_to_series p dep K N a ⊓ coannihilator_map_to_series p dep K N b := by
  rw [coannihilator_map_to_series, Submodule.dualCoannihilator_sup_eq, Submodule.map_inf _ (filtration_submodule_graded_ideal_witt_constructions p dep K N).injective_subtype]
  rfl

private theorem dual_inf_coannihilator_eq_sup {V : Type} [AddCommGroup V] [Module K V] [Module.Finite K V]
    (a b : Submodule K (Module.Dual K V)) :
    (a ⊓ b).dualCoannihilator = a.dualCoannihilator ⊔ b.dualCoannihilator := by
  rw [← Subspace.dualAnnihilator_inj, Submodule.dualAnnihilator_sup_eq]
  simp only [Subspace.dualCoannihilator_dualAnnihilator_eq]

theorem coannihilator_inf_to_sup (a b : Submodule K (filtration_dual p dep K N)) : coannihilator_map_to_series p dep K N (a ⊓ b) = coannihilator_map_to_series p dep K N a ⊔ coannihilator_map_to_series p dep K N b := by
  rw [coannihilator_map_to_series, dual_inf_coannihilator_eq_sup, Submodule.map_sup]
  rfl
theorem coannihilator_order_reversing {a b : Submodule K (filtration_dual p dep K N)} : a ≤ b ↔ coannihilator_map_to_series p dep K N b ≤ coannihilator_map_to_series p dep K N a := by
  rw [coannihilator_map_to_series, coannihilator_map_to_series, Submodule.map_le_map_iff_of_injective (filtration_submodule_graded_ideal_witt_constructions p dep K N).injective_subtype,
    ← Subspace.dualAnnihilator_le_dualAnnihilator_iff (W := a.dualCoannihilator), Subspace.dualCoannihilator_dualAnnihilator_eq,
    Subspace.dualCoannihilator_dualAnnihilator_eq]

private theorem coannihilator_finite_dim (b : Submodule K (filtration_dual p dep K N)) : Module.Finite K (coannihilator_map_to_series p dep K N b) :=
  Module.Finite.map _ _

private theorem coannihilator_dim_formula (b : Submodule K (filtration_dual p dep K N)) :
    Module.finrank K b + Module.finrank K (coannihilator_map_to_series p dep K N b) = Module.finrank K (filtration_submodule_graded_ideal_witt_constructions p dep K N) := by
  rw [coannihilator_map_to_series, Submodule.finrank_map_subtype_eq, Subspace.finrank_add_finrank_dualCoannihilator_eq]

theorem coannihilator_disjoint_dim_bound {a b : Submodule K (filtration_dual p dep K N)} {M : Submodule K (computable_with_exp_bound K dep)} (hb : M ≤ coannihilator_map_to_series p dep K N b)
    (ha : Disjoint M (coannihilator_map_to_series p dep K N a)) :
    Module.finrank K M + Module.finrank K b ≤ Module.finrank K ↥(a ⊔ b) := by
  have := coannihilator_finite_dim b
  have := coannihilator_finite_dim (a ⊔ b)
  have : Module.Finite K M := Submodule.finiteDimensional_of_le hb
  have hle : M ⊔ coannihilator_map_to_series p dep K N (a ⊔ b) ≤ coannihilator_map_to_series p dep K N b := sup_le hb (coannihilator_order_reversing.1 le_sup_right)
  have hdis : M ⊓ coannihilator_map_to_series p dep K N (a ⊔ b) = ⊥ := (ha.mono_right (coannihilator_order_reversing.1 le_sup_left)).eq_bot
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq M (coannihilator_map_to_series p dep K N (a ⊔ b))
  rw [hdis, finrank_bot, add_zero] at h1
  have h2 := Submodule.finrank_mono hle
  have h3 := coannihilator_dim_formula b
  have h4 := coannihilator_dim_formula (a ⊔ b)
  omega

private theorem support_characterization_graded_ideal_witt_constructions [DecidableEq ι] (γ : ℝ) : ∃ (w : tree_node_tree_pullback_submodule dep → ℕ) (s : ℕ),
    ∀ Q : computable_with_exp_bound K dep, Q ∈ weight_gt_submodule p dep K 1 γ ↔ valuation_weight_filtration.mv_polynomial_weight_lower_bound w s Q := by
  have := Fintype.ofFinite ι
  let n := Finset.univ.sup dep
  have hn : ∀ l, dep l ≤ n := fun l => Finset.le_sup (Finset.mem_univ l)
  have house_one_le_one_house_function_and_theta_polynomials : indicator_function_graded_ideal_witt_constructions (Finset.univ : Finset ι) = 1 := funext fun l => ite_eq_left (Finset.mem_univ l)
  refine ⟨indicator_nonneg_real p n Finset.univ, (⌊γ * (p : ℝ) ^ n / p⌋ + 1).toNat, fun Q => ?_⟩
  refine forall₂_congr fun a _ => ?_
  have hw := weight_finsupp_identity (p := p) hn Finset.univ a
  rw [house_one_le_one_house_function_and_theta_polynomials] at hw
  rw [Int.toNat_le, Int.add_one_le_iff, Int.floor_lt, Int.cast_natCast, div_lt_iff₀ prime_pos, hw,
    mul_lt_mul_iff_left₀ (pow_pos prime_pos n)]
  rfl

theorem eval_divisibility_cancellation [DecidableEq ι] {y : main_hypothesis_structure_valuation_geometric_conditions_2 p ι K} {F Q : computable_with_exp_bound K dep} {γ : ℝ} (hF : ev K dep y F ≠ 0)
    (h : F * Q ∈ comap_submodule_graded_ideal_witt_constructions dep K y 1 γ) : Q ∈ comap_submodule_graded_ideal_witt_constructions dep K y 1 γ := by
  obtain ⟨w, s, hw⟩ := support_characterization_graded_ideal_witt_constructions (p := p) (dep := dep) (K := K) γ
  rw [ideal_membership_iff_shifted_membership, hw] at h ⊢
  rw [map_mul] at h
  refine h.almost_leq_of_scaled ?_
  have hc : constantCoeff (alg_ev_map dep K y F) = ev K dep y F := by
    rw [constantCoeff_eq, teichmuller_coeff_equals_ev, diameter_zero, Module.End.one_apply]
  rwa [hc]
end field

end entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions
