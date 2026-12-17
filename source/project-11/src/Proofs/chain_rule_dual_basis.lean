import Proofs.diophantine_elimination

noncomputable section
open scoped Classical

namespace multivariate_polynomial_homogeneous.minimal_poly_height_bounds.tower_data_probabilistic_independence_bounds.extension_with_linear_independence
open bounded_height_framework bounded_height_framework.V bounded_height_framework.V.padic_derivative_nondegeneracy MvPolynomial bounded_height_framework.V.algebraic_independence_bounding

variable {ι : Type} [Fintype ι]

theorem pderiv_commutes_with_aeval_linear {κ : Type} (φ : ι → MvPolynomial κ ℤ) (p : MvPolynomial ι ℤ) (j : κ) :
    pderiv j (aeval φ p) = ∑ l, aeval φ (pderiv l p) * pderiv j (φ l) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p m h =>
    simp only [map_mul, aeval_X, Derivation.leibniz, h, smul_eq_mul, pderiv_X, Pi.single_apply]
    simp [add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc, apply_ite (bind₁ φ), ite_mul,
      Finset.sum_ite_eq]

omit [Fintype ι] in
theorem aeval_aeval_composition_chain_rule_dual_basis_construction {κ : Type} (φ : ι → MvPolynomial κ ℤ) (x : κ → ℚ) (p : MvPolynomial ι ℤ) :
    aeval x (aeval φ p) = aeval (fun l => aeval x (φ l)) p := by
  rw [← AlgHom.comp_apply, comp_aeval]

theorem pderiv_X_j_aeval {κ : Type} (x : κ → ℚ) (j m : κ) :
    aeval x (pderiv m (X j : MvPolynomial κ ℤ)) = if m = j then 1 else 0 := by
  by_cases h : m = j
  · subst h; simp
  · simp [pderiv_X_of_ne (Ne.symm h), h]

theorem pderiv_X_plus_C_aeval {κ : Type} (x : κ → ℚ) (j m : κ) (c : ℤ) :
    aeval x (pderiv m (X j + C c : MvPolynomial κ ℤ)) = if m = j then 1 else 0 := by
  rw [map_add, pderiv_C, add_zero, pderiv_X_j_aeval]

theorem sum_pderiv_X_j_eq_u_j {κ : Type} [Fintype κ] (x u : κ → ℚ) (j : κ) :
    ∑ m, u m * aeval x (pderiv m (X j : MvPolynomial κ ℤ)) = u j := by
  simp only [pderiv_X_j_aeval, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true]

theorem sum_pderiv_X_plus_C_eq_u_j {κ : Type} [Fintype κ] (x u : κ → ℚ) (j : κ) (c : ℤ) :
    ∑ m, u m * aeval x (pderiv m (X j + C c : MvPolynomial κ ℤ)) = u j := by
  simp only [pderiv_X_plus_C_aeval, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true]

theorem chain_rule_aeval_substitution {κ : Type} [Fintype κ] (φ : ι → MvPolynomial κ ℤ) (x : κ → ℚ) (y : ι → ℚ)
    (coord : ι → κ) (hy : ∀ l, aeval x (φ l) = y l)
    (hφ : ∀ l m, aeval x (pderiv m (φ l)) = if m = coord l then 1 else 0) (u : κ → ℚ)
    (p : MvPolynomial ι ℤ) :
    ∑ m, u m * aeval x (pderiv m (aeval φ p)) = edge_point y (u ∘ coord) p := by
  have complex_sign_to_zmod2 : ∀ q, aeval x (aeval φ q) = aeval y q := fun q => by
    rw [aeval_aeval_composition_chain_rule_dual_basis_construction]; simp only [hy]
  simp only [pderiv_commutes_with_aeval_linear, map_sum, map_mul, complex_sign_to_zmod2, hφ, Finset.mul_sum, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, edge_point, Function.comp_apply]

theorem linear_poly_degree_bound_chain_rule_dual_basis_construction {κ : Type} (j : κ) (c : ℤ) :
    (X j + C c : MvPolynomial κ ℤ).totalDegree ≤ 1 ∧ mv_polynomial_l1_norm_polynomial_l1_norm_height (X j + C c : MvPolynomial κ ℤ) ≤
        1 + c.natAbs := by
  constructor
  · refine (totalDegree_add _ _).trans (max_le ?_ ?_)
    · rw [totalDegree_X]
    · rw [totalDegree_C]; omega
  · refine (coeff_nat_abs_add_le _ _).trans ?_
    have h1 : (X j : MvPolynomial κ ℤ) = monomial (Finsupp.single j 1) 1 := rfl
    rw [h1, C_apply, coeff_nat_abs_monomial, coeff_nat_abs_monomial]
    simp

theorem base_case_single_variable {κ : Type} {N : ℕ} (hN : 2 ≤ N) (j : κ) : number_field_height_closure.size_constraints N 1 (X j : MvPolynomial κ
    ℤ) := by
  have h1 : (X j : MvPolynomial κ ℤ) = monomial (Finsupp.single j 1) 1 := rfl
  refine ⟨by rw [totalDegree_X], ?_⟩
  show mv_polynomial_l1_norm_polynomial_l1_norm_height (X j : MvPolynomial κ ℤ) ≤ _
  rw [h1, coeff_nat_abs_monomial]
  simp; omega

theorem implies_factorial_inequality_bounds {κ : Type} {N c : ℕ} (hN : 2 ≤ N) {P : MvPolynomial κ ℤ}
    (h : main_estimates_and_descent c P) :
    number_field_height_closure.size_constraints N c P :=
  ⟨h.1, h.2.trans (Nat.pow_le_pow_left hN c)⟩

section System
variable {Φ : Type} [Fintype Φ] {s : ℕ} (e : Fin s ↪ ι) (y : ι → ℚ) (ξ : Φ → MvPolynomial ι ℤ)

abbrev twisted_all_steps_in_complement := {l : ι // l ∉ Set.range e}

abbrev consistency_structure := {i : Φ // aeval y (ξ i) ≠ 0}

abbrev diophantine_approximation_bounds := twisted_all_steps_in_complement e ⊕ Unit ⊕ consistency_structure y ξ

def shift (l : ι) : ℤ := if y l = 0 then 1 else 0

omit [Fintype ι] in
theorem shift_nonvanishing (l : ι) : y l + shift y l ≠ 0 := by
  unfold shift; split_ifs with h <;> simp [h]

omit [Fintype ι] in
theorem shift_natAbs_bound (l : ι) : (shift y l).natAbs ≤ 1 := by
  unfold shift; split_ifs <;> simp

theorem card_decomposition : Fintype.card ι = s + Fintype.card (twisted_all_steps_in_complement e) := by
  have := Fintype.card_congr ((Equiv.sumCongr (Equiv.ofInjective e e.injective)
    (Equiv.refl (twisted_all_steps_in_complement e))).trans (Equiv.sumCompl fun l => l ∈ Set.range e))
  rw [Fintype.card_sum, Fintype.card_fin] at this
  exact this.symm

variable {r : ℕ} (E : Fin r ≃ diophantine_approximation_bounds e y ξ)

def single_entry_row (l : ι) : Fin s ⊕ Fin r :=
  if h : l ∈ Set.range e then .inl ((Equiv.ofInjective e e.injective).symm ⟨l, h⟩) else .inr
      (E.symm (.inl ⟨l, h⟩))

omit [Fintype ι] [Fintype Φ] in
theorem index_splitting_on_range (a : Fin s) : single_entry_row e y ξ E (e a) = .inl a := by
  have h : e a ∈ Set.range e := ⟨a, rfl⟩
  rw [single_entry_row, dif_pos h]
  exact congrArg Sum.inl (Equiv.ofInjective_symm_apply e.injective a)

omit [Fintype ι] [Fintype Φ] in
theorem index_splitting_off_range (l : twisted_all_steps_in_complement e) : single_entry_row e y ξ E l = .inr (E.symm (.inl l)) := by
  rw [single_entry_row, dif_neg l.2]

def tensor_table_evaluate : diophantine_approximation_bounds e y ξ → ℚ
  | .inl l => y l + shift y l
  | .inr (.inl _) => 2
  | .inr (.inr i) => aeval y (ξ i)

def lift_to_away_den : Fin s ⊕ Fin r → ℚ := Sum.elim (fun a => y (e a)) fun k => tensor_table_evaluate e y ξ (E k)

def subst (l : ι) : MvPolynomial (Fin s ⊕ Fin r) ℤ := X (single_entry_row e y ξ E l) + C (-shift y l)

omit [Fintype ι] [Fintype Φ] in
theorem subst_then_aeval_eq_eval (hy : ∀ a, y (e a) ≠ 0) (l : ι) : aeval (lift_to_away_den e y ξ E) (subst e y ξ E l) =
    y l := by
  by_cases h : l ∈ Set.range e
  · obtain ⟨a, rfl⟩ := h
    simp [subst, index_splitting_on_range, lift_to_away_den, shift, hy a]
  · have := index_splitting_off_range e y ξ E ⟨l, h⟩
    simp only at this
    simp [subst, this, lift_to_away_den, tensor_table_evaluate]

omit [Fintype ι] [Fintype Φ] in
theorem subst_aeval_composition (hy : ∀ a, y (e a) ≠ 0) (P : MvPolynomial ι ℤ) :
    aeval (lift_to_away_den e y ξ E) (aeval (subst e y ξ E) P) = aeval y P := by
  rw [aeval_aeval_composition_chain_rule_dual_basis_construction]; simp only [subst_then_aeval_eq_eval e y ξ E hy]

omit [Fintype Φ] in
theorem pderiv_subst_aeval_identity (hy : ∀ a, y (e a) ≠ 0) (u : Fin s ⊕ Fin r → ℚ) (P : MvPolynomial ι ℤ) :
    ∑ m, u m * aeval (lift_to_away_den e y ξ E) (pderiv m (aeval (subst e y ξ E) P)) =
        edge_point y (u ∘ single_entry_row e y ξ E) P :=
  chain_rule_aeval_substitution _ _ _ _ (subst_then_aeval_eq_eval e y ξ E hy) (fun _ _ => pderiv_X_plus_C_aeval _ _ _ _) u P

variable (ρ : ι → MvPolynomial ι ℤ)

def rho_map : diophantine_approximation_bounds e y ξ → MvPolynomial (Fin s ⊕ Fin r) ℤ
  | .inl l => aeval (subst e y ξ E) (ρ l)
  | .inr (.inl u) => X (.inr (E.symm (.inr (.inl u)))) + C (-2)
  | .inr (.inr i) => X (.inr (E.symm (.inr (.inr i)))) - aeval (subst e y ξ E) (ξ i)

omit [Fintype Φ] in
theorem pderiv_rho_inl_identity (hy : ∀ a, y (e a) ≠ 0) (u : Fin s ⊕ Fin r → ℚ) (l : twisted_all_steps_in_complement e) :
    ∑ m, u m * aeval (lift_to_away_den e y ξ E) (pderiv m (rho_map e y ξ E ρ (.inl l))) =
      edge_point y (u ∘ single_entry_row e y ξ E) (ρ l) :=
  pderiv_subst_aeval_identity e y ξ E hy u (ρ l)

omit [Fintype ι] [Fintype Φ] in
theorem pderiv_rho_inr_inl_identity (u : Fin s ⊕ Fin r → ℚ) (t : Unit) :
    ∑ m, u m * aeval (lift_to_away_den e y ξ E) (pderiv m (rho_map e y ξ E ρ (.inr (.inl t)))) =
      u (.inr (E.symm (.inr (.inl t)))) :=
  sum_pderiv_X_plus_C_eq_u_j _ _ _ _

omit [Fintype Φ] in
theorem pderiv_rho_inr_inr_identity (hy : ∀ a, y (e a) ≠ 0) (u : Fin s ⊕ Fin r → ℚ) (i : consistency_structure y ξ) :
    ∑ m, u m * aeval (lift_to_away_den e y ξ E) (pderiv m (rho_map e y ξ E ρ (.inr (.inr i)))) =
      u (.inr (E.symm (.inr (.inr i)))) - edge_point y (u ∘ single_entry_row e y ξ E) (ξ i) := by
  simp only [rho_map, map_sub, mul_sub, Finset.sum_sub_distrib, sum_pderiv_X_j_eq_u_j,
      pderiv_subst_aeval_identity e y ξ E hy]

def linear_map_split (ρ : ι → MvPolynomial ι ℤ) : (ι → ℚ) →ₗ[ℚ] (Fin s → ℚ) × (twisted_all_steps_in_complement e → ℚ) where
  toFun v := (fun a => v (e a), fun l => edge_point y v (ρ l))
  map_add' v w := by
    ext <;> simp [edge_point, add_mul, Finset.sum_add_distrib]
  map_smul' c v := by
    ext <;> simp [edge_point, Finset.mul_sum, mul_assoc]

theorem linear_map_split_injective {ρ : ι → MvPolynomial ι ℤ} (hT : jacobian_nondegeneracy_algebraic_independence_bounding (Finset.univ.map e) ρ y) :
    Function.Injective (linear_map_split e y ρ) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro v boolean_component_weight
  refine hT.2 v (fun l hl => ?_) fun i hi => ?_
  · obtain ⟨a, -, rfl⟩ := Finset.mem_map.mp hl
    have := congrFun (congrArg Prod.fst boolean_component_weight) a
    simpa [linear_map_split] using this
  · have hi' : i ∉ Set.range e := fun ⟨a, ha⟩ => hi (Finset.mem_map.mpr ⟨a, Finset.mem_univ _, ha⟩)
    have := congrFun (congrArg Prod.snd boolean_component_weight) ⟨i, hi'⟩
    simp only [linear_map_split, LinearMap.coe_mk, AddHom.coe_mk, Prod.snd_zero, Pi.zero_apply] at this
    exact this

theorem linear_map_split_surjective {ρ : ι → MvPolynomial ι ℤ} (hT : jacobian_nondegeneracy_algebraic_independence_bounding (Finset.univ.map e) ρ y) :
    Function.Surjective (linear_map_split e y ρ) := by
  refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mp
      (linear_map_split_injective e y hT)
  rw [Module.finrank_prod, Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card,
    Module.finrank_fintype_fun_eq_card, Fintype.card_fin, card_decomposition e]

theorem dual_basis_exists_chain_rule_dual_basis_construction {ρ : ι → MvPolynomial ι ℤ} (hT : jacobian_nondegeneracy_algebraic_independence_bounding (Finset.univ.map e) ρ y) :
    ∃ v : Fin s → ι → ℚ, (∀ a b, v a (e b) = if a = b then 1 else 0) ∧ ∀ a (l : twisted_all_steps_in_complement e),
        edge_point y (v a) (ρ l) = 0 := by
  choose v boolean_component_weight using fun a : Fin s => linear_map_split_surjective e y hT
      ((fun b => if a = b then 1 else 0), 0)
  refine ⟨v, fun a b => ?_, fun a l => ?_⟩
  · have := congrFun (congrArg Prod.fst (boolean_component_weight a)) b
    simpa [linear_map_split] using this
  · have := congrFun (congrArg Prod.snd (boolean_component_weight a)) l
    simp only [linear_map_split, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at this
    exact this

omit [Fintype ι] in
theorem dual_family_linear_independent {v : Fin s → ι → ℚ}
    (boolean_component_weight : ∀ a b, v a (e b) = if a = b then 1 else 0) :
    LinearIndependent ℚ v := by
  refine LinearIndependent.of_comp (LinearMap.funLeft ℚ ℚ e) ?_
  convert (Pi.basisFun ℚ (Fin s)).linearIndependent using 1
  funext a b
  rw [Function.comp_apply, LinearMap.funLeft_apply, Pi.basisFun_apply]
  simp only [boolean_component_weight]
  by_cases h : a = b
  · subst h; simp
  · simp [h]

omit [Fintype Φ] in
theorem aeval_rho_map_nonzero (hy : ∀ a, y (e a) ≠ 0) (hT : jacobian_nondegeneracy_algebraic_independence_bounding (Finset.univ.map e) ρ y) :
    aeval (lift_to_away_den e y ξ E) (witt_vector_height_assembly.step_finite_decomposition.jacobian_matrix_outside_set
        fun k => rho_map e y ξ E ρ (E k)) ≠ 0 := by
  rw [witt_vector_height_assembly.step_finite_decomposition.jacobian_matrix_outside_set, AlgHom.map_det]
  intro hd
  obtain ⟨w, hw0, hw⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
  set u : Fin s ⊕ Fin r → ℚ := Sum.elim 0 w
  have height_bound_bilinear : ∀ q, ∑ m, u m * aeval (lift_to_away_den e y ξ E) (pderiv m (rho_map e y ξ E ρ q)) = 0 := by
    intro q
    have := congrFun hw (E.symm q)
    rw [Fintype.sum_sum_type]
    simpa [Matrix.mulVec, dotProduct, u, mul_comm] using this
  have boolean_component_weight : u ∘ single_entry_row e y ξ E = 0 := by
    refine hT.2 _ (fun l hl => ?_) fun i hi => ?_
    · obtain ⟨a, -, rfl⟩ := Finset.mem_map.mp hl
      simp [index_splitting_on_range, u]
    · have hi' : i ∉ Set.range e := fun ⟨a, ha⟩ =>
          hi (Finset.mem_map.mpr ⟨a, Finset.mem_univ _, ha⟩)
      have := height_bound_bilinear (.inl ⟨i, hi'⟩)
      rw [pderiv_rho_inl_identity e y ξ E ρ hy] at this
      exact this
  apply hw0
  funext k
  obtain ⟨q, rfl⟩ := E.symm.surjective k
  rcases q with l | t | i
  · have := congrFun boolean_component_weight l
    simpa [index_splitting_off_range, u] using this
  · have := height_bound_bilinear (.inr (.inl t))
    rw [pderiv_rho_inr_inl_identity] at this
    simpa [u] using this
  · have := height_bound_bilinear (.inr (.inr i))
    rw [pderiv_rho_inr_inr_identity e y ξ E ρ hy, boolean_component_weight] at this
    simpa [edge_point, u] using this

def dual_component_map (v : Fin s → ι → ℚ) (a : Fin s) : diophantine_approximation_bounds e y ξ → ℚ
  | .inl l => v a l
  | .inr (.inl _) => 0
  | .inr (.inr i) => edge_point y (v a) (ξ i)

def derivative_assignment (v : Fin s → ι → ℚ) : Matrix (Fin s) (Fin s ⊕ Fin r) ℚ :=
  Matrix.of fun a => Sum.elim (fun b => if a = b then 1 else 0) fun k =>
      dual_component_map e y ξ v a (E k)

omit [Fintype Φ] in
theorem dual_basis_composition_id {v : Fin s → ι → ℚ} (boolean_component_weight : ∀ a b, v a (e b) = if a = b then 1 else 0)
    (a : Fin s) :
    derivative_assignment e y ξ E v a ∘ single_entry_row e y ξ E = v a := by
  funext l
  by_cases h : l ∈ Set.range e
  · obtain ⟨b, rfl⟩ := h
    simp [derivative_assignment, index_splitting_on_range, boolean_component_weight]
  · have h' : single_entry_row e y ξ E l = .inr (E.symm (.inl ⟨l, h⟩)) := index_splitting_off_range e y ξ E ⟨l, h⟩
    simp [derivative_assignment, h', dual_component_map]

omit [Fintype Φ] in
theorem linear_independence_of_constructed_vectors (hy : ∀ a, y (e a) ≠ 0) {v : Fin s → ι → ℚ}
    (boolean_component_weight : ∀ a b, v a (e b) = if a = b then 1 else 0)
    (h_weight_cond : ∀ a (l : twisted_all_steps_in_complement e), edge_point y (v a) (ρ l) = 0) :
    witt_vector_height_assembly.hensel_lift_transcendence.busemann_retraction_structure
        (fun k => rho_map e y ξ E ρ (E k)) (lift_to_away_den e y ξ E) (derivative_assignment e y ξ E v) := by
  refine ⟨fun a b => by simp [derivative_assignment], fun a k => ?_⟩
  have key : ∀ q, ∑ m, derivative_assignment e y ξ E v a m * aeval (lift_to_away_den e y ξ E)
      (pderiv m (rho_map e y ξ E ρ q)) = 0 := by
    rintro (l | t | i)
    · rw [pderiv_rho_inl_identity e y ξ E ρ hy, dual_basis_composition_id e y ξ E boolean_component_weight]
      exact h_weight_cond a l
    · rw [pderiv_rho_inr_inl_identity]
      simp [derivative_assignment, dual_component_map]
    · rw [pderiv_rho_inr_inr_identity e y ξ E ρ hy, dual_basis_composition_id e y ξ E boolean_component_weight]
      simp [derivative_assignment, dual_component_map]
  simpa [mul_comm] using key (E k)

omit [Fintype ι] [Fintype Φ] in
theorem integrality_of_substituted_element {N : ℕ} (hN : 2 ≤ N) (l : ι) : number_field_height_closure.size_constraints N 1 (subst e y ξ E l) := by
  obtain ⟨h1, h2⟩ := linear_poly_degree_bound_chain_rule_dual_basis_construction (single_entry_row e y ξ E l) (-shift y l)
  refine ⟨h1, h2.trans ?_⟩
  have := shift_natAbs_bound y l
  rw [Int.natAbs_neg, pow_one]
  omega

omit [Fintype ι] [Fintype Φ] in
theorem integrality_bound_for_polynomial_combination {N b c : ℕ} (hN : 2 ≤ N) (hρ : ∀ i, number_field_height_closure.size_constraints N b (ρ i))
    (hξ : ∀ i, main_estimates_and_descent c (ξ i))
    (q : diophantine_approximation_bounds e y ξ) : number_field_height_closure.size_constraints N (2 * (b + c) + 2) (rho_map e y ξ E ρ q) := by
  rcases q with l | t | i
  · have h := (number_field_height_closure.polynomial_height_closure_props_instance ι N b 1 (ρ l) (ρ l) hN).2.2.2.2.2 _ (subst e y ξ E) (hρ l)
        (integrality_of_substituted_element e y ξ E hN)
    exact (number_field_height_closure.polynomial_height_closure_props_instance _ N _ (2 * (b + c) + 2) _ 0 hN).1 h (by omega)
  · simp only [rho_map]
    obtain ⟨h1, h2⟩ := linear_poly_degree_bound_chain_rule_dual_basis_construction (Sum.inr (E.symm (.inr (.inl t))) : Fin s ⊕ Fin r) (-2)
    refine ⟨h1.trans (by omega), h2.trans ?_⟩
    calc 1 + (-2 : ℤ).natAbs ≤ 2 ^ 2 := by norm_num
      _ ≤ N ^ 2 := Nat.pow_le_pow_left hN 2
      _ ≤ N ^ (2 * (b + c) + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  · have hs := (number_field_height_closure.polynomial_height_closure_props_instance ι N c 1 (ξ i) (ξ i) hN).2.2.2.2.2 _ (subst e y ξ E)
        (implies_factorial_inequality_bounds hN (hξ i))
      (integrality_of_substituted_element e y ξ E hN)
    have hn := (number_field_height_closure.polynomial_height_closure_props_instance _ N 0 (c + c * 1) (aeval (subst e y ξ E) (ξ i)) 0 hN).2.1 hs
    have hsum := (number_field_height_closure.polynomial_height_closure_props_instance _ N 1 (c + c * 1) (X (.inr (E.symm (.inr (.inr i)))))
      (-aeval (subst e y ξ E) (ξ i)) hN).2.2.1 (base_case_single_variable hN _) hn
    simp only [rho_map]
    rw [sub_eq_add_neg]
    exact (number_field_height_closure.polynomial_height_closure_props_instance _ N _ (2 * (b + c) + 2) _ 0 hN).1 hsum (by omega)

omit [Fintype Φ] in
theorem aeval_vanishes_on_constructed_polynomial (hy : ∀ a, y (e a) ≠ 0) (hT : jacobian_nondegeneracy_algebraic_independence_bounding (Finset.univ.map e) ρ y)
    (q : diophantine_approximation_bounds e y ξ) :
    aeval (lift_to_away_den e y ξ E) (rho_map e y ξ E ρ q) = 0 := by
  rcases q with l | t | i
  · simp only [rho_map]
    rw [subst_aeval_composition e y ξ E hy]
    refine hT.1 l fun hl => l.2 ?_
    obtain ⟨a, -, ha⟩ := Finset.mem_map.mp hl
    exact ⟨a, ha⟩
  · norm_num [rho_map, lift_to_away_den, tensor_table_evaluate]
  · simp only [rho_map]
    rw [map_sub, subst_aeval_composition e y ξ E hy]
    simp [lift_to_away_den, tensor_table_evaluate]

omit [Fintype ι] [Fintype Φ] in
theorem nonvanishing_of_combined_element (hy : ∀ a, y (e a) ≠ 0) (k : Fin s ⊕ Fin r) : lift_to_away_den e y ξ E k ≠ 0 := by
  rcases k with a | k
  · exact hy a
  · obtain ⟨q, rfl⟩ := E.symm.surjective k
    rcases q with l | t | i
    · simpa [lift_to_away_den, tensor_table_evaluate] using shift_nonvanishing y l
    · norm_num [lift_to_away_den, tensor_table_evaluate]
    · simpa [lift_to_away_den, tensor_table_evaluate] using i.2

omit [Fintype ι] [Fintype Φ] in
theorem constructed_element_is_aeval_with_bound {c : ℕ} (hξ : ∀ i, main_estimates_and_descent c (ξ i)) (k : Fin s ⊕ Fin r) :
    ∃ P : MvPolynomial ι ℤ, main_estimates_and_descent (c + 2) P ∧ lift_to_away_den e y ξ E k = aeval y P := by
  rcases k with a | k
  · exact ⟨X (e a), (number_field_height_closure.polynomial_height_closure_props_instance ι 2 1 (c + 2) (X (e a)) 0 le_rfl).1 (base_case_single_variable le_rfl _)
        (by omega),
      by simp [lift_to_away_den]⟩
  · obtain ⟨q, rfl⟩ := E.symm.surjective k
    rcases q with l | t | i
    · refine ⟨X (l : ι) + C (shift y l), ?_, ?_⟩
      swap
      · simp only [map_add, aeval_X, aeval_C]
        simp [lift_to_away_den, tensor_table_evaluate]
      obtain ⟨h1, h2⟩ := linear_poly_degree_bound_chain_rule_dual_basis_construction (l : ι) (shift y l)
      have := shift_natAbs_bound y l
      refine ⟨h1.trans (by omega), h2.trans ?_⟩
      calc 1 + (shift y l).natAbs ≤ 2 ^ 1 := by omega
        _ ≤ 2 ^ (c + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    · refine ⟨C 2, ⟨by rw [totalDegree_C]; omega, ?_⟩, by simp [lift_to_away_den, tensor_table_evaluate]⟩
      show mv_polynomial_l1_norm_polynomial_l1_norm_height (C 2 : MvPolynomial ι ℤ) ≤ 2 ^ (c + 2)
      rw [C_apply, coeff_nat_abs_monomial]
      calc (2 : ℤ).natAbs = 2 ^ 1 := rfl
        _ ≤ 2 ^ (c + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    · exact ⟨ξ i, (number_field_height_closure.polynomial_height_closure_props_instance ι 2 c (c + 2) (ξ i) 0 le_rfl).1 (hξ i)
          (by omega), by simp [lift_to_away_den, tensor_table_evaluate]⟩

end System

end multivariate_polynomial_homogeneous.minimal_poly_height_bounds.tower_data_probabilistic_independence_bounds.extension_with_linear_independence

namespace multivariate_polynomial_homogeneous.minimal_poly_height_bounds.tower_data_probabilistic_independence_bounds
open bounded_height_framework bounded_height_framework.V bounded_height_framework.V.padic_derivative_nondegeneracy minimal_poly_height_bounds.tower_data_probabilistic_independence_bounds.extension_with_linear_independence

theorem main_result_13 : extension_with_linear_independence := by
  intro N b c s ι Φ _ _ e ρ y ξ hN hρ hT hξ hy
  obtain ⟨v, h_valuation_bound_8, h_weight_cond⟩ := dual_basis_exists_chain_rule_dual_basis_construction e y hT
  let E := (Fintype.equivFin (diophantine_approximation_bounds e y ξ)).symm
  refine ⟨v, Fintype.card (diophantine_approximation_bounds e y ξ), fun k => rho_map e y ξ E ρ (E k), lift_to_away_den e y ξ E,
    derivative_assignment e y ξ E v, fun i => .inr (E.symm (.inr (.inr i))), dual_family_linear_independent e h_valuation_bound_8,
    Fintype.card_pos_iff.mpr ⟨.inr (.inl ())⟩, ?_,
    fun k => ⟨integrality_bound_for_polynomial_combination e y ξ E ρ hN hρ hξ (E k), aeval_vanishes_on_constructed_polynomial e y ξ E ρ hy hT (E k)⟩,
    aeval_rho_map_nonzero e y ξ E ρ hy hT, nonvanishing_of_combined_element e y ξ E hy, linear_independence_of_constructed_vectors e y ξ E ρ hy h_valuation_bound_8 h_weight_cond,
    fun a => rfl, fun i => ⟨by simp [lift_to_away_den, tensor_table_evaluate], fun a => by simp [derivative_assignment, dual_component_map]⟩,
    constructed_element_is_aeval_with_bound e y ξ E hξ⟩
  have h1 := card_decomposition e
  have h2 : Fintype.card (consistency_structure y ξ) ≤ Fintype.card Φ := Fintype.card_subtype_le _
  simp only [diophantine_approximation_bounds, Fintype.card_sum, Fintype.card_unit]
  omega

end multivariate_polynomial_homogeneous.minimal_poly_height_bounds.tower_data_probabilistic_independence_bounds

end
