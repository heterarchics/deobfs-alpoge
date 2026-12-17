import Proofs.ball_containment_height
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace hilbert_function_degree_bounds.B.automorphic_torus_weight
open MvPolynomial IntermediateField Module reduction_valuation_roth E291425 height_chain_conjectures canonical_height_and_annihilator_conjectures.growth_param_conditions bounded_height_framework_2.V.primcodable_structure Height NumberField Sum bounded_height_framework_2 bounded_height_framework_2.V bounded_height_framework_2.algebraic_number_theory_minkowski bounded_height_framework_2.algebraic_number_theory_minkowski.approximation_teichmuller
open Fintype (card)
noncomputable section

variable {σ α β ι K F : Type} [Field K] [Field F]
abbrev lie_adjoint_and_bilinear_forms (σ : Type) := MvPolynomial σ ℤ × MvPolynomial σ ℤ
def q_separates_w_and (x : σ → K) (p : lie_adjoint_and_bilinear_forms σ) : K := aeval x p.1 * (aeval x p.2)⁻¹
def safe_pair_index (x : σ → K) (l : σ) (p : lie_adjoint_and_bilinear_forms σ) : K := aeval x (pderiv l p.1) * (aeval x p.1)⁻¹ - aeval x (pderiv l p.2) * (aeval x p.2)⁻¹
def lam (x : σ ⊕ ι → K) (I : σ → lie_adjoint_and_bilinear_forms (σ ⊕ ι)) : Matrix σ σ K := .of fun s t => safe_pair_index x (inl s) (I t)
def dual_basis_structure_galois_valuation_descent (l : σ) (p : lie_adjoint_and_bilinear_forms σ) : Prop := pderiv l p.1 = 0 ∧ pderiv l p.2 = 0
theorem dual_basis_structure_galois_valuation_descent.safe_pair_index {l : σ} {p} (h : dual_basis_structure_galois_valuation_descent l p) (x : σ → K) : safe_pair_index x l p = 0 := by simp [automorphic_torus_weight.safe_pair_index, h.1, h.2]
theorem sqrt_2 (e : α → σ) (P : MvPolynomial α ℤ) {l} (h : ∀ o, e o ≠ l) : pderiv l (rename e P) = 0 := by
  classical exact pderiv_eq_zero_of_notMem_vars fun m => let ⟨o, _, k⟩ := mem_vars_rename _ _ m; h o k
theorem lift_to_extended_index (O : ValuationSubring K) (x : σ → K) (l : σ) (h0 : x l ≠ 0) (h1 : 1 + x l ≠ 0) : ∃ p : lie_adjoint_and_bilinear_forms σ, (bounded_height_number_field_conditions 2 p.1 ∧ bounded_height_number_field_conditions 2 p.2) ∧
    (aeval x p.1 ≠ 0 ∧ aeval x p.2 ≠ 0) ∧ (∀ l', l ≠ l' → dual_basis_structure_galois_valuation_descent l' p) ∧ O.valuation (q_separates_w_and x p) = 1 ∧ 1 ≤ O.valuation (safe_pair_index x l p) * value_group_of_family O ![1, x l] ^ 2 := by
  obtain ⟨k, a, b⟩ := valuation_trichotomy_valuation_and_integral_element_tools O h0 (m := value_group_of_family O ![1, x l]) ((map_one O.valuation).ge.trans
    (Finset.le_sup (f := fun o => O.valuation (![1, x l] o)) (Finset.mem_univ 0))) (Finset.le_sup (f := fun o => O.valuation (![1, x l] o)) (Finset.mem_univ 1))
  have c := monotone_in_degree_log_derivative_valuation_pairs_2 (height_of_variable_algebraic_adjoin_dependence l) one_le_two
  have d := add_log_derivative_valuation_pairs_2 box_power (height_of_variable_algebraic_adjoin_dependence l)
  have e : 1 + (x l)⁻¹ = (1 + x l) * (x l)⁻¹ := by field_simp; ring
  fin_cases k
  · exact ⟨(X l, 1), ⟨c, box_power⟩, by simpa using h0, fun _ n => ⟨pderiv_X_of_ne n, by simp⟩, by simpa [q_separates_w_and] using a, by simpa [safe_pair_index] using b⟩
  · exact ⟨(1 + X l, 1), ⟨d, box_power⟩, by simpa using h1, fun _ n => ⟨by simp [pderiv_X_of_ne n], by simp⟩, by simpa [q_separates_w_and] using a, by simpa [safe_pair_index] using b⟩
  refine ⟨(1 + X l, X l), ⟨d, c⟩, by simpa using ⟨h1, h0⟩, fun _ n => ⟨by simp [pderiv_X_of_ne n], pderiv_X_of_ne n⟩,
    (congrArg _ (by simp [q_separates_w_and, e])).trans a, b.trans_eq (congrArg (O.valuation · * _) ?_)⟩
  simp only [safe_pair_index, map_add, map_one, aeval_X, Derivation.map_one_eq_zero, pderiv_X_self, zero_add]
  show -(x l)⁻¹ ^ 2 / (1 + (x l)⁻¹) = _
  rw [e]; field_simp; ring
theorem log_derivatives {R : Type} [CommRing R] [Algebra R K] [Fintype σ] [DecidableEq σ] (D : Derivation R K K) {x : σ → K} {l : σ}
    (h : ∀ l', D (x l') = if l = l' then 1 else 0) {p : lie_adjoint_and_bilinear_forms σ} (a : aeval x p.1 ≠ 0) (b : aeval x p.2 ≠ 0) : D (q_separates_w_and x p) / q_separates_w_and x p = safe_pair_index x l p := by
  have c : ∀ P : MvPolynomial σ ℤ, D (aeval x P) = aeval x (pderiv l P) := fun P => by simp [transcendence_prop_statement.parametrized_family_existence, h]
  rw [q_separates_w_and, safe_pair_index, D.leibniz, D.leibniz_inv, c, c, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp; ring
variable [Fintype α] [Fintype β] [Fintype ι] [DecidableEq α] [DecidableEq β] [DecidableEq ι]
theorem triangular_map (A : Matrix (α ⊕ β) (α ⊕ β) K) (P : Matrix α α K) (Q : Matrix β β K) (h : ∀ q t, A (inr q) (inl t) = 0)
    (h₁ : ∀ s t, A (inl s) (inl t) = P s t) (h₂ : ∀ s t, A (inr s) (inr t) = Q s t) : A.det = P.det * Q.det := by
  rw [← Matrix.fromBlocks_toBlocks A, show A.toBlocks₂₁ = 0 from Matrix.ext h, Matrix.det_fromBlocks_zero₂₁,
    show A.toBlocks₁₁ = P from Matrix.ext h₁, show A.toBlocks₂₂ = Q from Matrix.ext h₂]
variable [NumberField F]
theorem geometric_bound_sequence (B : ℕ) : auxiliary_bound_gaussian_theta_transformations B F ≤ (B * B.factorial * 3 : ℕ) * (finrank ℚ F + log_discriminant_height_chain_conjectures F) := by
  have d1 : (1 : ℝ) ≤ finrank ℚ F := Nat.one_le_cast.2 finrank_pos
  have f1 : (1 : ℝ) ≤ B.factorial := Nat.one_le_cast.2 B.factorial_pos
  have integral_operator_analytic : 0 ≤ log_discriminant_height_chain_conjectures F := Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))
  have h1 := Real.pow_div_factorial_le_exp _ (add_nonneg zero_le_one (Real.log_nonneg d1)) B
  rw [Real.exp_add, Real.exp_log (by linarith), div_le_iff₀ (by linarith)] at h1
  have h2 : normalized_log_discriminant_algebraic_number_theory_minkowski F ≤ log_discriminant_height_chain_conjectures F := div_le_self integral_operator_analytic d1
  have h3 := mul_le_mul_of_nonneg_right (Real.exp_one_lt_d9.trans (by norm_num : (_ : ℝ) < 3)).le (mul_nonneg (zero_le_one.trans d1) (zero_le_one.trans f1))
  rw [auxiliary_bound_gaussian_theta_transformations, Nat.cast_mul, Nat.cast_mul, mul_assoc, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  push_cast; nlinarith
theorem spec {E : ℕ → ℕ} (neg_j_times_tau : additive_point_functor.polynomial_height_and_nat_abs_sum E) {G : ℕ} (x : (α ⊕ β) ⊕ ι → F) {κ B : Type} [Fintype κ] (p : κ → lie_adjoint_and_bilinear_forms ((α ⊕ β) ⊕ ι))
    (c : card ((α ⊕ β) ⊕ ι) + card κ ≤ G) (r : ∀ i, ∃ ρ : MvPolynomial (Option α) ℤ, bounded_height_number_field_conditions G ρ ∧
      aeval (fun o : Option α => o.elim (x (inr i)) fun t => x (inl (inl t))) ρ = 0 ∧
      aeval (fun o : Option α => o.elim (x (inr i)) fun t => x (inl (inl t))) (pderiv none ρ) ≠ 0)
    (b : ∀ k, bounded_height_number_field_conditions G (p k).1 ∧ bounded_height_number_field_conditions G (p k).2) (z : ∀ k, aeval x (p k).1 ≠ 0 ∧ aeval x (p k).2 ≠ 0) (ne : ¬ has_small_degree_annihilator (E G) (x ∘ inl))
    (I : B → α ⊕ β → κ) (st : ∀ γ t l, inl (inl t) ≠ l → dual_basis_structure_galois_valuation_descent l (p (I γ (inl t)))) (nz : ∀ γ, (lam x (p ∘ I γ)).det ≠ 0) (a a') :
    height_correction_sum (fun v => Real.log (hermitian_norm v)) (fun γ => (lam x (p ∘ I γ)).det) (fun γ s => q_separates_w_and x (p (I γ s))) a a' ≤
      (1 / (G + 1) : ℝ) * ∑ l, logHeight₁ (x l) + finrank ℚ F * auxiliary_bound_gaussian_theta_transformations (E G) F := by
  choose Q q0 field_extension_valuation_closure existence_of_t_and_pi using r
  let e : ι → Option α → (α ⊕ β) ⊕ ι := fun i o => o.elim (inr i) (inl ∘ inl)
  have i_e_anticommutation : ∀ i, Function.Injective (e i) := by
    rintro i (_ | a) (_ | b) h
    exacts [rfl, absurd h inr_ne_inl, absurd h inl_ne_inr, congrArg some (inl_injective (inl_injective h))]
  have e_anticommutation : ∀ i, x ∘ e i = fun o => o.elim (x (inr i)) fun t => x (inl (inl t)) := fun k => _root_.funext fun o => by cases o <;> rfl
  obtain ⟨ρ, poly_f, r1, r2, real_inequality_convexity, zmod4_eval_ring_hom⟩ : ∃ ρ : ι → MvPolynomial ((α ⊕ β) ⊕ ι) ℤ, (∀ i, bounded_height_number_field_conditions G (ρ i)) ∧ (∀ i, aeval x (ρ i) = 0) ∧
      (∀ i, aeval x (pderiv (inr i) (ρ i)) ≠ 0) ∧ (∀ i j, j ≠ i → pderiv (inr j) (ρ i) = 0) ∧ ∀ i q, pderiv (inl (inr q)) (ρ i) = 0 :=
    ⟨fun i => rename (e i) (Q i), fun i => rename_log_derivative_valuation_pairs (q0 i) _, fun i => by rw [aeval_rename, e_anticommutation, field_extension_valuation_closure], fun i => by
      rw [show pderiv (inr i) (rename (e i) (Q i)) = _ from pderiv_rename (i_e_anticommutation i) none _, aeval_rename, e_anticommutation]
      exact existence_of_t_and_pi i, fun i j h => sqrt_2 _ _ (by rintro (_ | o) <;> simp [e, h.symm]), fun i q => sqrt_2 _ _ (by rintro (_ | o) <;> simp [e])⟩
  let v : α ⊕ β → (α ⊕ β) ⊕ ι → F := fun s => Sum.elim (fun t => if s = t then 1 else 0) fun i =>
    -aeval x (pderiv (inl s) (ρ i)) / aeval x (pderiv (inr i) (ρ i))
  let v' : α ⊕ β → κ → F := fun s k => (aeval x (p k).2)⁻¹ * ∑ l, v s l * (aeval x (pderiv l (p k).1) - aeval x (pderiv l (p k).2) * q_separates_w_and x (p k))
  have en : ∀ s k, (∀ j, v s (inr j) = 0 ∨ dual_basis_structure_galois_valuation_descent (inr j) (p k)) → v' s k / q_separates_w_and x (p k) = safe_pair_index x (inl s) (p k) := fun s k h => by
    have := (z k).1; have := (z k).2
    simp only [v']
    rw [Fintype.sum_sum_type, Finset.sum_eq_zero (s := .univ (α := ι)) fun j _ => (h j).elim (fun e => by rw [e, zero_mul]) fun e => by simp [e.1, e.2]]
    simp only [v, elim_inl, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true, q_separates_w_and, safe_pair_index]
    field_simp; ring
  have e1 := fun γ s t => en s (I γ (inl t)) fun j => .inr (st γ t _ inl_ne_inr)
  have left_kernel_of_one_minus_eps : ∀ γ, cauchy_determinant (fun k => q_separates_w_and x (p k)) v' (I γ) = (lam x (p ∘ I γ)).det := fun γ => by
    have := fun q t => (st γ t (inl (inr q)) (by simp)).safe_pair_index x
    rw [triangular_map (lam x (p ∘ I γ)) (.of fun s t => safe_pair_index x (inl (inl s)) (p (I γ (inl t)))) (.of fun s t => safe_pair_index x (inl (inr s)) (p (I γ (inr t)))) this
      (fun _ _ => rfl) fun _ _ => rfl]
    exact triangular_map _ _ _ (fun q t => (e1 γ (inr q) t).trans (this q t)) (fun s t => e1 γ (inl s) t) fun q q' =>
      en (inr q) (I γ (inr q')) fun j => .inl (by simp [v, zmod4_eval_ring_hom])
  rw [← _root_.funext left_kernel_of_one_minus_eps]
  exact (neg_j_times_tau G _ ι κ ρ _ _ c (fun i => monotone_in_degree_log_derivative_valuation_pairs_2 (poly_f i) (Nat.lt_two_pow_self.le.trans Nat.lt_two_pow_self.le)) b F x v _ v' ⟨r1, by
      rw [show (Matrix.of fun i j => aeval x (pderiv (inr j) (ρ i))) = .diagonal fun i => aeval x (pderiv (inr i) (ρ i)) from
        Matrix.ext fun i j => by by_cases h : i = j <;> simp [h, real_inequality_convexity i j, Ne.symm], Matrix.det_diagonal]
      exact Finset.prod_ne_zero_iff.2 fun i _ => r2 i, fun _ _ => rfl, fun s i => by
      rw [Fintype.sum_sum_type, Finset.sum_eq_single_of_mem i (Finset.mem_univ i) fun j _ h => by rw [real_inequality_convexity i j h, map_zero, mul_zero]]
      simp [v, div_mul_cancel₀ _ (r2 i)]⟩ (fun k => ⟨(z k).2, (mul_comm _ _).trans (inv_mul_cancel_right₀ (z k).2 _)⟩)
    fun s k => mul_inv_cancel_left₀ (z k).2 _).resolve_left ne (fun w => I (a w)) (fun w => I (a' w)) (fun _ => left_kernel_of_one_minus_eps _ ▸ nz _) fun _ => left_kernel_of_one_minus_eps _ ▸ nz _

theorem b_prime_decomposition (g : ℕ) : ∃ E : ℕ → ℕ, E (T 12 g) ≤ T 30 g ∧ additive_point_functor.polynomial_height_and_nat_abs_sum E := by
  refine ⟨_, ?_, scaled_difference⟩
  refine T_inequality_via_sum_indices 14 12 ?_
  generalize T 12 g = R
  have a : Le 6 R (((R + 1) ^ 3 + 1) ^ 5) := ((((Le.le_of_le_R (j := 0) le_rfl).add Le.le_of_le_default).pow Le.le_of_le_default).add Le.le_of_le_default).pow Le.le_of_le_default
  have b : Le 6 R (10 ^ 15) := Le.pow (j := 4) Le.le_of_le_default Le.le_of_le_default
  have c := b.mul a
  generalize 10 ^ 15 * ((R + 1) ^ 3 + 1) ^ 5 = Z at c ⊢
  exact (Le.pow Le.le_of_le_default (Le.pow Le.le_of_le_default (Le.pow Le.le_of_le_default c))).add Le.le_of_le_default
attribute [local irreducible] T in
set_option maxHeartbeats 800000 in
theorem pow (small_norm_equiv : single_element_polynomial_approximation_polynomial_vanishing_height_bounds) (cd : bounded_degree_polynomial_cardinality) (prod_type_decidable : valuation_approximation_monotonicity) (ms : conjecture_torsion_bound) : steinberg_definition := by
  intro F ι _ _ _ n ν k g r c S y M κ H prime_ideal_axiom_properties_hold m_theorem term_neg_x H0 hypothesis_3 ne hH D U hD hU g₀ a f h h' g_at_base q0 ta fin_measurable loc
  classical
  obtain ⟨-, t2, bound_on_bind_one_pow_height_bound_parameters, symplectic_action_implies_matrix_en⟩ := prod_type_decidable M.L F _ (Sum.elim M.ξ M.η) M.z
  let e : (S ⊕ Fin n × Fin ν) ⊕ ι → ι ⊕ Fin n × Fin ν := Sum.elim (Sum.map (↑) id) inl
  have cs : card ((S ⊕ Fin n × Fin ν) ⊕ ι) ≤ g := by have := M.fg_implies_finite_span.2.1; simp only [Fintype.card_sum] at this ⊢; omega
  have cS : card (S ⊕ Fin n × Fin ν) ≤ g := le_trans (by rw [Fintype.card_sum (β := ι)]; omega) cs
  have g2 : g + 2 + g ≤ T 1 g := le_trans (by nlinarith) (lower_bound_on_T g)
  have main_hypotheses_implication_lie_lattice_entry_bounds : g + 2 + (g + 2) ≤ T 7 g := T_inequality_via_sum_indices 1 1 ((Le.le_of_le_R (by omega)).add (Le.le_of_le_R (by omega)))
  have mem : ∀ {x}, bounded_rational_expression (T 7 g) (Sum.elim M.ξ M.η) x → x ∈ M.z.A := fun h => M.dependent_element_in_valuation_ring _ (monotone_in_degree_log_derivative_valuation_pairs_3 h (shifted_iterate_monotone (by omega) le_rfl))
  have period_matrix_col0 : ∀ l, bounded_rational_expression 1 (Sum.elim M.ξ M.η) (Sum.elim M.ξ M.η l) := fun l => by simpa using aeval_rename_2 (height_of_variable_algebraic_adjoin_dependence l) id
  have swap_flag : ∀ l, multiplicative_submultiplicative M.z (Sum.elim M.ξ M.η l) (Sum.elim c y l) := fun l => by
    have := card_product_bound_T (mem (monotone_in_degree_log_derivative_valuation_pairs_3 (period_matrix_col0 l) (by omega)))
    rcases l with i | q
    exacts [this.imp fun _ h => ⟨h.1, h.2.trans (M.val.1 i)⟩, this.imp fun _ h => ⟨h.1, h.2.trans (M.val.2 q)⟩]
  obtain ⟨X, hX⟩ : ∃ X, X = Sum.elim M.ξ M.η ∘ e := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x, x = Sum.elim c y ∘ e := ⟨_, rfl⟩
  have approximation_step_ten := multiplicative_submultiplicative.ev (ξ := X) (t := x) (z := M.z) fun l => by rw [hX, hx]; exact swap_flag (e l)
  have torsion_bound_explicit : ∀ t, X (inl (inl t)) = M.ξ t := fun _ => congrFun hX _
  have variable_polynomials_well_defined : ∀ {G P}, bounded_height_number_field_conditions G P → bounded_rational_expression G (Sum.elim M.ξ M.η) (aeval X P) := fun b => by rw [hX]; exact aeval_rename_2 b e
  obtain ⟨_, int_to_rat_coe⟩ := encard_le_implies_fintype_card_le (S := {p : lie_adjoint_and_bilinear_forms ((S ⊕ Fin n × Fin ν) ⊕ ι) | (bounded_height_number_field_conditions (g + 2) p.1 ∧ bounded_height_number_field_conditions (g + 2) p.2) ∧ aeval X p.1 ≠ 0 ∧ aeval X p.2 ≠ 0})
    ((Set.encard_le_encard fun p h => h.1).trans (rule_pair_list cd))
  generalize hQ : {p : lie_adjoint_and_bilinear_forms ((S ⊕ Fin n × Fin ν) ⊕ ι) | (bounded_height_number_field_conditions (g + 2) p.1 ∧ bounded_height_number_field_conditions (g + 2) p.2) ∧ aeval X p.1 ≠ 0 ∧ aeval X p.2 ≠ 0} = Q at *
  have mQ := fun p : Q => hQ.ge p.2
  have term_inv := fun {P} (b : bounded_height_number_field_conditions (g + 2) P) n => (approximation_step_ten P).inv_2 n (mem (computable_inv_computable_function_closure_2 (monotone_in_degree_log_derivative_valuation_pairs_3 (variable_polynomials_well_defined b) (by omega))))
  let B := {I : S ⊕ Fin n × Fin ν → Q // (∀ t l, inl (inl t) ≠ l → dual_basis_structure_galois_valuation_descent l (I (inl t)).1) ∧ (lam X ((↑) ∘ I)).det ≠ 0}
  have q_form_on_scaled_imaginary_element : ∀ I : B, bounded_rational_expression (T 7 g) (Sum.elim M.ξ M.η) (lam X ((↑) ∘ I.1)).det := fun I => monotone_in_degree_log_derivative_valuation_pairs_3 (det_of_bounded_matrix_is_bounded (g := 13 * (g + 1)) fun s t => by
      obtain ⟨⟨p, q⟩, -⟩ := mQ (I.1 t)
      rw [lam, Matrix.of_apply, safe_pair_index, sub_eq_add_neg]
      exact monotone_in_degree_log_derivative_valuation_pairs_3 (computable_add_computable_function_closure_2_3 (computable_mul_computable_function_closure_2_3 (variable_polynomials_well_defined (pderiv_log_derivative_valuation_pairs p _)) (computable_inv_computable_function_closure_2 (variable_polynomials_well_defined p))) (neg_log_derivative_valuation_pairs (computable_mul_computable_function_closure_2_3 (variable_polynomials_well_defined (pderiv_log_derivative_valuation_pairs q _)) (computable_inv_computable_function_closure_2 (variable_polynomials_well_defined q))))) (by omega))
    (T_inequality_via_sum_indices 5 0 ((Le.le_of_le_R (T_lower_bound_via_x 0 cS)).le_factorial.mul ((((Le.le_of_le_R (T_lower_bound_via_x 0 cS)).mul (Le.mul Le.le_of_le_default ((Le.le_of_le_R (j := 0) (shifted_iterate_le_self 0 g)).add Le.le_of_le_default))).add Le.le_of_le_default))))
  have sj : ∀ I : B, multiplicative_submultiplicative M.z (lam X ((↑) ∘ I.1)).det (lam x ((↑) ∘ I.1)).det := fun I => multiplicative_submultiplicative.det fun s t =>
    ((approximation_step_ten _).mul (term_inv (mQ _).1.1 (mQ _).2.1).2).sub_2 ((approximation_step_ten _).mul (term_inv (mQ _).1.2 (mQ _).2.2).2)
  have nat_index_eq : T 8 (g + 2 + card ((S ⊕ Fin n × Fin ν) ⊕ ι)) ≤ T 10 g := tower_monotonicity_hilbert_irreducibility_nullstellensatz (le_trans (by omega) g2)
  obtain ⟨E, hE, neg_j_times_tau⟩ := b_prime_decomposition g
  have fs := spec neg_j_times_tau (G := T 12 g) x ((↑) : Q → _) (T_inequality_via_sum_indices 2 10 ((Le.le_of_le_R (T_lower_bound_via_x 10 cs)).add (((Le.le_of_le_R nat_index_eq).mul (Le.le_of_le_R nat_index_eq)).Le_antitone int_to_rat_coe)))
    (fun i => (small_norm_equiv F S (fun t => c t) (c i) k (fun ⟨P, p0, p1, p2⟩ => ne ⟨rename inl P, (map_ne_zero_iff _ (rename_injective _ inl_injective)).2 p0,
      monotone_in_degree_log_derivative_valuation_pairs_2 (rename_log_derivative_valuation_pairs p1 _) (T_lower_bound_via_x 30 prime_ideal_axiom_properties_hold), by rwa [aeval_rename]⟩) ((M.alg i).imp fun P p => ⟨p.1, p.2.1, multiplicative_submultiplicative.zero_2 (z := M.z) (by
        rw [← p.2.2]; refine multiplicative_submultiplicative.ev ?_ P; rintro (_ | t); exacts [swap_flag (inl i), swap_flag (inl t)])⟩)).imp fun _ h => ⟨monotone_in_degree_log_derivative_valuation_pairs_2 h.1 (T_inequality_via_sum_indices 3 0
          ((Le.pow Le.le_of_le_default (Le.le_of_le_R (T_lower_bound_via_x 0 prime_ideal_axiom_properties_hold))).mul (Le.le_of_le_R (T_lower_bound_via_x 0 prime_ideal_axiom_properties_hold)))), by rw [hx]; exact h.2⟩)
    (fun p => ⟨monotone_in_degree_log_derivative_valuation_pairs_2 (mQ p).1.1 (T_monotone_in_both_args (le_trans (by omega) g2)), monotone_in_degree_log_derivative_valuation_pairs_2 (mQ p).1.2 (T_monotone_in_both_args (le_trans (by omega) g2))⟩)
    (fun p => ⟨(term_inv (mQ p).1.1 (mQ p).2.1).1, (term_inv (mQ p).1.2 (mQ p).2.2).1⟩) (fun ⟨P, p0, p1, p2⟩ => ne ⟨P, p0, monotone_in_degree_log_derivative_valuation_pairs_2 p1 hE, by
      rw [← p2, hx]; exact congrArg (aeval · P) (_root_.funext (by rintro (_ | _) <;> rfl))⟩) (B := B) (↑) (fun I => I.2.1) fun I => ((sj I).inv_2 I.2.2 (mem (computable_inv_computable_function_closure_2 (q_form_on_scaled_imaginary_element I)))).1
  choose h₁ f1 f2 using fin_measurable
  obtain ⟨ι₁, _, a', a1, a2, a3, a_le_t_minus_invR_times_J_with_Q⟩ := bound_on_bind_one_pow_height_bound_parameters _ _ _ n ta
  obtain ⟨ι₂, _, b', box_power, -, card_le_two_pow_threshold, complex_expression_le_bound⟩ := t2 _ _ _ _ _ _ (symplectic_action_implies_matrix_en _ _ _ _ f2) (bound_on_bind_one_pow_height_bound_parameters _ _ _ (2 * r) (symplectic_action_implies_matrix_en S 1 (fun t O => value_group_of_family O ![1, M.ξ t]) (fun t => log_house ![1, c t]) fun t => by
    have v : (fun i => M.z.val (![1, M.ξ t] i)) = ![1, c t] := _root_.funext (Fin.forall_fin_two.2 ⟨multiplicative_submultiplicative.val ⟨1, rfl, map_one _⟩, M.val.1 t⟩)
    exact ⟨_, inferInstance, ![1, M.ξ t], Fin.forall_fin_two.2 ⟨⟨field_extension_valuation_closure, one_mem _⟩, period_matrix_col0 (inl t), mem (monotone_in_degree_log_derivative_valuation_pairs_3 (period_matrix_col0 (inl t)) (by omega))⟩,
      v.trans_ne fun z => one_ne_zero (congrFun z 0), fun _ => rfl, congrArg log_house v⟩))
  have h_cont_diff_2 : card S ≤ card ι := (Fintype.card_coe S).trans_le S.card_le_univ
  have main_hypotheses_chain_one_2 : card (Fin n) * g + 2 * r * (card S * 1) ≤ T 7 g := T_inequality_via_sum_indices 3 0 (((Le.le_of_le_R (T_lower_bound_via_x 0 ((Fintype.card_fin n).trans_le term_neg_x))).mul (Le.le_of_le_R (shifted_iterate_le_self 0 g))).add
    ((Le.mul Le.le_of_le_default (Le.le_of_le_R (j := 0) (T_lower_bound_via_x 0 m_theorem))).mul (Le.le_of_le_R (T_lower_bound_via_x 0 (by rw [Fintype.card_sum] at cS; omega)))))
  have h_cubic_analytic_bound : n * g ≤ T 7 g := le_trans (by rw [Fintype.card_fin]; omega) main_hypotheses_chain_one_2
  have d1 : (1 : ℝ) ≤ finrank ℚ F := Nat.one_le_cast.2 finrank_pos
  have m := ms M.L F _ _ ι₁ ι₂ B _ (T 7 g) r _ _ M.z a' b' (g₀ ^ n) (fun I => (lam X ((↑) ∘ I.1)).det) (fun I s => q_separates_w_and X (I.1 s))
    (finrank ℚ F * (H + auxiliary_bound_gaussian_theta_transformations (E (T 12 g)) F))
    ⟨M.fg_implies_finite_span.1, T_lower_bound_via_x 7 (M.fg_implies_finite_span.2.1.trans prime_ideal_axiom_properties_hold), fun l => (M.fg_implies_finite_span.2.2 l).imp fun _ h => ⟨h.1, monotone_in_degree_log_derivative_valuation_pairs_2 h.2.1 (T_lower_bound_via_x 7 prime_ideal_axiom_properties_hold), h.2.2⟩⟩ (T_lower_bound_via_x 7 m_theorem)
    (fun _ h => M.dependent_element_in_valuation_ring _ (monotone_in_degree_log_derivative_valuation_pairs_3 h (tower_monotonicity_hilbert_irreducibility_nullstellensatz le_rfl))) (fun z => a2 (_root_.funext fun i => (congrArg M.z.val (congrFun z i)).trans (card_product_bound_T M.z.A.zero_mem).zero_2)) (pow_ne_zero _ g_at_base) (by
      rintro _ (rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩)
      exacts [monotone_in_degree_log_derivative_valuation_pairs_3 (computable_pow_computable_function_closure_2_3 q0 n) h_cubic_analytic_bound, monotone_in_degree_log_derivative_valuation_pairs_3 (a1 i).1 h_cubic_analytic_bound, monotone_in_degree_log_derivative_valuation_pairs_3 (box_power i).1 main_hypotheses_chain_one_2])
    (fun I => ⟨I.2.2, q_form_on_scaled_imaginary_element I, fun s => ⟨mul_ne_zero (mQ _).2.1 (inv_ne_zero (mQ _).2.2), monotone_in_degree_log_derivative_valuation_pairs_3 (computable_mul_computable_function_closure_2_3 (variable_polynomials_well_defined (mQ _).1.1) (computable_inv_computable_function_closure_2 (variable_polynomials_well_defined (mQ _).1.2))) main_hypotheses_implication_lie_lattice_entry_bounds⟩⟩)
    (fun O o => ?_) fun α β => ?_
  · have integral_operator_analytic : 0 ≤ log_discriminant_height_chain_conjectures F := Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))
    have l1 : ((r * (E (T 12 g) * (E (T 12 g)).factorial * 3) + T 50 (T 7 g) : ℕ) : ℝ) ≤ (T 70 g : ℕ) := Nat.cast_le.2 (T_inequality_via_sum_indices 6 58
      (((Le.le_of_le_R (T_lower_bound_via_x 58 m_theorem)).mul ((((Le.le_of_le_R (T_monotone_in_both_args hE)).mul (Le.le_of_le_R (j := 0) (T_monotone_in_both_args hE)).le_factorial).mul Le.le_of_le_default))).add (Le.le_of_le_R (tower_monotonicity_hilbert_irreducibility_nullstellensatz le_rfl))))
    have sum_type_cardinality_bound := mul_le_mul_of_nonneg_left (geometric_bound_sequence (F := F) (E (T 12 g))) (Nat.cast_nonneg r)
    have H1_pi_plus_terms_le_exp_T := Finset.sum_le_card_nsmul .univ _ _ fun i _ => f1 i
    have cp_log_q_times_H1_pi_le_q_times := (Finset.sum_le_card_nsmul .univ (fun t : S => log_house ![1, c t]) _ fun t _ => hH (inl t)).trans
      (nsmul_le_nsmul_left H0 (h_cont_diff_2.trans (Nat.le_self_pow two_ne_zero _)))
    have counting_function_upper_bound_choice_cardinality_bounds := mul_le_mul_of_nonneg_left cp_log_q_times_H1_pi_le_q_times (Nat.cast_nonneg r)
    have height_plus_one_le_two_pow_bit := mul_le_mul_of_nonneg_right l1 (add_nonneg (zero_le_one.trans d1) integral_operator_analytic)
    have bit_length_le_threshold := le_mul_of_one_le_right (Nat.cast_nonneg (α := ℝ) (T 50 (T 7 g))) (le_add_of_le_of_nonneg d1 integral_operator_analytic)
    rw [(div_eq_iff (by linarith)).1 a_le_t_minus_invR_times_J_with_Q, (div_eq_iff (by linarith)).1 complex_expression_le_bound, mul_left_comm, mul_comm, mul_comm _ (finrank ℚ F : ℝ), ← mul_add,
      ← mul_add] at m
    replace m := le_of_mul_le_mul_left m (by linarith)
    simp only [nsmul_eq_mul, Finset.card_univ, Fintype.card_fin, Nat.cast_pow, Nat.cast_add, Nat.cast_mul r, Nat.cast_mul 2, Nat.cast_ofNat] at H1_pi_plus_terms_le_exp_T counting_function_upper_bound_choice_cardinality_bounds height_plus_one_le_two_pow_bit m
    linarith
  · choose u u1 primrec_snd_unpair witt_vector_generator_root_height_bounds_3_2 using loc O o
    choose p q p1 p2 main_composite_result_height_bounds primrec2_pair_fst using fun i b => (hU i (u i) (u1 i)).2 b
    choose w c1 c2 matrix_divisibility_implies_subspace_preservation four_element_fin_vector shifted_cl_index using fun t : S => lift_to_extended_index O X (inl (inl t)) ((torsion_bound_explicit t).trans_ne (M.fg_implies_finite_span.1.ne_zero (inl t))) fun z =>
      M.fg_implies_finite_span.1.transcendental (inl t) (show IsAlgebraic ℚ (M.ξ t) by rw [← torsion_bound_explicit, eq_neg_of_add_eq_zero_right z]; exact isAlgebraic_one.neg)
    let ε : Fin n → ι ⊕ Fin ν → (S ⊕ Fin n × Fin ν) ⊕ ι := fun i => Sum.elim inr fun b => inl (inr (i, b))
    have h_lam_eq_2 : ∀ i P, aeval X (rename (ε i) P : MvPolynomial _ ℤ) = aeval (Sum.elim M.ξ fun b => M.η (i, b)) P := fun i P => by
      rw [aeval_rename, hX]; exact congrArg (aeval · P) (_root_.funext (by rintro (_ | _) <;> rfl))
    have primrec2_const_second := fun i b => (primrec2_pair_fst i b).symm.trans_ne (mul_ne_zero (main_composite_result_height_bounds i b) (O.valuation.ne_zero_iff.1 ((primrec_snd_unpair i b).trans_ne one_ne_zero)))
    have hecke_Hv_satisfies_condition := fun i b => (mul_inv_eq_iff_eq_mul₀ (main_composite_result_height_bounds i b)).2 ((primrec2_pair_fst i b).symm.trans (mul_comm _ _))
    let I : S ⊕ Fin n × Fin ν → Q := Sum.elim (fun t => ⟨w t, hQ.le ⟨⟨monotone_in_degree_log_derivative_valuation_pairs_2 (c1 t).1 le_add_self, monotone_in_degree_log_derivative_valuation_pairs_2 (c1 t).2 le_add_self⟩, c2 t⟩⟩) fun s =>
      ⟨(rename (ε s.1) (p s.1 s.2), rename (ε s.1) (q s.1 s.2)), hQ.le ⟨⟨monotone_in_degree_log_derivative_valuation_pairs_2 (rename_log_derivative_valuation_pairs (p1 _ _) _) le_self_add, monotone_in_degree_log_derivative_valuation_pairs_2 (rename_log_derivative_valuation_pairs (p2 _ _) _) le_self_add⟩,
        (h_lam_eq_2 _ _).trans_ne (primrec2_const_second _ _), (h_lam_eq_2 _ _).trans_ne (main_composite_result_height_bounds _ _)⟩⟩
    have dt : (lam X ((↑) ∘ I)).det = (∏ t, safe_pair_index X (inl (inl t)) (w t)) * ∏ i, (normalized_jacobian_ratio (D i) (u i)).1 := by
      have e0 : ∀ i, (normalized_jacobian_ratio (D i) (u i)).1 = (Matrix.of fun b b' => (D i b (u i b') / u i b').1).det := fun i =>
        (adjoin κ (Set.range fun b => M.η (i, b))).val.toRingHom.map_det (Matrix.of fun b b' => D i b (u i b') / u i b')
      rw [← Matrix.det_diagonal (n := S), Finset.prod_congr rfl fun i _ => e0 i,
        ← Matrix.det_blockDiagonal, ← Matrix.det_submatrix_equiv_self (Equiv.prodComm (Fin n) (Fin ν))]
      refine triangular_map _ _ _ (fun q t => (matrix_divisibility_implies_subspace_preservation t (inl (inr q)) (by simp)).safe_pair_index X) (fun s t => ?_) fun ⟨i, b⟩ ⟨i', b'⟩ => ?_
      · obtain rfl | z := eq_or_ne s t
        · rw [Matrix.diagonal_apply_eq]; rfl
        rw [Matrix.diagonal_apply_ne _ z]
        exact (matrix_divisibility_implies_subspace_preservation t (inl (inl s)) fun k => z (inl_injective (inl_injective k)).symm).safe_pair_index X
      rw [Matrix.submatrix_apply, Equiv.prodComm_apply, Equiv.prodComm_apply, Prod.swap_prod_mk, Prod.swap_prod_mk]
      change safe_pair_index X (inl (inr (i, b))) (rename (ε i') (p i' b'), rename (ε i') (q i' b')) = _
      obtain rfl | z := eq_or_ne i i'
      · let W : ι ⊕ Fin ν → adjoin κ (Set.range fun b => M.η (i, b)) := Sum.elim (fun l => algebraMap κ _ ⟨_, hypothesis_3 l⟩) fun b => ⟨_, subset_adjoin _ _ ⟨b, rfl⟩⟩
        have h_finset_exists : ∀ P : MvPolynomial _ ℤ, (aeval W P).1 = aeval (Sum.elim M.ξ fun b => M.η (i, b)) P := fun P =>
          (transcendence_prop_statement.ring_hom_commutes_with_aeval_witt_vector_pair_constructions (adjoin κ _).val.toRingHom W P).trans (congrArg (aeval · P) (_root_.funext (by rintro (_ | _) <;> rfl)))
        have := congrArg Subtype.val (log_derivatives (D i b) (x := W) (l := inr b) (by
          rintro (l | l); exacts [(D i b).map_algebraMap _, (hD i b l).trans (by simp)]) (p := (p i b', q i b'))
          (fun z => primrec2_const_second i b' ((h_finset_exists _).symm.trans (congrArg Subtype.val z))) fun z => main_composite_result_height_bounds i b' ((h_finset_exists _).symm.trans (congrArg Subtype.val z)))
        rw [show q_separates_w_and W _ = u i b' from Subtype.ext ((congrArg₂ (· * ·⁻¹) (h_finset_exists _) (h_finset_exists _)).trans (hecke_Hv_satisfies_condition i b'))] at this
        rw [Matrix.blockDiagonal_apply_eq, Matrix.of_apply, this]
        have j : Function.Injective (ε i) := by
          rintro (_ | _) (_ | _) h
          exacts [congrArg inl (inr_injective h), absurd h inr_ne_inl, absurd h inl_ne_inr,
            congrArg inr (congrArg Prod.snd (inr_injective (inl_injective h)))]
        change safe_pair_index X (ε i (inr b)) _ = _
        simp only [safe_pair_index, pderiv_rename j, h_lam_eq_2, ← h_finset_exists]; rfl
      have o : ∀ s, ε i' s ≠ inl (inr (i, b)) := by
        rintro (_ | _) k
        exacts [inr_ne_inl k, z (congrArg Prod.fst (inr_injective (inl_injective k))).symm]
      rw [Matrix.blockDiagonal_apply_ne _ _ _ z, safe_pair_index, sqrt_2 (ε i') (p i' b') o, sqrt_2 (ε i') (q i' b') o, map_zero, zero_mul, zero_mul, sub_zero]
    refine ⟨⟨I, matrix_divisibility_implies_subspace_preservation, dt.trans_ne (mul_ne_zero (Finset.prod_ne_zero_iff.2 fun t _ z => by simpa [z] using shifted_cl_index t)
      (Finset.prod_ne_zero_iff.2 fun i _ z => (hU i _ (u1 i)).1 (Subtype.ext z)))⟩, ?_, ?_⟩
    · rintro (t | s)
      · exact four_element_fin_vector t
      change O.valuation (aeval X (rename (ε s.1) (p s.1 s.2)) * (aeval X (rename (ε s.1) (q s.1 s.2)))⁻¹) = 1
      rw [h_lam_eq_2, h_lam_eq_2, hecke_Hv_satisfies_condition, primrec_snd_unpair]
    have h1 := Finset.prod_le_prod' fun i (_ : i ∈ Finset.univ) => witt_vector_generator_root_height_bounds_3_2 i
    have h2 := one_le_pow_of_one_le' (Finset.one_le_prod' fun l (_ : l ∈ Finset.univ) => shifted_cl_index l) r
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Finset.prod_mul_distrib, Finset.prod_pow] at h1
    rw [Finset.prod_mul_distrib, Finset.prod_pow, mul_pow, ← pow_mul] at h2
    change _ ≤ O.valuation (lam X ((↑) ∘ I)).det ^ r * _
    rw [dt, a3, card_le_two_pow_threshold, map_pow, map_mul, map_prod, map_prod, ← mul_pow (O.valuation g₀), mul_pow (∏ t, _), mul_comm (_ ^ r) (_ ^ r), mul_mul_mul_comm]
    exact h1.trans (le_mul_of_one_le_right' (by simpa only [torsion_bound_explicit] using h2))
  rw [_root_.funext fun I => (sj I).val, show (fun (I : B) s => M.z.val (q_separates_w_and X (I.1 s))) = fun I s => q_separates_w_and x (I.1 s) from
    _root_.funext fun I => _root_.funext fun s => ((approximation_step_ten _).mul (term_inv (mQ _).1.2 (mQ _).2.2).2).val, mul_add]
  refine (fs α β).trans (add_le_add ?_ le_rfl)
  have h1 := Finset.sum_le_card_nsmul .univ (fun l => logHeight₁ (x l)) (finrank ℚ F * H) fun l _ => by
    refine le_trans (le_of_eq ?_) ((logHeight_comp_le ![1, 0] _).trans ((div_le_iff₀' (by linarith)).1 (hH (e l))))
    rw [logHeight₁_eq_logHeight, hx]
    exact congrArg _ (_root_.funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩))
  rw [one_div_mul_eq_div, div_le_iff₀' (by positivity), ← Nat.cast_succ, ← nsmul_eq_mul]
  exact h1.trans (nsmul_le_nsmul_left (by positivity) ((T_lower_bound_via_x 12 cs).trans (Nat.le_succ _)))

end
end hilbert_function_degree_bounds.B.automorphic_torus_weight
