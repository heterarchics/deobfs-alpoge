module
public import Proofs.witt_vector_coeff_span
public import Proofs.weighted_filtration_bound

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds_2
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

section flat_condition_c
variable {p : ℕ} [Fact p.Prime] {ι : Type} {K : Type} [CommRing K]

private theorem coeff_of_monomial_basis {n : ℕ} (l : ι) {j : ℕ} (h : j < n) :
    (teichm_ller_lift p (fun _ : ι => n) K l).coeff j = X (⟨(l, j), h⟩ : tree_node_tree_pullback_submodule fun _ : ι => n) := by
  simp only [teichm_ller_lift, WittVector.coeff_mk, dif_pos h]
  rfl

private theorem eval_monomial_basis_coefficient {S : Type} [CommRing S] [Algebra K S] {n : ℕ} (z : tree_truncation_data p ι S) (l : ι) {j : ℕ} (h : j < n) :
    ev K (fun _ : ι => n) z (X (⟨(l, j), h⟩ : tree_node_tree_pullback_submodule fun _ : ι => n)) = (z l).coeff j :=
  aeval_X _ _

private theorem ghost_component_membership {dep : ι → ℕ} (v : tree_node_tree_pullback_submodule dep) : (X v : computable_with_exp_bound K dep) ∈ weight_eq_submodule p dep K 1 (monomial_weight p v) := by
  refine mem_valuation_set_iff_val_eq.2 fun a ha => ?_
  have ha' : a ∈ (monomial (Finsupp.single v 1) (1 : K)).support := ha
  rw [Finset.mem_singleton.1 (support_monomial_subset ha'), field_extension_degree, Finsupp.weight_single]
  simp

private theorem finset_prod_valuation {dep : ι → ℕ} {β : Type} (s : Finset β) (f : β → computable_with_exp_bound K dep) (γ : β → ℝ)
    (h : ∀ i ∈ s, f i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 (γ i)) : ∏ i ∈ s, f i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 (∑ i ∈ s, γ i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty]
    refine mem_closed_sublevel_iff.2 fun a ha => ?_
    rw [mem_support_iff, coeff_one] at ha
    split_ifs at ha with h0
    · subst h0; simp [field_extension_degree]
    · exact absurd rfl ha
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact norm_set_mul (h i (by simp)) (ih fun j hj => h j (by simp [hj]))

private theorem prod_in_weight_space {dep : ι → ℕ} {β : Type} (s : Finset β) (f : β → computable_with_exp_bound K dep) (γ : β → ℝ)
    (h : ∀ i ∈ s, f i ∈ weight_eq_submodule p dep K 1 (γ i)) : ∏ i ∈ s, f i ∈ weight_eq_submodule p dep K 1 (∑ i ∈ s, γ i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty]
    refine mem_valuation_set_iff_val_eq.2 fun a ha => ?_
    rw [mem_support_iff, coeff_one] at ha
    split_ifs at ha with h0
    · subst h0; simp [field_extension_degree]
    · exact absurd rfl ha
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact mul_mem_valuation_set_graded_ideal_witt_constructions_4 (h i (by simp)) (ih fun j hj => h j (by simp [hj]))

private theorem ball_radius_monotone {dep : ι → ℕ} {Q : computable_with_exp_bound K dep} {γ γ' : ℝ} (h : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 γ) (hγ : γ ≤ γ') :
    Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 γ' :=
  mem_closed_sublevel_iff.2 fun a ha => (mem_closed_sublevel_iff.1 h a ha).trans hγ

private def equiv_finite_index_for_fixed_first (n : ℕ) (l : ι) : {v : tree_node_tree_pullback_submodule (fun _ : ι => n) // v.1.1 = l} ≃ Fin n where
  toFun v := ⟨v.1.1.2, v.1.2⟩
  invFun j := ⟨⟨(l, j), j.2⟩, rfl⟩
  left_inv v := by
    obtain ⟨⟨⟨l', j⟩, hj⟩, hl⟩ := v
    dsimp only at hl
    subst hl
    rfl
  right_inv _ := rfl

private theorem prod_split_by_first_index [Fintype ι] [DecidableEq ι] {M : Type} [CommMonoid M] (n : ℕ) (l : ι)
    (f : tree_node_tree_pullback_submodule (fun _ : ι => n) → M) :
    ∏ v, f v = (∏ j : Fin n, f ⟨(l, j), j.2⟩) * ∏ v : {v : tree_node_tree_pullback_submodule (fun _ : ι => n) // ¬ v.1.1 = l}, f v.1 := by
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun v : tree_node_tree_pullback_submodule (fun _ : ι => n) => v.1.1 = l) f]
  congr 1
  refine Fintype.prod_equiv (equiv_finite_index_for_fixed_first n l) _ _ fun v => ?_
  obtain ⟨⟨⟨l', j⟩, hj⟩, hl⟩ := v
  dsimp only at hl
  subst hl
  rfl

private theorem sum_split_by_first_index [Fintype ι] [DecidableEq ι] (n : ℕ) (l : ι) (f : tree_node_tree_pullback_submodule (fun _ : ι => n) → ℝ) :
    ∑ v, f v = (∑ j : Fin n, f ⟨(l, j), j.2⟩) + ∑ v : {v : tree_node_tree_pullback_submodule (fun _ : ι => n) // ¬ v.1.1 = l}, f v.1 := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun v : tree_node_tree_pullback_submodule (fun _ : ι => n) => v.1.1 = l) f]
  congr 1
  refine Fintype.sum_equiv (equiv_finite_index_for_fixed_first n l) _ _ fun v => ?_
  obtain ⟨⟨⟨l', j⟩, hj⟩, hl⟩ := v
  dsimp only at hl
  subst hl
  rfl

private theorem weight_function_expansion_diophantine_approximation_bounds_3 [Fintype ι] {dep : ι → ℕ} (ω : ι → ℝ) (a : grid_index_type dep) :
    field_extension_degree p ω a = ∑ v, (a v : ℝ) * (ω v.1.1 * monomial_weight p v) := by
  rw [field_extension_degree, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)]
  simp [nsmul_eq_mul]

private theorem monomial_eq_prod_X_pow [Fintype ι] {dep : ι → ℕ} (a : grid_index_type dep) :
    (monomial a (1 : K) : computable_with_exp_bound K dep) = ∏ v, X v ^ a v := by
  rw [monomial_eq, C_1, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]

private theorem monomial_split_by_index [Fintype ι] [DecidableEq ι] (n : ℕ) (l : ι) (a : grid_index_type fun _ : ι => n) :
    (monomial a (1 : K) : computable_with_exp_bound K fun _ : ι => n) =
      (∏ j : Fin n, (teichm_ller_lift p (fun _ : ι => n) K l).coeff j ^ a ⟨(l, (j : ℕ)), j.2⟩) *
        ∏ v : {v : tree_node_tree_pullback_submodule (fun _ : ι => n) // ¬ v.1.1 = l}, X v.1 ^ a v.1 := by
  rw [monomial_eq_prod_X_pow, prod_split_by_first_index n l]
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [coeff_of_monomial_basis l j.2]
  exact rfl

private theorem weight_formula_for_monomial {n : ℕ} (hn : 1 ≤ n) (l : ι) {j : ℕ} (h : j < n) :
    monomial_weight p (dep := fun _ : ι => n) ⟨(l, j), h⟩ = (p : ℝ) ^ j / (p : ℝ) ^ (n - 1) := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  simp only [monomial_weight]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_sub_cancel_left, add_comm 1 m, pow_succ, pow_succ]
  field_simp

end flat_condition_c

private theorem prime_power_division_identity {p : ℕ} [Fact p.Prime] {n : ℕ} (hn : 1 ≤ n) (i : ℕ) :
    (p : ℝ) ^ (i + 1) / (p : ℝ) ^ n = (p : ℝ) ^ i / (p : ℝ) ^ (n - 1) := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_sub_cancel_left, add_comm 1 m, pow_succ, pow_succ]
  field_simp

private theorem monomial_in_span_membership (hW : ideal_coefficient_membership_diophantine_approximation_bounds_3) {p : ℕ} [Fact p.Prime] {n k R : ℕ}
    (F : MvPolynomial (Fin 2) ℤ) (g : ℕ) (e : Fin R) (E : ℝ) (hn : 1 ≤ n) (desc_factor : ((e : ℕ) + 1 : ℝ) * E ≤ k)
    (a : grid_index_type fun _ : index_type_a_diophantine_approximation_bounds_3 R => n) (h_root_set : field_extension_degree p 1 a ≤ E) (h_sum_le_tower : (g : ℝ) + 1 ≤ field_extension_degree p (indicator_at_two R) a) :
    (monomial a (1 : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : index_type_a_diophantine_approximation_bounds_3 R => n) ∈
      (Submodule.span (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
          {map_stab p _ _ (MvPolynomial.map (Int.castRingHom _) (X (Sum.inr (e, 0)) : MvPolynomial (index_type_a_diophantine_approximation_bounds_3 R) ℤ)) ^
            (((e : ℕ) - (n - 1)) * g)} ⊔
        evaluation_submodule_bounded_height_framework p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n k (map_homogeneous_poly p n R F)) * weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : index_type_a_diophantine_approximation_bounds_3 R => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 k := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hs0 : (0 : ℝ) < (p : ℝ) ^ (n - 1) := pow_pos hp0 _
  set W := (teichm_ller_lift p (fun _ : index_type_a_diophantine_approximation_bounds_3 R => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (Sum.inr (e, 0))) ^ (e : ℕ) *
    teichm_ller_lift p (fun _ : index_type_a_diophantine_approximation_bounds_3 R => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (Sum.inr (e, 1)) with h_span
  set ρ := teichm_ller_lift p (fun _ : index_type_a_diophantine_approximation_bounds_3 R => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (Sum.inl 2) - W with h_rho_def_3
  have hrel : map_homogeneous_poly p n R F (Sum.inr e) = ρ := by
    rw [h_rho_def_3, h_span]
    simp [map_homogeneous_poly, constraint_polynomials_diophantine_approximation_bounds_3]
  have squared_norm_bound_2 : W + ρ = teichm_ller_lift p (fun _ : index_type_a_diophantine_approximation_bounds_3 R => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (Sum.inl 2) := by
    rw [h_rho_def_3]; ring
  set N : ℕ := ∑ j : Fin n, a ⟨(Sum.inl 2, (j : ℕ)), j.2⟩ * p ^ (j : ℕ) with card_def_2
  set derivative_of_twist_at_zero : ℝ := ∑ v : {v : tree_node_tree_pullback_submodule (fun _ : index_type_a_diophantine_approximation_bounds_3 R => n) // ¬ v.1.1 = Sum.inl 2}, (a v.1 : ℝ) * monomial_weight p v.1
    with h_with_2
  have h_family_bound_2 : ∑ j : Fin n, (a ⟨(Sum.inl 2, (j : ℕ)), j.2⟩ : ℝ) * monomial_weight p (dep := fun _ : index_type_a_diophantine_approximation_bounds_3 R => n)
      ⟨(Sum.inl 2, (j : ℕ)), j.2⟩ = (N : ℝ) / (p : ℝ) ^ (n - 1) := by
    rw [card_def_2]; push_cast
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [weight_formula_for_monomial hn]; ring
  have total_coeff_degree : field_extension_degree p 1 a = (N : ℝ) / (p : ℝ) ^ (n - 1) + derivative_of_twist_at_zero := by
    rw [weight_function_expansion_diophantine_approximation_bounds_3, sum_split_by_first_index n (Sum.inl 2), ← h_family_bound_2, h_with_2]
    simp
  have h_degree_bound_18 : field_extension_degree p (indicator_at_two R) a = (N : ℝ) / (p : ℝ) ^ (n - 1) := by
    rw [weight_function_expansion_diophantine_approximation_bounds_3, sum_split_by_first_index n (Sum.inl 2), ← h_family_bound_2]
    have h2 : ∑ v : {v : tree_node_tree_pullback_submodule (fun _ : index_type_a_diophantine_approximation_bounds_3 R => n) // ¬ v.1.1 = Sum.inl 2},
        (a v.1 : ℝ) * (indicator_at_two R v.1.1.1 * monomial_weight p v.1) = 0 :=
      Finset.sum_eq_zero fun v _ => by simp [indicator_at_two, v.2]
    rw [h2, add_zero]
    simp [indicator_at_two]
  have hdR : 0 ≤ derivative_of_twist_at_zero := Finset.sum_nonneg fun v _ => mul_nonneg (Nat.cast_nonneg _) (weight_positive_graded_ideal_witt_constructions (p := p) v.1).le
  have hDE : (N : ℝ) / (p : ℝ) ^ (n - 1) + derivative_of_twist_at_zero ≤ E := total_coeff_degree ▸ h_root_set
  have h_g_le_n : (g : ℝ) + 1 ≤ (N : ℝ) / (p : ℝ) ^ (n - 1) := h_degree_bound_18 ▸ h_sum_le_tower
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have he0 : (0 : ℝ) ≤ (e : ℕ) := Nat.cast_nonneg _
  have h_e_eq_zero : 0 ≤ E := by linarith
  have h_k_le_card : ((e : ℕ) + 1 : ℝ) * ((N : ℝ) / (p : ℝ) ^ (n - 1) + derivative_of_twist_at_zero) ≤ k :=
    (mul_le_mul_of_nonneg_left hDE (by linarith)).trans desc_factor
  have h_bound_99 : E ≤ k := by nlinarith
  have h_param_bound_4 : (g + 1) * p ^ (n - 1) ≤ N := by
    have h1 := (le_div_iff₀ hs0).1 h_g_le_n
    exact_mod_cast h1
  have h_bounded_support_2 : ∀ b' : Fin n → ℕ, ∏ i : Fin n, W.coeff i ^ b' i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : index_type_a_diophantine_approximation_bounds_3 R => n)
      (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 (((e : ℕ) + 1 : ℝ) * (((∑ i : Fin n, b' i * p ^ (i : ℕ) : ℕ) : ℝ) / (p : ℝ) ^ (n - 1))) := by
    intro b'
    refine ball_radius_monotone (finset_prod_valuation Finset.univ _ (fun i : Fin n => (b' i : ℝ) *
      ((((e : ℕ) : ℝ) + 1) * (p : ℝ) ^ ((i : ℕ) + 1) / (p : ℝ) ^ n))
      fun i _ => pow_mem_valuation_set_graded_ideal_witt_constructions_2 (product_basis_coeff_filtration_bound n _ _ _ i) (b' i)) (le_of_eq ?_)
    push_cast
    rw [Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [mul_div_assoc, prime_power_division_identity hn]
    ring
  have h_prod_in_ideal : ∀ c' : Fin n → ℕ, ∏ i : Fin n, ρ.coeff i ^ c' i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : index_type_a_diophantine_approximation_bounds_3 R => n)
      (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 (((e : ℕ) + 1 : ℝ) * (((∑ i : Fin n, c' i * p ^ (i : ℕ) : ℕ) : ℝ) / (p : ℝ) ^ (n - 1))) := by
    intro c'
    refine ball_radius_monotone (finset_prod_valuation Finset.univ _ (fun i : Fin n => (c' i : ℝ) *
      ((((e : ℕ) : ℝ) + 1) * (p : ℝ) ^ ((i : ℕ) + 1) / (p : ℝ) ^ n))
      fun i _ => pow_mem_valuation_set_graded_ideal_witt_constructions_2 (difference_basis_coeff_filtration_bound n _ _ _ _ i) (c' i)) (le_of_eq ?_)
    push_cast
    rw [Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [mul_div_assoc, prime_power_division_identity hn]
    ring
  set C_valuation_submodule_constructions_2 := ∏ v : {v : tree_node_tree_pullback_submodule (fun _ : index_type_a_diophantine_approximation_bounds_3 R => n) // ¬ v.1.1 = Sum.inl 2},
    (X v.1 : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : index_type_a_diophantine_approximation_bounds_3 R => n) ^ a v.1 with x_v_pow_a
  have h_size_bound_5 : C_valuation_submodule_constructions_2 ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : index_type_a_diophantine_approximation_bounds_3 R => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 derivative_of_twist_at_zero :=
    finset_prod_valuation _ _ _ fun v _ => pow_mem_valuation_set_graded_ideal_witt_constructions_2 (mem_closed_sublevel_iff.2 fun b hb => (mem_valuation_set_iff_val_eq.1 (ghost_component_membership v.1) b hb).le) (a v.1)
  have hmono : (monomial a (1 : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : index_type_a_diophantine_approximation_bounds_3 R => n) =
      (∏ j : Fin n, (W + ρ).coeff j ^ a ⟨(Sum.inl 2, (j : ℕ)), j.2⟩) * C_valuation_submodule_constructions_2 := by
    rw [squared_norm_bound_2, x_v_pow_a]
    exact monomial_split_by_index n (Sum.inl 2) a
  have h_deformation := wittr_vector_coeff_product_in_span (K := probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n W ρ
    (fun j : Fin n => a ⟨(Sum.inl 2, (j : ℕ)), j.2⟩)
  have cons_le_sum_pairs : 0 < n := by omega
  have scaled_eval_bound_2 : map_stab p (fun _ : index_type_a_diophantine_approximation_bounds_3 R => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
      (MvPolynomial.map (Int.castRingHom _) (X (Sum.inr (e, 0)) : MvPolynomial (index_type_a_diophantine_approximation_bounds_3 R) ℤ)) =
      X (⟨(Sum.inr (e, 0), 0), cons_le_sum_pairs⟩ : tree_node_tree_pullback_submodule fun _ : index_type_a_diophantine_approximation_bounds_3 R => n) ^ p ^ (n - 1) := by
    simp only [map_stab, map_X, aeval_X]
    rw [coeff_of_monomial_basis (Sum.inr (e, 0)) cons_le_sum_pairs] <;> exact rfl
  rw [scaled_eval_bound_2, hmono]
  revert h_deformation
  generalize (∏ j : Fin n, (W + ρ).coeff j ^ a ⟨(Sum.inl 2, (j : ℕ)), j.2⟩) = z
  intro hz
  induction hz using Submodule.span_induction with
  | zero => rw [zero_mul]; exact zero_mem _
  | add x y _ _ hx hy => rw [add_mul]; exact add_mem hx hy
  | smul r x _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ r hx
  | mem z hz =>
    obtain ⟨b, c, hbc, rfl⟩ := hz
    have hsum : (∑ i : Fin n, b i * p ^ (i : ℕ)) + ∑ i : Fin n, c i * p ^ (i : ℕ) = N := by
      rw [card_def_2, ← hbc, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    have hsplit : (∏ i : Fin n, W.coeff i ^ b i * ρ.coeff i ^ c i) * C_valuation_submodule_constructions_2 =
        (∏ i : Fin n, ρ.coeff i ^ c i) * ((∏ i : Fin n, W.coeff i ^ b i) * C_valuation_submodule_constructions_2) := by
      rw [Finset.prod_mul_distrib]; ring
    have hz_exists : (∏ i : Fin n, W.coeff i ^ b i * ρ.coeff i ^ c i) * C_valuation_submodule_constructions_2 ∈
        weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : index_type_a_diophantine_approximation_bounds_3 R => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 k := by
      rw [hsplit]
      refine ball_radius_monotone (norm_set_mul (h_prod_in_ideal c) (norm_set_mul (h_bounded_support_2 b) h_size_bound_5)) ?_
      refine le_trans ?_ h_k_le_card
      have hN' : ((∑ i : Fin n, b i * p ^ (i : ℕ) : ℕ) : ℝ) + ((∑ i : Fin n, c i * p ^ (i : ℕ) : ℕ) : ℝ) = N := by
        exact_mod_cast hsum
      have key : ((e : ℕ) + 1 : ℝ) * (((∑ i : Fin n, c i * p ^ (i : ℕ) : ℕ) : ℝ) / (p : ℝ) ^ (n - 1)) +
          (((e : ℕ) + 1 : ℝ) * (((∑ i : Fin n, b i * p ^ (i : ℕ) : ℕ) : ℝ) / (p : ℝ) ^ (n - 1)) + derivative_of_twist_at_zero) =
          ((e : ℕ) + 1 : ℝ) * ((N : ℝ) / (p : ℝ) ^ (n - 1)) + derivative_of_twist_at_zero := by
        rw [← hN', add_div]; ring
      have h3 : derivative_of_twist_at_zero ≤ ((e : ℕ) + 1 : ℝ) * derivative_of_twist_at_zero := by nlinarith
      rw [key]; nlinarith
    by_cases hc : p ^ (n - 1) ≤ ∑ i : Fin n, c i * p ^ (i : ℕ)
    ·
      rw [hsplit]
      refine Submodule.mul_mem_mul (Submodule.mem_sup_right ?_) ?_
      · set equiv_finite_inl := ∏ i : Fin n, (X (⟨(Sum.inr e, (i : ℕ)), i.2⟩ : tree_node_tree_pullback_submodule fun _ : index_type_b_diophantine_approximation_bounds_3 R => n) :
          computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : index_type_b_diophantine_approximation_bounds_3 R => n) ^ c i with w_index_val
        have homogeneous_form_eval_diophantine_approximation_main_2 : ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : index_type_b_diophantine_approximation_bounds_3 R => n) (map_homogeneous_poly p n R F) equiv_finite_inl =
            ∏ i : Fin n, ρ.coeff i ^ c i := by
          rw [w_index_val, map_prod]
          refine Finset.prod_congr rfl fun i _ => ?_
          rw [map_pow, eval_monomial_basis_coefficient, hrel]
        have hrm := prod_in_weight_space (p := p) Finset.univ (fun i : Fin n => (X (⟨(Sum.inr e, (i : ℕ)), i.2⟩ :
          tree_node_tree_pullback_submodule fun _ : index_type_b_diophantine_approximation_bounds_3 R => n) : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : index_type_b_diophantine_approximation_bounds_3 R => n) ^ c i)
          (fun i => (c i : ℝ) * monomial_weight p (dep := fun _ : index_type_b_diophantine_approximation_bounds_3 R => n) ⟨(Sum.inr e, (i : ℕ)), i.2⟩)
          fun i _ => pow_mem_valuation_set_graded_ideal_witt_constructions_4 (ghost_component_membership _) (c i)
        have hγ : ∑ i : Fin n, (c i : ℝ) * monomial_weight p (dep := fun _ : index_type_b_diophantine_approximation_bounds_3 R => n) ⟨(Sum.inr e, (i : ℕ)), i.2⟩ =
            ((∑ i : Fin n, c i * p ^ (i : ℕ) : ℕ) : ℝ) / (p : ℝ) ^ (n - 1) := by
          push_cast
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [weight_formula_for_monomial hn]; ring
        have hc' : (p : ℝ) ^ (n - 1) ≤ ((∑ i : Fin n, c i * p ^ (i : ℕ) : ℕ) : ℝ) := by exact_mod_cast hc
        have pow_le_house_pow : ((∑ i : Fin n, c i * p ^ (i : ℕ) : ℕ) : ℝ) ≤ N := by exact_mod_cast (hsum ▸ Nat.le_add_left _ _)
        have independent_on_Z : 1 ≤ ((∑ i : Fin n, c i * p ^ (i : ℕ) : ℕ) : ℝ) / (p : ℝ) ^ (n - 1) := (one_le_div hs0).2 hc'
        have hle : ((∑ i : Fin n, c i * p ^ (i : ℕ) : ℕ) : ℝ) / (p : ℝ) ^ (n - 1) ≤ k := by
          have := div_le_div_of_nonneg_right pow_le_house_pow hs0.le
          linarith
        rw [← homogeneous_form_eval_diophantine_approximation_main_2]
        refine Submodule.mem_map_of_mem (f := (ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : index_type_b_diophantine_approximation_bounds_3 R => n)
          (map_homogeneous_poly p n R F)).toLinearMap) (Submodule.mem_inf.2 ⟨?_, ?_⟩)
        · exact mem_closed_superlevel_iff.2 fun x hx => by rw [mem_valuation_set_iff_val_eq.1 hrm x hx, hγ]; exact independent_on_Z
        · exact mem_closed_sublevel_iff.2 fun x hx => by rw [mem_valuation_set_iff_val_eq.1 hrm x hx, hγ]; exact hle
      · refine ball_radius_monotone (norm_set_mul (h_bounded_support_2 b) h_size_bound_5) ?_
        refine le_trans ?_ h_k_le_card
        have h_b_le_n : ((∑ i : Fin n, b i * p ^ (i : ℕ) : ℕ) : ℝ) ≤ N := by exact_mod_cast (hsum ▸ Nat.le_add_right _ _)
        have h4 := div_le_div_of_nonneg_right h_b_le_n hs0.le
        have h5 := mul_le_mul_of_nonneg_left h4 (show (0 : ℝ) ≤ (e : ℕ) + 1 by linarith)
        have h3 : derivative_of_twist_at_zero ≤ ((e : ℕ) + 1 : ℝ) * derivative_of_twist_at_zero := by nlinarith
        nlinarith
    ·
      push_neg at hc
      have hwb : g * p ^ (n - 1) ≤ ∑ i : Fin n, b i * p ^ (i : ℕ) := by nlinarith
      set v0 : tree_node_tree_pullback_submodule (fun _ : index_type_a_diophantine_approximation_bounds_3 R => n) := ⟨(Sum.inr (e, 0), 0), cons_le_sum_pairs⟩ with hv0_def
      have hdvd : (X v0 : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : index_type_a_diophantine_approximation_bounds_3 R => n) ^ (p ^ (n - 1) * (((e : ℕ) - (n - 1)) * g)) ∣
          ∏ i : Fin n, W.coeff i ^ b i := by
        by_cases hμ : (e : ℕ) ≤ n - 1
        · rw [Nat.sub_eq_zero_of_le hμ, zero_mul, mul_zero, pow_zero]
          exact one_dvd _
        · push_neg at hμ
          have hdi : ∀ i : Fin n, (X v0 : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : index_type_a_diophantine_approximation_bounds_3 R => n) ^
              (((e : ℕ) - (n - 1)) * p ^ (i : ℕ)) ∣ W.coeff i := fun i => by
            have h1 := hW p (index_type_a_diophantine_approximation_bounds_3 R) (fun _ => n) (Sum.inr (e, 0)) (Sum.inr (e, 1)) e i i.2 (by omega)
            rw [Ideal.mem_span_singleton] at h1
            exact dvd_trans (pow_dvd_pow _ (Nat.mul_le_mul_right _ (by omega))) h1
          have h2 := Finset.prod_dvd_prod_of_dvd (s := Finset.univ)
            (fun i : Fin n => (X v0 : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : index_type_a_diophantine_approximation_bounds_3 R => n) ^
              (((e : ℕ) - (n - 1)) * p ^ (i : ℕ) * b i))
            (fun i : Fin n => W.coeff i ^ b i) fun i _ => by rw [pow_mul]; exact pow_dvd_pow_of_dvd (hdi i) _
          rw [Finset.prod_pow_eq_pow_sum] at h2
          refine dvd_trans (pow_dvd_pow _ ?_) h2
          rw [show ∑ i : Fin n, ((e : ℕ) - (n - 1)) * p ^ (i : ℕ) * b i =
              ((e : ℕ) - (n - 1)) * ∑ i : Fin n, b i * p ^ (i : ℕ) by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring]
          calc p ^ (n - 1) * (((e : ℕ) - (n - 1)) * g) = ((e : ℕ) - (n - 1)) * (g * p ^ (n - 1)) := by ring
            _ ≤ ((e : ℕ) - (n - 1)) * ∑ i : Fin n, b i * p ^ (i : ℕ) := Nat.mul_le_mul_left _ hwb
      obtain ⟨t, ht⟩ := hdvd
      have hfac : (∏ i : Fin n, W.coeff i ^ b i * ρ.coeff i ^ c i) * C_valuation_submodule_constructions_2 =
          (X v0 ^ p ^ (n - 1)) ^ (((e : ℕ) - (n - 1)) * g) * (t * (∏ i : Fin n, ρ.coeff i ^ c i) * C_valuation_submodule_constructions_2) := by
        rw [hsplit, ht, ← pow_mul]; ring
      rw [hfac]
      refine Submodule.mul_mem_mul (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)) ?_
      refine monomial_mul_filtration_cancellation (a := Finsupp.single v0 (p ^ (n - 1) * (((e : ℕ) - (n - 1)) * g)))
        (fun _ => zero_le_one) ?_
      rw [← X_pow_eq_monomial, pow_mul, ← hfac]
      exact hz_exists

theorem graded_component_membership_from_ideal_coefficient (hW : ideal_coefficient_membership_diophantine_approximation_bounds_3) : graded_component_membership_diophantine_approximation_bounds_3 := by
  intro p _ n k R F g e E P hn desc_factor hP
  classical
  obtain ⟨h_one_le_prod, h_deg_le⟩ := Submodule.mem_inf.1 hP
  rw [P.as_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  have hm : monomial a (P.coeff a) = P.coeff a • monomial a (1 : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [hm]
  exact Submodule.smul_mem _ _
    (monomial_in_span_membership hW F g e E hn desc_factor a (mem_closed_sublevel_iff.1 h_one_le_prod a ha) (mem_closed_superlevel_iff.1 h_deg_le a ha))

end bounded_height_framework.diophantine_approximation_bounds_2
