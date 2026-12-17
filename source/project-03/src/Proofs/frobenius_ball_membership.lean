module
public import Proofs.coprime_factorization_bounds

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds_2
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

private theorem ball_monotone_in_gamma {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {Q : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) dep}
    {γ γ' : ℝ} (h : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 γ) (hγ : γ ≤ γ') : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 γ' :=
  mem_closed_sublevel_iff.2 fun a ha => (mem_closed_sublevel_iff.1 h a ha).trans hγ

private theorem variable_in_unit_interval_ball {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ} (hn : 1 ≤ n)
    (l : ι) : map_stab p (fun _ : ι => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X l) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 1 := by
  have h := algebra_map_homogeneous_degree_bound (p := p) (K := probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (dep := fun _ : ι => n) (fun _ => hn)
    (isHomogeneous_X (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) l)
  exact mem_closed_sublevel_iff.2 fun a ha => (mem_valuation_set_iff_val_eq.1 h a ha).trans_le (by norm_num)

private theorem evaluated_variable_power_in_ideal {p : ℕ} [Fact p.Prime] {ι κ : Type} [Fintype κ] [DecidableEq κ] {n k l : ℕ}
    (hn : 1 ≤ n) (r : tree_truncation_data p κ (computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : ι => n)) (j : κ) (hl : 1 ≤ l) (hlk : l ≤ k) :
    ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : κ => n) r (map_stab p (fun _ : κ => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X j)) ^ l ∈
      evaluation_submodule_bounded_height_framework p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n k r := by
  have h := algebra_map_homogeneous_degree_bound (p := p) (K := probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (dep := fun _ : κ => n) (fun _ => hn)
    ((isHomogeneous_X (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) j).pow l)
  refine Submodule.mem_map.2 ⟨map_stab p (fun _ : κ => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X j ^ l), Submodule.mem_inf.2 ⟨?_, ?_⟩, ?_⟩
  · refine mem_closed_superlevel_iff.2 fun a ha => ?_
    rw [mem_valuation_set_iff_val_eq.1 h a ha, one_mul]
    exact_mod_cast hl
  · refine mem_closed_sublevel_iff.2 fun a ha => ?_
    rw [mem_valuation_set_iff_val_eq.1 h a ha, one_mul]
    exact_mod_cast hlk
  · rw [AlgHom.toLinearMap_apply, map_pow, map_pow]

private theorem evaluation_of_identity {p : ℕ} [Fact p.Prime] {n R : ℕ} (hn : 1 ≤ n) (F : MvPolynomial (Fin 2) ℤ) :
    ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : index_type_b_diophantine_approximation_bounds_3 R => n) (map_homogeneous_poly p n R F)
        (map_stab p (fun _ : index_type_b_diophantine_approximation_bounds_3 R => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X (Sum.inl 1))) =
      map_stab p (fun _ : index_type_a_diophantine_approximation_bounds_3 R => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X (Sum.inl 1)) -
        map_stab p (fun _ : index_type_a_diophantine_approximation_bounds_3 R => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X (Sum.inl 3)) *
          map_stab p (fun _ : index_type_a_diophantine_approximation_bounds_3 R => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X (Sum.inl 4)) := by
  have h0 : 0 < n := hn
  have hrel : map_homogeneous_poly p n R F (Sum.inl 1) =
      teichm_ller_lift p (fun _ : index_type_a_diophantine_approximation_bounds_3 R => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (Sum.inl 1) -
        teichm_ller_lift p (fun _ : index_type_a_diophantine_approximation_bounds_3 R => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (Sum.inl 3) *
          teichm_ller_lift p (fun _ : index_type_a_diophantine_approximation_bounds_3 R => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (Sum.inl 4) := by
    simp [map_homogeneous_poly, constraint_polynomials_diophantine_approximation_bounds_3]
  have hX : (teichm_ller_lift p (fun _ : index_type_b_diophantine_approximation_bounds_3 R => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (Sum.inl 1)).coeff 0 =
      X (⟨(Sum.inl 1, 0), h0⟩ : tree_node_tree_pullback_submodule fun _ : index_type_b_diophantine_approximation_bounds_3 R => n) := by
    simp only [teichm_ller_lift, WittVector.coeff_mk, h0, dite_true]
    rfl
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ q : ℕ, ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : index_type_b_diophantine_approximation_bounds_3 R => n) (map_homogeneous_poly p n R F)
      (X (⟨(Sum.inl 1, 0), h0⟩ : tree_node_tree_pullback_submodule fun _ : index_type_b_diophantine_approximation_bounds_3 R => n) ^ q) =
        WittVector.constantCoeff (map_homogeneous_poly p n R F (Sum.inl 1)) ^ q := fun q =>
    (map_pow _ _ q).trans (congrArg (· ^ q) (ev_coeff_at_X _ _))
  simp only [map_stab, aeval_X]
  rw [hX]
  refine (homogeneous_form_eval_diophantine_approximation_main_2 _).trans ?_
  rw [hrel, map_sub, map_mul, sub_pow_char_pow, mul_pow]
  rfl

private theorem power_times_ball_in_span_product {p : ℕ} [Fact p.Prime] {n k R K : ℕ} (F : MvPolynomial (Fin 2) ℤ)
    {B : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : index_type_a_diophantine_approximation_bounds_3 R => n} (hn : 1 ≤ n) (h_field_le : K ≤ k)
    (hB : B ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : index_type_a_diophantine_approximation_bounds_3 R => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 ((k - K : ℕ) : ℝ)) :
    map_stab p (fun _ : index_type_a_diophantine_approximation_bounds_3 R => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X (Sum.inl 1)) ^ K * B ∈
      (Submodule.span (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) {map_stab p (fun _ : index_type_a_diophantine_approximation_bounds_3 R => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X (Sum.inl 3)) ^ K} ⊔
        evaluation_submodule_bounded_height_framework p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n k (map_homogeneous_poly p n R F)) * weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : index_type_a_diophantine_approximation_bounds_3 R => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 k := by
  set y := map_stab p (fun _ : index_type_a_diophantine_approximation_bounds_3 R => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X (Sum.inl 1)) with hy
  set a := map_stab p (fun _ : index_type_a_diophantine_approximation_bounds_3 R => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X (Sum.inl 3)) with ha
  set b := map_stab p (fun _ : index_type_a_diophantine_approximation_bounds_3 R => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X (Sum.inl 4)) with hb
  set ρ := ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : index_type_b_diophantine_approximation_bounds_3 R => n) (map_homogeneous_poly p n R F)
    (map_stab p (fun _ : index_type_b_diophantine_approximation_bounds_3 R => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X (Sum.inl 1))) with hρ
  have h_one_le_rho : ρ = y - a * b := evaluation_of_identity hn F
  have hab : a * b = -ρ + y := by
    rw [h_one_le_rho]
    ring
  have fiber_product_construction : y ^ K * B = a ^ K * (b ^ K * B) - ∑ m ∈ Finset.range K,
      ((-1) ^ (m + 1) * (K.choose (m + 1) : ℤ)) • (ρ ^ (m + 1) * (y ^ (K - (m + 1)) * B)) := by
    have h1 : a ^ K * (b ^ K * B) = (-ρ + y) ^ K * B := by rw [← hab, mul_pow, mul_assoc]
    have h2 : ∀ m ∈ Finset.range K, (-ρ) ^ (m + 1) * y ^ (K - (m + 1)) * (K.choose (m + 1) : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : index_type_a_diophantine_approximation_bounds_3 R => n) * B =
        ((-1) ^ (m + 1) * (K.choose (m + 1) : ℤ)) • (ρ ^ (m + 1) * (y ^ (K - (m + 1)) * B)) := by
      intro m _
      rw [zsmul_eq_mul]
      push_cast
      ring
    rw [h1, add_pow, Finset.sum_range_succ', add_mul, Finset.sum_mul, ← Finset.sum_congr rfl h2]
    simp
  rw [fiber_product_construction]
  refine Submodule.sub_mem _ (Submodule.mul_mem_mul (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _))
    (ball_monotone_in_gamma (norm_set_mul (pow_mem_valuation_set_graded_ideal_witt_constructions_2 (variable_in_unit_interval_ball hn _) K) hB) ?_)) (Submodule.sum_mem _ fun m hm => ?_)
  · rw [mul_one, ← Nat.cast_add]
    exact_mod_cast (by omega : K + (k - K) ≤ k)
  · have minpoly_nat_degree_ne_zero := Finset.mem_range.1 hm
    refine zsmul_mem (Submodule.mul_mem_mul (Submodule.mem_sup_right
      (evaluated_variable_power_in_ideal hn (map_homogeneous_poly p n R F) (Sum.inl 1) (by omega) (by omega)))
      (ball_monotone_in_gamma (norm_set_mul (pow_mem_valuation_set_graded_ideal_witt_constructions_2 (variable_in_unit_interval_ball hn _) _) hB) ?_)) _
    rw [mul_one, ← Nat.cast_add]
    exact_mod_cast (by omega : K - (m + 1) + (k - K) ≤ k)

theorem main_result_26 : submodule_membership_power := by
  intro p _ n k R K F B hn h_field_le hB
  simp only [MvPolynomial.map_X]
  exact power_times_ball_in_span_product F hn h_field_le hB

end bounded_height_framework.diophantine_approximation_bounds_2
