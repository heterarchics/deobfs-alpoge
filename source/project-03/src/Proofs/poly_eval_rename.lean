module

public import Proofs.polynomial_reduction_system

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations

open MvPolynomial

namespace reduction_data_gaussian_theta_transformations

variable {n : ℕ} (s : reduction_data_gaussian_theta_transformations n)

private theorem rename_castSucc_inverse (lam : Fin n → ℤ) (f : MvPolynomial (Fin n) ℤ) :
    aeval_substitution lam (rename Fin.castSucc f) = f := by
  unfold aeval_substitution
  rw [aeval_rename]
  have : (Fin.lastCases (∑ l, C (lam l) * X l) X ∘ Fin.castSucc :
      Fin n → MvPolynomial (Fin n) ℤ) = X := by
    funext x
    simp
  rw [this, aeval_X_left_apply]

private theorem remainder_vars_covered (h_vars_covered : ∀ v ∈ s.leading.vars, s.is_main_variable_polynomial_reduction_system v)
    (h_22 : ∀ v ∈ s.remainder.vars, s.is_secondary_variable v) :
    ∀ v ∈ s.evaluate_polynomial.vars, s.is_secondary_variable v := by
  classical
  intro v boolean_component_weight
  have hv' := vars_add_subset _ _ boolean_component_weight
  rcases Finset.mem_union.mp hv' with h1 | h1
  · rcases Finset.mem_union.mp (vars_mul _ _ h1) with h2 | h2
    · exact (h_vars_covered v h2).2
    · have h3 := vars_pow _ _ h2
      rw [vars_X] at h3
      rw [Finset.mem_singleton.mp h3]
      intro x _ hx
      exact (Fin.castSucc_lt_last x).ne' hx
  · exact h_22 v h1

end reduction_data_gaussian_theta_transformations

theorem main_theorem_29 : implication_chain_two_gaussian_theta_transformations := by
  classical
  intro h_jacobian_comp h_product_bound_7 n P s hs f hf
  obtain ⟨⟨-, h_vars_covered, h_22, h_component_5, h_fourth_3, h_nilpotent, -, -⟩, hG, hO, -, -, -, exists_orthogonal_nilpotent_element⟩ := hs
  set f' : MvPolynomial (Fin (n + 1)) ℤ := rename Fin.castSucc f with hf'
  set J : Ideal (MvPolynomial (Fin (n + 1)) ℤ) := P.comap (aeval_substitution s.linear_form_to_mv_polynomial)
  have h_deformation : Ideal.span s.equations ≤ J := by
    rw [Ideal.span_le]
    intro e he
    rcases he with rfl | ⟨x, hx, rfl⟩
    · exact hG
    · exact hO x hx
  have det_ne_zero_4 : f' ∈ J := by
    change aeval_substitution s.linear_form_to_mv_polynomial f' ∈ P
    rw [hf', reduction_data_gaussian_theta_transformations.rename_castSucc_inverse]
    exact hf
  let X' : Finset (Fin (n + 1)) := s.others.map Fin.castSuccEmb
  let h : Fin (n + 1) → MvPolynomial (Fin (n + 1)) ℤ := Fin.lastCases 0 s.cramer_vector
  have hX' : ∀ v, v ∈ X' ↔ ∃ x ∈ s.others, v = x.castSucc := by
    intro v
    simp only [X', Finset.mem_map, Fin.castSuccEmb_apply]
    exact ⟨fun ⟨x, hx, e⟩ => ⟨x, hx, e.symm⟩, fun ⟨x, hx, e⟩ => ⟨x, hx, e.symm⟩⟩
  have hδ : ∀ v ∈ s.denominator.vars, v ∉ X' := by
    intro v boolean_component_weight hv_le_x
    obtain ⟨x, hx, rfl⟩ := (hX' v).mp hv_le_x
    exact (h_fourth_3 _ boolean_component_weight).2 x hx rfl
  have hh : ∀ x ∈ X', ∀ v ∈ (h x).vars, v ∉ X' := by
    intro x hx v boolean_component_weight hv_le_x
    obtain ⟨x₀, hx₀, rfl⟩ := (hX' x).mp hx
    obtain ⟨y, hy, rfl⟩ := (hX' v).mp hv_le_x
    simp only [h, Fin.lastCases_castSucc] at boolean_component_weight
    exact h_nilpotent x₀ hx₀ _ boolean_component_weight y hy rfl
  set t : ℕ := s.denominator.totalDegree + ∑ x ∈ X', (h x).totalDegree
  obtain ⟨q₁, e, h_q_exists_3, -, -, hq₁⟩ := h_jacobian_comp (Fin (n + 1)) ℤ X' s.denominator h t hδ hh
    (Nat.le_add_right _ _)
    (fun x hx => le_add_left (Finset.single_le_sum (f := fun x => (h x).totalDegree)
      (fun _ _ => Nat.zero_le _) hx)) f'
  have hsum : ∑ x ∈ X', e x * (s.denominator * X x - h x) ∈ Ideal.span s.equations := by
    refine Ideal.sum_mem _ fun x hx => Ideal.mul_mem_left _ _ ?_
    obtain ⟨x₀, hx₀, rfl⟩ := (hX' x).mp hx
    apply Ideal.subset_span
    have : s.denominator * X x₀.castSucc - h x₀.castSucc = s.side_polynomial x₀ := by
      simp [h, reduction_data_gaussian_theta_transformations.side_polynomial]
    rw [this]
    exact Set.mem_insert_of_mem _ (Set.mem_image_of_mem _ hx₀)
  set u : ℕ := s.leading.totalDegree + s.evaluate_polynomial.totalDegree
  obtain ⟨Q, r, log_height_division_bound, log_height_bound_9, -, -, -, h_bound_46⟩ := h_product_bound_7 (Fin (n + 1)) ℤ (Fin.last n) s.leading
    s.remainder s.degree u h_component_5 (fun v boolean_component_weight => (h_vars_covered v boolean_component_weight).1) (Nat.le_add_right _ _)
    (Nat.le_add_left _ _) q₁
  have h_zero : s.leading * X (Fin.last n) ^ s.degree + s.remainder = s.evaluate_polynomial := rfl
  rw [h_zero] at log_height_division_bound h_bound_46
  have h_prime_data : s.evaluate_polynomial ∈ Ideal.span s.equations :=
    Ideal.subset_span (Set.mem_insert _ _)
  have q_in_j : q₁ ∈ J := by
    have : q₁ = s.denominator ^ f'.totalDegree * f' -
        ∑ x ∈ X', e x * (s.denominator * X x - h x) := by
      rw [← hq₁]; ring
    rw [this]
    exact J.sub_mem (J.mul_mem_left _ det_ne_zero_4) (h_deformation hsum)
  have r_in_j : r ∈ J := by
    have : r = s.leading ^ (q₁.totalDegree + 1) * q₁ - Q * s.evaluate_polynomial := by
      rw [log_height_division_bound]; ring
    rw [this]
    exact J.sub_mem (J.mul_mem_left _ q_in_j) (J.mul_mem_left _ (h_deformation h_prime_data))
  have hr0 : r = 0 := by
    refine exists_orthogonal_nilpotent_element r ?_ log_height_bound_9 r_in_j
    intro v boolean_component_weight
    rcases h_bound_46 v boolean_component_weight with h1 | h1
    · intro x hx hvx
      exact h_q_exists_3 v h1 ((hX' v).mpr ⟨x, hx, hvx⟩)
    · exact s.remainder_vars_covered h_vars_covered h_22 v h1
  rw [hr0, add_zero] at log_height_division_bound
  set k₁ : ℕ := q₁.totalDegree + 1
  set m : ℕ := f'.totalDegree
  have log_bound : s.leading ^ k₁ * s.denominator ^ m * f' ∈ Ideal.span s.equations := by
    have : s.leading ^ k₁ * s.denominator ^ m * f' = Q * s.evaluate_polynomial +
        s.leading ^ k₁ * ∑ x ∈ X', e x * (s.denominator * X x - h x) := by
      rw [← log_height_division_bound, ← hq₁]; ring
    rw [this]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ h_prime_data) (Ideal.mul_mem_left _ _ hsum)
  refine ⟨k₁ + m, ?_⟩
  have : (s.leading * s.denominator) ^ (k₁ + m) * f' =
      s.leading ^ m * s.denominator ^ k₁ * (s.leading ^ k₁ * s.denominator ^ m * f') := by
    ring
  rw [this]
  exact Ideal.mul_mem_left _ _ log_bound

end bounded_height_framework.gaussian_theta_transformations
