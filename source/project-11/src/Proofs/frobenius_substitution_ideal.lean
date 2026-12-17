import Proofs.frobenius_weighted_monomial
import Proofs.witt_vector_valuation_rename

section

noncomputable section

namespace multivariate_polynomial_homogeneous.witt_vector_polynomial_bounds

open entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial multivariate_polynomial_homogeneous.graded_ideal_witt_constructions
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_2)

theorem frobenius_component_formula (K : Type) [Field K] (d r : ℕ) (h : MvPolynomial (Fin 2) K)
    (i : Fin d) :
    substitute_two_var_witt_vector_polynomial_bounds_2 K d r h i =
      rename (fun y => (y, i))
        (aeval (![X bounded_height_framework.height_bound_monomial_system.index_type_convenience.a, X bounded_height_framework.height_bound_monomial_system.index_type_convenience.c - X bounded_height_framework.height_bound_monomial_system.index_type_convenience.a]  :
          Fin 2 → MvPolynomial (bounded_height_framework.height_bound_monomial_system.index_type_convenience r) K)
          h) := by
  rw [substitute_two_var_witt_vector_polynomial_bounds_2, comp_aeval_apply]
  exact congrArg (fun f => aeval f h) (funext fun j => by fin_cases j <;> simp)

section section_name_3

variable {p : ℕ} {K : Type} [Field K] {r m : ℕ}

private def frobenius_substitution_pair (K : Type) [Field K] (r : ℕ) : Fin 2 → MvPolynomial (bounded_height_framework.height_bound_monomial_system.index_type_convenience r) K :=
  ![X bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_zero_index_type_convenience ^ r * X bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_two, X bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_one_index_type_convenience ^ r * X
      bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_three]

private theorem frobenius_on_variable_coeff (y : bounded_height_framework.height_bound_monomial_system.index_type_convenience r) :
    map_stab p (constant_dim_single_value r m) K (X y) = (teichm_ller_lift p (constant_dim_single_value r m) K y).coeff 0 ^ p ^ m := by
  rw [map_stab, aeval_X, Nat.add_sub_cancel]

private theorem ev_frobenius_on_variable {ι S : Type} [CommRing S] [Algebra K S] (ζ : witt_vector_family p ι S) (x : ι) :
    ev K (fun _ : ι => m + 1) ζ (map_stab p (fun _ : ι => m + 1) K (X x)) = (ζ x).coeff 0 ^ p ^ m := by
  have : (teichm_ller_lift p (fun _ : ι => m + 1) K x).coeff 0 = X ⟨(x, 0), Nat.succ_pos m⟩ := by
    simp [teichm_ller_lift, WittVector.coeff_mk]
  rw [map_stab, aeval_X, this, map_pow, Nat.add_sub_cancel]
  exact congrArg (· ^ p ^ m) (ev_witt_X_is_coeff (K := K) (dep := fun _ : ι => m + 1) ζ ⟨(x, 0), Nat.succ_pos m⟩)

private theorem ev_frobenius_eq_aeval_substitution [Fact p.Prime] (h : MvPolynomial (Fin 2) K) :
    ev K (const_fin_fun 2 (m + 1)) (pair_of_polynomials_vector p K r m) (map_stab p (const_fin_fun 2 (m + 1)) K h) =
      map_stab p (constant_dim_single_value r m) K (aeval (frobenius_substitution_pair K r) h) := by
  rw [← AlgHom.comp_apply, ← AlgHom.comp_apply]
  congr 1
  refine algHom_ext fun i => ?_
  rw [AlgHom.comp_apply, AlgHom.comp_apply, aeval_X, ev_frobenius_on_variable]
  fin_cases i <;>
    simp only [pair_of_polynomials_vector, frobenius_substitution_pair, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, map_mul, map_pow, frobenius_on_variable_coeff,
      ← WittVector.constantCoeff_apply] <;>
    ring

private theorem frobenius_substitution_in_ideal [Fact p.Prime] (j : Fin 2) :
    map_stab p (constant_dim_single_value r m) K ((![X bounded_height_framework.height_bound_monomial_system.index_type_convenience.a, X bounded_height_framework.height_bound_monomial_system.index_type_convenience.c - X bounded_height_framework.height_bound_monomial_system.index_type_convenience.a] :
             Fin 2 → MvPolynomial (bounded_height_framework.height_bound_monomial_system.index_type_convenience r) K) j) ∈
      weight_le_submodule_graded_ideal_witt_constructions_2 p (constant_dim_single_value r m) K 1 1 := by
  have hj : ((![X bounded_height_framework.height_bound_monomial_system.index_type_convenience.a, X bounded_height_framework.height_bound_monomial_system.index_type_convenience.c - X bounded_height_framework.height_bound_monomial_system.index_type_convenience.a] : Fin 2 →
      MvPolynomial (bounded_height_framework.height_bound_monomial_system.index_type_convenience r) K) j).IsHomogeneous 1 := by
    fin_cases j
    · exact isHomogeneous_X K _
    · exact (isHomogeneous_X K _).sub (isHomogeneous_X K _)
  simpa using homogeneous_poly_in_degree_filtration (p := p) (fun _ => Nat.le_add_left 1 m) hj

private theorem frobenius_substitution_pair_in_ideal [Fact p.Prime] (j : Fin 2) :
    map_stab p (constant_dim_single_value r m) K (frobenius_substitution_pair K r j) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (constant_dim_single_value r m) K 1 ((r : ℝ) + 1) := by
  have hj : (frobenius_substitution_pair K r j).IsHomogeneous (1 * r + 1) := by
    fin_cases j <;> exact ((isHomogeneous_X K _).pow r).mul (isHomogeneous_X K _)
  simpa using homogeneous_poly_in_degree_filtration (p := p) (fun _ => Nat.le_add_left 1 m) hj

private theorem frobenius_aeval_difference_in_ideal [Fact p.Prime] {k : ℕ} (hk : 1 ≤ k)
    (h : MvPolynomial (Fin 2) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) {δ : ℕ} (hh : h.totalDegree ≤ δ) :
    map_stab p (constant_dim_single_value r m) _
               (aeval (![X bounded_height_framework.height_bound_monomial_system.index_type_convenience.a, X bounded_height_framework.height_bound_monomial_system.index_type_convenience.c - X bounded_height_framework.height_bound_monomial_system.index_type_convenience.a] : Fin 2 →
                   MvPolynomial (bounded_height_framework.height_bound_monomial_system.index_type_convenience r) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) h) -
             map_stab p (constant_dim_single_value r m) _ (aeval (frobenius_substitution_pair (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) r) h) ∈
      evaluation_submodule_from_relations p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) r m k * weight_le_submodule_graded_ideal_witt_constructions_2 p (constant_dim_single_value r m) _ 1 (δ * ((r : ℝ) + 1)) := by
  have e₀ : (![X bounded_height_framework.height_bound_monomial_system.index_type_convenience.a, X bounded_height_framework.height_bound_monomial_system.index_type_convenience.c - X bounded_height_framework.height_bound_monomial_system.index_type_convenience.a] 0 : MvPolynomial
      (bounded_height_framework.height_bound_monomial_system.index_type_convenience r) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) - frobenius_substitution_pair (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) r 0 =
      map (Int.castRingHom _) (bounded_height_framework.height_bound_monomial_system.rel r 2) := by
    simp [bounded_height_framework.height_bound_monomial_system.rel, frobenius_substitution_pair]
  have e₁ : (![X bounded_height_framework.height_bound_monomial_system.index_type_convenience.a, X bounded_height_framework.height_bound_monomial_system.index_type_convenience.c - X bounded_height_framework.height_bound_monomial_system.index_type_convenience.a] 1 : MvPolynomial
      (bounded_height_framework.height_bound_monomial_system.index_type_convenience r) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) - frobenius_substitution_pair (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) r 1 =
      map (Int.castRingHom _) (bounded_height_framework.height_bound_monomial_system.rel r 4) + map (Int.castRingHom _) (bounded_height_framework.height_bound_monomial_system.rel r 3) :=
          by
    simp [bounded_height_framework.height_bound_monomial_system.rel, frobenius_substitution_pair]
    ring
  rw [comp_aeval_apply, comp_aeval_apply]
  refine aeval_difference_bounded _ (by positivity) _ _
    (fun j => ball_monotonicity (frobenius_substitution_in_ideal j) (le_add_of_nonneg_left r.cast_nonneg))
    frobenius_substitution_pair_in_ideal (Fin.forall_fin_two.2 ⟨?_, ?_⟩) h δ hh <;>
    refine submodule_mem_weight_zero _ ?_ <;> rw [← map_sub]
  · rw [e₀]
    exact frobenius_image_in_ideal p r m k 2 hk
  · rw [e₁, map_add]
    exact add_mem (frobenius_image_in_ideal p r m k 4 hk)
      (frobenius_image_in_ideal p r m k 3 hk)

private theorem ideal_membership_weighted_bound [Fact p.Prime] {Q : computable_with_exp_bound K (constant_dim_single_value r m)}
    (τ : bounded_height_framework.height_bound_monomial_system.index_type_convenience r → ℝ) (hτ : ∀ x, 0 ≤ τ x) {A B : ℝ}
    (h₁ : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (constant_dim_single_value r m) K (indicator_function_graded_ideal_witt_constructions {bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_two}) A)
    (h₂ : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (constant_dim_single_value r m) K (indicator_function_graded_ideal_witt_constructions {bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_three}) A)
    (h₃ : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (constant_dim_single_value r m) K (indicator_function_graded_ideal_witt_constructions {bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_zero_index_type_convenience}) B)
    (h₄ : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (constant_dim_single_value r m) K (indicator_function_graded_ideal_witt_constructions {bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_one_index_type_convenience}) B)
    (h₅ : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (constant_dim_single_value r m) K (indicator_function_graded_ideal_witt_constructions ({bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_two, bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_three,
        bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_zero_index_type_convenience, bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_one_index_type_convenience}ᶜ)) 0) :
    Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (constant_dim_single_value r m) K τ (τ bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_two * A + τ bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_three * A + τ
        bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_zero_index_type_convenience * B + τ bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_one_index_type_convenience * B) := by
  set S := ∑ y, τ y
  have hS : 0 ≤ S := Finset.sum_nonneg fun y _ => hτ y
  set w : bounded_height_framework.height_bound_monomial_system.index_type_convenience r → ℝ :=
      fun x => τ bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_two * indicator_function_graded_ideal_witt_constructions {bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_two} x + τ bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_three * indicator_function_graded_ideal_witt_constructions {bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_three} x +
    τ bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_zero_index_type_convenience * indicator_function_graded_ideal_witt_constructions {bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_zero_index_type_convenience} x + τ bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_one_index_type_convenience * indicator_function_graded_ideal_witt_constructions {bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_one_index_type_convenience}
        x + S * indicator_function_graded_ideal_witt_constructions {bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_two, bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_three, bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_zero_index_type_convenience, bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_one_index_type_convenience}ᶜ x
    with hw
  have hle : ∀ x, τ x ≤ w x := by
    intro x
    by_cases h : x ∈ ({bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_two, bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_three, bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_zero_index_type_convenience,
        bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_one_index_type_convenience} : Finset (bounded_height_framework.height_bound_monomial_system.index_type_convenience r))
    · simp only [Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with rfl | rfl | rfl | rfl <;> simp [hw, indicator_function_graded_ideal_witt_constructions]
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h
      obtain ⟨h₁, h₂, h₃, h₄⟩ := h
      have hx : τ x ≤ S := Finset.single_le_sum (fun y _ => hτ y) (Finset.mem_univ x)
      simpa [hw, indicator_function_graded_ideal_witt_constructions, h₁, h₂, h₃, h₄] using hx
  refine mem_closed_sublevel_iff.2 fun a ha => (weighted_sum_monotone_in_weights hle a).trans ?_
  have e : field_extension_degree p w a = τ bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_two * field_extension_degree p (indicator_function_graded_ideal_witt_constructions {bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_two}) a + τ
      bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_three * field_extension_degree p (indicator_function_graded_ideal_witt_constructions {bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_three}) a +
      τ bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_zero_index_type_convenience * field_extension_degree p (indicator_function_graded_ideal_witt_constructions {bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_zero_index_type_convenience}) a + τ bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_one_index_type_convenience * field_extension_degree p (indicator_function_graded_ideal_witt_constructions
          {bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_one_index_type_convenience}) a +
      S * field_extension_degree p (indicator_function_graded_ideal_witt_constructions ({bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_two, bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_three, bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_zero_index_type_convenience,
          bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_one_index_type_convenience}ᶜ)) a := by
    simp only [hw, dep_evaluation_formula, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => by ring
  rw [e]
  linarith [mul_le_mul_of_nonneg_left (mem_closed_sublevel_iff.1 h₁ a ha) (hτ bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_two),
    mul_le_mul_of_nonneg_left (mem_closed_sublevel_iff.1 h₂ a ha) (hτ bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_three),
    mul_le_mul_of_nonneg_left (mem_closed_sublevel_iff.1 h₃ a ha) (hτ bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_zero_index_type_convenience),
    mul_le_mul_of_nonneg_left (mem_closed_sublevel_iff.1 h₄ a ha) (hτ bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_one_index_type_convenience),
    mul_le_mul_of_nonneg_left (mem_closed_sublevel_iff.1 h₅ a ha) hS]

private theorem frobenius_component_ideal_membership [Fact p.Prime] (j : Fin 2) :
    valuation_weight_filtration.coeff_in_filter_scaled (graded_ideal_generator p (constant_dim_single_value r m) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (m + 1) Finset.univ) ((r + 1 : ℕ) : ℤ) m
      (pair_of_polynomials_vector p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) r m j) := by
  have hu (y : bounded_height_framework.height_bound_monomial_system.index_type_convenience r) : valuation_weight_filtration.coeff_in_filter_scaled (graded_ideal_generator p (constant_dim_single_value r m) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (m + 1) Finset.univ) 1 m
      (teichm_ller_lift p (constant_dim_single_value r m) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) y) :=
    (graded_ideal_coefficient_property Finset.univ y m).approx_eq_gamma (by simp)
  fin_cases j
  · exact (((hu bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_zero_index_type_convenience).pow r).mul (hu bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_two)).approx_eq_gamma (by push_cast; ring)
  · exact (((hu bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_one_index_type_convenience).pow r).mul (hu bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_three)).approx_eq_gamma (by push_cast; ring)

private theorem evaluation_in_span_module [Fact p.Prime] {s l k : ℕ} (hr : 2 ≤ r)
    (hl : 2 * s + 1 ≤ l) (hp : r ^ 2 < p) (hk : complexity_bound_witt_vector_polynomial_bounds_2 r s l m ≤ k) (τ : bounded_height_framework.height_bound_monomial_system.index_type_convenience r → ℝ)
    (hτ : ∀ x, 0 ≤ τ x) (δ : ℕ) {x : computable_with_exp_bound (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (const_fin_fun 2 (m + 1))}
    (hx : x ∈ span_product_submodule p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) m (r ^ 2) l (8 * (m + 1) ^ 2 : ℕ) s δ) :
    ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (const_fin_fun 2 (m + 1)) (pair_of_polynomials_vector p _ r m) x ∈
      Submodule.span (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (constrained_submodule_set p r s l m k τ) *
        weight_le_submodule_graded_ideal_witt_constructions_2 p (constant_dim_single_value r m) _ 1 (2 * degree_formula_value r s l m + ((r : ℝ) + 1) * δ) := by
  suffices span_product_submodule p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) m (r ^ 2) l (8 * (m + 1) ^ 2 : ℕ) s δ ≤
      (Submodule.span (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (constrained_submodule_set p r s l m k τ) *
        weight_le_submodule_graded_ideal_witt_constructions_2 p (constant_dim_single_value r m) _ 1 (2 * degree_formula_value r s l m + ((r : ℝ) + 1) * δ)).comap
        (ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (const_fin_fun 2 (m + 1)) (pair_of_polynomials_vector p _ r m)).toLinearMap from this hx
  refine Submodule.span_le.2 ?_
  rintro _ ⟨P, hP, A, hA, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_comap, AlgHom.toLinearMap_apply, map_mul]
  obtain ⟨witt_vector_family, hE, h₁, h₂, h₃, h₄, h₅⟩ := main_factorization_theorem_witt_vector_polynomial_bounds_2 p r s l m P hr hl hp hP
  have total_coeff_degree : (r + 1) * (2 * bounded_height_framework.height_bound_monomial_system.spectral_decomposition_core m * (l + s)) ≤ complexity_bound_witt_vector_polynomial_bounds_2 r s l m :=
    Nat.mul_le_mul_right _ (by have := Nat.le_self_pow (by norm_num : 4 ≠ 0) r; omega)
  have h_bound_26 : witt_vector_family ∈ constrained_submodule_set p r s l m k τ :=
    ⟨evaluation_membership_span_ideal p r s l m k P witt_vector_family hr hl hp hk hP hE,
      ball_monotonicity (membership_intersection_poles p r s l m witt_vector_family hr hl h₁ h₂ h₃ h₄ h₅).1
        (by exact_mod_cast total_coeff_degree),
      ideal_membership_weighted_bound τ hτ h₁ h₂ h₃ h₄ h₅⟩
  have hX (y : bounded_height_framework.height_bound_monomial_system.index_type_convenience r) : eval_X_at_element p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) r m y ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (constant_dim_single_value r m) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 1 :=
      by
    unfold eval_X_at_element
    simpa using homogeneous_poly_in_degree_filtration (p := p) (fun _ => Nat.le_add_left 1 m)
      (isHomogeneous_X (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) y)
  have eval_valuation_bound := witt_filtration_valuation_bound.eval_maps_valuation_set (fun _ => le_rfl) (frobenius_component_ideal_membership (r := r)) hA
  rw [hE, mul_assoc, mul_left_comm]
  refine Submodule.mul_mem_mul (Submodule.subset_span h_bound_26)
    (ball_monotonicity (mul_mem_valuation_set_graded_ideal_witt_constructions_2 (pow_mem_valuation_set_graded_ideal_witt_constructions_2 (mul_mem_valuation_set_graded_ideal_witt_constructions_2 (hX _) (hX _)) _) eval_valuation_bound) (le_of_eq ?_))
  push_cast
  ring

end section_name_3

theorem polynomial_eval_in_module (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ)
    (h : MvPolynomial (Fin 2) K) (δ : ℕ) (hh : h.totalDegree ≤ δ) :
    map_stab p (constant_dim_single_value r m) K (aeval (![X bounded_height_framework.height_bound_monomial_system.index_type_convenience.a, X bounded_height_framework.height_bound_monomial_system.index_type_convenience.c - X
             bounded_height_framework.height_bound_monomial_system.index_type_convenience.a] : Fin 2 → MvPolynomial (bounded_height_framework.height_bound_monomial_system.index_type_convenience r) K)
             h) ∈
      weight_le_submodule_graded_ideal_witt_constructions_2 p (constant_dim_single_value r m) K 1 δ := by
  rw [comp_aeval_apply]
  simpa using aeval_in_valued_set zero_le_one _ frobenius_substitution_in_ideal h δ hh

theorem eval_in_span_or_module (p : ℕ) [Fact p.Prime] (r s l m k : ℕ) (hr : 2 ≤ r)
    (hl : 2 * s + 1 ≤ l) (hp : r ^ 2 < p) (hk : complexity_bound_witt_vector_polynomial_bounds_2 r s l m ≤ k) (τ : bounded_height_framework.height_bound_monomial_system.index_type_convenience r → ℝ)
    (hτ : ∀ x, 0 ≤ τ x) (h : MvPolynomial (Fin 2) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (δ : ℕ) (hh : h.totalDegree ≤ δ)
    (h_analytic_at_4 : map_stab p _ (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) h ∈ span_product_submodule p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) m (r ^ 2) l (8 * (m + 1) ^ 2 : ℕ) s δ) :
    map_stab p (constant_dim_single_value r m) _
             (aeval (![X bounded_height_framework.height_bound_monomial_system.index_type_convenience.a, X bounded_height_framework.height_bound_monomial_system.index_type_convenience.c - X bounded_height_framework.height_bound_monomial_system.index_type_convenience.a] : Fin 2 →
                 MvPolynomial (bounded_height_framework.height_bound_monomial_system.index_type_convenience r) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) h) ∈
      Submodule.span _ (constrained_submodule_set p r s l m k τ) *
          weight_le_submodule_graded_ideal_witt_constructions_2 p (constant_dim_single_value r m) _ 1 (2 * degree_formula_value r s l m + ((r : ℝ) + 1) * δ) ⊔
        evaluation_submodule_from_relations p _ r m k * weight_le_submodule_graded_ideal_witt_constructions_2 p (constant_dim_single_value r m) _ 1 (δ * ((r : ℝ) + 1)) := by
  have hk₁ : 1 ≤ k := le_trans (Nat.mul_pos (by positivity) (Nat.mul_pos
    (by unfold bounded_height_framework.height_bound_monomial_system.spectral_decomposition_core; positivity) (by omega))) hk
  have hE := evaluation_in_span_module hr hl hp hk τ hτ δ h_analytic_at_4
  rw [ev_frobenius_eq_aeval_substitution] at hE
  have hsum := add_mem (Submodule.mem_sup_right (frobenius_aeval_difference_in_ideal hk₁ h hh))
    (Submodule.mem_sup_left hE)
  rwa [sub_add_cancel] at hsum

end multivariate_polynomial_homogeneous.witt_vector_polynomial_bounds
