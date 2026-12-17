import Mathlib
import Proofs.roth_type_s_unit_equation
import Proofs.annihilator_submodule_monomials
import Proofs.log_height_invariance
import Proofs.place_height_bounds
import Proofs.algebraic_number_log_height
import Proofs.vandermonde_det_frobenius_bounds
import Proofs.euler_phi_bounds
import Proofs.dirichlet_approx_height

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace roth_type_height_bounds.least_value_vanishing

noncomputable section

theorem log_height_sum_bound_height_function_axioms {K : Type} [Field K] [NumberField K] {ι : Type} [Fintype ι] (ξ : ι → K) :
    Height.logHeight (elliptic_torsion_conjecture.G.extend_with_one ξ) ≤ ∑ i, Height.logHeight₁ (ξ i) := by
  classical
  have hx : ∀ a : ι, (![ξ a, 1] : Fin 2 → K) ≠ 0 := fun a h => by simpa using congrFun h 1
  have h_log_height_3 := Height.logHeight_fun_prod_eq (x := fun a : ι => (![ξ a, 1] : Fin 2 → K)) hx
  let f : Option ι → (ι → Fin 2) := fun o => o.elim (fun _ => 1) (fun i a => if a = i then 0 else 1)
  have hcomp : elliptic_torsion_conjecture.G.extend_with_one ξ =
      (fun I : ι → Fin 2 => ∏ a, (fun a : ι => (![ξ a, 1] : Fin 2 → K)) a (I a)) ∘ f := by
    funext o
    cases o with
    | none => simp [elliptic_torsion_conjecture.G.extend_with_one, f]
    | some i => simp [elliptic_torsion_conjecture.G.extend_with_one, f, apply_ite, Finset.prod_ite_eq']
  rw [hcomp]
  calc _ ≤ _ := Height.logHeight_comp_le f _
    _ = ∑ a, Height.logHeight ((fun a : ι => (![ξ a, 1] : Fin 2 → K)) a) := h_log_height_3
    _ = ∑ a, Height.logHeight₁ (ξ a) := by simp [Height.logHeight₁_eq_logHeight]

theorem height_function_axioms_holds_height_function_axioms : roth_type_height_bounds.completion_graph_closure := by
  intro F _ _ _
  classical
  let φ : F →ₐ[ℚ] ℂ := IsAlgClosed.lift
  have hφ : ∀ x : F, elliptic_torsion_conjecture.weighted_sum_sieve_parameters_and_approximation (φ x) = elliptic_torsion_conjecture.weighted_sum_sieve_parameters_and_approximation x := fun x => elliptic_torsion_conjecture.G.absolute_value_ring_hom_invariant_proof F ℂ (φ : F →+* ℂ) x
  have halg : ∀ x : F, IsAlgebraic ℚ (φ x) := fun x => (Algebra.IsAlgebraic.isAlgebraic x).algHom φ
  obtain ⟨height_axiom_2, h_height_bound_24, h_height_bound_32, -, -, -⟩ := ideal_geometry_conjectures.height_diophantine_ideal_bounds.height_axioms_conjunction_unconditional
  have weighted_sum_zero : elliptic_torsion_conjecture.weighted_sum_sieve_parameters_and_approximation (1 : ℂ) = 0 := by
    have h := h_height_bound_32 1 2 isAlgebraic_one
    rw [one_zpow] at h
    norm_num at h
    linarith
  have h_weighted_sum_zero : elliptic_torsion_conjecture.weighted_sum_sieve_parameters_and_approximation (-1 : ℂ) = 0 := by
    have h := h_height_bound_32 (-1) 2 (by simpa using halg (-1))
    have e : ((-1 : ℂ) ^ (2 : ℤ)) = 1 := by norm_num
    rw [e, weighted_sum_zero] at h
    norm_num at h
    linarith
  have h_eval_mem_2 : elliptic_torsion_conjecture.weighted_sum_sieve_parameters_and_approximation (1 : F) = 0 := by rw [← hφ, map_one, weighted_sum_zero]
  have hmul : ∀ u v : F, elliptic_torsion_conjecture.weighted_sum_sieve_parameters_and_approximation (u * v) ≤ elliptic_torsion_conjecture.weighted_sum_sieve_parameters_and_approximation u + elliptic_torsion_conjecture.weighted_sum_sieve_parameters_and_approximation v := by
    intro u v
    have h := height_axiom_2 (φ u) (φ v) (halg u) (halg v)
    rw [← map_mul, hφ, hφ, hφ] at h
    exact h
  have house_pow_le_pow_house : ∀ (u : F) (r : ℤ), elliptic_torsion_conjecture.weighted_sum_sieve_parameters_and_approximation (u ^ r) = |(r : ℝ)| * elliptic_torsion_conjecture.weighted_sum_sieve_parameters_and_approximation u := by
    intro u r
    have h := h_height_bound_32 (φ u) r (halg u)
    rw [← map_zpow₀, hφ, hφ] at h
    exact h
  have hnn : ∀ x : F, 0 ≤ elliptic_torsion_conjecture.weighted_sum_sieve_parameters_and_approximation x := fun x => ideal_geometry_conjectures.height_diophantine_ideal_bounds.dirichlet_exponent_height_dependence.height_nonneg_dirichlet_exponent_height_dependence x
  have H_product_rule : ∀ {ι : Type} (s : Finset ι) (g : ι → F),
      elliptic_torsion_conjecture.weighted_sum_sieve_parameters_and_approximation (∏ i ∈ s, g i) ≤ ∑ i ∈ s, elliptic_torsion_conjecture.weighted_sum_sieve_parameters_and_approximation (g i) := by
    intro ι s g
    induction s using Finset.induction_on with
    | empty => simp [h_eval_mem_2]
    | insert j s hj ih =>
      rw [Finset.prod_insert hj, Finset.sum_insert hj]
      exact le_trans (hmul _ _) (by linarith)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u v
    refine ⟨hnn u, hmul u v, ?_, ?_, house_pow_le_pow_house u⟩
    · have e2 : elliptic_torsion_conjecture.weighted_sum_sieve_parameters_and_approximation ((φ v)⁻¹) = elliptic_torsion_conjecture.weighted_sum_sieve_parameters_and_approximation v := by
        have h := h_height_bound_32 (φ v) (-1) (halg v)
        rw [zpow_neg_one] at h
        rw [h, hφ]
        norm_num
      have h := height_axiom_2 (φ u) ((φ v)⁻¹) (halg u) (by rw [← map_inv₀]; exact halg v⁻¹)
      rw [e2, hφ, ← map_inv₀, ← map_mul, hφ, ← div_eq_mul_inv] at h
      exact h
    · have h := h_height_bound_24 (φ u) (-1) (halg u) (by simpa using halg (-1))
      have e : φ u + -1 = φ (u - 1) := by simp [sub_eq_add_neg]
      rw [e, hφ, hφ, h_weighted_sum_zero] at h
      have := Real.log_two_lt_d9
      linarith
  · intro ι _ y G
    let K : IntermediateField ℚ F := IntermediateField.adjoin ℚ (Set.range y)
    haveI : FiniteDimensional ℚ K := IntermediateField.finiteDimensional_adjoin
      (fun x _ => (Algebra.IsAlgebraic.isAlgebraic x).isIntegral)
    haveI : NumberField K := {}
    let ξ : ι → K := fun i => ⟨y i, IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩⟩
    have h_aeval_eq_7 : y = algebraMap K F ∘ ξ := rfl
    have hd : (0 : ℝ) < (Module.finrank ℚ K : ℝ) := by
      have := Module.finrank_pos (R := ℚ) (M := K); exact_mod_cast this
    have homogeneous_form_eval_diophantine_approximation_main_2 : elliptic_torsion_conjecture.weighted_sum_sieve_parameters_and_approximation (MvPolynomial.aeval y G) = elliptic_torsion_conjecture.weighted_sum_sieve_parameters_and_approximation (MvPolynomial.aeval ξ G) := by
      rw [h_aeval_eq_7, MvPolynomial.aeval_algebraMap_apply]
      exact elliptic_torsion_conjecture.G.absolute_value_ring_hom_invariant_proof K F (algebraMap K F) _
    have hξ : ∀ i, elliptic_torsion_conjecture.weighted_sum_sieve_parameters_and_approximation (ξ i) = elliptic_torsion_conjecture.weighted_sum_sieve_parameters_and_approximation (y i) := fun i =>
      (elliptic_torsion_conjecture.G.absolute_value_ring_hom_invariant_proof K F (algebraMap K F) (ξ i)).symm
    have h_derivation_bounds := elliptic_torsion_conjecture.G.height_bound_polynomial_evaluation_height_bounds_and_derivations_2 K ι G ξ
    rw [elliptic_torsion_conjecture.G.log_height_degree_scaling_proof K] at h_derivation_bounds
    have hpj := log_height_sum_bound_height_function_axioms ξ
    have hsum : ∑ i, Height.logHeight₁ (ξ i) = (Module.finrank ℚ K : ℝ) * roth_type_height_bounds.mackey_prime_characteristic y := by
      unfold roth_type_height_bounds.mackey_prime_characteristic
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [elliptic_torsion_conjecture.G.log_height_degree_scaling_proof K, hξ]
    have nonvanishing_log_representation : Real.log (elliptic_torsion_conjecture.G.mv_polynomial_l1_norm_height_bounds_and_derivations G : ℝ) ≤ (elliptic_torsion_conjecture.G.mv_polynomial_l1_norm_height_bounds_and_derivations G : ℝ) :=
      Real.log_le_self (Nat.cast_nonneg _)
    have total_coeff_degree : (0 : ℝ) ≤ (G.totalDegree : ℝ) := Nat.cast_nonneg _
    rw [homogeneous_form_eval_diophantine_approximation_main_2]
    have h1 : (Module.finrank ℚ K : ℝ) * elliptic_torsion_conjecture.weighted_sum_sieve_parameters_and_approximation (MvPolynomial.aeval ξ G) ≤
        (Module.finrank ℚ K : ℝ) * ((G.totalDegree : ℝ) * roth_type_height_bounds.mackey_prime_characteristic y + (elliptic_torsion_conjecture.G.mv_polynomial_l1_norm_height_bounds_and_derivations G : ℝ)) := by
      have h2 : (G.totalDegree : ℝ) * Height.logHeight (elliptic_torsion_conjecture.G.extend_with_one ξ) ≤
          (G.totalDegree : ℝ) * ((Module.finrank ℚ K : ℝ) * roth_type_height_bounds.mackey_prime_characteristic y) := by
        rw [← hsum]; exact mul_le_mul_of_nonneg_left hpj total_coeff_degree
      have h3 : (Module.finrank ℚ K : ℝ) * Real.log (elliptic_torsion_conjecture.G.mv_polynomial_l1_norm_height_bounds_and_derivations G : ℝ) ≤
          (Module.finrank ℚ K : ℝ) * (elliptic_torsion_conjecture.G.mv_polynomial_l1_norm_height_bounds_and_derivations G : ℝ) :=
        mul_le_mul_of_nonneg_left nonvanishing_log_representation hd.le
      nlinarith
    exact le_of_mul_le_mul_left h1 hd
  · intro ι _ y a T ha
    unfold roth_type_height_bounds.basis_product roth_type_height_bounds.mackey_prime_characteristic
    calc elliptic_torsion_conjecture.weighted_sum_sieve_parameters_and_approximation (∏ i, y i ^ a i) ≤ ∑ i, elliptic_torsion_conjecture.weighted_sum_sieve_parameters_and_approximation (y i ^ a i) := H_product_rule _ _
      _ = ∑ i, |(a i : ℝ)| * elliptic_torsion_conjecture.weighted_sum_sieve_parameters_and_approximation (y i) := Finset.sum_congr rfl fun i _ => house_pow_le_pow_house _ _
      _ ≤ ∑ i, T * elliptic_torsion_conjecture.weighted_sum_sieve_parameters_and_approximation (y i) :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (ha i) (hnn _)
      _ = T * ∑ i, elliptic_torsion_conjecture.weighted_sum_sieve_parameters_and_approximation (y i) := (Finset.mul_sum _ _ _).symm
  · intro n y a H Q hy h_witness_19 ha0 imaginary_part_inequality hQ
    let P : Fin 0 ⊕ Fin n → ℂ := fun s => Sum.elim (fun i : Fin 0 => Fin.elim0 i) (fun j => φ (y j)) s
    have h_coset_prop : ∀ j, P (Sum.inr j) = φ (y j) := fun j => rfl
    have h_y_exists_6 : ∀ b : Fin n → ℤ, ideal_geometry_conjectures.monomial_product_ideal_geometry_conjectures b P = φ (roth_type_height_bounds.basis_product b y) := by
      intro b
      unfold ideal_geometry_conjectures.monomial_product_ideal_geometry_conjectures roth_type_height_bounds.basis_product
      rw [map_prod]
      exact Finset.prod_congr rfl fun j _ => by rw [h_coset_prop, map_zpow₀]
    have hP0 : ∀ j, P (Sum.inr j) ≠ 0 := fun j => by
      rw [h_coset_prop]; exact (map_ne_zero φ).mpr (hy j)
    have h_hypothesis_3 : ∀ j, IsAlgebraic ℚ (P (Sum.inr j)) := fun j => by rw [h_coset_prop]; exact halg _
    have h_height_bound_23 : ∀ j, elliptic_torsion_conjecture.weighted_sum_sieve_parameters_and_approximation (P (Sum.inr j)) ≤ H := fun j => by rw [h_coset_prop, hφ]; exact h_witness_19 j
    have hPa : ideal_geometry_conjectures.monomial_product_ideal_geometry_conjectures a P = 1 := by rw [h_y_exists_6, imaginary_part_inequality, map_one]
    refine ⟨?_, ?_⟩
    · obtain ⟨b, corollary_Q, h_b_ne_zero_2, hbz, -, b_is_homogeneous⟩ :=
        ideal_geometry_conjectures.height_diophantine_ideal_bounds.dirichlet_exponent_height_dependence.exists_small_alternate_exponent_vector_dirichlet_exponent_height_dependence 0 n P a H Q hP0 h_hypothesis_3 h_height_bound_23 ha0 hPa hQ
      refine ⟨b, corollary_Q, h_b_ne_zero_2, hbz, ?_⟩
      rw [h_y_exists_6, hφ] at b_is_homogeneous
      exact b_is_homogeneous
    · intro h_card_bound_7
      let K : IntermediateField ℚ F := IntermediateField.adjoin ℚ (Set.range y)
      haveI : FiniteDimensional ℚ K := IntermediateField.finiteDimensional_adjoin
        (fun x _ => (Algebra.IsAlgebraic.isAlgebraic x).isIntegral)
      let K' : IntermediateField ℚ ℂ := K.map φ
      let eK : K ≃ₐ[ℚ] K' := IntermediateField.equivMap K φ
      haveI : FiniteDimensional ℚ K' := LinearEquiv.finiteDimensional eK.toLinearEquiv
      have hr : Module.finrank ℚ K' = roth_type_height_bounds.digit_weighted_with_piecewise_gamma y := (LinearEquiv.finrank_eq eK.toLinearEquiv).symm
      have h_intro_var_61 : ∀ j, P (Sum.inr j) ∈ K' := fun j => by
        rw [h_coset_prop]
        exact ⟨y j, IntermediateField.subset_adjoin ℚ _ ⟨j, rfl⟩, rfl⟩
      obtain ⟨c, hc0, hc1, hcb, hcz, -⟩ :=
        ideal_geometry_conjectures.height_diophantine_ideal_bounds.dirichlet_exponent_height_dependence.integral_dependence_implies_bounded_exponent_vector_monic_polynomial_roots_and_decay ideal_geometry_conjectures.height_diophantine_ideal_bounds.period_domain_axiom_holds_matrix_quadratic_form_bounds ideal_geometry_conjectures.height_diophantine_ideal_bounds.helper_lemma 0 n P a H Q (roth_type_height_bounds.digit_weighted_with_piecewise_gamma y) K'
          inferInstance hr.le h_intro_var_61 hP0 h_height_bound_23 ha0 hPa hQ h_card_bound_7
      refine ⟨c, hc0, ?_, hcb, hcz⟩
      rw [h_y_exists_6] at hc1
      exact φ.toRingHom.injective (by simpa using hc1)

end

end roth_type_height_bounds.least_value_vanishing
