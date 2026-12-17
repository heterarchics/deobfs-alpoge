import Proofs.witt_vector_hensel_lemma
import Proofs.teichmuller_monomial_valuation

noncomputable section
namespace multivariate_polynomial_homogeneous.witt_vector_height_assembly.step_finite_decomposition
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial
  witt_vector_height_assembly.step_finite_decomposition.witt_vector_norm_frobenius
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_2)

private theorem p_adic_eval_degree_bound {p : ℕ} [Fact p.Prime] {γ : Type} {s n : ℕ} (hn : 0 < n)
    (c₀ : γ → algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
    (f : MvPolynomial (γ ⊕ Fin s) ℤ) :
    mv_polynomial_eval_hom_multivariate_polynomial_homogeneous (fun g => (C (c₀ g) : computable_with_exp_bound (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : Fin s => n)) (fun l => X ⟨(l, 0), hn⟩) f ∈
      weight_le_submodule_graded_ideal_witt_constructions_2 p _ (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 (f.totalDegree * ((p : ℝ) / p ^ n)) := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have hq : (0 : ℝ) ≤ (p : ℝ) / p ^ n := (div_pos hp (pow_pos hp n)).le
  refine witt_vector_norm_frobenius.filtered_ring_eval_bound
    (fun e : ℕ => {Q | Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : Fin s => n) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 (e * ((p : ℝ) / p ^ n))})
    (fun a b hab Q hQ => mem_closed_sublevel_iff.2 fun d hd => (mem_closed_sublevel_iff.1 hQ d hd).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hab) hq)) (fun m => ?_)
    (fun e Q Q' hQ hQ' =>
      Submodule.add_mem (weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : Fin s => n) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 (e * ((p : ℝ) / p ^ n))) hQ hQ')
    (fun e e' Q Q' hQ hQ' => ?_) _ (fun i => ?_) f
  · change (m : computable_with_exp_bound (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : Fin s => n) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 (((0 : ℕ) : ℝ) * ((p : ℝ) / p ^ n))
    rw [Nat.cast_zero, zero_mul, ← map_intCast (C : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p →+* computable_with_exp_bound (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : Fin s => n) m]
    exact witt_vector_norm_frobenius.constant_in_valuation_filter _ le_rfl
  · have h := mul_mem_valuation_set_graded_ideal_witt_constructions_2 hQ hQ'
    change Q * Q' ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 (((e + e' : ℕ) : ℝ) * ((p : ℝ) / p ^ n))
    rwa [Nat.cast_add, add_mul]
  · cases i with
    | inl g => exact witt_vector_norm_frobenius.constant_in_valuation_filter _ (by positivity)
    | inr l =>
      change (X ⟨(l, 0), hn⟩ : computable_with_exp_bound (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : Fin s => n) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1
          (((1 : ℕ) : ℝ) * ((p : ℝ) / p ^ n))
      have h := valuation_filtration_witt_vectors.monomial_in_weighted_set_height_and_lattice_definitions p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (η := Fin s) (n := n) ⟨(l, 0), hn⟩
      simpa [monomial_weight] using h

private theorem growth_lower_bound_fifth_power {a : ℕ} {G : ℕ → ℕ} (hG : dominates_tower a G) (b : ℕ) : (b + 1) ^ 5 ≤ G b := by
  refine le_trans ?_ (hG.2 b)
  unfold tower_growth_function_number_field_approximation_and_witt_vectors
  calc (b + 1) ^ 5 ≤ (a + b + 2) ^ 5 := Nat.pow_le_pow_left (by omega) 5
    _ ≤ (a + b + 2) ^ (a + 10) ^ 2 :=
      Nat.pow_le_pow_right (by omega) ((by norm_num : 5 ≤ 10 ^ 2).trans
          (Nat.pow_le_pow_left (by omega) 2))

private theorem iterate_nonnegative {G : ℕ → ℕ} (hG : ∀ b, b ≤ G b) (k b : ℕ) : b ≤ G^[k] b := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => rw [Function.iterate_succ_apply']; exact ih.trans (hG _)

private theorem iterate_pair_lower_bound {a : ℕ} {G G' : ℕ → ℕ} (hS : field_lifting_and_implicit_function a G G') (g c₁ c₂ : ℕ)
    (h₁ : c₁ ≤ G (g + (2 * g + 1))) (h₂ : c₂ ≤ G (1 + g)) :
    (g + 1) * ((g + 1) * ((c₂ + (g + g * c₁)) * g)) ≤ G' g := by
  have hf := growth_lower_bound_fifth_power hS.1
  have hmono := hS.1.1
  have fiber_product_construction : ∀ b, b ≤ G b := by
    intro b
    have h_pow_le_2 : (b + 1) ^ 1 ≤ (b + 1) ^ 5 := Nat.pow_le_pow_right (Nat.succ_pos b) (by norm_num)
    have := hf b
    rw [pow_one] at h_pow_le_2
    omega
  set X := G (g + (2 * g + 1)) with hX
  have h_g_le_x : g ≤ X := le_trans (by omega) (fiber_product_construction (g + (2 * g + 1)))
  have entropy_subadditive_bound : c₂ ≤ X := h₂.trans (hmono (by omega))
  have coefficients_realizable_as_mvpolynomials : (g + 1) * ((g + 1) * ((c₂ + (g + g * c₁)) * g)) ≤ (X + 1) ^ 5 := by
    have e : (X + 1) ^ 3 = (X + (X + X * X)) * X + (X * X + 3 * X + 1) := by ring
    calc (g + 1) * ((g + 1) * ((c₂ + (g + g * c₁)) * g))
        ≤ (X + 1) * ((X + 1) * ((X + (X + X * X)) * X)) := by gcongr
      _ ≤ (X + 1) * ((X + 1) * (X + 1) ^ 3) := by rw [e]; gcongr; exact Nat.le_add_right _ _
      _ = (X + 1) ^ 5 := by ring
  have h3 : g + (2 * g + 1) ≤ G g := by
    have linear_bound_sq : (g + 1) ^ 2 ≤ (g + 1) ^ 5 := Nat.pow_le_pow_right (Nat.succ_pos g) (by norm_num)
    have : g + (2 * g + 1) ≤ (g + 1) ^ 2 := by
      have e : (g + 1) ^ 2 = g * g + 2 * g + 1 := by ring
      have := Nat.le_mul_self g
      omega
    exact this.trans (linear_bound_sq.trans (hf g))
  calc (g + 1) * ((g + 1) * ((c₂ + (g + g * c₁)) * g)) ≤ G X := coefficients_realizable_as_mvpolynomials.trans (hf X)
    _ ≤ G (G (G g)) := hmono (hmono h3)
    _ = G^[3] g := rfl
    _ ≤ G^[6] (G^[3] g) := iterate_nonnegative fiber_product_construction 6 _
    _ = G^[9] g := (Function.iterate_add_apply G 6 3 g).symm
    _ ≤ G' g := hS.2 g

theorem teichmuller_lift_witt_vector_decomposition : witt_vector_norm_frobenius := by
  intro a G G' hS hR γ Φ _ _ s 𝓜 I n g hV hn hna
  obtain ⟨hM, h_cond_2, hB⟩ := hV
  have hg1 : 1 ≤ g := by
    have := hB.1
    simp only [Fintype.card_unit] at this
    omega
  have h_bound_36 := hB.2.1
  have h_wronskian_vanish := hB.2.2.1
  have hb_component := hB.2.2.2.1
  obtain ⟨c₁, hc₁, hR₁⟩ := hR g (2 * g + 1) n hna
  obtain ⟨c₂, hc₂, hR₂⟩ := hR 1 g n hna
  have hbound := iterate_pair_lower_bound hS g c₁ c₂ hc₁ hc₂
  refine ⟨(c₂ + (g + g * c₁)) * g, le_trans ?_ hbound, fun p _ c hc P hP => ?_⟩
  · exact (Nat.le_mul_of_pos_left _ (Nat.succ_pos g)).trans
      (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (Nat.succ_pos g)))
  classical
  obtain ⟨a₀, h_cond_p0_prime, b₀, e₀, e_zero⟩ := h_cond_2
  by_cases hU : Nontrivial (witt_vector_norm_frobenius.adjoin_root_type_witt_vector_hensel_and_norm_balls 𝓜 c)
  swap
  · refine ⟨0, fun _ => Submodule.zero_mem _, fun S _ _ T Θ v existence_special_eigenvector => ?_⟩
    rcases subsingleton_or_nontrivial S with hS' | hS'
    · exact Subsingleton.elim _ _
    obtain ⟨φ, -, -⟩ := witt_vector_norm_frobenius.ring_homomorphism_from_witt_solution 𝓜 c existence_special_eigenvector
    exact absurd φ.domain_nontrivial hU
  obtain ⟨witt_solution_exists, index_pair_four_zero_successor, h_cast_nonneg_4, witt_solution_exists_2⟩ := witt_vector_norm_frobenius.exists_witt_solution 𝓜 c hM hc
  set h_eval_mem := witt_vector_norm_frobenius.witt_vector_of_X 𝓜 c with hTU
  set param_bound_2 := witt_vector_norm_frobenius.witt_vector_map_of_c 𝓜 c with hcU
  set lattice_height_bound := AdjoinRoot.root (witt_vector_norm_frobenius.minimal_polynomial_lift 𝓜 c) with hθ₀
  set D := mv_polynomial_eval_hom_multivariate_polynomial_homogeneous param_bound_2 h_eval_mem 𝓜.dl with hd_def
  have hD : IsUnit D := witt_solution_exists_2.1
  have hD0 : IsUnit (D.coeff 0) := by
    simpa [WittVector.constantCoeff_apply] using hD.map
        (WittVector.constantCoeff (p := p) (R := witt_vector_norm_frobenius.adjoin_root_type_witt_vector_hensel_and_norm_balls 𝓜 c))
  set u : witt_vector_norm_frobenius.adjoin_root_type_witt_vector_hensel_and_norm_balls 𝓜 c := ↑hD0.unit⁻¹ with hu_def
  have h_coeff_mul_inv : D.coeff 0 * u = 1 := hD0.mul_val_inv
  set x : Option (Fin s) → WittVector p (witt_vector_norm_frobenius.adjoin_root_type_witt_vector_hensel_and_norm_balls 𝓜 c) :=
      fun o => o.elim (WittVector.teichmuller p lattice_height_bound) h_eval_mem with hx
  set y : Option (Option (Fin s)) → WittVector p (witt_vector_norm_frobenius.adjoin_root_type_witt_vector_hensel_and_norm_balls 𝓜 c) :=
      fun o => o.elim (WittVector.teichmuller p u) x with hy
  obtain ⟨-, -, -, -, hint, h_remainder_2, h_theta_bound_2, hsub⟩ := valuation_filtration_witt_vectors.witt_vector_property_placeholder p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n _
      (witt_vector_norm_frobenius.adjoin_root_type_witt_vector_hensel_and_norm_balls 𝓜 c) y
  have hTy' : ∀ l, valuation_filtration_witt_vectors.witt_coefficient_membership_valuation_filtration_witt_vectors p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n y 1 (h_eval_mem l) := fun l =>
    valuation_filtration_witt_vectors.one_in_finite_support_ideal (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n y (some (some l))
  have poly_comb_heights : valuation_filtration_witt_vectors.witt_coefficient_membership_valuation_filtration_witt_vectors p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n y 1 (WittVector.teichmuller p lattice_height_bound) :=
    valuation_filtration_witt_vectors.one_in_finite_support_ideal (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n y (some none)
  have h_poly_comb_heights : valuation_filtration_witt_vectors.witt_coefficient_membership_valuation_filtration_witt_vectors p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n y 1 (WittVector.teichmuller p u) :=
    valuation_filtration_witt_vectors.one_in_finite_support_ideal (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n y none
  have aeval_eq_sum_x : valuation_filtration_witt_vectors.witt_coefficient_membership_valuation_filtration_witt_vectors p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n y ((1 : ℕ) : ℝ) (WittVector.teichmuller p lattice_height_bound) := by
    rw [Nat.cast_one]; exact poly_comb_heights
  have huy : valuation_filtration_witt_vectors.witt_coefficient_membership_valuation_filtration_witt_vectors p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n y ((1 : ℕ) : ℝ) (WittVector.teichmuller p u) := by
    rw [Nat.cast_one]; exact h_poly_comb_heights
  have h_smul_eq : ∀ i, valuation_filtration_witt_vectors.witt_coefficient_membership_valuation_filtration_witt_vectors p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n y 1 (param_bound_2 i) := fun i => by
    have h := witt_vector_norm_frobenius.norm_map_algebra_map (n := n) y (c i) 1
    rw [Nat.cast_one] at h
    exact h
  have eval_nonzero_2 : ∀ l, valuation_filtration_witt_vectors.witt_coefficient_membership_valuation_filtration_witt_vectors p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n x 1 (h_eval_mem l) := fun l =>
    valuation_filtration_witt_vectors.one_in_finite_support_ideal (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n x (some l)
  have hcx : ∀ i, valuation_filtration_witt_vectors.witt_coefficient_membership_valuation_filtration_witt_vectors p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n x 1 (param_bound_2 i) := fun i => by
    have h := witt_vector_norm_frobenius.norm_map_algebra_map (n := n) x (c i) 1
    rw [Nat.cast_one] at h
    exact h
  have h_poly_comb : ∀ m : ℤ, valuation_filtration_witt_vectors.witt_coefficient_membership_valuation_filtration_witt_vectors p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n y g (m : WittVector p
      (witt_vector_norm_frobenius.adjoin_root_type_witt_vector_hensel_and_norm_balls 𝓜 c)) := fun m =>
    witt_vector_norm_frobenius.norm_le_monotone (c := 0) (by simpa using hint m) (Nat.zero_le g)
  set valuation_height_diophantine_approximation := 𝓜.W.map (mv_polynomial_eval_hom_multivariate_polynomial_homogeneous param_bound_2 h_eval_mem) with h_int_structure
  have w_integral_x : valuation_height_diophantine_approximation.natDegree ≤ g := Polynomial.natDegree_map_le.trans h_wronskian_vanish.1
  have h_poly_comb_heights_4 : ∀ k, valuation_filtration_witt_vectors.witt_coefficient_membership_valuation_filtration_witt_vectors p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n y ((2 * g + 1 : ℕ) : ℝ) (valuation_height_diophantine_approximation.coeff k) :=
      fun k => by
    rw [h_int_structure, Polynomial.coeff_map]
    exact witt_vector_norm_frobenius.norm_le_monotone (witt_vector_norm_frobenius.norm_mv_polynomial_eval_witt_vector_norm_frobenius y param_bound_2 h_eval_mem h_smul_eq hTy' _ (h_wronskian_vanish.2
        k).1) (by omega)
  have eval_eq_zero_2 : valuation_height_diophantine_approximation.eval witt_solution_exists = 0 := by rw [h_int_structure, Polynomial.eval_map]; exact witt_solution_exists_2.2.1
  have h_t_mem_invariant : ideal_vanishes_at_point_multivariate_polynomial_homogeneous I param_bound_2 := witt_vector_norm_frobenius.avoid_ideal_preserved_under_map (WittVector.map (algebraMap
      (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (witt_vector_norm_frobenius.adjoin_root_type_witt_vector_hensel_and_norm_balls 𝓜 c))) hc
  obtain ⟨-, -, h_valuation_bound_8⟩ := e_zero (WittVector p (witt_vector_norm_frobenius.adjoin_root_type_witt_vector_hensel_and_norm_balls 𝓜 c)) param_bound_2 h_eval_mem witt_solution_exists index_pair_four_zero_successor h_t_mem_invariant witt_solution_exists_2.1
      witt_solution_exists_2.2.1 witt_solution_exists_2.2.2
  have hiff_2 : (index_pair_four_zero_successor e₀).coeff 0 * ((Polynomial.derivative valuation_height_diophantine_approximation).eval witt_solution_exists).coeff 0 = 1 := by
    rw [h_int_structure, Polynomial.derivative_map, Polynomial.eval_map, ← WittVector.mul_coeff_zero]
    change (index_pair_four_zero_successor e₀ * polynomial_eval_via_hom param_bound_2 h_eval_mem witt_solution_exists (Polynomial.derivative 𝓜.W)).coeff 0 = 1
    rw [h_valuation_bound_8, WittVector.one_coeff_zero]
  have h_pos_zero_two : ∀ a' : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ),
      (polynomial_eval_via_hom param_bound_2 h_eval_mem witt_solution_exists a').coeff 0 = (polynomial_eval_via_hom param_bound_2 h_eval_mem
          (WittVector.teichmuller p lattice_height_bound) a').coeff 0 := by
    intro a'
    have e1 := witt_vector_norm_frobenius.map_aeval_eq_aeval WittVector.constantCoeff param_bound_2 h_eval_mem witt_solution_exists a'
    have e2 := witt_vector_norm_frobenius.map_aeval_eq_aeval WittVector.constantCoeff param_bound_2 h_eval_mem (WittVector.teichmuller
        p lattice_height_bound) a'
    simp only [WittVector.constantCoeff_apply] at e1 e2
    rw [e1, e2, h_cast_nonneg_4, WittVector.teichmuller_coeff_zero]
  have h_coeff_zero_5 : (index_pair_four_zero_successor e₀).coeff 0 =
      u * (polynomial_eval_via_hom param_bound_2 h_eval_mem (WittVector.teichmuller p lattice_height_bound) (𝓜.el e₀)).coeff 0 := by
    rw [← h_pos_zero_two, ← witt_solution_exists_2.2.2 e₀, WittVector.mul_coeff_zero, ← mul_assoc, mul_comm u, h_coeff_mul_inv, one_mul]
  have poly_comb_height_bound : valuation_filtration_witt_vectors.witt_coefficient_membership_valuation_filtration_witt_vectors p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n y ((2 * g + 1 : ℕ) : ℝ)
      (WittVector.teichmuller p ((index_pair_four_zero_successor e₀).coeff 0)) := by
    rw [h_coeff_zero_5, map_mul]
    have hz := witt_vector_norm_frobenius.norm_teichmuller (witt_vector_norm_frobenius.norm_composition_bound y param_bound_2 h_eval_mem h_smul_eq
        hTy' (𝓜.el e₀) (hb_component e₀) aeval_eq_sum_x)
    exact witt_vector_norm_frobenius.norm_le_monotone (h_theta_bound_2 _ _ _ _ huy hz) (by omega)
  have h_poly_comb_prop_2 : valuation_filtration_witt_vectors.witt_coefficient_membership_valuation_filtration_witt_vectors p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n y c₁ witt_solution_exists :=
    hR₁ p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (witt_vector_norm_frobenius.adjoin_root_type_witt_vector_hensel_and_norm_balls 𝓜 c) y valuation_height_diophantine_approximation witt_solution_exists ((index_pair_four_zero_successor e₀).coeff 0) w_integral_x h_poly_comb_heights_4 eval_eq_zero_2 hiff_2
      (by rw [h_cast_nonneg_4]; exact witt_vector_norm_frobenius.norm_le_monotone aeval_eq_sum_x (by omega)) poly_comb_height_bound
  set h_derivation : WittVector p (witt_vector_norm_frobenius.adjoin_root_type_witt_vector_hensel_and_norm_balls 𝓜 c) := ↑hD.unit⁻¹ with witt_vector_unit_2
  have h_d_mul_d_inv : D * h_derivation = 1 := hD.mul_val_inv
  have coeff_zero_eq_u : h_derivation.coeff 0 = u := by
    apply hD0.mul_left_cancel
    rw [h_coeff_mul_inv, ← WittVector.mul_coeff_zero, h_d_mul_d_inv, WittVector.one_coeff_zero]
  set q : Polynomial (WittVector p (witt_vector_norm_frobenius.adjoin_root_type_witt_vector_hensel_and_norm_balls 𝓜 c)) := Polynomial.C D * Polynomial.X
      - 1 with hq
  have hq_bound : q.natDegree ≤ 1 := by rw [hq]; compute_degree
  have coeff_characterization : ∀ k, valuation_filtration_witt_vectors.witt_coefficient_membership_valuation_filtration_witt_vectors p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n y g (q.coeff k) := by
    intro k
    have h_d_eq_eval : valuation_filtration_witt_vectors.witt_coefficient_membership_valuation_filtration_witt_vectors p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n y g D := witt_vector_norm_frobenius.norm_mv_polynomial_eval_witt_vector_norm_frobenius y param_bound_2 h_eval_mem h_smul_eq
        hTy' _ h_bound_36.1
    rw [hq, Polynomial.coeff_sub, Polynomial.coeff_C_mul_X, Polynomial.coeff_one, sub_eq_add_neg]
    have hA' : valuation_filtration_witt_vectors.witt_coefficient_membership_valuation_filtration_witt_vectors p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n y g (if k = 1 then D else 0) := by
      split_ifs
      · exact h_d_eq_eval
      · simpa using h_poly_comb 0
    have hB' : valuation_filtration_witt_vectors.witt_coefficient_membership_valuation_filtration_witt_vectors p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n y g (if k = 0 then 1 else 0) := by
      split_ifs
      · simpa using h_poly_comb 1
      · simpa using h_poly_comb 0
    exact (h_remainder_2 g _ _ hA' (h_remainder_2 g _ _ hB' hB').2).1
  have h_eval_zero_3 : q.eval h_derivation = 0 := by simp [hq, h_d_mul_d_inv]
  have h_deriv_coeff : u * ((Polynomial.derivative q).eval h_derivation).coeff 0 = 1 := by
    simp [hq, mul_comm u, h_coeff_mul_inv]
  have h_poly_comb_heights_3 : valuation_filtration_witt_vectors.witt_coefficient_membership_valuation_filtration_witt_vectors p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n y c₂ h_derivation :=
    hR₂ p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (witt_vector_norm_frobenius.adjoin_root_type_witt_vector_hensel_and_norm_balls 𝓜 c) y q h_derivation u hq_bound coeff_characterization h_eval_zero_3 h_deriv_coeff
      (by rw [coeff_zero_eq_u]; exact witt_vector_norm_frobenius.norm_le_monotone huy hg1)
          (witt_vector_norm_frobenius.norm_le_monotone huy hg1)
  have hvy : ∀ f, valuation_filtration_witt_vectors.witt_coefficient_membership_valuation_filtration_witt_vectors p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n y (c₂ + (g + g * c₁) : ℕ) (index_pair_four_zero_successor f) := by
    intro f
    have e : index_pair_four_zero_successor f = h_derivation * polynomial_eval_via_hom param_bound_2 h_eval_mem witt_solution_exists (𝓜.el f) := by
      rw [← witt_solution_exists_2.2.2 f, ← mul_assoc, mul_comm h_derivation, h_d_mul_d_inv, one_mul]
    rw [e]
    exact h_theta_bound_2 _ _ _ _ h_poly_comb_heights_3 (witt_vector_norm_frobenius.norm_composition_bound y param_bound_2 h_eval_mem h_smul_eq hTy' (𝓜.el f) (hb_component f)
        h_poly_comb_prop_2)
  have h_deriv_approx : ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ index_pair_four_zero_successor P ∈ valuation_filtration_witt_vectors.witt_vector_weight_submodule p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n y (((c₂ + (g + g * c₁)) * g : ℕ) :
      ℝ) := by
    rw [Nat.cast_mul]
    exact hsub Φ index_pair_four_zero_successor _ g hvy ⟨P, hP, rfl⟩
  have rep_zero_witness : valuation_filtration_witt_vectors.witt_coefficient_membership_valuation_filtration_witt_vectors p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n x g (WittVector.teichmuller p (D.coeff 0)) :=
    witt_vector_norm_frobenius.norm_teichmuller (witt_vector_norm_frobenius.norm_mv_polynomial_eval_witt_vector_norm_frobenius x param_bound_2 h_eval_mem hcx eval_nonzero_2 _ h_bound_36.1)
  have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat := valuation_filtration_witt_vectors.inverse_teichmuller_submodule_bound_holds p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n (Option (Fin s)) (witt_vector_norm_frobenius.adjoin_root_type_witt_vector_hensel_and_norm_balls 𝓜 c) x
      (D.coeff 0) u g
    ((c₂ + (g + g * c₁)) * g) hn h_coeff_mul_inv rep_zero_witness _ h_deriv_approx
  set ω : Fin 𝓜.W.natDegree → computable_with_exp_bound (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : Fin s => n) := fun k =>
    mv_polynomial_eval_hom_multivariate_polynomial_homogeneous (fun g => (C ((c g).coeff 0) : computable_with_exp_bound (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : Fin s => n))
      (fun l => (X ⟨(l, 0), hn⟩ : computable_with_exp_bound (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : Fin s => n)) (𝓜.W.coeff k) with hω
  have omega_in_witt_submodule : ∀ k, ω k ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 (g * ((p : ℝ) / p ^ n)) := by
    intro k
    have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
    have hq' : (0 : ℝ) ≤ (p : ℝ) / p ^ n := (div_pos hp (pow_pos hp n)).le
    refine mem_closed_sublevel_iff.2 fun d hd => (mem_closed_sublevel_iff.1 (p_adic_eval_degree_bound hn _ _) d hd).trans ?_
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (h_wronskian_vanish.2 k).1) hq'
  have h_ev : ∀ k : ℕ, ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ h_eval_mem (mv_polynomial_eval_hom_multivariate_polynomial_homogeneous
      (fun g => (C ((c g).coeff 0) : computable_with_exp_bound (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : Fin s => n))
        (fun l => (X ⟨(l, 0), hn⟩ : computable_with_exp_bound (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : Fin s => n)) (𝓜.W.coeff k)) =
            mv_polynomial_eval_hom_multivariate_polynomial_homogeneous (witt_vector_norm_frobenius.mv_poly_to_adjoin_root 𝓜 c ∘ witt_vector_norm_frobenius.constant_map c)
                (witt_vector_norm_frobenius.mv_poly_to_adjoin_root 𝓜 c ∘ witt_vector_norm_frobenius.fin_to_mv_poly p s) (𝓜.W.coeff k) := by
    intro k
    rw [← AlgHom.coe_toRingHom, witt_vector_norm_frobenius.map_rename_eq_rename_map]
    have e1 : ((ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
        (fun _ : Fin s => n) h_eval_mem : computable_with_exp_bound (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : Fin s => n) →+* witt_vector_norm_frobenius.adjoin_root_type_witt_vector_hensel_and_norm_balls 𝓜 c) ∘
        fun g => (C ((c g).coeff 0) : computable_with_exp_bound (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : Fin s => n)) =
            witt_vector_norm_frobenius.mv_poly_to_adjoin_root 𝓜 c ∘ witt_vector_norm_frobenius.constant_map c := by
      funext i; simp [witt_vector_norm_frobenius.constant_map, witt_vector_norm_frobenius.coeff_C_eq_algebraMap]
    have e2 : ((ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
        (fun _ : Fin s => n) h_eval_mem : computable_with_exp_bound (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : Fin s => n) →+* witt_vector_norm_frobenius.adjoin_root_type_witt_vector_hensel_and_norm_balls 𝓜 c) ∘
        fun l => (X ⟨(l, 0), hn⟩ : computable_with_exp_bound (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : Fin s => n)) =
            witt_vector_norm_frobenius.mv_poly_to_adjoin_root 𝓜 c ∘ witt_vector_norm_frobenius.fin_to_mv_poly p s := by
      funext l
      simp [ev, h_eval_mem, witt_vector_norm_frobenius.witt_vector_of_X, witt_vector_norm_frobenius.fin_to_mv_poly]
      exact MvPolynomial.aeval_X _ _
    rw [e1, e2]
  have hθ : lattice_height_bound ^ 𝓜.W.natDegree = -∑ k : Fin 𝓜.W.natDegree, ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ h_eval_mem (ω k) * lattice_height_bound ^ (k : ℕ) := by
    have h0 := witt_vector_norm_frobenius.w_poly_eval_zero 𝓜 c
    rw [polynomial_eval_via_hom, Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ,
        𝓜.monic.1.coeff_natDegree,
      map_one, one_mul] at h0
    simp only [hω, h_ev]
    rw [← Finset.sum_range
        (fun k => mv_polynomial_eval_hom_multivariate_polynomial_homogeneous (witt_vector_norm_frobenius.mv_poly_to_adjoin_root 𝓜 c ∘ witt_vector_norm_frobenius.constant_map c)
            (witt_vector_norm_frobenius.mv_poly_to_adjoin_root 𝓜 c ∘ witt_vector_norm_frobenius.fin_to_mv_poly p s)
      (𝓜.W.coeff k) * lattice_height_bound ^ k)]
    linear_combination h0
  obtain ⟨A, hA, h_a_2⟩ := witt_vector_norm_frobenius.teichmuller_valuation_bound_witt_vector_norm_frobenius ω omega_in_witt_submodule hθ nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat
  refine ⟨A, fun j => mem_closed_sublevel_iff.2 fun d hd => (mem_closed_sublevel_iff.1 (hA j) d hd).trans ?_,
      fun S _ _ T Θ v existence_special_eigenvector => ?_⟩
  · have h := hbound
    have h' : ((g : ℝ) + 1) * (((g + 1) * ((c₂ + (g + g * c₁)) * g) : ℕ) : ℝ) ≤ (G' g : ℝ) := by
      exact_mod_cast h
    exact h'
  rcases subsingleton_or_nontrivial S with hS' | hS'
  · exact Subsingleton.elim _ _
  have : CharP S p := witt_vector_norm_frobenius.charP_of_ring_map (algebraMap (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S)
  obtain ⟨φ, hφ, h_comp_eq_aeval⟩ := witt_vector_norm_frobenius.ring_homomorphism_from_witt_solution 𝓜 c existence_special_eigenvector
  set cS : γ → WittVector p S := fun g => WittVector.map (algebraMap (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S) (c g) with imag_lower_bound
  have hf : ∀ k, φ (algebraMap (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (witt_vector_norm_frobenius.adjoin_root_type_witt_vector_hensel_and_norm_balls 𝓜 c) k) = algebraMap (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S k :=
      fun k => by
    rw [← witt_vector_norm_frobenius.coeff_C_eq_algebraMap, hφ, eval₂_C]
  have hP' : WittVector.map φ ∘ param_bound_2 = cS := by
    funext g; ext j; simp [param_bound_2, witt_vector_norm_frobenius.witt_vector_map_of_c, cS, WittVector.map_coeff, hf]
  have hC : WittVector.map φ ∘ h_eval_mem = T := by
    funext i; ext j; simp [h_eval_mem, witt_vector_norm_frobenius.witt_vector_of_X, WittVector.map_coeff, hφ]
  have hS2 := witt_vector_norm_frobenius.witt_system_preserved_under_map 𝓜 (WittVector.map φ) witt_solution_exists_2
  rw [hP', hC] at hS2
  have hΘ : WittVector.map φ witt_solution_exists = Θ := by
    refine witt_vector_norm_frobenius.hensel_lemma_witt_vectors (𝓜.W.map (mv_polynomial_eval_hom_multivariate_polynomial_homogeneous cS T)) ?_ ?_ ?_ ?_
    · rw [Polynomial.eval_map]; exact existence_special_eigenvector.2.1
    · rw [Polynomial.eval_map]; exact hS2.2.1
    · rw [WittVector.map_coeff, h_cast_nonneg_4, h_comp_eq_aeval]
    · rw [Polynomial.derivative_map, Polynomial.eval_map]
      have h_inv_in_s : ideal_vanishes_at_point_multivariate_polynomial_homogeneous I cS := witt_vector_norm_frobenius.avoid_ideal_preserved_under_map (WittVector.map
          (algebraMap (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S)) hc
      exact ((hM (WittVector p S) cS T Θ v h_inv_in_s existence_special_eigenvector.1 existence_special_eigenvector.2.1 existence_special_eigenvector.2.2).1).map
        WittVector.constantCoeff
  have boolean_component_weight : (fun f => WittVector.map φ (index_pair_four_zero_successor f)) = v := by
    funext f
    apply existence_special_eigenvector.1.mul_left_cancel
    rw [existence_special_eigenvector.2.2 f]
    have := hS2.2.2 f
    rw [hΘ] at this
    exact this
  have hD' : φ (D.coeff 0) = (mv_polynomial_eval_hom_multivariate_polynomial_homogeneous cS T 𝓜.dl).coeff 0 := by
    rw [← WittVector.map_coeff, hd_def, witt_vector_norm_frobenius.map_rename_eq_rename_map, hP', hC]
  have key := congrArg φ h_a_2
  simp only [map_mul, map_pow, map_sum] at key
  rw [hD', h_comp_eq_aeval, ← witt_vector_norm_frobenius.ev_witt_map_commutes φ hf index_pair_four_zero_successor P, boolean_component_weight] at key
  simp only [← witt_vector_norm_frobenius.ev_witt_map_commutes φ hf h_eval_mem, show
      (fun l => WittVector.map φ (h_eval_mem l)) = T from hC] at key
  exact key

end multivariate_polynomial_homogeneous.witt_vector_height_assembly.step_finite_decomposition
