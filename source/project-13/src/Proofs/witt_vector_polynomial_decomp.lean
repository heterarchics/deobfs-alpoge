import Proofs.witt_vector_hensel
import Proofs.witt_vector_frobenius_10

section

noncomputable section
namespace bounded_height_framework.V.four_distinct_indices
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.graded_valuation_witt_vectors
  bounded_height_framework.V.four_distinct_indices.witt_vector_norm_frobenius
open bounded_height_framework.height_bound_implications.Core (auxiliary_structure_system_frame)
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_2)

private theorem mv_poly_degree_bound_number_field_approximation_and_witt_vectors {p : ℕ} [Fact p.Prime] {γ : Type} {s n : ℕ} (hn : 0 < n)
    (c₀ : γ → algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
    (f : MvPolynomial (γ ⊕ Fin s) ℤ) :
    eval_split_vars_hom (fun g => (C (c₀ g) : computable_with_exp_bound (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : Fin s => n)) (fun l => X ⟨(l, 0), hn⟩) f ∈
      weight_le_submodule_graded_ideal_witt_constructions_2 p _ (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 (f.totalDegree * ((p : ℝ) / p ^ n)) := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have hq : (0 : ℝ) ≤ (p : ℝ) / p ^ n := (div_pos hp (pow_pos hp n)).le
  refine filtered_ring_eval_bound
    (fun e : ℕ => {Q | Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : Fin s => n) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 (e * ((p : ℝ) / p ^ n))})
    (fun a b hab Q hQ => mem_closed_sublevel_iff.2 fun d hd => (mem_closed_sublevel_iff.1 hQ d hd).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hab) hq)) (fun m => ?_)
    (fun e Q Q' hQ hQ' =>
      Submodule.add_mem (weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : Fin s => n) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 (e * ((p : ℝ) / p ^ n))) hQ hQ')
    (fun e e' Q Q' hQ hQ' => ?_) _ (fun i => ?_) f
  · change (m : computable_with_exp_bound (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : Fin s => n) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 (((0 : ℕ) : ℝ) * ((p : ℝ) / p ^ n))
    rw [Nat.cast_zero, zero_mul, ← map_intCast (C : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p →+* computable_with_exp_bound (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : Fin s => n) m]
    exact constant_witt_in_ball _ le_rfl
  · have h := mul_mem_valuation_set_graded_ideal_witt_constructions_2 hQ hQ'
    change Q * Q' ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 (((e + e' : ℕ) : ℝ) * ((p : ℝ) / p ^ n))
    rwa [Nat.cast_add, add_mul]
  · cases i with
    | inl g => exact constant_witt_in_ball _ (by positivity)
    | inr l =>
      change (X ⟨(l, 0), hn⟩ : computable_with_exp_bound (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : Fin s => n) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1
          (((1 : ℕ) : ℝ) * ((p : ℝ) / p ^ n))
      have h := auxiliary_decomposition_data_height_bound_specialization.membership_upper_ball p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n (η := Fin s) ⟨(l, 0), hn⟩
      simpa [monomial_weight] using h

private theorem power_inequality_J {a : ℕ} {G : ℕ → ℕ} (hG : dominates_tower a G) (b : ℕ) : (b + 1) ^ 5 ≤ G b := by
  refine le_trans ?_ (hG.2 b)
  unfold tower_growth_function_number_field_approximation_and_witt_vectors
  calc (b + 1) ^ 5 ≤ (a + b + 2) ^ 5 := Nat.pow_le_pow_left (by omega) 5
    _ ≤ (a + b + 2) ^ (a + 10) ^ 2 :=
      Nat.pow_le_pow_right (by omega) ((by norm_num : 5 ≤ 10 ^ 2).trans
          (Nat.pow_le_pow_left (by omega) 2))

private theorem iterate_grow_increasing {G : ℕ → ℕ} (hG : ∀ b, b ≤ G b) (k b : ℕ) : b ≤ G^[k] b := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => rw [Function.iterate_succ_apply']; exact ih.trans (hG _)

private theorem iterate_pair_lower_bound {a : ℕ} {G G' : ℕ → ℕ} (hS : field_lifting_and_implicit_function a G G') (g c₁ c₂ : ℕ)
    (h₁ : c₁ ≤ G (g + (2 * g + 1))) (h₂ : c₂ ≤ G (1 + g)) :
    (g + 1) * ((g + 1) * ((c₂ + (g + g * c₁)) * g)) ≤ G' g := by
  have hf := power_inequality_J hS.1
  have hmono := hS.1.1
  have fiber_product_construction : ∀ b, b ≤ G b := by
    intro b
    have h_pow_le_3 : (b + 1) ^ 1 ≤ (b + 1) ^ 5 := Nat.pow_le_pow_right (Nat.succ_pos b) (by norm_num)
    have := hf b
    rw [pow_one] at h_pow_le_3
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
    _ ≤ G^[6] (G^[3] g) := iterate_grow_increasing fiber_product_construction 6 _
    _ = G^[9] g := (Function.iterate_add_apply G 6 3 g).symm
    _ ≤ G' g := hS.2 g

theorem witt_vector_polynomial_decomposition_number_field_approximation_and_witt_vectors_3 : witt_vector_norm_frobenius := by
  intro a G G' hS hR γ Φ _ _ s 𝓜 I n g hV hn hna
  obtain ⟨hM, h_cond, hB⟩ := hV
  have hg1 : 1 ≤ g := by
    have := hB.1
    simp only [Fintype.card_unit] at this
    omega
  have h_bound_30 := hB.2.1
  have h_wronskian_vanish := hB.2.2.1
  have hb_component := hB.2.2.2.1
  obtain ⟨c₁, hc₁, hR₁⟩ := hR g (2 * g + 1) n hna
  obtain ⟨c₂, hc₂, hR₂⟩ := hR 1 g n hna
  have hbound := iterate_pair_lower_bound hS g c₁ c₂ hc₁ hc₂
  refine ⟨(c₂ + (g + g * c₁)) * g, le_trans ?_ hbound, fun p _ c hc P hP => ?_⟩
  · exact (Nat.le_mul_of_pos_left _ (Nat.succ_pos g)).trans
      (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (Nat.succ_pos g)))
  classical
  obtain ⟨a₀, h_cond_p0_prime, b₀, e₀, e_zero⟩ := h_cond
  by_cases hU : Nontrivial (adjoin_root_type_witt_vector_hensel_and_norm_balls 𝓜 c)
  swap
  · refine ⟨0, fun _ => Submodule.zero_mem _, fun S _ _ T Θ v existence_special_eigenvector => ?_⟩
    rcases subsingleton_or_nontrivial S with hS' | hS'
    · exact Subsingleton.elim _ _
    obtain ⟨φ, -, -⟩ := witt_vector_adjoin_root_evaluation 𝓜 c existence_special_eigenvector
    exact absurd φ.domain_nontrivial hU
  obtain ⟨witt_solution_exists, index_pair_four_zero_successor, h_cast_nonneg_2, witt_solution_exists_2⟩ := existence_witt_solution 𝓜 c hM hc
  set h_eval_mem := witt_vector_of_X 𝓜 c with hTU
  set param_bound := witt_vector_map_of_c 𝓜 c with hcU
  set lattice_height_bound := AdjoinRoot.root (mapped_witt_polynomial 𝓜 c) with hθ₀
  set D := eval_split_vars_hom param_bound h_eval_mem 𝓜.dl with hd_def
  have hD : IsUnit D := witt_solution_exists_2.1
  have hD0 : IsUnit (D.coeff 0) := by
    simpa [WittVector.constantCoeff_apply] using hD.map
        (WittVector.constantCoeff (p := p) (R := adjoin_root_type_witt_vector_hensel_and_norm_balls 𝓜 c))
  set u : adjoin_root_type_witt_vector_hensel_and_norm_balls 𝓜 c := ↑hD0.unit⁻¹ with hu_def
  have h_coeff_mul_inv : D.coeff 0 * u = 1 := hD0.mul_val_inv
  set x : Option (Fin s) → WittVector p (adjoin_root_type_witt_vector_hensel_and_norm_balls 𝓜 c) :=
      fun o => o.elim (WittVector.teichmuller p lattice_height_bound) h_eval_mem with hx
  set y : Option (Option (Fin s)) → WittVector p (adjoin_root_type_witt_vector_hensel_and_norm_balls 𝓜 c) :=
      fun o => o.elim (WittVector.teichmuller p u) x with hy
  obtain ⟨-, -, -, -, hint, h_remainder_2, h_theta_bound_6, hsub⟩ := auxiliary_decomposition_data_height_bound_specialization.witt_structural_valuation_property p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n _ (adjoin_root_type_witt_vector_hensel_and_norm_balls 𝓜 c) y
  have hTy' : ∀ l, auxiliary_decomposition_data_height_bound_specialization.coeff_bound_witt_vector_valuation_filtration_2 p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n y 1 (h_eval_mem l) := fun l =>
    auxiliary_decomposition_data_height_bound_specialization.ghost_component_valuation p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n y (some (some l))
  have poly_comb_heights : auxiliary_decomposition_data_height_bound_specialization.coeff_bound_witt_vector_valuation_filtration_2 p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n y 1 (WittVector.teichmuller p lattice_height_bound) :=
    auxiliary_decomposition_data_height_bound_specialization.ghost_component_valuation p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n y (some none)
  have h_poly_comb_heights_2 : auxiliary_decomposition_data_height_bound_specialization.coeff_bound_witt_vector_valuation_filtration_2 p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n y 1 (WittVector.teichmuller p u) :=
    auxiliary_decomposition_data_height_bound_specialization.ghost_component_valuation p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n y none
  have aeval_eq_sum_x : auxiliary_decomposition_data_height_bound_specialization.coeff_bound_witt_vector_valuation_filtration_2 p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n y ((1 : ℕ) : ℝ) (WittVector.teichmuller p lattice_height_bound) := by
    rw [Nat.cast_one]; exact poly_comb_heights
  have huy : auxiliary_decomposition_data_height_bound_specialization.coeff_bound_witt_vector_valuation_filtration_2 p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n y ((1 : ℕ) : ℝ) (WittVector.teichmuller p u) := by
    rw [Nat.cast_one]; exact h_poly_comb_heights_2
  have h_smul_eq : ∀ i, auxiliary_decomposition_data_height_bound_specialization.coeff_bound_witt_vector_valuation_filtration_2 p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n y 1 (param_bound i) := fun i => by
    have h := norm_map_le_x (n := n) y (c i) 1
    rw [Nat.cast_one] at h
    exact h
  have eval_nonzero_2 : ∀ l, auxiliary_decomposition_data_height_bound_specialization.coeff_bound_witt_vector_valuation_filtration_2 p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n x 1 (h_eval_mem l) := fun l =>
    auxiliary_decomposition_data_height_bound_specialization.ghost_component_valuation p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n x (some l)
  have hcx : ∀ i, auxiliary_decomposition_data_height_bound_specialization.coeff_bound_witt_vector_valuation_filtration_2 p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n x 1 (param_bound i) := fun i => by
    have h := norm_map_le_x (n := n) x (c i) 1
    rw [Nat.cast_one] at h
    exact h
  have h_poly_comb_2 : ∀ m : ℤ, auxiliary_decomposition_data_height_bound_specialization.coeff_bound_witt_vector_valuation_filtration_2 p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n y g (m : WittVector p (adjoin_root_type_witt_vector_hensel_and_norm_balls 𝓜 c)) := fun m =>
    predicate_monotone_real_bound (c := 0) (by simpa using hint m) (Nat.zero_le g)
  set valuation_height_diophantine_approximation := 𝓜.W.map (eval_split_vars_hom param_bound h_eval_mem) with h_int_structure
  have w_integral_x : valuation_height_diophantine_approximation.natDegree ≤ g := Polynomial.natDegree_map_le.trans h_wronskian_vanish.1
  have h_poly_comb_heights_5 : ∀ k, auxiliary_decomposition_data_height_bound_specialization.coeff_bound_witt_vector_valuation_filtration_2 p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n y ((2 * g + 1 : ℕ) : ℝ) (valuation_height_diophantine_approximation.coeff k) := fun k => by
    rw [h_int_structure, Polynomial.coeff_map]
    exact predicate_monotone_real_bound (witt_congruence_mv_poly_eval y param_bound h_eval_mem h_smul_eq hTy' _ (h_wronskian_vanish.2 k).1) (by omega)
  have eval_eq_zero_2 : valuation_height_diophantine_approximation.eval witt_solution_exists = 0 := by rw [h_int_structure, Polynomial.eval_map]; exact witt_solution_exists_2.2.1
  have h_t_mem_invariant : ideal_vanishes_at_point_diophantine_approximation_framework_2_3 I param_bound := ideal_maps_to_under_ring_hom (WittVector.map (algebraMap (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (adjoin_root_type_witt_vector_hensel_and_norm_balls 𝓜 c))) hc
  obtain ⟨-, -, h_valuation_bound_5⟩ := e_zero (WittVector p (adjoin_root_type_witt_vector_hensel_and_norm_balls 𝓜 c)) param_bound h_eval_mem witt_solution_exists index_pair_four_zero_successor h_t_mem_invariant witt_solution_exists_2.1 witt_solution_exists_2.2.1 witt_solution_exists_2.2.2
  have hiff_2 : (index_pair_four_zero_successor e₀).coeff 0 * ((Polynomial.derivative valuation_height_diophantine_approximation).eval witt_solution_exists).coeff 0 = 1 := by
    rw [h_int_structure, Polynomial.derivative_map, Polynomial.eval_map, ← WittVector.mul_coeff_zero]
    change (index_pair_four_zero_successor e₀ * poly_eval_via_split_hom param_bound h_eval_mem witt_solution_exists (Polynomial.derivative 𝓜.W)).coeff 0 = 1
    rw [h_valuation_bound_5, WittVector.one_coeff_zero]
  have h_pos_zero_two : ∀ a' : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ),
      (poly_eval_via_split_hom param_bound h_eval_mem witt_solution_exists a').coeff 0 = (poly_eval_via_split_hom param_bound h_eval_mem
          (WittVector.teichmuller p lattice_height_bound) a').coeff 0 := by
    intro a'
    have e1 := map_aeval_poly_commutes WittVector.constantCoeff param_bound h_eval_mem witt_solution_exists a'
    have e2 := map_aeval_poly_commutes WittVector.constantCoeff param_bound h_eval_mem (WittVector.teichmuller p lattice_height_bound) a'
    simp only [WittVector.constantCoeff_apply] at e1 e2
    rw [e1, e2, h_cast_nonneg_2, WittVector.teichmuller_coeff_zero]
  have h_coeff_zero_5 : (index_pair_four_zero_successor e₀).coeff 0 =
      u * (poly_eval_via_split_hom param_bound h_eval_mem (WittVector.teichmuller p lattice_height_bound) (𝓜.el e₀)).coeff 0 := by
    rw [← h_pos_zero_two, ← witt_solution_exists_2.2.2 e₀, WittVector.mul_coeff_zero, ← mul_assoc, mul_comm u, h_coeff_mul_inv, one_mul]
  have poly_comb_height_bound : auxiliary_decomposition_data_height_bound_specialization.coeff_bound_witt_vector_valuation_filtration_2 p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n y ((2 * g + 1 : ℕ) : ℝ)
      (WittVector.teichmuller p ((index_pair_four_zero_successor e₀).coeff 0)) := by
    rw [h_coeff_zero_5, map_mul]
    have hz := teichmuller_coeff_zero_bound (polynomial_valuation_bound y param_bound h_eval_mem h_smul_eq hTy' (𝓜.el e₀) (hb_component e₀) aeval_eq_sum_x)
    exact predicate_monotone_real_bound (h_theta_bound_6 _ _ _ _ huy hz) (by omega)
  have h_poly_comb_prop_4 : auxiliary_decomposition_data_height_bound_specialization.coeff_bound_witt_vector_valuation_filtration_2 p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n y c₁ witt_solution_exists :=
    hR₁ p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (adjoin_root_type_witt_vector_hensel_and_norm_balls 𝓜 c) y valuation_height_diophantine_approximation witt_solution_exists ((index_pair_four_zero_successor e₀).coeff 0) w_integral_x h_poly_comb_heights_5 eval_eq_zero_2 hiff_2
      (by rw [h_cast_nonneg_2]; exact predicate_monotone_real_bound aeval_eq_sum_x (by omega)) poly_comb_height_bound
  set h_derivation : WittVector p (adjoin_root_type_witt_vector_hensel_and_norm_balls 𝓜 c) := ↑hD.unit⁻¹ with witt_vector_unit_2
  have h_d_mul_d_inv : D * h_derivation = 1 := hD.mul_val_inv
  have coeff_zero_eq_u : h_derivation.coeff 0 = u := by
    apply hD0.mul_left_cancel
    rw [h_coeff_mul_inv, ← WittVector.mul_coeff_zero, h_d_mul_d_inv, WittVector.one_coeff_zero]
  set q : Polynomial (WittVector p (adjoin_root_type_witt_vector_hensel_and_norm_balls 𝓜 c)) := Polynomial.C D * Polynomial.X - 1 with hq
  have hq_bound : q.natDegree ≤ 1 := by rw [hq]; compute_degree
  have coeff_characterization : ∀ k, auxiliary_decomposition_data_height_bound_specialization.coeff_bound_witt_vector_valuation_filtration_2 p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n y g (q.coeff k) := by
    intro k
    have h_d_eq_eval : auxiliary_decomposition_data_height_bound_specialization.coeff_bound_witt_vector_valuation_filtration_2 p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n y g D := witt_congruence_mv_poly_eval y param_bound h_eval_mem h_smul_eq hTy' _ h_bound_30.1
    rw [hq, Polynomial.coeff_sub, Polynomial.coeff_C_mul_X, Polynomial.coeff_one, sub_eq_add_neg]
    have hA' : auxiliary_decomposition_data_height_bound_specialization.coeff_bound_witt_vector_valuation_filtration_2 p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n y g (if k = 1 then D else 0) := by
      split_ifs
      · exact h_d_eq_eval
      · simpa using h_poly_comb_2 0
    have hB' : auxiliary_decomposition_data_height_bound_specialization.coeff_bound_witt_vector_valuation_filtration_2 p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n y g (if k = 0 then 1 else 0) := by
      split_ifs
      · simpa using h_poly_comb_2 1
      · simpa using h_poly_comb_2 0
    exact (h_remainder_2 g _ _ hA' (h_remainder_2 g _ _ hB' hB').2).1
  have h_eval_zero_4 : q.eval h_derivation = 0 := by simp [hq, h_d_mul_d_inv]
  have h_deriv_coeff : u * ((Polynomial.derivative q).eval h_derivation).coeff 0 = 1 := by
    simp [hq, mul_comm u, h_coeff_mul_inv]
  have h_poly_comb_heights_4 : auxiliary_decomposition_data_height_bound_specialization.coeff_bound_witt_vector_valuation_filtration_2 p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n y c₂ h_derivation :=
    hR₂ p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (adjoin_root_type_witt_vector_hensel_and_norm_balls 𝓜 c) y q h_derivation u hq_bound coeff_characterization h_eval_zero_4 h_deriv_coeff
      (by rw [coeff_zero_eq_u]; exact predicate_monotone_real_bound huy hg1) (predicate_monotone_real_bound huy hg1)
  have hvy : ∀ f, auxiliary_decomposition_data_height_bound_specialization.coeff_bound_witt_vector_valuation_filtration_2 p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n y (c₂ + (g + g * c₁) : ℕ) (index_pair_four_zero_successor f) := by
    intro f
    have e : index_pair_four_zero_successor f = h_derivation * poly_eval_via_split_hom param_bound h_eval_mem witt_solution_exists (𝓜.el f) := by
      rw [← witt_solution_exists_2.2.2 f, ← mul_assoc, mul_comm h_derivation, h_d_mul_d_inv, one_mul]
    rw [e]
    exact h_theta_bound_6 _ _ _ _ h_poly_comb_heights_4 (polynomial_valuation_bound y param_bound h_eval_mem h_smul_eq hTy' (𝓜.el f) (hb_component f) h_poly_comb_prop_4)
  have h_deriv_approx : ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ index_pair_four_zero_successor P ∈ auxiliary_decomposition_data_height_bound_specialization.witt_vector_weight_submodule p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n y (((c₂ + (g + g * c₁)) * g : ℕ) : ℝ) := by
    rw [Nat.cast_mul]
    exact hsub Φ index_pair_four_zero_successor _ g hvy ⟨P, hP, rfl⟩
  have rep_zero_witness : auxiliary_decomposition_data_height_bound_specialization.coeff_bound_witt_vector_valuation_filtration_2 p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n x g (WittVector.teichmuller p (D.coeff 0)) :=
    teichmuller_coeff_zero_bound (witt_congruence_mv_poly_eval x param_bound h_eval_mem hcx eval_nonzero_2 _ h_bound_30.1)
  have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat := auxiliary_decomposition_data_height_bound_specialization.teichmuller_extension_preserves_valuation_growth p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n (Option (Fin s)) (adjoin_root_type_witt_vector_hensel_and_norm_balls 𝓜 c) x (D.coeff 0) u g
    ((c₂ + (g + g * c₁)) * g) hn h_coeff_mul_inv rep_zero_witness _ h_deriv_approx
  set ω : Fin 𝓜.W.natDegree → computable_with_exp_bound (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : Fin s => n) := fun k =>
    eval_split_vars_hom (fun g => (C ((c g).coeff 0) : computable_with_exp_bound (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : Fin s => n))
      (fun l => (X ⟨(l, 0), hn⟩ : computable_with_exp_bound (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : Fin s => n)) (𝓜.W.coeff k) with hω
  have omega_in_witt_submodule : ∀ k, ω k ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 (g * ((p : ℝ) / p ^ n)) := by
    intro k
    have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
    have hq' : (0 : ℝ) ≤ (p : ℝ) / p ^ n := (div_pos hp (pow_pos hp n)).le
    refine mem_closed_sublevel_iff.2 fun d hd => (mem_closed_sublevel_iff.1 (mv_poly_degree_bound_number_field_approximation_and_witt_vectors hn _ _) d hd).trans ?_
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (h_wronskian_vanish.2 k).1) hq'
  have h_ev : ∀ k : ℕ, ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ h_eval_mem (eval_split_vars_hom
      (fun g => (C ((c g).coeff 0) : computable_with_exp_bound (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : Fin s => n))
      (fun l => (X ⟨(l, 0), hn⟩ : computable_with_exp_bound (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : Fin s => n)) (𝓜.W.coeff k)) =
        eval_split_vars_hom (mv_poly_to_adjoin_root 𝓜 c ∘ constant_map c) (mv_poly_to_adjoin_root 𝓜 c ∘ fin_to_mv_poly p s) (𝓜.W.coeff k) := by
    intro k
    rw [← AlgHom.coe_toRingHom, aeval_map_eval]
    have e1 : ((ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : Fin s => n) h_eval_mem : computable_with_exp_bound (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : Fin s => n) →+* adjoin_root_type_witt_vector_hensel_and_norm_balls 𝓜 c) ∘
        fun g => (C ((c g).coeff 0) : computable_with_exp_bound (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : Fin s => n)) = mv_poly_to_adjoin_root 𝓜 c ∘ constant_map c := by
      funext i; simp [constant_map, coeff_C_eq_algebraMap]
    have e2 : ((ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : Fin s => n) h_eval_mem : computable_with_exp_bound (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : Fin s => n) →+* adjoin_root_type_witt_vector_hensel_and_norm_balls 𝓜 c) ∘
        fun l => (X ⟨(l, 0), hn⟩ : computable_with_exp_bound (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : Fin s => n)) = mv_poly_to_adjoin_root 𝓜 c ∘ fin_to_mv_poly p s := by
      funext l
      simp [ev, h_eval_mem, witt_vector_of_X, fin_to_mv_poly]
      exact MvPolynomial.aeval_X _ _
    rw [e1, e2]
  have hθ : lattice_height_bound ^ 𝓜.W.natDegree = -∑ k : Fin 𝓜.W.natDegree, ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ h_eval_mem (ω k) * lattice_height_bound ^ (k : ℕ) := by
    have h0 := root_is_zero_under_map 𝓜 c
    rw [poly_eval_via_split_hom, Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, 𝓜.monic.1.coeff_natDegree,
      map_one, one_mul] at h0
    simp only [hω, h_ev]
    rw [← Finset.sum_range (fun k => eval_split_vars_hom (mv_poly_to_adjoin_root 𝓜 c ∘ constant_map c) (mv_poly_to_adjoin_root 𝓜 c ∘ fin_to_mv_poly p s)
      (𝓜.W.coeff k) * lattice_height_bound ^ k)]
    linear_combination h0
  obtain ⟨A, hA, h_a_2⟩ := root_valuation_transfer_witt_vector_hensel_and_norm_balls ω omega_in_witt_submodule hθ nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat
  refine ⟨A, fun j => mem_closed_sublevel_iff.2 fun d hd => (mem_closed_sublevel_iff.1 (hA j) d hd).trans ?_,
      fun S _ _ T Θ v existence_special_eigenvector => ?_⟩
  · have h := hbound
    have h' : ((g : ℝ) + 1) * (((g + 1) * ((c₂ + (g + g * c₁)) * g) : ℕ) : ℝ) ≤ (G' g : ℝ) := by
      exact_mod_cast h
    exact h'
  rcases subsingleton_or_nontrivial S with hS' | hS'
  · exact Subsingleton.elim _ _
  have : CharP S p := charP_of_ring_map (algebraMap (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S)
  obtain ⟨φ, hφ, h_comp_eq_aeval⟩ := witt_vector_adjoin_root_evaluation 𝓜 c existence_special_eigenvector
  set cS : γ → WittVector p S := fun g => WittVector.map (algebraMap (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S) (c g) with imag_lower_bound
  have hf : ∀ k, φ (algebraMap (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (adjoin_root_type_witt_vector_hensel_and_norm_balls 𝓜 c) k) = algebraMap (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S k := fun k => by
    rw [← coeff_C_eq_algebraMap, hφ, eval₂_C]
  have hP' : WittVector.map φ ∘ param_bound = cS := by
    funext g; ext j; simp [param_bound, witt_vector_map_of_c, cS, WittVector.map_coeff, hf]
  have hC : WittVector.map φ ∘ h_eval_mem = T := by
    funext i; ext j; simp [h_eval_mem, witt_vector_of_X, WittVector.map_coeff, hφ]
  have hS2 := specialization_preserved_under_ring_hom 𝓜 (WittVector.map φ) witt_solution_exists_2
  rw [hP', hC] at hS2
  have hΘ : WittVector.map φ witt_solution_exists = Θ := by
    refine hensel_lemma_witt_vectors (𝓜.W.map (eval_split_vars_hom cS T)) ?_ ?_ ?_ ?_
    · rw [Polynomial.eval_map]; exact existence_special_eigenvector.2.1
    · rw [Polynomial.eval_map]; exact hS2.2.1
    · rw [WittVector.map_coeff, h_cast_nonneg_2, h_comp_eq_aeval]
    · rw [Polynomial.derivative_map, Polynomial.eval_map]
      have h_inv_in_s : ideal_vanishes_at_point_diophantine_approximation_framework_2_3 I cS := ideal_maps_to_under_ring_hom (WittVector.map (algebraMap (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S)) hc
      exact ((hM (WittVector p S) cS T Θ v h_inv_in_s existence_special_eigenvector.1 existence_special_eigenvector.2.1 existence_special_eigenvector.2.2).1).map
        WittVector.constantCoeff
  have boolean_component_weight : (fun f => WittVector.map φ (index_pair_four_zero_successor f)) = v := by
    funext f
    apply existence_special_eigenvector.1.mul_left_cancel
    rw [existence_special_eigenvector.2.2 f]
    have := hS2.2.2 f
    rw [hΘ] at this
    exact this
  have hD' : φ (D.coeff 0) = (eval_split_vars_hom cS T 𝓜.dl).coeff 0 := by
    rw [← WittVector.map_coeff, hd_def, aeval_map_eval, hP', hC]
  have key := congrArg φ h_a_2
  simp only [map_mul, map_pow, map_sum] at key
  rw [hD', h_comp_eq_aeval, ← ev_witt_map_commutes φ hf index_pair_four_zero_successor P, boolean_component_weight] at key
  simp only [← ev_witt_map_commutes φ hf h_eval_mem, show (fun l => WittVector.map φ (h_eval_mem l)) = T from hC] at key
  exact key

end bounded_height_framework.V.four_distinct_indices

end

end

section

noncomputable section
namespace bounded_height_framework.V.four_distinct_indices
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework.V.graded_valuation_witt_vectors bounded_height_framework.V.four_distinct_indices.witt_vector_irreducible_factorization
open bounded_height_framework.height_bound_implications.Core (auxiliary_structure_system_frame witt_vector_truncation_agreement_core_diophantine_approximation)
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_2)

section witt_vector_irreducible_factorization
variable {p : ℕ} [Fact p.Prime] {γ Φ : Type} {s : ℕ} (𝓜 : auxiliary_structure_system_frame γ s Φ Unit)
  (c : γ → WittVector p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (n : ℕ) (hn : 0 < n)

private theorem irreducible_polynomial_fact (i : Fin (irreducible_factors_list (mapped_W_polynomial 𝓜 c)).length) :
    Fact (Irreducible (map_coefficient_polynomial_to_witt_poly (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) s n (mapped_W_polynomial 𝓜 c) hn i)) :=
  ⟨mapped_coefficient_polynomial_irreducible (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) s n (mapped_W_is_monic 𝓜 c) hn i⟩

private abbrev adjoin_root_type_number_field_approximation_and_witt_vectors (i : Fin (irreducible_factors_list (mapped_W_polynomial 𝓜 c)).length) : Type :=
  AdjoinRoot (map_coefficient_polynomial_to_witt_poly (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) s n (mapped_W_polynomial 𝓜 c) hn i)

private def algebra_map_to_adjoin_root (i : Fin (irreducible_factors_list (mapped_W_polynomial 𝓜 c)).length) :
    mv_polynomial_fin_s_n (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) s n →ₐ[algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p] adjoin_root_type_number_field_approximation_and_witt_vectors 𝓜 c n hn i :=
  ((Algebra.ofId (fraction_ring_of_mv_poly_witt_vector_irreducible_factorization_3 (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) s n) (adjoin_root_type_number_field_approximation_and_witt_vectors 𝓜 c n hn i)).restrictScalars (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)).comp
    (IsScalarTower.toAlgHom (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (mv_polynomial_fin_s_n (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) s n) (fraction_ring_of_mv_poly_witt_vector_irreducible_factorization_3 (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) s n))

private def witt_vector_from_polynomial (i : Fin (irreducible_factors_list (mapped_W_polynomial 𝓜 c)).length) :
    tree_lift_data p (Fin s) (adjoin_root_type_number_field_approximation_and_witt_vectors 𝓜 c n hn i) :=
  fun l => WittVector.mk p fun j => if h : j < n then algebra_map_to_adjoin_root 𝓜 c n hn i (X ⟨(l, j), h⟩) else 0

private theorem witt_vector_evaluate_recovers_hom (i : Fin (irreducible_factors_list (mapped_W_polynomial 𝓜 c)).length) :
    ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : Fin s => n) (witt_vector_from_polynomial 𝓜 c n hn i) = algebra_map_to_adjoin_root 𝓜 c n hn i :=
  MvPolynomial.algHom_ext fun w => by
    simp [ev, witt_vector_from_polynomial, w.2]
    rfl

private theorem algebra_map_to_adjoin_root_injective (i : Fin (irreducible_factors_list (mapped_W_polynomial 𝓜 c)).length) :
    Function.Injective (algebra_map_to_adjoin_root 𝓜 c n hn i) := by
  have := irreducible_polynomial_fact 𝓜 c n hn i
  intro x y h
  apply IsFractionRing.injective (mv_polynomial_fin_s_n (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) s n) (fraction_ring_of_mv_poly_witt_vector_irreducible_factorization_3 (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) s n)
  exact (algebraMap (fraction_ring_of_mv_poly_witt_vector_irreducible_factorization_3 (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) s n) (adjoin_root_type_number_field_approximation_and_witt_vectors 𝓜 c n hn i)).injective h

private theorem witt_polynomial_composition_identity (i : Fin (irreducible_factors_list (mapped_W_polynomial 𝓜 c)).length) :
    teichmuller_alg_hom (witt_vector_from_polynomial 𝓜 c n hn i) = (algebra_map_to_adjoin_root 𝓜 c n hn i).comp (lift_to_power_ring (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) s n hn) :=
  MvPolynomial.algHom_ext fun l => by
    simp [teichmuller_alg_hom, witt_vector_from_polynomial, hn, lift_to_power_ring, zero_index_embedding]

private theorem witt_polynomial_eval_at_root_is_zero (i : Fin (irreducible_factors_list (mapped_W_polynomial 𝓜 c)).length) :
    ((monic_irreducible_factor (mapped_W_polynomial 𝓜 c) i).map
      (teichmuller_alg_hom (witt_vector_from_polynomial 𝓜 c n hn i) :
        MvPolynomial (Fin s) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) →+* adjoin_root_type_number_field_approximation_and_witt_vectors 𝓜 c n hn i)).eval
        (AdjoinRoot.root _) = 0 := by
  have e : (teichmuller_alg_hom (witt_vector_from_polynomial 𝓜 c n hn i) :
      MvPolynomial (Fin s) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) →+* adjoin_root_type_number_field_approximation_and_witt_vectors 𝓜 c n hn i) =
      (AdjoinRoot.of _).comp (mv_poly_to_witt_poly_ring_hom (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) s n hn) := by
    rw [witt_polynomial_composition_identity]
    exact RingHom.ext fun x => rfl
  rw [e, ← Polynomial.map_map, Polynomial.eval_map]
  exact AdjoinRoot.eval₂_root _

end witt_vector_irreducible_factorization

theorem witt_vector_field_separation_number_field_approximation_and_witt_vectors_3 : minimal_prime_specialization := by
  intro γ Φ _ _ s 𝓜 I n g hV hn p _ c hc
  obtain ⟨hM, hC, hB⟩ := hV
  obtain ⟨a, a', _, _, hCe⟩ := hC
  by_cases hd : specialized_m_poly 𝓜 c = 0
  · refine ⟨0, fun _ => algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p, fun _ => inferInstance, fun _ => inferInstance, fun i => i.elim0,
      fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
      fun Ω' _ _ T' tiling_type v' h _ => ?_⟩
    exfalso
    have h0 : (eval_split_vars_hom (witt_vector_map_of_generator c Ω') T' 𝓜.dl).coeff 0 = 0 := by
      rw [witt_vector_zero_coeff_eval]
      change teichmuller_alg_hom T' (specialized_m_poly 𝓜 c) = 0
      rw [hd, map_zero]
    have h1 := h.1.map WittVector.constantCoeff
    rw [WittVector.constantCoeff_apply] at h1
    exact not_isUnit_zero (h0 ▸ h1)
  set q := mapped_W_polynomial 𝓜 c with h_def_q
  have hq : q.Monic := mapped_W_is_monic 𝓜 c
  have inst : ∀ i, Fact (Irreducible (map_coefficient_polynomial_to_witt_poly (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) s n q hn i)) := irreducible_polynomial_fact 𝓜 c n hn
  have hex : ∀ i, ∃ (Θ : WittVector p (adjoin_root_type_number_field_approximation_and_witt_vectors 𝓜 c n hn i))
      (v : tree_lift_data p Φ (adjoin_root_type_number_field_approximation_and_witt_vectors 𝓜 c n hn i)), Θ.coeff 0 = AdjoinRoot.root _ ∧
        witt_vector_map_condition 𝓜 p c (witt_vector_from_polynomial 𝓜 c n hn i) Θ v := fun i =>
    existence_witt_vector_solution 𝓜 hM hc _ _
      (by
        rw [witt_polynomial_composition_identity, AlgHom.comp_apply]
        intro h0
        have h1 : lift_to_power_ring (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) s n hn (specialized_m_poly 𝓜 c) = 0 :=
          algebra_map_to_adjoin_root_injective 𝓜 c n hn i (by rw [h0, map_zero])
        exact hd (mv_poly_to_witt_vector_injective (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) s n hn (by rw [h1, map_zero])))
      (by
        rw [show (mapped_W_polynomial 𝓜 c).map (teichmuller_alg_hom (witt_vector_from_polynomial 𝓜 c n hn i) :
            MvPolynomial (Fin s) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) →+* adjoin_root_type_number_field_approximation_and_witt_vectors 𝓜 c n hn i) =
              (monic_irreducible_factor q i * geometric_decay_bound q i).map (teichmuller_alg_hom (witt_vector_from_polynomial 𝓜 c n hn i) :
                MvPolynomial (Fin s) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) →+* adjoin_root_type_number_field_approximation_and_witt_vectors 𝓜 c n hn i) by rw [factor_times_cofactor_equals_q hq i],
          Polynomial.map_mul, Polynomial.eval_mul, witt_polynomial_eval_at_root_is_zero, zero_mul])
  choose Θ v h_cast_nonneg_2 existence_special_eigenvector using hex
  let G : Option (Fin s) → MvPolynomial Φ (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) :=
    fun o => o.elim (X a - X a') fun l => X (𝓜.fr 𝓜.root l)
  have hG : ∀ o, (G o).totalDegree ≤ 1 := by
    intro o
    cases o with
    | none => exact (totalDegree_sub _ _).trans (by simp [totalDegree_X])
    | some l => simp [G, totalDegree_X]
  have ideal_vanishes_all : ∀ i, ideal_vanishes_at_point_diophantine_approximation_framework_2_3 I (witt_vector_map_of_generator c (adjoin_root_type_number_field_approximation_and_witt_vectors 𝓜 c n hn i)) := fun i =>
    ideal_maps_to_under_ring_hom (WittVector.map (algebraMap (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (adjoin_root_type_number_field_approximation_and_witt_vectors 𝓜 c n hn i))) hc
  have complex_sign_to_zmod2 : ∀ i j, aeval (fun f => (v j f).coeff 0)
      (bind₁ G ((optionEquivLeft (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (Fin s)).symm (geometric_decay_bound q i))) =
        ((geometric_decay_bound q i).map (teichmuller_alg_hom (witt_vector_from_polynomial 𝓜 c n hn j) :
          MvPolynomial (Fin s) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) →+* _)).eval ((Θ j).coeff 0) := by
    intro i j
    obtain ⟨-, -, hfr, -, -⟩ := hM _ _ _ _ _ (ideal_vanishes_all j) (existence_special_eigenvector j).1 (existence_special_eigenvector j).2.1 (existence_special_eigenvector j).2.2
    have degree_upper_bound := (hCe _ _ _ _ _ (ideal_vanishes_all j) (existence_special_eigenvector j).1 (existence_special_eigenvector j).2.1 (existence_special_eigenvector j).2.2).1
    rw [aeval_bind₁]
    have hy : (fun o => aeval (fun f => (v j f).coeff 0) (G o)) =
        fun o => o.elim ((Θ j).coeff 0) fun l => (witt_vector_from_polynomial 𝓜 c n hn j l).coeff 0 := by
      funext o
      cases o with
      | none =>
        have := congrArg WittVector.constantCoeff degree_upper_bound
        rw [map_sub] at this
        simpa [G] using this
      | some l => simp [G, hfr l]
    rw [hy, aeval_option_equiv_symm_formula]
    rfl
  refine ⟨(irreducible_factors_list q).length, adjoin_root_type_number_field_approximation_and_witt_vectors 𝓜 c n hn, fun i => inferInstance,
    fun i => inferInstance, witt_vector_from_polynomial 𝓜 c n hn, Θ, v,
    fun i => bind₁ G ((optionEquivLeft (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (Fin s)).symm (geometric_decay_bound q i)),
    fun i => ⟨existence_special_eigenvector i, ?_, ?_, fun j => ?_⟩, ?_⟩
  · rw [witt_vector_evaluate_recovers_hom]; exact algebra_map_to_adjoin_root_injective 𝓜 c n hn i
  · refine (total_degree_bound_under_linear_substitution G hG _).trans ?_
    have hsym := option_equiv_total_degree_bound_witt_vector_irreducible_factorization_3 q g (Polynomial.natDegree_map_le.trans hB.2.2.1.1)
      (fun k => by
        rw [h_def_q, mapped_W_polynomial, Polynomial.coeff_map]
        exact (eval_total_degree_bound_witt_vector_irreducible_factorization_3 _ _).trans (hB.2.2.1.2 k).1)
    have hne1 : (optionEquivLeft (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (Fin s)).symm (monic_irreducible_factor q i) ≠ 0 := fun h =>
      (monic_factor_is_monic hq i).ne_zero
        ((optionEquivLeft (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (Fin s)).symm.injective (h.trans (map_zero _).symm))
    have hne2 : (optionEquivLeft (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (Fin s)).symm (geometric_decay_bound q i) ≠ 0 := fun h =>
      (Polynomial.monic_prod_of_monic _ _ fun k _ => monic_factor_is_monic hq k).ne_zero
        ((optionEquivLeft (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (Fin s)).symm.injective (h.trans (map_zero _).symm))
    rw [← factor_times_cofactor_equals_q hq i, map_mul, totalDegree_mul_of_isDomain hne1 hne2] at hsym
    omega
  · rw [complex_sign_to_zmod2]
    by_cases hij : i = j
    · subst hij
      simp only [iff_true]
      intro h0
      have hu := ((hM _ _ _ _ _ (ideal_vanishes_all i) (existence_special_eigenvector i).1 (existence_special_eigenvector i).2.1 (existence_special_eigenvector i).2.2).1).map
        WittVector.constantCoeff
      rw [WittVector.constantCoeff_apply, teichmuller_poly_eval_coeff_zero, ← Polynomial.derivative_map,
        ← Polynomial.derivative_map] at hu
      change IsUnit (Polynomial.eval _ (Polynomial.derivative (q.map _))) at hu
      rw [← factor_times_cofactor_equals_q hq i, Polynomial.map_mul, Polynomial.derivative_mul, Polynomial.eval_add,
        Polynomial.eval_mul, Polynomial.eval_mul, h0, h_cast_nonneg_2 i, witt_polynomial_eval_at_root_is_zero] at hu
      simp at hu
    · simp only [hij, iff_false, not_not]
      rw [geometric_decay_bound, Polynomial.map_prod, Polynomial.eval_prod]
      refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩) ?_
      rw [h_cast_nonneg_2 j]
      exact witt_polynomial_eval_at_root_is_zero 𝓜 c n hn j
  · intro Ω' _ _ T' tiling_type v' h hinj
    have h_witness_6 : ideal_vanishes_at_point_diophantine_approximation_framework_2_3 I (witt_vector_map_of_generator c Ω') :=
      ideal_maps_to_under_ring_hom (WittVector.map (algebraMap (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) Ω')) hc
    obtain ⟨w_theta, v'', h'', h_spectral_decomp, hv''⟩ := exists_spectral_decomp 𝓜 hM hc hn h
    let μ : fraction_ring_of_mv_poly_witt_vector_irreducible_factorization_3 (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) s n →ₐ[algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p] Ω' := IsFractionRing.liftAlgHom hinj
    have hμ : ∀ x, μ (algebraMap (mv_polynomial_fin_s_n (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) s n) (fraction_ring_of_mv_poly_witt_vector_irreducible_factorization_3 (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) s n) x) =
        ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : Fin s => n) T' x := fun x => by
      simp [μ]
    have hβ : (ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : Fin s => n) T').comp (lift_to_power_ring (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) s n hn) = teichmuller_alg_hom T' :=
      MvPolynomial.algHom_ext fun l => by
        rw [AlgHom.comp_apply, lift_to_power_ring, rename_X, teichmuller_alg_hom, aeval_X, ev]
        exact aeval_X _ _
    have h_w_nonneg : (q.map (teichmuller_alg_hom T' : MvPolynomial (Fin s) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) →+* Ω')).eval (tiling_type.coeff 0) =
        0 := by
      have := congrArg (fun x : WittVector p Ω' => x.coeff 0) h.2.1
      simp only [WittVector.zero_coeff] at this
      rw [← this]
      exact (teichmuller_poly_eval_coeff_zero c T' tiling_type 𝓜.W).symm
    rw [← product_of_monic_factors_equals_q hq, Polynomial.map_prod, Polynomial.eval_prod,
      Finset.prod_eq_zero_iff] at h_w_nonneg
    obtain ⟨i, -, hi⟩ := h_w_nonneg
    have hcomp : (μ : fraction_ring_of_mv_poly_witt_vector_irreducible_factorization_3 (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) s n →+* Ω').comp (mv_poly_to_witt_poly_ring_hom (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) s n hn) =
        (teichmuller_alg_hom T' : MvPolynomial (Fin s) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) →+* Ω') := by
      rw [← hβ]
      exact RingHom.ext fun x => hμ _
    have bounded_integral_power_and_root : Polynomial.eval₂ (μ : fraction_ring_of_mv_poly_witt_vector_irreducible_factorization_3 (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) s n →+* Ω') (tiling_type.coeff 0)
        (map_coefficient_polynomial_to_witt_poly (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) s n q hn i) = 0 := by
      rw [map_coefficient_polynomial_to_witt_poly, Polynomial.eval₂_map, hcomp, ← Polynomial.eval_map]
      exact hi
    let χ := AdjoinRoot.liftAlgHom (map_coefficient_polynomial_to_witt_poly (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) s n q hn i) μ (tiling_type.coeff 0) bounded_integral_power_and_root
    have h_11 : ∀ x, χ (algebra_map_to_adjoin_root 𝓜 c n hn i x) = ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : Fin s => n) T' x := fun x => by
      rw [← hμ]
      exact AdjoinRoot.lift_of bounded_integral_power_and_root
    have h_last_cond : χ (AdjoinRoot.root _) = tiling_type.coeff 0 := AdjoinRoot.lift_root bounded_integral_power_and_root
    refine ⟨i, χ, fun f j hj => ?_⟩
    have hP : WittVector.map (χ : adjoin_root_type_number_field_approximation_and_witt_vectors 𝓜 c n hn i →+* Ω') ∘
        witt_vector_map_of_generator c (adjoin_root_type_number_field_approximation_and_witt_vectors 𝓜 c n hn i) = witt_vector_map_of_generator c Ω' := by
      funext g'
      ext k
      simp [WittVector.map_coeff]
    have hT : WittVector.map (χ : adjoin_root_type_number_field_approximation_and_witt_vectors 𝓜 c n hn i →+* Ω') ∘ witt_vector_from_polynomial 𝓜 c n hn i =
        truncate_teichmuller n T' := by
      funext l
      ext k
      simp only [Function.comp_apply, WittVector.map_coeff, witt_vector_from_polynomial, truncate_teichmuller]
      by_cases hk : k < n
      · simp only [hk, dite_true, ite_true, WittVector.coeff_mk]
        rw [RingHom.coe_coe, h_11, ev]
        exact aeval_X _ _
      · simp [hk]
    have h_push_eq := specialization_preserved_under_ring_hom 𝓜 (WittVector.map (χ : adjoin_root_type_number_field_approximation_and_witt_vectors 𝓜 c n hn i →+* Ω')) (existence_special_eigenvector i)
    rw [hP, hT] at h_push_eq
    have : CharP Ω' p := charP_of_injective_ringHom (algebraMap (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) Ω').injective p
    have witt_map_eq : WittVector.map (χ : adjoin_root_type_number_field_approximation_and_witt_vectors 𝓜 c n hn i →+* Ω') (Θ i) = w_theta := by
      refine hensel_lemma_witt_vectors (𝓜.W.map (eval_split_vars_hom (witt_vector_map_of_generator c Ω') (truncate_teichmuller n T'))) ?_ ?_ ?_ ?_
      · rw [Polynomial.eval_map]; exact h''.2.1
      · rw [Polynomial.eval_map]; exact h_push_eq.2.1
      · rw [WittVector.map_coeff, h_cast_nonneg_2 i, h_spectral_decomp]
        exact h_last_cond.symm
      · rw [Polynomial.derivative_map, Polynomial.eval_map]
        exact ((hM _ _ _ _ _ h_witness_6 h''.1 h''.2.1 h''.2.2).1).map WittVector.constantCoeff
    have h_index_prop : WittVector.map (χ : adjoin_root_type_number_field_approximation_and_witt_vectors 𝓜 c n hn i →+* Ω') (v i f) = v'' f := by
      apply h''.1.mul_left_cancel
      rw [h''.2.2 f, ← witt_map_eq]
      exact h_push_eq.2.2 f
    rw [← hv'' f j hj, ← h_index_prop, WittVector.map_coeff]
    rfl

end bounded_height_framework.V.four_distinct_indices

end

end
