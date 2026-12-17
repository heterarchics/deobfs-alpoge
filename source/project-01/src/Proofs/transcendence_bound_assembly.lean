import Proofs.polynomial_growth_bounds_3
import Proofs.transcendence_valuation_bounds_2
import Proofs.prime_gap_discriminant_conjecture
import Proofs.transcendence_basis_transfer_7
import Proofs.discriminant_bound_number_field_2
import Proofs.polynomial_degree_valuation
import Proofs.polynomial_growth_bounds_2
import Proofs.height_bound_thue_siegel
import Proofs.bounded_presentation_valuation
import Proofs.poly_reindex_composite
import Proofs.symplectic_kernel_transcendence
import Proofs.gauss_sum_valuation_bounds
import Proofs.gauss_sum_analytic_generation
import Proofs.fourier_automorphism_decomp
set_option autoImplicit false
noncomputable section
section
namespace matrix_quadratic_form_bounds.valuation_gauss_sum_transcendence
open MvPolynomial matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds
theorem discriminant_log_bound_conjecture_instance : matrix_quadratic_form_bounds.number_theoretic_transfer.discriminant_log_bound_conjecture := fun _ hR => ⟨2, le_trans (by norm_num) hR, fun k _ _ => matrix_quadratic_form_bounds.valuation_gauss_sum_transcendence.local_ring_discriminant.P.discriminant_log_bound_local_ring_discriminant k⟩
theorem derivation_transcendence_bound_helper (H : matrix_bound_from_data) (h_ideal_bounds : ideal_generation_bounds) : derivation_transcendence_bound_transcendence_valuation_bounds := by
  intro R₀ hR
  refine ⟨18, le_trans (by norm_num) hR, fun σ L _ _ _ _ T hT δ i₀ h1 h0 u X q Λ valuation_shifted_count hu hd hq hΛ hp => ?_⟩
  obtain ⟨p, -, pd, pm, pc⟩ := h_ideal_bounds σ L T hT u hu.1
  obtain ⟨s, hs⟩ : ∃ s, s = X ^ 4 := ⟨_, rfl⟩
  have s0 : 4 * (X * X) ≤ s := by
    rw [hs, show X ^ 4 = X * X * (X * X) by ring]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul valuation_shifted_count valuation_shifted_count)
  have x0 : 2 * X ≤ X * X := Nat.mul_le_mul_right _ valuation_shifted_count
  have hP : bounded_degree_at_power (is_real_differentiable p) s s := by
    rw [p.as_sum_range, map_sum]
    refine (T_structure.G_sum _ (D := s) (B := 2 ^ (X * X + X)) fun k hk => ?_).mono le_rfl ?_
    · have nat_index_eq := Finset.mem_range.1 hk
      have c : bounded_degree_at_power (rename some (p.coeff k)) (X * X) (X * X + X) := fun t ρ r1 r2 => by
        rw [aeval_rename]
        refine (pc X _ (one_le_pow₀ (by norm_num)) hu k).mono (Nat.mul_le_mul_right _ (by omega)) ?_ _ ρ r1
          fun i => r2 _
        rw [← pow_succ', ← pow_mul]
        exact pow_le_pow_right₀ (by norm_num) ((Nat.mul_le_mul_left _ hd).trans (le_of_eq (by ring)))
      rw [ring_hom_monomial]
      exact (c.mul (bounded_degree_at_power.pow none k)).mono (by omega) le_rfl
    · have : ((Finset.range (p.natDegree + 1)).card : ℝ) ≤ 2 ^ X := by
        rw [Finset.card_range]
        exact_mod_cast (by omega : p.natDegree + 1 ≤ X + 1).trans Nat.lt_two_pow_self
      refine (mul_le_mul_of_nonneg_right this (by positivity)).trans ?_
      rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by omega)
  let x : Option σ → L := fun o => o.elim u T
  have e0 : aeval x (is_real_differentiable p) = 0 := by rw [ring_hom_aeval_eval, pm, Polynomial.eval_map, ← Polynomial.aeval_def, minpoly.aeval]
  have e1 : aeval x (pderiv none (is_real_differentiable p)) = triple_span_set T u := by
    rw [ring_hom_commutes_with_derivative, ring_hom_aeval_eval, ← Polynomial.derivative_map, pm, Polynomial.derivative_map, Polynomial.eval_map,
      ← Polynomial.aeval_def, triple_span_set]
  have key : ∃ g, bounded_degree_at_power g ((Λ.card + 1) * (3 * s)) ((Λ.card + 1) * (17 * (s * s))) ∧
      triple_span_set T u ^ (2 * Λ.card) * prod_linear_derivation_polynomial δ Λ (aeval x q) = aeval x g := by
    have d_tau_bound_inequality : s ≤ s * s := Nat.le_mul_self s
    induction Λ using Finset.induction_on with
    | empty => exact ⟨q, bounded_degree_at_power.mono hq (by simp; omega) (by simp; omega), by simp [prod_linear_derivation_polynomial]⟩
    | insert a Λ ha ih =>
      rw [Finset.card_insert_of_notMem ha] at hΛ ⊢
      obtain ⟨g, g1, g2⟩ := ih (by omega) fun p h => hp p (Finset.mem_insert_of_mem h)
      obtain ⟨a1, a2⟩ := hp a (Finset.mem_insert_self _ _)
      have b : (Λ.card + 1) * (3 * s) ≤ 3 * (s * s) :=
        (Nat.mul_le_mul_right _ (by omega : Λ.card + 1 ≤ s)).trans (le_of_eq (by ring))
      refine ⟨_, (bounded_degree_at_power.succ_from_bound H none (some i₀) hP (m := 2 * Λ.card) (e := a.1) (k := a.2) (by omega) (by omega) (by omega)
        (by omega) g1).mono (le_of_eq (by ring)) (by rw [add_mul (Λ.card + 1) 1, one_mul]; omega), ?_⟩
      rw [← hensel_derivative_val_one_factorization δ x (a := none) (b := some i₀) (y := prod_linear_derivation_polynomial δ Λ (aeval x q)) (by simp) h1 (fun i n1 real_combined_power_bound => by
        obtain _ | i := i
        · exact (n1 rfl).elim
        · exact h0 i fun c => real_combined_power_bound (congrArg some c)) e0 _ _ _ (by rw [e1]; exact g2), e1]
      congr 1
      rw [prod_linear_derivation_polynomial, Finset.prod_insert ha, map_mul, Module.End.mul_apply]
      simp [prod_linear_derivation_polynomial]
  obtain ⟨g, g1, g2⟩ := key
  rw [g2]
  have c1 : Λ.card + 1 ≤ s := by omega
  have t : X ^ 18 = X ^ 6 * (s * (s * s)) := by rw [hs]; ring
  have relation_implies_algebraicity_lie_lattice_entry_bounds : 64 * (s * (s * s)) ≤ X ^ 18 := t ▸ Nat.mul_le_mul_right _ (Nat.pow_le_pow_left valuation_shifted_count 6)
  have box_power : X * ((Λ.card + 1) * (3 * s)) ≤ 3 * (s * (s * s)) :=
    (Nat.mul_le_mul (by omega : X ≤ s) (Nat.mul_le_mul_right _ c1)).trans (le_of_eq (by ring))
  have box_scalar_multiple : (Λ.card + 1) * (17 * (s * s)) ≤ 17 * (s * (s * s)) :=
    (Nat.mul_le_mul_right _ c1).trans (le_of_eq (by ring))
  refine (lattice_reindexing_linear_maps.comp (T := T) (x := x) (E := X) (W := 2 ^ X) g1 (one_le_pow₀ (by norm_num)) fun o => ?_).mono (by omega) ?_
  · obtain _ | i := o
    · exact hu
    · exact (lattice_reindexing_linear_maps.G_base_variable i).mono (by omega) (one_le_pow₀ (by norm_num))
  · rw [← pow_mul, ← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by omega)
end matrix_quadratic_form_bounds.valuation_gauss_sum_transcendence
end

section
namespace matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds
open Polynomial
theorem valuation_subring_bound_final_assembly (p1 : poly_q) (main_composite_result_height_bounds : matrix_bound_from_data) (sg : poincare_duality_integer_solution_transcendence_valuation_bounds_3) (refl : algebraic_independence_inverse_degree_transcendence_valuation_bounds_3) (ext : field_extension_lift_root_data) (h4 : bounded_degree_and_evaluation_matrix) (reduction_coordinate_height_dichotomy : height_bounds_and_monotonicity) (prim : primitive_element_finite_extension_transcendence_valuation_bounds)
    (field_sum_sq_bound : fixed_field_degree_bound) (derivations_extend_to_transcendence_basis_proof : derivations_extend_to_transcendence_basis) (bounded_matrix_structure_from_iteration : derivation_transcendence_bound_transcendence_valuation_bounds) : valuation_subring_bound_transcendence_valuation_bounds := by
  intro n R₀ hR hn₀
  obtain ⟨c₀, b₀, bounded_matrix_structure_from_iteration⟩ := bounded_matrix_structure_from_iteration R₀ hR
  let var_in_poly_filtration : ℕ → ℕ := fun W => (n + 4) * W ^ 3
  let f1 : ℕ → ℕ := fun W => (var_in_poly_filtration W + 1) * var_in_poly_filtration W * (2 * var_in_poly_filtration W) + var_in_poly_filtration W ^ c₀
  let f2 : ℕ → ℕ := fun W => var_in_poly_filtration W + (var_in_poly_filtration W + (f1 W + 1) * var_in_poly_filtration W)
  let obtain_nu : ℕ → ℕ := fun W => W ^ (n + 1) * W
  let pair_three_eq_not : ℕ → ℕ := fun W => obtain_nu W + ((obtain_nu W + f2 W) * obtain_nu W + var_in_poly_filtration W * var_in_poly_filtration W) + (var_in_poly_filtration W + 1) * var_in_poly_filtration W
  have height_of_variable_algebraic_adjoin_dependence : approximation_growth_bounds.polynomial_growth _ var_in_poly_filtration := (approximation_growth_bounds.polynomial_growth.const _).mul (approximation_growth_bounds.polynomial_growth.identity_is_polynomial_growth.pow 3)
  have box_power : approximation_growth_bounds.polynomial_growth _ f1 := (((height_of_variable_algebraic_adjoin_dependence.add (approximation_growth_bounds.polynomial_growth.const 1)).mul height_of_variable_algebraic_adjoin_dependence).mul ((approximation_growth_bounds.polynomial_growth.const 2).mul height_of_variable_algebraic_adjoin_dependence)).add (height_of_variable_algebraic_adjoin_dependence.pow c₀)
  have box_scalar_multiple : approximation_growth_bounds.polynomial_growth _ f2 := height_of_variable_algebraic_adjoin_dependence.add (height_of_variable_algebraic_adjoin_dependence.add ((box_power.add (approximation_growth_bounds.polynomial_growth.const 1)).mul height_of_variable_algebraic_adjoin_dependence))
  have pairing_with_nu : approximation_growth_bounds.polynomial_growth _ obtain_nu := (approximation_growth_bounds.polynomial_growth.identity_is_polynomial_growth.pow _).mul approximation_growth_bounds.polynomial_growth.identity_is_polynomial_growth
  have card_le_two_pow_threshold : approximation_growth_bounds.polynomial_growth _ pair_three_eq_not := (pairing_with_nu.add (((pairing_with_nu.add box_scalar_multiple).mul pairing_with_nu).add (height_of_variable_algebraic_adjoin_dependence.mul height_of_variable_algebraic_adjoin_dependence))).add ((height_of_variable_algebraic_adjoin_dependence.add (approximation_growth_bounds.polynomial_growth.const 1)).mul height_of_variable_algebraic_adjoin_dependence)
  obtain ⟨c, e₁, hc⟩ := card_le_two_pow_threshold.ex
  refine ⟨c, (by
    have index_three := fun j => approximation_growth_bounds.Le.le_of_le_R (j := j) (approximation_growth_bounds.T_lower_bound_via_x 0 hn₀)
    have box_power := fun j => approximation_growth_bounds.Le.le_of_le_R (j := j) (approximation_growth_bounds.up (k := 0) b₀)
    refine approximation_growth_bounds.up (approximation_growth_bounds.hensel_derivative_val_one_factorization (k := 0) hR ?_)
    rw [e₁]
    repeat' first
      | with_reducible exact index_three _
      | with_reducible exact box_power _
      | with_reducible apply approximation_growth_bounds.Le.add
      | with_reducible apply approximation_growth_bounds.Le.mul
      | with_reducible apply approximation_growth_bounds.Le.pow
      | with_reducible apply approximation_growth_bounds.Le.le_factorial
      | with_reducible apply approximation_growth_bounds.Le.max
      | with_reducible apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.ceil_2
      | with_reducible apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.bounded_of_le
      | with_reducible apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.add
      | with_reducible apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.mul
      | with_reducible apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.pow
      | with_reducible apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.max
      | with_reducible apply approximation_growth_bounds.Le.le_step_two_product_cardinality
      | with_reducible apply approximation_growth_bounds.Le.le_step_three_product_cardinality
      | (apply approximation_growth_bounds.Le.le_of_le_x; decide)
      | (apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.le_of_le_x; norm_num; done)), ?_⟩
  clear e₁ card_le_two_pow_threshold
  intro L _ _ _ T hT κ _ x X₂ C D₀ M N J O sup_intermediate_field B k_subset_k' hN hκ hx left_kernel_of_one_minus_eps hC hS hO hB homogeneous_independent_count_bound
  classical
  have := hT.isAlgebraic_field
  obtain ⟨e, he, hu⟩ := prim (kernel_sub T) L κ x
  rw [← k_subset_k'] at he hu
  set u := ∑ i, (e i : L) * x i with h_u_fourth_bound
  have hi : IsIntegral (kernel_sub T) u := Algebra.IsIntegral.isIntegral u
  have : FiniteDimensional (kernel_sub T) sup_intermediate_field := hu ▸ IntermediateField.adjoin.finiteDimensional hi
  have hN' : degree_2 T u = N := by rw [← hN, ← hu, IntermediateField.adjoin.finrank hi]; rfl
  have extended_dimension_count : u ∈ sup_intermediate_field := hu ▸ IntermediateField.mem_adjoin_simple_self _ u
  have h_kronecker_mem : ∀ i, T i ∈ sup_intermediate_field := fun i => sup_intermediate_field.algebraMap_mem ⟨T i, mem_adjoin_range_T T i⟩
  set W := X₂ + N + D₀ + M + 2 with hW
  have hc := hc W (by omega)
  obtain ⟨X, hX⟩ : ∃ X, X = var_in_poly_filtration W := ⟨_, rfl⟩
  have period_matrix_col0 : (n + 4) * W ≤ X := hX ▸ Nat.mul_le_mul_left _ (Nat.le_self_pow (by norm_num) W)
  have third_moment_residual : ∀ a b d, a ≤ W → b ≤ W → d ≤ W → a * (b * d) ≤ X := fun a b d ha hb hd => by
    calc _ ≤ W * (W * W) := Nat.mul_le_mul ha (Nat.mul_le_mul hb hd)
      _ = 1 * W ^ 3 := by ring
      _ ≤ X := hX ▸ Nat.mul_le_mul_right _ (by omega)
  have fourth_moment_residual : 4 * W ≤ X := (Nat.mul_le_mul_right W (by omega)).trans period_matrix_col0
  have h_val_eq_max : (n + 1) * D₀ + 2 * N ≤ X := by
    have := Nat.mul_le_mul_left (n + 1) (show D₀ ≤ W by omega)
    have e : (n + 4) * W = (n + 1) * W + 3 * W := by ring
    omega
  have one_le_two_pow_nat : ∀ Y : ℕ, (1 : ℝ) ≤ 2 ^ Y := fun Y => one_le_pow₀ one_le_two
  have coeff_map_sum : lattice_reindexing_linear_maps T u X₂ (2 ^ X) := (lattice_reindexing_linear_maps.G_sum Finset.univ fun i _ => (((lattice_reindexing_linear_maps.natCast (e i)).mono le_rfl (B' := (N : ℝ) ^ 2)
    (by exact_mod_cast hN ▸ he i)).mul (hx i))).mono (by omega)
    ((bounded_by_m.mul (a := X₂) ⟨by positivity, by exact_mod_cast hκ⟩ (((bounded_by_m.padic_alg_cl_nat_cast le_rfl).pow le_rfl).mul (bounded_by_m.prod_type_decidable X₂))).le (by omega))
  obtain ⟨sd, Δ, delta_ne_zero, -, ⟨b, pointwise_subset_of_family_eq, hb⟩, -⟩ := field_sum_sq_bound _ L T hT u X₂ _ (one_le_two_pow_nat X) coeff_map_sum
  rw [hN'] at sd pointwise_subset_of_family_eq
  obtain ⟨a, Δ', rfl, delta_ne_zero_3⟩ := (main_composite_result_height_bounds _ Δ 0 0 0).2.2 delta_ne_zero
  obtain ⟨δ, hδ⟩ := derivations_extend_to_transcendence_basis_proof _ L T hT (Pi.single 0 (T 0))
  have d0 : δ (T 0) = T 0 := by rw [hδ, Pi.single_eq_same]
  have d1 : ∀ i, i ≠ 0 → δ (T i) = 0 := fun i hi => by rw [hδ, Pi.single_eq_of_ne hi]
  choose g hg using embedding_extends_to_automorphism sup_intermediate_field
  have tower_height_base : B.card ≤ N := (Finset.card_le_univ B).trans_eq ((AlgHom.card (kernel_sub T) sup_intermediate_field L).trans hN)
  let μ := (Fin (n + 1) → Fin D₀) × Fin (degree_2 T u)
  let mon : μ → L := fun m => (∏ i, T i ^ (m.1 i : ℕ)) * u ^ (m.2 : ℕ)
  have lift_affine_point : ∀ m, mon m ∈ sup_intermediate_field := fun m => mul_mem (prod_mem fun i _ => pow_mem (h_kronecker_mem i) _) (pow_mem extended_dimension_count _)
  have sp : ∀ k ≤ N, lattice_reindexing_linear_maps T (u ^ k) (N * X₂) (2 ^ (X * X)) := fun k hk =>
    (coeff_map_sum.pow k).mono (Nat.mul_le_mul_right _ hk) ((bounded_by_m.prod_type_decidable X).pow (by omega)).2
  have sum_is_type_fn : ∀ m, lattice_reindexing_linear_maps T (mon m) ((n + 1) * D₀ + N * X₂) (2 ^ (X * X)) := fun m => by
    simpa using (lattice_reindexing_linear_maps.prod_2 Finset.univ fun i _ => ((lattice_reindexing_linear_maps.G_base_variable (T := T) i).pow (m.1 i)).mono (D' := D₀) (B' := 1)
      (by simp) (by simp)).mul (sp m.2 (hN' ▸ m.2.2.le))
  have main := fun (m : μ) (t : Fin M × Fin B.card) => det_valuation δ ext refl h4 reduction_coordinate_height_dichotomy hT d0 d1 hN left_kernel_of_one_minus_eps hC hS hO hB g hg
    (Δ' ^ (2 * (relation_module N t.1).card)) (mul_mem (lift_affine_point m) (pow_mem extended_dimension_count t.2)) (D := (n + 1) * D₀ + 2 * N * X₂)
    (D₁ := 2 * (relation_module N t.1).card * (N ^ 2 * X₂) + X ^ c₀) (e := a * (2 * (relation_module N t.1).card)) (k := t.1)
    (one_le_mul_of_one_le_of_one_le (one_le_two_pow_nat _) (one_le_two_pow_nat _)) (one_le_two_pow_nat (f1 W))
    (((sum_is_type_fn m).mul (sp t.2 (t.2.2.le.trans tower_height_base))).mono (le_of_eq (by ring)) le_rfl) (by
      have cl : (relation_module N t.1).card ≤ X := (index_set_card_bound N t.1).trans (third_moment_residual _ _ _ (by omega) (by omega) (by omega))
      have hq : T_structure ((∏ i, MvPolynomial.X (some i) ^ (m.1 i : ℕ)) * MvPolynomial.X none ^ (m.2 + t.2 : ℕ)) X (2 ^ X) :=
        fun s ρ r1 r2 => by
          simp only [map_mul, map_prod, map_pow, MvPolynomial.aeval_X, norm_mul, norm_prod, norm_pow]
          have nat_index_eq : ∏ i, ‖s (some i)‖ ^ (m.1 i : ℕ) ≤ ρ ^ ((n + 1) * D₀) :=
            calc _ ≤ ∏ _i : Fin (n + 1), ρ ^ D₀ := by
                  gcongr ∏ _, ?_ with i
                  exact (pow_le_pow_left₀ (norm_nonneg _) (r2 _) _).trans (pow_le_pow_right₀ r1 (m.1 i).2.le)
              _ = _ := by simp [← pow_mul, mul_comm]
          have pair_two_eq_add : ‖s none‖ ^ (m.2 + t.2 : ℕ) ≤ ρ ^ (2 * N) := (pow_le_pow_left₀ (norm_nonneg _) (r2 _) _).trans
            (pow_le_pow_right₀ r1 (by have := m.2.2; have := t.2.2; omega))
          refine bound_mono_real (B := 1) (by positivity) ?_ r1 h_val_eq_max (one_le_two_pow_nat X)
          rw [one_mul, pow_add ρ]; exact mul_le_mul nat_index_eq pair_two_eq_add (by positivity) (by positivity)
      have s1 := bounded_matrix_structure_from_iteration _ L T hT δ 0 d0 d1 u X _ (relation_module N t.1) (by omega) (coeff_map_sum.mono (by omega) le_rfl) (by omega) hq cl
        fun p hp => by
          obtain ⟨-, field_extension_valuation_closure, existence_of_t_and_pi⟩ := (index_set_membership (e := p.1) (m := p.2)).1 hp
          have := third_moment_residual 1 p.1 t.1 (by omega) (by omega) (by omega)
          omega
      have s2 := ((pointwise_subset_of_family_eq.pow (2 * (relation_module N t.1).card)).mul s1).mono le_rfl (B' := 2 ^ f1 W)
        (((((bounded_by_m.computable_binary_composition_computable_function_closure_5 X).pow (m := X) (by have := third_moment_residual 1 N N (by omega) (by omega) (by omega); rw [sq]; omega)).pow
          (m := 2 * X) (by omega)).mul (bounded_by_m.prod_type_decidable _)).le (le_of_eq (by rw [hX])))
      rw [← mul_assoc, ← mul_pow, mul_comm b, hb] at s2
      simpa [mon, pow_add, mul_pow, pow_mul, mul_assoc] using s2)
  choose cc G F l wronskian_valuation_bounds term_wlvqbu spectrum_map_composition zmod_two_2 using main
  have hκ' := algebraic_independence_implies_property (algebraic_independent_shifted hT.1)
  have h_homogeneous_dynamics : Fintype.card μ = N * D₀ ^ (n + 1) := by simp [μ, hN', mul_comm]
  have h_card_bound_24 : Fintype.card μ ≤ obtain_nu W := by
    rw [h_homogeneous_dynamics, mul_comm]; exact Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) (by omega)
  obtain ⟨z, z0, hz, integral_root_selector⟩ := linear_map_preserves_reduction sg (algebraic_independent_shifted hT.1) cc G F _ _ (fun t => pow_ne_zero _ (hκ'.map_ne_zero_2 (drop_first_var_nonzero_of_not_div left_kernel_of_one_minus_eps)))
    (fun t => hκ'.map_ne_zero_2 (by rw [map_pow]; exact pow_ne_zero _ (drop_first_var_nonzero_of_not_div delta_ne_zero_3))) term_wlvqbu zmod_two_2
    (D := (n + 1) * D₀ + 2 * N * X₂ + (C + 1) * M) (B := 2 ^ f2 W)
    (fun m t i => (wronskian_valuation_bounds m t i).trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ t.1.2.le) _)) Nat.one_le_two_pow
    (fun m t s => by
      have := ((p1 _ _ _ _ (spectrum_map_composition m t)).2 s).trans (((bounded_by_m.padic_alg_cl_nat_cast (Y := X) (by omega)).mul ((bounded_by_m.padic_alg_cl_nat_cast (Y := X) (by omega)).mul
        ((bounded_by_m.computable_binary_composition_computable_function_closure_5 _).pow (m := X) (by omega)))).le (b := f2 W) (le_of_eq (by rw [hX])))
      exact_mod_cast this) (by rw [h_homogeneous_dynamics]; simpa using homogeneous_independent_count_bound)
  set Ψ := ∑ m, (z m : L) * mon m with hΨ
  have h_psi_analytic : Ψ ∈ sup_intermediate_field := sum_mem fun m _ => mul_mem (intCast_mem _ _) (lift_affine_point m)
  have iterated_shift_composition : triple_span_set T u ∈ sup_intermediate_field := by
    rw [triple_span_set, aeval_eq_polynomial_sum]; exact sum_mem fun i _ => mul_mem (sup_intermediate_field.algebraMap_mem _) (pow_mem extended_dimension_count i)
  have h_psi_ne_zero_2 : Ψ ≠ 0 := fun e => z0 (monomial_prod_zero hT.1 u D₀ z e)
  have h_disjoint_sum := lattice_reindexing_linear_maps.G_sum Finset.univ fun m _ => ((lattice_reindexing_linear_maps.int_cast_mem (T := T) (z m)).mono le_rfl
    (B' := (Fintype.card μ * 2 ^ f2 W) ^ Fintype.card μ) (by exact_mod_cast integral_root_selector m)).mul (sum_is_type_fn m)
  refine ⟨⟨Ψ * triple_span_set T u, mul_mem h_psi_analytic iterated_shift_composition⟩, fun e => mul_ne_zero h_psi_ne_zero_2 (minpoly_derivative_nonzero u) (congrArg Subtype.val e),
    (h_disjoint_sum.mul sd).mono (le_of_eq (by ring)) ((((bounded_by_m.padic_alg_cl_nat_cast h_card_bound_24).mul ((((bounded_by_m.padic_alg_cl_nat_cast h_card_bound_24).mul (bounded_by_m.prod_type_decidable _)).pow h_card_bound_24).mul (bounded_by_m.prod_type_decidable _))).mul
      ((bounded_by_m.computable_binary_composition_computable_function_closure_5 X).pow (m := X) (by omega))).le (le_trans (le_of_eq (by rw [hX])) hc)), fun ι hι => ?_⟩
  have d := valuation_ring_element_in_valuation hT.1 hO
  obtain ⟨hK, hL, hL'⟩ := hO.safe_pair_index δ hT.1 d0 d1
  have subtype_base_element : ∀ (g : L ≃ₐ[kernel_sub T] L), ∀ a ∈ over_element_in_subring T, O.valuation (g a) ≤ 1 := fun g a ha =>
    (O.valuation_le_one_iff _).2 (hO.over_element_in_subring (ringHom_maps_adjoin (g : L →+* L) (alg_equiv_fixes_T g) ha))
  have vanishing_lifting := valuation_vandermonde_bound (v := O.valuation) B (fun σ => g σ Ψ) (fun σ => g σ u) (fun σ => subtype_base_element _ _ coeff_map_sum.1)
    (γ := O.valuation (T 0) ^ M) (fun i hi => by
      have m1 : Ψ * u ^ i ∈ over_element_in_subring T := mul_mem h_disjoint_sum.1 (pow_mem coeff_map_sum.1 i)
      obtain ⟨b, hb⟩ := d.ratio_in_field hB M ⟨_, mul_mem h_psi_analytic (pow_mem extended_dimension_count i)⟩ fun σ => hO.over_element_in_subring (alg_closed_stability_under_map σ m1)
      simp only [← hg] at hb
      simp only [← map_pow (g _), ← map_mul (g _)]
      refine d.cone_finite_set_vanishing δ d0 hL hL' N M (O.valuation.map_sum_le fun σ _ => subtype_base_element _ _ m1) hb fun k hk => ?_
      have e1 : prod_linear_derivation_polynomial δ (relation_module N k) (Ψ * u ^ i) = ∑ m, (z m : L) * prod_linear_derivation_polynomial δ (relation_module N k) (mon m * u ^ i) := by
        rw [hΨ, Finset.sum_mul, map_sum]
        exact Finset.sum_congr rfl fun m _ => by rw [mul_assoc, operator_commutes_with_kernel_multiplication δ (δ.map_intCast _)]
      have e2 : prod_linear_derivation_polynomial δ (relation_module N k) (∑ σ ∈ B, g σ (Ψ * u ^ i)) / T 0 ^ k = ∑ m, (z m : L) *
          (∑ σ ∈ B, g σ (prod_linear_derivation_polynomial δ (relation_module N k) (mon m * u ^ i)) / T 0 ^ k - cc m (⟨k, hk⟩, ⟨i, hi⟩)) := by
        simp only [mul_sub, Finset.sum_sub_distrib, hz, sub_zero, Finset.mul_sum]
        rw [Finset.sum_comm, map_sum, Finset.sum_div]
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [operator_equivariance δ _ (derivation_commutes_with_galois_automorphism δ hK _), e1, map_sum, Finset.sum_div]
        exact Finset.sum_congr rfl fun m _ => by rw [map_mul, map_intCast, mul_div_assoc]
      refine (div_lt_one₀ (pow_pos d.to_nat_primrec k)).1 ?_
      change _ / O.valuation (T 0) ^ k < 1
      rw [← map_pow, ← map_div₀, e2]
      refine O.valuation.map_sum_lt one_ne_zero fun m _ => ?_
      rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' (valuation_int_le_one_transcendence_valuation_bounds _ _)) (l m (⟨k, hk⟩, ⟨i, hi⟩))) hι
  have inj : Function.Injective fun σ => g σ u := fun σ σ' e =>
    IntermediateField.algHom_ext_of_eq_adjoin _ hu.symm fun y hy => by
      obtain rfl : y = u := hy
      rw [← hg, ← hg]; exact e
  obtain ⟨s, e_operator_linear_combination, hs⟩ := derivative_minpoly_factorization (K := kernel_sub T) (g ι u)
  obtain ⟨s', rfl⟩ := Multiset.le_iff_exists_add.1 ((Multiset.le_iff_subset (((B.erase ι).nodup).map inj)).2
    (show (B.erase ι).val.map (fun σ => g σ u) ⊆ s from fun y hy => by
      obtain ⟨σ, hσ, rfl⟩ := Multiset.mem_map.1 hy
      exact (hs _).2 ⟨fun e => Finset.ne_of_mem_erase hσ (inj e), g σ * (g ι)⁻¹, by simp⟩))
  rw [minpoly.algEquiv_eq, aeval_algHom_apply, Multiset.map_add, Multiset.prod_add, Multiset.map_map] at e_operator_linear_combination
  rw [← hg]
  change O.valuation (g ι (Ψ * aeval u _)) ≤ _
  rw [map_mul (g ι), e_operator_linear_combination, ← mul_assoc, map_mul]
  refine (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 (multiset_prod_mem _ fun y hy => ?_))).trans vanishing_lifting
  obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 hy
  obtain ⟨-, g', rfl⟩ := (hs r).1 (Multiset.mem_add.2 (.inr hr))
  exact sub_mem ((O.valuation_le_one_iff _).1 (subtype_base_element _ _ coeff_map_sum.1)) ((O.valuation_le_one_iff _).1 (subtype_base_element (g' * g ι) _ coeff_map_sum.1))
end matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds
end

section
namespace matrix_quadratic_form_bounds.number_theoretic_transfer.height_bound_thue_siegel
open NumberField
theorem bounded_prime_gap_conjecture_base_case : bounded_prime_gap_conjecture := by
  intro R₀ hR
  refine ⟨7, le_trans (by norm_num) hR, fun Y sc_reaches_class homogeneous_valuation_norm_bounds theta_nonvanishing_bound hN => by_contra fun h => ?_⟩
  push Not at h
  have n0 : Y ^ 7 ≠ 0 := by positivity
  have c1 : sc_reaches_class.primeFactors.card ≤ Y := by
    refine (Nat.pow_le_pow_iff_right one_lt_two).1 (le_trans ?_
      ((Nat.le_of_dvd theta_nonvanishing_bound (Nat.prod_primeFactors_dvd sc_reaches_class)).trans hN))
    exact Finset.pow_card_le_prod _ _ _ fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
  have c2 : (Nat.primesLE (Y ^ 7)).card ≤ 2 * Y + 1 := by
    have sub : Nat.primesLE (Y ^ 7) ⊆ Finset.range (Y + 1) ∪ sc_reaches_class.primeFactors := fun p hp => by
      obtain ⟨a, b⟩ := Nat.mem_primesLE.1 hp
      rcases le_or_gt p Y with c | c
      · exact Finset.mem_union_left _ (Finset.mem_range.2 (by omega))
      · exact Finset.mem_union_right _ (b.mem_primeFactors (h p b c a) theta_nonvanishing_bound.ne')
    have := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
    rw [Finset.card_range] at this
    omega
  have matrix_divisibility_implies_subspace_preservation : Y ^ 7 + 1 ≤ 2 ^ (Y * 7) := by
    rw [pow_mul]; exact Nat.pow_lt_pow_left Nat.lt_two_pow_self (by norm_num)
  have four_element_fin_vector : Nat.lcmUpto (Y ^ 7) ≤ (2 ^ (Y * 7)) ^ (2 * Y + 1) := by
    rw [Nat.lcmUpto_eq_prod_pow_log]
    exact (Finset.prod_le_pow_card _ _ _ fun p _ => (Nat.pow_log_le_self p n0).trans ((Nat.le_succ _).trans matrix_divisibility_implies_subspace_preservation)).trans
      (Nat.pow_le_pow_right (by positivity) c2)
  have shifted_cl_index := (Chebyshev.two_pow_le_mul_lcmUpto (Y ^ 7)).trans (Nat.mul_le_mul matrix_divisibility_implies_subspace_preservation four_element_fin_vector)
  rw [← pow_succ', ← pow_mul, Nat.pow_le_pow_iff_right one_lt_two] at shifted_cl_index
  have main_result_104 : 2 ^ 5 * Y ^ 2 ≤ Y ^ 7 := by
    rw [show Y ^ 7 = Y ^ 5 * Y ^ 2 by ring]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left homogeneous_valuation_norm_bounds 5)
  nlinarith
end matrix_quadratic_form_bounds.number_theoretic_transfer.height_bound_thue_siegel
end

section
namespace matrix_quadratic_form_bounds.number_theoretic_transfer.I
open MvPolynomial
open matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds
theorem vanishing_transfer_bounded_degree_intermediate (p1 : linear_recurrence_and_polynomial_bounds.poly_q) (st : linear_recurrence_and_polynomial_bounds.independent_elements_vanishing_transcendence_valuation_bounds) : vanishing_transfer_bounded_degree := fun m R₀ hR _ => ⟨5, approximation_growth_bounds.T_lower_bound_via_x 1 (le_trans (by norm_num) hR),
    fun σ _ L _ _ _ S X Y Z T ξ ev N h y2 hX morphism_evaluation_at_points f hf e => by
  have a1 := xi_i_in_T_span h
  have v : ∀ φ : integral_closure_with_rationals T →+* ℂ, val φ (N ^ Y * aeval ξ f) = N ^ Y * aeval (fun i => val φ (ξ i)) f := fun φ => by
    rw [valuation_val_mul φ (pow_mem (natCast_mem _ N) _) (aeval_in_over_ring _ a1 f), val_map_pow φ (natCast_mem _ N),
      val_phi_aeval φ a1]
    simp
  have nat_index_eq := Nat.mul_le_mul_right Y hX
  have pair_two_eq_add : X * (X * Y + (Y + X * Y) + 1) ≤ Z := (Nat.mul_le_mul hX (show _ ≤ Y ^ 4 by
    have := Nat.mul_le_mul_right (Y * Y) (Nat.mul_le_mul y2 y2)
    nlinarith)).trans (pow_succ' Y 4 ▸ morphism_evaluation_at_points)
  refine (mul_eq_zero.1 (st σ L T h.basis ℂ ev (N ^ Y * aeval ξ f) (X * Y) (X * Y + (Y + X * Y)) X Z h.indep
    ⟨?_, fun φ ρ h1 h2 => ?_⟩ (defect_le_self_pairing h (mul_mem (pow_mem (natCast_mem _ N) _) (aeval_in_over_ring _ (fun i =>
      IntermediateField.subset_adjoin _ _ (Set.mem_range_self i)) f))) ((Nat.mul_le_mul_left X (by omega)).trans pair_two_eq_add) pair_two_eq_add
    (by rw [v, funext h.ev_eq_z, e, mul_zero]))).resolve_left
      (pow_ne_zero _ (Nat.cast_ne_zero.2 h.pos.ne'))
  · rw [aeval_def, eval₂_eq, Finset.mul_sum]
    refine sum_mem fun μ hμ => ?_
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' ((le_totalDegree hμ).trans (p1 _ f _ _ hf).1)
    rw [pow_add, mul_mul_mul_comm, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    exact mul_mem (mul_mem (pow_mem (natCast_mem _ N) _) (intCast_mem _ _))
      (prod_mem fun i _ => mul_pow (N : L) _ _ ▸ pow_mem (h.hs i).1 _)
  · have := hf _ _ (one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_two) (one_le_pow₀ h1))
      (norm_xi_bound h φ h1 h2)
    rw [v, norm_mul, norm_pow, Complex.norm_natCast, pow_add, pow_add, pow_mul, pow_mul, mul_assoc,
      mul_assoc, ← mul_pow]
    exact mul_le_mul (pow_le_pow_left₀ N.cast_nonneg (by exact_mod_cast h.le) _) this (norm_nonneg _)
      (by positivity)⟩
theorem section_I_consequence (r : vanishing_transfer_bounded_degree) : is_relation_transfer_bounded := fun g M m R₀ hR hg₀ _ hm₀ => by
  obtain ⟨c, b₁, H⟩ := r m R₀ hR hm₀
  refine ⟨(2 * g + 2) * c, (by
    have index_three := fun j => approximation_growth_bounds.Le.le_of_le_R (j := j) (approximation_growth_bounds.T_lower_bound_via_x 1 hg₀)
    have box_power := fun j => approximation_growth_bounds.Le.le_of_le_R (j := j) (approximation_growth_bounds.up (k := 1) b₁)
    refine approximation_growth_bounds.up (approximation_growth_bounds.hensel_derivative_val_one_factorization (k := 1) hR ?_)
    repeat' first
      | with_reducible exact index_three _
      | with_reducible exact box_power _
      | with_reducible apply approximation_growth_bounds.Le.add
      | with_reducible apply approximation_growth_bounds.Le.mul
      | with_reducible apply approximation_growth_bounds.Le.pow
      | with_reducible apply approximation_growth_bounds.Le.le_factorial
      | with_reducible apply approximation_growth_bounds.Le.max
      | with_reducible apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.ceil_2
      | with_reducible apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.bounded_of_le
      | with_reducible apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.add
      | with_reducible apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.mul
      | with_reducible apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.pow
      | with_reducible apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.max
      | with_reducible apply approximation_growth_bounds.Le.le_step_two_product_cardinality
      | with_reducible apply approximation_growth_bounds.Le.le_step_three_product_cardinality
      | (apply approximation_growth_bounds.Le.le_of_le_x; decide)
      | (apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.le_of_le_x; norm_num; done)), fun σ _ L _ _ _ S X Z T ξ ev N I t h C0prime_lower_bound morphism_evaluation_at_points => ?_⟩
  obtain ⟨Y, parameter_y_at_least_one, y2, h_zero_set_cover⟩ : ∃ Y, 4 ^ g + 1 ≤ Y ∧ X + 1 ≤ Y ∧ Y ^ c ≤ Z := by
    have a1 : 4 ^ g ≤ X ^ (2 * g) := pow_mul X 2 g ▸ Nat.pow_le_pow_left (by nlinarith) g
    have a2 := Nat.one_le_pow g 4 (by norm_num)
    have a3 : X + 2 ≤ X ^ 2 := by nlinarith
    have := Nat.mul_le_mul a1 a3
    exact ⟨X ^ (2 * g + 2), by rw [pow_add]; nlinarith, by rw [pow_add]; nlinarith, pow_mul X _ c ▸ morphism_evaluation_at_points⟩
  have K : ∀ {f f' : MvPolynomial (Fin m) ℤ} {D D' B B'}, T_structure f D B → T_structure f' D' B' → D ≤ Y → D' ≤ Y →
      B + B' ≤ 2 ^ 2 → aeval S f = aeval S f' → aeval ξ f = aeval ξ f' := fun p p' d d' b e => by
    rw [← sub_eq_zero, ← map_sub] at e ⊢
    exact H σ L S X Y Z T ξ ev N h (by omega) (by omega) h_zero_set_cover _ (((p.mono d le_rfl).sub_2 (p'.mono d' le_rfl)).mono
      le_rfl (b.trans (pow_le_pow_right₀ one_le_two (by omega)))) e
  have x := T_structure.X (σ := Fin m)
  obtain ⟨T, c₁⟩ | ⟨Z, a, c₁⟩ := t
  · rintro ⟨q, h1, h2, h3, h4⟩
    have := q.1
    refine ⟨q, ?_, ?_, ?_, fun c => ?_⟩
    · simpa using K ((x I.χ).mul (product_card_bound_analytic_combinatorics T I.u)) T_structure.one_2 (by omega) (by omega) (by norm_num) (by simpa using h1)
    · simpa using K ((x I.χ').mul (product_card_bound_analytic_combinatorics T I.u')) T_structure.one_2 (by omega) (by omega) (by norm_num)
        (by simpa using h2)
    · simpa using K (x I.z) ((x (I.u c₁)).sub_2 (x (I.u' c₁))) (by omega) (by omega) (by norm_num)
        (by simpa using h3)
    · simpa using K ((x (I.u c)).sub_2 (x (I.u' c))) ((x I.z).mul (x (I.ρ c))) (by omega) (by omega)
        (by norm_num) (by simpa using h4 c)
  · rintro ⟨field_extension_valuation_closure, existence_of_t_and_pi, ev_negation_identity, h1, h2, h3, h4, q⟩
    refine ⟨field_extension_valuation_closure, existence_of_t_and_pi, ev_negation_identity, ?_, fun c => ?_, fun c hc => ?_, fun c hc => ⟨?_, ?_⟩, q⟩
    · simpa using K (x I.z) (x (I.u c₁)) (by omega) (by omega) (by norm_num) (by simpa using h1)
    · simpa using K (x (I.u' c)) (x (I.u c)) (by omega) (by omega) (by norm_num) (by simpa using h2 c)
    · simpa using K (x (I.u c)) (T_structure.C 0) (by omega) (by omega) (by norm_num) (by simpa using h3 c hc)
    · have := ev_negation_identity c
      have := ev_negation_identity c₁
      simpa using K ((x (I.u c)).pow (a c₁)) (((x I.z).pow (a c)).mul (x (I.ρ c))) (by omega) (by omega)
        (by norm_num) (by simpa using (h4 c hc).1)
    · simpa using K ((x (I.ρ c)).mul (x (I.ρ' c))) T_structure.one_2 (by omega) (by omega) (by norm_num)
        (by simpa using (h4 c hc).2)
end matrix_quadratic_form_bounds.number_theoretic_transfer.I
end

section
namespace matrix_quadratic_form_bounds.number_theoretic_transfer.weighted_summable_submodule
open matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds MvPolynomial Filter Topology
theorem transcendence_basis_auxiliary_bound (main_composite_result_height_bounds : linear_recurrence_and_polynomial_bounds.matrix_bound_from_data) (h3 : linear_recurrence_and_polynomial_bounds.ideal_generation_bounds) (field_sum_sq_bound : linear_recurrence_and_polynomial_bounds.fixed_field_degree_bound) : transcendence_basis_auxiliary_polynomial := by
  intro n q R₀ hR _ hq₀
  refine ⟨q + 4, (by
    have index_three := fun j => approximation_growth_bounds.Le.le_of_le_R (j := j) (approximation_growth_bounds.T_lower_bound_via_x 0 hq₀)
    refine approximation_growth_bounds.up (approximation_growth_bounds.hensel_derivative_val_one_factorization (k := 0) hR ?_)
    repeat' first
      | with_reducible exact index_three _
      | with_reducible apply approximation_growth_bounds.Le.add
      | with_reducible apply approximation_growth_bounds.Le.mul
      | with_reducible apply approximation_growth_bounds.Le.pow
      | with_reducible apply approximation_growth_bounds.Le.le_factorial
      | with_reducible apply approximation_growth_bounds.Le.max
      | with_reducible apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.ceil_2
      | with_reducible apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.bounded_of_le
      | with_reducible apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.add
      | with_reducible apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.mul
      | with_reducible apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.pow
      | with_reducible apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.max
      | with_reducible apply approximation_growth_bounds.Le.le_step_two_product_cardinality
      | with_reducible apply approximation_growth_bounds.Le.le_step_three_product_cardinality
      | (apply approximation_growth_bounds.Le.le_of_le_x; decide)
      | (apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.le_of_le_x; norm_num; done)), ?_⟩
  intro L _ _ _ T hT κ _ b N e Y hq hY h
  classical
  have := hT.isAlgebraic_field
  have one : (1 : ℝ) ≤ 2 ^ Y := one_le_pow₀ one_le_two
  let s : κ → MvPolynomial (Fin (n + 1)) ℤ := fun k => (N k : MvPolynomial (Fin (n + 1)) ℤ) * X 0 ^ e k
  have case_bound : ∀ {F : Type} [Field F] (t : Fin (n + 1) → F) k, eval_ring_hom_transcendence_valuation_bounds_3 t (s k) = N k * t 0 ^ e k := fun t k => by simp [s]
  have s0 : ∀ k, s k ≠ 0 := fun k => mul_ne_zero (Nat.cast_ne_zero.2 (h k).1.ne') (pow_ne_zero _ (X_ne_zero _))
  have extend_scalars_submodule_theta_series_lie_algebra : ∀ k, (N k * T 0 ^ e k : L) ∈ kernel_sub T := fun k => mul_mem (natCast_mem _ _) (pow_mem (mem_adjoin_range_T T 0) _)
  set u : κ → L := fun k => N k * T 0 ^ e k * b k with hu
  have du : ∀ k, linear_recurrence_and_polynomial_bounds.degree_2 T (u k) ≤ Y := fun k => by
    refine le_trans ?_ (h k).2.2
    unfold linear_recurrence_and_polynomial_bounds.degree_2
    have := IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (R := kernel_sub T) (b k))
    rw [← IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral _),
      ← IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral _)]
    exact IntermediateField.finrank_le_of_le_right (IntermediateField.adjoin_simple_le_iff.2
      (mul_mem ((IntermediateField.adjoin (kernel_sub T) {b k}).algebraMap_mem ⟨_, extend_scalars_submodule_theta_series_lie_algebra k⟩)
         (IntermediateField.mem_adjoin_simple_self _ _)))
  choose p pm pd perm_cond_apply _ using fun k => h3 _ L T hT (u k) (h k).2.1.1
  choose Δ delta_ne_zero h_coefficient_2 h_delta_3 w_poly_exists using fun k => (field_sum_sq_bound _ L T hT (u k) Y _ one (h k).2.1).2
  obtain ⟨a₀, J, h_wronskian_commute, left_kernel_of_one_minus_eps⟩ := (main_composite_result_height_bounds _ (∏ k, Δ k) 0 0 0).2.2 (Finset.prod_ne_zero_iff.2 fun k _ => delta_ne_zero k)
  have eisenstein_lambert_series : J ≠ 0 := fun h => left_kernel_of_one_minus_eps (h ▸ dvd_zero _)
  have h_dvd_prod : ∀ k, Δ k ∣ X 0 ^ a₀ * J := fun k => h_wronskian_commute ▸ Finset.dvd_prod_of_mem _ (Finset.mem_univ k)
  let a := a₀ + ∑ k, e k * (Y + 1)
  have a_prime_decomposition : ∀ k, e k * (Y + 1) + a₀ ≤ a := fun k => by
    have := Finset.single_le_sum (f := fun k => e k * (Y + 1)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
    omega
  have sd : ∀ k, mv_poly_int_to_complex_reindex n (s k) ∣ mv_poly_int_to_complex_reindex n (X 0) ^ e k := fun k => by
    have : IsUnit (mv_poly_int_to_complex_reindex n (N k)) := by
      rw [map_natCast, ← map_natCast (C : ℂ →+* _)]
      exact (IsUnit.mk0 _ (Nat.cast_ne_zero.2 (h k).1.ne')).map _
    simp only [s]
    rw [map_mul, map_pow, this.mul_left_dvd]
  have sigma_tendsto_at_top : ∀ k i, i ≤ Y + 1 → mv_poly_int_to_complex_reindex n (s k) ^ i * mv_poly_int_to_complex_reindex n (Δ k) ∣ mv_poly_int_to_complex_reindex n (X 0 * J) ^ (a + 1) := fun k i hi => by
    refine (mul_dvd_mul (pow_dvd_pow_of_dvd (sd k) i) (map_dvd _ (h_dvd_prod k))).trans ?_
    rw [map_mul, map_mul, map_pow, ← pow_mul, ← mul_assoc, ← pow_add, mul_pow]
    refine mul_dvd_mul (pow_dvd_pow _ ?_) (dvd_pow_self _ (by omega))
    have := Nat.mul_le_mul_left (e k) hi
    have := a_prime_decomposition k
    omega
  have fs : ∀ k, mv_poly_int_to_complex_reindex n (s k) ≠ 0 := fun k => (map_ne_zero_iff _ (mv_poly_int_to_complex_injective n)).2 (s0 k)
  have nd : ∀ k, (Polynomial.C (mv_poly_int_to_complex_reindex n (s k)) * Polynomial.X).natDegree = 1 := fun k =>
    Polynomial.natDegree_C_mul_X _ (fs k)
  let alg_hom_to_integral_closure : MvPolynomial (Fin (n + 1)) ℤ →+* integral_closure_with_rationals T := (eval_ring_hom_transcendence_valuation_bounds_3 T).codRestrict _ (aeval_in_over_ring _ (mem_adjoin_of_mem_transcendence_valuation_bounds T))
  have ev : ∀ k (x : integral_closure_with_rationals T), ((((p k).map alg_hom_to_integral_closure).eval x : integral_closure_with_rationals T) : L) = Polynomial.aeval (x : L) (minpoly (kernel_sub T) (u k)) ∧
      (((Polynomial.derivative ((p k).map alg_hom_to_integral_closure)).eval x : integral_closure_with_rationals T) : L) =
        Polynomial.aeval (x : L) (Polynomial.derivative (minpoly (kernel_sub T) (u k))) := fun k x => by
    rw [← Polynomial.eval_map_algebraMap, ← Polynomial.eval_map_algebraMap, ← Polynomial.derivative_map, ← perm_cond_apply,
      Polynomial.derivative_map, Polynomial.derivative_map]
    simp only [Polynomial.eval_map]
    exact ⟨Polynomial.hom_eval₂ _ alg_hom_to_integral_closure (integral_closure_with_rationals T).subtype x, Polynomial.hom_eval₂ _ alg_hom_to_integral_closure (integral_closure_with_rationals T).subtype x⟩
  have root_of_mapped_polynomial : ∀ k, ((p k).map alg_hom_to_integral_closure).eval ⟨u k, (h k).2.1.val_in_ring_of_int⟩ = 0 := fun k =>
    Subtype.ext ((ev k _).1.trans (minpoly.aeval _ _))
  refine ⟨J, a, ⟨fun k => ((p k).map (mv_poly_int_to_complex_reindex n)).comp (Polynomial.C (mv_poly_int_to_complex_reindex n (s k)) * Polynomial.X),
    mv_poly_int_to_complex_reindex n (X 0 * J) ^ (a + 1), pow_ne_zero _ ((map_ne_zero_iff _ (mv_poly_int_to_complex_injective n)).2 (mul_ne_zero (X_ne_zero _) eisenstein_lambert_series)),
    fun k => ?_, fun k => ?_⟩, left_kernel_of_one_minus_eps, ?_, rfl, fun k => ?_, fun φ k y hy => ?_, fun g k hg => ?_⟩
  · rw [Polynomial.leadingCoeff_comp (by rw [nd]; exact one_ne_zero), ((pm k).map _).leadingCoeff, one_mul,
      Polynomial.leadingCoeff_C_mul_X, (pm k).natDegree_map, pd]
    exact (Dvd.intro _ rfl).trans (sigma_tendsto_at_top k _ ((du k).trans (Nat.le_succ _)))
  · obtain ⟨A, B, hAB⟩ := w_poly_exists k (p k) (perm_cond_apply k)
    obtain ⟨c, hc⟩ := sigma_tendsto_at_top k 1 (by omega)
    have := congrArg (fun r => (r.map (mv_poly_int_to_complex_reindex n)).comp (Polynomial.C (mv_poly_int_to_complex_reindex n (s k)) * Polynomial.X)) hAB
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.add_comp, Polynomial.mul_comp,
      Polynomial.C_comp] at this
    refine ⟨Polynomial.C c * Polynomial.C (mv_poly_int_to_complex_reindex n (s k)) * (A.map (mv_poly_int_to_complex_reindex n)).comp (Polynomial.C (mv_poly_int_to_complex_reindex n (s k)) * Polynomial.X),
      Polynomial.C c * (B.map (mv_poly_int_to_complex_reindex n)).comp (Polynomial.C (mv_poly_int_to_complex_reindex n (s k)) * Polynomial.X), ?_⟩
    rw [Polynomial.derivative_comp, Polynomial.derivative_C_mul_X, Polynomial.derivative_map, hc, pow_one,
      Polynomial.C_mul, Polynomial.C_mul, ← this]
    ring
  · have box_power : ∀ k, T_structure (Δ k) (Y ^ 4) (2 ^ Y ^ 4) := fun k => by
      have d2 : linear_recurrence_and_polynomial_bounds.degree_2 T (u k) ^ 2 ≤ Y ^ 2 := Nat.pow_le_pow_left (du k) 2
      have y2 : Y + 1 ≤ Y ^ 2 := by nlinarith
      have := Nat.mul_le_mul y2 d2
      refine (h_coefficient_2 k).mono (by nlinarith) ?_
      rw [← pow_succ', ← pow_mul]
      exact pow_le_pow_right₀ one_le_two (by nlinarith)
    have box_scalar_multiple : Fintype.card κ * Y ^ 4 ≤ Y ^ (q + 4) := by
      rw [pow_add]
      exact Nat.mul_le_mul_right _ (hq.trans (Nat.lt_pow_self (by omega)).le)
    refine (main_composite_result_height_bounds _ J _ _ 0).2.1 a₀ (h_wronskian_commute ▸ (product_card_bound_analytic_combinatorics Finset.univ box_power).mono box_scalar_multiple ?_)
    rw [← pow_mul, mul_comm]
    exact pow_le_pow_right₀ one_le_two box_scalar_multiple
  · simp only []
    rw [Polynomial.natDegree_comp, nd, mul_one, (pm k).natDegree_map, pd]; exact du k
  · have e1 : φ.comp alg_hom_to_integral_closure = eval_ring_hom_transcendence_valuation_bounds_3 fun i => val φ (T i) := ringHom_ext' (RingHom.ext_int _ _) fun i => by
      rw [adjoin_aeval_eq, aeval_X, val_apply_coe φ (mem_adjoin_of_mem_transcendence_valuation_bounds T i)]; exact congrArg φ (Subtype.ext (aeval_X (R := ℤ) T i))
    have e2 := congrArg φ (root_of_mapped_polynomial k)
    rw [Polynomial.eval_map, Polynomial.hom_eval₂, e1, ← val_apply_coe φ (h k).2.1.val_in_ring_of_int, ← hy, map_zero] at e2
    have phi_preserves_sum_condition : eval (card_fin_func_bound fun i => val φ (T i)) (mv_poly_int_to_complex_reindex n (s k)) = N k * val φ (T 0) ^ e k :=
      (RingHom.congr_fun (mv_poly_eval_compat _) _).trans (case_bound _ k)
    simp only [good_uniformization_hypotheses.eval_mod_p, Polynomial.map_comp, Polynomial.eval_comp, Polynomial.map_map, mv_poly_eval_compat, Polynomial.map_mul,
      Polynomial.map_C, Polynomial.map_X, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, phi_preserves_sum_condition]
    rwa [Polynomial.eval_map]
  · have bound_q_P : g (u k) ∈ integral_closure_with_rationals T := ringHom_maps_adjoin_set (g : L →+* L) (alg_equiv_fixes_T g) (h k).2.1.val_in_ring_of_int
    have unit_determinant_in_group : g (u k) - u k = (g (b k) - b k) * (N k * T 0 ^ e k) := by
      simp only [hu, map_mul, map_natCast, map_pow, alg_equiv_fixes_T]; ring
    have g_at_base : g (u k) - u k ≠ 0 := by
      rw [unit_determinant_in_group, ← case_bound]; exact mul_ne_zero (sub_ne_zero.2 hg) ((algebraic_independence_implies_property hT.1).map_ne_zero_2 (s0 k))
    obtain ⟨c, hc⟩ := ((p k).map alg_hom_to_integral_closure).binomExpansion ⟨u k, (h k).2.1.val_in_ring_of_int⟩ (⟨_, bound_q_P⟩ - ⟨u k, (h k).2.1.val_in_ring_of_int⟩)
    rw [add_sub_cancel, root_of_mapped_polynomial] at hc
    have hc' := congrArg Subtype.val hc
    push_cast at hc'
    rw [(ev k _).1, (ev k _).2, Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero] at hc'
    have rel_iff_char_equiv : linear_recurrence_and_polynomial_bounds.triple_span_set T (u k) = -(c * (g (u k) - u k)) :=
      mul_right_cancel₀ g_at_base (by unfold linear_recurrence_and_polynomial_bounds.triple_span_set; linear_combination -hc')
    obtain ⟨b', hb', b_prime_decomposition⟩ := h_delta_3 k
    obtain ⟨r, hr⟩ := h_dvd_prod k
    have bounded_rational_projection_from_linear_map := congrArg (eval_ring_hom_transcendence_valuation_bounds_3 T) hr
    simp only [map_mul, map_pow, adjoin_aeval_eq, aeval_X] at bounded_rational_projection_from_linear_map
    refine ⟨-(eval_ring_hom_transcendence_valuation_bounds_3 T (s k * r * X 0 * J ^ a₀) * c * b'), neg_mem (mul_mem (mul_mem (aeval_in_over_ring _ (mem_adjoin_of_mem_transcendence_valuation_bounds T) _) c.2) hb'.val_in_ring_of_int),
      a₀ + 1, ?_⟩
    rw [rel_iff_char_equiv, unit_determinant_in_group] at b_prime_decomposition
    simp only [map_mul, map_pow, case_bound]
    simp only [adjoin_aeval_eq, aeval_X]
    linear_combination (aeval T r * T 0 * aeval T J ^ a₀) * b_prime_decomposition - (T 0 * aeval T J ^ a₀) * bounded_rational_projection_from_linear_map
end matrix_quadratic_form_bounds.number_theoretic_transfer.weighted_summable_submodule
end

section
namespace matrix_quadratic_form_bounds.number_theoretic_transfer.I
open Filter Topology Matrix MvPolynomial
open matrix_quadratic_form_bounds.good_uniformization_hypotheses matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds
variable {g M : ℕ}
theorem main_combinatorial_estimate_under_symplectic_hypotheses (sum_type_cardinality_bound : inductive_hypothesis) (a2 : matrix_quadratic_form_bounds.index_type_option) (j_cusp_form_discriminant_decay : good_uniformization_hypotheses.s_unit_equation_bound) (group_action_cocycle : good_uniformization_hypotheses.group_action_analytic_cocycle) (c0 : good_uniformization_hypotheses.valuation_etale_compatibility) (mv_poly_add_coeff : good_uniformization_hypotheses.field_ring_hom_injective_nonsingular_lift) (c2 : good_uniformization_hypotheses.connected_component_subgroup) (rho_inv_mul_eq_one : good_uniformization_hypotheses.int_2x2_matrix) (p1 : linear_recurrence_and_polynomial_bounds.poly_q)
    (eval_option_sum : linear_recurrence_and_polynomial_bounds.field_extension_lift_root_data) (d1 : group_double_covering_embedding) (d2 : pairing_axiom) (pr : pairwise_comparison_property) (re : vanishing_transfer_bounded_degree) (homogeneous_ideal_generation : transcendence_basis_auxiliary_polynomial) (op : embedding_continuity) : main_statement_part1 :=
    fun g M m n lv R₀ hR l_nonneg hm₀ hn₀ => by
  classical
  choose 𝓔 mu_prime_at_base weighted_finsupp_sum_def E2 using l_nonneg.2.2
  obtain ⟨-, ⟨𝒯, lv, hT⟩, -⟩ := lv
  obtain ⟨nat_matrix_to_real, b₁, R⟩ := re m R₀ hR hm₀
  obtain ⟨c, b₂, Eq⟩ := homogeneous_ideal_generation n m R₀ hR hn₀ hm₀
  obtain ⟨k, e₁, hk⟩ : ∃ k, k = R₀ + 8 * M ^ 2 + 1 ∧ ∀ Y ≥ k, T_structure (MvPolynomial.X (none : Option (extended_index_type_sieve_bilinear_intersection_axioms g M)) ^ (8 * M ^ 2) - 1) Y (2 ^ Y) ∧
      ∀ c₀, ∀ f ∈ 𝓔 c₀, T_structure f Y (2 ^ Y) := ⟨_, rfl, fun Y hY => ⟨approximation_growth_bounds.binomial_coefficient_bound_approximation_growth_bounds _ (by omega), fun c₀ f hf =>
        approximation_growth_bounds.mv_poly_height_bound_mono (mu_prime_at_base c₀ f hf) (by omega)⟩⟩
  refine ⟨n + 2 + (c + 1) + (m + (k + 1) * nat_matrix_to_real), (by
    have index_three := fun j => approximation_growth_bounds.Le.le_of_le_R (j := j) (approximation_growth_bounds.T_lower_bound_via_x 1 hn₀)
    have box_power := fun j => approximation_growth_bounds.Le.le_of_le_R (j := j) (approximation_growth_bounds.T_lower_bound_via_x 1 hm₀)
    have box_scalar_multiple := fun j => approximation_growth_bounds.Le.le_of_le_R (j := j) (approximation_growth_bounds.T_lower_bound_via_x 1 l_nonneg.1.le.1)
    have card_le_two_pow_threshold := fun j => approximation_growth_bounds.Le.le_of_le_R (j := j) (approximation_growth_bounds.T_lower_bound_via_x 1 (le_refl R₀))
    have complex_expression_le_bound := fun j => approximation_growth_bounds.Le.le_of_le_R (j := j) (approximation_growth_bounds.up (k := 1) b₁)
    have bound_le_two_pow_threshold := fun j => approximation_growth_bounds.Le.le_of_le_R (j := j) (approximation_growth_bounds.up (k := 1) b₂)
    refine approximation_growth_bounds.up (approximation_growth_bounds.hensel_derivative_val_one_factorization (k := 1) hR ?_)
    rw [e₁]
    repeat' first
      | with_reducible exact index_three _
      | with_reducible exact box_power _
      | with_reducible exact box_scalar_multiple _
      | with_reducible exact card_le_two_pow_threshold _
      | with_reducible exact complex_expression_le_bound _
      | with_reducible exact bound_le_two_pow_threshold _
      | with_reducible apply approximation_growth_bounds.Le.add
      | with_reducible apply approximation_growth_bounds.Le.mul
      | with_reducible apply approximation_growth_bounds.Le.pow
      | with_reducible apply approximation_growth_bounds.Le.le_factorial
      | with_reducible apply approximation_growth_bounds.Le.max
      | with_reducible apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.ceil_2
      | with_reducible apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.bounded_of_le
      | with_reducible apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.add
      | with_reducible apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.mul
      | with_reducible apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.pow
      | with_reducible apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.max
      | with_reducible apply approximation_growth_bounds.Le.le_step_two_product_cardinality
      | with_reducible apply approximation_growth_bounds.Le.le_step_three_product_cardinality
      | (apply approximation_growth_bounds.Le.le_of_le_x; decide)
      | (apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.le_of_le_x; norm_num; done)), fun L _ _ _ I c₀ t τ τ' S X Z T ξ ev N D morphism_evaluation_at_points => ?_⟩
  have C0prime_lower_bound := D.two
  have equiv_fin_to_finsupp : ∀ {a}, a ≤ n + 2 + (c + 1) + (m + (k + 1) * nat_matrix_to_real) → X ^ a ≤ X ^ _ :=
    Nat.pow_le_pow_right (by omega)
  have a1 := xi_i_in_T_span D.mod
  have galois_pullback_actions : 0 < 8 * M ^ 2 := by have := lv.1; positivity
  have approx_of_leq_R : ∀ j, cond j τ' τ ∈ symm_implies g ∧ rational_theta_series M (cond j τ' τ) c₀ ≠ 0 ∧
      boltzmann_factor M c₀ (cond j τ' τ) = fun c => S (cond j I.u' I.u c) := fun j => j.rec
    ⟨D.loc.1, D.loc.2.2.1, funext fun c => (D.loc.2.2.2.2.2 c).1.symm⟩
    ⟨D.loc.2.1, D.loc.2.2.2.1, funext fun c => (D.loc.2.2.2.2.2 c).2.symm⟩
  have h_loc_nested := D.loc.2.2.2.2.1
  obtain ⟨parameter_y_at_least_one, y2⟩ := hk (X ^ (k + 1)) ((Nat.le_succ k).trans (Nat.lt_pow_self C0prime_lower_bound).le)
  have xl : X ≤ X ^ (k + 1) := Nat.le_self_pow k.succ_ne_zero X
  replace R := fun (u : extended_index_type_sieve_bilinear_intersection_axioms g M → Fin m) f h => R _ L S X _ Z T ξ ev N D.mod (C0prime_lower_bound.trans xl) xl
    (pow_mul X _ nat_matrix_to_real ▸ (equiv_fin_to_finsupp (by omega)).trans morphism_evaluation_at_points) _ (preserved_under_rename_analytic_combinatorics (f := f) h fun o => Option.elim o I.ζ u)
  obtain ⟨J, a, Q, field_extension_valuation_closure, existence_of_t_and_pi, ev_negation_identity, existence_of_z_v_t_pi, field_extension_rational_function_closure, pointwise_has_witness⟩ := Eq L T D.mod.basis (Fin m) ξ (fun _ => N) (fun _ => 0) X
    (Fintype.card_fin m).le C0prime_lower_bound fun i => ⟨D.mod.pos, by simpa using D.mod.hs i,
      defect_le_self_pairing D.mod (IntermediateField.subset_adjoin _ _ (Set.mem_range_self i))⟩
  have witt_index_inr_inr_inr_inl : 1 + X ^ c ≤ X ^ (c + 1) := by
    have := Nat.one_le_pow c X (by omega)
    rw [pow_succ]; nlinarith
  have h_mono_bound := fun Y (h : X ^ (c + 1) ≤ Y) => ((T_structure.X 0).mul existence_of_t_and_pi).mono (witt_index_inr_inr_inr_inl.trans h) ((one_mul _).trans_le
    (pow_le_pow_right₀ one_le_two (show X ^ c ≤ Y by omega)))
  have b := basis_repr_decomposition eval_option_sum op D.mod (Q := Q) (fun φ i => field_extension_rational_function_closure φ i _ (by
    simp [valuation_val_mul φ (natCast_mem _ N) (a1 i)])) (i := I.ζ) galois_pullback_actions (sub_eq_zero.1 (by
      simpa using R I.u _ parameter_y_at_least_one (by
        have : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 lv.1.ne'
        simp only [map_sub, map_pow, rename_X, map_one, aeval_X, Option.elim, h_loc_nested, ex, sub_eq_zero]
        rw [← Complex.exp_nat_mul]
        convert Complex.exp_two_pi_mul_I using 2
        push_cast
        field_simp)))
  obtain ⟨T₀, nz_witness, h_t_prop_2⟩ := nz D.ty a1
  obtain ⟨U, u1, primrec_snd_unpair, witt_vector_generator_root_height_bounds_3_2⟩ := rho_inv_mul_eq_one g M 𝒯 lv c₀ T₀ ((hT _).2 nz_witness)
  have n0 : ∀ p ∈ torus_embedding_data T ξ, eval p.1 (int_to_complex_polynomial (rename_polynomial_with_factor J)) ≠ 0 → ∀ j, ∀ c ∈ T₀, p.2 (cond j I.u' I.u c) ≠ 0 := by
    rintro p ⟨φ, h1, h2⟩ h j c hc
    obtain ⟨G, -, e⟩ := D.div
    rw [h1, eval_mul_X0_identity, map_mul, aeval_X, e, valuation_val_mul φ (a1 _) (aeval_in_over_ring _ a1 G)] at h
    exact h2 _ ▸ h_t_prop_2 φ (left_ne_zero_of_mul (left_ne_zero_of_mul h)) j c hc
  have embed_real_vector := fun j => b.exp_linear_map c0 mv_poly_add_coeff group_action_cocycle U (Γ := form_preservation_diophantine g M) (u1 ▸ inf_le_left) (by
    rw [primrec_snd_unpair, witt_vector_generator_root_height_bounds_3_2]; exact fun _ h _ h' => equal_invariant_implies_gamma_twist sum_type_cardinality_bound a2 j_cusp_form_discriminant_decay lv h h') ev_negation_identity
    (fun s o => o.elim (∏ c ∈ T₀, s (cond j I.u' I.u c))⁻¹ fun c => s (cond j I.u' I.u c)) fun p hp h => by
      have and_of_pred : ∀ i, AnalyticAt ℂ (fun s : Fin m → ℂ => s i) p.2 := analyticAt_pi_iff.1 analyticAt_id
      refine ⟨analyticAt_pi_iff.2 fun o => o.rec ((Finset.analyticAt_fun_prod _ fun c _ => and_of_pred _).fun_inv
        (Finset.prod_ne_zero_iff.2 (n0 p hp.2 h j))) fun c => and_of_pred _, ?_⟩
      obtain ⟨τ₁, h1, h2, h3⟩ := E2 c₀ (fun c => p.2 (cond j I.u' I.u c)) (fun f hf => by
        obtain ⟨h0, φ, -, h2⟩ := hp
        have := congrArg (val φ) (R (cond j I.u' I.u) f (y2 c₀ f hf) (by
          rw [aeval_rename, ← weighted_finsupp_sum_def c₀ _ (approx_of_leq_R j).1 (approx_of_leq_R j).2.1 f hf, (approx_of_leq_R j).2.2, ← h_loc_nested]
          exact congrArg (aeval · f) (funext fun o => o.rec rfl fun _ => rfl)))
        rw [val_phi_aeval φ a1, ← funext h2, val_zero_eq_zero_cost_monotonicity_and_valuation_properties, aeval_rename] at this
        rw [← this, ← h_loc_nested, ← show p.2 I.ζ = S I.ζ from h0]
        exact congrArg (aeval · f) (funext fun o => o.rec rfl fun _ => rfl)) ⟨T₀, nz_witness, n0 p hp.2 h j⟩
      rw [primrec_snd_unpair, witt_vector_generator_root_height_bounds_3_2]
      exact ⟨_, canonical_element_in j_cusp_form_discriminant_decay nz_witness.1 h1 h2 h3 (n0 p hp.2 h j)⟩
  rw [primrec_snd_unpair, witt_vector_generator_root_height_bounds_3_2] at embed_real_vector
  have p0 : (card_fin_func_bound fun i => val ev (T i), S) ∈ torus_embedding_data T ξ := ⟨ev, rfl, fun i => (D.mod.ev_eq_z i).symm⟩
  have p1' : eval (card_fin_func_bound fun i => val ev (T i)) (int_to_complex_polynomial (rename_polynomial_with_factor J)) ≠ 0 := fun h => field_extension_valuation_closure (by
    rw [(mul_eq_zero.1 (D.mod.indep _ (h_mono_bound Z ((equiv_fin_to_finsupp (by omega)).trans morphism_evaluation_at_points)) ((eval_mul_X0_identity _ J).symm.trans
      h))).resolve_left (X_ne_zero 0)]
    exact dvd_zero _)
  obtain ⟨𝒮, Γ, ρ, h1, h2⟩ := lift_concat sum_type_cardinality_bound a2 j_cusp_form_discriminant_decay group_action_cocycle c0 c2 d1 d2 pr lv field_extension_valuation_closure (size p1 (preserved_under_rename_analytic_combinatorics (h_mono_bound _ le_rfl) _)
    (le_trans (by
      rw [Fintype.card_option, Fintype.card_fin, pow_add _ (n + 2)]
      exact Nat.mul_le_mul_right _ (Nat.lt_pow_self C0prime_lower_bound).le) (equiv_fin_to_finsupp (Nat.le_add_right _ _))))
    ((p1 _ J _ _ existence_of_t_and_pi).1.trans (equiv_fin_to_finsupp (by omega))) ev_negation_identity existence_of_z_v_t_pi (equiv_fin_to_finsupp (by rw [Fintype.card_fin]; omega)) pointwise_has_witness b
    (fun p hp => ⟨hp.1.trans h_loc_nested, hp.2⟩) embed_real_vector (v₀ := fun j => main_result_3_2 (cond j τ' τ)) (s₀ := S) fun j =>
      ⟨p1', ⟨rfl, p0⟩, canonical_element_in j_cusp_form_discriminant_decay nz_witness.1 (approx_of_leq_R j).1 (approx_of_leq_R j).2.1 (approx_of_leq_R j).2.2 (n0 _ p0 p1' j)⟩
  have fourier_transform_sum_b_identity := ((d2 g).2.2.2 fun j => main_result_3_2 (cond j τ' τ)).1
  exact ⟨J, 𝒮, Γ, ρ, h1, _, h2, rfl, (congrArg sym (fourier_transform_sum_b_identity false)).trans ((j_cusp_form_discriminant_decay g).1 τ D.loc.1),
    (congrArg sym (fourier_transform_sum_b_identity true)).trans ((j_cusp_form_discriminant_decay g).1 τ' D.loc.2.1), rfl⟩
end matrix_quadratic_form_bounds.number_theoretic_transfer.I
end

section
namespace matrix_quadratic_form_bounds.number_theoretic_transfer.R
open Matrix Complex Filter Topology
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (upper_triangle_function sym main_result_3_2 transcendence_flatness_framework product_formula_admissible approximation_structure_probabilistic_independence_bounds good_set_conditions upper_half_plane_abc_analytic_foundation fiber_action_on_point extend_action upper_to_real_block)
open matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds (IC over_element_in_subring integral_closure_with_rationals kernel_sub val eval_ring_hom_transcendence_valuation_bounds_3 cone_data_transcendence_cone_existence lattice_reindexing_linear_maps T_structure)
variable {g M m n : ℕ}
theorem exponent_bound_existence_gauss_sum_identities (m c : ℕ) (C : ℝ) : ∃ e : ℕ,
    e = (1 * m + 5 + 1 + 1 + 1) * c + (⌈C⌉₊ + (1 * m + 0 + 1 + 5 + 0 + 1)) ∧ ∀ (X Y d : ℕ) (Z : ℝ), 2 ≤ X → X ≤ Y → 0 ≤ Z → d ≤ X ^ m →
    (d + (X + 2 * (X * Z)) + 2) ^ c ≤ (Y + Z) ^ e ∧ C * ((d + 1) * (X + 2 * (X * Z)) + 1) ≤ (Y + Z) ^ e := by
  obtain ⟨k, e₁, hk⟩ : ∃ k : ℕ, k = ⌈C⌉₊ ∧ C ≤ k := ⟨_, rfl, Nat.le_ceil C⟩
  refine ⟨(1 * m + 5 + 1 + 1 + 1) * c + (k + (1 * m + 0 + 1 + 5 + 0 + 1)), by rw [e₁], fun X Y d Z h1 h2 h3 h4 => ?_⟩
  have a1 : (2 : ℝ) ≤ X := by exact_mod_cast h1
  have a2 : (X : ℝ) ≤ Y := by exact_mod_cast h2
  have hW : (2 : ℝ) ≤ Y + Z := by linarith
  have box_power : (X : ℝ) ≤ (Y + Z) ^ 1 := by rw [pow_one]; linarith
  have box_scalar_multiple : Z ≤ (Y + Z) ^ 1 := by rw [pow_one]; linarith
  have card_le_two_pow_threshold : (2 : ℝ) ≤ (Y + Z) ^ 1 := by rwa [pow_one]
  have complex_expression_le_bound : (d : ℝ) ≤ (Y + Z) ^ (1 * m) := le_trans (by exact_mod_cast h4) (torus_fourier_theta_series.power_le_exp_ge_two (by positivity) box_power m)
  have bound_le_two_pow_threshold : X + 2 * (X * Z) ≤ (Y + Z) ^ 5 := torus_fourier_theta_series.sum_le_exp_ge_two hW box_power (torus_fourier_theta_series.submodule_power_mul hW (by positivity) card_le_two_pow_threshold (torus_fourier_theta_series.submodule_power_mul hW h3 box_power box_scalar_multiple))
  have poly_struct_invariance : (1 : ℝ) ≤ (Y + Z) ^ 0 := by simp
  exact ⟨torus_fourier_theta_series.shift_le_iff hW (torus_fourier_theta_series.power_le_exp_ge_two (by positivity) (torus_fourier_theta_series.sum_le_exp_ge_two hW (torus_fourier_theta_series.sum_le_exp_ge_two hW complex_expression_le_bound bound_le_two_pow_threshold) card_le_two_pow_threshold) c) (Nat.le_add_right _ _),
    torus_fourier_theta_series.shift_le_iff hW (torus_fourier_theta_series.submodule_power_mul hW (by positivity) (hk.trans (torus_fourier_theta_series.k_le_two_r_pow_k hW k))
      (torus_fourier_theta_series.sum_le_exp_ge_two hW (torus_fourier_theta_series.submodule_power_mul hW (by positivity) (torus_fourier_theta_series.sum_le_exp_ge_two hW complex_expression_le_bound poly_struct_invariance) bound_le_two_pow_threshold) poly_struct_invariance)) (Nat.le_add_left _ _)⟩
theorem section_R_height_growth_or_lie_decomposition (sum_type_cardinality_bound : inductive_hypothesis) (p1 : linear_recurrence_and_polynomial_bounds.poly_q) (h3 : linear_recurrence_and_polynomial_bounds.ideal_generation_bounds) (analytic_zeta_polynomial_dependence_result : matrix_bound_from_data.form_preservation_diophantine) (integer_null_vector_existence_result : approximation_growth_bounds.coefficient_bound_approximation_growth_bounds) : main_statement_part2 := by
  rintro g M m n - R₀ hR ⟨gt_implies_trivial_gt, monoid_inequality_bound, -⟩ hm₀ -
  have hM := gt_implies_trivial_gt.to_nat_primrec
  have hC := integer_null_vector_existence_result g M R₀ gt_implies_trivial_gt
  obtain ⟨e, e₁, he⟩ := exponent_bound_existence_gauss_sum_identities m R₀ (approximation_growth_bounds.E 4 R₀)
  refine ⟨e, (by
    have index_three := fun j => approximation_growth_bounds.Le.le_of_le_R (j := j) (approximation_growth_bounds.T_lower_bound_via_x 4 hm₀)
    have box_power := fun j => approximation_growth_bounds.Le.le_of_le_R (j := j) (approximation_growth_bounds.T_lower_bound_via_x 4 (le_refl R₀))
    have box_scalar_multiple := fun j => approximation_growth_bounds.Le.le_of_le_R (j := j) (approximation_growth_bounds.up (k := 4) (le_refl (approximation_growth_bounds.E 4 R₀)))
    refine approximation_growth_bounds.up (approximation_growth_bounds.hensel_derivative_val_one_factorization (k := 4) hR ?_)
    rw [e₁]
    repeat' first
      | with_reducible exact index_three _
      | with_reducible exact box_power _
      | with_reducible exact box_scalar_multiple _
      | with_reducible apply approximation_growth_bounds.Le.add
      | with_reducible apply approximation_growth_bounds.Le.mul
      | with_reducible apply approximation_growth_bounds.Le.pow
      | with_reducible apply approximation_growth_bounds.Le.le_factorial
      | with_reducible apply approximation_growth_bounds.Le.max
      | with_reducible apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.ceil_2
      | with_reducible apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.bounded_of_le
      | with_reducible apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.add
      | with_reducible apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.mul
      | with_reducible apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.pow
      | with_reducible apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.max
      | with_reducible apply approximation_growth_bounds.Le.le_step_two_product_cardinality
      | with_reducible apply approximation_growth_bounds.Le.le_step_three_product_cardinality
      | (apply approximation_growth_bounds.Le.le_of_le_x; decide)
      | (apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.le_of_le_x; norm_num; done)), fun L _ _ _ I c₀ S X Z T ξ ev N Y J 𝒮 Γ ρ monomial_map_structure hX hY iteration_data W hW p hp ⟨q, a, q0, field_extension_valuation_closure, ha⟩ => ?_⟩
  obtain ⟨⟨hτ, -, h0, -, hz, hr⟩, φ, f1, f2⟩ := iteration_data.matrix_factorization_consequence p hp
  have hT : ∀ i, val φ (T i) = (a (finSuccEquiv n i) : ℂ) / q := fun i => by
    rw [← (ha _).2, f1, fin_succ_equiv_apply]
  have ratio_le_sum_cross : ∀ i, val φ (N * ξ i) = N * p.2.2 i := fun i => by
    rw [linear_recurrence_and_polynomial_bounds.valuation_val_mul φ (natCast_mem _ N) (mem_of_int_mul monomial_map_structure.pos (monomial_map_structure.hs i).1), linear_recurrence_and_polynomial_bounds.val_nat, f2]
  have hi : ∀ i, IsIntegral ℤ ((q : ℂ) ^ X * (N * p.2.2 i)) ∧ (minpoly ℚ ((q : ℂ) ^ X * (N * p.2.2 i))).natDegree ≤ X :=
    fun i => by
      obtain ⟨P, a1, a2, a3, a_le_t_minus_invR_times_J_with_Q⟩ := h3 _ L T monomial_map_structure.basis _ (monomial_map_structure.hs i).1
      have iterated_double_bound_ackermann_five := eval2_ring_hom_compatibility φ (monomial_map_structure.hs i).val_in_ring_of_int (P := P) (by
        rw [← Polynomial.eval_map, a3, Polynomial.eval_map_algebraMap, minpoly.aeval])
      simp only [hT, ratio_le_sum_cross] at iterated_double_bound_ackermann_five
      have := torus_fourier_theta_series.scaled_root_integrality_and_degree_bound a1 q0 (fun k => a2 ▸ (p1 _ _ _ _ (a_le_t_minus_invR_times_J_with_Q _ _ (one_le_pow₀ one_le_two) (monomial_map_structure.hs i) k)).1) _ iterated_double_bound_ackermann_five
      exact ⟨this.1, this.2.trans (a2 ▸ defect_le_self_pairing monomial_map_structure i)⟩
  obtain ⟨k, nat_index_eq, pair_two_eq_add, pair_three_eq_mul⟩ := torus_fourier_theta_series.algebraic_integers_properties _ (fun i => ⟨(hi i).1.tower_top, (hi i).2⟩) Finset.univ
  have s0 : (q : ℂ) ^ X * N ≠ 0 := mul_ne_zero (pow_ne_zero _ (by exact_mod_cast q0.ne')) (by exact_mod_cast monomial_map_structure.pos.ne')
  have pair_four_eq_neg : ∀ i, p.2.2 i ∈ k := fun i => by
    have := mul_mem (inv_mem (mul_mem (pow_mem (natCast_mem k q) X) (natCast_mem k N))) (pair_three_eq_mul i (Finset.mem_univ i))
    rwa [← mul_assoc (_ ^ X), inv_mul_cancel_left₀ s0] at this
  have opaque_X_property_from_group_data : matrix_bound_from_data.closure_under_ops_analytic_closure_operations M k (analytic_one p.2) := ⟨hτ, nat_index_eq, hz ▸ pair_four_eq_neg _, fun c₁ c => by
    have := div_mem (pair_four_eq_neg (I.u c)) (pair_four_eq_neg (I.u c₁))
    rwa [(hr c).1, (hr c₁).1, boltzmann_factor, boltzmann_factor, div_div_div_cancel_right₀ h0] at this⟩
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast q0
  have ho : matrix_bound_from_data.bounded_growth_embeddings M k (analytic_one p.2) (X + 2 * (X * W)) := by
    refine ⟨by positivity, (q : ℂ) ^ X * N / rational_theta_series M (analytic_one p.2) c₀, div_ne_zero s0 h0, fun c => ?_⟩
    rw [div_mul_eq_mul_div, mul_div_assoc, ← boltzmann_factor, ← (hr c).1, mul_assoc]
    refine ⟨pair_three_eq_mul _ (Finset.mem_univ _), (hi _).1, fun σ => ?_⟩
    have transition_matrix_entry : ∀ x ∈ integral_closure_with_rationals T, val ((σ : ℂ →+* ℂ).comp φ) x = σ (val φ x) := fun x hx => by
      rw [linear_recurrence_and_polynomial_bounds.val_apply_coe _ hx, linear_recurrence_and_polynomial_bounds.val_apply_coe _ hx]; rfl
    have box_power := (monomial_map_structure.hs (I.u c)).2 ((σ : ℂ →+* ℂ).comp φ) _ (Real.one_le_exp hW) fun i => by
      rw [transition_matrix_entry _ (linear_recurrence_and_polynomial_bounds.mem_adjoin_of_mem_transcendence_valuation_bounds T i), hT, map_div₀, map_intCast, map_natCast, norm_div, norm_intCast, norm_natCast]
      exact (div_le_self (abs_nonneg _) hq).trans (ha _).1
    rw [transition_matrix_entry _ (monomial_map_structure.hs _).val_in_ring_of_int, ratio_le_sum_cross] at box_power
    have box_scalar_multiple : (2 : ℝ) ^ X ≤ Real.exp X := by
      rw [← mul_one (X : ℝ), Real.exp_nat_mul]
      exact pow_le_pow_left₀ two_pos.le (by linarith [Real.add_one_le_exp 1]) X
    rw [map_mul, map_pow, map_natCast, norm_mul, norm_pow, norm_natCast, two_mul, ← add_assoc, Real.exp_add,
      Real.exp_add, Real.exp_nat_mul, mul_comm]
    exact mul_le_mul (box_power.trans (by gcongr)) (by gcongr) (by positivity) (by positivity)
  obtain ⟨n1, real_combined_power_bound⟩ := he X Y _ W hX hY hW (by simpa using pair_two_eq_add)
  obtain ⟨N', ⟨𝔥, d1, d2⟩, d3⟩ := monoid_inequality_bound _ k _ opaque_X_property_from_group_data ho
  obtain ⟨γ, hγ⟩ := gt_implies_trivial_gt.red.1 _ hτ
  obtain ⟨choice_I2_lower_bound, choice_alpha_exponential_bound⟩ := (analytic_zeta_polynomial_dependence_result g γ _).2 M _ _ k gt_implies_trivial_gt.base hM opaque_X_property_from_group_data
  refine ⟨⟨𝔥, N', d1, d2, d3.trans n1⟩, γ, fun i j => ?_⟩
  rw [upper_to_real_block, show sym (extend_action γ (extract_bool_block false p.2.1)) = _ from sym_is_symm_inv (torus_fourier_theta_series.integral_conj_preserves_set_and_commutation sum_type_cardinality_bound γ hτ).1.1]
  exact ((hC _ k _ (gt_implies_trivial_gt.red.2.1 _ hγ) choice_I2_lower_bound (choice_alpha_exponential_bound _ ho) i j).trans real_combined_power_bound).trans (by linarith [Real.add_one_le_exp ((Y + W) ^ e)])
end matrix_quadratic_form_bounds.number_theoretic_transfer.R
end

section
namespace matrix_quadratic_form_bounds.number_theoretic_transfer.R
open Matrix Complex Filter Topology
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (upper_triangle_function sym main_result_3_2 transcendence_flatness_framework product_formula_admissible approximation_structure_probabilistic_independence_bounds good_set_conditions upper_half_plane_abc_analytic_foundation fiber_action_on_point extend_action upper_to_real_block)
open matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds (IC over_element_in_subring integral_closure_with_rationals kernel_sub val eval_ring_hom_transcendence_valuation_bounds_3 cone_data_transcendence_cone_existence lattice_reindexing_linear_maps T_structure)
variable {g M m n : ℕ}
theorem exponent_bound_with_polynomial (g m : ℕ) : ∃ c : ℕ,
    c = (m + 1 + ((4 + 1) * (g + g) + (4 + 1) * (g + g) + 1) + 1) + (g + g + 1 + 1) ∧ ∀ X l : ℕ, 2 ≤ X → m + 1 + ((4 * l) ^ (g + g) + (4 * l) ^ (g + g)) ≤ (X + l) ^ c ∧
    g + g + X ≤ X ^ c := by
  refine ⟨(m + 1 + ((4 + 1) * (g + g) + (4 + 1) * (g + g) + 1) + 1) + (g + g + 1 + 1), rfl, fun X l hX => ⟨?_, ?_⟩⟩
  · have hW : (2 : ℝ) ≤ X + l := by exact_mod_cast hX.trans (Nat.le_add_right X l)
    have a := torus_fourier_theta_series.power_le_exp_ge_two (by positivity) (torus_fourier_theta_series.submodule_power_mul hW (Nat.cast_nonneg l) (torus_fourier_theta_series.k_le_two_r_pow_k hW 4) (n := 1) (by simp)) (g + g)
    exact_mod_cast torus_fourier_theta_series.shift_le_iff hW (torus_fourier_theta_series.sum_le_exp_ge_two hW (torus_fourier_theta_series.k_le_two_r_pow_k hW (m + 1)) (torus_fourier_theta_series.sum_le_exp_ge_two hW a a)) (Nat.le_add_right _ _)
  · have hW : (2 : ℝ) ≤ X := by exact_mod_cast hX
    exact_mod_cast torus_fourier_theta_series.shift_le_iff hW (torus_fourier_theta_series.sum_le_exp_ge_two hW (torus_fourier_theta_series.k_le_two_r_pow_k hW (g + g)) (pow_one _).ge) (Nat.le_add_left _ _)
theorem section_R_transcendence_basis_field_generation (H : transcendence_basis_derivation_transfer) : main_statement_field_generation := by
  intro g M m n pow_k_eq_16 hM R₀ hR hg₀ _ hm₀ _
  obtain ⟨c, e₁, hc⟩ := exponent_bound_with_polynomial g m
  refine ⟨c, (by
    have index_three := fun j => approximation_growth_bounds.Le.le_of_le_R (j := j) (approximation_growth_bounds.T_lower_bound_via_x 0 hg₀)
    have box_power := fun j => approximation_growth_bounds.Le.le_of_le_R (j := j) (approximation_growth_bounds.T_lower_bound_via_x 0 hm₀)
    refine approximation_growth_bounds.up (approximation_growth_bounds.hensel_derivative_val_one_factorization (k := 0) hR ?_)
    rw [e₁]
    repeat' first
      | with_reducible exact index_three _
      | with_reducible exact box_power _
      | with_reducible apply approximation_growth_bounds.Le.add
      | with_reducible apply approximation_growth_bounds.Le.mul
      | with_reducible apply approximation_growth_bounds.Le.pow
      | with_reducible apply approximation_growth_bounds.Le.le_factorial
      | with_reducible apply approximation_growth_bounds.Le.max
      | with_reducible apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.ceil_2
      | with_reducible apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.bounded_of_le
      | with_reducible apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.add
      | with_reducible apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.mul
      | with_reducible apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.pow
      | with_reducible apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.max
      | with_reducible apply approximation_growth_bounds.Le.le_step_two_product_cardinality
      | with_reducible apply approximation_growth_bounds.Le.le_step_three_product_cardinality
      | (apply approximation_growth_bounds.Le.le_of_le_x; decide)
      | (apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.le_of_le_x; norm_num; done)), fun L _ _ _ I c₀ S X Z T ξ ev N l G monomial_map_structure hX ho ok => ?_⟩
  have hl := ho.pos
  have h4 : 4 ∣ M := Dvd.dvd.trans ⟨4, rfl⟩ pow_k_eq_16
  obtain ⟨a1, a2, -, -, -, a3⟩ := ok.loc
  obtain ⟨s1, s2⟩ := ring_homomorphism_construction H hM hl G.j a1 ok.root (fun a => (ok.sys a).1) fun c => (a3 c).1
  obtain ⟨t1, t2⟩ := ring_homomorphism_construction H hM hl G.j a2 ok.root (fun a => (ok.sys a).2) fun c => (a3 c).2
  obtain ⟨z, p⟩ := generator_bound_propagation hM h4 hl (valuation_gauss_sum_transcendence.structure_scale_u s1 N) fun b c hc => by rw [s2 b c hc]; exact monomial_map_structure.hs _
  obtain ⟨-, p'⟩ := generator_bound_propagation hM h4 hl (valuation_gauss_sum_transcendence.structure_scale_u t1 N) fun b c hc => by rw [t2 b c hc]; exact monomial_map_structure.hs _
  obtain ⟨n1, real_combined_power_bound⟩ := hc X l hX
  have degree_triple : (2 : ℝ) ^ g * 2 ^ g * 2 ^ X ≤ 2 ^ X ^ c := by
    rw [← pow_add, ← pow_add]; exact pow_le_pow_right₀ one_le_two real_combined_power_bound
  let x : (Fin m ⊕ Unit) ⊕ ((fin_g_coproduct g → Fin (4 * l)) ⊕ (fin_g_coproduct g → Fin (4 * l))) → L :=
    Sum.elim (Sum.elim (fun i => N * ξ i) fun _ => G.ζ 1)
      (Sum.elim (fun a => 2 ^ g * (N * G.U fun i => (a i : ℕ))) fun a => 2 ^ g * (N * G.U' fun i => (a i : ℕ)))
  refine ⟨fun k => (z k).1, fun a => ⟨mul_assoc (2 ^ g : L) N _ ▸ (p a).1, mul_assoc (2 ^ g : L) N _ ▸ (p' a).1⟩,
    _, inferInstance, x, by simpa using n1, le_antisymm ?_ ?_, ?_⟩
  · have hx : ∀ i, x i ∈ IntermediateField.adjoin (kernel_sub T) (Set.range x) := fun i =>
      IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩
    generalize IntermediateField.adjoin (kernel_sub T) (Set.range x) = E at hx ⊢
    have d : ∀ (k : ℕ) (a : L), 0 < k → k * a ∈ E → a ∈ E := fun k a hk h => by
      have := mul_mem (inv_mem (natCast_mem E k)) h
      rwa [inv_mul_cancel_left₀ (by exact_mod_cast hk.ne')] at this
    have d2 : ∀ a : L, 2 ^ g * (N * a) ∈ E → a ∈ E := fun a h =>
      d N a monomial_map_structure.pos (d (2 ^ g) _ (by positivity) (by exact_mod_cast h))
    obtain ⟨box_power, box_scalar_multiple⟩ := field_gen_by_zeta_and_u hl s1 E (hx (.inl (.inr ()))) fun a => d2 _ (hx (.inr (.inl a)))
    obtain ⟨-, card_le_two_pow_threshold⟩ := field_gen_by_zeta_and_u hl t1 E (hx (.inl (.inr ()))) fun a => d2 _ (hx (.inr (.inr a)))
    refine IntermediateField.adjoin_le_iff.2 ?_
    rintro _ (((⟨i, rfl⟩ | ⟨k, rfl⟩) | ⟨a, rfl⟩) | ⟨a, rfl⟩)
    exacts [d N _ monomial_map_structure.pos (hx (.inl (.inl i))), box_power k, box_scalar_multiple a, card_le_two_pow_threshold a]
  · refine IntermediateField.adjoin_le_iff.2 ?_
    rintro _ ⟨(i | i) | (a | a), rfl⟩
    · exact mul_mem (natCast_mem _ N) (G.x T ξ i).2
    · exact IntermediateField.subset_adjoin _ _ (Or.inl (Or.inl (Or.inr ⟨1, rfl⟩)))
    · exact mul_mem (pow_mem (ofNat_mem _ 2) g) (mul_mem (natCast_mem _ N) (G.a T ξ _).2)
    · exact mul_mem (pow_mem (ofNat_mem _ 2) g) (mul_mem (natCast_mem _ N) (G.b T ξ _).2)
  · rintro ((i | i) | (a | a))
    · exact (monomial_map_structure.hs i).mono (by omega) (pow_le_pow_right₀ one_le_two (by omega))
    · exact (z 1).mono (Nat.zero_le _) (one_le_pow₀ one_le_two)
    · exact (p _).mono (by omega) degree_triple
    · exact (p' _).mono (by omega) degree_triple
end matrix_quadratic_form_bounds.number_theoretic_transfer.R
end

section
namespace matrix_quadratic_form_bounds.symplectic_congruence_valuation
open Matrix Complex matrix_quadratic_form_bounds.poly_q
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}
open matrix_quadratic_form_bounds.number_theoretic_transfer
open matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds (kernel_sub)
theorem automorphism_finite_dimensional_result (sum_measurable : automorphism_preserves_coefficients) (aut : F.structural_axioms) (t0 : cocycle_and_monotonicity) : main_statement_finite_dimensional := by
  intro g M m n lv R₀ hR l_nonneg _ _
  refine ⟨1 + (7 + ((8 * M ^ 2 + 7 * Fintype.card (fin_g_coproduct g × fin_g_coproduct g)) + (8 * M ^ 2 + 7 * Fintype.card (fin_g_coproduct g × fin_g_coproduct g)))), (by
    have index_three := fun j => approximation_growth_bounds.Le.le_of_le_R (j := j) (approximation_growth_bounds.T_lower_bound_via_x 0 l_nonneg.1.g_le_b)
    have box_power := fun j => approximation_growth_bounds.Le.le_of_le_R (j := j) (approximation_growth_bounds.T_lower_bound_via_x 0 l_nonneg.1.le.1)
    refine approximation_growth_bounds.up (approximation_growth_bounds.hensel_derivative_val_one_factorization (k := 0) hR ?_)
    repeat' first
      | with_reducible exact index_three _
      | with_reducible exact box_power _
      | with_reducible apply approximation_growth_bounds.Le.add
      | with_reducible apply approximation_growth_bounds.Le.mul
      | with_reducible apply approximation_growth_bounds.Le.pow
      | with_reducible apply approximation_growth_bounds.Le.le_factorial
      | with_reducible apply approximation_growth_bounds.Le.max
      | with_reducible apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.ceil_2
      | with_reducible apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.bounded_of_le
      | with_reducible apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.add
      | with_reducible apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.mul
      | with_reducible apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.pow
      | with_reducible apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.max
      | with_reducible apply approximation_growth_bounds.Le.le_step_two_product_cardinality
      | with_reducible apply approximation_growth_bounds.Le.le_step_three_product_cardinality
      | (apply approximation_growth_bounds.Le.le_of_le_x; decide)
      | (apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.le_of_le_x; norm_num; done)), ?_⟩
  intro L _ _ _ I c₀ S X Z T ξ ev N l G equiv_fin_to_finsupp valuation_shifted_count integral_operator_analytic ⟨⟨s1, s2, n1, real_combined_power_bound, int_mv_polynomial_eval, exists_derivative_operator⟩, root_of_mapped_polynomial, cross_term_matrix⟩
  have block_projection_clm : 0 < 32 * l ^ 2 := by positivity
  have : NeZero (32 * l ^ 2) := ⟨block_projection_clm.ne'⟩
  have pr := primitive_root_exp_one_over_n block_projection_clm
  have al : Algebra.IsAlgebraic (kernel_sub T) L := equiv_fin_to_finsupp.basis.isAlgebraic_field
  have large_bound_formula : Countable (kernel_sub T) := Cardinal.mk_le_aleph0_iff.1 ((IntermediateField.cardinalMk_adjoin_le ℚ _).trans
    (sup_le (sup_le Cardinal.mk_le_aleph0 (Set.countable_range T).le_aleph0) le_rfl))
  have supported_by_K_only : Countable L := Cardinal.mk_le_aleph0_iff.1 ((Algebra.IsAlgebraic.cardinalMk_le_max (kernel_sub T) L).trans
    (max_le Cardinal.mk_le_aleph0 le_rfl))
  have f1 : (Set.range G.ζ).Finite := (Set.finite_range fun i : Fin (32 * l ^ 2) => G.ζ i.1).subset (by
    rintro _ ⟨k, rfl⟩
    obtain ⟨i, hi, e⟩ := pr.eq_pow_of_pow_eq_one (ξ := ex (1 / (32 * l ^ 2 : ℕ)) ^ k) (by
      rw [← zpow_natCast, ← _root_.zpow_mul, mul_comm k, _root_.zpow_mul, zpow_natCast, pr.pow_eq_one, _root_.one_zpow])
    exact ⟨⟨i, hi⟩, G.j.injective (by rw [root_of_mapped_polynomial, root_of_mapped_polynomial, exponential_identity_even, exponential_identity_even, zpow_natCast, e])⟩)
  have f2 : ∀ (U : finite_index_full_lattice g → L) τ, (∀ a, G.j (U a) = unit_is_type_fn l c₀ τ a) → (Set.range U).Finite := fun U τ h =>
    valuation_gauss_sum_transcendence.periodic_function_finite_range U (N := (32 * l ^ 2 : ℕ)) (by positivity) fun a b => G.j.injective (by
      rw [h, h]; exact congruent_vectors_equal_evaluation t0 integral_operator_analytic _ _ fun i => ⟨b i, by simp⟩)
  have pair_three_eq_not := ((f1.union (f2 _ _ fun a => (cross_term_matrix a).1)).union (f2 _ _ fun a => (cross_term_matrix a).2)).to_subtype
  let E := IntermediateField.adjoin (kernel_sub T) (Set.range ξ)
  let K := IntermediateField.adjoin E (Set.range G.ζ ∪ Set.range G.U ∪ Set.range G.U')
  have e : G.K T ξ = K.restrictScalars (kernel_sub T) := by
    rw [IntermediateField.adjoin_adjoin_left, field_data.K, ← Set.union_assoc, ← Set.union_assoc]
  have vec_val_eq_is_prop : FiniteDimensional (kernel_sub T) E :=
    IntermediateField.finiteDimensional_adjoin fun x _ => (al.isAlgebraic x).isIntegral
  have iterated_shift_composition : FiniteDimensional E K :=
    IntermediateField.finiteDimensional_adjoin fun x _ => (al.isAlgebraic x).isIntegral.tower_top
  have sub := IntermediateField.subset_adjoin E (Set.range G.ζ ∪ Set.range G.U ∪ Set.range G.U')
  have rk := semilinear_map_rank_bound (D := Fin (32 * l ^ 2) × flatness_data g M l × flatness_data g M l) K (fun ι d =>
      (∀ k h, G.j (ι ⟨G.ζ k, h⟩) = (ex (1 / (32 * l ^ 2 : ℕ)) ^ d.1.1) ^ k) ∧
      (∀ a h, G.j (ι ⟨G.U a, h⟩) = iterated_power_tower_bounded_height_finiteness c₀ G.τ d.2.1 a) ∧ ∀ a h, G.j (ι ⟨G.U' a, h⟩) = iterated_power_tower_bounded_height_finiteness c₀ G.τ' d.2.2 a)
    (fun ι => by
      obtain ⟨s, hs⟩ := automorphism_conjugacy aut (G.j.comp K.val.toRingHom) (G.j.comp ι.toRingHom)
      replace hs : ∀ x h, G.j (ι ⟨x, h⟩) = s (G.j x) := fun x h => (hs ⟨x, h⟩).symm
      have fx : ∀ i, s (G.j (ξ i)) = G.j (ξ i) := fun i => by
        have m : ξ i ∈ E := IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩
        exact (hs _ (K.algebraMap_mem ⟨_, m⟩)).symm.trans (congrArg G.j (ι.commutes ⟨_, m⟩))
      obtain ⟨d, hd⟩ := automorphism_fourier_decomposition sum_measurable t0 lv integral_operator_analytic s1 n1 (σ := s) (int_mv_polynomial_eval ▸ fx _) fun c => (exists_derivative_operator c).1 ▸ fx _
      obtain ⟨d', hd'⟩ := automorphism_fourier_decomposition sum_measurable t0 lv integral_operator_analytic s2 real_combined_power_bound (σ := s) (int_mv_polynomial_eval ▸ fx _) fun c => (exists_derivative_operator c).2 ▸ fx _
      obtain ⟨i, hi, e⟩ := pr.eq_pow_of_pow_eq_one (ξ := s (ex (1 / (32 * l ^ 2 : ℕ)))) (by
        rw [← map_pow, pr.pow_eq_one, map_one])
      exact ⟨(⟨i, hi⟩, d, d'), fun k h => by rw [hs, root_of_mapped_polynomial, exponential_identity_even, map_zpow₀, e],
        fun a h => by rw [hs, (cross_term_matrix a).1, hd], fun a h => by rw [hs, (cross_term_matrix a).2, hd']⟩)
    fun ι ι' d h h' => IntermediateField.algHom_ext_of_eq_adjoin E rfl (by
      rintro _ ((⟨k, rfl⟩ | ⟨a, rfl⟩) | ⟨a, rfl⟩)
      exacts [G.j.injective ((h.1 _ _).trans (h'.1 _ _).symm), G.j.injective ((h.2.1 _ _).trans (h'.2.1 _ _).symm),
        G.j.injective ((h.2.2 _ _).trans (h'.2.2 _ _).symm)])
  rw [e]
  refine ⟨FiniteDimensional.trans (kernel_sub T) E K, (Module.finrank_mul_finrank (kernel_sub T) E K).ge.trans ?_⟩
  have box_power : 32 * l ^ 2 ≤ (X + l) ^ 7 := by
    rw [show (X + l) ^ 7 = (X + l) ^ 5 * (X + l) ^ 2 by ring]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (show 2 ≤ X + l by omega) 5) (Nat.pow_le_pow_left (by omega) 2)
  have box_scalar_multiple : Fintype.card (flatness_data g M l) ≤ (X + l) ^ (8 * M ^ 2 + 7 * Fintype.card (fin_g_coproduct g × fin_g_coproduct g)) := by
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, pow_add, pow_mul _ 7]
    exact Nat.mul_le_mul (Nat.lt_pow_self (by omega)).le (Nat.pow_le_pow_left box_power _)
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_prod] at rk
  rw [pow_add, pow_add, pow_add, pow_one]
  exact Nat.mul_le_mul (equiv_fin_to_finsupp.rank.trans (by omega)) (rk.trans (Nat.mul_le_mul box_power (Nat.mul_le_mul box_scalar_multiple box_scalar_multiple)))
end matrix_quadratic_form_bounds.symplectic_congruence_valuation
end
