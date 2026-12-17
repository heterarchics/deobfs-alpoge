module

public import Proofs.derivative_constraint_submodule

public import Proofs.poly_eval_divisibility

@[expose] public section

noncomputable section

namespace entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.matrix_witt_frobenius_action

open MvPolynomial

open scoped Polynomial

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {m : ℕ}

def matrix_family_A (A : Type) [CommRing A] : Fin 3 → Matrix (Fin 2) (Fin 2) A :=
  ![1, !![0, 1; 1, 0], !![1, -1; 0, 1]]

def param_matrix (A : Type) [CommRing A] : Fin 3 → Matrix (Fin 2) (Fin 2) A :=
  ![1, !![0, 1; 1, 0], !![1, 1; 0, 1]]

theorem unit_product_identity_fin3 (A : Type) [CommRing A] (v : Fin 3) : matrix_family_A A v * param_matrix A v = 1 := by
  fin_cases v <;> simp [matrix_family_A, param_matrix, Matrix.mul_fin_two, Matrix.one_fin_two]

theorem frobenius_apply_on_pair {S : Type} [CommRing S] [Algebra K S] (v : Fin 3) (a b : WittVector p S) :
    valuation_weight_filtration.multiplicative_action_instance (matrix_family_A (WittVector p K) v) ![a, b] = ![![a, b, a - b] v, ![b, a, b] v] := by
  funext i
  fin_cases v <;> fin_cases i <;>
    simp [valuation_weight_filtration.multiplicative_action_instance, valuation_weight_filtration.ring_hom_agreement_on_vanishing_elements, matrix_family_A, Matrix.mulVec, dotProduct, Fin.sum_univ_two, sub_eq_add_neg]

theorem map_witt_frobenius_power {S : Type} [CommRing S] [Algebra K S] (φ : main_hypotheses_bundle_automorphic_transfer_framework_2 K (const_fin_fun 3 (m + 1)) →+* S) (v : Fin 3)
    (e : ℕ) :
    triplet_structure.map φ (option_elim_fun p K m v e) = valuation_weight_filtration.multiplicative_action_instance (matrix_family_A (WittVector p K) v)
      ![triplet_structure.map φ (teichm_ller_lift p _ K) 1 ^ e * triplet_structure.map φ (teichm_ller_lift p _ K) 2, triplet_structure.map φ (teichm_ller_lift p _ K) 0] := by
  rw [frobenius_apply_on_pair]
  funext i
  fin_cases v <;> fin_cases i <;> simp [option_elim_fun, sig, triplet_structure.map]

variable (K m) in
def inst_mem_setOf : main_hypotheses_bundle_automorphic_transfer_framework_2 K (const_fin_fun 3 (m + 1)) →ₐ[K] (main_hypotheses_bundle_automorphic_transfer_framework_2 K (const_fin_fun 3 (m + 1)))[X] :=
  aeval fun v => if v = mu_applied_to_base m then Polynomial.X else Polynomial.C (X v)

theorem eval_poly_at_X_recovers_Q (Q : main_hypotheses_bundle_automorphic_transfer_framework_2 K (const_fin_fun 3 (m + 1))) : (inst_mem_setOf K m Q).eval (X (mu_applied_to_base m)) = Q := by
  have h : ((Polynomial.aeval (X (mu_applied_to_base m))).restrictScalars K).comp (inst_mem_setOf K m) = AlgHom.id K _ := by
    ext v
    by_cases boolean_component_weight : v = mu_applied_to_base m <;> simp [inst_mem_setOf, boolean_component_weight]
  simpa [Polynomial.coe_aeval_eq_eval] using DFunLike.congr_fun h Q

theorem X_power_divides_support_bound_matrix_witt_frobenius_action_2 {Q : main_hypotheses_bundle_automorphic_transfer_framework_2 K (const_fin_fun 3 (m + 1))} {M : ℕ} (h : Polynomial.X ^ M ∣ inst_mem_setOf K m Q)
    {a : spanning_communicator_condition (const_fin_fun 3 (m + 1))} (ha : a ∈ Q.support) : M ≤ a (mu_applied_to_base m) := by
  obtain ⟨R, hR⟩ := h
  have hQ : Q = monomial (Finsupp.single (mu_applied_to_base m) M) 1 * R.eval (X (mu_applied_to_base m)) := by
    rw [← X_pow_eq_monomial, ← eval_poly_at_X_recovers_Q Q, hR]; simp
  rw [mem_support_iff, hQ, coeff_monomial_mul'] at ha
  split_ifs at ha with hle
  · simpa using Finsupp.le_def.1 hle (mu_applied_to_base m)
  · exact absurd rfl ha

variable (K m) in
abbrev valid_params_probabilistic_independence_bounds : Type := FractionRing (main_hypotheses_bundle_automorphic_transfer_framework_2 K (const_fin_fun 3 (m + 1)))

variable (K m) in
def alg_hom_to_frac_poly : main_hypotheses_bundle_automorphic_transfer_framework_2 K (const_fin_fun 3 (m + 1)) →ₐ[K] (valid_params_probabilistic_independence_bounds K m)[X] :=
  (Polynomial.mapAlgHom (IsScalarTower.toAlgHom K (main_hypotheses_bundle_automorphic_transfer_framework_2 K (const_fin_fun 3 (m + 1))) (valid_params_probabilistic_independence_bounds K m))).comp (inst_mem_setOf K m)

theorem as_map_of (Q : main_hypotheses_bundle_automorphic_transfer_framework_2 K (const_fin_fun 3 (m + 1))) :
    alg_hom_to_frac_poly K m Q = (inst_mem_setOf K m Q).map (algebraMap _ (valid_params_probabilistic_independence_bounds K m)) := rfl

theorem X_power_divides_support_bound_matrix_witt_frobenius_action_3 {Q : main_hypotheses_bundle_automorphic_transfer_framework_2 K (const_fin_fun 3 (m + 1))} {M : ℕ} (h : Polynomial.X ^ M ∣ alg_hom_to_frac_poly K m Q)
    {a : spanning_communicator_condition (const_fin_fun 3 (m + 1))} (ha : a ∈ Q.support) : M ≤ a (mu_applied_to_base m) := by
  refine X_power_divides_support_bound_matrix_witt_frobenius_action_2 ?_ ha
  rw [Polynomial.X_pow_dvd_iff] at h ⊢
  intro d hd
  have hd' := h d hd
  rw [as_map_of, Polynomial.coeff_map] at hd'
  exact IsFractionRing.injective _ (valid_params_probabilistic_independence_bounds K m) (by rw [hd', map_zero])

theorem map_generator_coeff_zero {S : Type} [CommRing S] (φ : main_hypotheses_bundle_automorphic_transfer_framework_2 K (const_fin_fun 3 (m + 1)) →+* S) (l : Fin 3) :
    (triplet_structure.map φ (teichm_ller_lift p (const_fin_fun 3 (m + 1)) K) l).coeff 0 = φ (X ⟨(l, 0), Nat.succ_pos m⟩) := by
  simp [triplet_structure.map, teichm_ller_lift]

theorem of_X_is_X : alg_hom_to_frac_poly K m (X (mu_applied_to_base m)) = Polynomial.X := by
  simp [as_map_of, inst_mem_setOf]

theorem eval_zero_nonzero_for_other_variable {v : tree_node_tree_pullback_submodule (const_fin_fun 3 (m + 1))} (boolean_component_weight : v ≠ mu_applied_to_base m) : (alg_hom_to_frac_poly K m (X v)).eval 0 ≠ 0 := by
  simpa [as_map_of, inst_mem_setOf, boolean_component_weight] using
    (map_ne_zero_iff _ (IsFractionRing.injective (O K (const_fin_fun 3 (m + 1))) (valid_params_probabilistic_independence_bounds K m))).2 (X_ne_zero v)

theorem support_bound_with_witt_data [CharP K p] [Infinite K] {μ₁ μ₂ T : ℕ} {Q : main_hypotheses_bundle_automorphic_transfer_framework_2 K (const_fin_fun 2 (m + 1))}
    (hP : valuation_weight_filtration.bounded_pole_structure (matrix_family_A (WittVector p K)) m μ₁ μ₂ T
      (rename (fun v : tree_node_tree_pullback_submodule (const_fin_fun 2 (m + 1)) => v.1) Q))
    (v : Fin 3) {e : ℕ} (he : ¬ p ∣ e) (I : spanning_communicator_condition (const_fin_fun 2 (m + 1))) {a : spanning_communicator_condition (const_fin_fun 3 (m + 1))}
    (ha : a ∈ (ev K _ (option_elim_fun p K m v e) (D p K I Q)).support) :
    μ₁ * e - (μ₂ + 2 * T * e) - (e + m + 1) * wt p I ≤ a (mu_applied_to_base m) := by
  haveI : Infinite (valid_params_probabilistic_independence_bounds K m) := Infinite.of_injective _ (algebraMap K (valid_params_probabilistic_independence_bounds K m)).injective
  obtain ⟨φ, hφ⟩ : ∃ φ : main_hypotheses_bundle_automorphic_transfer_framework_2 K (const_fin_fun 3 (m + 1)) →+* (valid_params_probabilistic_independence_bounds K m)[X], φ = alg_hom_to_frac_poly K m := ⟨_, rfl⟩
  have kernel_nonzero : ∀ l : Fin 3, l ≠ 1 → ((triplet_structure.map φ (teichm_ller_lift p _ K) l).coeff 0).eval 0 ≠ 0 := by
    intro l hl
    rw [map_generator_coeff_zero, hφ]
    exact eval_zero_nonzero_for_other_variable fun h => hl (congrArg (fun w : tree_node_tree_pullback_submodule (const_fin_fun 3 (m + 1)) => w.1.1) h)
  have hd := divisibility_of_D_eval (k := valid_params_probabilistic_independence_bounds K m) (u := triplet_structure.map φ (teichm_ller_lift p _ K) 1) (u' := triplet_structure.map φ (teichm_ller_lift p _ K) 2)
    (l := triplet_structure.map φ (teichm_ller_lift p _ K) 0) hP v (unit_product_identity_fin3 _ v) he
    (by rw [map_generator_coeff_zero, hφ]; exact of_X_is_X) (kernel_nonzero 2 (by decide)) (kernel_nonzero 0 (by decide)) I
  rw [← map_witt_frobenius_power φ v e, hφ, ← ev_commutes_with_alg_hom_graded_ideal_witt_constructions] at hd
  exact X_power_divides_support_bound_matrix_witt_frobenius_action_3 hd ha

theorem valuation_of_monomial {d : ℕ} (I : spanning_communicator_condition (const_fin_fun d (m + 1))) : degree_2 p 1 I = (wt p I : ℝ) / (p : ℝ) ^ m := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [degree_2, wt, Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum, Finsupp.sum, Nat.cast_sum,
    Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [dvd_map, Pi.one_apply, one_mul, smul_eq_mul, nsmul_eq_mul, const_fin_fun, Nat.cast_mul, Nat.cast_pow]
  field_simp
  ring

theorem singleton_equals_weight_over_p_pow {d : ℕ} (i : Fin d) (a : spanning_communicator_condition (const_fin_fun d (m + 1))) :
    degree_2 p (coefficients_small_mod_p {i}) a =
      (Finsupp.weight (valuation_weight_filtration.weight_value_at p i) (a.mapDomain fun v : tree_node_tree_pullback_submodule (const_fin_fun d (m + 1)) => v.1) : ℝ) /
        (p : ℝ) ^ m := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [degree_2, Finsupp.weight_apply, Finsupp.weight_apply,
    Finsupp.sum_mapDomain_index_inj (f := fun v : tree_node_tree_pullback_submodule (const_fin_fun d (m + 1)) => v.1)
      fun _ _ h => Subtype.ext h, Finsupp.sum, Finsupp.sum, Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [coefficients_small_mod_p, valuation_weight_filtration.weight_value_at, dvd_map, Finset.mem_singleton, smul_eq_mul, nsmul_eq_mul, const_fin_fun]
  split_ifs <;> push_cast <;> field_simp <;> ring

end entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.matrix_witt_frobenius_action
