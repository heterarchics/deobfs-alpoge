import Proofs.homogeneous_poly_factorization

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace height_chain_conjectures.T
open height_chain_conjectures.K
open E291425 (dual_algebraic_closure_Q)
open MvPolynomial hiding funext
open Matrix hiding map
open Module (finrank)
variable {K L : Type} [Field K] [Field L] {N e e' k l m : ℕ} {X Y : Set (finsupp_zmod_p K N)}

theorem proportional_homogeneous_polynomials {σ : K →+* dual_algebraic_closure_Q} (C : sieve_parameter_conditions σ m) {G : Fin 3 → embedding_data_multivariate_system_framework dual_algebraic_closure_Q 1} (h : ∀ i, (G i).IsHomogeneous m)
    (c : ∀ i j, map σ (C.ι i) * G j = map σ (C.ι j) * G i) : ∃ t : dual_algebraic_closure_Q, ∀ i, G i = MvPolynomial.C t * map σ (C.ι i) := by
  obtain ⟨n, q, field_extension_valuation_closure, existence_of_t_and_pi⟩ := E291425.nullstellensatz_homogeneous _ m (fun i => (C.hom.1 i).map σ) fun y a => C.lie_module_property y fun i =>
    (eval_map _ _ _).symm.trans (a i)
  have a : ∀ i j, MvPolynomial.X i ^ (n + m) * G j = (∑ l, q i l * G l) * map σ (C.ι j) := fun i j => by
    rw [← existence_of_t_and_pi, Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun l _ => by rw [mul_assoc, c]; ring
  obtain ⟨j, hj⟩ := generators_not_proportional C 0 0
  obtain ⟨t, ht⟩ := (homogeneous_injective_system.power_sum_product_bound dual_algebraic_closure_Q 1 (n + m)).ae_proportional (G := fun i => ∑ l, q i l * G l)
    (fun i => IsHomogeneous.sum _ _ _ fun l _ => (field_extension_valuation_closure i l).mul (h l)) fun i l => mul_right_cancel₀
      (show map σ (C.ι j) ≠ 0 by simpa using hj) (by rw [mul_assoc, mul_assoc, ← a, ← a]; exact mul_left_comm _ _ _)
  exact ⟨t, fun i => mul_left_cancel₀ (pow_ne_zero (n + m) (X_ne_zero 0)) (by
    rw [a, ht, ← mul_assoc, mul_comm _ (MvPolynomial.C t)]; rfl)⟩
theorem map_vandermonde_matrix (s : K →+* L) (μ) : map s (extended_model K N m μ) = extended_model L N m μ := by unfold extended_model; split_ifs <;> simp
abbrev extended_index_type_sieve_bilinear_intersection_axioms (m : ℕ) : Type := Fin 3 × (Fin 2 → Fin (m + 1))
def main_result_134 (c : extended_index_type_sieve_bilinear_intersection_axioms m → L) (i : Fin 3) : embedding_data_multivariate_system_framework L 1 := ∑ μ, c (i, μ) • extended_model L 1 m μ
theorem homogeneous_poly_from_coeffs_is_homogeneous (c : extended_index_type_sieve_bilinear_intersection_axioms m → L) (i) : (main_result_134 c i).IsHomogeneous m :=
  IsHomogeneous.sum _ _ _ fun μ _ => (homogeneousSubmodule _ L m).smul_mem _ (monomial_is_homogeneous_height_chain_conjectures μ)
theorem map_homogeneous_poly_from_coeffs (s : K →+* L) (c : extended_index_type_sieve_bilinear_intersection_axioms m → K) (i) : map s (main_result_134 c i) = main_result_134 (s ∘ c) i := by
  simp [main_result_134, smul_eq_C_mul, map_vandermonde_matrix]

end height_chain_conjectures.T
