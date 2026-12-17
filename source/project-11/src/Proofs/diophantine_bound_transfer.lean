import Proofs.diophantine_auxiliary_bounds
import Proofs.computable_iterated_operations
import Proofs.bounded_height_framework
import Proofs.diophantine_approx_constants

section

noncomputable section
namespace multivariate_polynomial_homogeneous.liouville_witt_cardinality
open bounded_height_framework bounded_height_framework.diophantine_approximation_bounds_2

theorem bounds_on_opaque_function (n d t : ℕ) : n ≤ compute_index_n_d_t n d t ∧ 3 ≤ compute_index_n_d_t n d t ∧ 4 * (d + 2) ≤ compute_index_n_d_t n d
    t := by
  unfold compute_index_n_d_t total_bound_liouville_witt_cardinality
  generalize bound_exponent_liouville_witt_cardinality (2 * (n - 1)) (aux_32ndt n d t) = a
  generalize aux_d1n2 n d t = b
  generalize aux_32ndt n d t = c
  omega

theorem diophantine_condition_weaken_exponent {d : ℕ} {κ β C : ℝ} {F : MvPolynomial (Fin 2) ℤ}
    (h : height_inequality_condition d (κ + β) 0 C F) :
    height_inequality_condition d κ β C F := by
  intro x y hxy hm hH
  have e : (d : ℝ) - κ - β = d - (κ + β) - 0 := by ring
  rw [e]
  exact h x y hxy hm hH

theorem diophantine_condition_monotone_beta {d : ℕ} {κ β β' C : ℝ} {F : MvPolynomial (Fin 2) ℤ} (hC : 0 ≤ C)
    (hβ : β' ≤ β)
    (h : height_inequality_condition d κ β' C F) : height_inequality_condition d κ β C F := by
  intro x y hxy hm hH
  have hL := homogenization_diophantine_bounds.log_of_full_reduction_construction_nonneg F
  have h0 : 0 ≤ Real.log (max_abs_int_pair x y) := le_trans (mul_nonneg hC (by linarith)) hH
  have h1 := h x y hxy hm hH
  nlinarith [mul_nonneg (sub_nonneg.2 hβ) h0]

theorem admissible_bound_via_main_diophantine {adm : ℕ → ℕ → ℝ → Prop} {J₀ Q : ℕ → ℕ → ℕ}
    (hC : ∀ n d t : ℕ, 2 ≤ n → 3 ≤ d →
      witt_vector_submodule_bounds (Fin 3) Unit (Fin 2) n 2 (compute_index_n_d_t n d t) (J₀ n (compute_index_n_d_t n d t)) (Q n (compute_index_n_d_t n d t)))
    (hP : admissible_bound_existence compute_index_n_d_t adm) (hL : log_bound_from_main_diophantine_approximation_bounds_3) (hS : bound_propagation_diophantine_approximation_bounds_3) :
    admissible_with_bound adm fun n d t => aux_c_d
        (aux_j0qk (J₀ n (compute_index_n_d_t n d t)) (Q n (compute_index_n_d_t n d t)) (compute_index_n_d_t n d t)) d := by
  intro n d t hn hd κ hκ hβ F hF
  obtain ⟨K, h, e, t₀, hG, hN⟩ := hP n d t hn hd κ hκ hβ
  exact diophantine_condition_weaken_exponent (hS d _ _ hd
    (fun F' hF' ha => hL n d _ K h e t₀ _ _ _ hd hG hN (hC n d t hn hd) F' hF' ha) F hF)

theorem bounded_divisibility_property {B : ℕ → ℕ} (hB : finite_type_bound_property B) (n d t : ℕ) (hn : 2 ≤ n) :
    witt_vector_submodule_bounds (Fin 3) Unit (Fin 2) n 2 (compute_index_n_d_t n d t) (B (compute_index_n_d_t n d t)) (B (compute_index_n_d_t n d t)) :=
  hB (Fin 3) Unit (Fin 2) n 2 (compute_index_n_d_t n d t)
    (by rw [Fintype.card_fin]; exact (bounds_on_opaque_function n d t).2.1)
    (by rw [Fintype.card_unit]; have := (bounds_on_opaque_function n d t).2.1; omega)
    (by rw [Fintype.card_fin]; have := (bounds_on_opaque_function n d t).2.1; omega)
    (by omega) (bounds_on_opaque_function n d t).1 (by have := (bounds_on_opaque_function n d t).2.1; omega)

theorem computable_constant_implies_existence {C : ℕ → ℕ → ℕ → ℕ} (h : computable_constant_property C) : existence_of_constant_diophantine_approximation_bounds_3_2 := by
  intro n d hn hd β hβ _
  obtain ⟨t, ht⟩ := exists_nat_one_div_lt hβ
  exact ⟨C n d t, fun κ hκ h_constant_cond F hF =>
    diophantine_condition_monotone_beta (Nat.cast_nonneg _) ht.le (h n d t hn hd κ hκ (by linarith) F hF)⟩

theorem binary_operation_property_transfer {C : ℕ → ℕ → ℕ} (h : effective_roth_bound C) : roth_theorem_statement := by
  intro d hd ε hε _
  obtain ⟨t, ht⟩ := exists_nat_one_div_lt hε
  refine ⟨C d t, fun f hf hirr α hα x y hy hY => ?_⟩
  have h1 : (1 : ℝ) ≤ y := by exact_mod_cast hy
  exact lt_of_le_of_lt (Real.rpow_le_rpow_of_exponent_le h1 (by linarith))
      (h d t hd f hf hirr α hα x y hy hY)

theorem main_result_variant_one_liouville_witt_cardinality {B : ℕ → ℕ} (hB : finite_type_bound_property B) (hP : admissible_bound_existence compute_index_n_d_t height_condition_kappa) (hL
    : log_bound_from_main_diophantine_approximation_bounds_3)
    (hS : bound_propagation_diophantine_approximation_bounds_3) :
    computable_constant_property (apply_B_to_index B) :=
  admissible_bound_via_main_diophantine (J₀ := fun _ k => B k) (Q := fun _ k => B k)
      (fun n d t hn _ => bounded_divisibility_property hB n d t hn)
    hP hL hS

theorem main_result_variant_two_liouville_witt_cardinality {B : ℕ → ℕ} (hB : finite_type_bound_property B) (h_transpose_commute : admissible_bound_existence compute_index_n_d_t height_condition_kappa_alt)
    (hL : log_bound_from_main_diophantine_approximation_bounds_3)
    (hS : bound_propagation_diophantine_approximation_bounds_3) (hR : final_conjecture) : effective_roth_bound (aux_bound_C (apply_B_to_index B)) :=
  hR _ (admissible_bound_via_main_diophantine (J₀ := fun _ k => B k) (Q := fun _ k => B k)
    (fun n d t hn _ => bounded_divisibility_property hB n d t hn) h_transpose_commute hL hS)

theorem main_result_with_computability_liouville_witt_cardinality {B : ℕ → ℕ} (hB : finite_type_bound_property B) (tower_height_base : Computable B)
    (hc : computability_of_iterated_operations)
    (h_transpose_commute : admissible_bound_existence compute_index_n_d_t height_condition_kappa_alt) (hL : log_bound_from_main_diophantine_approximation_bounds_3) (hS : bound_propagation_diophantine_approximation_bounds_3)
        (hR : final_conjecture) : computable_roth_constants :=
  ⟨_, (hc B tower_height_base).2, main_result_variant_two_liouville_witt_cardinality hB h_transpose_commute hL hS hR⟩

theorem main_result_computable_variant {B : ℕ → ℕ} (hB : finite_type_bound_property B) (tower_height_base : Computable B)
    (hc : computability_of_iterated_operations) (hP : admissible_bound_existence compute_index_n_d_t height_condition_kappa)
    (hL : log_bound_from_main_diophantine_approximation_bounds_3) (hS : bound_propagation_diophantine_approximation_bounds_3) : computable_constant_exists_diophantine_approximation_bounds_3_2 :=
  ⟨_, (hc B tower_height_base).1, main_result_variant_one_liouville_witt_cardinality hB hP hL hS⟩

end multivariate_polynomial_homogeneous.liouville_witt_cardinality
