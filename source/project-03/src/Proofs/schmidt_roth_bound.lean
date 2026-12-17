module
public import Proofs.diophantine_tower_bounds
public import Proofs.diophantine_approximation_conjecture
public import Proofs.bounded_height_computation

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds_2

theorem lower_bound_on_function_diophantine_approximation_bounds_3 (n d t : ℕ) : n ≤ aux_final n d t ∧ 3 ≤ aux_final n d t ∧ 4 * (d + 2) ≤ aux_final n d t := by
  unfold aux_final aux_combined
  generalize bound_r_m_N (2 * (n - 1)) (aux_32ndt n d t) = a
  generalize aux_d1n2 n d t = b
  generalize aux_32ndt n d t = c
  omega

theorem schmidt_subspace_symmetric_beta_bound {d : ℕ} {κ β C : ℝ} {F : MvPolynomial (Fin 2) ℤ} (h : height_inequality_condition d (κ + β) 0 C F) :
    height_inequality_condition d κ β C F := by
  intro x y hxy hm hH
  have e : (d : ℝ) - κ - β = d - (κ + β) - 0 := by ring
  rw [e]
  exact h x y hxy hm hH

theorem poly_bound_monotone_beta {d : ℕ} {κ β β' C : ℝ} {F : MvPolynomial (Fin 2) ℤ} (hC : 0 ≤ C) (hβ : β' ≤ β)
    (h : height_inequality_condition d κ β' C F) : height_inequality_condition d κ β C F := by
  intro x y hxy hm hH
  have hL := log_of_mvpoly_expression_nonneg F
  have h0 : 0 ≤ Real.log (max_abs_int_pair x y) := le_trans (mul_nonneg hC (by linarith)) hH
  have h1 := h x y hxy hm hH
  nlinarith [mul_nonneg (sub_nonneg.2 hβ) h0]

theorem composite_admissible_bound {adm : ℕ → ℕ → ℝ → Prop} {J₀ Q : ℕ → ℕ → ℕ}
    (hC : ∀ n d t : ℕ, 2 ≤ n → 3 ≤ d →
      witt_vector_submodule_bounds (Fin 3) Unit (Fin 2) n 2 (aux_final n d t) (J₀ n (aux_final n d t)) (Q n (aux_final n d t)))
    (hP : admissible_implies_main adm) (hL : log_bound_from_main_diophantine_approximation_bounds_3) (hS : bound_propagation_diophantine_approximation_bounds_3) :
    admissible_with_bound adm fun n d t => aux_c_d (aux_j0qk (J₀ n (aux_final n d t)) (Q n (aux_final n d t)) (aux_final n d t)) d := by
  intro n d t hn hd κ hκ hβ F hF
  obtain ⟨K, h, e, t₀, hG, hN⟩ := hP n d t hn hd κ hκ hβ
  exact schmidt_subspace_symmetric_beta_bound (hS d _ _ hd
    (fun F' hF' ha => hL n d _ K h e t₀ _ _ _ hd hG hN (hC n d t hn hd) F' hF' ha) F hF)

theorem finite_type_bound_smoothness {B : ℕ → ℕ} (hB : finite_type_bound_property B) (n d t : ℕ) (hn : 2 ≤ n) :
    witt_vector_submodule_bounds (Fin 3) Unit (Fin 2) n 2 (aux_final n d t) (B (aux_final n d t)) (B (aux_final n d t)) :=
  hB (Fin 3) Unit (Fin 2) n 2 (aux_final n d t)
    (by rw [Fintype.card_fin]; exact (lower_bound_on_function_diophantine_approximation_bounds_3 n d t).2.1)
    (by rw [Fintype.card_unit]; have := (lower_bound_on_function_diophantine_approximation_bounds_3 n d t).2.1; omega)
    (by rw [Fintype.card_fin]; have := (lower_bound_on_function_diophantine_approximation_bounds_3 n d t).2.1; omega)
    (by omega) (lower_bound_on_function_diophantine_approximation_bounds_3 n d t).1 (by have := (lower_bound_on_function_diophantine_approximation_bounds_3 n d t).2.1; omega)

theorem computable_constant_implies_existence {C : ℕ → ℕ → ℕ → ℕ} (h : computable_constant_property C) : existence_of_constant_diophantine_approximation_bounds_3_2 := by
  intro n d hn hd β hβ _
  obtain ⟨t, ht⟩ := exists_nat_one_div_lt hβ
  exact ⟨C n d t, fun κ hκ h_constant_cond F hF =>
    poly_bound_monotone_beta (Nat.cast_nonneg _) ht.le (h n d t hn hd κ hκ (by linarith) F hF)⟩

theorem effective_roth_implies_roth_statement {C : ℕ → ℕ → ℕ} (h : effective_roth_bound C) : roth_theorem_statement := by
  intro d hd ε hε _
  obtain ⟨t, ht⟩ := exists_nat_one_div_lt hε
  refine ⟨C d t, fun f hf hirr α hα x y hy hY => ?_⟩
  have h1 : (1 : ℝ) ≤ y := by exact_mod_cast hy
  exact lt_of_le_of_lt (Real.rpow_le_rpow_of_exponent_le h1 (by linarith)) (h d t hd f hf hirr α hα x y hy hY)

theorem existence_J0_Q_pointwise {tower_height : ℕ → ℕ} (hM : existence_of_smoothness_bounded_height_framework_3) (hC : cover_property_bounded_height_framework tower_height) (n k : ℕ) (hn : 0 < n) (hnk : n ≤ k)
    (hk : 3 ≤ k) : ∃ J₀ Q : ℕ, witt_vector_submodule_bounds (Fin 3) Unit (Fin 2) n 2 k J₀ Q := by
  obtain ⟨𝒯, hT, h⟩ := hC (Fin 3) Unit (Fin 2) n 2 k (by rw [Fintype.card_fin]; omega)
    (by rw [Fintype.card_unit]; omega) (by rw [Fintype.card_fin]; omega) hn hnk (by omega)
  obtain ⟨J₀, Q, hH⟩ := uniform_J0Q_exists hM 𝒯 fun T hT' => (hT T hT').1
  exact ⟨_, _, h J₀ Q hH⟩

theorem existence_J0_Q_functions {tower_height : ℕ → ℕ} (hM : existence_of_smoothness_bounded_height_framework_3) (hC : cover_property_bounded_height_framework tower_height) :
    ∃ J₀ Q : ℕ → ℕ → ℕ, ∀ n d t : ℕ, 2 ≤ n → 3 ≤ d →
      witt_vector_submodule_bounds (Fin 3) Unit (Fin 2) n 2 (aux_final n d t) (J₀ n (aux_final n d t)) (Q n (aux_final n d t)) := by
  choose! J₀ Q hbound_2 using existence_J0_Q_pointwise hM hC
  exact ⟨J₀, Q, fun n d t hn _ => hbound_2 n _ (by omega) (lower_bound_on_function_diophantine_approximation_bounds_3 n d t).1 (lower_bound_on_function_diophantine_approximation_bounds_3 n d t).2.1⟩

theorem derive_roth_from_smoothness_cover {tower_height : ℕ → ℕ} (hM : existence_of_smoothness_bounded_height_framework_3) (hC : cover_property_bounded_height_framework tower_height) (h_transpose_commute : admissible_implies_main height_condition_kappa_alt)
    (hL : log_bound_from_main_diophantine_approximation_bounds_3) (hS : bound_propagation_diophantine_approximation_bounds_3) (hR : final_conjecture) : roth_theorem_statement := by
  obtain ⟨J₀, Q, hk⟩ := existence_J0_Q_functions hM hC
  exact effective_roth_implies_roth_statement (hR _ (composite_admissible_bound hk h_transpose_commute hL hS))

theorem existence_of_constant_from_smoothness_cover {tower_height : ℕ → ℕ} (hM : existence_of_smoothness_bounded_height_framework_3) (hC : cover_property_bounded_height_framework tower_height) (hP : main_conjecture_diophantine_approximation_bounds_3_2) (hL : log_bound_from_main_diophantine_approximation_bounds_3)
    (hS : bound_propagation_diophantine_approximation_bounds_3) : existence_of_constant_diophantine_approximation_bounds_3_2 := by
  obtain ⟨J₀, Q, hk⟩ := existence_J0_Q_functions hM hC
  exact computable_constant_implies_existence (composite_admissible_bound hk hP hL hS)

theorem derive_from_B_diophantine_approximation_bounds_3_2 {B : ℕ → ℕ} (hB : finite_type_bound_property B) (hP : main_conjecture_diophantine_approximation_bounds_3_2) (hL : log_bound_from_main_diophantine_approximation_bounds_3) (hS : bound_propagation_diophantine_approximation_bounds_3) :
    computable_constant_property (aux_composed_bound B) :=
  composite_admissible_bound (J₀ := fun _ k => B k) (Q := fun _ k => B k) (fun n d t hn _ => finite_type_bound_smoothness hB n d t hn)
    hP hL hS

theorem derive_from_B_diophantine_approximation_bounds_3_3 {B : ℕ → ℕ} (hB : finite_type_bound_property B) (h_transpose_commute : admissible_implies_main height_condition_kappa_alt) (hL : log_bound_from_main_diophantine_approximation_bounds_3)
    (hS : bound_propagation_diophantine_approximation_bounds_3) (hR : final_conjecture) : effective_roth_bound (aux_bound_C (aux_composed_bound B)) :=
  hR _ (composite_admissible_bound (J₀ := fun _ k => B k) (Q := fun _ k => B k)
    (fun n d t hn _ => finite_type_bound_smoothness hB n d t hn) h_transpose_commute hL hS)

def computability_of_composite_bounds : Prop := ∀ B : ℕ → ℕ, Computable B →
  Computable (fun a : ℕ × ℕ × ℕ => aux_composed_bound B a.1 a.2.1 a.2.2) ∧
    Computable (fun a : ℕ × ℕ => aux_bound_C (aux_composed_bound B) a.1 a.2)

theorem final_bound_property_from_computable_B {B : ℕ → ℕ} (hB : finite_type_bound_property B) (tower_height_base : Computable B) (hc : computability_of_composite_bounds)
    (h_transpose_commute : admissible_implies_main height_condition_kappa_alt) (hL : log_bound_from_main_diophantine_approximation_bounds_3) (hS : bound_propagation_diophantine_approximation_bounds_3) (hR : final_conjecture) : computable_roth_constants :=
  ⟨_, (hc B tower_height_base).2, derive_from_B_diophantine_approximation_bounds_3_3 hB h_transpose_commute hL hS hR⟩

theorem computable_constant_from_main_conjecture {B : ℕ → ℕ} (hB : finite_type_bound_property B) (tower_height_base : Computable B) (hc : computability_of_composite_bounds) (hP : main_conjecture_diophantine_approximation_bounds_3_2)
    (hL : log_bound_from_main_diophantine_approximation_bounds_3) (hS : bound_propagation_diophantine_approximation_bounds_3) : computable_constant_exists_diophantine_approximation_bounds_3_2 :=
  ⟨_, (hc B tower_height_base).1, derive_from_B_diophantine_approximation_bounds_3_2 hB hP hL hS⟩

end bounded_height_framework.diophantine_approximation_bounds_2
