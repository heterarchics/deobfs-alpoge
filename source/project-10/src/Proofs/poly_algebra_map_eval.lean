import Proofs.diophantine_complexity_bounds_3
import Proofs.witt_vector_evaluation_2
import Proofs.derivative_constraint_submodule
import Proofs.witt_vector_valuation_rename

noncomputable section
namespace bounded_height_framework.adelic_transcendence_setup
open MvPolynomial entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions

namespace algebra_map_coordinate_evaluation

variable {K : Type} [Field K] {m : ℕ}

def lift_to_multivariate {m : ℕ} (v : Fin 3) (w : tree_node_tree_pullback_submodule (const_fin_fun 2 (m + 1))) : tree_node_tree_pullback_submodule fun _ : Fin 3 => m + 1 :=
  ⟨(v, w.1.2), w.2⟩

def algebra_map_single_coordinate (m : ℕ) (j : Fin 2) (v : Fin 3) : computable_with_exp_bound K (const_fin_fun 2 (m + 1)) →ₐ[K] computable_with_exp_bound K fun _ : Fin 3 => m + 1 :=
  aeval fun w => if w.1.1 = j then X (lift_to_multivariate v w) else 0

theorem ev_single_eq {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] [Algebra K S] (j : Fin 2) (v : Fin 3) (y : tree_truncation_data p (Fin 3) S)
    (Q : computable_with_exp_bound K (const_fin_fun 2 (m + 1))) :
    ev K (const_fin_fun 2 (m + 1)) (Pi.single j (y v) : tree_truncation_data p (Fin 2) S) Q =
      ev K (fun _ : Fin 3 => m + 1) y (algebra_map_single_coordinate m j v Q) := by
  have h : (ev K (const_fin_fun 2 (m + 1)) (Pi.single j (y v) : tree_truncation_data p (Fin 2) S)) =
      (ev K (fun _ : Fin 3 => m + 1) y).comp (algebra_map_single_coordinate m j v) := by
    refine algHom_ext fun w => ?_
    rw [AlgHom.comp_apply, ev_X_eq_coeff, algebra_map_single_coordinate, aeval_X, Pi.single_apply]
    by_cases hw : w.1.1 = j
    · simp only [hw, ↓reduceIte, ev_X_eq_coeff]
      rfl
    · simp only [hw, ↓reduceIte, map_zero, WittVector.zero_coeff]
  exact DFunLike.congr_fun h Q

theorem monomial_in_ideal_membership (p : ℕ) [Fact p.Prime] (j : Fin 2) (v : Fin 3) (I : grid_index_type (const_fin_fun 2 (m + 1))) :
    algebra_map_single_coordinate (K := K) m j v (monomial I 1) ∈ weight_eq_submodule p (fun _ : Fin 3 => m + 1) K 1 (dual_vector_sum_formula p 1 I) := by
  classical
  induction I using Finsupp.induction with
  | zero =>
    rw [monomial_zero', C_1, map_one, show dual_vector_sum_formula p 1 (0 : grid_index_type (const_fin_fun 2 (m + 1))) = 0 from map_zero _]
    simpa using pow_mem_valuation_set_graded_ideal_witt_constructions_4 (p := p) (ω := (1 : Fin 3 → ℝ)) (γ := 0) (Q := (0 : computable_with_exp_bound K fun _ : Fin 3 => m + 1))
      (zero_mem _) 0
  | single_add w n I _ hn ih =>
    rw [monomial_single_add, map_mul, map_pow, weighted_sum_additive_in_finsupp, witt_filtration_valuation_bound.witt_vector_single_valuation]
    refine mul_mem_valuation_set_graded_ideal_witt_constructions_4 ?_ ih
    rw [algebra_map_single_coordinate, aeval_X]
    split_ifs with hw
    · have h := witt_filtration_valuation_bound.witt_vector_power_in_valuation_set (p := p) (K := K) (ω := (1 : Fin 3 → ℝ))
        (lift_to_multivariate v w) n
      have h_forall_k_j : monomial_weight p (lift_to_multivariate v w) = monomial_weight p w := rfl
      simpa [h_forall_k_j] using h
    · rw [zero_pow hn]
      exact zero_mem _

end algebra_map_coordinate_evaluation
open algebra_map_coordinate_evaluation

theorem opaque_implication_chain_2 : algebra_map_existence_to_valuation_bounds_implication := by
  classical
  intro embed_extended_into_augmented total_coeff_degree p _ K _ r m N G k v e g P hk hP boolean_component_weight hg
  obtain ⟨ψ, h_embed_prop, h_embed, h_psi_exists_2⟩ := embed_extended_into_augmented p K r m v e
  obtain ⟨h_last_component_7, group_prop_last⟩ := total_coeff_degree p K r m
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have he : ((((e : ℕ) + 1 : ℕ) : ℝ) + 1) ≤ r + 1 := by
    have := e.isLt
    exact_mod_cast (by omega : (e : ℕ) + 1 + 1 ≤ r + 1)
  have h_k_le_d : ((r : ℝ) + 2) ^ 3 * (N + 1) ≤ k := by exact_mod_cast hk
  have h_cast_left : (N : ℝ) ≤ k := by
    have h : N ≤ k := le_trans (le_trans (Nat.le_succ N) (Nat.le_mul_of_pos_left _ (by positivity))) hk
    exact_mod_cast h
  have hbound : ((r : ℝ) ^ 2 + 1) * (((((e : ℕ) + 1 : ℕ) : ℝ) + 1) * N) + ((r : ℝ) ^ 2 + 1) * 1 ≤ k := by
    have h1 : ((r : ℝ) ^ 2 + 1) * (((((e : ℕ) + 1 : ℕ) : ℝ) + 1) * N) ≤ ((r : ℝ) ^ 2 + 1) * ((r + 1) * N) := by
      gcongr
    nlinarith [mul_nonneg hr hN, mul_nonneg (mul_nonneg hr hr) hN, mul_nonneg (mul_nonneg hr hr) hr]
  have mono : ∀ {Q : computable_with_exp_bound K fun _ : variable_type_a r => m + 1} {γ γ' : ℝ}, Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 γ → γ ≤ γ' →
      Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 γ' := fun h hγ => mem_closed_sublevel_iff.2 fun a ha => (mem_closed_sublevel_iff.1 h a ha).trans hγ
  have hI0 : ∀ I : grid_index_type (const_fin_fun 2 (m + 1)), 0 ≤ dual_vector_sum_formula p 1 I := fun I => weighted_sum_nonneg_graded_ideal_witt_constructions (fun _ => zero_le_one) I
  rw [h_psi_exists_2 P, truncated_binomial_matrix _ _ P (subset_refl _)]
  refine Submodule.sum_mem _ fun I _ => ?_
  rw [← ev_map_commute ψ, ev_single_eq (![0, 1, 0] v) v (evaluation_homomorphism_diophantine_complexity_bounds p K r m)]
  have h_divisor : D p K I P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 N :=
    mem_closed_sublevel_iff.2 fun a ha => (mem_closed_sublevel_iff.1 (derivative_mem_valuation_set_graded_ideal_witt_constructions_2 I hP) a ha).trans (by linarith [hI0 I])
  have auxiliary_result := h_last_component_7 v ((e : ℕ) + 1) N (D p K I P) hN h_divisor
  have h_bound_exponent_eq := monomial_in_ideal_membership (K := K) p (![0, 1, 0] v) v I
  by_cases h1 : 1 ≤ dual_vector_sum_formula p 1 I
  · by_cases hIN : dual_vector_sum_formula p 1 I ≤ N
    · have h_ideal_membership_2 : ev K _ (evaluation_homomorphism_diophantine_complexity_bounds p K r m) (algebra_map_single_coordinate m (![0, 1, 0] v) v (monomial I 1)) ∈
          evaluation_submodule_bounded_height_framework p K (m + 1) k (evaluation_homomorphism_diophantine_complexity_bounds p K r m) := by
        refine Submodule.mem_map_of_mem (f := (ev K _ (evaluation_homomorphism_diophantine_complexity_bounds p K r m)).toLinearMap) ⟨?_, ?_⟩
        · exact mem_closed_superlevel_iff.2 fun a ha => (mem_valuation_set_iff_val_eq.1 h_bound_exponent_eq a ha).symm ▸ h1
        · refine mem_closed_sublevel_iff.2 fun a ha => ?_
          rw [mem_valuation_set_iff_val_eq.1 h_bound_exponent_eq a ha]
          linarith
      rw [mul_comm (ψ _) _]
      exact Submodule.mul_mem_mul (Submodule.mem_sup_right h_ideal_membership_2)
        (mono (h_embed _ _ (by positivity) auxiliary_result) (by nlinarith))
    · have hz : D p K I P = 0 := by
        by_contra kernel_nonzero
        obtain ⟨a, ha⟩ := support_nonempty.2 kernel_nonzero
        have h2 := mem_closed_sublevel_iff.1 (derivative_mem_valuation_set_graded_ideal_witt_constructions_2 I hP) a ha
        linarith [hI0 a]
      rw [hz, map_zero, map_zero, zero_mul]
      exact zero_mem _
  · replace h1 := not_le.1 h1
    have hM : ∀ a ∈ (ev K _ (sig_pair_from_fin3 p K m v ((e : ℕ) + 1)) (D p K I P)).support, p ^ m * G ≤ a (canonical_index_one_zero m) := by
      intro a ha
      have h2 : g - ((((e : ℕ) + 1 : ℕ) : ℝ) + m + 1) * dual_vector_sum_formula p 1 I ≤ (a (canonical_index_one_zero m) : ℝ) / (p : ℝ) ^ m :=
        mem_derivative_constraint_iff.1 boolean_component_weight I ha
      rw [le_div_iff₀ (by positivity)] at h2
      have h3 : (G : ℝ) ≤ g - ((((e : ℕ) + 1 : ℕ) : ℝ) + m + 1) * dual_vector_sum_formula p 1 I := by
        push_cast at hg ⊢
        nlinarith [hI0 I]
      have h4 : ((p ^ m * G : ℕ) : ℝ) ≤ a (canonical_index_one_zero m) := by
        push_cast
        nlinarith [pow_pos hp m]
      exact_mod_cast h4
    obtain ⟨R, hR⟩ := witt_filtration_valuation_bound.monomial_divides_if_min_degree_at_least_k hM
    have h_sign_order_bounds : R ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 (((((e : ℕ) + 1 : ℕ) : ℝ) + 1) * N) := by
      refine mem_closed_sublevel_iff.2 fun b hb => ?_
      have hs : Finsupp.single (canonical_index_one_zero m) (p ^ m * G) + b ∈ (ev K _ (sig_pair_from_fin3 p K m v ((e : ℕ) + 1)) (D p K I P)).support := by
        rw [hR, mem_support_iff, X_pow_eq_monomial, coeff_monomial_mul, one_mul]
        exact mem_support_iff.1 hb
      have h5 := mem_closed_sublevel_iff.1 auxiliary_result _ hs
      rw [weighted_sum_additive_in_finsupp] at h5
      linarith [weighted_sum_nonneg_graded_ideal_witt_constructions (p := p) (dep := const_fin_fun 3 (m + 1)) (ω := 1) (fun _ => zero_le_one)
        (Finsupp.single (canonical_index_one_zero m) (p ^ m * G))]
    have b_le_g_sub_u : ev K _ (evaluation_homomorphism_diophantine_complexity_bounds p K r m) (algebra_map_single_coordinate m (![0, 1, 0] v) v (monomial I 1)) ∈
        weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 (((r : ℝ) ^ 2 + 1) * 1) :=
      group_prop_last 1 _ zero_le_one (mem_closed_sublevel_iff.2 fun a ha => (mem_valuation_set_iff_val_eq.1 h_bound_exponent_eq a ha).le.trans h1.le)
    have hU : map_stab p (fun _ : variable_type_a r => m + 1) K (X (.inr (.inr (v, e)))) ^ G =
        X ⟨(.inr (.inr (v, e)), 0), Nat.succ_pos m⟩ ^ (p ^ m * G) := by
      rw [pow_mul, map_stab, aeval_X]
      simp [teichm_ller_lift, WittVector.coeff_mk]
    rw [hR, map_mul, map_pow, h_embed_prop, ← hU, mul_assoc]
    exact Submodule.mul_mem_mul (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _))
      (mono (mul_mem_valuation_set_graded_ideal_witt_constructions_2 (h_embed _ R (by positivity) h_sign_order_bounds) b_le_g_sub_u) hbound)

end bounded_height_framework.adelic_transcendence_setup
