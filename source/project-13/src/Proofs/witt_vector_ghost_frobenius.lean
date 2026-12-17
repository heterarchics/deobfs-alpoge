import Proofs.witt_vector_filtration_14
import Proofs.witt_vector_inverse_bound

noncomputable section
namespace bounded_height_framework.witt_vector_valuation_filtration.weight_filtration_arithmetic_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework.height_bound_implications.shift_invariance_bounds bounded_height_framework.algebraic_number_theory_minkowski
open bounded_height_framework.V.auxiliary_decomposition_data_height_bound_specialization (witt_vector_weight_submodule)
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_2)

namespace frobenius_ghost_witt_identities
open bounded_height_framework.V.number_field_p_adic_transfer.frobenius_twist_valuation_ideal_membership bounded_height_framework.height_bound_implications.filtered_submodule_main_theorem

variable {p : ℕ} [Fact p.Prime]

theorem ghost_map_preserves_degree_bound {ι : Type} {n : ℕ} (hn : 0 < n) (F : MvPolynomial ι (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) :
    map_stab p (fun _ : ι => n) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) F ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 F.totalDegree := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simpa using polynomial_norm_bound_frobenius_twist_valuation_ideal_membership (p := p) (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) m F 1 1 zero_le_one
      (fun _ _ => le_rfl)

theorem frobenius_coeff_identity {α : Type} {n : ℕ} (hn : 0 < n) (P : MvPolynomial α (witt_vector_over_Zp p)) :
    (witt_vector_eval_hom p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (teichm_ller_lift p (fun _ : α => n) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) P).coeff 0 ^ p ^ (n - 1) =
      map_stab p (fun _ : α => n) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (map (frobenius_iterate_composed_with_constant_coeff (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (n - 1)) P) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h := eval2_rename_commute (p := p) (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) m (id : α → α) P
  rw [rename_id, frobenius_iterate_composed_constant_coeff_eval] at h
  rw [Nat.add_sub_cancel]
  exact h

theorem ghost_component_ideal_membership {α β κ : Type} {n k : ℕ} (hn : 0 < n) (hk : 1 ≤ k)
    (den : MvPolynomial α (witt_vector_over_Zp p))
    (num : β → MvPolynomial α (witt_vector_over_Zp p)) (ρ : κ → MvPolynomial α (witt_vector_over_Zp p)) :
    map_stab p (fun _ : (α ⊕ β) ⊕ Bool => n) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X (.inr true)) -
             (1 + map_stab p (fun _ : (α ⊕ β) ⊕ Bool => n) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X (.inr false)) *
               map_stab p (fun _ : (α ⊕ β) ⊕ Bool => n) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
                 (rename (Sum.inl ∘ Sum.inl) (map (frobenius_iterate_composed_with_constant_coeff (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (n - 1)) den))) ∈
      evaluation_submodule_bounded_height_framework p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n k (fun i => eval₂ (WittVector.map C)
          (teichm_ller_lift p (fun _ : (α ⊕ β) ⊕ Bool => n) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))
        (extended_polynomial_system den num ρ i)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h := ghost_rename_in_ideal_membership (p := p) (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) m k hk (extended_polynomial_system den num ρ) (fun _ => id) none
  simp only [extended_polynomial_system, rename_id, map_sub, map_add, map_one, map_mul, map_X, map_rename] at h
  rw [Nat.add_sub_cancel]
  exact h

theorem split {R : Type} [CommRing R] (B S C U w D : R) (E g : ℕ) (h1 : (1 - U) * S = 1 - U ^ g)
    (h2 : 1 - (1 - U ^ g) ^ E = U ^ g * C) :
    B = D ^ E * B * (S ^ E * w ^ E) + ((1 - U) ^ E - (w * D) ^ E) * (S ^ E * B) + U ^ g *
        (C * B) := by
  have h_pow_identity : (1 - U) ^ E * S ^ E = (1 - U ^ g) ^ E := by rw [← mul_pow, h1]
  linear_combination (-B) * h_pow_identity + B * h2

end frobenius_ghost_witt_identities

namespace matrix_step_function_data_structure
variable {p : ℕ} [Fact p.Prime] {α β κ : Type} [Fintype α] [Fintype β] [Fintype κ]
  (D : matrix_step_function_data_structure p α β κ)

open bounded_height_framework.V.number_field_p_adic_transfer.frobenius_twist_valuation_ideal_membership bounded_height_framework.height_bound_implications.filtered_submodule_main_theorem frobenius_ghost_witt_identities in
theorem valuation_step_lemma {j E K : ℕ} (hj : j % 3 ≠ 1) (hE : E ≤ D.c) (hK : K ≤ 2 * D.c ^ 2)
    {B : witt_mv_polynomial (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) D.n ((α ⊕ β) ⊕ Bool)} (hB : B ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 D.c)
    (h_in_weight_submodule_2 : B ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) D.τ D.c)
    (h : D.algebra_map_alpha_to_triple D.coeff_zero_power ^ E * B ∈ (D.iterate_next j ⊔ D.target_submodule_def) * weight_le_submodule_graded_ideal_witt_constructions_2 p _ (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 K) :
    B ∈ D.iterate_next (j + 1) := by
  classical
  have h_c_sq_bound := D.D_c_at_least_four
  have h_pair_elim := D.D_k_prime_bound
  have h_n_ne_zero : D.N + 1 ≤ D.c := by
    have h0 := D.D_c_upper_bound
    have h1 : D.N + 1 ≤ 4 * (D.n + 1) * (D.n * D.N + 1) * D.exponent_bound_witt_vector_filtration_main + D.n * D.N + D.N +
        1 := by omega
    exact h1.trans ((Nat.le_mul_of_pos_left _ (Nat.succ_pos D.t)).trans h0)
  have hn := D.n_positive
  have from_membership : 1 ≤ D.k' := by nlinarith
  have d_const_ge_four : (4 : ℝ) ≤ D.c := by exact_mod_cast h_c_sq_bound
  have h_cast_mul_eq : 4 * (D.c : ℝ) ^ 2 ≤ D.k' := by exact_mod_cast h_pair_elim
  have h_taylor_eq : (E : ℝ) ≤ D.c := by exact_mod_cast hE
  have k_div_r_nonneg : (K : ℝ) ≤ 2 * (D.c : ℝ) ^ 2 := by exact_mod_cast hK
  have h_reduction_bound : (D.N : ℝ) + 1 ≤ D.c := by exact_mod_cast h_n_ne_zero
  have h_e_eq_zero : (0 : ℝ) ≤ E := Nat.cast_nonneg _
  have valuation_bound_submodule_2 : (0 : ℝ) ≤ D.N := Nat.cast_nonneg _
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
  set exists_le_witness := map_stab p (fun _ : (α ⊕ β) ⊕ Bool => D.n) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X (.inr true)) with b_in_k0
  set index_map_fin2_to_fin7 := map_stab p (fun _ : (α ⊕ β) ⊕ Bool => D.n) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X (.inr false)) with hab
  set g := D.c + 1 with hg
  set S := ∑ i ∈ Finset.range g, exists_le_witness ^ i with hS
  set C := ∑ i ∈ Finset.range E, (1 - exists_le_witness ^ g) ^ i with hC
  have h_param_power_bound : D.algebra_map_alpha_to_triple D.coeff_zero_power = map_stab p (fun _ : (α ⊕ β) ⊕ Bool => D.n) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
      (rename (Sum.inl ∘ Sum.inl) (map (frobenius_iterate_composed_with_constant_coeff (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (D.n - 1)) D.den)) := by
    rw [algebra_map_alpha_to_triple, coeff_zero_power, frobenius_coeff_identity hn]
    exact (D.main_theorem_statement_3 _ (Sum.inl_injective.comp Sum.inl_injective)).2.2.2.1 _
  have hrel : exists_le_witness - (1 + index_map_fin2_to_fin7 * D.algebra_map_alpha_to_triple D.coeff_zero_power) ∈ D.target_submodule_def := by
    rw [h_param_power_bound]
    exact ghost_component_ideal_membership hn from_membership D.den D.num D.ρ
  have hX1 : ∀ l, map_stab p (fun _ : (α ⊕ β) ⊕ Bool => D.n) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X l) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 1 :=
      fun l => by
    simpa using ghost_map_preserves_degree_bound (p := p) hn (X l : MvPolynomial ((α ⊕ β) ⊕ Bool) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))
  have hDN : D.algebra_map_alpha_to_triple D.coeff_zero_power ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 D.N := by
    rw [h_param_power_bound]
    refine filter_monotone_in_gamma ?_ (ghost_map_preserves_degree_bound hn _)
    exact_mod_cast (totalDegree_rename_le _ _).trans ((map_totalDegree_le_frobenius_twist_valuation_ideal_membership _ D.den).trans D.den_total_degree_le_n)
  have hUg : exists_le_witness ^ g ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 g := by
    simpa using pow_mem_valuation_set_graded_ideal_witt_constructions_2 (hX1 (.inr true)) g
  have pure_shimura_hypothesis : S ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 g := by
    refine Submodule.sum_mem _ fun i hi => filter_monotone_in_gamma ?_ (pow_mem_valuation_set_graded_ideal_witt_constructions_2 (hX1 (.inr true)) i)
    have : (i : ℝ) ≤ g := by exact_mod_cast (Finset.mem_range.1 hi).le
    linarith
  have strong_kernel_prop : C ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 (E * g) := by
    have hY : 1 - exists_le_witness ^ g ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 g := sub_mem (one_in_zero_ball (by positivity)) hUg
    refine Submodule.sum_mem _ fun i hi => filter_monotone_in_gamma ?_ (pow_mem_valuation_set_graded_ideal_witt_constructions_2 hY i)
    have : (i : ℝ) ≤ E := by exact_mod_cast (Finset.mem_range.1 hi).le
    exact mul_le_mul_of_nonneg_right this (by positivity)
  have h1U : 1 - exists_le_witness ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 D.c :=
    sub_mem (one_in_zero_ball (by positivity)) (filter_monotone_in_gamma (by linarith) (hX1 _))
  have h_witness_27 : -index_map_fin2_to_fin7 * D.algebra_map_alpha_to_triple D.coeff_zero_power ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 D.c :=
    filter_monotone_in_gamma (by linarith) (mul_mem_valuation_set_graded_ideal_witt_constructions_2 (neg_mem (hX1 (.inr false))) hDN)
  have h_g_le_n_2 : ((g : ℕ) : ℝ) = D.c + 1 := by rw [hg]; push_cast; ring
  have e1 : (1 - exists_le_witness) * S = 1 - exists_le_witness ^ g := by
    have := geom_sum_mul exists_le_witness g
    linear_combination (-1 : witt_mv_polynomial (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) D.n ((α ⊕ β) ⊕ Bool)) * this
  have e2 : 1 - (1 - exists_le_witness ^ g) ^ E = exists_le_witness ^ g * C := by
    have := geom_sum_mul (1 - exists_le_witness ^ g) E
    rw [← hC] at this
    linear_combination this
  have intertwining_structured_decomposition_partition_3 : D.choose_witness j = .inr true := by simp [choose_witness, hj]
  have hex : D.degree_bound_polynomial_unit_cancellation j = D.c + 1 := by simp [degree_bound_polynomial_unit_cancellation, hj]
  have homogeneous_poly_eval_bound_galois_valuation_analytic_structure : D.bound j = D.c := by simp [bound, hj]
  unfold iterate_next p_adic_null_submodule
  refine bounded_height_framework.height_bound_implications.filtered_submodule_main_theorem.null_space_step (filter_monotone_in_gamma ?_ hB) (by rw [homogeneous_poly_eval_bound_galois_valuation_analytic_structure]; exact h_in_weight_submodule_2) fun _ => ?_
  · have : (D.c : ℝ) ≤ 4 * (D.c : ℝ) ^ 2 := by nlinarith
    linarith
  show B ∈ (Submodule.span (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) {map_stab p _ (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X (D.choose_witness j)) ^ D.degree_bound_polynomial_unit_cancellation j} ⊔ D.target_submodule_def ⊔
      D.iterate_next j) *
    weight_le_submodule_graded_ideal_witt_constructions_2 p _ (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 D.k'
  rw [intertwining_structured_decomposition_partition_3, hex, split B S C exists_le_witness (-index_map_fin2_to_fin7) (D.algebra_map_alpha_to_triple D.coeff_zero_power) E g e1 e2]
  refine add_mem (add_mem ?_ ?_) ?_
  ·
    have h3 := mul_mem_span_mul_ball_add h (mul_mem_valuation_set_graded_ideal_witt_constructions_2 (pow_mem_valuation_set_graded_ideal_witt_constructions_2 pure_shimura_hypothesis E) (pow_mem_valuation_set_graded_ideal_witt_constructions_2 (neg_mem (hX1 (.inr false))) E))
    refine mixed_submodule_monotone (sup_le le_sup_right (le_sup_right.trans le_sup_left)) ?_ h3
    rw [h_g_le_n_2]
    nlinarith
  ·
    have hxy : (1 - exists_le_witness) - -index_map_fin2_to_fin7 * D.algebra_map_alpha_to_triple D.coeff_zero_power ∈ D.target_submodule_def := by
      have := neg_mem hrel
      convert this using 1
      ring
    have h3 := mul_mem_span_mul_ball_add (degree_at_least_pow_diff (by positivity) h1U h_witness_27 hxy E)
        (mul_mem_valuation_set_graded_ideal_witt_constructions_2 (pow_mem_valuation_set_graded_ideal_witt_constructions_2 pure_shimura_hypothesis E) hB)
    refine mixed_submodule_monotone (le_sup_right.trans le_sup_left) ?_ h3
    rw [h_g_le_n_2]
    nlinarith
  ·
    have hCB := mul_mem_valuation_set_graded_ideal_witt_constructions_2 strong_kernel_prop hB
    refine Submodule.mul_mem_mul (Submodule.mem_sup_left (Submodule.mem_sup_left
      (Submodule.mem_span_singleton_self _))) (filter_monotone_in_gamma ?_ hCB)
    rw [h_g_le_n_2]
    nlinarith

end matrix_step_function_data_structure
end bounded_height_framework.witt_vector_valuation_filtration.weight_filtration_arithmetic_bounds

end

noncomputable section
namespace bounded_height_framework.witt_vector_valuation_filtration.weight_filtration_arithmetic_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions bounded_height_framework.height_bound_implications.shift_invariance_bounds

section Helpers

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {ι : Type}

theorem one_in_valuation_ring : (1 : witt_mv_polynomial K n ι) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K 1 0 := by
  simpa using pow_mem_valuation_set_graded_ideal_witt_constructions_2 (p := p) (zero_mem (weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K 1 0)) 0

def fractional_ideal_from_element (d : witt_mv_polynomial K n ι) (hd : d ≠ 0) (lam : ℝ) : valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant (FractionRing (witt_mv_polynomial K n ι)) where
  F x :=
    { carrier := {y | ∃ B ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K 1 (lam * x),
        algebraMap _ (FractionRing (witt_mv_polynomial K n ι)) d ^ x * y = algebraMap _ _ B}
      zero_mem' := ⟨0, zero_mem _, by simp⟩
      add_mem' := by
        rintro a b ⟨B, hB, h⟩ ⟨B', hB', h'⟩
        exact ⟨B + B', add_mem hB hB', by rw [mul_add, h, h', map_add]⟩
      neg_mem' := by
        rintro a ⟨B, hB, h⟩
        exact ⟨-B, neg_mem hB, by rw [mul_neg, h, map_neg]⟩ }
  one := ⟨1, by simpa using one_in_valuation_ring (p := p) (K := K) (n := n) (ι := ι), by simp⟩
  mul := by
    rintro x x' a b ⟨B, hB, h⟩ ⟨B', hB', h'⟩
    have hd' : algebraMap _ (FractionRing (witt_mv_polynomial K n ι)) d ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 hd
    refine ⟨B * B', ?_, ?_⟩
    · have := mul_mem_valuation_set_graded_ideal_witt_constructions_2 hB hB'
      rw [show lam * ((x + x' : ℤ) : ℝ) = lam * x + lam * x' by push_cast; ring]
      exact this
    · rw [zpow_add₀ hd', map_mul, ← h, ← h']
      ring

theorem fractional_ideal_monotone (d : witt_mv_polynomial K n ι) (hd : d ≠ 0) {lam : ℝ}
    (hdl : d ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K 1 lam) : Monotone (fractional_ideal_from_element (p := p) d hd lam).F := by
  intro x x' hxx' y ⟨B, hB, h⟩
  have hd' : algebraMap _ (FractionRing (witt_mv_polynomial K n ι)) d ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 hd
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, x' = x + k := ⟨(x' - x).toNat, by omega⟩
  refine ⟨d ^ k * B, ?_, ?_⟩
  · have := mul_mem_valuation_set_graded_ideal_witt_constructions_2 (pow_mem_valuation_set_graded_ideal_witt_constructions_2 hdl k) hB
    rw [show lam * ((x + k : ℤ) : ℝ) = k * lam + lam * x by push_cast; ring]
    exact this
  · rw [zpow_add₀ hd', zpow_natCast, map_mul, map_pow, ← h]
    ring

end Helpers

theorem weight_filtration_main_theorem (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) :
    inverse_coefficient_bound p K n := by
  intro ι c derivation_structure_standard_etale_charts hn hD0 h_etale_chart E hE j hj
  have : CharP (FractionRing (witt_mv_polynomial K n ι)) p :=
    charP_of_injective_algebraMap (algebraMap K (FractionRing (witt_mv_polynomial K n ι))).injective p
  set d : FractionRing (witt_mv_polynomial K n ι) := algebraMap _ _ (derivation_structure_standard_etale_charts.coeff 0) with d_finrank
  have hd : d ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 hD0
  set lam : ℝ := c * p / p ^ n with h_lam_def
  have h_deg : ∀ i < n, derivation_structure_standard_etale_charts.coeff i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K 1 (lam * p ^ i) := fun i hi => by
    have := h_etale_chart i hi
    rw [show c * (p : ℝ) ^ (i + 1) / p ^ n = lam * p ^ i by rw [h_lam_def, pow_succ]; ring] at this
    exact this
  have hc0 : derivation_structure_standard_etale_charts.coeff 0 ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K 1 lam := by simpa using h_deg 0 hn
  have hm := fractional_ideal_monotone (p := p) (derivation_structure_standard_etale_charts.coeff 0) hD0 hc0
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  set X : WittVector p (FractionRing (witt_mv_polynomial K (m + 1) ι)) :=
    WittVector.teichmuller p d⁻¹ * WittVector.map (algebraMap _ _) derivation_structure_standard_etale_charts with hx_def
  have h_analytic_at : ∀ i, X.coeff i = d⁻¹ ^ p ^ i * algebraMap _ _ (derivation_structure_standard_etale_charts.coeff i) := fun i => by
    rw [hx_def, valuation_weight_filtration.teichmuller_times_witt_coeff, WittVector.map_coeff]
  have h_log_height_nonneg_3 : X.coeff 0 = 1 := by rw [h_analytic_at, pow_zero, pow_one, ← d_finrank, inv_mul_cancel₀ hd]
  have hXR : valuation_weight_filtration.coeff_in_filter_shifted (fractional_ideal_from_element (p := p) (derivation_structure_standard_etale_charts.coeff 0) hD0 lam) 0 m X := by
    intro i hi
    rcases i with _ | k
    · refine ⟨1, by simpa using one_in_valuation_ring (p := p) (K := K) (n := m + 1) (ι := ι), ?_⟩
      rw [h_log_height_nonneg_3]; simp
    · refine ⟨derivation_structure_standard_etale_charts.coeff 0 ^ (k * p ^ (k + 1)) * derivation_structure_standard_etale_charts.coeff (k + 1), ?_, ?_⟩
      · have := mul_mem_valuation_set_graded_ideal_witt_constructions_2 (pow_mem_valuation_set_graded_ideal_witt_constructions_2 hc0 (k * p ^ (k + 1))) (h_deg (k + 1) (by omega))
        rw [show lam * (((0 : ℤ) + ((k + 1 : ℕ) : ℤ)) * (p : ℤ) ^ (k + 1) : ℤ) =
          ((k * p ^ (k + 1) : ℕ) : ℝ) * lam + lam * (p : ℝ) ^ (k + 1) by push_cast; ring]
        exact this
      · rw [show ((0 : ℤ) + ((k + 1 : ℕ) : ℤ)) * (p : ℤ) ^ (k + 1) =
          ((k * p ^ (k + 1) + p ^ (k + 1) : ℕ) : ℤ) by push_cast; ring, zpow_natCast, h_analytic_at,
          ← d_finrank, map_mul, map_pow, ← d_finrank, pow_add]
        rw [show d ^ (k * p ^ (k + 1)) * d ^ p ^ (k + 1) * (d⁻¹ ^ p ^ (k + 1) *
            algebraMap _ _ (derivation_structure_standard_etale_charts.coeff (k + 1))) = d ^ (k * p ^ (k + 1)) * (d * d⁻¹) ^ p ^ (k + 1) *
            algebraMap _ _ (derivation_structure_standard_etale_charts.coeff (k + 1)) by ring, mul_inv_cancel₀ hd, one_pow, mul_one]
  have hY := (valuation_weight_filtration.coeff_in_filter_shifted.pow hm hXR (p ^ m - 1)).toI hm
  have h_eval_ne_prob : E * X = WittVector.teichmuller p d⁻¹ := by
    rw [hx_def, mul_comm E, mul_assoc, hE, mul_one]
  have pred_trace : WittVector.truncate (m + 1) E =
      WittVector.truncate (m + 1) (WittVector.teichmuller p d⁻¹ * X ^ (p ^ m - 1)) := by
    have h1 := valuation_weight_filtration.unit_witt_vector_frobenius_truncation (m := m) h_log_height_nonneg_3
    have hp : p ^ m - 1 + 1 = p ^ m :=
      Nat.sub_add_cancel (Nat.one_le_pow _ _ (Fact.out : p.Prime).pos)
    calc WittVector.truncate (m + 1) E
        = WittVector.truncate (m + 1) E * WittVector.truncate (m + 1) (X ^ p ^ m) := by
          rw [h1, mul_one]
      _ = WittVector.truncate (m + 1) (E * X ^ p ^ m) := by rw [map_mul]
      _ = _ := by
        have h_pow_bound_10 : X ^ p ^ m = X * X ^ (p ^ m - 1) := by rw [← pow_succ', hp]
        rw [h_pow_bound_10, ← mul_assoc, h_eval_ne_prob]
  have den_inverse : E.coeff j = d⁻¹ ^ p ^ j * (X ^ (p ^ m - 1)).coeff j := by
    have := congrArg (TruncatedWittVector.coeff ⟨j, hj⟩) pred_trace
    rw [WittVector.coeff_truncate, WittVector.coeff_truncate, valuation_weight_filtration.teichmuller_times_witt_coeff] at this
    exact this
  obtain ⟨B, hB, h_bound_exponent_eq⟩ := hY j (by omega)
  refine ⟨B, ?_, ?_⟩
  · refine mem_closed_sublevel_iff.2 fun a ha => (mem_closed_sublevel_iff.1 hB a ha).trans ?_
    rw [h_lam_def]
    push_cast
    have hpj : (0 : ℝ) ≤ c * (p : ℝ) ^ (j + 1) / p ^ (m + 1) := by positivity
    have : c * (p : ℝ) / p ^ (m + 1) * (((0 : ℝ) + m) * (p : ℝ) ^ j) =
        m * (c * (p : ℝ) ^ (j + 1) / p ^ (m + 1)) := by rw [pow_succ (p : ℝ) j]; ring
    rw [this, show ((m : ℝ) + 1) * c * (p : ℝ) ^ (j + 1) / p ^ (m + 1) =
      ((m : ℝ) + 1) * (c * (p : ℝ) ^ (j + 1) / p ^ (m + 1)) by ring]
    nlinarith
  · rw [den_inverse, ← h_bound_exponent_eq, map_pow, ← d_finrank,
      show ((0 : ℤ) + (m : ℤ)) * (p : ℤ) ^ j = ((m * p ^ j : ℕ) : ℤ) by push_cast; ring,
      zpow_natCast,
      show (m + 1) * p ^ j = m * p ^ j + p ^ j by ring, pow_add]
    rw [show d ^ (m * p ^ j) * d ^ p ^ j * (d⁻¹ ^ p ^ j * (X ^ (p ^ m - 1)).coeff j) =
      d ^ (m * p ^ j) * (d * d⁻¹) ^ p ^ j * (X ^ (p ^ m - 1)).coeff j by ring, mul_inv_cancel₀ hd,
      one_pow, mul_one]

end bounded_height_framework.witt_vector_valuation_filtration.weight_filtration_arithmetic_bounds

end
