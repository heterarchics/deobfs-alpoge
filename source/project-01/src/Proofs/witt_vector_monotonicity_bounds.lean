module
public import Proofs.witt_vector_teichmuller_transfer
public import Proofs.fast_growing_iterate_bounds

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.V.primcodable_structure.matrix_word_data
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial NumberField Module diophantine_approximation_height_bounds bounded_height_framework_2.height_bound_implications.ratio_in_submodule bounded_height_framework_2.V.number_field_p_adic_transfer
open bounded_height_framework_2.number_field_data (log_house discr_log_bound_height_bound_monomial_system)
open Fintype (card)

namespace witt_vector_monotonicity

theorem witt_bound_monotone_in_k {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {ν : Type} {k k' : ℕ} (h : k ≤ k') :
    weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ν => n) K 1 (k : ℝ) ≤ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ν => n) K 1 (k' : ℝ) := fun _ hQ =>
  mem_closed_sublevel_iff.2 fun b hb => (mem_closed_sublevel_iff.1 hQ b hb).trans (Nat.cast_le.2 h)

theorem witt_vector_index_monotone {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {ι κ : Type} {k k' : ℕ}
    (r : valuation_ring_structure p κ (computable_with_exp_bound K fun _ : ι => n)) (h : k ≤ k') : evaluation_submodule_bounded_height_framework p K n k r ≤ evaluation_submodule_bounded_height_framework p K n k' r :=
  Submodule.map_mono (inf_le_inf_left _ (witt_bound_monotone_in_k h))

theorem ghost_component_bound_preserved_under_level_increase {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {α β σ : Type}
    {den : MvPolynomial α (WittVector p K)} {num : β → MvPolynomial α (WittVector p K)} {e : σ → α} {u : α}
    {τ : α ⊕ β → ℝ} {γ : ℝ} {a a' κ E k k' : ℕ} (h : submodule_approximation_condition_number_field_p_adic_transfer_2 p K n den num e u τ γ a a' κ E k) (hk : k ≤ k') :
    submodule_approximation_condition_number_field_p_adic_transfer_2 p K n den num e u τ γ a a' κ E k' := by
  obtain ⟨𝒳, h1, h2, h3, H, h_alg_indep_apply, h_extra_44, hH⟩ := h
  refine ⟨𝒳, h1.trans (witt_bound_monotone_in_k hk), h2, fun Q hQ => ?_, H, h_alg_indep_apply, h_extra_44,
    SetLike.le_def.1 (mul_le_mul' (sup_le_sup_left (witt_vector_index_monotone _ hk) _) (witt_bound_monotone_in_k hk)) hH⟩
  obtain ⟨B, hB, hB'⟩ := h3 Q hQ
  exact ⟨B, witt_bound_monotone_in_k hk hB, SetLike.le_def.1 (mul_le_mul' (witt_vector_index_monotone _ hk) (witt_bound_monotone_in_k hk)) hB'⟩

theorem monotonicity_in_degree_bound {γ α β F : Type} [Field F] [NumberField F] {den : MvPolynomial (γ ⊕ α) ℤ}
    {num : β → MvPolynomial (γ ⊕ α) ℤ} {k k' : ℕ} {ρ J : ℝ} {c : γ → 𝓞 F} {z : α ⊕ β → 𝓞 F} {τ : α ⊕ β → ℝ}
    {M : ℤ} (h : number_field_data_structure_number_field_p_adic_transfer_2 den num k ρ J c z τ M) (hk : k ≤ k') (left_kernel_of_one_minus_eps : 0 ≤ J) :
    number_field_data_structure_number_field_p_adic_transfer_2 den num k' ρ J c z τ M where
  discr := h.discr
  small := h.small
  size l := ⟨(h.size l).1, (h.size l).2.trans (Nat.cast_le.2 hk)⟩
  positive_det_nonzero_entry := h.positive_det_nonzero_entry
  rel := h.rel
  modulus := ⟨h.modulus.1, h.modulus.2.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hk) left_kernel_of_one_minus_eps)⟩

theorem poly_degree_monotone_algebraic_independence_bounding {g g' : ℕ} {ν : Type} {P : MvPolynomial ν ℤ} (h : bounded_height_number_field_conditions g P) (hg : g ≤ g') :
    bounded_height_number_field_conditions g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right two_pos hg)⟩

theorem height_nonneg_height_bounds_and_polynomial_evaluation {F : Type} [Field F] [NumberField F] (x : 𝓞 F) : 0 ≤ log_house x :=
  Real.log_nonneg (le_max_left _ _)

theorem unit_lower_bound (F : Type) [Field F] [NumberField F] : 1 ≤ discr_log_bound_height_bound_monomial_system F := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have := Real.log_nonneg h
  unfold discr_log_bound_height_bound_monomial_system
  linarith

end witt_vector_monotonicity

open witt_vector_monotonicity in
theorem witt_vector_lift_preserves_property_teichmuller_lift_construction_2 : witt_vector_monotonicity := by
  intro G G' hG main_nonvanishing_estimate bound seq_elem γ α β σ _ _ _ _ den num e u n k d κ g r hn hk hg hden hnum hr
  classical
  have total_coeff_degree : ∀ (R : Type) [CommRing R] (c : γ → R), (specialize c den).totalDegree ≤ g :=
    (bound γ α den g hden).1
  have h_deriv_degree_le : ∀ l (R : Type) [CommRing R] (c : γ → R), (specialize c (num l)).totalDegree ≤ g :=
    fun l => (bound γ α (num l) g (hnum l)).1
  obtain ⟨t, ht, main_approximation_existence_e7_padic_matrix_and_dense_action⟩ := main_nonvanishing_estimate n g hn
  set a : ℕ := k * (d * k * t + 1) with ha
  obtain ⟨E, k', desc_factor, hk'⟩ := main_approximation_existence_e7_padic_matrix_and_dense_action k κ a
  set g' : ℕ := g + 2 * a + G (n + g + k + κ + a) with hg'
  have hgg : g ≤ g' := by omega
  have hsize : n + max k k' + d + a + a + κ + E + card γ + card α + card β + card σ ≤ g' := by
    have : max k k' ≤ k + k' := max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)
    omega
  have hr' : 1 ≤ (g' : ℝ) * r := by
    have hr0 : 0 ≤ r := by
      by_contra hneg
      have : (g : ℝ) * r ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (not_le.1 hneg).le
      linarith
    exact hr.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hgg) hr0)
  obtain ⟨ρ, hρ, log_bound⟩ := seq_elem γ α β σ den num e u n (max k k') d a a κ E g' r hn hsize
    (poly_degree_monotone_algebraic_independence_bounding hden hgg) (fun l => poly_degree_monotone_algebraic_independence_bounding (hnum l) hgg) hr'
  have h_delta_bound_7 : 0 < ρ := by
    by_contra hneg
    have : (G g' : ℝ) * ρ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (not_lt.1 hneg)
    linarith
  have h_thousand_le : G g' ≤ G' g := by
    have h0 : g ≤ G^[0] g := le_rfl
    have hn1 : n ≤ G^[0] g := by simp; omega
    have from_membership : k ≤ G^[0] g := by simp; omega
    have moller_column_decomposition : d ≤ G^[0] g := by simp; omega
    have h_kappa_ge_one : κ ≤ G^[0] g := by simp; omega
    have hng : n + g ≤ G^[1] g := hG.1.norm_add_le_of_le_padic_norm_bounds_and_embeddings hn1 h0
    have height_of_pair_u_one : t ≤ G^[2] g := ht.trans (hG.1.iterate_bound_apply_g hng)
    have hdk : d * k ≤ G^[1] g := hG.1.valuation_mul_mono moller_column_decomposition from_membership
    have h_entropy_bound_10 : d * k * t ≤ G^[3] g := hG.1.valuation_mul_mono (hG.1.up hdk (by norm_num)) height_of_pair_u_one
    have house_one_le_one_house_function_and_theta_polynomials : 1 ≤ G^[3] g := hG.1.up (i := 0) (show 1 ≤ g by omega) (by norm_num)
    have iterate_lower_bound_3 : d * k * t + 1 ≤ G^[4] g := hG.1.norm_add_le_of_le_padic_norm_bounds_and_embeddings h_entropy_bound_10 house_one_le_one_house_function_and_theta_polynomials
    have h_entropy_bound_13 : a ≤ G^[5] g := hG.1.valuation_mul_mono (hG.1.up from_membership (by norm_num)) iterate_lower_bound_3
    have h_sum_bound_23 : n + g + k ≤ G^[2] g := hG.1.norm_add_le_of_le_padic_norm_bounds_and_embeddings (hG.1.up hng (by norm_num)) (hG.1.up from_membership (by norm_num))
    have h_sum_eq_2 : n + g + k + κ ≤ G^[3] g := hG.1.norm_add_le_of_le_padic_norm_bounds_and_embeddings h_sum_bound_23 (hG.1.up h_kappa_ge_one (by norm_num))
    have h_sum_le_iterate : n + g + k + κ + a ≤ G^[6] g := hG.1.norm_add_le_of_le_padic_norm_bounds_and_embeddings (hG.1.up h_sum_eq_2 (by norm_num)) h_entropy_bound_13
    have h_q_6 : G (n + g + k + κ + a) ≤ G^[7] g := hG.1.iterate_bound_apply_g h_sum_le_iterate
    have htwo : 2 ≤ G^[5] g :=
      hG.1.up (i := 1) (show 2 ≤ G g by have := hG.1.g_lower_bound_linear g; omega) (by norm_num)
    have h_abs_bound_3 : 2 * a ≤ G^[6] g := hG.1.valuation_mul_mono htwo h_entropy_bound_13
    have h_g_plus_bound : g + 2 * a ≤ G^[7] g := hG.1.norm_add_le_of_le_padic_norm_bounds_and_embeddings (hG.1.up h0 (by norm_num)) h_abs_bound_3
    have iterate_bound_3 : g' ≤ G^[8] g := hG.1.norm_add_le_of_le_padic_norm_bounds_and_embeddings h_g_plus_bound h_q_6
    exact hG.le (hG.1.iterate_bound_apply_g iterate_bound_3) (by norm_num)
  refine ⟨ρ, hρ.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 h_thousand_le) h_delta_bound_7.le),
    fun F _ _ hd J γ' c z τ M hP hγ hnorm weighted_monomial_function => ?_⟩
  have left_kernel_of_one_minus_eps : 0 < J := pos_of_mul_pos_right (lt_of_lt_of_le one_pos ((unit_lower_bound F).trans hP.discr)) h_delta_bound_7.le
  have hτ : ∀ l, 0 ≤ τ l ∧ τ l ≤ (k : ℝ) := fun l => by
    refine ⟨?_, (hP.size l).2⟩
    have h0 : 0 ≤ τ l * J := (height_nonneg_height_bounds_and_polynomial_evaluation (z l)).trans (hP.size l).1
    by_contra hneg
    nlinarith [not_le.1 hneg]
  have transition_matrix_existence : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk.ne'
  refine log_bound F hd J ((a : ℝ) * γ' + (k : ℝ) * (t : ℝ)) c z τ M (monotonicity_in_degree_bound hP (le_max_left _ _) left_kernel_of_one_minus_eps.le)
    (add_nonneg (mul_nonneg (Nat.cast_nonneg _) hγ) (by positivity)) ?_ ?_
  · have key : ((d : ℝ) * ((a : ℝ) * γ' + (k : ℝ) * (t : ℝ)) + 1) * J =
        (a : ℝ) * (((d : ℝ) * γ' + 1 / (k : ℝ)) * J) := by
      rw [ha]
      push_cast
      field_simp
      ring
    rw [key]
    exact mul_le_mul_of_nonneg_left hnorm (Nat.cast_nonneg _)
  · intro p _ hp h_mem_filter_snd s den_le_n
    exact ghost_component_bound_preserved_under_level_increase (hk' p (probabilistic_independence_bounds.alg_closure p) α β σ (specialize (s ∘ c) den)
      (fun l => specialize (s ∘ c) (num l)) e u τ γ' (k : ℝ) (total_coeff_degree _ _) (fun l => h_deriv_degree_le l _ _) den_le_n hτ
      (weighted_monomial_function p (lt_of_le_of_lt (le_max_left _ _) hp) h_mem_filter_snd s)) (le_max_right _ _)

end bounded_height_framework_2.V.primcodable_structure.matrix_word_data
