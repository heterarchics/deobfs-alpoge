import Proofs.weighted_degree_support
import Proofs.frobenius_lift_filtration
import Proofs.finsupp_weight_bounds
import Proofs.weighted_homogeneous_derivative

open MvPolynomial Finsupp
noncomputable section
namespace bounded_height_framework.weighted_degree_support
open entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions

private theorem weight_nat_cast_commutes {σ : Type} (w : σ → ℕ) (β : σ →₀ ℕ) :
    ((weight w β : ℕ) : ℝ) = weight (fun v => (w v : ℝ)) β := by
  induction β using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, Nat.cast_add, ha, hb]
  | single v k => rw [weight_single, weight_single, smul_eq_mul, nsmul_eq_mul, Nat.cast_mul]

private theorem weight_map_domain_formula {σ φ : Type} (w : σ → ℕ) (f : φ → σ) (β : φ →₀ ℕ) :
    weight w (β.mapDomain f) = weight (w ∘ f) β := by
  induction β using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [mapDomain_add, map_add, map_add, ha, hb]
  | single v k => rw [mapDomain_single, weight_single, weight_single, Function.comp_apply]

private theorem weight_p_pow_formula {p : ℕ} [Fact p.Prime] {r m : ℕ} (a : grid_index_type (const_fin_fun r (m + 1))) :
    ((weight (fun v : tree_node_tree_pullback_submodule (const_fin_fun r (m + 1)) => p ^ v.1.2) a : ℕ) : ℝ) = (p : ℝ) ^ m * field_extension_degree p 1 a := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  induction a using Finsupp.induction_linear with
  | zero => simp [field_extension_degree]
  | add a b ha hb => rw [map_add, Nat.cast_add, ha, hb, weighted_sum_additive_in_finsupp, mul_add]
  | single v k =>
    have boolean_component_weight : v.1.2 ≤ m := Nat.lt_succ_iff.1 v.2
    rw [weight_single, weighted_degree_support.witt_vector_single_valuation, monomial_weight, smul_eq_mul, Nat.cast_mul, Nat.cast_pow]
    show (k : ℝ) * (p : ℝ) ^ v.1.2 = (p : ℝ) ^ m * (k * ((p : ℝ) ^ (v.1.2 + 1) / (p : ℝ) ^ (m + 1)))
    rw [pow_succ, pow_succ, mul_div_mul_right _ _ hp]
    generalize v.1.2 = j at boolean_component_weight ⊢
    rw [← Nat.add_sub_cancel' boolean_component_weight, pow_add]
    field_simp

theorem pow_implication_weighted_degree_support_3 : pow_implication_weighted_degree_support_2 := by
  intro det_bound_divisibility hshift p _ K _ _ r m S Q c γ δ e hS hQ hδ h_delta_le_gamma he third_component_3
  classical
  obtain ⟨τ, hτ, hcoeff⟩ := hshift p K r (m + 1) S hS
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  have pm_intertwining : 0 < p ^ m := pow_pos hp0 m
  have h_pow_pos : (0 : ℝ) < (p : ℝ) ^ m := by exact_mod_cast pm_intertwining
  set w : tree_node_tree_pullback_submodule (const_fin_fun r (m + 1)) → ℕ := fun v => p ^ v.1.2
  set f : {v // v ∉ S} ↪ tree_node_tree_pullback_submodule (const_fin_fun r (m + 1)) := Function.Embedding.subtype (· ∉ S) with hf
  set ex : {v // v ∉ S} → ℕ := fun v => (γ + 1) * p ^ (m - v.1.1.2)
  set U : Submodule K (computable_with_exp_bound K (const_fin_fun r (m + 1))) :=
    Submodule.span K ((fun I => D p K I Q) '' {I : grid_index_type (const_fin_fun r (m + 1)) | field_extension_degree p 1 I ≤ c})
  have all_in_ideal_from_bound : ∀ Q' ∈ U, Q' ∈ ideal_from_degree_bound p c Q := fun Q' hQ' =>
    (Submodule.span_le (p := (ideal_from_degree_bound p c Q).restrictScalars K)).2
      (by rintro _ ⟨I, hI, rfl⟩; exact weighted_degree_support.D_in hI Q) hQ'
  have h_all_in_weight_le : ∀ Q' ∈ U, Q' ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (const_fin_fun r (m + 1)) K 1 γ := fun Q' hQ' =>
    (Submodule.span_le (p := weight_le_submodule_graded_ideal_witt_constructions_2 p (const_fin_fun r (m + 1)) K 1 γ)).2 (by
      rintro _ ⟨I, -, rfl⟩ a ha
      have : field_extension_degree p 1 a ≤ γ - field_extension_degree p 1 I := derivative_mem_valuation_set_graded_ideal_witt_constructions_2 I hQ ha
      show field_extension_degree p 1 a ≤ γ
      linarith [weighted_degree_support.weight_one_nonneg (p := p) I]) hQ'
  have hrange : (Set.range f)ᶜ = S := by
    ext v
    simp [hf]
  have hfd : submodule_weight_data w f τ U ex (γ * p ^ m) ((γ + 1) * p ^ m) := by
    refine ⟨hτ, Submodule.fg_span ((sublevel_set_finite_graded_ideal_witt_constructions_3 (p := p) c).image _), fun Q' hQ' a ha => ?_, ?_, fun v => ?_, ?_⟩
    · have h1 : field_extension_degree p 1 a ≤ γ := h_all_in_weight_le Q' hQ' ha
      have h3 : ((weight w a : ℕ) : ℝ) ≤ ((γ * p ^ m : ℕ) : ℝ) := by
        rw [weight_p_pow_formula, Nat.cast_mul, Nat.cast_pow, mul_comm (γ : ℝ)]
        exact mul_le_mul_of_nonneg_left h1 h_pow_pos.le
      exact_mod_cast h3
    · exact Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self γ) pm_intertwining
    · have boolean_component_weight : v.1.1.2 ≤ m := Nat.lt_succ_iff.1 v.1.2
      show (γ + 1) * p ^ (m - v.1.1.2) * p ^ v.1.1.2 = (γ + 1) * p ^ m
      rw [mul_assoc, ← pow_add, Nat.sub_add_cancel boolean_component_weight]
    · obtain ⟨R, hR, r_nonneg, hRS⟩ := third_component_3
      refine ⟨R, ?_, r_nonneg, by rwa [hrange]⟩
      refine (Ideal.span_le.2 ?_) hR
      rintro _ ⟨I, hI, rfl⟩
      exact Ideal.subset_span (Submodule.subset_span ⟨I, hI, rfl⟩)
  have hlt : δ * p ^ m < (γ + 1) * p ^ m := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_of_le h_delta_le_gamma) pm_intertwining
  have left_kernel_of_one_minus_eps : ∀ Q' ∈ U, ∀ β, weight (w ∘ f) β ≤ δ * p ^ m → (τ Q').coeff β ∈ ideal_from_degree_bound p (c + δ) Q := by
    intro Q' hQ' β hβ
    rw [hcoeff]
    refine weighted_degree_support.monotone_in_c_weighted_homogeneous_derivative_embedding ?_ Q (derivative_preserves_membership_bound (all_in_ideal_from_bound Q' hQ') _)
    have h2 : weight (w ∘ f) β = weight w (β.mapDomain Subtype.val) := (weight_map_domain_formula w _ β).symm
    have h3 : ((weight (w ∘ f) β : ℕ) : ℝ) ≤ ((δ * p ^ m : ℕ) : ℝ) := by exact_mod_cast hβ
    rw [h2, weight_p_pow_formula, Nat.cast_mul, Nat.cast_pow, mul_comm (δ : ℝ)] at h3
    linarith [le_of_mul_le_mul_left h3 h_pow_pos]
  obtain ⟨R, r_nonneg, hRS, leading_coeff_in_ideal, h_choose_r⟩ :=
    det_bound_divisibility (tree_node_tree_pullback_submodule (const_fin_fun r (m + 1))) {v // v ∉ S} K w f τ U ex _ _ (δ * p ^ m) (ideal_from_degree_bound p (c + δ) Q) hfd hlt left_kernel_of_one_minus_eps
  set A : Set ({v // v ∉ S} →₀ ℕ) := {β | weight (w ∘ f) β ≤ δ * p ^ m} with hA
  set k := Fintype.card {v // v ∉ S}
  have hk : Sᶜ.ncard = k := by
    rw [← Nat.card_coe_set_eq]
    exact Nat.card_eq_fintype_card
  set wr : {v // v ∉ S} → ℝ := fun v => (((w ∘ f) v : ℕ) : ℝ) with hwr
  have h_ne_zero_2 : ∀ v, 0 < wr v := fun v => by
    show (0 : ℝ) < ((p ^ v.1.1.2 : ℕ) : ℝ)
    exact_mod_cast pow_pos hp0 _
  set T : ℝ := ((δ * p ^ m : ℕ) : ℝ) with ht_def
  have hT : 0 < T := by
    rw [ht_def]
    exact_mod_cast Nat.mul_pos hδ pm_intertwining
  have h_a_2 : A = {β | weight wr β ≤ T} := by
    ext β
    simp only [hA, Set.mem_ofPred_eq, ht_def, hwr, ← weight_nat_cast_commutes, Nat.cast_le]
  have hfin : A.Finite := h_a_2 ▸ weight_bounded_set_finite_substitution_coefficient_estimates h_ne_zero_2 T
  have hsub : {β : {v // v ∉ S} →₀ ℕ | weight wr β < T} ⊆ A := fun β hβ => h_a_2 ▸ (le_of_lt hβ : weight wr β ≤ T)
  have h_factorization_4 := finsupp_weight_lower_bound_graded_ideal_witt_constructions h_ne_zero_2 hT
  have hρ : (({β : {v // v ∉ S} →₀ ℕ | weight wr β < T}).ncard : ℝ) ≤ A.ncard := by
    exact_mod_cast Set.ncard_le_ncard hsub hfin
  have hP : 0 < ∏ v, wr v := Finset.prod_pos fun v _ => h_ne_zero_2 v
  have height_product_bound_height_invariance_and_dependence : ((∏ v, ex v : ℕ) : ℝ) * ∏ v, wr v = (((γ + 1) * p ^ m : ℕ) : ℝ) ^ k := by
    have h : (∏ v, ex v) * ∏ v, (w ∘ f) v = ((γ + 1) * p ^ m) ^ k := by
      rw [← Finset.prod_mul_distrib]
      simp only [Function.comp_apply]
      rw [Finset.prod_congr rfl fun v _ => hfd.box v, Finset.prod_const, Finset.card_univ]
    simp only [hwr]
    rw [← Nat.cast_prod, ← Nat.cast_mul, h, Nat.cast_pow]
  have independent_on_Z : (((γ + 1) * p ^ m : ℕ) : ℝ) ≤ e * T := by
    have h : (γ + 1) * p ^ m ≤ e * (δ * p ^ m) := by
      calc (γ + 1) * p ^ m ≤ e * δ * p ^ m := Nat.mul_le_mul_right _ he
        _ = e * (δ * p ^ m) := by ring
    rw [ht_def]
    exact_mod_cast h
  have h1 : T ^ k ≤ A.ncard * (k.factorial * ∏ v, wr v) := by
    rw [div_le_iff₀ (by positivity)] at h_factorization_4
    exact h_factorization_4.trans (mul_le_mul_of_nonneg_right hρ (by positivity))
  have log_bound : ((∏ v, ex v : ℕ) : ℝ) ≤ k.factorial * e ^ k * A.ncard := by
    refine le_of_mul_le_mul_right ?_ hP
    rw [height_product_bound_height_invariance_and_dependence]
    calc (((γ + 1) * p ^ m : ℕ) : ℝ) ^ k ≤ (e * T) ^ k := pow_le_pow_left₀ (by positivity) independent_on_Z k
      _ = e ^ k * T ^ k := mul_pow _ _ _
      _ ≤ e ^ k * (A.ncard * (k.factorial * ∏ v, wr v)) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = k.factorial * e ^ k * A.ncard * ∏ v, wr v := by ring
  refine ⟨A.ncard, R, (Set.ncard_pos hfin).2 ⟨0, by simp [hA]⟩, r_nonneg, by rwa [hrange] at hRS, leading_coeff_in_ideal, ?_⟩
  intro a ha
  have h3 : ((weight w a : ℕ) : ℝ) ≤ ((γ * p ^ m * ∏ v, ex v : ℕ) : ℝ) := by exact_mod_cast h_choose_r a ha
  rw [weight_p_pow_formula, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow] at h3
  show field_extension_degree p 1 a ≤ ((γ * Sᶜ.ncard.factorial * e ^ Sᶜ.ncard * A.ncard : ℕ) : ℝ)
  rw [hk]
  push_cast
  refine le_of_mul_le_mul_left ?_ h_pow_pos
  calc (p : ℝ) ^ m * field_extension_degree p 1 a ≤ γ * p ^ m * ((∏ v, ex v : ℕ) : ℝ) := h3
    _ ≤ γ * p ^ m * (k.factorial * e ^ k * A.ncard) := mul_le_mul_of_nonneg_left log_bound (by positivity)
    _ = (p : ℝ) ^ m * (γ * k.factorial * e ^ k * A.ncard) := by ring

end bounded_height_framework.weighted_degree_support
