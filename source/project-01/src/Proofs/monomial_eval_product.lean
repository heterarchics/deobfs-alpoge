import Mathlib
import Proofs.monomial_span_closure

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace abc_analytic_foundation.H.monomial_span_algebraic_closure

open Finset

noncomputable section

theorem beta_positive_imaginary_part {n : ℕ} (P : analytic_data_structure n) (u : ℂ) (hu : u ∈ upper_half_plane_abc_analytic_foundation) (k : Fin n) :
    0 < (P.β u k).im := by
  have hu' : 0 < u.im := hu
  have hq : e_anticommutation u ∈ Metric.ball (0 : ℂ) 1 := by
    rw [Metric.mem_ball, dist_zero_right, q_param_norm_formula, ← Real.exp_zero]
    exact Real.exp_lt_exp.2 (by nlinarith [Real.pi_pos])
  have h1 := P.h_residual_bound_2 k (e_anticommutation u) hq
  have h2 := P.residual_pos
  have h3 : 0 ≤ (P.e k : ℝ) * u.im := mul_nonneg (Nat.cast_nonneg _) hu'.le
  have h4 : (P.β u k).im = (P.e k : ℝ) * u.im + (P.φ k (e_anticommutation u)).im := by
    simp [analytic_data_structure.β, Complex.add_im, Complex.mul_im]
  rw [h4]
  linarith

theorem combined_polynomial_inequality (E X z s : ℕ) (hz2 : 2 ≤ z) (z_upper_bound : z ≤ 8) (hs : s ≤ 2)
    (hK : 319277809664 * X < E + 1) :
    4 * ((2 * (2 * E) + 1) ^ s * (2 ^ 8 * X * (8 * E + E + 2 * E + 1) ^ (z - 1))) <
      (E + 1) ^ (z - 2) * (E + 1) ^ (s + 2) := by
  have hF0 : 0 < E + 1 := by omega
  have h1 : (2 * (2 * E) + 1) ^ s ≤ 16 * (E + 1) ^ s := by
    calc (2 * (2 * E) + 1) ^ s ≤ (4 * (E + 1)) ^ s := Nat.pow_le_pow_left (by omega) s
      _ = 4 ^ s * (E + 1) ^ s := mul_pow _ _ _
      _ ≤ 16 * (E + 1) ^ s := Nat.mul_le_mul_right _ (by
          calc 4 ^ s ≤ 4 ^ 2 := Nat.pow_le_pow_right (by norm_num) hs
            _ = 16 := by norm_num)
  have h2 : (8 * E + E + 2 * E + 1) ^ (z - 1) ≤ 11 ^ 7 * (E + 1) ^ (z - 1) := by
    calc (8 * E + E + 2 * E + 1) ^ (z - 1) ≤ (11 * (E + 1)) ^ (z - 1) :=
          Nat.pow_le_pow_left (by omega) _
      _ = 11 ^ (z - 1) * (E + 1) ^ (z - 1) := mul_pow _ _ _
      _ ≤ 11 ^ 7 * (E + 1) ^ (z - 1) :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hpos : 0 < (E + 1) ^ s * (E + 1) ^ (z - 1) := Nat.mul_pos (pow_pos hF0 _) (pow_pos hF0 _)
  have exp_nilpotent_intertiner : (E + 1) ^ (z - 2) * (E + 1) ^ (s + 2) = (E + 1) * ((E + 1) ^ s * (E + 1) ^ (z - 1)) := by
    rw [← pow_add, ← pow_add, ← pow_succ']
    congr 1
    omega
  calc 4 * ((2 * (2 * E) + 1) ^ s * (2 ^ 8 * X * (8 * E + E + 2 * E + 1) ^ (z - 1)))
      ≤ 4 * (16 * (E + 1) ^ s * (2 ^ 8 * X * (11 ^ 7 * (E + 1) ^ (z - 1)))) := by gcongr
    _ = (319277809664 * X) * ((E + 1) ^ s * (E + 1) ^ (z - 1)) := by ring
    _ < (E + 1) * ((E + 1) ^ s * (E + 1) ^ (z - 1)) := Nat.mul_lt_mul_of_pos_right hK hpos
    _ = (E + 1) ^ (z - 2) * (E + 1) ^ (s + 2) := exp_nilpotent_intertiner.symm

def filter_from_extension {n : ℕ} (T : Finset (Fin n)) (m : T → ℕ) (k : Fin n) : ℕ :=
  if h : k ∈ T then m ⟨k, h⟩ else 0

theorem product_over_extension {n : ℕ} (T : Finset (Fin n)) (t : Fin n → ℂ) (m : T → ℕ) :
    ∏ k, t k ^ filter_from_extension T m k = ∏ s : T, t s ^ m s := by
  rw [← Finset.prod_subset (Finset.subset_univ T) (fun k _ hk => by simp [filter_from_extension, hk])]
  rw [← Finset.prod_coe_sort T]
  apply Finset.prod_congr rfl
  intro s _
  simp [filter_from_extension, s.2]

def toF {n : ℕ} {T : Finset (Fin n)} {E : ℕ} (m : T → Fin (E + 1)) : T →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun s => (m s : ℕ))

theorem toFinsupp_apply_x {n : ℕ} {T : Finset (Fin n)} {E : ℕ} (m : T → Fin (E + 1)) (s : T) :
    toF m s = (m s : ℕ) := by
  simp [toF]

theorem toFinsupp_injective_x {n : ℕ} {T : Finset (Fin n)} {E : ℕ} {m m' : T → Fin (E + 1)}
    (h : toF m = toF m') : m = m' := by
  funext s
  apply Fin.ext
  rw [← toFinsupp_apply_x m s, ← toFinsupp_apply_x m' s, h]

theorem monomial_eval_product {n : ℕ} {T : Finset (Fin n)} {E : ℕ} (m : T → Fin (E + 1)) (t : T → ℂ) :
    MvPolynomial.eval t (MvPolynomial.monomial (toF m) (1 : ℂ)) = ∏ s : T, t s ^ (m s : ℕ) := by
  rw [MvPolynomial.eval_monomial, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp only [toFinsupp_apply_x]

end

end abc_analytic_foundation.H.monomial_span_algebraic_closure

namespace abc_analytic_foundation.H

open abc_analytic_foundation.H.monomial_span_algebraic_closure Finset

theorem main_result_132 (witness_exists_5 : cardinality_bound_monomial_span_quadratic_relation_3) (h1b : cardinality_lower_bound_monomial_span_quadratic_relation) (h2 : finrank_bound_by) : bounded_degree_and_evaluation_matrix := by
  classical
  intro n P S i k i' k' v1 v2 symmetric_positive_definite_imaginary x z δ hconst h_val_condition hv1 h_33 hypothesis_bound h_bound_51 global_presentation_existence_conjecture_trivial pure_shimura_hypothesis hrel h_alg_extension_eq
    aeval_homogeneous_scalar_mul_polynomial_kernel_quotient injection_witness hz2 z_upper_bound hδ h_jacobian_nonvanishing J' hJ'
  set E := 2 ^ 39 * δ ^ 8 with hE
  set T := analytic_log_bound S i k i' k' with hT
  have h_weight_split_bound : ∀ (w : Fin n) (U : Finset (Fin n)), (w ∈ S → w ∈ U) →
      (w ∈ U ∨ ∃ c : ℂ, ∀ u ∈ symmetric_positive_definite_imaginary, P.β u w = c) := by
    intro w U hU
    by_cases hw : w ∈ S
    · exact Or.inl (hU hw)
    · obtain ⟨c, hc⟩ := hconst w hw
      exact Or.inr ⟨c, fun u hu => hc u (pure_shimura_hypothesis (Finset.mem_coe.2 hu))⟩
  have h_algebra_map_in_e : ∀ w, w ∈ S → (w = i ∨ w = k ∨ w = i' ∨ w = k') → w ∈ T := by
    intro w hw hw'
    refine Finset.mem_inter.2 ⟨hw, ?_⟩
    rcases hw' with h | h | h | h <;> simp [h]
  have hasFDeriv_im_of_hasDerivAt : ∀ (a : Fin n), ∀ u ∈ symmetric_positive_definite_imaginary, 0 < (P.β u a).im :=
    fun a u hu => beta_positive_imaginary_part P u (pure_shimura_hypothesis (Finset.mem_coe.2 hu)) a
  have h_v1_in_t : v1 ∈ T := h_algebra_map_in_e v1 h_val_condition (by rcases hv1 with h | h <;> simp [h])
  have v2_in_t : v2 ∈ T := h_algebra_map_in_e v2 h_bound_51 (by rcases global_presentation_existence_conjecture_trivial with h | h <;> simp [h])
  have h21 : v2 ≠ v1 := by
    rintro rfl
    rcases global_presentation_existence_conjecture_trivial with h | h
    · exact h_33 h
    · exact hypothesis_bound h
  have h_mem_erase_2 : v2 ∈ T.erase v1 := Finset.mem_erase.2 ⟨h21, v2_in_t⟩
  set iterated_tower_bounds := (T.erase v1).erase v2 with iterated_tower_bounds_3
  have finrank_eq_card_4 : iterated_tower_bounds.card + 2 = T.card := by
    rw [iterated_tower_bounds_3, Finset.card_erase_of_mem h_mem_erase_2, Finset.card_erase_of_mem h_v1_in_t]
    have : 0 < T.card := Finset.card_pos.2 ⟨v1, h_v1_in_t⟩
    have : 1 < T.card := by
      have := Finset.card_erase_of_mem h_v1_in_t
      have : 0 < (T.erase v1).card := Finset.card_pos.2 ⟨v2, h_mem_erase_2⟩
      omega
    omega
  have card_le_four_2 : T.card ≤ 4 := by
    have hsub : T ⊆ ({i, k, i', k'} : Finset (Fin n)) := Finset.inter_subset_right
    have a0 := Finset.card_le_card hsub
    have a1 := Finset.card_insert_le i ({k, i', k'} : Finset (Fin n))
    have a2 := Finset.card_insert_le k ({i', k'} : Finset (Fin n))
    have a3 := Finset.card_insert_le i' ({k'} : Finset (Fin n))
    have a_le_t_minus_invR_times_J_with_Q := Finset.card_singleton k'
    omega
  have field_extension_valuation_closure : quadratic_relation_exists P.β symmetric_positive_definite_imaginary x (T.erase v1) v1 := by
    refine sufficient_condition_implies_quadratic_relation n P.β symmetric_positive_definite_imaginary x 0 i k v1 (T.erase v1) hv1 (fun u hu => ⟨hasFDeriv_im_of_hasDerivAt i u hu, hasFDeriv_im_of_hasDerivAt k u hu⟩)
      hrel aeval_homogeneous_scalar_mul_polynomial_kernel_quotient (fun hik h_val_lt_one_4 => h_weight_split_bound i _ (fun hiS => Finset.mem_erase.2 ⟨?_, h_algebra_map_in_e i hiS (by simp)⟩))
      (fun hik tendsto_v => h_weight_split_bound k _ (fun h_local_property => Finset.mem_erase.2 ⟨?_, h_algebra_map_in_e k h_local_property (by simp)⟩))
    · rw [h_val_lt_one_4]; exact hik
    · rw [tendsto_v]; exact fun h => hik h.symm
  have existence_of_t_and_pi : quadratic_relation_exists P.β symmetric_positive_definite_imaginary x iterated_tower_bounds v2 := by
    refine sufficient_condition_implies_quadratic_relation n P.β symmetric_positive_definite_imaginary x 1 i' k' v2 iterated_tower_bounds global_presentation_existence_conjecture_trivial (fun u hu => ⟨hasFDeriv_im_of_hasDerivAt i' u hu, hasFDeriv_im_of_hasDerivAt k' u hu⟩)
      h_alg_extension_eq injection_witness (fun hik h_val_lt_one_4 => h_weight_split_bound i' _ (fun hiS => Finset.mem_erase.2 ⟨?_,
        Finset.mem_erase.2 ⟨fun h => h_33 h.symm, h_algebra_map_in_e i' hiS (by simp)⟩⟩))
      (fun hik tendsto_v => h_weight_split_bound k' _ (fun h_local_property => Finset.mem_erase.2 ⟨?_,
        Finset.mem_erase.2 ⟨fun h => hypothesis_bound h.symm, h_algebra_map_in_e k' h_local_property (by simp)⟩⟩))
    · rw [h_val_lt_one_4]; exact hik
    · rw [tendsto_v]; exact fun h => hik h.symm
  have r1 := finrank_insert_bound_under_quadratic_relation n P.β symmetric_positive_definite_imaginary x (T.erase v1) v1 (8 * E) E field_extension_valuation_closure
  rw [Finset.insert_erase h_v1_in_t] at r1
  have r2 := finrank_insert_bound_under_quadratic_relation n P.β symmetric_positive_definite_imaginary x iterated_tower_bounds v2 (8 * E + E) (2 * E) existence_of_t_and_pi
  rw [iterated_tower_bounds_3, Finset.insert_erase h_mem_erase_2] at r2
  have real_inequality_convexity := function_space_finrank_bound P.β symmetric_positive_definite_imaginary x (8 * E + E + 2 * E) (2 * (2 * E)) iterated_tower_bounds
  have zmod4_eval_ring_hom := h2 n P.β symmetric_positive_definite_imaginary x z δ (8 * E + E + 2 * E) hδ h_jacobian_nonvanishing
  have etale_lifting_2 := witness_exists_5 z δ (8 * E + E + 2 * E) (by omega) z_upper_bound hδ
  have hrank : Module.finrank ℂ (span_of_monomials P.β symmetric_positive_definite_imaginary x (8 * E) E T) ≤
      4 * ((2 * (2 * E) + 1) ^ iterated_tower_bounds.card * (2 ^ 8 * δ ^ 8 * (8 * E + E + 2 * E + 1) ^ (z - 1))) := by
    rw [← iterated_tower_bounds_3] at r2
    calc Module.finrank ℂ (span_of_monomials P.β symmetric_positive_definite_imaginary x (8 * E) E T)
        ≤ 2 * (2 * Module.finrank ℂ (span_of_monomials P.β symmetric_positive_definite_imaginary x (8 * E + E + 2 * E) (2 * (2 * E)) iterated_tower_bounds)) := by
          omega
      _ ≤ 2 * (2 * ((2 * (2 * E) + 1) ^ iterated_tower_bounds.card *
            Module.finrank ℂ (span_of_monomials P.β symmetric_positive_definite_imaginary x (8 * E + E + 2 * E) 0 ∅))) := by gcongr
      _ ≤ 4 * ((2 * (2 * E) + 1) ^ iterated_tower_bounds.card * (2 ^ 8 * δ ^ 8 * (8 * E + E + 2 * E + 1) ^ (z - 1))) := by
          have := zmod4_eval_ring_hom.trans etale_lifting_2
          have reduction_coordinate_height_dichotomy := Nat.mul_le_mul_left ((2 * (2 * E) + 1) ^ iterated_tower_bounds.card) this
          omega
  have h_card_bound_16 : (E + 1) ^ (z - 2) ≤ (supported_antidiagonal_tuple J' (8 * E)).card := by
    have kernel_nonzero : J'.Nonempty := Finset.card_pos.1 (by omega)
    have := h1b J' E kernel_nonzero
    have e : J'.card - 1 = z - 2 := by omega
    rwa [e] at this
  have hK : 319277809664 * δ ^ 8 < E + 1 := by
    have q_pow_scaled_lambda : (2 : ℕ) ^ 39 = 549755813888 := by norm_num
    have hd : 1 ≤ δ ^ 8 := Nat.one_le_pow _ _ hδ
    rw [hE, q_pow_scaled_lambda]
    omega
  have hlt := combined_polynomial_inequality E (δ ^ 8) z iterated_tower_bounds.card hz2 z_upper_bound (by omega) hK
  let W := span_of_monomials P.β symmetric_positive_definite_imaginary x (8 * E) E T
  let ι := supported_antidiagonal_subtype J' (8 * E) × (T → Fin (E + 1))
  have triple_sum_card_le : Fintype.card ι = (supported_antidiagonal_tuple J' (8 * E)).card * (E + 1) ^ T.card := by
    simp [ι, Fintype.card_prod, Fintype.card_coe]
  let fg_implies_finite_span : ι → W := fun q => ⟨fun u : symmetric_positive_definite_imaginary => mono P.β x q.1.1 (filter_from_extension T (fun s => (q.2 s : ℕ))) u,
    gen_mem_span P.β symmetric_positive_definite_imaginary x q.1.1 (Finset.mem_filter.1 q.1.2).1 _
      (fun k hk => by simp [filter_from_extension, hk])
      (fun k => by
        unfold filter_from_extension
        split_ifs with hk
        · exact Nat.lt_succ_iff.1 (q.2 ⟨k, hk⟩).2
        · exact Nat.zero_le _)⟩
  have weighted_monomial_function : ∀ (q : ι) (u : symmetric_positive_definite_imaginary), ((fg_implies_finite_span q : W) : symmetric_positive_definite_imaginary → ℂ) u =
      mono P.β x q.1.1 (filter_from_extension T (fun s => (q.2 s : ℕ))) u := fun q u => rfl
  have hlt' : Module.finrank ℂ W < Fintype.card ι := by
    rw [triple_sum_card_le]
    calc Module.finrank ℂ W < (E + 1) ^ (z - 2) * (E + 1) ^ (iterated_tower_bounds.card + 2) := lt_of_le_of_lt hrank hlt
      _ ≤ (supported_antidiagonal_tuple J' (8 * E)).card * (E + 1) ^ T.card := by
          rw [finrank_eq_card_4]
          exact Nat.mul_le_mul_right _ h_card_bound_16
  have not_lin_indep : ¬ LinearIndependent ℂ fg_implies_finite_span := fun hli =>
    absurd hli.fintype_card_le_finrank (not_le.2 hlt')
  obtain ⟨g, hg, q0, zero_character_bounded_denominator⟩ := Fintype.not_linearIndependent_iff.1 not_lin_indep
  have hg' : ∀ u : symmetric_positive_definite_imaginary, ∑ q : ι, g q * mono P.β x q.1.1 (filter_from_extension T (fun s => (q.2 s : ℕ))) u = 0 := by
    intro u
    have := congrArg (fun w : W => (w : symmetric_positive_definite_imaginary → ℂ) u) hg
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, Submodule.coe_zero, Pi.zero_apply, weighted_monomial_function] at this
    exact this
  let Q : (Fin 8 → ℕ) → MvPolynomial T ℂ := fun α =>
    if h : α ∈ supported_antidiagonal_tuple J' (8 * E) then
      ∑ m : T → Fin (E + 1), g (⟨α, h⟩, m) • MvPolynomial.monomial (toF m) (1 : ℂ)
    else 0
  have hQ : ∀ a : supported_antidiagonal_subtype J' (8 * E),
      Q a.1 = ∑ m : T → Fin (E + 1), g (a, m) • MvPolynomial.monomial (toF m) (1 : ℂ) := by
    intro a
    simp only [Q, dif_pos a.2]
  refine ⟨Q, ⟨q0.1.1, q0.1.2, ?_⟩, ?_, ?_⟩
  ·
    intro h0
    have hc : (Q q0.1).coeff (toF q0.2) = (∑ m : T → Fin (E + 1),
        g (q0.1, m) • MvPolynomial.monomial (toF m) (1 : ℂ)).coeff (toF q0.2) := by
      rw [hQ q0.1]
    rw [h0, MvPolynomial.coeff_zero, MvPolynomial.coeff_sum] at hc
    rw [Finset.sum_eq_single q0.2] at hc
    · rw [MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial, if_pos rfl, smul_eq_mul,
        mul_one] at hc
      exact zero_character_bounded_denominator hc.symm
    · intro m _ hm
      rw [MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial,
        if_neg (fun h => hm (toFinsupp_injective_x h)), smul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  ·
    intro α s
    by_cases hα : α ∈ supported_antidiagonal_tuple J' (8 * E)
    · rw [show Q α = ∑ m : T → Fin (E + 1), g (⟨α, hα⟩, m) • MvPolynomial.monomial (toF m) (1 : ℂ)
        from dif_pos hα]
      rw [MvPolynomial.degreeOf_le_iff]
      intro d hd
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_sum] at hd
      obtain ⟨m, -, hm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
      rw [MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial] at hm
      split_ifs at hm with h_half_dim
      · rw [← h_half_dim, toFinsupp_apply_x]
        exact Nat.lt_succ_iff.1 (m s).2
      · simp at hm
    · rw [show Q α = 0 from dif_neg hα, MvPolynomial.degreeOf_zero]
      exact Nat.zero_le _
  ·
    intro u hu
    have key := hg' ⟨u, hu⟩
    rw [Fintype.sum_prod_type] at key
    rw [← Finset.sum_coe_sort (supported_antidiagonal_tuple J' (8 * E))]
    rw [← key]
    apply Finset.sum_congr rfl
    intro a _
    rw [hQ a, map_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro m _
    rw [MvPolynomial.smul_eval, monomial_eval_product]
    simp only [mono, product_over_extension]
    ring

end abc_analytic_foundation.H
