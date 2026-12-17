module

public import Proofs.spectral_approximation_main
public import Proofs.field_encoding_injectivity
public import Proofs.bijective_modular_split

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation.eigenvalue_support_properties
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (E : main_structure_spectral_character_approximation L)

theorem disjoint_fibers {t t' : ℕ} (h : t ≠ t') {μ : ℝ} (h1 : μ ∈ E.g.pairing_map t) (h2 : μ ∈ E.g.pairing_map t') :
    False := by
  wlog hlt : t < t' generalizing t t'
  · exact this (Ne.symm h) h2 h1 (lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm h))
  simp only [Parameters.pairing_map, Set.mem_Ioc] at h1 h2
  have hη := E.g.h_eta_pos_4
  have hβ := E.g.beta_pos_x
  have hc : (t : ℝ) + 1 ≤ t' := by exact_mod_cast Nat.succ_le_of_lt hlt
  have : E.g.β * Real.exp ((t + 1) * E.g.η) ≤ E.g.β * Real.exp (t' * E.g.η) :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hc hη.le)) hβ.le
  linarith [h1.2, h2.1]

theorem membership_in_unique {i j j' : ℕ} (h : i ∈ E.index_block j) (h' : i ∈ E.index_block j') : j = j' := by
  simp only [main_structure_spectral_character_approximation.index_block, Finset.mem_Ico] at h h'
  have key : ∀ a b : ℕ, i ∈ Finset.Ico (a * E.N₁) ((a + 1) * E.N₁ - 1) → b * E.N₁ ≤ i → ¬ a < b := by
    intro a b ha hb hab
    rw [Finset.mem_Ico] at ha
    have h3 : (a + 1) * E.N₁ ≤ b * E.N₁ := Nat.mul_le_mul_right _ hab
    exact lt_irrefl i (lt_of_lt_of_le (lt_of_lt_of_le ha.2 (Nat.sub_le _ _)) (h3.trans hb))
  rcases lt_trichotomy j j' with hl | he | hg
  · exact absurd hl (key j j' (Finset.mem_Ico.2 h) h'.1)
  · exact he
  · exact absurd hg (key j' j (Finset.mem_Ico.2 h') h.1)

theorem eigenvalue_membership_iff_index_membership {i j : ℕ} {μ : ℝ} (hμ : μ ∈ E.g.pairing_map i) : μ ∈ E.union_of_sets_for_block j ↔ i ∈ E.index_block j := by
  simp only [main_structure_spectral_character_approximation.union_of_sets_for_block, Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨t, ht, hμt⟩
    by_cases hti : t = i
    · exact hti ▸ ht
    · exact (disjoint_fibers E hti hμt hμ).elim
  · intro hi
    exact ⟨i, hi, hμ⟩

theorem eigenvalues_disjoint {j j' : ℕ} (h : j ≠ j') {μ : ℝ} (h1 : μ ∈ E.union_of_sets_for_block j) (h2 : μ ∈ E.union_of_sets_for_block j') :
    False := by
  simp only [main_structure_spectral_character_approximation.union_of_sets_for_block, Set.mem_iUnion, exists_prop] at h1
  obtain ⟨t, ht, hμ⟩ := h1
  exact h (membership_in_unique E ht ((eigenvalue_membership_iff_index_membership E hμ).1 h2))

theorem eigenvalues_measurable (j : ℕ) : MeasurableSet (E.union_of_sets_for_block j) :=
  Finset.measurableSet_biUnion _ fun t _ => by unfold Parameters.pairing_map; exact measurableSet_Ioc

theorem index_bounded_by_K {t j : ℕ} (ht : t ∈ E.index_block j) (hj : j < E.alg_closure_zmod_p_unitary_approximation_setup) : t < E.g.K := by
  simp only [main_structure_spectral_character_approximation.index_block, Finset.mem_Ico] at ht
  have h3 : (j + 1) * E.N₁ ≤ E.alg_closure_zmod_p_unitary_approximation_setup * E.N₁ := Nat.mul_le_mul_right _ hj
  rw [E.frame_K_transformation, mul_comm]
  exact lt_of_lt_of_le (lt_of_lt_of_le ht.2 (Nat.sub_le _ _)) h3

theorem indicator_off_diagonal_zero {j ring_int_embedding : ℕ} {μ : ℝ} (h0 : μ ∈ E.union_of_sets_for_block ring_int_embedding) (hj : j ≠ ring_int_embedding) :
    (E.union_of_sets_for_block j).indicator (1 : ℝ → ℝ≥0) μ = 0 :=
  Set.indicator_of_notMem (fun h => eigenvalues_disjoint E hj h h0) _

theorem v_on_eigenvalue_support (v : weight_function_type L) {τ : L ≃ₐ[ℚ] L} {k ring_int_embedding : ℕ} {μ : ℝ} (hj0 : ring_int_embedding < E.alg_closure_zmod_p_unitary_approximation_setup)
    (h0 : μ ∈ E.union_of_sets_for_block ring_int_embedding) : E.weighted_step_function v τ k μ = v τ ring_int_embedding k := by
  unfold main_structure_spectral_character_approximation.weighted_step_function
  rw [Finset.sum_eq_single ring_int_embedding]
  · rw [Set.indicator_of_mem h0, Pi.one_apply, mul_one]
  · intro j _ hj
    rw [indicator_off_diagonal_zero E h0 hj, mul_zero]
  · intro h
    exact absurd (Finset.mem_range.2 hj0) h

theorem v_off_eigenvalue_support_zero (v : weight_function_type L) {τ : L ≃ₐ[ℚ] L} {k : ℕ} {μ : ℝ} (h : ∀ j < E.alg_closure_zmod_p_unitary_approximation_setup, μ ∉ E.union_of_sets_for_block j) :
    E.weighted_step_function v τ k μ = 0 :=
  Finset.sum_eq_zero fun j hj => by rw [Set.indicator_of_notMem (h j (Finset.mem_range.1 hj)), mul_zero]

theorem f_on_eigenvalue_support (f : quotient_valid_sections L) {τ : L ≃ₐ[ℚ] L} {k ring_int_embedding : ℕ} {μ : ℝ} (hj0 : ring_int_embedding < E.alg_closure_zmod_p_unitary_approximation_setup)
    (h0 : μ ∈ E.union_of_sets_for_block ring_int_embedding) : E.mk_word f τ k μ = if k < f τ ring_int_embedding then 1 else 0 := by
  unfold main_structure_spectral_character_approximation.mk_word
  rw [Finset.sum_eq_single ring_int_embedding]
  · by_cases hk : k < f τ ring_int_embedding
    · rw [if_pos hk, if_pos hk, Set.indicator_of_mem h0, Pi.one_apply]
    · rw [if_neg hk, if_neg hk]
  · intro j _ hj
    by_cases hk : k < f τ j
    · rw [if_pos hk, indicator_off_diagonal_zero E h0 hj]
    · rw [if_neg hk]
  · intro h
    exact absurd (Finset.mem_range.2 hj0) h

theorem f_off_eigenvalue_support_zero (f : quotient_valid_sections L) {τ : L ≃ₐ[ℚ] L} {k : ℕ} {μ : ℝ} (h : ∀ j < E.alg_closure_zmod_p_unitary_approximation_setup, μ ∉ E.union_of_sets_for_block j) :
    E.mk_word f τ k μ = 0 :=
  Finset.sum_eq_zero fun j hj => by
    by_cases hk : k < f τ j
    · rw [if_pos hk, Set.indicator_of_notMem (h j (Finset.mem_range.1 hj))]
    · rw [if_neg hk]

theorem fixed_pair_in_index_set (τ : L ≃ₐ[ℚ] L) {j : ℕ} (hj : j < E.alg_closure_zmod_p_unitary_approximation_setup) : E.galois_action_shift (τ, j) ∈ E.product_of_G := by
  classical
  unfold main_structure_spectral_character_approximation.product_of_G
  exact Finset.mem_image_of_mem _ (Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_range.2 hj⟩)

open Classical in
theorem update_sum_identity (f : quotient_valid_sections L) (τ : L ≃ₐ[ℚ] L) {j : ℕ} (hj : j < E.alg_closure_zmod_p_unitary_approximation_setup) (x : ℕ) :
    E.total_index_sum (Function.update f τ (Function.update (f τ) j x)) + f τ j = E.total_index_sum f + x := by
  have h1 : ∀ g : quotient_valid_sections L, E.total_index_sum g = (∑ j' ∈ Finset.range E.alg_closure_zmod_p_unitary_approximation_setup, g τ j') +
      ∑ τ' ∈ Finset.univ.erase τ, ∑ j' ∈ Finset.range E.alg_closure_zmod_p_unitary_approximation_setup, g τ' j' :=
    fun g => (Finset.add_sum_erase _ _ (Finset.mem_univ τ)).symm
  have h2 : ∀ φ : ℕ → ℕ, ∑ j' ∈ Finset.range E.alg_closure_zmod_p_unitary_approximation_setup, φ j' = φ j + ∑ j' ∈ (Finset.range E.alg_closure_zmod_p_unitary_approximation_setup).erase j, φ j' :=
    fun φ => (Finset.add_sum_erase _ _ (Finset.mem_range.2 hj)).symm
  rw [h1 (Function.update f τ (Function.update (f τ) j x)), h1 f,
    h2 (Function.update f τ (Function.update (f τ) j x) τ), h2 (f τ)]
  have e1 : ∑ τ' ∈ Finset.univ.erase τ, ∑ j' ∈ Finset.range E.alg_closure_zmod_p_unitary_approximation_setup,
      Function.update f τ (Function.update (f τ) j x) τ' j' =
      ∑ τ' ∈ Finset.univ.erase τ, ∑ j' ∈ Finset.range E.alg_closure_zmod_p_unitary_approximation_setup, f τ' j' :=
    Finset.sum_congr rfl fun τ' hτ' => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hτ')]
  have e2 : ∑ j' ∈ (Finset.range E.alg_closure_zmod_p_unitary_approximation_setup).erase j, Function.update f τ (Function.update (f τ) j x) τ j' =
      ∑ j' ∈ (Finset.range E.alg_closure_zmod_p_unitary_approximation_setup).erase j, f τ j' :=
    Finset.sum_congr rfl fun j' hj' => by
      rw [Function.update_self, Function.update_of_ne (Finset.ne_of_mem_erase hj')]
  rw [e1, e2, Function.update_self, Function.update_self]
  ring

theorem automorphism_count_bound : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ≤ E.Z / 4 := by
  have hc : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) = Fintype.card E.w.D := by
    rw [Fintype.card_eq_nat_card (α := L ≃ₐ[ℚ] L), IsGalois.card_aut_eq_finrank,
      Module.finrank_eq_card_basis E.w.b]
  have h5 : (5 : ℝ) ≤ E.P := by exact_mod_cast E.lower_bound_on_M
  have hP : (5 : ℝ) ^ Fintype.card E.w.D ≤ E.Z :=
    (pow_le_pow_left₀ (by norm_num) h5 _).trans E.pow_le
  have hb := one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ 4) (Fintype.card E.w.D)
  norm_num at hb
  rw [hc]
  linarith

theorem index_threshold_bound : (E.alg_closure_zmod_p_unitary_approximation_setup : ℝ) ≤ E.Z / 2 := by
  have h1 : 2 * E.alg_closure_zmod_p_unitary_approximation_setup ≤ E.g.K := by
    rw [E.frame_K_transformation]
    exact Nat.mul_le_mul_right _ E.h_n1_lower_bound
  have h2 : (2 * E.alg_closure_zmod_p_unitary_approximation_setup : ℝ) ≤ E.g.K := by exact_mod_cast h1
  linarith [E.lower_monotone_in_level]

theorem upsilon_bound : (E.υ : ℝ) ≤ 1 + 2 * E.Z := by
  have h_z_nonneg : (0 : ℝ) ≤ E.Z := by linarith [E.lower_bound_z]
  have lam_pow_bound : (5 : ℝ) ≤ E.P := by exact_mod_cast E.lower_bound_on_M
  have hq_inv : (0 : ℝ) < E.P := by linarith
  have log_witness_bound : 1 ≤ Real.log E.P := by
    rw [Real.le_log_iff_exp_le hq_inv]
    have := Real.exp_one_lt_d9
    linarith
  have house_pow_le_pow_house : (E.P : ℝ) ^ E.υ ≤ E.P * E.sc.lo ^ 2 := E.h_pow_le_mul_lo_sq
  have hpos : 0 < (E.P : ℝ) ^ E.υ := pow_pos hq_inv _
  have hlo : E.sc.lo ^ 2 ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at house_pow_le_pow_house
    linarith
  have hl := Real.log_le_log hpos house_pow_le_pow_house
  rw [Real.log_pow, Real.log_mul hq_inv.ne' hlo, Real.log_pow] at hl
  have hs : Real.sqrt E.Z ≤ E.Z := by
    nlinarith [Real.sq_sqrt h_z_nonneg, Real.sqrt_nonneg E.Z, mul_self_nonneg (Real.sqrt E.Z - 1), E.lower_bound_z]
  have h_log_ratio : Real.log E.sc.lo ≤ E.Z := E.log_bound_sqrt.trans hs
  by_contra hc
  push_neg at hc
  have h3 := mul_lt_mul_of_pos_right hc (lt_of_lt_of_le one_pos log_witness_bound)
  have h4 := mul_le_mul_of_nonneg_left log_witness_bound h_z_nonneg
  push_cast at hl h3
  nlinarith

theorem cubic_implies_nat_ceil_bound {r : ℕ} (hr : (r : ℝ) ≤ E.Z ^ 3) : r ≤ ⌈E.Z ^ 5⌉₊ := by
  have jac_det_field : (1 : ℝ) ≤ E.Z := by linarith [E.lower_bound_z]
  exact Nat.cast_le.1 ((hr.trans (pow_le_pow_right₀ jac_det_field (by norm_num))).trans (Nat.le_ceil _))

theorem is_zmod_reduction (r : ℕ) {q : ℕ} (X : product_finite_type → vec_mod_q E.w.D q) (o : product_finite_type) (j : E.w.D) :
    E.lift_to_power r X o j = (((X o j).val : ℕ) : ZMod (E.P ^ r)) := by
  simp only [main_structure_spectral_character_approximation.lift_to_power, basis_repr_to_zmod, additive_combinatorics_sieve.Field.basis_repr_rounding, Int.cast_natCast]

theorem top_eq_g_smul {r : ℕ} (hr : (r : ℝ) ≤ E.Z ^ 3) : E.top = E.P ^ r * E.complement_power r := by
  unfold main_structure_spectral_character_approximation.top main_structure_spectral_character_approximation.complement_power
  rw [← pow_add, Nat.add_sub_cancel' (cubic_implies_nat_ceil_bound E hr)]

theorem preservation_under {r : ℕ} (hr : (r : ℝ) ≤ E.Z ^ 3) (X : product_finite_type → vec_mod_q E.w.D E.top)
    (H : product_finite_type → vec_mod_q E.w.D (E.complement_power r)) (h : uniform_random_variable (fun o => (X o, H o))) : uniform_random_variable (shifted_pair (E.lift_to_power r X) H) := by
  haveI : NeZero (E.P ^ r) := ⟨pow_ne_zero _ E.p.1.P.prop.ne_zero⟩
  have htop := top_eq_g_smul E hr
  have hres : E.lift_to_power r X = fun o => reduce_mod_n (E.P ^ r) (X o) := by
    funext o j
    rw [is_zmod_reduction]
    rfl
  have hbij := modular_arithmetic_decomposition.bijective_two_way_split E.w.D (E.P ^ r) (E.complement_power r) htop
  have hf : Function.Bijective (fun p : vec_mod_q E.w.D E.top × vec_mod_q E.w.D (E.complement_power r) =>
      ((reduce_mod_n (E.P ^ r) p.1, p.2), quotient_mod_v (E.P ^ r) (E.complement_power r) p.1)) := by
    constructor
    · rintro ⟨x, y⟩ ⟨x', y'⟩ he
      simp only [Prod.mk.injEq] at he
      obtain ⟨⟨h1, h2⟩, h3⟩ := he
      have hx : x = x' := hbij.1 (Prod.ext h1 h3)
      rw [hx, h2]
    · rintro ⟨⟨a, y⟩, t⟩
      obtain ⟨x, hx⟩ := hbij.2 (a, t)
      simp only [Prod.mk.injEq] at hx
      exact ⟨(x, y), by simp [hx.1, hx.2]⟩
  have hU := modular_arithmetic_decomposition.bijection_preserves_independence h hf
  rw [hres]
  exact independent_family_measure.indep_fst (E := fun o => (reduce_mod_n (E.P ^ r) (X o), H o))
    (E' := fun o => quotient_mod_v (E.P ^ r) (E.complement_power r) (X o)) hU

end spectral_character_approximation.main_structure_spectral_character_approximation.eigenvalue_support_properties

end

