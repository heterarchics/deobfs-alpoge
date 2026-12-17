module

public import Proofs.derivation_span_height

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.V.height_bound_roth_theorem
open Matrix Height bounded_height_framework_2.V.primcodable_structure bounded_height_framework_2.V.adelic_transcendence_setup
open bounded_height_framework_2.height_bound_implications.algebraic_height_bounds_3 (choice_admissibility mv_polynomial_coefficient_sum_abs)
open Fintype (card)

private theorem val_equals_phi {K F : Type} [Field K] [Field F] (z : bounded_height_framework_2.V.pointed_stalk_hom K F) (y : z.A) :
    z.val y = z.φ y := by
  simp [bounded_height_framework_2.V.pointed_stalk_hom.val]

private theorem map_composition_val_phi {K F α β : Type} [Field K] [Field F] (z : bounded_height_framework_2.V.pointed_stalk_hom K F)
    (P : Matrix α β z.A) : (P.map z.A.subtype).map z.val = P.map z.φ := by
  ext i k
  exact val_equals_phi z (P i k)

private theorem val_preserves_matrix_product_height_bound_roth_theorem {K F α β γ : Type} [Field K] [Field F] [Fintype β]
    (z : bounded_height_framework_2.V.pointed_stalk_hom K F) (M : Matrix α β K) (N : Matrix β γ K) (hM : ∀ i k, M i k ∈ z.A)
    (hN : ∀ k l, N k l ∈ z.A) :
    (M * N).map z.val = M.map z.val * N.map z.val := by
  obtain ⟨M', rfl⟩ : ∃ M' : Matrix α β z.A, M'.map z.A.subtype = M :=
    ⟨Matrix.of fun i k => ⟨M i k, hM i k⟩, rfl⟩
  obtain ⟨N', rfl⟩ : ∃ N' : Matrix β γ z.A, N'.map z.A.subtype = N :=
    ⟨Matrix.of fun i k => ⟨N i k, hN i k⟩, rfl⟩
  rw [← Matrix.map_mul, map_composition_val_phi, map_composition_val_phi, map_composition_val_phi, Matrix.map_mul]

private theorem val_determinant {K F α : Type} [Field K] [Field F] [Fintype α] [DecidableEq α]
    (z : bounded_height_framework_2.V.pointed_stalk_hom K F) (M : Matrix α α K) (hM : ∀ i k, M i k ∈ z.A) :
    z.val M.det = (M.map z.val).det := by
  obtain ⟨M', rfl⟩ : ∃ M' : Matrix α α z.A, M'.map z.A.subtype = M :=
    ⟨Matrix.of fun i k => ⟨M i k, hM i k⟩, rfl⟩
  have h1 : (M'.map z.A.subtype).det = z.A.subtype M'.det := (RingHom.map_det _ _).symm
  rw [h1, map_composition_val_phi]
  exact (val_equals_phi z _).trans (RingHom.map_det _ _)

private theorem val_preserves_integer_cast {K F : Type} [Field K] [Field F] (z : bounded_height_framework_2.V.pointed_stalk_hom K F) (c : ℤ) :
    z.val (c : K) = c := by
  have h := val_equals_phi z (c : z.A)
  rw [map_intCast] at h
  simpa using h

private theorem val_zero_eq_zero_cost_monotonicity_and_valuation_properties {K F : Type} [Field K] [Field F] (z : bounded_height_framework_2.V.pointed_stalk_hom K F) :
    z.val (0 : K) = 0 := by
  simpa using val_preserves_integer_cast z 0

private theorem val_add_integer_shift {K F : Type} [Field K] [Field F] (z : bounded_height_framework_2.V.pointed_stalk_hom K F) {x : K}
    (hx : x ∈ z.A) (c : ℤ) : z.val (x + c) = z.val x + c := by
  have h := val_equals_phi z (⟨x, hx⟩ + c)
  rw [map_add, map_intCast, ← val_equals_phi z ⟨x, hx⟩] at h
  simpa using h

private theorem degree_of_sum_leq_sum_of_degrees {σ : Type} (P R : MvPolynomial σ ℤ) :
    mv_polynomial_coefficient_sum_abs (P + R) ≤ mv_polynomial_coefficient_sum_abs P + mv_polynomial_coefficient_sum_abs R := by
  classical
  unfold mv_polynomial_coefficient_sum_abs
  calc ∑ d ∈ (P + R).support, ((P + R).coeff d).natAbs
      ≤ ∑ d ∈ P.support ∪ R.support, ((P + R).coeff d).natAbs :=
        Finset.sum_le_sum_of_subset MvPolynomial.support_add
    _ ≤ ∑ d ∈ P.support ∪ R.support, ((P.coeff d).natAbs + (R.coeff d).natAbs) :=
        Finset.sum_le_sum fun d _ => by simpa using Int.natAbs_add_le (P.coeff d) (R.coeff d)
    _ = _ := by
        rw [Finset.sum_add_distrib]
        congr 1
        · refine (Finset.sum_subset Finset.subset_union_left fun d _ hd => ?_).symm
          simp only [MvPolynomial.mem_support_iff, not_not] at hd
          simp [hd]
        · refine (Finset.sum_subset Finset.subset_union_right fun d _ hd => ?_).symm
          simp only [MvPolynomial.mem_support_iff, not_not] at hd
          simp [hd]

private theorem degree_of_finset_sum_leq_sum_of_degrees {σ τ : Type} (s : Finset τ) (P : τ → MvPolynomial σ ℤ) :
    mv_polynomial_coefficient_sum_abs (∑ t ∈ s, P t) ≤ ∑ t ∈ s, mv_polynomial_coefficient_sum_abs (P t) := by
  classical
  refine Finset.induction_on s ?_ ?_
  · simp [mv_polynomial_coefficient_sum_abs]
  · intro t s ht ih
    rw [Finset.sum_insert ht, Finset.sum_insert ht]
    exact (degree_of_sum_leq_sum_of_degrees _ _).trans (Nat.add_le_add_left ih _)

private theorem mv_polynomial_l1_norm_monomial {σ : Type} (d : σ →₀ ℕ) (c : ℤ) :
    mv_polynomial_coefficient_sum_abs (MvPolynomial.monomial d c) ≤ c.natAbs := by
  classical
  unfold mv_polynomial_coefficient_sum_abs
  by_cases hc : c = 0
  · simp [hc]
  · rw [MvPolynomial.support_monomial]
    simp [hc]

private theorem norm_const_times_var {σ : Type} (i : σ) (c : ℤ) :
    mv_polynomial_coefficient_sum_abs (MvPolynomial.C c * MvPolynomial.X i) ≤ c.natAbs := by
  rw [← pow_one (MvPolynomial.X i), MvPolynomial.C_mul_X_pow_eq_monomial]
  exact mv_polynomial_l1_norm_monomial _ _

private theorem weight_X_mul_X_eq_one {σ : Type} (i k : σ) :
    mv_polynomial_coefficient_sum_abs (MvPolynomial.X i * MvPolynomial.X k : MvPolynomial σ ℤ) ≤ 1 := by
  simp only [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one]
  exact mv_polynomial_l1_norm_monomial _ _

private theorem height_of_constant_poly {σ : Type} (c : ℤ) :
    mv_polynomial_coefficient_sum_abs (MvPolynomial.C c : MvPolynomial σ ℤ) ≤ c.natAbs := by
  rw [MvPolynomial.C_apply]
  exact mv_polynomial_l1_norm_monomial _ _

private theorem size_monotone_inductive_step_arithmetic {L L' : ℕ} (h : L ≤ L') : size L ≤ size L' :=
  Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos h)

private theorem two_pow_k_le_size {t L X : ℕ} (ht : t ≤ L) (hX : 2 ≤ X) : 2 ^ t ≤ X ^ size L := by
  have h1 : L ≤ size L := by
    unfold size
    exact ((Nat.lt_two_pow_self).le.trans (Nat.lt_two_pow_self).le)
  exact (Nat.pow_le_pow_right two_pos (ht.trans h1)).trans (Nat.pow_le_pow_left hX _)

private theorem floor_exp_lower_bound (L : ℕ) : 2 ≤ size L := by
  unfold size
  calc 2 = 2 ^ 1 := rfl
    _ ≤ 2 ^ 2 ^ L := Nat.pow_le_pow_right two_pos (Nat.one_le_two_pow)

private theorem germ_monotone (𝒢 : Germ ℚ) {a X L L' k k' : ℕ} (h : 𝒢.valuation_compatibility_state_machine_expansion a X L k) (hL : a ≤ L')
    (hle : L' + threshold_power a k' ≤ L + threshold_power a k) : 𝒢.valuation_compatibility_state_machine_expansion a X L' k' := by
  obtain ⟨h1, -, h3, h4⟩ := h
  exact ⟨h1, hL, h3, fun H hH hS => h4 H hH ⟨hS.1.trans (size_monotone_inductive_step_arithmetic hle),
    hS.2.trans (Nat.pow_le_pow_right (by omega) (size_monotone_inductive_step_arithmetic hle))⟩⟩

private theorem sum_bound_height_bound_roth_theorem (a : ℕ) : threshold_power a 3 + threshold_power a 1 + threshold_power a 2 + threshold_power a 1 ≤ threshold_power a 5 := by
  unfold threshold_power
  set c := 1000 * (a + 1)
  have hc : 4 ≤ c := by omega
  have h2 : 4 ≤ c ^ 2 := hc.trans (Nat.le_self_pow (by norm_num) c)
  have h13 : c ≤ c ^ 3 := Nat.le_self_pow (by norm_num) c
  have h23 : c ^ 2 ≤ c ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have e : c ^ 5 = c ^ 2 * c ^ 3 := by ring
  rw [e, pow_one]
  nlinarith

private theorem binom_mono (a : ℕ) {k k' : ℕ} (h : k ≤ k') : threshold_power a k ≤ threshold_power a k' :=
  Nat.pow_le_pow_right (by positivity) h

private theorem germ_monotone_in_L (field_ext_intro : germ_closure_properties_height_bound_roth_theorem_2) (𝒢 : Germ ℚ) {X L L' : ℕ} {f : 𝒢.K} (hX : 1 ≤ X)
    (hL : L ≤ L') (h : 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X L f) : 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X L' f :=
  (field_ext_intro ℚ 𝒢 0 X L).1 X L' f hX le_rfl hL h

private theorem germ_linear_combination (field_ext_intro : germ_closure_properties_height_bound_roth_theorem_2) (𝒢 : Germ ℚ) {a X L : ℕ} {ι : Type} [Fintype ι]
    (y : ι → 𝒢.K) (c : ι → ℤ) (hs : 𝒢.s ≤ a) (h_a_le_l : a ≤ L) (hX : 2 ≤ X) (hcard : card ι ≤ 2 ^ a)
    (hy : ∀ i, 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X L (y i)) (hc : ∑ i, (c i).natAbs ≤ 2 ^ L) :
    𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X (L + threshold_power a 1) (∑ i, y i * (c i : 𝒢.K)) := by
  have hS : choice_admissibility X (size L) (∑ i, MvPolynomial.C (c i) * MvPolynomial.X i) := by
    refine ⟨(MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => ?_), ?_⟩
    · refine ((MvPolynomial.totalDegree_mul _ _).trans ?_).trans
        ((by norm_num : 1 ≤ 2).trans (floor_exp_lower_bound L))
      rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X]
    · exact (degree_of_finset_sum_leq_sum_of_degrees _ _).trans ((Finset.sum_le_sum fun i _ => norm_const_times_var i (c i)).trans
        (hc.trans (two_pow_k_le_size le_rfl hX)))
  have h := (field_ext_intro ℚ 𝒢 a X L).2.2.2.1 ι y _ hs h_a_le_l hX hcard hy hS
  simpa [mul_comm] using h

private theorem germ_bilinear_plus_constant (field_ext_intro : germ_closure_properties_height_bound_roth_theorem_2) (𝒢 : Germ ℚ) {a X L : ℕ} {μ : Type} [Fintype μ]
    (y z : μ → 𝒢.K) (c : ℤ) (hs : 𝒢.s ≤ a) (h_a_le_l : a ≤ L) (hX : 2 ≤ X) (hcard : 2 * card μ ≤ 2 ^ a)
    (hy : ∀ k, 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X L (y k)) (hz : ∀ k, 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X L (z k)) (hc : card μ + c.natAbs ≤ 2 ^ L) :
    𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X (L + threshold_power a 1) (∑ k, y k * z k + c) := by
  have hS : choice_admissibility X (size L) (∑ k, MvPolynomial.X (Sum.inl k) * MvPolynomial.X (Sum.inr k) +
      MvPolynomial.C c : MvPolynomial (μ ⊕ μ) ℤ) := by
    refine ⟨(MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_), ?_⟩
    · refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun k _ => ?_)
      refine ((MvPolynomial.totalDegree_mul _ _).trans ?_).trans (floor_exp_lower_bound L)
      simp
    · rw [MvPolynomial.totalDegree_C]
      exact Nat.zero_le _
    · refine (degree_of_sum_leq_sum_of_degrees _ _).trans (le_trans ?_ (hc.trans (two_pow_k_le_size le_rfl hX)))
      refine Nat.add_le_add ((degree_of_finset_sum_leq_sum_of_degrees _ _).trans ?_) (height_of_constant_poly c)
      refine (Finset.sum_le_sum fun k _ => weight_X_mul_X_eq_one _ _).trans ?_
      simp
  have hyz : ∀ i, 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X L (Sum.elim y z i) := fun i => by cases i <;> simp [hy, hz]
  have h := (field_ext_intro ℚ 𝒢 a X L).2.2.2.1 (μ ⊕ μ) (Sum.elim y z) _ hs h_a_le_l hX
    (by simpa [Fintype.card_sum, two_mul] using hcard) hyz hS
  simpa using h

theorem implication_chain_3_assertion : germ_height_controlled_elements_existence := by
  intro field_ext_intro h_jacobian_comp h_intro_30 h_intro_ctx_2 𝒢 a X L j h κ ν _ _ v Ψ h_index_var ha hj h_indep_pair_7 hΨ hH
  obtain ⟨m, B, lin_indep_b, h_bound_19, h_m_bound⟩ := hH
  have house_pow_le_pow_house : card ν ≤ card ν ^ 2 ∧ card ν ^ 2 ≤ card ν ^ 4 := by
    rcases Nat.eq_zero_or_pos (card ν) with h0 | h0
    · simp [h0]
    · exact ⟨Nat.le_self_pow (by norm_num) _, Nat.pow_le_pow_right h0 (by norm_num)⟩
  have hna : card ν ≤ a := by linarith [house_pow_le_pow_house.1, house_pow_le_pow_house.2]
  have main_implication_one_holds_number_theoretic_transfer : a < 2 ^ a := Nat.lt_two_pow_self
  have hs : 𝒢.s ≤ a := h_index_var.1
  have h_a_le_l : a ≤ L := h_index_var.2.1
  have hX : 2 ≤ X := h_index_var.2.2.1
  have height_bound_3 := sum_bound_height_bound_roth_theorem a
  have r_ge_four : 𝒢.valuation_compatibility_state_machine_expansion a X L 4 :=
    germ_monotone 𝒢 h_index_var h_a_le_l (Nat.add_le_add_left (binom_mono a (by norm_num)) L)
  have valuation_compat_expansion : 𝒢.valuation_compatibility_state_machine_expansion a X (L + threshold_power a 3 + threshold_power a 1) 2 := germ_monotone 𝒢 h_index_var (by omega) (by omega)
  obtain ⟨obtained_length, m', ℓ, hlen, h_length_bound_3, hli, h_deformation⟩ := h_intro_ctx_2 𝒢 a X L j κ ν v Ψ r_ge_four hna hj h_indep_pair_7 hΨ
  have hmm : m' = m := by
    have e1 := finrank_span_eq_card hli
    have e2 := finrank_span_eq_card lin_indep_b
    rw [h_deformation] at e1
    rw [h_bound_19] at e2
    simpa using e1.symm.trans e2
  subst hmm
  have hmn : m' ≤ card ν := by simpa using lin_indep_b.fintype_card_le_finrank
  set R : Matrix (Fin m') ν 𝒢.K := Matrix.of fun i l => fold_derivations v (ℓ i) (Ψ l) with r_def
  have h_valuation_subring_2 : ∀ i l, 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X (L + threshold_power a 3) (R i l) := fun i l => obtained_length (ℓ i) (hlen i).le l
  have hRA : ∀ i l, R i l ∈ 𝒢.z.A := fun i l => (h_valuation_subring_2 i l).1
  obtain ⟨T, hRT⟩ : ∃ T : Matrix (Fin m') (Fin m') ℚ, R.map 𝒢.z.val = T * B := by
    have hc : ∀ i, ∃ c : Fin m' → ℚ, ∑ k, c k • B.row k = (R.map 𝒢.z.val) i := fun i => by
      rw [← Submodule.mem_span_range_iff_exists_fun, h_bound_19, ← h_deformation]
      exact Submodule.subset_span ⟨i, rfl⟩
    choose c hc using hc
    refine ⟨Matrix.of c, ?_⟩
    ext i l
    rw [← hc i]
    simp [Matrix.mul_apply, Finset.sum_apply, Matrix.row]
  have h_det_ne_zero_3 : T.det ≠ 0 := by
    intro h0
    obtain ⟨c, hc0, h_case⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h0
    refine hc0 (funext (Fintype.linearIndependent_iff.1 hli c ?_))
    have h1 : c ᵥ* R.map 𝒢.z.val = 0 := by
      rw [hRT, ← Matrix.vecMul_vecMul, h_case, Matrix.zero_vecMul]
    rw [← h1]
    ext l
    simp [Matrix.vecMul, dotProduct, Finset.sum_apply, r_def]
  obtain ⟨𝒬, h_q_exists_11, valuation_matrix, hw⟩ := h_intro_30 ν m' B lin_indep_b
  have card_v_bound : card ν ≤ 2 ^ a := by omega
  have key : ∀ Q ∈ 𝒬, IsUnit (R * Q.map ((↑) : ℤ → 𝒢.K)).det ∧ ∀ i l,
      ((R * Q.map ((↑) : ℤ → 𝒢.K))⁻¹ * R) i l ∈ 𝒢.z.A ∧
      𝒢.z.val (((R * Q.map ((↑) : ℤ → 𝒢.K))⁻¹ * R) i l) = ((B * Q.map ((↑) : ℤ → ℚ))⁻¹ * B) i l ∧
      ∀ c : ℤ, c.natAbs ≤ 1 →
        𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X (L + threshold_power a 5) (((R * Q.map ((↑) : ℤ → 𝒢.K))⁻¹ * R) i l + c) := by
    intro Q hQ
    obtain ⟨hQb, h_q_bound_2, -⟩ := valuation_matrix Q hQ
    have hsum : ∀ k, ∑ l, (Q l k).natAbs ≤ 2 ^ (L + threshold_power a 3) := fun k => by
      calc ∑ l, (Q l k).natAbs ≤ ∑ _l : ν, 2 ^ (3 * card ν ^ 2) :=
            Finset.sum_le_sum fun l _ => by
              have h1 := hQb l k
              rw [Int.abs_eq_natAbs] at h1
              exact_mod_cast h1
        _ = card ν * 2 ^ (3 * card ν ^ 2) := by simp
        _ ≤ 2 ^ card ν * 2 ^ (3 * card ν ^ 2) := Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
        _ = 2 ^ (card ν + 3 * card ν ^ 2) := (pow_add _ _ _).symm
        _ ≤ 2 ^ (L + threshold_power a 3) := Nat.pow_le_pow_right two_pos (by linarith [house_pow_le_pow_house.1, house_pow_le_pow_house.2])
    have h_valuation_subring_closure : ∀ i k, 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X (L + threshold_power a 3 + threshold_power a 1) ((R * Q.map ((↑) : ℤ → 𝒢.K)) i k) :=
      fun i k => by
        have h1 := germ_linear_combination field_ext_intro 𝒢 (R i) (fun l => Q l k) hs (by omega) hX card_v_bound
          (fun l => h_valuation_subring_2 i l) (hsum k)
        simpa [Matrix.mul_apply] using h1
    obtain ⟨-, h_exists_13, aux_conclusion⟩ :=
      (h_jacobian_comp ℚ 𝒢 a X _ valuation_compat_expansion).2.1 (Fin m') _ (by simpa using hmn.trans hna) h_valuation_subring_closure
    have h_in_z_a : ∀ i k, (R * Q.map ((↑) : ℤ → 𝒢.K)) i k ∈ 𝒢.z.A := fun i k => (h_valuation_subring_closure i k).1
    have mapped_poly_eq : (R * Q.map ((↑) : ℤ → 𝒢.K)).map 𝒢.z.val =
        R.map 𝒢.z.val * Q.map ((↑) : ℤ → ℚ) := by
      rw [val_preserves_matrix_product_height_bound_roth_theorem 𝒢.z R (Q.map ((↑) : ℤ → 𝒢.K)) hRA (fun l k => intCast_mem _ _)]
      congr 1
      ext l k
      simp [val_preserves_integer_cast]
    have det_bound_divisibility : IsUnit (R * Q.map ((↑) : ℤ → 𝒢.K)).det := by
      refine isUnit_iff_ne_zero.2 fun h0 => ?_
      have h1 := val_determinant 𝒢.z _ h_in_z_a
      rw [h0, val_zero_eq_zero_cost_monotonicity_and_valuation_properties, mapped_poly_eq, hRT, Matrix.mul_assoc, Matrix.det_mul] at h1
      exact mul_ne_zero h_det_ne_zero_3 h_q_bound_2 h1.symm
    have obtain_witness_2_2 : ((R * Q.map ((↑) : ℤ → 𝒢.K))⁻¹ * R).map 𝒢.z.val =
        (B * Q.map ((↑) : ℤ → ℚ))⁻¹ * B := by
      rw [val_preserves_matrix_product_height_bound_roth_theorem _ _ _ (fun i k => (h_exists_13 i k).1) hRA, aux_conclusion, mapped_poly_eq, hRT,
        Matrix.mul_assoc T B, Matrix.mul_inv_rev, Matrix.mul_assoc,
        Matrix.nonsing_inv_mul_cancel_left _ _ (isUnit_iff_ne_zero.2 h_det_ne_zero_3)]
    refine ⟨det_bound_divisibility, fun i l => ⟨?_, congrFun (congrFun obtain_witness_2_2 i) l, fun c hc => ?_⟩⟩
    · rw [Matrix.mul_apply]
      exact Subring.sum_mem _ fun k _ => Subring.mul_mem _ (h_exists_13 i k).1 (hRA k l)
    · have homogeneous_component_mul_of_homogeneous : card (Fin m') + c.natAbs ≤ 2 ^ (L + threshold_power a 3 + threshold_power a 1 + threshold_power a 2) := by
        have h1 : card ν + 1 ≤ 2 ^ card ν := Nat.lt_two_pow_self
        have h2 : 2 ^ card ν ≤ 2 ^ (L + threshold_power a 3 + threshold_power a 1 + threshold_power a 2) :=
          Nat.pow_le_pow_right two_pos (by omega)
        simp only [Fintype.card_fin]
        omega
      have h1 := germ_bilinear_plus_constant field_ext_intro 𝒢 (fun k => (R * Q.map ((↑) : ℤ → 𝒢.K))⁻¹ i k)
        (fun k => R k l) c hs (by omega) hX
        (by simp only [Fintype.card_fin]; linarith [house_pow_le_pow_house.1, house_pow_le_pow_house.2]) (fun k => h_exists_13 i k)
        (fun k => germ_monotone_in_L field_ext_intro 𝒢 (by omega) (by omega) (h_valuation_subring_2 k l)) homogeneous_component_mul_of_homogeneous
      rw [Matrix.mul_apply]
      exact germ_monotone_in_L field_ext_intro 𝒢 (by omega) (by omega) h1
  let e : 𝒬 × Fin m' × ν → ℚ := fun t => ((B * t.1.1.map ((↑) : ℤ → ℚ))⁻¹ * B) t.2.1 t.2.2
  let c : 𝒬 × Fin m' × ν → ℤ := fun t => if e t = 0 then 1 else 0
  let g : 𝒬 × Fin m' × ν → 𝒢.K :=
    fun t => ((R * t.1.1.map ((↑) : ℤ → 𝒢.K))⁻¹ * R) t.2.1 t.2.2 + c t
  have z_val_g_eq_ite : ∀ t, 𝒢.z.val (g t) = if e t = 0 then 1 else e t := by
    intro t
    obtain ⟨-, h_p_divides⟩ := key t.1.1 t.1.2
    rw [val_add_integer_shift _ (h_p_divides _ _).1, (h_p_divides _ _).2.1]
    change e t + ((c t : ℤ) : ℚ) = _
    by_cases he : e t = 0 <;> simp [c, he]
  have hc1 : ∀ t, (c t).natAbs ≤ 1 := fun t => by
    simp only [c]
    split_ifs <;> simp
  have h_det_formula : 0 ≤ matrix_log_height B := logHeight_nonneg _
  refine ⟨card (𝒬 × Fin m' × ν), g ∘ (Fintype.equivFin _).symm, ⟨?_, fun k => ⟨?_, ?_⟩⟩,
    fun k => ?_, fun w => ?_⟩
  · simp only [Fintype.card_fin, Fintype.card_prod, Fintype.card_coe]
    have h1 : 𝒬.card * (m' * card ν) ≤ (2 * card ν ^ 2 + 2) * (card ν * card ν) :=
      Nat.mul_le_mul h_q_exists_11 (Nat.mul_le_mul_right _ hmn)
    nlinarith [house_pow_le_pow_house.1, house_pow_le_pow_house.2]
  · set t := (Fintype.equivFin (𝒬 × Fin m' × ν)).symm k
    exact ((key t.1.1 t.1.2).2 t.2.1 t.2.2).2.2 (c t) (hc1 t)
  · rw [Function.comp_apply, z_val_g_eq_ite]
    split_ifs with he
    · exact one_ne_zero
    · exact he
  · rw [Function.comp_apply, z_val_g_eq_ite]
    split_ifs with he
    · rw [logHeight₁_one]
      have h5 : (0 : ℝ) ≤ 5 * (card ν : ℝ) ^ 3 := by positivity
      linarith [h_det_formula.trans h_m_bound]
    · set t := (Fintype.equivFin (𝒬 × Fin m' × ν)).symm k
      exact ((valuation_matrix t.1.1 t.1.2).2.2 t.2.1 t.2.2).trans (by linarith)
  · obtain ⟨Q, hQ, h_lies_over, h_q_exists_8⟩ := hw w
    obtain ⟨det_bound_divisibility, h_p_divides⟩ := key Q hQ
    refine ⟨m', (R * Q.map ((↑) : ℤ → 𝒢.K))⁻¹ * R, Q, hmn, fun x hx => ?_, fun i => ?_,
      fun i l => ?_, h_q_exists_8⟩
    · rw [← h_length_bound_3, Submodule.mem_span_range_iff_exists_fun] at hx
      obtain ⟨d, rfl⟩ := hx
      have hd : (∑ i, d i • (fold_derivations v (ℓ i) ∘ Ψ)) = d ᵥ* R := by
        ext l
        simp [Matrix.vecMul, dotProduct, Finset.sum_apply, r_def]
      rw [hd, Matrix.vecMul_vecMul, Matrix.vecMul_vecMul, ← Matrix.mul_assoc R,
        Matrix.mul_nonsing_inv_cancel_left _ _ det_bound_divisibility]
    · rw [← h_bound_19, Submodule.mem_span_range_iff_exists_fun]
      refine ⟨fun k => (B * Q.map ((↑) : ℤ → ℚ))⁻¹ i k, ?_⟩
      ext l
      rw [Function.comp_apply, (h_p_divides i l).2.1]
      simp [Matrix.mul_apply, Finset.sum_apply, Matrix.row]
    · refine ⟨Fintype.equivFin _ (⟨Q, hQ⟩, i, l), c (⟨Q, hQ⟩, i, l), by simp [g], ?_⟩
      rw [Function.comp_apply, Equiv.symm_apply_apply, z_val_g_eq_ite]
      split_ifs with he
      · cases w <;> simp [weighted_norm_adelic_transcendence_setup]
      · exact h_lies_over i l

end bounded_height_framework_2.V.height_bound_roth_theorem
