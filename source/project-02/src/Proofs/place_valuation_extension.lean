import Proofs.index_set_valuation_bounds

namespace bounded_height_framework.reduced_basis_valuation.derivation_extension_lattice_reduction.valuation_bounds_and_index_set

open bounded_height_framework.reduced_basis_valuation bounded_height_framework.reduced_basis_valuation.derivation_extension_lattice_reduction Polynomial Module

section valuation_transfer_main

variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k]

theorem non_pinf_valuation_nonneg (h : conjecture_bundle_reduced_basis_valuation) (Q Pinf : valuation_subring_data_reduced_basis_valuation k (RatFunc k))
    (huniq : ∀ Q : valuation_subring_data_reduced_basis_valuation k (RatFunc k), Q.to_fin_conversion RatFunc.X = -1 → Q = Pinf) (hQ : Q ≠ Pinf) :
    0 ≤ Q.to_fin_conversion RatFunc.X := by
  have : alg_closed_char_zero_with_transcendental_ext k (RatFunc k) := (h.rational_genus_zero k).1
  rcases (h.rational_place k).1 Q with ⟨c, hc⟩ | hX
  · have independent_on_Z : Q.upper_tail_sup 0 (RatFunc.X - algebraMap k (RatFunc k) c + algebraMap k (RatFunc k) c) :=
      h.multiplicative_to_additive_valuation k _ Q 0 _ _ (Or.inr (by rw [hc]; omega)) (Q.zero_algebraMap h.trivial_on_base c)
    rw [sub_add_cancel] at independent_on_Z
    exact (Q.iff_le_valuation RatFunc.X_ne_zero).mp independent_on_Z
  · exact absurd (huniq Q hX) hQ

variable {F : Type} [Field F] [Algebra k F] [Algebra (RatFunc k) F]
  [IsScalarTower k (RatFunc k) F] [FiniteDimensional (RatFunc k) F] [alg_closed_char_zero_with_transcendental_ext k F]
  {a b : ℕ} {c : ℕ × ℕ → k}

theorem exists_valuation_strict_on_ideal (h : conjecture_bundle_reduced_basis_valuation) (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    (hc : c (b, 0) ≠ 0) (hle : finrank (RatFunc k) F ≤ a) {y : F}
    (heq : y ^ a + ∑ p ∈ restrict_2 a b,
      algebraMap k F (c p) * algebraMap (RatFunc k) F RatFunc.X ^ p.1 * y ^ p.2 = 0) :
    ∃ P : valuation_subring_data_reduced_basis_valuation k F, P.to_fin_conversion (algebraMap (RatFunc k) F RatFunc.X) = -a ∧ P.to_fin_conversion y = -b ∧
      ∀ Q : valuation_subring_data_reduced_basis_valuation k F, Q ≠ P →
        Q.upper_tail_sup 0 (algebraMap (RatFunc k) F RatFunc.X) ∧ Q.upper_tail_sup 0 y := by
  classical
  have : alg_closed_char_zero_with_transcendental_ext k (RatFunc k) := (h.rational_genus_zero k).1
  set x := algebraMap (RatFunc k) F RatFunc.X with h_x_def
  have hx : x ≠ 0 := (_root_.map_ne_zero _).mpr RatFunc.X_ne_zero
  obtain ⟨Pinf, p_inf_exists, huniq⟩ := (h.rational_place k).2.2
  obtain ⟨S, hS, hsum⟩ := h.place_split_sum_eq_deg k (RatFunc k) F Pinf
  have add_order_eq_n : ∀ Q : valuation_subring_data_reduced_basis_valuation k F,
      Q.to_fin_conversion x = (Q.restricted_degree (RatFunc k) : ℤ) * (Q.restrict_2 (RatFunc k)).to_fin_conversion RatFunc.X :=
    fun Q => h.valuation_compat_ext k _ F Q _ RatFunc.X_ne_zero
  have hpos : 0 < finrank (RatFunc k) F := Module.finrank_pos
  obtain ⟨P, h_weighted_homog_sum, h_diff_det_hyp⟩ : ∃ P ∈ S, 0 < P.restricted_degree (RatFunc k) := by
    by_contra hno
    have : ∑ Q ∈ S, Q.restricted_degree (RatFunc k) = 0 :=
      Finset.sum_eq_zero fun Q hQ => Nat.eq_zero_of_not_pos fun hp => hno ⟨Q, hQ, hp⟩
    omega
  set e := P.restricted_degree (RatFunc k) with e_def
  have hPx : P.to_fin_conversion x = -(e : ℤ) := by
    rw [add_order_eq_n, (hS P).2 h_weighted_homog_sum, p_inf_exists]
    ring
  have hrel := valuation_balance_coprime h ha hb hab hc hx heq P (by omega)
  rw [hPx] at hrel
  have hdvd : a ∣ e := by
    have : (a : ℤ) ∣ ((b * e : ℕ) : ℤ) := ⟨-P.to_fin_conversion y, by push_cast; linarith⟩
    exact hab.dvd_of_dvd_mul_left (Int.natCast_dvd_natCast.mp this)
  have e_le_finrank : e ≤ finrank (RatFunc k) F :=
    hsum ▸ Finset.single_le_sum (f := fun Q : valuation_subring_data_reduced_basis_valuation k F => Q.restricted_degree (RatFunc k))
      (fun _ _ => Nat.zero_le _) h_weighted_homog_sum
  have he : e = a := le_antisymm (e_le_finrank.trans hle) (Nat.le_of_dvd h_diff_det_hyp hdvd)
  refine ⟨P, by rw [hPx, he], ?_, fun Q hQ => ?_⟩
  · rw [he] at hrel
    have ha' : (0 : ℤ) < a := by exact_mod_cast ha
    nlinarith
  · have hxQ : 0 ≤ Q.to_fin_conversion x := by
      rw [add_order_eq_n]
      by_cases h_b_ne_zero_2 : Q.restrict_2 (RatFunc k) = Pinf
      · have h_q_lt_two_pow := (hS Q).1 h_b_ne_zero_2
        have h_lift_preserves_pair : e + Q.restricted_degree (RatFunc k) ≤ finrank (RatFunc k) F := by
          rw [← hsum, e_def, ← Finset.sum_pair (Ne.symm hQ)]
          refine Finset.sum_le_sum_of_subset fun R hR => ?_
          rcases Finset.mem_insert.mp hR with rfl | hR
          · exact h_weighted_homog_sum
          · rw [Finset.mem_singleton.mp hR]
            exact h_q_lt_two_pow
        have : Q.restricted_degree (RatFunc k) = 0 := by omega
        simp [this]
      · exact mul_nonneg (by positivity) (non_pinf_valuation_nonneg h _ Pinf huniq h_b_ne_zero_2)
    exact ⟨Or.inr hxQ, valuation_nonneg_implies_y_vanishes h hx heq Q hxQ⟩

end valuation_transfer_main

section Generators

variable {k : Type} [Field k] {L : Type} [Field L] [Algebra (RatFunc k) L] [Algebra k L]
  [IsScalarTower k (RatFunc k) L]

theorem adjoin_theta_is_top (y : L) :
    IntermediateField.adjoin k {algebraMap (RatFunc k) (IntermediateField.adjoin (RatFunc k) {y})
      RatFunc.X, IntermediateField.AdjoinSimple.gen (RatFunc k) y} = ⊤ := by
  set F := IntermediateField.adjoin (RatFunc k) {y}
  set x := algebraMap (RatFunc k) F RatFunc.X
  set A := IntermediateField.adjoin k {x, IntermediateField.AdjoinSimple.gen (RatFunc k) y}
  have hxA : Algebra.adjoin k {x} ≤ A.toSubalgebra :=
    Algebra.adjoin_le (Set.singleton_subset_iff.mpr (IntermediateField.subset_adjoin k _ (by simp)))
  have coefficients_realizable_as_mvpolynomials : ∀ q : k[X], algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) q) ∈ A := by
    intro q
    let φ : k[X] →ₐ[k] F :=
      (IsScalarTower.toAlgHom k (RatFunc k) F).comp (IsScalarTower.toAlgHom k k[X] (RatFunc k))
    have hφ : algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) q) = aeval x q := by
      calc algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) q) = φ (aeval X q) := by
            rw [aeval_X_left_apply]
            rfl
        _ = aeval (φ X) q := (aeval_algHom_apply φ X q).symm
        _ = aeval x q := by simp [φ, x, RatFunc.algebraMap_X]
    rw [hφ]
    exact hxA (aeval_mem_adjoin_singleton k x)
  have hK : ∀ f : RatFunc k, algebraMap (RatFunc k) F f ∈ A := by
    intro f
    rw [← RatFunc.num_div_denom f, map_div₀]
    exact A.div_mem (coefficients_realizable_as_mvpolynomials _) (coefficients_realizable_as_mvpolynomials _)
  rw [eq_top_iff]
  rintro ⟨z, hz⟩ -
  induction hz using IntermediateField.adjoin_induction with
  | mem w hw =>
    rw [Set.mem_singleton_iff] at hw
    subst hw
    exact IntermediateField.subset_adjoin k _ (Or.inr rfl)
  | algebraMap f => exact hK f
  | add w₁ w₂ _ _ h₁ h₂ => exact A.add_mem h₁ h₂
  | inv w _ h₁ => exact A.inv_mem h₁
  | mul w₁ w₂ _ _ h₁ h₂ => exact A.mul_mem h₁ h₂

end Generators

end bounded_height_framework.reduced_basis_valuation.derivation_extension_lattice_reduction.valuation_bounds_and_index_set

namespace bounded_height_framework.reduced_basis_valuation.derivation_extension_lattice_reduction

open bounded_height_framework.reduced_basis_valuation valuation_bounds_and_index_set Polynomial Module

theorem lattice_reduction_polynomial_extension : prop_scheme_implies_diophantine_approximation_main_8_3 := by
  intro h k _ _ _ a b c ha hb hab hc
  have : alg_closed_char_zero_with_transcendental_ext k (RatFunc k) := (h.rational_genus_zero k).1
  set p : (RatFunc k)[X] := X ^ a + ∑ q ∈ restrict_2 a b,
    C (algebraMap k (RatFunc k) (c q) * RatFunc.X ^ q.1) * X ^ q.2 with hp
  have total_coeff_degree : (∑ q ∈ restrict_2 a b,
      C (algebraMap k (RatFunc k) (c q) * RatFunc.X ^ q.1) * (X : (RatFunc k)[X]) ^ q.2).degree
        < (a : WithBot ℕ) := by
    refine lt_of_le_of_lt (degree_sum_le _ _) ?_
    rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
    intro q hq
    exact lt_of_le_of_lt (degree_C_mul_X_pow_le _ _)
      (by exact_mod_cast (mem_index_set_iff.mp hq).1.2)
  have hpdeg : p.degree = a := by
    rw [hp, degree_add_eq_left_of_degree_lt (by rwa [degree_X_pow]), degree_X_pow]
  have hp0 : p ≠ 0 := by
    intro h0
    rw [h0, degree_zero] at hpdeg
    exact WithBot.bot_ne_coe hpdeg
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_aeval_eq_zero (AlgebraicClosure (RatFunc k)) p
    (by rw [hpdeg]; exact_mod_cast (by omega : a ≠ 0))
  have hint : IsIntegral (RatFunc k) y := Algebra.IsIntegral.isIntegral y
  have : FiniteDimensional (RatFunc k) (IntermediateField.adjoin (RatFunc k) {y}) :=
    IntermediateField.adjoin.finiteDimensional hint
  have : alg_closed_char_zero_with_transcendental_ext k (IntermediateField.adjoin (RatFunc k) {y}) :=
    h.scalar_tower_preserves_2 k (RatFunc k) _
  set y' := IntermediateField.AdjoinSimple.gen (RatFunc k) y
  have hpy : aeval y' p = 0 := by
    apply (algebraMap (IntermediateField.adjoin (RatFunc k) {y})
      (AlgebraicClosure (RatFunc k))).injective
    rw [← aeval_algebraMap_apply, IntermediateField.AdjoinSimple.algebraMap_gen, hy, map_zero]
  have heq : y' ^ a + ∑ q ∈ restrict_2 a b, algebraMap k _ (c q) *
      algebraMap (RatFunc k) _ RatFunc.X ^ q.1 * y' ^ q.2 = 0 := by
    rw [← hpy, hp]
    simp [map_sum, IsScalarTower.algebraMap_apply k (RatFunc k)
      (IntermediateField.adjoin (RatFunc k) {y})]
  have hle : finrank (RatFunc k) (IntermediateField.adjoin (RatFunc k) {y}) ≤ a := by
    rw [IntermediateField.adjoin.finrank hint]
    exact natDegree_le_of_degree_le ((minpoly.degree_le_of_ne_zero _ y hp0 hy).trans hpdeg.le)
  obtain ⟨P, hPx, h_deriv_approx, hreg⟩ := exists_valuation_strict_on_ideal h (by omega) (by omega) hab hc hle heq
  exact ⟨_, inferInstance, inferInstance, inferInstance, _, y', P,
    ⟨by rw [aeval_expansion_formula_valuation_bounds_and_index_set]; exact heq, adjoin_theta_is_top y, ⟨hPx, h_deriv_approx⟩, hreg⟩⟩

end bounded_height_framework.reduced_basis_valuation.derivation_extension_lattice_reduction
