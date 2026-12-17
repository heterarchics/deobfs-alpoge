module
public import Proofs.valuation_structure_heights
public import Proofs.homogeneous_eval_substitution
public import Proofs.coefficient_valuation_set
public import Proofs.graded_ring_homomorphism
public import Proofs.taylor_resultant_dehomog
public import Proofs.resultant_span_decomposition

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.heights_valuations_kahler

namespace resultant_valuation_bounds

open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding det_and_poly_imp_submodule

private theorem eval_var_monomial_decomposition {L J : Type} [Field L] [DecidableEq J] (j₀ : J) (γ : J →₀ ℕ)
    (a : L) :
    aeval_shifted_eval j₀ (monomial γ a) =
      Polynomial.C (monomial (γ.erase j₀) a) * (Polynomial.X + Polynomial.C (X j₀)) ^ γ j₀ := by
  have hγ : γ = γ.erase j₀ + Finsupp.single j₀ (γ j₀) := by
    ext j
    by_cases hj : j = j₀
    · simp [hj]
    · simp [hj, Finsupp.erase_ne]
  have h_prod_bound_2 : aeval_shifted_eval j₀ (monomial (γ.erase j₀) a) = Polynomial.C (monomial (γ.erase j₀) a) := by
    rw [aeval_shifted_eval, aeval_monomial, monomial_eq, map_mul, Finsupp.prod, Finsupp.prod, map_prod]
    congr 1
    refine Finset.prod_congr rfl fun j hj => ?_
    have hj' : j ≠ j₀ := by
      rintro rfl
      exact Finsupp.mem_support_iff.mp hj Finsupp.erase_same
    rw [ite_eq_right hj', add_zero, map_pow]
  have hsplit : monomial γ a = monomial (γ.erase j₀) a * X j₀ ^ γ j₀ := by
    rw [X_pow_eq_monomial, monomial_mul_monomial, mul_one, ← hγ]
  have hX : aeval_shifted_eval j₀ (X j₀ : MvPolynomial J L) = Polynomial.X + Polynomial.C (X j₀) := by
    rw [aeval_shifted_eval, aeval_X, ite_eq_left rfl, add_comm]
  rw [hsplit, map_mul, map_pow, h_prod_bound_2, hX]

private theorem eval_var_coeff_formula {L J : Type} [Field L] [DecidableEq J] (j₀ : J)
    (F : MvPolynomial J L)
    (i : ℕ) (β : J →₀ ℕ) :
    ((aeval_shifted_eval j₀ F).coeff i).coeff β = ((β j₀ + i).choose i : L) * F.coeff
        (β + Finsupp.single j₀ i) := by
  conv_lhs => rw [F.as_sum, map_sum, Polynomial.finsetSum_coeff, coeff_sum]
  conv_rhs => rw [F.as_sum, coeff_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun γ _ => ?_
  rw [eval_var_monomial_decomposition, Polynomial.coeff_C_mul, Polynomial.coeff_X_add_C_pow, X_pow_eq_monomial,
    ← map_natCast (C : L →+* MvPolynomial J L), mul_comm
        (monomial _ (1 : L)), C_mul_monomial, mul_one,
    monomial_mul_monomial, coeff_monomial, coeff_monomial]
  by_cases hik : i ≤ γ j₀
  · have key : γ.erase j₀ + Finsupp.single j₀ (γ j₀ - i) = β ↔ γ = β + Finsupp.single j₀ i := by
      constructor
      · rintro rfl
        ext j
        by_cases hj : j = j₀
        · simp only [hj, Finsupp.add_apply, Finsupp.erase_same, Finsupp.single_eq_same]
          omega
        · simp [hj, Finsupp.erase_ne]
      · rintro rfl
        ext j
        by_cases hj : j = j₀
        · simp [hj]
        · simp [hj, Finsupp.erase_ne]
    by_cases h : γ = β + Finsupp.single j₀ i
    · rw [ite_eq_left (key.mpr h), ite_eq_left h]
      have hβ : β j₀ + i = γ j₀ := by rw [h]; simp
      rw [hβ, mul_comm]
    · rw [ite_eq_right (mt key.mp h), ite_eq_right h, mul_zero]
  · have hch : (γ j₀).choose i = 0 := Nat.choose_eq_zero_of_lt (by omega)
    have h : γ ≠ β + Finsupp.single j₀ i := by
      intro h
      have := congrArg (fun f : J →₀ ℕ => f j₀) h
      simp at this
      omega
    rw [hch, ite_eq_right h]
    simp

private theorem multivariate_polynomial_support_card_bound {L J : Type} [Field L] [Fintype J] {n : ℕ} {F : MvPolynomial J L}
    (hF : F.IsHomogeneous n) : F.support.card ≤ (n + 1) ^ Fintype.card J := by
  classical
  have hle : ∀ β ∈ F.support, ∀ j, β j ≤ n := by
    intro β hβ j
    have total_coeff_degree : Finsupp.degree β = n := by
      by_contra h
      exact (mem_support_iff.mp hβ) (hF.coeff_eq_zero h)
    exact total_coeff_degree ▸ Finsupp.le_degree j β
  calc F.support.card ≤ (Finset.univ : Finset (J → Fin (n + 1))).card := by
        refine Finset.card_le_card_of_injOn
            (fun β j => (⟨min (β j) n, Nat.lt_succ_of_le (min_le_right _ _)⟩ : Fin (n + 1))) (by
          intro β _
          exact Finset.mem_coe.mpr (Finset.mem_univ _)) ?_
        intro β hβ γ hγ h
        ext j
        have := congrFun h j
        simp only [Fin.mk.injEq] at this
        rwa [min_eq_left (hle β hβ j), min_eq_left (hle γ hγ j)] at this
    _ = (n + 1) ^ Fintype.card J := by simp

private theorem eval_var_coeff_support_bound {L J : Type} [Field L] [DecidableEq J] (j₀ : J)
    (F : MvPolynomial J L) (i : ℕ) : ((aeval_shifted_eval j₀ F).coeff i).support.card ≤ F.support.card := by
  refine Finset.card_le_card_of_injOn (fun β => β + Finsupp.single j₀ i) ?_ ?_
  · intro β hβ
    simp only [Finset.mem_coe, mem_support_iff] at hβ ⊢
    rw [eval_var_coeff_formula] at hβ
    exact right_ne_zero_of_mul hβ
  · intro β _ γ _ h
    exact add_right_cancel h

private theorem eval_var_valuation_preservation (hsum : valuation_sum_and_det_property) {L M J : Type} [Field L] [CharZero L]
    [DecidableEq J]
    {K : ℕ} (S : subadditive_monotone_functional L M K) (wt : J → M → ℤ) (j₀ : J) {n : ℕ} {F : MvPolynomial J L}
    (hF : F.IsHomogeneous n) {α : M → ℤ} {ρ : ℝ} {l : ℕ}
    (hFc : ∀ β : J →₀ ℕ, F.coeff β ∈ S.V (α + β.sum fun j k => k • wt j) ρ l) (i : ℕ) (β : J →₀ ℕ) :
    ((aeval_shifted_eval j₀ F).coeff i).coeff β ∈ S.V (α + i • wt j₀ + β.sum fun j k => k • wt j) ρ
    (l + n) := by
  rw [eval_var_coeff_formula]
  by_cases h0 : F.coeff (β + Finsupp.single j₀ i) = 0
  · rw [h0, mul_zero]
    exact S.zero_mem _ _ _
  have total_coeff_degree : Finsupp.degree (β + Finsupp.single j₀ i) = n := by
    by_contra h
    exact h0 (hF.coeff_eq_zero h)
  have hle : β j₀ + i ≤ n := by
    have := Finsupp.le_degree j₀ (β + Finsupp.single j₀ i)
    simpa [total_coeff_degree] using this
  have hch : (((β j₀ + i).choose i : ℤ) : L) ∈ S.V 0 0 n :=
    (hsum L M K S).2.1 _ n (by
      simpa using (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right two_pos hle))
  have hmul := S.mul_mem _ _ _ _ _ _ _ _ hch (hFc (β + Finsupp.single j₀ i))
  have hw : (0 : M → ℤ) + (α + (β + Finsupp.single j₀ i).sum fun j k => k • wt j) =
      α + i • wt j₀ + β.sum fun j k => k • wt j := by
    rw [Finsupp.sum_add_index' (h := fun j k => k • wt j) (fun _ => zero_smul ℕ _)
      (fun _ _ _ => add_smul _ _ _), Finsupp.sum_single_index (h := fun j k => k • wt j)
          (zero_smul ℕ _)]
    abel
  rw [Int.cast_natCast, hw, zero_add, add_comm n l] at hmul
  exact hmul

private theorem linear_combination_valuation_bound_resultant_valuation_bounds (hsum : valuation_sum_and_det_property) {L M J : Type} [Field L] [CharZero L] {K : ℕ}
    (S : subadditive_monotone_functional L M K) (wt : J → M → ℤ) {l : ℕ} (P : Fin l → MvPolynomial J L) (c : Fin l → ℕ)
    (α : M → ℤ)
    (ρ : ℝ) (lam unit_ball_embedding global_lift_condition : ℕ) (hc : ∀ i, c i ≤ 2 ^ unit_ball_embedding) (hl : l ≤ 2 ^ global_lift_condition)
    (hP : ∀ i (β : J →₀ ℕ), (P i).coeff β ∈ S.V (α + β.sum fun j k => k • wt j) ρ lam)
    (β : J →₀ ℕ) :
    (∑ i, (c i : L) • P i).coeff β ∈ S.V (α + β.sum fun j k => k • wt j) ρ (lam + unit_ball_embedding + global_lift_condition) := by
  obtain ⟨hs, hz, -⟩ := hsum L M K S
  rw [coeff_sum]
  refine hs (Fin l) Finset.univ (fun i => ((c i : L) • P i).coeff β) _ ρ (lam + unit_ball_embedding) global_lift_condition
      (by simpa using hl)
    fun i _ => ?_
  have h1 : ((c i : ℤ) : L) ∈ S.V 0 0 unit_ball_embedding := hz (c i) unit_ball_embedding (by simpa using hc i)
  have h2 := S.mul_mem _ _ _ _ _ _ _ _ h1 (hP i β)
  rw [Int.cast_natCast, zero_add, zero_add, add_comm unit_ball_embedding lam] at h2
  simpa [coeff_smul, smul_eq_mul] using h2

private theorem resultant_in_valuation_set (hsum : valuation_sum_and_det_property) {R M : Type} [CommRing R] [Algebra ℚ R] {K : ℕ}
    (S' : subadditive_monotone_functional R M K) (w : M → ℤ) {f g : Polynomial R} (n : ℕ) {α : M → ℤ} {ρ : ℝ} {l : ℕ}
    (hf : ∀ i : ℕ, f.coeff i ∈ S'.V (α + i • w) ρ l)
        (hg : ∀ i : ℕ, g.coeff i ∈ S'.V (α + i • w) ρ l) :
    Polynomial.resultant f g n n ∈ S'.V ((2 * n) • α + n ^ 2 • w) (2 * n * ρ)
        ((n + n) * (l + (n + n))) := by
  have h := (hsum R M K S').2.2 (Fin (n + n)) (Polynomial.sylvester f g n n)
    (fun i => (i : ℕ) • w)
    (fun j => α - (Fin.addCases (motive := fun _ => ℕ) (fun j₁ : Fin n => (j₁ : ℕ))
      (fun j₁ : Fin n => (j₁ : ℕ)) j) • w)
    (fun _ => 0) (fun _ => ρ) l ?_
  · rw [Fintype.card_fin] at h
    rw [Polynomial.resultant]
    convert h using 2
    · funext m
      simp only [Finset.sum_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply]
      simp only [nsmul_eq_mul]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, det_and_poly_imp_submodule.fin_sum_split_identity,
        Fin.sum_univ_add]
      simp only [Fin.addCases_left, Fin.addCases_right]
      push_cast
      simp only [nsmul_eq_mul]
      push_cast
      ring
    · simp only [zero_add, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      ring
  · intro i j
    induction j using Fin.addCases with
    | left j₁ =>
      simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left, zero_add]
      split_ifs with hi
      · have e : (i : ℕ) • w + (α - (j₁ : ℕ) • w) = α + ((i : ℕ) - j₁) • w := by
          have : (i : ℕ) • w = ((i : ℕ) - j₁) • w + (j₁ : ℕ) • w := by
            rw [← add_smul, Nat.sub_add_cancel hi.1]
          rw [this]
          abel
        rw [e]
        exact hg _
      · exact S'.zero_mem _ _ _
    | right j₁ =>
      simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_right, zero_add]
      split_ifs with hi
      · have e : (i : ℕ) • w + (α - (j₁ : ℕ) • w) = α + ((i : ℕ) - j₁) • w := by
          have : (i : ℕ) • w = ((i : ℕ) - j₁) • w + (j₁ : ℕ) • w := by
            rw [← add_smul, Nat.sub_add_cancel hi.1]
          rw [this]
          abel
        rw [e]
        exact hf _
      · exact S'.zero_mem _ _ _

private theorem mv_resultant_valuation_bound (hsum : valuation_sum_and_det_property) (h_deg : valuation_polynomial_extension_property) {L M J : Type}
    [Field L]
    [CharZero L] [Fintype J] [DecidableEq J] {K : ℕ} (S : subadditive_monotone_functional L M K) (wt : J → M → ℤ) (j₀ : J)
    (n : ℕ)
    {l' : ℕ} (P₁ : MvPolynomial J L) (P : Fin l' → MvPolynomial J L) (c : Fin l' → ℕ) (α : M → ℤ)
    (ρ : ℝ)
    (lam : ℕ) (hc : ∀ i, c i ≤ (n * l') ^ l') (is_homogeneous : P₁.IsHomogeneous n)
        (h_nonvanishing_11 : ∀ i, (P i).IsHomogeneous n)
    (hP₁ : ∀ β : J →₀ ℕ, P₁.coeff β ∈ S.V (α + β.sum fun j k => k • wt j) ρ lam)
    (hP : ∀ i (β : J →₀ ℕ), (P i).coeff β ∈ S.V (α + β.sum fun j k => k • wt j) ρ lam)
    (β : J →₀ ℕ) :
    (Polynomial.resultant (aeval_shifted_eval j₀ P₁) (aeval_shifted_eval j₀ (∑ i, (c i : L) • P i)) n n).coeff β ∈
      S.V ((2 * n) • α + n ^ 2 • wt j₀ + β.sum fun j k => k • wt j) (2 * n * ρ)
        ((n + n) * (lam + (n * l') ^ l' + l' + n + (n + 1) ^ Fintype.card J + (n + n))) := by
  have hQ := linear_combination_valuation_bound_resultant_valuation_bounds hsum S wt P c α ρ lam ((n * l') ^ l') l'
    (fun i => (hc i).trans ((n * l') ^ l').lt_two_pow_self.le) l'.lt_two_pow_self.le hP
  have h_coeff_in_v : ∀ β : J →₀ ℕ, P₁.coeff β ∈ S.V (α + β.sum fun j k => k • wt j) ρ
      (lam + (n * l') ^ l' + l') :=
    fun β => S.mono _ _ _ _ _ le_rfl (by omega) (hP₁ β)
  have log_height_bound_3 : (∑ i, (c i : L) • P i).IsHomogeneous n :=
    IsHomogeneous.sum _ _ _ fun i _ => by
      rw [smul_eq_C_mul]
      exact (h_nonvanishing_11 i).C_mul _
  obtain ⟨S', -, -, opaque_X_property_from_group_data, hout⟩ := h_deg L M K S ((n + 1) ^ Fintype.card J) J wt
  have entry : ∀ F : MvPolynomial J L, F.IsHomogeneous n →
      (∀ β : J →₀ ℕ, F.coeff β ∈ S.V (α + β.sum fun j k => k • wt j) ρ (lam + (n * l') ^ l' + l')) →
        ∀ i : ℕ, (aeval_shifted_eval j₀ F).coeff i ∈ S'.V (α + i • wt j₀) ρ
          (lam + (n * l') ^ l' + l' + n + (n + 1) ^ Fintype.card J) := by
    intro F hF hFc i
    refine opaque_X_property_from_group_data _ _ _ _ (eval_var_valuation_preservation hsum S wt j₀ hF hFc i) ?_
    exact (eval_var_coeff_support_bound j₀ F i).trans ((multivariate_polynomial_support_card_bound hF).trans
      ((n + 1) ^ Fintype.card J).lt_two_pow_self.le)
  exact hout _ _ _ _ (resultant_in_valuation_set hsum S' (wt j₀) n (entry P₁ is_homogeneous h_coeff_in_v) (entry _ log_height_bound_3 hQ)) β

private theorem submodule_span_resultant_generation (L : Type) [Field L] [CharZero L] (g : ℕ) (W : Submodule L (Fin g → L))
    (n : ℕ)
    (hn : 0 < n) (ℋ : Finset (MvPolynomial (Fin g) L)) (v : Fin g → L) (hs : invariant_ideal_zeros_condition W n ℋ)
    (boolean_component_weight : v ∉ W) :
    ∃ (i₁ : Fin ℋ.card) (h_set : Finset (MvPolynomial (Fin g) L)),
      invariant_ideal_zeros_condition (W ⊔ Submodule.span L {v}) (n ^ 2) h_set ∧ h_set.card ≤ n * ℋ.card ∧
        ∀ H' ∈ h_set, ∃ κ : Fin (n * ℋ.card), H' = bounded_height_framework.valuation_transcendence_main.linear_combination_resultants n v
          (ℋ.equivFin.symm i₁ : MvPolynomial (Fin g) L)
              (fun i => (ℋ.equivFin.symm i : MvPolynomial (Fin g) L)) κ := by
  classical
  let partial_sum_of_derivative_norms : Fin ℋ.card → MvPolynomial (Fin g) L := fun i =>
      (ℋ.equivFin.symm i : MvPolynomial (Fin g) L)
  have h_def_2 : ∀ i, partial_sum_of_derivative_norms i ∈ ℋ := fun i => (ℋ.equivFin.symm i).2
  have hsurj : ∀ H ∈ ℋ, ∃ i, partial_sum_of_derivative_norms i = H := fun H hH => ⟨ℋ.equivFin ⟨H, hH⟩, by simp [partial_sum_of_derivative_norms]⟩
  have house_zero_eq_zero_house_function_and_theta_polynomials : ∀ y : Fin g → AlgebraicClosure L,
      (∀ i, MvPolynomial.aeval y (partial_sum_of_derivative_norms i) = 0) ↔ y ∈ bounded_height_framework.valuation_transcendence_main.scalar_extension_submodule_valuation_transcendence_main
          (AlgebraicClosure L) W := by
    intro y
    refine ⟨fun h => hs.zeros y fun H hH => ?_, fun h i => ?_⟩
    · obtain ⟨i, rfl⟩ := hsurj H hH
      exact h i
    · exact aeval_ideal_member_vanishes hn W (partial_sum_of_derivative_norms i) (hs.homogeneous _ (h_def_2 i))
        (hs.invariant _ (h_def_2 i)) h
  obtain ⟨i₁, hv₁⟩ : ∃ i, MvPolynomial.eval v (partial_sum_of_derivative_norms i) ≠ 0 := by
    by_contra hcon
    simp only [ne_eq, not_exists, not_not] at hcon
    refine boolean_component_weight (span_membership_implies_submodule_membership (Ω := AlgebraicClosure L) W v ((house_zero_eq_zero_house_function_and_theta_polynomials _).mp fun i => ?_))
    have e : ∀ P : MvPolynomial (Fin g) L,
        MvPolynomial.aeval (fun a => algebraMap L (AlgebraicClosure L) (v a)) P =
          algebraMap L (AlgebraicClosure L) (MvPolynomial.eval v P) := by
      intro P
      induction P using MvPolynomial.induction_on <;> simp_all
    rw [e, hcon i, map_zero]
  let H₂ : Fin (n * ℋ.card) → MvPolynomial (Fin g) L := fun κ =>
    ∑ j : Fin ℋ.card, (((κ : ℕ) + 1 : ℕ) : L) ^ ((j : ℕ) + 1) • partial_sum_of_derivative_norms j
  have hH₂ : ∀ κ, (H₂ κ).IsHomogeneous n := fun κ =>
    MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ => by
      rw [MvPolynomial.smul_eq_C_mul]
      exact (hs.homogeneous _ (h_def_2 j)).C_mul _
  have group_convolution_form : ∀ κ, bounded_height_framework.valuation_transcendence_main.linear_combination_resultants n v (partial_sum_of_derivative_norms i₁) partial_sum_of_derivative_norms κ =
      bounded_height_framework.valuation_transcendence_main.shifted_resultant n v (partial_sum_of_derivative_norms i₁) (H₂ κ) := fun κ => rfl
  refine ⟨i₁, Finset.univ.image (bounded_height_framework.valuation_transcendence_main.linear_combination_resultants n v (partial_sum_of_derivative_norms i₁) partial_sum_of_derivative_norms), ⟨?_, ?_, ?_⟩,
    Finset.card_image_le.trans (by simp), fun H' h_apply_10 => ?_⟩
  · intro G hG
    obtain ⟨κ, -, rfl⟩ := Finset.mem_image.mp hG
    rw [group_convolution_form, sq]
    exact bounded_height_framework.valuation_transcendence_main.resultant_homogeneous_degree_instance L g n v _ _ (hs.homogeneous _ (h_def_2 i₁)) (hH₂ κ)
  · intro G hG w hw
    obtain ⟨κ, -, rfl⟩ := Finset.mem_image.mp hG
    obtain ⟨w₀, hw₀, z, hz', rfl⟩ := Submodule.mem_sup.mp hw
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz'
    have hinv := bounded_height_framework.valuation_transcendence_main.homogeneous_common_zero_preservation L g n v _ _ (hs.homogeneous _ (h_def_2 i₁)) (hH₂ κ)
    have ti₂ : bounded_height_framework.valuation_transcendence_main.fixed_point_under_shift (H₂ κ) w₀ := by
      unfold bounded_height_framework.valuation_transcendence_main.fixed_point_under_shift
      simp only [H₂, map_sum, map_smul]
      exact Finset.sum_congr rfl fun j _ => by rw [hs.invariant _ (h_def_2 j) w₀ hw₀]
    rw [group_convolution_form]
    exact zero_set_closed_under_addition (hinv.2 w₀ (hs.invariant _ (h_def_2 i₁) w₀ hw₀) ti₂) (hinv.1 c)
  · intro y hy
    exact (bounded_height_framework.valuation_transcendence_main.main_theorem_resultant_zero_set_extension L (AlgebraicClosure L) g n ℋ.card partial_sum_of_derivative_norms W v i₁
      (fun j => hs.homogeneous _ (h_def_2 j)) house_zero_eq_zero_house_function_and_theta_polynomials hv₁ y).mp
      fun κ => hy _ (Finset.mem_image_of_mem _ (Finset.mem_univ κ))
  · obtain ⟨κ, -, rfl⟩ := Finset.mem_image.mp h_apply_10
    exact ⟨κ, rfl⟩

private theorem eval_homomorphism_linearity {L A J : Type} [Field L] [Fintype J] {l : ℕ} (u : J → A → L)
    (a : Fin l → L)
    (F : Fin l → MvPolynomial A L) : edge_point u (∑ i, a i • F i) = ∑ i, a i • edge_point u (F i) := by
  simp only [edge_point, map_sum, map_smul]

private theorem hensel_derivative_val_one_factorization (L A : Type) [Field L] [CharZero L] [Finite A] (W : Submodule L (A → L))
    (n : ℕ)
    (hn : 0 < n) (ℋ : Finset (MvPolynomial A L)) (v : A → L) (hs : invariant_ideal_zeros_condition W n ℋ) (boolean_component_weight : v ∉ W) :
    ∃ h_set : Finset (MvPolynomial A L), invariant_ideal_zeros_condition (W ⊔ Submodule.span L {v}) (n ^ 2) h_set ∧
      ∃ l ≤ ℋ.card, h_set.card ≤ n * l ∧ ∀ H' ∈ h_set, ∃ (H₁ : MvPolynomial A L)
          (partial_sum_of_derivative_norms : Fin l → MvPolynomial A L)
        (c : Fin l → ℕ), H₁ ∈ ℋ ∧ (∀ i, partial_sum_of_derivative_norms i ∈ ℋ) ∧ (∀ i, c i ≤ (n * l) ^ l) ∧
        ∀ (J : Type) [Fintype J] [DecidableEq J] (u : J → A → L) (j₀ : J), u j₀ = v →
          edge_point u H' = Polynomial.resultant (aeval_shifted_eval j₀ (edge_point u H₁))
            (aeval_shifted_eval j₀ (∑ i, (c i : L) • edge_point u (partial_sum_of_derivative_norms i))) n n := by
  classical
  have := Fintype.ofFinite A
  let e := Fintype.equivFin A
  let φ : (A → L) →ₗ[L] (Fin (Fintype.card A) → L) := LinearMap.funLeft L L e.symm
  have h_phi_eq_sum : φ v ∉ W.map φ := by
    rintro ⟨w, hw, hwv⟩
    have h_w_eq_v : w = v := funext fun a => by simpa [φ] using congrFun hwv (e a)
    exact boolean_component_weight (h_w_eq_v ▸ hw)
  obtain ⟨i₁, h_submodule_extension, hsF, card_frame_bound, span_resultant_gen⟩ := submodule_span_resultant_generation L _ (W.map φ) n hn
    (ℋ.image (MvPolynomial.rename e)) (φ v) (submodule_condition_preserved_under_equiv e hs) h_phi_eq_sum
  have hpre : ∀ i : Fin (ℋ.image (MvPolynomial.rename e)).card, ∃ H ∈ ℋ,
      MvPolynomial.rename e H =
          ((ℋ.image (MvPolynomial.rename e)).equivFin.symm i : MvPolynomial _ L) :=
    fun i => Finset.mem_image.mp ((ℋ.image (MvPolynomial.rename e)).equivFin.symm i).2
  choose partial_sum_of_derivative_norms h_def_2 h_partial_sum using hpre
  refine ⟨h_submodule_extension.image (MvPolynomial.rename e.symm), ?_, _, Finset.card_image_le,
    Finset.card_image_le.trans card_frame_bound, fun H' h_apply_10 => ?_⟩
  · have hcomp : (LinearMap.funLeft L L e.symm.symm).comp φ = LinearMap.id :=
      LinearMap.ext fun x => funext fun a => by simp [φ]
    have hW : (W.map φ ⊔ Submodule.span L {φ v}).map (LinearMap.funLeft L L e.symm.symm) =
        W ⊔ Submodule.span L {v} := by
      rw [Submodule.map_sup, ← Submodule.map_comp, hcomp, Submodule.map_id, Submodule.map_span,
        Set.image_singleton, ← LinearMap.comp_apply, hcomp, LinearMap.id_apply]
    rw [← hW]
    exact submodule_condition_preserved_under_equiv e.symm hsF
  obtain ⟨valuation_height_framework, h_option_equiv_eq, rfl⟩ := Finset.mem_image.mp h_apply_10
  obtain ⟨κ, rfl⟩ := span_resultant_gen valuation_height_framework h_option_equiv_eq
  have hκ : (κ : ℕ) + 1 ≤ n * (ℋ.image (MvPolynomial.rename e)).card := κ.isLt
  refine ⟨partial_sum_of_derivative_norms i₁, partial_sum_of_derivative_norms, fun i => ((κ : ℕ) + 1) ^ ((i : ℕ) + 1), h_def_2 i₁, h_def_2, fun i => ?_, ?_⟩
  · exact (Nat.pow_le_pow_left hκ _).trans (Nat.pow_le_pow_right (by omega) i.isLt)
  · intro J _ _ u j₀ hu
    have h_rk_apply : ∀ H : MvPolynomial A L,
        edge_point (fun j => u j ∘ e.symm) (MvPolynomial.rename e H) = edge_point u H := by
      intro H
      rw [eval_commutes_with_rename_shifted_valuation_coefficients]
      congr 1
      funext j a
      simp
    rw [eval_commutes_with_rename_shifted_valuation_coefficients, bounded_height_framework.valuation_transcendence_main.linear_combination_resultants,
      resultant_commutes_with_specialization (fun j => u j ∘ e.symm) (φ v) j₀ (by rw [hu]; rfl), eval_homomorphism_linearity]
    congr 2
    · rw [← h_partial_sum i₁, h_rk_apply]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [← h_partial_sum i, h_rk_apply, Nat.cast_pow]

private theorem iterate_growth_sum_product_power (hB : growth_hierarchy_axioms_algebraic_independence_bounding) {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {i b x y : ℕ}
    (hx : x ≤ G^[i] b)
    (hy : y ≤ G^[i] b) : x + y ≤ G^[i + 1] b ∧ x * y ≤ G^[i + 1] b ∧ x ^ y ≤ G^[i + 1] b := by
  obtain ⟨-, -, -, -, h, -⟩ := hB G hG
  obtain ⟨h1, h2, h3, -⟩ := h i b x y hx hy
  exact ⟨h1, h2, h3⟩

private theorem condition_monotone_in_beta (hB : growth_hierarchy_axioms_algebraic_independence_bounding) {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {i j b x : ℕ}
    (hx : x ≤ G^[i] b)
    (hij : i ≤ j) : x ≤ G^[j] b := by
  obtain ⟨-, -, -, h, -⟩ := hB G hG
  exact hx.trans (h i j b b hij le_rfl)

private theorem iterate_99_absorption (hB : growth_hierarchy_axioms_algebraic_independence_bounding) {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {x N l lam c : ℕ} (hN : N ≤ x)
    (hl : l ≤ x) (is_homogeneous_3 : lam ≤ x) (hc : c ≤ x) :
    N ^ 2 ≤ G^[99] x ∧ N * l ≤ G^[99] x ∧
      (N + N) * (lam + (N * l) ^ l + l + N + (N + 1) ^ c + (N + N)) ≤ G^[99] x := by
  have z : ∀ y, y ≤ x → y ≤ G^[0] x := fun y hy => by simpa using hy
  have up : ∀ {i j y}, y ≤ G^[i] x → i ≤ j → y ≤ G^[j] x := fun hy hij => condition_monotone_in_beta hB hG hy hij
  have one : 1 ≤ G^[1] x := by
    obtain ⟨h, -⟩ := hB G hG
    have := h x
    simp only [Function.iterate_one]
    omega
  have hN1 : N ≤ G^[1] x := up (z N hN) (by norm_num)
  have l_ne_one : l ≤ G^[1] x := up (z l hl) (by norm_num)
  have log_abs_ideal_bound : N * l ≤ G^[1] x := (iterate_growth_sum_product_power hB hG (z N hN) (z l hl)).2.1
  have hNN : N + N ≤ G^[1] x := (iterate_growth_sum_product_power hB hG (z N hN) (z N hN)).1
  have house_pow_le_pow_house : (N * l) ^ l ≤ G^[2] x := (iterate_growth_sum_product_power hB hG log_abs_ideal_bound l_ne_one).2.2
  have n_ge_one : N + 1 ≤ G^[2] x := (iterate_growth_sum_product_power hB hG hN1 one).1
  have hpc : (N + 1) ^ c ≤ G^[3] x := (iterate_growth_sum_product_power hB hG n_ge_one (up (z c hc) (by norm_num))).2.2
  have s1 : lam + (N * l) ^ l ≤ G^[3] x := (iterate_growth_sum_product_power hB hG (up (z lam is_homogeneous_3) (by norm_num)) house_pow_le_pow_house).1
  have s2 : lam + (N * l) ^ l + l ≤ G^[4] x := (iterate_growth_sum_product_power hB hG s1 (up (z l hl) (by norm_num))).1
  have main_theorem_chain_2_main_implication_chains : lam + (N * l) ^ l + l + N ≤ G^[5] x :=
      (iterate_growth_sum_product_power hB hG s2 (up (z N hN) (by norm_num))).1
  have main_theorem_chain_3_main_implication_chains : lam + (N * l) ^ l + l + N + (N + 1) ^ c ≤ G^[6] x :=
    (iterate_growth_sum_product_power hB hG main_theorem_chain_2_main_implication_chains (up hpc (by norm_num))).1
  have hypotheses_implication_chain : lam + (N * l) ^ l + l + N + (N + 1) ^ c + (N + N) ≤ G^[7] x :=
    (iterate_growth_sum_product_power hB hG (up main_theorem_chain_3_main_implication_chains (by norm_num)) (up hNN (by norm_num))).1
  have e6_weight_finset := (iterate_growth_sum_product_power hB hG (up hNN (by norm_num)) hypotheses_implication_chain).2.1
  refine ⟨up ?_ (by norm_num : 1 ≤ 99), up log_abs_ideal_bound (by norm_num), up e6_weight_finset (by norm_num)⟩
  rw [sq]
  exact (iterate_growth_sum_product_power hB hG (z N hN) (z N hN)).2.1

private theorem system_extension_with_prescribed_values (hB : growth_hierarchy_axioms_algebraic_independence_bounding) (hsum : valuation_sum_and_det_property) (h_deg : valuation_polynomial_extension_property)
    {G : ℕ → ℕ}
    (hG : good_function_structure_probabilistic_independence_bounds G) {L A : Type} [Field L] [CharZero L] [Fintype A] (n g : ℕ) (hn : 0 < n)
    (ℋ : Finset (MvPolynomial A L)) (v : Module.Basis A L (A → L)) (h₀ : invariant_ideal_zeros_condition ⊥ n ℋ)
    (hng : n ≤ g)
    (card_le_g_2 : ℋ.card ≤ g) (s : Finset A) :
    ∃ (N : ℕ) (h_set : Finset (MvPolynomial A L)) (e : A → ℕ), 0 < N ∧
      invariant_ideal_zeros_condition (Submodule.span L (v '' ↑s)) N h_set ∧ (∀ b, e b + N ≤ 2 ^ s.card * N) ∧
      N ≤ G^[99 * s.card] g ∧ h_set.card ≤ G^[99 * s.card] g ∧
      ∀ (M J : Type) [Fintype J] (K : ℕ) (S : subadditive_monotone_functional L M K) (wt : J → M → ℤ) (u : J → A → L)
          (j : A → J)
        (η : ℝ), Fintype.card J ≤ g → (∀ b, u (j b) = v b) →
        (∀ H ∈ ℋ, ∀ β : J →₀ ℕ, (edge_point u H).coeff β ∈ S.V (β.sum fun i k => k • wt i) (η * n) g) →
          ∀ H ∈ h_set, ∀ β : J →₀ ℕ, (edge_point u H).coeff β ∈
            S.V (∑ b, e b • wt (j b) + β.sum fun i k => k • wt i) (2 ^ s.card * η * N)
                (G^[99 * s.card] g) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨n, ℋ, 0, hn, by simpa using h₀, fun b => by simp, by simpa using hng,
        by simpa using card_le_g_2, ?_⟩
    intro M J _ K S wt u j η _ _ h_wt H hH β
    simpa using h_wt H hH β
  | insert b s hb ih =>
    obtain ⟨N, h_set, e, hN, h_aeval_eq_zero, he, h_sc_reaches, hcb, hsize⟩ := ih
    obtain ⟨h_threshold_conv, aeval_vanishes, l, hl, card_bound_x, group_convolution_form⟩ := hensel_derivative_val_one_factorization L A _ N hN h_set (v b) h_aeval_eq_zero
      (v.linearIndependent.notMem_span_image (by simpa using hb))
    have hgx : g ≤ G^[99 * s.card] g := condition_monotone_in_beta hB hG (i := 0) (by simp) (Nat.zero_le _)
    have tower_growth_result : G^[99 * (insert b s).card] g = G^[99] (G^[99 * s.card] g) := by
      rw [Finset.card_insert_of_notMem hb, ← Function.iterate_add_apply]
      congr 1
      ring
    have reduce_polynomial_identity_to_S := fun c (hc : c ≤ G^[99 * s.card] g) =>
      iterate_99_absorption hB hG (lam := G^[99 * s.card] g) h_sc_reaches (hl.trans hcb) le_rfl hc
    refine ⟨N ^ 2, h_threshold_conv, fun c => 2 * N * e c + if c = b then N ^ 2 else 0, by positivity, ?_, ?_,
        ?_, ?_, ?_⟩
    · have h_deformation : Submodule.span L (v '' ↑(insert b s)) =
          Submodule.span L (v '' ↑s) ⊔ Submodule.span L {v b} := by
        rw [Finset.coe_insert, Set.image_insert_eq, Submodule.span_insert, sup_comm]
      rw [h_deformation]
      exact aeval_vanishes
    · intro c
      rw [Finset.card_insert_of_notMem hb, pow_succ 2 s.card]
      dsimp only
      have h2 := Nat.mul_le_mul_left (2 * N) (he c)
      split_ifs <;> nlinarith
    · rw [tower_growth_result]
      exact (reduce_polynomial_identity_to_S 0 (Nat.zero_le _)).1
    · rw [tower_growth_result]
      exact card_bound_x.trans (reduce_polynomial_identity_to_S 0 (Nat.zero_le _)).2.1
    · intro M J _ K S wt u j η left_kernel_of_one_minus_eps hu h_wt H hH β
      obtain ⟨H₁, partial_sum_of_derivative_norms, c, hH₁, h_def_2, hc, hrel⟩ := group_convolution_form H hH
      rw [hrel J u (j b) (hu b)]
      have h := mv_resultant_valuation_bound hsum h_deg S wt (j b) N (edge_point u H₁) (fun i => edge_point u (partial_sum_of_derivative_norms i)) c
        (∑ c, e c • wt (j c)) (2 ^ s.card * η * N) (G^[99 * s.card] g) hc
        (submodule_imp_basis.substitution_preserves_homogeneity_homogeneous_eval_substitution u (h_aeval_eq_zero.homogeneous _ hH₁))
        (fun i => submodule_imp_basis.substitution_preserves_homogeneity_homogeneous_eval_substitution u (h_aeval_eq_zero.homogeneous _ (h_def_2 i)))
        (hsize M J K S wt u j η left_kernel_of_one_minus_eps hu h_wt _ hH₁)
            (fun i => hsize M J K S wt u j η left_kernel_of_one_minus_eps hu h_wt _ (h_def_2 i)) β
      have hα : (2 * N) • ∑ c, e c • wt (j c) + N ^ 2 • wt (j b) =
          ∑ c, (2 * N * e c + if c = b then N ^ 2 else 0) • wt (j c) := by
        simp only [add_smul, Finset.sum_add_distrib, Finset.smul_sum, mul_smul, ite_smul, zero_smul,
          Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      have hρ : 2 * (N : ℝ) * (2 ^ s.card * η * N) = 2 ^ (insert b s).card * η *
          ((N ^ 2 : ℕ) : ℝ) := by
        rw [Finset.card_insert_of_notMem hb]
        push_cast
        ring
      rw [hα, hρ] at h
      refine S.mono _ _ _ _ _ le_rfl ?_ h
      rw [tower_growth_result]
      exact (reduce_polynomial_identity_to_S _ (left_kernel_of_one_minus_eps.trans hgx)).2.2

end resultant_valuation_bounds

open resultant_valuation_bounds MvPolynomial in
theorem hilbert_function_main_result : resultant_valuation_bounds := by
  classical
  intro hB hsum h_deg G G' h_mem_8 F A _ _ _ _ n g ℋ v a hn h₀ hg
  have hG := h_mem_8.1
  obtain ⟨m, h_set, e, hm, h_aeval_eq_zero, he, -, -, hsize⟩ := system_extension_with_prescribed_values hB hsum h_deg hG n g hn ℋ v h₀
      (by omega)
    (by omega) (Finset.univ.erase a)
  obtain ⟨R, hR, h_main_apply⟩ := submodule_imp_basis.exists_eval_ne_zero_charZero v a h_aeval_eq_zero
  have hcard : (Finset.univ.erase a).card ≤ Fintype.card A := Finset.card_erase_le
  refine ⟨eval (v a) R, m, e, h_main_apply, hm, fun b => ?_, ?_⟩
  · calc e b ≤ 2 ^ (Finset.univ.erase a).card * m := by have := he b; omega
      _ ≤ 2 ^ Fintype.card A * m := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right two_pos hcard)
  · intro M J _ K S wt u j η hη h_j_le_span hu h_wt i
    have h := hsize M J K S wt u j η h_j_le_span hu h_wt R hR (Finsupp.single i m)
    rw [Finsupp.sum_single_index (zero_smul ℕ (wt i)),
      submodule_imp_basis.coeff_single_eq_eval_single (submodule_imp_basis.substitution_preserves_homogeneity_homogeneous_eval_substitution u (h_aeval_eq_zero.homogeneous R hR)),
      submodule_imp_basis.eval_single_substitution,
      submodule_imp_basis.eval_homogeneous_via_basis v a (h_aeval_eq_zero.homogeneous R hR) (h_aeval_eq_zero.invariant R hR)] at h
    refine S.mono _ _ _ _ _ ?_ ?_ h
    · have h2 : (2 : ℝ) ^ (Finset.univ.erase a).card ≤ 2 ^ Fintype.card A :=
        pow_le_pow_right₀ (by norm_num) hcard
      have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      have := mul_le_mul_of_nonneg_right h2 (mul_nonneg hη hm0)
      nlinarith
    · obtain ⟨-, -, -, hmono, -, -, h_level_relation_2, -⟩ := hB G hG
      have g_analytic_at : Fintype.card A ≤ g := by omega
      have hk : (Finset.univ.erase a).card ≤ G^[97] g :=
        (hcard.trans g_analytic_at).trans (hmono 0 97 g g (by norm_num) le_rfl)
      have hx := h_level_relation_2 g (Finset.univ.erase a).card (fun k => G^[99 * k] g) hk
        (hmono 0 99 g g (by norm_num) le_rfl) (fun k _ => by
          rw [← Function.iterate_add_apply]
          exact le_of_eq (by congr 1; ring))
      have hJ2 := h_mem_8.2 g
      rw [Function.iterate_one] at hJ2
      exact (hmono 0 99 _ _ (by norm_num) le_rfl).trans (hx.trans hJ2)

end valuation_height_bounds_3.heights_valuations_kahler
