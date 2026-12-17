module
public import Proofs.valuation_dominance_factorization
public import Proofs.valuation_ring_extension
public import Proofs.valuation_approximation

@[expose] public section

noncomputable section
namespace bounded_height_framework.gaussian_theta_transformations.smooth_frame_approximation_height_bounds.height_one_spectrum_transfer.local_valuation_approximation_adjoin.valuation_approximation_2
open NumberField IsDedekindDomain
open scoped Polynomial

theorem withzero_lt_one_le_exp_neg_one_valuation_approximation_3 {x : WithZero (Multiplicative ℤ)} (hx0 : x ≠ 0) (hx : x < 1) :
    x ≤ WithZero.exp (-1) := by
  rw [← WithZero.exp_log hx0] at hx ⊢
  rw [← WithZero.exp_zero, WithZero.exp_lt_exp] at hx
  rw [WithZero.exp_le_exp]
  omega

section Ring
variable {F K : Type} [Field F] [Field K] [Algebra F K] (O : ValuationSubring K)

theorem aeval_t_in_adjoin_t {q : F[X]} (hq : ∀ i, O.valuation (algebraMap F K (q.coeff i)) ≤ 1) {x : K}
    (hx : x ∈ O) : Polynomial.aeval x q ∈ O := by
  rw [Polynomial.aeval_eq_sum_range]
  refine sum_mem fun i _ => ?_
  rw [Algebra.smul_def]
  exact mul_mem ((O.valuation_le_one_iff _).1 (hq i)) (pow_mem hx i)

theorem monic_root_integral_valuation_approximation_3 {g : F[X]} (hg : g.Monic) (hc : ∀ i, O.valuation (algebraMap F K (g.coeff i)) ≤ 1)
    {θ : K} (hθ : Polynomial.aeval θ g = 0) : θ ∈ O := by
  have hlifts : g.map (algebraMap F K) ∈ Polynomial.lifts (algebraMap O K) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro k
    rw [Polynomial.coeff_map]
    exact ⟨⟨_, (O.valuation_le_one_iff _).1 (hc k)⟩, rfl⟩
  obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_degree_eq_and_monic hlifts (hg.map _)
  have hI : IsIntegral O θ := ⟨q, hqm, by
    rw [← Polynomial.eval_map, hq, Polynomial.eval_map, ← Polynomial.aeval_def, hθ]⟩
  obtain ⟨y, hy⟩ := (IsIntegrallyClosed.isIntegral_iff (R := O) (K := K)).1 hI
  rw [← hy]
  exact y.2

theorem product_coeff_valuation_le_one_valuation_approximation_3 {p q : F[X]} (hp : ∀ i, O.valuation (algebraMap F K (p.coeff i)) ≤ 1)
    (hq : ∀ i, O.valuation (algebraMap F K (q.coeff i)) ≤ 1) (i : ℕ) :
    O.valuation (algebraMap F K ((p * q).coeff i)) ≤ 1 := by
  rw [O.valuation_le_one_iff, Polynomial.coeff_mul, map_sum]
  exact sum_mem fun x _ => by
    rw [map_mul]
    exact mul_mem ((O.valuation_le_one_iff _).1 (hp _)) ((O.valuation_le_one_iff _).1 (hq _))

theorem derivative_coeff_valuation_le_one {p : F[X]} (hp : ∀ i, O.valuation (algebraMap F K (p.coeff i)) ≤ 1)
    (i : ℕ) : O.valuation (algebraMap F K ((Polynomial.derivative p).coeff i)) ≤ 1 := by
  rw [O.valuation_le_one_iff, Polynomial.coeff_derivative, map_mul]
  exact mul_mem ((O.valuation_le_one_iff _).1 (hp _)) (by simpa using natCast_mem O (i + 1))

end Ring

theorem nnreal_product_eq_one {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {a b : Γ} (ha : a ≤ 1)
    (hb : b ≤ 1) (h : a * b = 1) : b = 1 :=
  le_antisymm hb (h ▸ mul_le_of_le_one_left' ha)

theorem main_result_internal (hG : valuation_dominance_multivariate_polynomial) (hS : hensel_type_factorization) (hR : separable_approximation_property_valuation_approximation_3_2) :
    valuation_approximation_2 := by
  intro L K _ _ _ _ n u θ w f A B D O hadj h_nat_degree_bound_3 bounded_integral_power_and_root h_bezout hf hB h_obtain_mid h_last_3 obtain_witness_3_2 h_extension_5 hrank
  set F := IntermediateField.adjoin L (Set.range u) with hF
  let block_determinant_construction : Fin n → F := fun i => ⟨u i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩
  let ψ : MvPolynomial (Fin n) L →ₐ[L] F := MvPolynomial.aeval block_determinant_construction
  have hψ : ∀ P, algebraMap F K (ψ P) = MvPolynomial.aeval u P := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C a => simp [ψ]
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p i hp => simp only [map_mul, hp, ψ, MvPolynomial.aeval_X]; rfl
  have hcmp : ∀ a b : L, O.valuation (algebraMap L K a) ≤ O.valuation (algebraMap L K b) ↔
      w.valuation L a ≤ w.valuation L b := by
    intro a b
    rcases eq_or_ne b 0 with rfl | hb
    · simp
    have h1 : 0 < O.valuation (algebraMap L K b) := by
      rw [zero_lt_iff, Valuation.ne_zero_iff]; exact (map_ne_zero _).2 hb
    have h2 : 0 < w.valuation L b := by rw [zero_lt_iff, Valuation.ne_zero_iff]; exact hb
    rw [← div_le_one₀ h1, ← div_le_one₀ h2, ← map_div₀, ← map_div₀, ← map_div₀,
      O.valuation_le_one_iff, h_extension_5]
  have hlt : ∀ c : L, O.valuation (algebraMap L K c) < 1 ↔ w.valuation L c < 1 := by
    intro c
    have h := hcmp 1 c
    simp only [map_one] at h
    exact lt_iff_lt_of_le_iff_le h
  have h_group := hG L K n u w O obtain_witness_3_2 h_extension_5 fun q zero_character_bounded_denominator hq x hx hxi => (hrank q zero_character_bounded_denominator hq).2 x hx hxi
  have h_uniformizer : ∀ y : F, ∃ c : L, O.valuation (algebraMap F K y) = O.valuation (algebraMap L K c) := by
    intro y
    obtain ⟨r, hr, s, hs, hy⟩ := IntermediateField.mem_adjoin_iff_div.1 y.2
    rw [Algebra.adjoin_range_eq_range_aeval] at hr hs
    obtain ⟨P, rfl⟩ := hr
    obtain ⟨Q, rfl⟩ := hs
    have hy' : algebraMap F K y = MvPolynomial.aeval u P / MvPolynomial.aeval u Q := hy
    rw [hy']
    rcases eq_or_ne P 0 with rfl | hP
    · exact ⟨0, by simp⟩
    rcases eq_or_ne Q 0 with rfl | hQ
    · exact ⟨0, by simp⟩
    obtain ⟨d, -, -, boolean_component_weight⟩ := h_group P hP
    obtain ⟨d', -, -, hv'⟩ := h_group Q hQ
    exact ⟨P.coeff d / Q.coeff d', by rw [map_div₀, map_div₀, map_div₀, boolean_component_weight, hv']⟩
  obtain ⟨π, hπ⟩ := w.valuation_exists_uniformizer L
  have pi_ne_zero_2 : π ≠ 0 := by
    rintro rfl
    exact WithZero.exp_ne_zero (hπ.symm.trans (map_zero _))
  have h_val_lt_one_14 : w.valuation L π < 1 := by
    rw [hπ, ← WithZero.exp_zero, WithZero.exp_lt_exp]; norm_num
  set pi_base_change : F := algebraMap L F π with h_pi_base_change
  have h_base_change : algebraMap F K pi_base_change = algebraMap L K π := (IsScalarTower.algebraMap_apply L F K π).symm
  have h_pi_base_change_ne_zero : pi_base_change ≠ 0 := (map_ne_zero _).2 pi_ne_zero_2
  have h_val_ne_zero : O.valuation (algebraMap F K pi_base_change) < 1 := by rw [h_base_change]; exact (hlt π).2 h_val_lt_one_14
  have h_val_nonzero_4 : O.valuation (algebraMap F K pi_base_change) ≠ 0 := by
    rw [Valuation.ne_zero_iff]; exact (map_ne_zero _).2 h_pi_base_change_ne_zero
  have valuation_lt_one_2 : ∀ y : F, O.valuation (algebraMap F K y) < 1 →
      O.valuation (algebraMap F K y) ≤ O.valuation (algebraMap F K pi_base_change) := by
    intro y hy
    obtain ⟨c, hc⟩ := h_uniformizer y
    rw [hc] at hy ⊢
    rw [h_base_change, hcmp]
    have hw := (hlt c).1 hy
    rcases eq_or_ne c 0 with rfl | hc0
    · simp
    rw [hπ]
    exact withzero_lt_one_le_exp_neg_one_valuation_approximation_3 ((Valuation.ne_zero_iff _).2 hc0) hw
  have hrk : ∀ x : K, x ≠ 0 → ∃ m : ℕ, O.valuation (algebraMap F K pi_base_change) ^ m ≤ O.valuation x := by
    intro x hx
    obtain ⟨k, hk⟩ := (hrank π pi_ne_zero_2 h_val_lt_one_14).1 x⁻¹
    refine ⟨k, ?_⟩
    have h := (O.valuation_le_one_iff _).2 hk
    have hx0 : 0 < O.valuation x := by rw [zero_lt_iff, Valuation.ne_zero_iff]; exact hx
    simp only [map_mul, map_pow, map_inv₀] at h
    rw [← div_eq_mul_inv, div_le_one₀ hx0] at h
    rw [h_base_change]
    exact h
  set g : F[X] := f.map (ψ : MvPolynomial (Fin n) L →+* F) with hg
  have alg_elem_in_bot_over_alg_closed : ∀ i, O.valuation (algebraMap F K (g.coeff i)) ≤ 1 := by
    intro i
    rw [hg, Polynomial.coeff_map]
    show O.valuation (algebraMap F K (ψ (f.coeff i))) ≤ 1
    rw [hψ, O.valuation_le_one_iff]
    exact (obtain_witness_3_2 (f.coeff i)).2 (hf i)
  have hgm : g.Monic := h_nat_degree_bound_3.map _
  have hcomp : (algebraMap F K).comp (ψ : MvPolynomial (Fin n) L →+* F) =
      (MvPolynomial.aeval u).toRingHom := RingHom.ext hψ
  have h_aeval_zero : Polynomial.aeval θ g = 0 := by
    rw [Polynomial.aeval_def, hg, Polynomial.eval₂_map, hcomp]
    exact bounded_integral_power_and_root
  have h_theta_in_o : θ ∈ O := monic_root_integral_valuation_approximation_3 O hgm alg_elem_in_bot_over_alg_closed h_aeval_zero
  have hD0 : D ≠ 0 := by
    obtain ⟨d, hd⟩ := h_last_3
    rintro rfl
    simp at hd
  have h_dual_deriv_2 : O.valuation (MvPolynomial.aeval u D) = 1 := by
    obtain ⟨d, -, hmax, boolean_component_weight⟩ := h_group D hD0
    obtain ⟨d₀, hd₀⟩ := h_last_3
    have h_wd_eq : w.valuation L (D.coeff d) = 1 := le_antisymm (h_obtain_mid d) (hd₀ ▸ hmax d₀)
    rw [boolean_component_weight]
    refine le_antisymm ?_ ?_
    · have h := (hcmp (D.coeff d) 1).2 (by rw [h_wd_eq, map_one])
      simpa using h
    · have h := (hcmp 1 (D.coeff d)).2 (by rw [h_wd_eq, map_one])
      simpa using h
  set B' : F[X] := B.map (ψ : MvPolynomial (Fin n) L →+* F) with hB'
  have h_coeff_val_bound : ∀ i, O.valuation (algebraMap F K (B'.coeff i)) ≤ 1 := by
    intro i
    rw [hB', Polynomial.coeff_map]
    show O.valuation (algebraMap F K (ψ (B.coeff i))) ≤ 1
    rw [hψ, O.valuation_le_one_iff]
    exact (obtain_witness_3_2 (B.coeff i)).2 (hB i)
  have homogeneous_form_eval_diophantine_approximation_main_2 : Polynomial.aeval θ B' * Polynomial.aeval θ (Polynomial.derivative g) = MvPolynomial.aeval u D := by
    have h := congrArg (fun p => Polynomial.aeval θ (p.map (ψ : MvPolynomial (Fin n) L →+* F))) h_bezout
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, ← Polynomial.derivative_map,
      map_add, map_mul, Polynomial.aeval_C] at h
    rw [← hg, ← hB', h_aeval_zero, mul_zero, zero_add] at h
    rw [h]
    exact hψ D
  have hunit : O.valuation (Polynomial.aeval θ (Polynomial.derivative g)) = 1 := by
    refine nnreal_product_eq_one ((O.valuation_le_one_iff _).2 (aeval_t_in_adjoin_t O h_coeff_val_bound h_theta_in_o))
      ((O.valuation_le_one_iff _).2 (aeval_t_in_adjoin_t O (derivative_coeff_valuation_le_one O alg_elem_in_bot_over_alg_closed) h_theta_in_o)) ?_
    rw [← map_mul, homogeneous_form_eval_diophantine_approximation_main_2, h_dual_deriv_2]
  have hgen : ∀ x : K, ∃ h : F[X], x = Polynomial.aeval θ h := by
    have theta_is_integral : IsIntegral F θ := ⟨g, hgm, by rw [← Polynomial.aeval_def]; exact h_aeval_zero⟩
    have htop : IntermediateField.adjoin F {θ} = ⊤ := by
      rw [← IntermediateField.restrictScalars_eq_top_iff (K := L), hF,
        IntermediateField.adjoin_adjoin_left]
      exact hadj
    intro x
    have hx : x ∈ (IntermediateField.adjoin F {θ}).toSubalgebra := by rw [htop]; trivial
    rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic theta_is_integral.isAlgebraic,
      Algebra.adjoin_singleton_eq_range_aeval] at hx
    obtain ⟨h, hh⟩ := hx
    exact ⟨h, hh.symm⟩
  have reduce_polynomial_identity_to_S := hS F K O pi_base_change θ g h_pi_base_change_ne_zero valuation_lt_one_2 hgm alg_elem_in_bot_over_alg_closed h_aeval_zero hunit
  have h_det_bound_2 : ∀ N : ℕ, ∀ h : F[X], (∀ i, O.valuation (algebraMap F K (h.coeff i)) ≤ 1) →
      Polynomial.aeval θ h ≠ 0 → O.valuation (algebraMap F K pi_base_change) ^ N ≤ O.valuation (Polynomial.aeval θ h) →
      ∃ k : ℕ, O.valuation (Polynomial.aeval θ h) = O.valuation (algebraMap F K pi_base_change) ^ k := by
    intro N
    induction N with
    | zero =>
      intro h hI _ hle
      refine ⟨0, ?_⟩
      rw [pow_zero] at hle ⊢
      exact le_antisymm ((O.valuation_le_one_iff _).2 (aeval_t_in_adjoin_t O hI h_theta_in_o)) hle
    | succ N ih =>
      intro h hI kernel_nonzero hle
      by_cases h1 : O.valuation (Polynomial.aeval θ h) = 1
      · exact ⟨0, by rw [h1, pow_zero]⟩
      have h_valuation_bound_10 : O.valuation (Polynomial.aeval θ h) < 1 :=
        lt_of_le_of_ne ((O.valuation_le_one_iff _).2 (aeval_t_in_adjoin_t O hI h_theta_in_o)) h1
      obtain ⟨t, r, -, hr, htv, q_exists⟩ := reduce_polynomial_identity_to_S h hI h_valuation_bound_10
      have coord_i_le_k_sq : O.valuation (Polynomial.aeval θ h) = O.valuation (algebraMap F K pi_base_change) * O.valuation (Polynomial.aeval θ r) := by
        have h' := congrArg O.valuation q_exists
        rw [map_mul, map_mul, htv, one_mul] at h'
        exact h'
      have hr0 : Polynomial.aeval θ r ≠ 0 := by
        intro h0
        rw [h0, map_zero, mul_zero] at coord_i_le_k_sq
        exact kernel_nonzero ((Valuation.zero_iff _).1 coord_i_le_k_sq)
      have hle' : O.valuation (algebraMap F K pi_base_change) ^ N ≤ O.valuation (Polynomial.aeval θ r) := by
        rw [coord_i_le_k_sq, pow_succ, mul_comm] at hle
        exact (mul_le_mul_iff_right₀ (zero_lt_iff.2 h_val_nonzero_4)).1 hle
      obtain ⟨k, hk⟩ := ih r hr hr0 hle'
      exact ⟨k + 1, by rw [coord_i_le_k_sq, hk, pow_succ, mul_comm]⟩
  have hpres : ∀ m : ℕ, ∀ x ∈ O, ∀ h : F[X], (∀ i, O.valuation (algebraMap F K (h.coeff i)) ≤ 1) →
      algebraMap F K (pi_base_change ^ m) * x = Polynomial.aeval θ h →
      ∃ h' t : F[X], (∀ i, O.valuation (algebraMap F K (h'.coeff i)) ≤ 1) ∧
        (∀ i, O.valuation (algebraMap F K (t.coeff i)) ≤ 1) ∧
        O.valuation (Polynomial.aeval θ t) = 1 ∧ x * Polynomial.aeval θ t = Polynomial.aeval θ h' := by
    intro m
    induction m with
    | zero =>
      intro x _ h hI q_exists
      refine ⟨h, 1, hI, fun i => ?_, by simp, by rw [← q_exists]; simp⟩
      rw [Polynomial.coeff_one]
      split_ifs <;> simp
    | succ m ih =>
      intro x hx h hI q_exists
      have house_pow_le_pow_house : O.valuation (algebraMap F K (pi_base_change ^ (m + 1))) < 1 := by
        rw [map_pow, map_pow]
        exact pow_lt_one₀ zero_le' h_val_ne_zero (Nat.succ_ne_zero m)
      have h_valuation_bound_10 : O.valuation (Polynomial.aeval θ h) < 1 := by
        rw [← q_exists, map_mul]
        exact (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 hx)).trans_lt house_pow_le_pow_house
      obtain ⟨t₁, r, ht₁, hr, h_poly_result, h_poly_identity_2⟩ := reduce_polynomial_identity_to_S h hI h_valuation_bound_10
      have h_level : algebraMap F K pi_base_change ≠ 0 := (map_ne_zero _).2 h_pi_base_change_ne_zero
      have aeval_eq_r : algebraMap F K (pi_base_change ^ m) * (x * Polynomial.aeval θ t₁) = Polynomial.aeval θ r := by
        apply mul_left_cancel₀ h_level
        rw [← h_poly_identity_2, ← q_exists, pow_succ, map_mul]
        ring
      have hx' : x * Polynomial.aeval θ t₁ ∈ O := mul_mem hx (aeval_t_in_adjoin_t O ht₁ h_theta_in_o)
      obtain ⟨h', t, hh', ht, htv, h_inductive_result_3⟩ := ih _ hx' r hr aeval_eq_r
      refine ⟨h', t₁ * t, hh', product_coeff_valuation_le_one_valuation_approximation_3 O ht₁ ht, ?_, ?_⟩
      · rw [map_mul, map_mul, h_poly_result, htv, one_mul]
      · rw [map_mul, ← mul_assoc, h_inductive_result_3]
  have hden : ∀ y : F, ∃ k : ℕ, O.valuation (algebraMap F K (pi_base_change ^ k * y)) ≤ 1 := by
    intro y
    rcases eq_or_ne y 0 with rfl | hy
    · exact ⟨0, by simp⟩
    have y_hyp : algebraMap F K y ≠ 0 := (map_ne_zero _).2 hy
    obtain ⟨k, hk⟩ := hrk (algebraMap F K y)⁻¹ (inv_ne_zero y_hyp)
    refine ⟨k, ?_⟩
    have hy0 : O.valuation (algebraMap F K y) ≠ 0 := by rw [Valuation.ne_zero_iff]; exact y_hyp
    rw [map_inv₀] at hk
    rw [map_mul, map_mul, map_pow, map_pow]
    calc O.valuation (algebraMap F K pi_base_change) ^ k * O.valuation (algebraMap F K y)
        ≤ (O.valuation (algebraMap F K y))⁻¹ * O.valuation (algebraMap F K y) :=
          mul_le_mul_of_nonneg_right hk zero_le'
      _ = 1 := inv_mul_cancel₀ hy0
  choose kf hkf using hden
  have valuation_poly_exists : ∀ x ∈ O, ∃ h t : F[X], (∀ i, O.valuation (algebraMap F K (h.coeff i)) ≤ 1) ∧
      (∀ i, O.valuation (algebraMap F K (t.coeff i)) ≤ 1) ∧
      O.valuation (Polynomial.aeval θ t) = 1 ∧ x * Polynomial.aeval θ t = Polynomial.aeval θ h := by
    intro x hx
    obtain ⟨h₀, hh₀⟩ := hgen x
    set m := h₀.support.sup fun i => kf (h₀.coeff i)
    have hI₀ : ∀ i, O.valuation (algebraMap F K ((Polynomial.C (pi_base_change ^ m) * h₀).coeff i)) ≤ 1 := by
      intro i
      rw [Polynomial.coeff_C_mul]
      by_cases hi : i ∈ h₀.support
      · have hle : kf (h₀.coeff i) ≤ m := Finset.le_sup (f := fun i => kf (h₀.coeff i)) hi
        rw [← Nat.sub_add_cancel hle, pow_add, mul_assoc, map_mul, map_mul]
        refine mul_le_one' ?_ (hkf _)
        rw [map_pow, map_pow]
        exact pow_le_one' h_val_ne_zero.le _
      · rw [Polynomial.notMem_support_iff.1 hi, mul_zero, map_zero, map_zero]
        exact zero_le'
    exact hpres m x hx _ hI₀ (by rw [map_mul, Polynomial.aeval_C, ← hh₀])
  refine ⟨fun x => ?_, fun x hx => ?_⟩
  · rcases eq_or_ne x 0 with rfl | hx0
    · exact ⟨0, by simp⟩
    have key : ∀ y ∈ O, y ≠ 0 → ∃ k : ℕ, O.valuation y = O.valuation (algebraMap F K pi_base_change) ^ k := by
      intro y hy hy0
      obtain ⟨h, t, hI, -, htv, q_exists⟩ := valuation_poly_exists y hy
      have boolean_component_weight : O.valuation y = O.valuation (Polynomial.aeval θ h) := by rw [← q_exists, map_mul, htv, mul_one]
      have height_bound_with_discriminant_height_and_lattice_definitions : Polynomial.aeval θ h ≠ 0 := by
        rw [← q_exists]
        refine mul_ne_zero hy0 fun h0 => ?_
        rw [h0, map_zero] at htv
        exact zero_ne_one htv
      obtain ⟨N, hN⟩ := hrk _ height_bound_with_discriminant_height_and_lattice_definitions
      obtain ⟨k, hk⟩ := h_det_bound_2 N h hI height_bound_with_discriminant_height_and_lattice_definitions hN
      exact ⟨k, boolean_component_weight.trans hk⟩
    by_cases h_x_ne_zero : x ∈ O
    · obtain ⟨k, hk⟩ := key x h_x_ne_zero hx0
      exact ⟨π ^ k, by rw [hk, map_pow, map_pow, h_base_change]⟩
    · have hxi : x⁻¹ ∈ O := (O.mem_or_inv_mem x).resolve_left h_x_ne_zero
      obtain ⟨k, hk⟩ := key x⁻¹ hxi (inv_ne_zero hx0)
      refine ⟨(π ^ k)⁻¹, ?_⟩
      rw [map_inv₀] at hk
      rw [map_inv₀, map_inv₀, map_pow, map_pow, ← h_base_change, ← hk, inv_inv]
  · obtain ⟨q, hq, integral_valued_implies_bounded_denominator, norm_inv_two_rat_le_one⟩ := hR F K O θ g hgm alg_elem_in_bot_over_alg_closed h_aeval_zero hunit valuation_poly_exists x hx
    refine ⟨q.map (algebraMap F K), fun i => ⟨?_, ?_⟩, ?_, ?_⟩
    · rw [Polynomial.coeff_map, ← O.valuation_le_one_iff]
      exact hq i
    · rw [Polynomial.coeff_map]
      exact (q.coeff i).2
    · rw [Polynomial.eval_map, ← Polynomial.aeval_def]
      exact integral_valued_implies_bounded_denominator
    · rw [Polynomial.derivative_map, Polynomial.eval_map, ← Polynomial.aeval_def]
      exact norm_inv_two_rat_le_one

end bounded_height_framework.gaussian_theta_transformations.smooth_frame_approximation_height_bounds.height_one_spectrum_transfer.local_valuation_approximation_adjoin.valuation_approximation_2

namespace bounded_height_framework.gaussian_theta_transformations.smooth_frame_approximation_height_bounds.height_one_spectrum_transfer.local_valuation_approximation_adjoin

public theorem local_valuation_approximation_unconditional : valuation_approximation_2 :=
  valuation_approximation_2.main_result_internal valuation_approximation_2.holds_valuation_approximation_3 valuation_approximation_2.alg_closed_extended_containment_valuation_approximation_3
    valuation_approximation_2.separable_approximation_property_valuation_approximation_3_3

end bounded_height_framework.gaussian_theta_transformations.smooth_frame_approximation_height_bounds.height_one_spectrum_transfer.local_valuation_approximation_adjoin
