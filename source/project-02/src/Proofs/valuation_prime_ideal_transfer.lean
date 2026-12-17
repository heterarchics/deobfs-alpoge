import Proofs.localization_subalgebra
import Proofs.valuation_transfer_chains

noncomputable section

namespace bounded_height_framework.height_valuation_transfer

open bounded_height_framework.V.extended_scheme_height_properties

namespace cone_map_germ_extension

open MvPolynomial

variable {L K : Type} [Field L] [Field K] [Algebra L K]

theorem valuation_unit_has_val_one {O : ValuationSubring K} {x : K} (hx : x ≠ 0) (h1 : x ∈ O)
    (h2 : x⁻¹ ∈ O) : O.valuation x = 1 := by
  have a1 := (O.valuation_le_one_iff x).2 h1
  have a2 := (O.valuation_le_one_iff _).2 h2
  have hm : O.valuation x * O.valuation x⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hx, map_one]
  refine le_antisymm a1 ?_
  calc (1 : O.ValueGroup) = O.valuation x * O.valuation x⁻¹ := hm.symm
    _ ≤ O.valuation x := mul_le_of_le_one_right' a2

theorem valuation_one_outside_prime_ideal {Y : auxiliary_polynomial_system_height_bound_transcendence L K} {b : Fin (Y.M + 1)} {ideal_witness_finite_set_property : ValuationSubring K}
    {c1 : PrimeSpectrum (Y.local_deriv_bound b)} (h_comap_over : (ideal_witness_finite_set_property : Set K) = Y.stalk_image_subring b c1)
    {α : Y.local_deriv_bound b} (hα : α ∉ c1.asIdeal) : ideal_witness_finite_set_property.valuation (α : K) = 1 := by
  refine valuation_unit_has_val_one (not_in_span_implies_nonzero hα) ?_ ?_
  · rw [← SetLike.mem_coe, h_comap_over]; exact element_in_localization_at_prime c1 α.2
  · rw [← SetLike.mem_coe, h_comap_over]; exact inverse_outside_prime_in_localization hα

theorem valuation_lt_one_implies_in_prime_ideal {Y : auxiliary_polynomial_system_height_bound_transcendence L K} {b : Fin (Y.M + 1)} {ideal_witness_finite_set_property : ValuationSubring K}
    {c1 : PrimeSpectrum (Y.local_deriv_bound b)} (h_comap_over : (ideal_witness_finite_set_property : Set K) = Y.stalk_image_subring b c1)
    {α : Y.local_deriv_bound b} (hlt : ideal_witness_finite_set_property.valuation (α : K) < 1) : α ∈ c1.asIdeal := by
  by_contra hn
  rw [valuation_one_outside_prime_ideal h_comap_over hn] at hlt
  exact lt_irrefl _ hlt

theorem valuation_lt_one_transfer_valuation_subring_membership_3 {Y : auxiliary_polynomial_system_height_bound_transcendence L K} {b : Fin (Y.M + 1)} {O ideal_witness_finite_set_property : ValuationSubring K}
    (h : ∀ a ∈ Y.local_deriv_bound b, a ∈ O) {c1 : PrimeSpectrum (Y.local_deriv_bound b)}
    (hc1 : c1.asIdeal ≤ (sequence_term O h).asIdeal) (h_comap_over : (ideal_witness_finite_set_property : Set K) = Y.stalk_image_subring b c1)
    {x : K} (hx : x ∈ Y.stalk_image_subring b (sequence_term O h)) (hlt : ideal_witness_finite_set_property.valuation x < 1) :
    O.valuation x < 1 := by
  obtain ⟨s, hs, hsx⟩ := hx
  have hs1 : ideal_witness_finite_set_property.valuation (s : K) ≤ 1 := by
    rw [ValuationSubring.valuation_le_one_iff, ← SetLike.mem_coe, h_comap_over]
    exact element_in_localization_at_prime c1 s.2
  have h1 : ideal_witness_finite_set_property.valuation (((⟨_, hsx⟩ : Y.local_deriv_bound b)) : K) < 1 := by
    show ideal_witness_finite_set_property.valuation ((s : K) * x) < 1
    rw [map_mul]; exact (mul_le_of_le_one_left' hs1).trans_lt hlt
  have h2 : O.valuation ((s : K) * x) < 1 := hc1 (valuation_lt_one_implies_in_prime_ideal h_comap_over h1)
  have hs' : ¬ O.valuation (s : K) < 1 := hs
  have frame_derivative_formula : O.valuation (s : K) = 1 :=
    le_antisymm ((O.valuation_le_one_iff _).2 (h _ s.2)) (not_lt.1 hs')
  rwa [map_mul, frame_derivative_formula, one_mul] at h2

theorem aeval_cons_eq_eval2_finSuccEquiv {n : ℕ} (z : Fin n → K) (a : K) (P : MvPolynomial (Fin (n + 1)) L) :
    aeval (Fin.cons a z : Fin (n + 1) → K) P =
      Polynomial.eval₂ (aeval z).toRingHom a (MvPolynomial.finSuccEquiv L n P) := by
  refine MvPolynomial.induction_on (motive := fun P => aeval (Fin.cons a z : Fin (n + 1) → K) P =
      Polynomial.eval₂ (aeval z).toRingHom a (MvPolynomial.finSuccEquiv L n P)) P ?_ ?_ ?_
  · intro r
    simp [MvPolynomial.finSuccEquiv_apply]
  · intro p q hp hq
    rw [map_add, map_add, Polynomial.eval₂_add, hp, hq]
  · intro p i hp
    rw [map_mul, map_mul, Polynomial.eval₂_mul, hp]
    congr 1
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [MvPolynomial.finSuccEquiv_X_zero]
    · simp [MvPolynomial.finSuccEquiv_X_succ]

theorem eval₂_mem (S : Subalgebra L K) {n : ℕ} (z : Fin n → K) (hz : ∀ i, z i ∈ S) {a : K}
    (ha : a ∈ S) (F : Polynomial (MvPolynomial (Fin n) L)) :
    Polynomial.eval₂ (aeval z).toRingHom a F ∈ S := by
  have hG : ∀ G : MvPolynomial (Fin n) L, aeval z G ∈ S := fun G => by
    refine MvPolynomial.induction_on (motive := fun G => aeval z G ∈ S) G ?_ ?_ ?_
    · intro r; rw [aeval_C]; exact S.algebraMap_mem r
    · intro p q hp hq; rw [map_add]; exact S.add_mem hp hq
    · intro p i hp; rw [map_mul, aeval_X]; exact S.mul_mem hp (hz i)
  have e : ∀ G : MvPolynomial (Fin n) L, (aeval z).toRingHom G = aeval z G := fun _ => rfl
  rw [Polynomial.eval₂_eq_sum_range]
  refine S.sum_mem fun i _ => ?_
  rw [e]
  exact S.mul_mem (hG _) (S.pow_mem ha _)

theorem valuation_lt_one_implies_in_prime_ideal_poly {n : ℕ} {Y : auxiliary_polynomial_system_height_bound_transcendence L K} {b : Fin (Y.M + 1)} {O ideal_witness_finite_set_property : ValuationSubring K}
    (h : ∀ a ∈ Y.local_deriv_bound b, a ∈ O) {c1 : PrimeSpectrum (Y.local_deriv_bound b)}
    (hc1 : c1.asIdeal ≤ (sequence_term O h).asIdeal) (h_comap_over : (ideal_witness_finite_set_property : Set K) = Y.stalk_image_subring b c1)
    (z : Fin n → K) (h_generic : admissible_data_condition_linear_recurrence_and_polynomial_bounds L O z) (hz : ∀ i, z i ∈ Y.stalk_image_subring b (sequence_term O h))
    (P : MvPolynomial (Fin (n + 1)) L) (hP : P ≠ 0) (a : Y.local_deriv_bound b)
    (ha : a ∈ (sequence_term O h).asIdeal)
    (hlt : ideal_witness_finite_set_property.valuation (aeval (Fin.cons (a : K) z : Fin (n + 1) → K) P) < 1) :
    a ∈ c1.asIdeal := by
  by_contra hac
  have hva : ideal_witness_finite_set_property.valuation (a : K) = 1 := valuation_one_outside_prime_ideal h_comap_over hac
  set Q := MvPolynomial.finSuccEquiv L n P with q_zero_eq
  have h_log_height_nonneg_2 : Q ≠ 0 := by
    rw [q_zero_eq]; exact (MvPolynomial.finSuccEquiv L n).injective.ne_iff' (map_zero _) |>.2 hP
  obtain ⟨Q', hQ'⟩ : Polynomial.X ^ Q.natTrailingDegree ∣ Q :=
    Polynomial.X_pow_dvd_iff.2 fun d hd => Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hd
  have hc0 : Q'.coeff 0 ≠ 0 := by
    have e := Polynomial.coeff_X_pow_mul Q' Q.natTrailingDegree 0
    rw [zero_add, ← hQ'] at e
    rw [← e]
    exact mt Polynomial.trailingCoeff_eq_zero.1 h_log_height_nonneg_2
  set ψ := (aeval z : MvPolynomial (Fin n) L →ₐ[L] K).toRingHom
  have hloc : ∀ F, Polynomial.eval₂ ψ (a : K) F ∈ center_subring (sequence_term O h) :=
    eval₂_mem _ z hz (element_in_localization_at_prime _ a.2)
  have hR1 : ideal_witness_finite_set_property.valuation (Polynomial.eval₂ ψ (a : K) Q') < 1 := by
    rw [aeval_cons_eq_eval2_finSuccEquiv, ← q_zero_eq, hQ', Polynomial.eval₂_mul, Polynomial.eval₂_X_pow, map_mul,
      map_pow, hva, one_pow, one_mul] at hlt
    exact hlt
  have valuation_compat := valuation_lt_one_transfer_valuation_subring_membership_3 h hc1 h_comap_over (hloc Q') hR1
  have hsplit := Polynomial.divX_mul_X_add Q'
  rw [← hsplit, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_X,
    Polynomial.eval₂_C] at valuation_compat
  have h_weak_diff : O.valuation (ψ (Q'.coeff 0)) = 1 := h_generic _ hc0
  have h_j_bound_5 : O.valuation (Polynomial.eval₂ ψ (a : K) Q'.divX * (a : K)) <
      O.valuation (ψ (Q'.coeff 0)) := by
    rw [h_weak_diff, map_mul]
    have hd : O.valuation (Polynomial.eval₂ ψ (a : K) Q'.divX) ≤ 1 :=
      (O.valuation_le_one_iff _).2 (valuation_ideal_subset_subring O h (hloc _))
    exact (mul_le_of_le_one_left' hd).trans_lt ha
  rw [Valuation.map_add_eq_of_lt_right _ h_j_bound_5, h_weak_diff] at valuation_compat
  exact lt_irrefl _ valuation_compat

end cone_map_germ_extension

theorem cone_map_germ_extension : implication_chain_to_germ_structure_main_theorem_3 := by
  intro hSC h_divisor_exists_2 h_intro_ctx L K _ _ _ _ Y p b O z hT hM hO h h_generic hz
  classical
  have hL : ∀ a : L, algebraMap L K a ∈ O := fun a => h _ ((Y.local_deriv_bound b).algebraMap_mem a)
  obtain _ | n := p
  · obtain ⟨P, i, -⟩ := h_intro_ctx L K 0 O Fin.elim0 hT hO hL (fun i => i.elim0)
    exact i.elim0
  have eval2_homogeneous_scaling_compatible_embedding_lifting := hSC L K Y (n + 1) hT hM b
  have : Algebra.FiniteType L (Y.local_deriv_bound b) := (Subalgebra.fg_iff_finiteType _).1 eval2_homogeneous_scaling_compatible_embedding_lifting.1
  have : IsNoetherianRing (Y.local_deriv_bound b) := Algebra.FiniteType.isNoetherianRing L _
  set c := sequence_term O h with h_c_def_4
  obtain ⟨a0, h_a0_nonzero, ha0⟩ : ∃ a0 ∈ c.asIdeal, a0 ≠ 0 := by
    by_contra! cubic_diophantine_bound_for_helper_fn
    refine hO (eq_top_iff.2 fun y _ => ?_)
    obtain ⟨α, s, hα, hs, hs0, rfl⟩ := elements_are_fractions Y b y
    refine valuation_ideal_subset_subring O h ⟨⟨s, hs⟩, fun hm => hs0 ?_, ?_⟩
    · exact congrArg Subtype.val (cubic_diophantine_bound_for_helper_fn _ hm)
    · show s * (α / s) ∈ Y.local_deriv_bound b
      rwa [mul_div_cancel₀ _ hs0]
  have : Submodule.IsPrincipal (Ideal.span {a0}) := ⟨⟨a0, rfl⟩⟩
  obtain ⟨h_card_bound_20, exists_orthogonal_nilpotent_element, hle⟩ := Ideal.exists_minimalPrimes_le
    ((Ideal.span_singleton_le_iff_mem _).2 h_a0_nonzero)
  have hpr : h_card_bound_20.IsPrime := exists_orthogonal_nilpotent_element.1.1
  have h_log_height_sum : h_card_bound_20.height = 1 := by
    refine le_antisymm (Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ _ exists_orthogonal_nilpotent_element)
      (Order.one_le_iff_ne_zero.2 fun h0 => ha0 ?_)
    have hb := Ideal.height_eq_zero_iff_eq_bot.1 h0
    have : a0 ∈ h_card_bound_20 := exists_orthogonal_nilpotent_element.1.2 (Ideal.subset_span rfl)
    rw [hb] at this
    exact (Submodule.mem_bot _).1 this
  set c1 : PrimeSpectrum (Y.local_deriv_bound b) := ⟨h_card_bound_20, hpr⟩
  obtain ⟨ideal_witness_finite_set_property, gauss_valuation_on_polynomials, h_comap_over⟩ := h_divisor_exists_2 L K (n + 1) (Y.local_deriv_bound b) eval2_homogeneous_scaling_compatible_embedding_lifting hT c1 h_log_height_sum
  have h_choice_admissibility : (ideal_witness_finite_set_property : Set K) = Y.stalk_image_subring b c1 := h_comap_over
  have h_witness_140 : ∀ q : PrimeSpectrum (Y.local_deriv_bound b), q.asIdeal ≤ c.asIdeal → ∀ i,
      z i ∈ Y.stalk_image_subring b q := by
    intro q hq i
    obtain ⟨g, hg, k, hk, hkv, hzi⟩ := hz i
    have transition_matrix_existence : k ≠ 0 := by
      intro transition_matrix_existence; rw [transition_matrix_existence, map_zero] at hkv; exact zero_ne_one hkv
    refine ⟨⟨k, hk⟩, fun hm => ?_, ?_⟩
    · have : O.valuation k < 1 := hq hm
      rw [hkv] at this; exact lt_irrefl _ this
    · show k * z i ∈ Y.local_deriv_bound b
      rwa [hzi, mul_div_cancel₀ _ transition_matrix_existence]
  have h_smooth_restriction : c.asIdeal ≤ h_card_bound_20 := by
    intro a ha
    by_cases a_ne_zero_2 : a = 0
    · rw [a_ne_zero_2]; exact zero_mem _
    have hy : ∀ i, (Fin.cons (a : K) z : Fin (n + 1) → K) i ∈ ideal_witness_finite_set_property := by
      refine Fin.cases ?_ (fun j => ?_)
      · rw [Fin.cons_zero, ← SetLike.mem_coe, h_choice_admissibility]; exact element_in_localization_at_prime c1 a.2
      · rw [Fin.cons_succ, ← SetLike.mem_coe, h_choice_admissibility]; exact h_witness_140 c1 hle j
    obtain ⟨P, i, hlt, homogeneous_poly_deriv_at_zero⟩ := h_intro_ctx L K (n + 1) ideal_witness_finite_set_property _ hT gauss_valuation_on_polynomials.2.1 gauss_valuation_on_polynomials.1 hy
    have hP : P ≠ 0 := by
      rintro rfl
      rw [map_zero, map_zero, map_zero] at homogeneous_poly_deriv_at_zero
      exact zero_ne_one homogeneous_poly_deriv_at_zero
    exact cone_map_germ_extension.valuation_lt_one_implies_in_prime_ideal_poly h (c1 := c1) hle h_choice_admissibility z h_generic (h_witness_140 c le_rfl) P hP a ha hlt
  have nu_sum_eq_m : c1 = c := PrimeSpectrum.ext (le_antisymm hle h_smooth_restriction)
  rw [nu_sum_eq_m] at h_choice_admissibility
  refine ⟨hO, b, c, Set.ext fun x =>
    ⟨fun hx => ?_, fun hx => valuation_ideal_subset_subring O h hx⟩⟩
  rw [← h_choice_admissibility]
  by_contra hx1
  have hx0 : x ≠ 0 := by rintro rfl; exact hx1 (zero_mem ideal_witness_finite_set_property)
  have hinv : x⁻¹ ∈ ideal_witness_finite_set_property := (ideal_witness_finite_set_property.mem_or_inv_mem x).resolve_left hx1
  have h_valuation_bound_8 : ideal_witness_finite_set_property.valuation x⁻¹ < 1 := by
    refine lt_of_le_of_ne ((ideal_witness_finite_set_property.valuation_le_one_iff _).2 hinv) fun he => hx1 ?_
    rw [map_inv₀, inv_eq_one] at he
    exact (ideal_witness_finite_set_property.valuation_le_one_iff _).1 he.le
  have hxl : x⁻¹ ∈ Y.stalk_image_subring b c := by rw [← h_choice_admissibility]; exact hinv
  have hlt := cone_map_germ_extension.valuation_lt_one_transfer_valuation_subring_membership_3 h le_rfl h_choice_admissibility hxl h_valuation_bound_8
  have h_x_ne_zero : O.valuation x ≤ 1 := (O.valuation_le_one_iff _).2 hx
  have hm : O.valuation x * O.valuation x⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hx0, map_one]
  have := (mul_le_of_le_one_left' h_x_ne_zero).trans_lt hlt
  rw [hm] at this
  exact lt_irrefl _ this

end bounded_height_framework.height_valuation_transfer
