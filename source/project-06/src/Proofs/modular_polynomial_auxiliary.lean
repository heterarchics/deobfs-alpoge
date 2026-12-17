module
public import Proofs.modular_form_fourier
public import Proofs.cyclotomic_poly_degree
public import Proofs.modular_form_approximation

@[expose] public section

open UpperHalfPlane Polynomial ModularForm modular_forms_q_expansion valuation_height_bounds_3
open scoped MatrixGroups

namespace modular_forms_core.G
noncomputable section

variable {R S : Type*} [CommRing R] [CommRing S] {l : ℕ}

def add_params (l : ℕ) (x y z : R) (w : ℕ → R) : R[X] :=
  (C (x ^ (l * l - 1)) * X - C z) * ∏ b ∈ Finset.range l, (X - C (w b)) -
    (C (x ^ (l * l - 1)) * X - C (y ^ l)) * (X ^ l - C y)

theorem aux_poly_coeff_commutes_with_ring_hom (φ : R →+* S) (x y z : R) (w : ℕ → R) (k : ℕ) :
    φ ((add_params l x y z w).coeff k) = (add_params l (φ x) (φ y) (φ z) fun b ↦ φ (w b)).coeff k := by
  rw [← coeff_map]
  simp [add_params, Polynomial.map_prod]

theorem aux_poly_vanishes_on_expansion (hl : l.Prime) (Y : PowerSeries (ZMod l)) :
    add_params l PowerSeries.X (PowerSeries.expand l hl.ne_zero Y)
      (PowerSeries.expand l hl.ne_zero (PowerSeries.expand l hl.ne_zero Y)) (fun _ ↦ Y) = 0 := by
  have := Fact.mk hl
  have : ExpChar (ZMod l) l := ExpChar.prime hl
  have frob (f : PowerSeries (ZMod l)) : PowerSeries.expand l hl.ne_zero f = f ^ l := by
    simpa [ZMod.frobenius_zmod] using PowerSeries.map_frobenius_expand l hl.ne_zero (f := f)
  have : CharP (PowerSeries (ZMod l)) l :=
    charP_of_injective_algebraMap (algebraMap (ZMod l) (PowerSeries (ZMod l))).injective l
  unfold add_params
  rw [Finset.prod_const, Finset.card_range, sub_pow_char, ← C_pow, frob, frob, sub_self]

def power_series_coefficient_construction (hl : l.Prime) (c : ℕ → ℤ) (ζ : R) (k : ℕ) : PowerSeries R :=
  (add_params l PowerSeries.X (PowerSeries.expand l hl.ne_zero (integer_sequence_to_power_series R c))
    (PowerSeries.expand l hl.ne_zero (PowerSeries.expand l hl.ne_zero (integer_sequence_to_power_series R c)))
    (fun b ↦ scaled_integer_power_series c ζ l b)).coeff k

theorem coeff_construction_commutes_with_map (hl : l.Prime) (c : ℕ → ℤ) (ζ : R) (k : ℕ) (φ : R →+* S) :
    PowerSeries.map φ (power_series_coefficient_construction hl c ζ k) = power_series_coefficient_construction hl c (φ ζ) k := by
  simp only [power_series_coefficient_construction, aux_poly_coeff_commutes_with_ring_hom, PowerSeries.map_expand, PowerSeries.map_X, map_integer_power_series, map_scaled_power_series]

theorem coeff_in_ideal_span_one_minus_zeta (hl : l.Prime) (c : ℕ → ℤ) {ζ : integralClosure ℤ ℂ}
    (hζ : (ζ : ℂ) = Complex.exp (2 * Real.pi * Complex.I / l)) (k n : ℕ) :
    PowerSeries.coeff n (power_series_coefficient_construction hl c ζ k) ∈ Ideal.span {1 - ζ} := by
  set I := Ideal.span {1 - ζ}
  set π := Ideal.Quotient.mk I
  have h_root_unity : π ζ = 1 := by
    rw [← map_one π]
    exact (Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton_self _)).symm
  have l_eq_x : (l : integralClosure ℤ ℂ ⧸ I) = 0 := by
    have hsum : ∑ i ∈ Finset.range l, ζ ^ i = 0 := Subtype.ext <| by
      push_cast [hζ]
      exact (Complex.isPrimitiveRoot_exp l hl.ne_zero).geom_sum_eq_zero hl.one_lt
    simpa [π, h_root_unity] using congrArg π hsum
  rw [← Ideal.Quotient.eq_zero_iff_mem, ← PowerSeries.coeff_map]
  rcases subsingleton_or_nontrivial (integralClosure ℤ ℂ ⧸ I) with hR | hR
  · exact Subsingleton.elim _ _
  have := Fact.mk hl
  have : CharP (integralClosure ℤ ℂ ⧸ I) l := (CharP.charP_iff_prime_eq_zero hl).mpr l_eq_x
  let ι : ZMod l →+* integralClosure ℤ ℂ ⧸ I := ZMod.castHom (dvd_refl l) _
  have h0 : power_series_coefficient_construction hl c (1 : ZMod l) k = 0 := by
    simp only [power_series_coefficient_construction, eval_eq_subst_modular_forms_q_expansion, aux_poly_vanishes_on_expansion hl, coeff_zero]
  rw [coeff_construction_commutes_with_map, h_root_unity, ← map_one ι, ← coeff_construction_commutes_with_map, h0, map_zero, map_zero]

theorem coeff_zero_is_zero_modular_polynomial_auxiliary (hl : l.Prime) {c : ℕ → ℤ} (h0 : c 0 = 1) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ l) (k : ℕ) :
    PowerSeries.coeff 0 (power_series_coefficient_construction hl c ζ k) = 0 := by
  have h1 : IsPrimitiveRoot (ζ ^ (l - 1)) l := by
    refine hζ.pow_of_coprime _ ?_
    obtain ⟨m, rfl⟩ : ∃ m, l = m + 1 := Nat.exists_eq_add_one.mpr hl.pos
    simp
  have h2 := X_pow_sub_C_eq_prod h1 hl.pos (one_pow l)
  have e (f : PowerSeries ℂ) : PowerSeries.constantCoeff (PowerSeries.expand l hl.ne_zero f) =
      PowerSeries.constantCoeff f := by
    simp
  have left_kernel_of_one_minus_eps : PowerSeries.constantCoeff (integer_sequence_to_power_series ℂ c) = 1 := by
    simp [integer_sequence_to_power_series, h0]
  have hW (b : ℕ) : PowerSeries.constantCoeff (scaled_integer_power_series c ζ l b) = (ζ ^ (l - 1)) ^ b * 1 := by
    simp [scaled_integer_power_series, h0, ← pow_mul, mul_comm]
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, power_series_coefficient_construction, aux_poly_coeff_commutes_with_ring_hom]
  simp only [e, left_kernel_of_one_minus_eps, hW, add_params, ← h2, one_pow, sub_self, coeff_zero]

def modular_polynomial_l_definition (l : ℕ) (τ : ℍ) : ℂ[X] :=
  class_polynomial l τ - (X - C (e4_cubed_over_discriminant τ ^ l)) * (X ^ l - C (e4_cubed_over_discriminant τ))

theorem has_sum_relation_modular_poly (hl : l.Prime) {c : ℕ → ℤ}
    (hc : ∀ τ : ℍ, HasSum (fun n ↦ (c n : ℂ) * Function.Periodic.qParam 1 τ ^ n)
      (Function.Periodic.qParam 1 τ * e4_cubed_over_discriminant τ)) (τ : ℍ) (k : ℕ) :
    ∃ h, HasSum (fun n ↦ PowerSeries.coeff n (power_series_coefficient_construction hl c (Complex.exp (2 * Real.pi * Complex.I / l)) k) *
          Function.Periodic.qParam l τ ^ n) h ∧ h * Function.Periodic.qParam l τ ^ k =
      Function.Periodic.qParam l τ ^ (l * l + l) * (modular_polynomial_l_definition l τ).coeff k := by
  have h_last_bound := hl.ne_zero
  have hprim := Complex.isPrimitiveRoot_exp l h_last_bound
  set ζ := Complex.exp (2 * Real.pi * Complex.I / l)
  set T := Function.Periodic.qParam l τ with ht_def
  have h_kernel : (l : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr h_last_bound
  have hT : ‖T‖ < 1 :=
    Function.Periodic.norm_qParam_lt_one (by exact_mod_cast hl.pos) τ.im_pos
  have left_kernel_of_one_minus_eps : integer_sequence_to_power_series ℂ c ∈ unit_disk_convergent_subring := modular_form_in_unit_disk fun τ ↦ (hc τ).summable
  have hE := expand_preserves_unit_disk h_last_bound left_kernel_of_one_minus_eps
  have h_idempotent := expand_preserves_unit_disk h_last_bound hE
  have hW (b : ℕ) : scaled_integer_power_series c ζ l b ∈ unit_disk_convergent_subring :=
    dominated_by_unit_disk left_kernel_of_one_minus_eps fun n ↦ by
      simp [scaled_integer_power_series, integer_sequence_to_power_series, hprim.norm'_eq_one h_last_bound]
  let quaternion_lie_algebra_lift : unit_disk_convergent_subring := (add_params l ⟨_, X_in_unit_disk_subring⟩ ⟨_, hE⟩ ⟨_, h_idempotent⟩
    fun b ↦ ⟨_, hW b⟩).coeff k
  have k_subset_s := aux_poly_coeff_commutes_with_ring_hom (l := l) unit_disk_convergent_subring.subtype ⟨_, X_in_unit_disk_subring⟩
    ⟨_, hE⟩ ⟨_, h_idempotent⟩ (fun b ↦ ⟨_, hW b⟩) k
  simp only [Subring.subtype_apply] at k_subset_s
  refine ⟨eval_unit_disk T hT quaternion_lie_algebra_lift, by rw [power_series_coefficient_construction, ← k_subset_s]; exact has_sum_eval_unit_disk hT quaternion_lie_algebra_lift, ?_⟩
  have h_residual_in_adjoin : ((l, 0, 1) : ℕ × ℕ × ℕ) ∈ divisors_antidiagonal_triple_set l :=
    mem_factorization_set_iff.mpr ⟨mul_one l, h_last_bound, zero_lt_one⟩
  have quotient_mv_poly_prop {b : ℕ} (hb : b < l) : ((1, b, l) : ℕ × ℕ × ℕ) ∈ divisors_antidiagonal_triple_set l :=
    mem_factorization_set_iff.mpr ⟨one_mul l, h_last_bound, hb⟩
  have integral_valued_implies_bounded_denominator : Function.Periodic.qParam 1 τ = T ^ l := by
    simp only [ht_def, Function.Periodic.qParam, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    field_simp
  have h_q_ne_zero : Function.Periodic.qParam 1 (triple_to_upper_half_plane (l, 0, 1) τ) = (T ^ l) ^ l := by
    simp only [ht_def, Function.Periodic.qParam, factorization_triple_to_complex h_residual_in_adjoin, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    field_simp
    simp
  have h_choose_property (b : ℕ) (hb : b < l) :
      Function.Periodic.qParam 1 (triple_to_upper_half_plane (1, b, l) τ) = ζ ^ b * T := by
    simp only [ht_def, ζ, Function.Periodic.qParam, factorization_triple_to_complex (quotient_mv_poly_prop hb),
      ← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1
    push_cast
    field_simp
    ring
  have subtype_injection : eval_unit_disk T hT ⟨_, X_in_unit_disk_subring⟩ = T :=
    (has_sum_eval_unit_disk hT _).unique has_sum_X_eval
  have modular_function_lifted_from_index : eval_unit_disk T hT ⟨_, hE⟩ = T ^ l * e4_cubed_over_discriminant τ :=
    (has_sum_eval_unit_disk hT _).unique <| expand_eval_eq_subst h_last_bound <| by
      simpa [integer_sequence_to_power_series, integral_valued_implies_bounded_denominator] using hc τ
  have eval_unit_disk_eq : eval_unit_disk T hT ⟨_, h_idempotent⟩ = (T ^ l) ^ l * e4_cubed_over_discriminant (triple_to_upper_half_plane (l, 0, 1) τ) :=
    (has_sum_eval_unit_disk hT _).unique <| expand_eval_eq_subst h_last_bound <| expand_eval_eq_subst h_last_bound <| by
      simpa [integer_sequence_to_power_series, h_q_ne_zero] using hc (triple_to_upper_half_plane (l, 0, 1) τ)
  obtain ⟨m, rfl⟩ : ∃ m, l = m + 1 := Nat.exists_eq_add_one.mpr hl.pos
  have case_q_with_opaque_pair (b : ℕ) (hb : b < m + 1) :
      eval_unit_disk T hT ⟨_, hW b⟩ = T * e4_cubed_over_discriminant (triple_to_upper_half_plane (1, b, m + 1) τ) := by
    refine (has_sum_eval_unit_disk hT _).unique ?_
    have := (hc (triple_to_upper_half_plane (1, b, m + 1) τ)).mul_left (ζ ^ (b * m))
    rw [h_choose_property b hb] at this
    convert this using 1
    · funext n
      have e : n + (m + 1) - 1 = n + m := by omega
      simp only [scaled_integer_power_series, PowerSeries.coeff_mk, e]
      ring
    · rw [show ζ ^ (b * m) * (ζ ^ b * T * e4_cubed_over_discriminant (triple_to_upper_half_plane (1, b, m + 1) τ)) =
          (ζ ^ (m + 1)) ^ b * (T * e4_cubed_over_discriminant (triple_to_upper_half_plane (1, b, m + 1) τ)) by ring,
        hprim.pow_eq_one, one_pow, one_mul]
  rw [aux_poly_coeff_commutes_with_ring_hom, subtype_injection, modular_function_lifted_from_index, eval_unit_disk_eq, ← comp_C_mul_X_coeff, ← coeff_C_mul]
  refine congrArg (fun P : ℂ[X] ↦ P.coeff k) (Polynomial.funext fun z ↦ ?_)
  have e : (m + 1) * (m + 1) - 1 = m * (m + 2) := by
    rw [show (m + 1) * (m + 1) = m * (m + 2) + 1 by ring, Nat.add_sub_cancel]
  simp only [add_params, modular_polynomial_l_definition, class_polynomial, eval_comp, eval_mul, eval_sub, eval_C, eval_X, eval_pow, eval_prod, e]
  rw [product_decomposition_modular_forms_q_expansion hl]
  have H_product_rule : ∏ b ∈ Finset.range (m + 1), (T * z - eval_unit_disk T hT ⟨_, hW b⟩) =
      T ^ (m + 1) * ∏ b ∈ Finset.range (m + 1), (z - e4_cubed_over_discriminant (triple_to_upper_half_plane (1, b, m + 1) τ)) := by
    calc _ = ∏ b ∈ Finset.range (m + 1), T * (z - e4_cubed_over_discriminant (triple_to_upper_half_plane (1, b, m + 1) τ)) :=
          Finset.prod_congr rfl fun b hb ↦ by rw [case_q_with_opaque_pair b (Finset.mem_range.mp hb)]; ring
      _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
  rw [H_product_rule]
  ring

theorem local_section_change_of_basis (hl : l.Prime) {k : ℕ} (hk : k ≤ l) : ∃ e : ℕ → ℤ, (k = l → e l = 0) ∧
    ∀ τ, (modular_polynomial_l_definition l τ).coeff k = l * ∑ i ∈ Finset.range (l + 1), (e i : ℂ) * e4_cubed_over_discriminant τ ^ i := by
  obtain ⟨c, c0, -, hc⟩ := j_function_integer_coefficients
  have hprim := Complex.isPrimitiveRoot_exp l hl.ne_zero
  let ζ : integralClosure ℤ ℂ := ⟨_, hprim.isIntegral hl.pos⟩
  let D : ℤ[X] := chosen_integer_polynomial l k - ((X - C (X ^ l)) * (X ^ l - C X) : ℤ[X][X]).coeff k
  have hD (τ : ℍ) : (modular_polynomial_l_definition l τ).coeff k = (D.map (Int.castRingHom ℂ)).eval (e4_cubed_over_discriminant τ) := by
    simp only [modular_polynomial_l_definition, D, coeff_sub, Polynomial.map_sub, eval_sub, coeff_eval_chosen_polynomial]
    congr 1
    rw [eval_map, ← coe_eval₂RingHom, ← coeff_map]
    simp
  have q_times_H1_times_exp_le_H1_pi := hl.two_le
  have H1_pi_plus_terms_le_exp_T : 0 < l * l := by positivity
  obtain ⟨a, ha⟩ : ∃ a, l * l + l = a + 1 + k := ⟨l * l + l - 1 - k, by omega⟩
  have hE : hasSum_qexp_modular_form l a (fun n ↦ PowerSeries.coeff (n + 1) (power_series_coefficient_construction hl c ζ k))
      fun τ ↦ (modular_polynomial_l_definition l τ).coeff k := by
    intro τ
    obtain ⟨h, h1, h2⟩ := has_sum_relation_modular_poly hl hc τ k
    have hT : Function.Periodic.qParam l τ ≠ 0 := Complex.exp_ne_zero _
    set T := Function.Periodic.qParam l τ
    have h3 := ((hasSum_nat_add_iff' 1).2 h1).div_const T
    rw [Finset.sum_range_one, coeff_zero_is_zero_modular_polynomial_auxiliary hl c0 hprim] at h3
    convert h3 using 1
    · funext n
      rw [← PowerSeries.coeff_map, coeff_construction_commutes_with_map, pow_succ, ← mul_assoc, mul_div_cancel_right₀ _ hT]
      rfl
    · rw [ha, pow_add, mul_right_comm] at h2
      rw [mul_right_cancel₀ (pow_ne_zero k hT) h2]
      field_simp
      ring
  obtain ⟨P, valuation_subring_matrix_transfer, lie_adjoint_and_bilinear_forms, gaussian_sum_period_domain⟩ := qexp_modular_form_polynomial_approximation (Ideal.span {1 - ζ}) hl.pos
    (fun γ τ ↦ by simp only [hD, modular_form_sl2_invariance]) (fun n ↦ coeff_in_ideal_span_one_minus_zeta hl c rfl k _) hE
  have hP : D.map (Int.castRingHom ℂ) = P.map (algebraMap _ ℂ) :=
    polynomial_identity_on_j_range fun τ ↦ by rw [← hD, gaussian_sum_period_domain, eval_map_algebraMap]
  have hc' (i : ℕ) : ((D.coeff i : ℤ) : integralClosure ℤ ℂ) = P.coeff i := Subtype.ext <| by
    simpa using congrArg (coeff · i) hP
  have hdvd (i : ℕ) : (l : ℤ) ∣ D.coeff i := cyclotomic_ideal_divisibility hl (ζ := ζ) rfl (hc' i ▸ lie_adjoint_and_bilinear_forms i)
  choose e he using hdvd
  refine ⟨e, fun h ↦ ?_, fun τ ↦ ?_⟩
  · have : P.natDegree < l := valuation_subring_matrix_transfer.trans_lt (Nat.div_lt_of_lt_mul (by omega))
    have h1 := hc' l
    rw [coeff_eq_zero_of_natDegree_lt this, he, Int.cast_eq_zero] at h1
    simpa [hl.ne_zero] using h1
  · have : P.natDegree < l + 1 := valuation_subring_matrix_transfer.trans_lt (Nat.div_lt_of_lt_mul (by rw [mul_add]; omega))
    rw [gaussian_sum_period_domain, aeval_eq_sum_range' this, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← hc', he, Algebra.smul_def]
    simp [mul_assoc]

theorem product_over_transformations (hl : l.Prime) (g : ℍ → ℂ) (τ : ℍ) :
    ∏ B, g (farey_transform l B τ) = ∏ x ∈ divisors_antidiagonal_triple_set l, g (triple_to_upper_half_plane x τ) := by
  rw [product_decomposition_modular_forms_q_expansion hl, Fintype.prod_option, Finset.prod_range]
  simp [farey_transform, triple_to_upper_half_plane]

theorem modular_poly_nat_degree_bound (hl : l.Prime) (τ : ℍ) : (modular_polynomial_l_definition l τ).natDegree < l + 1 := by
  have hc : (divisors_antidiagonal_triple_set l).card = l + 1 := by
    have := product_decomposition_modular_forms_q_expansion hl fun _ ↦ 2
    rw [Finset.prod_const, Finset.prod_const, Finset.card_range, ← pow_succ'] at this
    exact Nat.pow_right_injective (le_refl 2) (by exact_mod_cast this)
  have m1 := modular_polynomial_is_monic l τ
  have double_poly_map := (monic_X_sub_C (e4_cubed_over_discriminant τ ^ l)).mul (monic_X_pow_sub_C (e4_cubed_over_discriminant τ) hl.ne_zero)
  have d1 : (class_polynomial l τ).degree = (l + 1 : ℕ) := by
    rw [degree_eq_natDegree m1.ne_zero, modular_polynomial_degree, hc]
  have := degree_sub_lt_left (q := (X - C (e4_cubed_over_discriminant τ ^ l)) * (X ^ l - C (e4_cubed_over_discriminant τ)))
    (by rw [d1, degree_mul, degree_X_sub_C, degree_X_pow_sub_C hl.pos]; push_cast; rw [add_comm]) m1.ne_zero
    (by rw [m1, double_poly_map])
  rw [d1] at this
  by_cases h : modular_polynomial_l_definition l τ = 0
  · simp [h]
  · exact (natDegree_lt_iff_degree_lt h).2 this

theorem jac_times_prod : local_height := by
  intro l hl
  choose! e e1 e2 using fun k (hk : k ≤ l) ↦ local_section_change_of_basis hl hk
  let Ψ : MvPolynomial (Fin 2) ℤ := ∑ k ∈ Finset.range (l + 1), ∑ i ∈ Finset.range (l + 1),
    MvPolynomial.monomial (Finsupp.single 0 i + Finsupp.single 1 k) (e k i)
  have hs : ∀ m ∈ Ψ.support, m 0 ≤ l ∧ m 1 ≤ l ∧ m 0 + m 1 < 2 * l := by
    intro m hm
    obtain ⟨k, hk, hm⟩ := Finset.mem_biUnion.1 (MvPolynomial.support_sum hm)
    obtain ⟨i, hi, hm⟩ := Finset.mem_biUnion.1 (MvPolynomial.support_sum hm)
    rw [MvPolynomial.support_monomial] at hm
    split_ifs at hm with h
    · simp at hm
    rw [Finset.mem_singleton] at hm
    rw [Finset.mem_range] at hk hi
    have : ¬(k = l ∧ i = l) := by
      rintro ⟨rfl, rfl⟩
      exact h (e1 _ le_rfl rfl)
    subst hm
    simp
    omega
  refine ⟨Ψ, fun k ↦ MvPolynomial.degreeOf_le_iff.2 fun m hm ↦ ?_, ?_, fun τ z ↦ ?_⟩
  · fin_cases k
    exacts [(hs m hm).1, (hs m hm).2.1]
  · rw [MvPolynomial.totalDegree, Finset.sup_lt_iff (by simpa using hl.pos)]
    intro m hm
    rw [Finsupp.sum_fintype _ _ fun _ ↦ rfl, Fin.sum_univ_two]
    exact (hs m hm).2.2
  · have h := eval_eq_sum_range' (modular_poly_nat_degree_bound hl τ) z
    rw [product_over_transformations hl fun t ↦ z - modular_j_invariant_ratio t]
    simp only [modular_polynomial_l_definition, class_polynomial, eval_mul, eval_sub, eval_C, eval_X, eval_pow, eval_prod] at h
    rw [sub_eq_iff_eq_add'] at h
    refine h.trans ?_
    congr 1
    simp only [Ψ, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have := e2 k (by simpa [Nat.lt_succ_iff] using hk) τ
    simp only [modular_polynomial_l_definition, class_polynomial] at this
    rw [this, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
    simp [mul_assoc, modular_j_invariant_ratio, e4_cubed_over_discriminant]

end
end modular_forms_core.G
