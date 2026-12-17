import Proofs.field_parametrization
import Proofs.transcendence_conjectures

noncomputable section

namespace bounded_height_framework.quartic_invariant_dependence_conjectures

open NumberField IsDedekindDomain Height Module bounded_height_framework.valuation_dichotomy_main bounded_height_framework.valuation_dichotomy_main.Field bounded_height_framework.valuation_derivation_framework bounded_height_framework.valuation_derivation_core

namespace hypothesis_chain_h_main

theorem smul_eq_div_smul {L M : Type} [Field L] [AddCommGroup M] [_root_.Module L M] {a b : L}
    {v w : M} (ha : a ≠ 0) (h : a • w = b • v) : w = (b / a) • v := by
  rw [div_eq_inv_mul, mul_smul, ← h, smul_smul, inv_mul_cancel₀ ha, one_smul]

open scoped IntermediateField.algebraAdjoinAdjoin in
theorem transcendental_kahler_nonzero (k L : Type) [Field k] [CharZero k] [Field L] [Algebra k L] (hC : transcendental_degree_one_with_rational_algebraic k L)
    (x : L) (hx : Transcendental k x) : KaehlerDifferential.D k L x ≠ 0 := by
  obtain ⟨⟨t, ht, hfin⟩, -⟩ := hC
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
  have hti : AlgebraicIndependent k (fun _ : Unit => t) :=
    algebraicIndependent_unique_type_iff.mpr ht
  have hxi : AlgebraicIndependent k (fun _ : Unit => x) :=
    algebraicIndependent_unique_type_iff.mpr hx
  have product_valuation_bound_relation_valuation_construction : IsTranscendenceBasis k (fun _ : Unit => t) := by
    rw [hti.isTranscendenceBasis_iff_isAlgebraic]
    have : FiniteDimensional (IntermediateField.adjoin k (Set.range fun _ : Unit => t)) L := by
      rw [Set.range_const]; exact hfin
    have : Algebra.IsAlgebraic (IntermediateField.adjoin k (Set.range fun _ : Unit => t)) L :=
      Algebra.IsAlgebraic.of_finite _ _
    exact Algebra.IsAlgebraic.trans _ (IntermediateField.adjoin k (Set.range fun _ : Unit => t)) _
  have hxb : IsTranscendenceBasis k (fun _ : Unit => x) :=
    AlgebraicIndependent.isTranscendenceBasis_of_trdeg_le_of_finite hxi
      (by rw [← product_valuation_bound_relation_valuation_construction.cardinalMk_eq_trdeg])
  have : Algebra.IsAlgebraic (IntermediateField.adjoin k (Set.range fun _ : Unit => x)) L :=
    hxb.isAlgebraic_field
  have : Algebra.IsSeparable (IntermediateField.adjoin k (Set.range fun _ : Unit => x)) L :=
    Algebra.IsAlgebraic.isSeparable_of_perfectField
  have : Algebra.FormallyEtale (IntermediateField.adjoin k (Set.range fun _ : Unit => x)) L :=
    .of_isSeparable _ L
  have : Algebra.FormallyEtale (Algebra.adjoin k (Set.range fun _ : Unit => x))
      (IntermediateField.adjoin k (Set.range fun _ : Unit => x)) :=
    .of_isLocalization (nonZeroDivisors _)
  have : Algebra.FormallyEtale (Algebra.adjoin k (Set.range fun _ : Unit => x)) L :=
    .comp _ (IntermediateField.adjoin k (Set.range fun _ : Unit => x)) L
  let e := hxi.aevalEquiv
  let δ : Derivation k (Algebra.adjoin k (Set.range fun _ : Unit => x))
      (Algebra.adjoin k (Set.range fun _ : Unit => x)) :=
    Derivation.mk' (e.toLinearMap ∘ₗ (MvPolynomial.pderiv ()).toLinearMap ∘ₗ e.symm.toLinearMap)
      (fun a b => by
        simp [Derivation.leibniz])
  let xA : Algebra.adjoin k (Set.range fun _ : Unit => x) :=
    ⟨x, Algebra.subset_adjoin ⟨(), rfl⟩⟩
  have heX : e (MvPolynomial.X ()) = xA := Subtype.ext (by simp [e, xA])
  have hδ : δ xA = 1 := by
    rw [← heX]
    change e (MvPolynomial.pderiv () (e.symm (e (MvPolynomial.X ())))) = 1
    simp
  intro h
  have h1 := KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap k
    (Algebra.adjoin k (Set.range fun _ : Unit => x)) L xA
  rw [show algebraMap (Algebra.adjoin k (Set.range fun _ : Unit => x)) L xA = x from rfl, h,
    map_zero] at h1
  have h2 := congrArg (fun z => TensorProduct.rid (Algebra.adjoin k (Set.range fun _ : Unit => x)) L
    (LinearMap.lTensor L δ.liftKaehlerDifferential z)) h1
  simp [hδ] at h2

variable {k L : Type} [Field k] [Field L] [Algebra k L]

def S (O : ValuationSubring L) : Submodule k Ω[L⁄k] :=
  Submodule.span k {s | ∃ c ∈ O, ∃ u ∈ O, s = c • KaehlerDifferential.D k L u}

theorem gen_mem_span {O : ValuationSubring L} {c u : L} (hc : c ∈ O) (hu : u ∈ O) :
    c • KaehlerDifferential.D k L u ∈ S (k := k) O :=
  Submodule.subset_span ⟨c, hc, u, hu, rfl⟩

theorem smul_mem' {O : ValuationSubring L} {a : L} (ha : a ∈ O) {ω : Ω[L⁄k]}
    (hω : ω ∈ S (k := k) O) : a • ω ∈ S (k := k) O := by
  induction hω using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨c, hc, u, hu, rfl⟩ := hz
    rw [smul_smul]; exact gen_mem_span (mul_mem ha hc) hu
  | zero => rw [smul_zero]; exact zero_mem _
  | add z w _ _ hz hw => rw [smul_add]; exact add_mem hz hw
  | smul r z _ hz => rw [smul_comm]; exact Submodule.smul_mem _ r hz

theorem valuation_on_algebraic_closure {O : ValuationSubring L} (hO : ∀ c : k, algebraMap k L c ∈ O) {c : k}
    (hc : c ≠ 0) : O.valuation (algebraMap k L c) = 1 := by
  have h1 := (O.valuation_le_one_iff _).mpr (hO c)
  have h2 := (O.valuation_le_one_iff _).mpr (hO c⁻¹)
  have h0 : 0 < O.valuation (algebraMap k L c) := by
    rw [Valuation.pos_iff]; simpa using hc
  rw [map_inv₀, map_inv₀, inv_le_one₀ h0] at h2
  exact le_antisymm h1 h2

theorem valuation_of_natural_is_one_kahler_differentials_and_valuations [CharZero k] {O : ValuationSubring L} (hO : ∀ c : k, algebraMap k L c ∈ O) {N : ℕ}
    (hN : N ≠ 0) : O.valuation (N : L) = 1 := by
  rw [← map_natCast (algebraMap k L)]; exact valuation_on_algebraic_closure hO (by exact_mod_cast hN)

theorem valuation_unit_plus_small_eq_one {O : ValuationSubring L} {b e : L} (hb : O.valuation b = 1)
    (he : O.valuation e < 1) : O.valuation (b + e) = 1 := by
  rw [Valuation.map_add_eq_of_lt_left _ (hb ▸ he), hb]

theorem valuation_small_times_ring_elem_lt_one {O : ValuationSubring L} {s a : L} (hs : O.valuation s < 1) (ha : a ∈ O) :
    O.valuation (s * a) < 1 := by
  rw [map_mul]
  exact (mul_le_one' le_rfl ((O.valuation_le_one_iff a).mpr ha)).trans_lt hs

theorem inv_mem' {O : ValuationSubring L} {b : L} (hb : O.valuation b = 1) : b⁻¹ ∈ O :=
  (O.valuation_le_one_iff _).mp (by rw [map_inv₀, hb, inv_one])

theorem alg_closed_sqrt_in_base {O : ValuationSubring L} {y : L} (h : y ^ 2 ∈ O) : y ∈ O := by
  rw [← O.valuation_le_one_iff] at h ⊢
  rwa [map_pow, pow_le_one_iff two_ne_zero] at h

theorem elliptic_differential_in_smul_subring [CharZero k] {x y : L} (hP : y ^ 2 = x ^ 3 + x + 2) (hy : y ≠ 0)
    (h_d_eq_eval : KaehlerDifferential.D k L y =
      ((3 * x ^ 2 + 1) / (2 * y)) • KaehlerDifferential.D k L x)
    (O : ValuationSubring L) :
    y⁻¹ • KaehlerDifferential.D k L x ∈ S (k := k) O := by
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
  by_cases hx : x ∈ O
  · have h_key_input : y ∈ O := alg_closed_sqrt_in_base (by
      rw [hP]; exact add_mem (add_mem (pow_mem hx 3) hx) (ofNat_mem O 2))
    have hs : y⁻¹ = (56 : L)⁻¹ * (2 * (3 * x ^ 2 - 9 * x + 2) * ((3 * x ^ 2 + 1) / (2 * y))
        - (9 * x - 27) * y) := by
      field_simp
      linear_combination (9 * x - 27) * hP
    have he : y⁻¹ • KaehlerDifferential.D k L x = (56 : k)⁻¹ •
        ((2 * (3 * x ^ 2 - 9 * x + 2)) • KaehlerDifferential.D k L y +
          (-(9 * x - 27) * y) • KaehlerDifferential.D k L x) := by
      rw [← algebraMap_smul L ((56 : k)⁻¹), h_d_eq_eval, hs]
      simp only [map_inv₀, map_ofNat]
      module
    rw [he]
    exact Submodule.smul_mem _ _ (add_mem
      (gen_mem_span (mul_mem (ofNat_mem O 2) (add_mem (sub_mem (mul_mem (ofNat_mem O 3) (pow_mem hx 2))
        (mul_mem (ofNat_mem O 9) hx)) (ofNat_mem O 2))) h_key_input)
      (gen_mem_span (mul_mem (neg_mem (sub_mem (mul_mem (ofNat_mem O 9) hx) (ofNat_mem O 27))) h_key_input) hx))
  · have polynomial_condition_for_vertex : 1 < O.valuation x := not_le.mp (fun h => hx ((O.valuation_le_one_iff x).mp h))
    have hx0 : x ≠ 0 := by rintro rfl; exact hx O.zero_mem
    have h_remainder_3 : x⁻¹ ∈ O := (O.mem_or_inv_mem x).resolve_left hx
    have perm_from_sum_and_group : O.valuation x⁻¹ < 1 := by
      rw [map_inv₀, inv_lt_one₀ (zero_lt_one.trans polynomial_condition_for_vertex)]; exact polynomial_condition_for_vertex
    have hv1 : O.valuation (1 + x⁻¹ * (x⁻¹ + 2 * x⁻¹ ^ 2)) = 1 :=
      valuation_unit_plus_small_eq_one (map_one _) (valuation_small_times_ring_elem_lt_one perm_from_sum_and_group (add_mem h_remainder_3 (mul_mem (ofNat_mem O 2) (pow_mem h_remainder_3 2))))
    have global_presentation_existence_conjecture_trivial : O.valuation (-1 + x⁻¹ * (x⁻¹ + 4 * x⁻¹ ^ 2)) = 1 :=
      valuation_unit_plus_small_eq_one (by simp) (valuation_small_times_ring_elem_lt_one perm_from_sum_and_group (add_mem h_remainder_3 (mul_mem (ofNat_mem O 4) (pow_mem h_remainder_3 2))))
    have fiber_product_construction : -1 + x⁻¹ * (x⁻¹ + 4 * x⁻¹ ^ 2) = (4 + x - x ^ 3) / x ^ 3 := by
      field_simp; ring
    have hden : 4 + x - x ^ 3 ≠ 0 := by
      intro h0
      rw [fiber_product_construction, h0, zero_div, map_zero] at global_presentation_existence_conjecture_trivial
      exact zero_ne_one global_presentation_existence_conjecture_trivial
    have hu : x / y ∈ O := by
      apply alg_closed_sqrt_in_base
      have : (x / y) ^ 2 = x⁻¹ * (1 + x⁻¹ * (x⁻¹ + 2 * x⁻¹ ^ 2))⁻¹ := by
        rw [div_pow, hP]; field_simp; ring
      rw [this]; exact mul_mem h_remainder_3 (inv_mem' hv1)
    have hc : 2 * y ^ 2 / (4 + x - x ^ 3) ∈ O := by
      have : 2 * y ^ 2 / (4 + x - x ^ 3) =
          2 * (1 + x⁻¹ * (x⁻¹ + 2 * x⁻¹ ^ 2)) * (-1 + x⁻¹ * (x⁻¹ + 4 * x⁻¹ ^ 2))⁻¹ := by
        rw [hP, fiber_product_construction]; field_simp; ring
      rw [this]
      exact mul_mem (mul_mem (ofNat_mem O 2) (add_mem (one_mem O) (mul_mem h_remainder_3
        (add_mem h_remainder_3 (mul_mem (ofNat_mem O 2) (pow_mem h_remainder_3 2)))))) (inv_mem' global_presentation_existence_conjecture_trivial)
    have pfaffian_as_determinant_of_submatrix : y⁻¹ = 2 * y ^ 2 / (4 + x - x ^ 3) *
        (y⁻¹ ^ 2 * (y - x * ((3 * x ^ 2 + 1) / (2 * y)))) := by
      field_simp
      linear_combination (-2) * hP
    have he : y⁻¹ • KaehlerDifferential.D k L x =
        (2 * y ^ 2 / (4 + x - x ^ 3)) • KaehlerDifferential.D k L (x / y) := by
      rw [Derivation.leibniz_div, h_d_eq_eval]
      conv_lhs => rw [pfaffian_as_determinant_of_submatrix]
      module
    rw [he]; exact gen_mem_span hc hu

theorem inverse_y_tau_expansion {L : Type} [Field L] [CharZero L] {x y τ M R : L} (hP : y ^ 2 = x ^ 3 + x + 2)
    (hy : y ≠ 0) (g_nonzero_tau : τ ≠ 0) (hX : x + 1 ≠ 0) (hN : 2 * M + R + 1 ≠ 0)
    (hE : (R + 1) * ((x + 1) ^ 2 - 3 * (x + 1) + 4) +
      (2 * M + R + 1) * (x + 1) * (2 * (x + 1) - 3) ≠ 0) :
    (y * τ)⁻¹ = 2 * (2 * M + R + 1) / ((R + 1) * ((x + 1) ^ 2 - 3 * (x + 1) + 4) +
      (2 * M + R + 1) * (x + 1) * (2 * (x + 1) - 3)) *
      (τ⁻¹ ^ 2 * (τ * ((3 * x ^ 2 + 1) / (2 * y)) -
        y * (M * τ / ((2 * M + R + 1) * (x + 1))))) := by
  have h1 : τ⁻¹ ^ 2 * (τ * ((3 * x ^ 2 + 1) / (2 * y)) -
      y * (M * τ / ((2 * M + R + 1) * (x + 1)))) =
      ((R + 1) * ((x + 1) ^ 2 - 3 * (x + 1) + 4) + (2 * M + R + 1) * (x + 1) * (2 * (x + 1) - 3)) /
        (2 * (2 * M + R + 1)) * (y * τ)⁻¹ := by
    field_simp
    linear_combination (-2 * M) * hP
  rw [h1, ← mul_assoc, div_mul_div_comm, mul_comm (2 * (2 * M + R + 1)),
    div_self (mul_ne_zero hE (mul_ne_zero two_ne_zero hN)), one_mul]

theorem elliptic_differential_with_tau_condition [CharZero k] {x y τ : L} {c : k} {m n : ℕ} (hP : y ^ 2 = x ^ 3 + x + 2) (hy : y ≠ 0)
    (hX : x + 1 ≠ 0) (g_nonzero_tau : τ ≠ 0) (hc : c ≠ 0) (hm : 0 < m) (hmn : 2 * m < n)
    (hτ : τ ^ n = c • (x + 1) ^ m)
    (h_d_eq_eval : KaehlerDifferential.D k L y =
      ((3 * x ^ 2 + 1) / (2 * y)) • KaehlerDifferential.D k L x)
    (h_dual_deriv : KaehlerDifferential.D k L τ =
      ((m : L) * τ / ((n : L) * (x + 1))) • KaehlerDifferential.D k L x)
    (O : ValuationSubring L) (hO : ∀ c : k, algebraMap k L c ∈ O) :
    (y * τ)⁻¹ • KaehlerDifferential.D k L x ∈ S (k := k) O := by
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
  by_cases h_k_bound_2 : τ⁻¹ ∈ O
  · rw [mul_inv, mul_comm, ← smul_smul]; exact smul_mem' h_k_bound_2 (elliptic_differential_in_smul_subring hP hy h_d_eq_eval O)
  have tau_eq_image : O.valuation τ < 1 := by
    have : 1 < O.valuation τ⁻¹ := not_le.mp (fun h => h_k_bound_2 ((O.valuation_le_one_iff _).mp h))
    rwa [map_inv₀, one_lt_inv₀ ((Valuation.pos_iff _).mpr g_nonzero_tau)] at this
  have subtype_injection : O.valuation (x + 1) < 1 := by
    have h1 : O.valuation τ ^ n = O.valuation (x + 1) ^ m := by
      rw [← map_pow, hτ, Algebra.smul_def, map_mul, valuation_on_algebraic_closure hO hc, one_mul, map_pow]
    rw [← pow_lt_one_iff hm.ne', ← h1, pow_lt_one_iff (by omega)]; exact tau_eq_image
  have phi_x_integral : x + 1 ∈ O := (O.valuation_le_one_iff _).mp subtype_injection.le
  have h_x_ne_zero : x ∈ O := by simpa using sub_mem phi_x_integral (one_mem O)
  have h_key_input : y ∈ O := alg_closed_sqrt_in_base (by
    rw [hP]; exact add_mem (add_mem (pow_mem h_x_ne_zero 3) h_x_ne_zero) (ofNat_mem O 2))
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_lt hmn
  have hq : O.valuation ((x + 1) ^ 2 - 3 * (x + 1) + 4) = 1 := by
    have h4 : O.valuation (4 : L) = 1 := by exact_mod_cast valuation_of_natural_is_one_kahler_differentials_and_valuations hO (N := 4) (by norm_num)
    rw [show (x + 1) ^ 2 - 3 * (x + 1) + 4 = 4 + (x + 1) * ((x + 1) - 3) by ring]
    exact valuation_unit_plus_small_eq_one h4 (valuation_small_times_ring_elem_lt_one subtype_injection (sub_mem phi_x_integral (ofNat_mem O 3)))
  have hρ : y / τ ∈ O := by
    have fiber_product_construction : (y / τ) ^ (2 * (2 * m + r + 1)) * (algebraMap k L c) ^ 2 =
        (x + 1) ^ (r + 1) * ((x + 1) ^ 2 - 3 * (x + 1) + 4) ^ (2 * m + r + 1) := by
      have hy2 : y ^ 2 = (x + 1) * ((x + 1) ^ 2 - 3 * (x + 1) + 4) := by rw [hP]; ring
      rw [Algebra.smul_def] at hτ
      rw [div_pow, pow_mul, pow_mul' τ, hy2, hτ, mul_pow, mul_pow]
      have hc' : algebraMap k L c ≠ 0 := by simpa using hc
      field_simp
      ring
    apply (O.valuation_le_one_iff _).mp
    have := congrArg O.valuation fiber_product_construction
    rw [map_mul, map_pow, map_pow, valuation_on_algebraic_closure hO hc, one_pow, mul_one, map_mul, map_pow, map_pow,
      hq, one_pow, mul_one] at this
    rw [← pow_le_one_iff (n := 2 * (2 * m + r + 1)) (by omega), this]
    exact pow_le_one' subtype_injection.le _
  push_cast at h_dual_deriv
  have hNO : 2 * (m : L) + r + 1 ∈ O :=
    add_mem (add_mem (mul_mem (ofNat_mem O 2) (natCast_mem O m)) (natCast_mem O r)) (one_mem O)
  have hE : O.valuation (((r : L) + 1) * ((x + 1) ^ 2 - 3 * (x + 1) + 4) +
      (2 * (m : L) + r + 1) * (x + 1) * (2 * (x + 1) - 3)) = 1 := by
    have h4 : O.valuation (((4 * (r + 1) : ℕ) : L)) = 1 := valuation_of_natural_is_one_kahler_differentials_and_valuations hO (by omega)
    rw [show ((r : L) + 1) * ((x + 1) ^ 2 - 3 * (x + 1) + 4) +
        (2 * (m : L) + r + 1) * (x + 1) * (2 * (x + 1) - 3) = ((4 * (r + 1) : ℕ) : L) +
        (x + 1) * (((r : L) + 1) * ((x + 1) - 3) + (2 * (m : L) + r + 1) * (2 * (x + 1) - 3))
        by push_cast; ring]
    refine valuation_unit_plus_small_eq_one h4 (valuation_small_times_ring_elem_lt_one subtype_injection (add_mem (mul_mem (add_mem (natCast_mem O r) (one_mem O))
      (sub_mem phi_x_integral (ofNat_mem O 3))) (mul_mem hNO
        (sub_mem (mul_mem (ofNat_mem O 2) phi_x_integral) (ofNat_mem O 3)))))
  have h_e_eq_zero : ((r : L) + 1) * ((x + 1) ^ 2 - 3 * (x + 1) + 4) +
      (2 * (m : L) + r + 1) * (x + 1) * (2 * (x + 1) - 3) ≠ 0 := by
    intro h0; rw [h0, map_zero] at hE; exact zero_ne_one hE
  have hN : 2 * (m : L) + r + 1 ≠ 0 := by exact_mod_cast (by omega : 2 * m + r + 1 ≠ 0)
  have he : (y * τ)⁻¹ • KaehlerDifferential.D k L x = (2 * (2 * (m : L) + r + 1) /
      (((r : L) + 1) * ((x + 1) ^ 2 - 3 * (x + 1) + 4) +
        (2 * (m : L) + r + 1) * (x + 1) * (2 * (x + 1) - 3))) •
      KaehlerDifferential.D k L (y / τ) := by
    rw [Derivation.leibniz_div, h_d_eq_eval, h_dual_deriv]
    conv_lhs => rw [inverse_y_tau_expansion hP hy g_nonzero_tau hX hN h_e_eq_zero]
    module
  rw [he]
  exact gen_mem_span (by rw [div_eq_mul_inv]; exact mul_mem (mul_mem (ofNat_mem O 2) hNO) (inv_mem' hE))
    hρ

end hypothesis_chain_h_main

theorem hypothesis_chain_h_main : hypothesis_chain_h := by
  intro hF k L _ _ _ _ P τ c m n hC hP hx hc hm hmn hτ
  obtain ⟨x, y⟩ := P
  simp only [elliptic_curve_set, Set.mem_ofPred_eq] at hP
  simp only at hx hτ
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
  have : FiniteDimensional k (kaehler_differential_submodule_heights_valuations_kahler k L) := hF k L hC
  have hy : y ≠ 0 := by
    rintro rfl
    apply hx
    refine ⟨Polynomial.X ^ 3 + Polynomial.X + Polynomial.C 2, fun h => ?_, ?_⟩
    · have := congrArg (Polynomial.eval 0) h; simp at this
    · have h2 : algebraMap k L 2 = 2 := map_ofNat _ 2
      simp; linear_combination -hP + h2
  have hX : x + 1 ≠ 0 := by
    intro h0; apply hx
    rw [show x = algebraMap k L (-1) by rw [map_neg, map_one]; linear_combination h0]
    exact isAlgebraic_algebraMap _
  have g_nonzero_tau : τ ≠ 0 := by
    rintro rfl
    rw [zero_pow (by omega), Algebra.smul_def, eq_comm, mul_eq_zero] at hτ
    rcases hτ with h | h
    · exact hc (by simpa using h)
    · exact hX (pow_eq_zero_iff hm.ne' |>.mp h)
  have rep_zero_witness := hypothesis_chain_h_main.transcendental_kahler_nonzero k L hC x hx
  have h_d_eq_eval : KaehlerDifferential.D k L y =
      ((3 * x ^ 2 + 1) / (2 * y)) • KaehlerDifferential.D k L x := by
    apply hypothesis_chain_h_main.smul_eq_div_smul (mul_ne_zero two_ne_zero hy)
    have h := congrArg (KaehlerDifferential.D k L) hP
    have h2 : KaehlerDifferential.D k L (2 : L) = 0 := by
      simpa using (KaehlerDifferential.D k L).map_natCast 2
    rw [Derivation.leibniz_pow, map_add, map_add, Derivation.leibniz_pow, h2] at h
    norm_num at h
    linear_combination (norm := module) h
  have h_dual_deriv : KaehlerDifferential.D k L τ =
      ((m : L) * τ / ((n : L) * (x + 1))) • KaehlerDifferential.D k L x := by
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    have h := congrArg (KaehlerDifferential.D k L) hτ
    rw [Derivation.leibniz_pow, Derivation.map_smul, Derivation.leibniz_pow, map_add,
      Derivation.map_one_eq_zero, add_zero] at h
    simp only [Nat.add_sub_cancel] at h
    rw [← algebraMap_smul L c] at h
    have h2 : (((n' : L) + 1) * τ ^ n') • KaehlerDifferential.D k L τ =
        (algebraMap k L c * ((m' : L) + 1) * (x + 1) ^ m') • KaehlerDifferential.D k L x := by
      linear_combination (norm := module) h
    have quadratic_form_real_part_nonnegativity : ((n' : L) + 1) * τ ^ n' ≠ 0 :=
      mul_ne_zero (by exact_mod_cast n'.succ_ne_zero) (pow_ne_zero _ g_nonzero_tau)
    rw [hypothesis_chain_h_main.smul_eq_div_smul quadratic_form_real_part_nonnegativity h2]
    congr 1
    rw [Algebra.smul_def] at hτ
    have hn1 : (n' : L) + 1 ≠ 0 := by exact_mod_cast n'.succ_ne_zero
    push_cast
    field_simp
    linear_combination (-1) * hτ
  have image_membership_equiv : y⁻¹ • KaehlerDifferential.D k L x ∈ kaehler_differential_submodule_heights_valuations_kahler k L := by
    simp only [kaehler_differential_submodule_heights_valuations_kahler, Submodule.mem_iInf]
    exact fun O _ => hypothesis_chain_h_main.elliptic_differential_in_smul_subring hP hy h_d_eq_eval O
  have image_membership_annihilator_equiv : (y * τ)⁻¹ • KaehlerDifferential.D k L x ∈ kaehler_differential_submodule_heights_valuations_kahler k L := by
    simp only [kaehler_differential_submodule_heights_valuations_kahler, Submodule.mem_iInf]
    exact fun O hO => hypothesis_chain_h_main.elliptic_differential_with_tau_condition hP hy hX g_nonzero_tau hc hm hmn hτ h_d_eq_eval h_dual_deriv O hO
  have hli : LinearIndependent k ![(⟨_, image_membership_equiv⟩ : kaehler_differential_submodule_heights_valuations_kahler k L), ⟨_, image_membership_annihilator_equiv⟩] := by
    rw [LinearIndependent.pair_iff]
    intro a b hab
    have h := congrArg Subtype.val hab
    simp only [Submodule.coe_add, Submodule.coe_smul, Submodule.coe_zero] at h
    rw [← algebraMap_smul L a, ← algebraMap_smul L b, smul_smul, smul_smul, ← add_smul,
      smul_eq_zero] at h
    have h' : algebraMap k L a * τ + algebraMap k L b = 0 := by
      rcases h with h | h
      · field_simp at h; linear_combination h
      · exact absurd h rep_zero_witness
    by_cases ha : a = 0
    · subst ha
      simp only [map_zero, zero_mul, zero_add] at h'
      exact ⟨rfl, by simpa using h'⟩
    · exfalso; apply hx
      have ha' : algebraMap k L a ≠ 0 := by simpa using ha
      have obtain_result : τ = algebraMap k L (-b / a) := by
        rw [map_div₀, map_neg]; field_simp; linear_combination h'
      have house_pow_le_pow_house : (x + 1) ^ m = algebraMap k L (c⁻¹ * (-b / a) ^ n) := by
        have hc' : algebraMap k L c ≠ 0 := by simpa using hc
        rw [map_mul, map_pow, ← obtain_result, hτ, Algebra.smul_def, map_inv₀]; field_simp
      have h_analytic_at : IsAlgebraic k (x + 1) := IsAlgebraic.of_pow hm (house_pow_le_pow_house ▸ isAlgebraic_algebraMap _)
      simpa using h_analytic_at.sub (isAlgebraic_one (R := k))
  have := hli.fintype_card_le_finrank
  simpa [kaehler_differential_rank] using this

end bounded_height_framework.quartic_invariant_dependence_conjectures
