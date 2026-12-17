import Proofs.field_valuation_structure

noncomputable section

namespace bounded_height_framework.smooth_proper_integral_curve

open height_bound_conjectures_2

namespace twisted_derivative_kahler_differential

open Polynomial Polynomial.Bivariate

def twisted_derivative {k : Type} [Field k] (g : k[X][X]) : k[X][X] := swap (derivative (swap g))

variable {k K : Type} [Field k] [Field K] [Algebra k K]

lemma twisted_derivative_additive (a b : k[X][X]) : twisted_derivative (a + b) = twisted_derivative a + twisted_derivative b := by
  simp only [twisted_derivative, map_add]

lemma twisted_derivative_leibniz (a b : k[X][X]) : twisted_derivative (a * b) = a * twisted_derivative b + twisted_derivative a * b := by
  simp only [twisted_derivative, map_mul, derivative_mul, map_add, swap_swap_apply]
  ring

lemma chain_rule_aeval_twisted_derivative_kahler_differential (g : k[X][X]) (h : k[X]) :
    derivative (aeval g h) = aeval g (derivative h) * derivative g := by
  induction h using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq, add_mul]
  | monomial n c =>
    simp only [aeval_monomial, derivative_monomial, Polynomial.algebraMap_apply, derivative_mul,
      derivative_C, zero_mul, zero_add, derivative_pow, map_mul, map_natCast]
    ring

lemma twisted_derivative_aeval (g : k[X][X]) (h : k[X]) : twisted_derivative (aeval g h) = aeval g (derivative h) * twisted_derivative g := by
  simp only [twisted_derivative, ← Polynomial.aeval_algHom_apply, chain_rule_aeval_twisted_derivative_kahler_differential, map_mul, swap_swap_apply]

lemma aevalAeval_monomial_twisted_derivative_kahler_differential (t x : K) (n : ℕ) (p : k[X]) :
    aevalAeval t x (monomial n p) = aeval t p * x ^ n := by
  rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, aevalAeval_C, aevalAeval_Y]

lemma twisted_derivative_monomial (n : ℕ) (p : k[X]) : twisted_derivative (monomial n p) = monomial n (derivative p) := by
  simp only [twisted_derivative, swap_monomial, derivative_mul, derivative_C, mul_zero, add_zero, derivative_map,
    map_mul, swap_map_C, swap_C, Polynomial.map_pow, map_X, C_mul_X_pow_eq_monomial]

lemma kaehler_differential_two_var_poly (t x : K) (g : k[X][X]) :
    KaehlerDifferential.D k K (aevalAeval t x g) =
      aevalAeval t x (derivative g) • KaehlerDifferential.D k K x +
        aevalAeval t x (twisted_derivative g) • KaehlerDifferential.D k K t := by
  induction g using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, twisted_derivative_additive, hp, hq, add_smul]
    abel
  | monomial n p =>
    rw [aevalAeval_monomial_twisted_derivative_kahler_differential, twisted_derivative_monomial, aevalAeval_monomial_twisted_derivative_kahler_differential, derivative_monomial,
      aevalAeval_monomial_twisted_derivative_kahler_differential, Derivation.leibniz, Derivation.leibniz_pow, Derivation.map_aeval]
    simp only [map_mul, map_natCast, smul_smul, ← Nat.cast_smul_eq_nsmul K]
    rw [mul_assoc (aeval t p), mul_comm (x ^ n)]

end twisted_derivative_kahler_differential

namespace twisted_derivative_kahler_differential

open Polynomial Polynomial.Bivariate IntermediateField

variable {k K : Type} [Field k] [Field K] [Algebra k K]

lemma aevalAeval_in_adjoin (t x : K) (g : k[X][X]) :
    aevalAeval t x g ∈ Algebra.adjoin k ({t, x} : Set K) := by
  induction g using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | monomial n p =>
    rw [aevalAeval_monomial_twisted_derivative_kahler_differential]
    refine mul_mem ?_ (pow_mem (Algebra.subset_adjoin (by simp)) _)
    exact Algebra.adjoin_mono (by simp) (Polynomial.aeval_mem_adjoin_singleton k t)

lemma adjoin_two_elements_is_aevalAeval (t x a : K) (ha : a ∈ Algebra.adjoin k ({t, x} : Set K)) :
    ∃ g : k[X][X], aevalAeval t x g = a := by
  induction ha using Algebra.adjoin_induction with
  | mem y hy =>
    rcases hy with rfl | hy
    · exact ⟨C (Polynomial.X : k[X]), aevalAeval_X _ _⟩
    · rw [Set.mem_singleton_iff] at hy
      exact ⟨Polynomial.X, by rw [aevalAeval_Y, hy]⟩
  | algebraMap c => exact ⟨algebraMap k _ c, AlgHom.commutes _ _⟩
  | add a b _ _ ha hb =>
    obtain ⟨g, rfl⟩ := ha
    obtain ⟨h, rfl⟩ := hb
    exact ⟨g + h, map_add _ _ _⟩
  | mul a b _ _ ha hb =>
    obtain ⟨g, rfl⟩ := ha
    obtain ⟨h, rfl⟩ := hb
    exact ⟨g * h, map_mul _ _ _⟩

lemma adjoin_shift_by_element (t x : K) (W : ValuationSubring K) (hW : ∀ c : k, algebraMap k K c ∈ W)
    (ht : t ∈ W) (hx : x ∈ W) (a : K) (ha : a ∈ Algebra.adjoin k ({t, x} : Set K)) : a ∈ W := by
  induction ha using Algebra.adjoin_induction with
  | mem y hy =>
    rcases hy with rfl | hy
    · exact ht
    · rw [Set.mem_singleton_iff] at hy
      exact hy ▸ hx
  | algebraMap c => exact hW c
  | add a b _ _ ha hb => exact add_mem ha hb
  | mul a b _ _ ha hb => exact mul_mem ha hb

lemma adjoin_t_x_is_top_under_local_condition (t x : K) (W : ValuationSubring K)
    (hloc : ∀ y ∈ W, ∃ u ∈ Algebra.adjoin k ({t, x} : Set K), W.valuation u = 1 ∧
      u * y ∈ Algebra.adjoin k ({t, x} : Set K)) :
    IntermediateField.adjoin k⟮t⟯ {x} = ⊤ := by
  set E := IntermediateField.adjoin k⟮t⟯ {x}
  have hA : ∀ a ∈ Algebra.adjoin k ({t, x} : Set K), a ∈ E := by
    intro a ha
    induction ha using Algebra.adjoin_induction with
    | mem y hy =>
      rcases hy with rfl | hy
      · have := E.algebraMap_mem (AdjoinSimple.gen k y)
        rwa [AdjoinSimple.algebraMap_gen] at this
      · rw [Set.mem_singleton_iff] at hy
        exact hy ▸ IntermediateField.mem_adjoin_simple_self _ _
    | algebraMap c =>
      rw [IsScalarTower.algebraMap_apply k k⟮t⟯ K]
      exact E.algebraMap_mem _
    | add a b _ _ ha hb => exact add_mem ha hb
    | mul a b _ _ ha hb => exact mul_mem ha hb
  have hW : ∀ y ∈ W, y ∈ E := by
    intro y hy
    obtain ⟨u, hu, boolean_component_weight, huy⟩ := hloc y hy
    have hu0 : u ≠ 0 := by
      rintro rfl
      simp at boolean_component_weight
    have : y = u * y / u := by field_simp
    rw [this]
    exact div_mem (hA _ huy) (hA _ hu)
  rw [eq_top_iff]
  intro y _
  rcases W.mem_or_inv_mem y with h | h
  · exact hW y h
  · simpa using inv_mem (hW _ h)

end twisted_derivative_kahler_differential

namespace twisted_derivative_kahler_differential

open Polynomial Polynomial.Bivariate IntermediateField

variable {k K : Type} [Field k] [Field K] [Algebra k K]

lemma low (t x : K) (pred_trace : Transcendental k t) [FiniteDimensional k⟮t⟯ K]
    (htop : IntermediateField.adjoin k⟮t⟯ {x} = ⊤) (r : k[X][X])
    (hr : r.natDegree < Module.finrank k⟮t⟯ K) (h0 : aevalAeval t x r = 0) : r = 0 := by
  set ρ : k[X] →+* k⟮t⟯ := (aeval (AdjoinSimple.gen k t)).toRingHom
  have hρ : ∀ a, algebraMap k⟮t⟯ K (ρ a) = aeval t a := fun a => by
    simp only [ρ, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ← aeval_algebraMap_apply,
      AdjoinSimple.algebraMap_gen]
  have hinj : Function.Injective ρ := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    by_contra kernel_nonzero
    apply pred_trace
    exact ⟨a, kernel_nonzero, by rw [← hρ, ha, map_zero]⟩
  have heval : ∀ r : k[X][X], aeval x (r.map ρ) = aevalAeval t x r := by
    intro r
    induction r using Polynomial.induction_on' with
    | add p q hp hq => rw [Polynomial.map_add, map_add, map_add, hp, hq]
    | monomial n p => rw [Polynomial.map_monomial, aeval_monomial, aevalAeval_monomial_twisted_derivative_kahler_differential, hρ]
  have hint : IsIntegral k⟮t⟯ x := IsIntegral.of_finite _ _
  have total_coeff_degree : (minpoly k⟮t⟯ x).natDegree = Module.finrank k⟮t⟯ K := by
    rw [← IntermediateField.adjoin.finrank hint, htop, IntermediateField.finrank_top']
  apply Polynomial.map_injective ρ hinj
  rw [Polynomial.map_zero]
  by_contra kernel_nonzero
  have h1 := minpoly.degree_le_of_ne_zero k⟮t⟯ x kernel_nonzero (by rw [heval, h0])
  have h2 := Polynomial.natDegree_le_natDegree h1
  have h3 : (r.map ρ).natDegree ≤ r.natDegree := Polynomial.natDegree_map_le
  omega

lemma psi_bot_comap (t x : K) (f : k[X][X]) (h_nat_degree_bound : f.Monic) (rational_in_zmultiples_implies_zero : aevalAeval t x f = 0) (hf1 : f ≠ 1)
    (ideal_restriction_norm_bound : ∀ r : k[X][X], r.natDegree < f.natDegree → aevalAeval t x r = 0 → r = 0)
    (e : k[X][X]) (he : aevalAeval t x e = 0) : ∃ q, e = f * q := by
  refine ⟨e /ₘ f, ?_⟩
  have hsum := modByMonic_add_div e f
  have hm : e %ₘ f = 0 := by
    refine ideal_restriction_norm_bound _ (natDegree_modByMonic_lt e h_nat_degree_bound hf1) ?_
    have h := congrArg (aevalAeval t x) hsum
    rwa [map_add, map_mul, he, rational_in_zmultiples_implies_zero, zero_mul, add_zero] at h
  rw [hm, zero_add] at hsum
  exact hsum.symm

end twisted_derivative_kahler_differential

namespace twisted_derivative_kahler_differential

open Polynomial Polynomial.Bivariate IntermediateField

variable {k K : Type} [Field k] [Field K] [Algebra k K]

lemma algebra_is_smooth [PerfectField k] (t x : K) (W : ValuationSubring K) (f : k[X][X])
    (hW : ∀ c : k, algebraMap k K c ∈ W) (ht : t ∈ W) (hx : x ∈ W)
    (rational_in_zmultiples_implies_zero : aevalAeval t x f = 0)
    (existence_of_differentiable_determinant_function : ∀ e, aevalAeval t x e = 0 → ∃ q, e = f * q)
    (hloc : ∀ y ∈ W, ∃ u ∈ Algebra.adjoin k ({t, x} : Set K), W.valuation u = 1 ∧
      u * y ∈ Algebra.adjoin k ({t, x} : Set K))
    [IsDiscreteValuationRing W]
    (hball : ∀ τ : K, (∀ g, g ∈ valuation_ideal_span k W τ ↔ W.valuation g ≤ W.valuation τ) ∧
      (τ ≠ 0 → FiniteDimensional k (bounded_height_framework.smooth_proper_integral_curve.Quot (valuation_ideal_span k W 1) (valuation_ideal_span k W τ))))
    (hF : W.valuation (aevalAeval t x (derivative f)) < 1)
    (hG : W.valuation (aevalAeval t x (twisted_derivative f)) < 1) : False := by
  classical
  set φ := aevalAeval (R := k) t x with hφ
  have h_image_in_nhds : ∀ g, φ g ∈ W := fun g => adjoin_shift_by_element t x W hW ht hx _ (aevalAeval_in_adjoin t x g)
  let cod_restricted_hom : k[X][X] →+* W := φ.toRingHom.codRestrict W.toSubring (fun g => h_image_in_nhds g)
  let ψ : k[X][X] →+* IsLocalRing.ResidueField W := (IsLocalRing.residue W).comp cod_restricted_hom
  have psi_zero_eq : ∀ g, ψ g = 0 ↔ W.valuation (φ g) < 1 := by
    intro g
    exact (IsLocalRing.residue_eq_zero_iff _).trans (W.valuation_lt_one_iff _)
  let δ : IsLocalRing.ResidueField W → IsLocalRing.ResidueField W → k[X][X] →
      IsLocalRing.ResidueField W := fun α β g => α * ψ (twisted_derivative g) + β * ψ (derivative g)
  have h_delta_multiplicative : ∀ α β a b, δ α β (a * b) = ψ a * δ α β b + ψ b * δ α β a := by
    intro α β a b
    simp only [δ, twisted_derivative_leibniz, derivative_mul, map_add, map_mul]
    ring
  have h_delta_4 : ∀ α β a b, δ α β (a - b) = δ α β a - δ α β b := by
    intro α β a b
    simp only [δ, twisted_derivative, map_sub]
    ring
  have delta_derivative_identity : ∀ α β g (p : k[X]), δ α β (aeval g p) = ψ (aeval g (derivative p)) * δ α β g := by
    intro α β g p
    simp only [δ, twisted_derivative_aeval, chain_rule_aeval_twisted_derivative_kahler_differential, map_mul]
    ring
  have delta_extending : ∀ α β, δ α β f = 0 := by
    intro α β
    simp only [δ]
    rw [(psi_zero_eq _).2 hG, (psi_zero_eq _).2 hF]
    ring
  have h_const : ψ f = 0 := (psi_zero_eq f).2 (by rw [rational_in_zmultiples_implies_zero, map_zero]; exact zero_lt_one)
  have delta_vanishing : ∀ α β e, φ e = 0 → δ α β e = 0 := by
    intro α β e he
    obtain ⟨q, rfl⟩ := existence_of_differentiable_determinant_function e he
    rw [h_delta_multiplicative, delta_extending, h_const]
    ring
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible W
  obtain ⟨u, hu, huv, h_local_bound_2⟩ := hloc (ϖ : K) ϖ.2
  obtain ⟨π, hπ⟩ := adjoin_two_elements_is_aevalAeval t x _ h_local_bound_2
  have hiff_2 : u ∈ W := adjoin_shift_by_element t x W hW ht hx u hu
  have unit_valuation : IsUnit (⟨u, hiff_2⟩ : W) := (W.valuation_eq_one_iff _).2 huv
  have h_irreducible_exists : Irreducible (cod_restricted_hom π) := by
    have : cod_restricted_hom π = ⟨u, hiff_2⟩ * ϖ := Subtype.ext hπ
    rw [this]
    exact (irreducible_isUnit_mul unit_valuation).2 hϖ
  have h_psi_ne_zero_2 : ψ π = 0 :=
    (IsLocalRing.residue_eq_zero_iff _).2 ((IsLocalRing.mem_maximalIdeal _).2 h_irreducible_exists.not_isUnit)
  have h_m_sq_delta_le : ∀ α β, δ α β π = 0 → ∀ e, ψ e = 0 → δ α β e = 0 := by
    intro α β pi_ne_zero_2 e he
    have hmem : cod_restricted_hom e ∈ IsLocalRing.maximalIdeal W := (IsLocalRing.residue_eq_zero_iff _).1 he
    rw [h_irreducible_exists.maximalIdeal_eq, Ideal.mem_span_singleton'] at hmem
    obtain ⟨w, hw⟩ := hmem
    obtain ⟨v, boolean_component_weight, h_mul_self_sqrt, hvw⟩ := hloc (w : K) w.2
    obtain ⟨ũ, h_lift_3⟩ := adjoin_two_elements_is_aevalAeval t x v boolean_component_weight
    obtain ⟨ã, uniformizer_exists⟩ := adjoin_two_elements_is_aevalAeval t x _ hvw
    have h_forall_a : φ (ũ * e - π * ã) = 0 := by
      have hw' : (w : K) * φ π = φ e := congrArg Subtype.val hw
      rw [map_sub, map_mul, map_mul, h_lift_3, uniformizer_exists, ← hw']
      ring
    have h1 := delta_vanishing α β _ h_forall_a
    rw [h_delta_4, h_delta_multiplicative, h_delta_multiplicative, he, h_psi_ne_zero_2, pi_ne_zero_2] at h1
    have kernel_nonzero : ψ ũ ≠ 0 := by
      refine (IsLocalRing.residue_ne_zero_iff_isUnit _).2 ((W.valuation_eq_one_iff _).2 ?_)
      show W.valuation (φ ũ) = 1
      rw [h_lift_3]
      exact h_mul_self_sqrt
    have h2 : ψ ũ * δ α β e = 0 := by
      rw [← h1]
      ring
    exact (mul_eq_zero.1 h2).resolve_left kernel_nonzero
  let _ : Algebra k (IsLocalRing.ResidueField W) := (ψ.comp (algebraMap k k[X][X])).toAlgebra
  have h_psi_commutes : ∀ g (p : k[X]), ψ (aeval g p) = aeval (ψ g) p := by
    intro g p
    rw [aeval_def, aeval_def, hom_eval₂]
    rfl
  have halg : ∀ g, IsAlgebraic k (ψ g) := by
    intro g
    set τ := φ π
    have g_nonzero_tau : τ ≠ 0 := fun h => h_irreducible_exists.ne_zero (Subtype.ext h)
    have hτ1 : W.valuation τ < 1 := (psi_zero_eq π).1 h_psi_ne_zero_2
    obtain ⟨hb1, -⟩ := hball 1
    obtain ⟨witt_map_poly_in_submodule, hfd⟩ := hball τ
    have := hfd g_nonzero_tau
    have hmem : ∀ p : k[X], aeval (φ g) p ∈ valuation_ideal_span k W 1 := by
      intro p
      rw [hb1, map_one, aeval_algHom_apply]
      exact (W.valuation_le_one_iff _).2 (h_image_in_nhds _)
    let L : k[X] →ₗ[k] bounded_height_framework.smooth_proper_integral_curve.Quot (valuation_ideal_span k W 1) (valuation_ideal_span k W τ) :=
      ((valuation_ideal_span k W τ).submoduleOf (valuation_ideal_span k W 1)).mkQ ∘ₗ
        LinearMap.codRestrict (valuation_ideal_span k W 1) (aeval (φ g)).toLinearMap hmem
    have hL : ¬ Function.Injective L := by
      intro hinj
      have := Module.Finite.of_injective L hinj
      have := Module.Finite.finite_basis (Polynomial.basisMonomials k)
      exact not_finite ℕ
    rw [injective_iff_map_eq_zero] at hL
    push Not at hL
    obtain ⟨p, hp, hp0⟩ := hL
    refine ⟨p, hp0, ?_⟩
    rw [← h_psi_commutes, psi_zero_eq, ← aeval_algHom_apply]
    have opaque_X_property_from_group_data : aeval (φ g) p ∈ valuation_ideal_span k W τ :=
      (Submodule.Quotient.mk_eq_zero _ (x := (⟨aeval (φ g) p, hmem p⟩ : valuation_ideal_span k W 1))).1 hp
    exact lt_of_le_of_lt ((witt_map_poly_in_submodule _).1 opaque_X_property_from_group_data) hτ1
  have hsep : ∀ α β, δ α β π = 0 → ∀ g, δ α β g = 0 := by
    intro α β pi_ne_zero_2 g
    have hint := (halg g).isIntegral
    have hps : (minpoly k (ψ g)).Separable :=
      PerfectField.separable_of_irreducible (minpoly.irreducible hint)
    have hp0 : ψ (aeval g (minpoly k (ψ g))) = 0 := by
      rw [h_psi_commutes]
      exact minpoly.aeval k _
    have h1 := h_m_sq_delta_le α β pi_ne_zero_2 _ hp0
    rw [delta_derivative_identity, h_psi_commutes] at h1
    exact (mul_eq_zero.1 h1).resolve_left (hps.aeval_derivative_ne_zero (minpoly.aeval k _))
  have hCX : ∀ α β, δ α β (C Polynomial.X) = α := by
    intro α β
    simp [δ, twisted_derivative, swap_X]
  have hX : ∀ α β, δ α β Polynomial.X = β := by
    intro α β
    simp [δ, twisted_derivative, swap_Y]
  have h1 : δ (ψ (derivative π)) (-ψ (twisted_derivative π)) π = 0 := by
    simp only [δ]
    ring
  have hb : ψ (twisted_derivative π) = 0 := by
    have := hsep _ _ h1 Polynomial.X
    rw [hX] at this
    exact neg_eq_zero.1 this
  have h2 : δ 1 0 π = 0 := by
    simp only [δ]
    rw [hb]
    ring
  have h3 := hsep 1 0 h2 (C Polynomial.X)
  rw [hCX] at h3
  exact one_ne_zero h3

end twisted_derivative_kahler_differential

theorem twisted_derivative_kahler_differential : conjecture_algebraic_implies_derivative_criterion := by
  intro h_last_2 hPl k K _ _ _ _ h_prob t x W f height_one_spectrum_of_maximal hW h_local_bound_5 hxW h_nat_degree_bound total_coeff_degree rational_in_zmultiples_implies_zero hloc s
  classical
  obtain ⟨hfin, -, hbij⟩ := h_last_2 k K h_prob
  obtain ⟨-, -, -, h_jacobian_aeval⟩ := hPl k K h_prob
  obtain ⟨h_discrete_val_ring, hball⟩ := h_jacobian_aeval W hW
  have : FiniteDimensional (IntermediateField.adjoin k {t}) K := hfin t height_one_spectrum_of_maximal.1
  set F := Polynomial.aevalAeval t x (Polynomial.derivative f) with h_theta_zero_linear
  set G := Polynomial.aevalAeval t x (twisted_derivative_kahler_differential.twisted_derivative f) with h_zero
  have hrel : F • KaehlerDifferential.D k K x + G • KaehlerDifferential.D k K t = 0 := by
    rw [← twisted_derivative_kahler_differential.kaehler_differential_two_var_poly, rational_in_zmultiples_implies_zero, map_zero]
  have h_diff_det_2 : KaehlerDifferential.D k K t ≠ 0 := by
    intro h
    have := (hbij t height_one_spectrum_of_maximal).1 (a₁ := 1) (a₂ := 0) (by simp [h])
    exact one_ne_zero this
  have h_w_bound_4 := twisted_derivative_kahler_differential.adjoin_shift_by_element t x W hW h_local_bound_5 hxW
  have h_remaining_2 : F ∈ W := h_w_bound_4 _ (twisted_derivative_kahler_differential.aevalAeval_in_adjoin t x _)
  have h_dim_bound_2 : G ∈ W := h_w_bound_4 _ (twisted_derivative_kahler_differential.aevalAeval_in_adjoin t x _)
  have hf1 : f ≠ 1 := by
    rintro rfl
    simp at rational_in_zmultiples_implies_zero
  have htop := twisted_derivative_kahler_differential.adjoin_t_x_is_top_under_local_condition t x W hloc
  have existence_of_differentiable_determinant_function := twisted_derivative_kahler_differential.psi_bot_comap t x f h_nat_degree_bound rational_in_zmultiples_implies_zero hf1
    (fun r hr h0 => twisted_derivative_kahler_differential.low t x height_one_spectrum_of_maximal.1 htop r (total_coeff_degree ▸ hr) h0)
  have hsmooth : W ≠ ⊤ → ¬ (W.valuation F < 1 ∧ W.valuation G < 1) := by
    rintro kernel_nonzero ⟨h1, h2⟩
    have := (h_discrete_val_ring kernel_nonzero).1
    exact twisted_derivative_kahler_differential.algebra_is_smooth t x W f hW h_local_bound_5 hxW rational_in_zmultiples_implies_zero existence_of_differentiable_determinant_function hloc hball h1 h2
  have hz : W.valuation (0 : K) < 1 := by
    rw [map_zero]
    exact zero_lt_one
  constructor
  · intro hs
    by_cases w_ne_top : W = ⊤
    · rw [w_ne_top]
      exact ValuationSubring.mem_top _
    have hF0 : F ≠ 0 := by
      intro hF0
      rw [hF0, zero_smul, zero_add, smul_eq_zero] at hrel
      rcases hrel with h_min_spec | hD
      · exact hsmooth w_ne_top ⟨hF0 ▸ hz, h_min_spec ▸ hz⟩
      · exact h_diff_det_2 hD
    let ω := F⁻¹ • KaehlerDifferential.D k K t
    let N : Submodule k Ω[K⁄k] :=
      { carrier := {z | ∃ w ∈ W, z = w • ω}
        add_mem' := by
          rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
          exact ⟨a + b, add_mem ha hb, (add_smul _ _ _).symm⟩
        zero_mem' := ⟨0, zero_mem _, (zero_smul _ _).symm⟩
        smul_mem' := by
          rintro c _ ⟨a, ha, rfl⟩
          refine ⟨algebraMap k K c * a, mul_mem (hW c) ha, ?_⟩
          rw [← smul_smul, algebraMap_smul] }
    have h_cross_ratio : ∀ w ∈ W, ∀ z ∈ N, w • z ∈ N := by
      rintro w hw _ ⟨a, ha, rfl⟩
      exact ⟨w * a, mul_mem hw ha, smul_smul _ _ _⟩
    have hDA : ∀ a ∈ Algebra.adjoin k ({t, x} : Set K), KaehlerDifferential.D k K a ∈ N := by
      intro a ha
      induction ha using Algebra.adjoin_induction with
      | mem y hy =>
        rcases hy with rfl | hy
        · refine ⟨F, h_remaining_2, ?_⟩
          rw [smul_smul, mul_inv_cancel₀ hF0, one_smul]
        · rw [Set.mem_singleton_iff] at hy
          subst hy
          refine ⟨-G, neg_mem h_dim_bound_2, ?_⟩
          have h1 : F • KaehlerDifferential.D k K y = -(G • KaehlerDifferential.D k K t) :=
            eq_neg_of_add_eq_zero_left hrel
          calc KaehlerDifferential.D k K y
              = F⁻¹ • (F • KaehlerDifferential.D k K y) := by
                rw [smul_smul, inv_mul_cancel₀ hF0, one_smul]
            _ = -G • ω := by
                rw [h1, smul_neg, smul_smul, neg_smul, smul_smul, mul_comm]
      | algebraMap c => exact ⟨0, zero_mem _, by simp⟩
      | add a b _ _ ha hb => simpa using N.add_mem ha hb
      | mul a b ha' hb' ha hb =>
        rw [Derivation.leibniz]
        exact N.add_mem (h_cross_ratio a (h_w_bound_4 a ha') _ hb) (h_cross_ratio b (h_w_bound_4 b hb') _ ha)
    have h_bound_10 : ∀ u ∈ W, KaehlerDifferential.D k K u ∈ N := by
      intro u hu
      obtain ⟨a, ha, hav, hau⟩ := hloc u hu
      have ha0 : a ≠ 0 := by
        rintro rfl
        simp at hav
      have hai : a⁻¹ ∈ W := (W.valuation_le_one_iff _).1 (by rw [map_inv₀, hav, inv_one])
      have : KaehlerDifferential.D k K u = a⁻¹ • (KaehlerDifferential.D k K (a * u) -
          u • KaehlerDifferential.D k K a) := by
        rw [Derivation.leibniz, add_sub_cancel_right, smul_smul, inv_mul_cancel₀ ha0, one_smul]
      rw [this]
      exact h_cross_ratio _ hai _ (N.sub_mem (hDA _ hau) (h_cross_ratio u hu _ (hDA a ha)))
    have hle : kaehler_submodule_span_bounded_height_framework k (W : Set K) ≤ N := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨c, hc, u, hu, rfl⟩
      exact h_cross_ratio c hc _ (h_bound_10 u hu)
    obtain ⟨w, hw, h_eval_eq_6⟩ := hle hs
    have theta_series_eq : s = w * F⁻¹ := (hbij t height_one_spectrum_of_maximal).1 (by simp only; rw [h_eval_eq_6, smul_smul])
    rw [theta_series_eq, mul_assoc, inv_mul_cancel₀ hF0, mul_one]
    exact hw
  · intro hsF
    by_cases w_ne_top : W = ⊤
    · exact Submodule.subset_span ⟨s, by rw [w_ne_top]; exact ValuationSubring.mem_top _, t, h_local_bound_5, rfl⟩
    have hunit : ∀ z ∈ W, ¬ W.valuation z < 1 → z⁻¹ ∈ W ∧ z ≠ 0 := by
      intro z hz hlt
      have h1 : W.valuation z = 1 :=
        le_antisymm ((W.valuation_le_one_iff z).2 hz) (not_lt.1 hlt)
      refine ⟨(W.valuation_le_one_iff _).1 (by rw [map_inv₀, h1, inv_one]), ?_⟩
      rintro rfl
      simp at h1
    by_cases h_eval_factor : W.valuation F < 1
    · obtain ⟨coeff_zero_ne, h_min_spec⟩ := hunit G h_dim_bound_2 (fun h => hsmooth w_ne_top ⟨h_eval_factor, h⟩)
      have h1 : G • KaehlerDifferential.D k K t = -(F • KaehlerDifferential.D k K x) :=
        eq_neg_of_add_eq_zero_right hrel
      refine Submodule.subset_span ⟨-(s * F * G⁻¹), neg_mem (mul_mem hsF coeff_zero_ne), x, hxW, ?_⟩
      calc s • KaehlerDifferential.D k K t
          = (s * G⁻¹) • (G • KaehlerDifferential.D k K t) := by
            rw [smul_smul, mul_assoc, inv_mul_cancel₀ h_min_spec, mul_one]
        _ = _ := by
            rw [h1, smul_neg, smul_smul, neg_smul]
            congr 2
            ring
    · obtain ⟨hFi, hF0⟩ := hunit F h_remaining_2 h_eval_factor
      refine Submodule.subset_span ⟨s * F * F⁻¹, mul_mem hsF hFi, t, h_local_bound_5, ?_⟩
      rw [mul_assoc, mul_inv_cancel₀ hF0, mul_one]

end bounded_height_framework.smooth_proper_integral_curve
