module

public import Proofs.bivariate_root_counting
public import Mathlib.RingTheory.Valuation.LocalSubring
public import Mathlib.RingTheory.DiscreteValuationRing.TFAE
public import Mathlib.RingTheory.Polynomial.GaussLemma
public import Mathlib.FieldTheory.Minpoly.Field
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

@[expose] public section

noncomputable section
namespace bounded_height_framework.valuation_transcendence_main
namespace bivariate_polynomial_divisibility
open Polynomial IntermediateField Module

variable {F K : Type} [Field F] [Field K] [Algebra F K]

theorem primitive_poly_divisibility {G q : F[X][X]} {t y : K} (hG : valuation_height_bounds_4.heights_valuations_kahler.entropy_axioms_full G t y)
    (hprim : G.IsPrimitive) (hq : q.eval₂ (aeval t).toRingHom y = 0) : G ∣ q := by
  classical
  let ι : F[X] →+* F⟮t⟯ := (aeval (AdjoinSimple.gen F t)).toRingHom
  let _ : Algebra F[X] F⟮t⟯ := ι.toAlgebra
  have hι : ∀ p : F[X], ((ι p : F⟮t⟯) : K) = aeval t p := fun p => by
    simp [ι]
  have hinj : Function.Injective ι := by
    intro p p' h
    exact (transcendental_iff_injective.1 hG.transcendental) (by
      simpa [hι] using congrArg Subtype.val h)
  have : FaithfulSMul F[X] F⟮t⟯ := (faithfulSMul_iff_algebraMap_injective _ _).2 hinj
  have : IsFractionRing F[X] F⟮t⟯ := IsFractionRing.of_field _ _ fun z => by
    obtain ⟨r, s, hrs⟩ := (mem_adjoin_simple_iff (F := F) (α := t) z.1).1 z.2
    exact ⟨r, s, Subtype.ext (by simp [RingHom.algebraMap_toAlgebra, hι, hrs])⟩
  have hcomp : (algebraMap F⟮t⟯ K).comp ι = (aeval t).toRingHom := RingHom.ext fun p => hι p
  have heval : ∀ p : F[X][X], aeval y (p.map ι) = p.eval₂ (aeval t).toRingHom y := fun p => by
    rw [aeval_def, eval₂_map, hcomp]
  have hfin : finrank F⟮t⟯ K = G.natDegree := hG.natDegree_eq.symm
  have : FiniteDimensional F⟮t⟯ K := Module.finite_of_finrank_pos (hfin ▸ hG.natDegree_pos)
  have hint : IsIntegral F⟮t⟯ y := .of_finite F⟮t⟯ y
  have htop : F⟮t⟯⟮y⟯ = ⊤ := by
    apply restrictScalars_injective F
    rw [adjoin_simple_adjoin_simple, restrictScalars_top]
    exact hG.adjoin_eq
  have total_coeff_degree : (minpoly F⟮t⟯ y).natDegree = (G.map ι).natDegree := by
    rw [← adjoin.finrank hint, htop, finrank_top', natDegree_map_eq_of_injective hinj, hfin]
  have exists_orthogonal_nilpotent_element : minpoly F⟮t⟯ y ∣ G.map ι := minpoly.dvd F⟮t⟯ y (by rw [heval]; exact hG.root)
  have hG' : G.map ι = C (G.map ι).leadingCoeff * minpoly F⟮t⟯ y :=
    eq_leadingCoeff_mul_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) exists_orthogonal_nilpotent_element total_coeff_degree.ge
  have hlc : (G.map ι).leadingCoeff ≠ 0 := by
    rw [Ne, leadingCoeff_eq_zero]
    intro h
    have := hG.natDegree_pos
    rw [← natDegree_map_eq_of_injective hinj, h, natDegree_zero] at this
    exact lt_irrefl 0 this
  apply hprim.dvd_of_fraction_map_dvd_fraction_map (K := F⟮t⟯)
  set c := (G.map ι).leadingCoeff
  obtain ⟨r, hr⟩ := minpoly.dvd F⟮t⟯ y (p := q.map ι) (by rw [heval]; exact hq)
  refine ⟨C c⁻¹ * r, ?_⟩
  change q.map ι = G.map ι * _
  rw [hr, hG']
  have : C c * C c⁻¹ = 1 := by
    rw [← C_mul, mul_inv_cancel₀ hlc, C_1]
  linear_combination (minpoly F⟮t⟯ y * r) * this.symm

theorem witt_expand_preimage (q : F[X][X]) (a b : F) : ∃ (s : F[X]) (w : F[X][X]),
    q = C (C (q.evalEval a b)) + C ((X - C a) * s) + (X - C (C b)) * w ∧
      w.evalEval a b = (derivative q).evalEval a b := by
  obtain ⟨w, hw⟩ := X_sub_C_dvd_sub_C_eval (p := q) (a := C b)
  obtain ⟨s, hs⟩ := X_sub_C_dvd_sub_C_eval (p := q.eval (C b)) (a := a)
  refine ⟨s, w, ?_, ?_⟩
  · have h1 : q.eval (C b) = C (q.evalEval a b) + (X - C a) * s := by
      rw [← hs, evalEval]; ring
    have h2 : q = C (q.eval (C b)) + (X - C (C b)) * w := by rw [← hw]; ring
    conv_lhs => rw [h2, h1]
    rw [C_add]
  · have hd := congrArg derivative hw
    rw [derivative_sub, derivative_C, sub_zero, derivative_mul, derivative_sub, derivative_X,
      derivative_C, sub_zero, one_mul] at hd
    rw [hd, evalEval, evalEval]
    simp

end bivariate_polynomial_divisibility

open Polynomial IntermediateField bivariate_polynomial_divisibility

theorem bivariate_taylor_expansion_instance : bivariate_polynomial_divisibility := by
  intro F K _ _ _ _ G t y _ hG hprim a b hab homogeneous_poly_deriv_at_zero
  classical
  let ψ : F[X][X] →+* K := eval₂RingHom (aeval t).toRingHom y
  have hψ : ∀ q, ψ q = q.eval₂ (aeval t).toRingHom y := fun _ => rfl
  let ε : F[X][X] →+* F := evalEvalRingHom a b
  have existence_of_differentiable_determinant_function : RingHom.ker ψ ≤ RingHom.ker ε := fun q hq => by
    obtain ⟨s, rfl⟩ := primitive_poly_divisibility hG hprim hq
    rw [RingHom.mem_ker, map_mul]
    simp [ε, hab]
  let A : Subring K := ψ.range
  let r : F[X][X] →+* A := ψ.rangeRestrict
  let φ : A →+* F :=
    (Ideal.Quotient.lift _ ε existence_of_differentiable_determinant_function).comp (RingHom.quotientKerEquivRange ψ).symm.toRingHom
  have hφ : ∀ q, φ (r q) = ε q := fun q => by
    have : (RingHom.quotientKerEquivRange ψ).symm (r q) = Ideal.Quotient.mk _ q :=
      (RingHom.quotientKerEquivRange ψ).symm_apply_eq.2 rfl
    change Ideal.Quotient.lift _ ε existence_of_differentiable_determinant_function ((RingHom.quotientKerEquivRange ψ).symm (r q)) = ε q
    rw [this]
    rfl
  have exp_nilpotent_intertiner : ∀ (q : F[X][X]) (e : F) (s : F[X]) (w : F[X][X]),
      q = C (C e) + C ((X - C a) * s) + (X - C (C b)) * w →
        ψ q = algebraMap F K e + (t - algebraMap F K a) * aeval t s + (y - algebraMap F K b) * ψ w := by
    rintro q e s w rfl
    simp [hψ, eval₂_add, eval₂_mul]
  let P : Ideal A := RingHom.ker φ
  have : P.IsPrime := RingHom.ker_isPrime φ
  have hAN : IsNoetherianRing A := isNoetherianRing_of_surjective _ _ r ψ.rangeRestrict_surjective
  let L : LocalSubring K := LocalSubring.ofPrime A P
  let ι : A →+* L.toSubring := algebraMap A L.toSubring
  have h_shift_integrality : IsNoetherianRing L.toSubring := IsLocalization.isNoetherianRing P.primeCompl _ hAN
  have hmax : P.map ι = IsLocalRing.maximalIdeal L.toSubring :=
    IsLocalization.AtPrime.map_eq_maximalIdeal P _
  have hP : ∀ q, r q ∈ P ↔ q.evalEval a b = 0 := fun q => by
    rw [RingHom.mem_ker, hφ]
    rfl
  have aeval_in_k0 : ∀ z ∈ P, ι z ∈ IsLocalRing.maximalIdeal L.toSubring := fun z hz =>
    hmax ▸ Ideal.mem_map_of_mem ι hz
  have hunit : ∀ z ∉ P, IsUnit (ι z) := fun z hz =>
    IsLocalization.map_units L.toSubring (⟨z, hz⟩ : P.primeCompl)
  let π : A := r (C X - C (C a))
  let σ : A := r (X - C (C b))
  have hπ : ((ι π : L.toSubring) : K) = t - algebraMap F K a := by
    change ψ (C X - C (C a)) = _
    simp [hψ]
  have hσ : ((ι σ : L.toSubring) : K) = y - algebraMap F K b := by
    change ψ (X - C (C b)) = _
    simp [hψ]
  have h_log_norm_eq : π ∈ P := (hP _).2 (by simp [evalEval_C])
  have h_witness_35 : σ ∈ P := (hP _).2 (by simp)
  have h_idx : ι π ∣ ι σ := by
    obtain ⟨s₀, w₀, hG₀, hw₀⟩ := witt_expand_preimage G a b
    rw [hab] at hG₀
    have hK := exp_nilpotent_intertiner G 0 s₀ w₀ hG₀
    rw [hψ, hG.root, map_zero, zero_add] at hK
    have h1 : ι σ * ι (r w₀) = ι π * (-ι (r (C s₀))) := by
      apply Subtype.ext
      simp only [Subring.coe_mul, Subring.coe_neg]
      rw [hπ, hσ]
      change _ * ψ w₀ = _ * -ψ (C s₀)
      rw [hψ (C s₀), eval₂_C]
      linear_combination -hK
    have hw : ¬ r w₀ ∈ P := by rw [hP, hw₀]; exact homogeneous_poly_deriv_at_zero
    exact ((hunit _ hw).dvd_mul_right).1 (h1 ▸ dvd_mul_right _ _)
  have hprinc : IsLocalRing.maximalIdeal L.toSubring = Ideal.span {ι π} := by
    apply le_antisymm
    · rw [← hmax, Ideal.map_le_iff_le_comap]
      intro z hz
      obtain ⟨q, rfl⟩ := ψ.rangeRestrict_surjective z
      obtain ⟨s, w, hq, -⟩ := witt_expand_preimage q a b
      have hε : q.evalEval a b = 0 := (hP q).1 hz
      have hK := exp_nilpotent_intertiner q _ s w hq
      rw [hε, map_zero, zero_add] at hK
      have : ι (r q) = ι π * ι (r (C s)) + ι σ * ι (r w) := by
        apply Subtype.ext
        simp only [Subring.coe_mul, Subring.coe_add]
        rw [hπ, hσ]
        change ψ q = _ * ψ (C s) + _ * ψ w
        rw [hK, hψ (C s), eval₂_C]
        rfl
      rw [Ideal.mem_comap, this, Ideal.mem_span_singleton]
      exact dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_left h_idx _)
    · rw [Ideal.span_le, Set.singleton_subset_iff]
      exact aeval_in_k0 π h_log_norm_eq
  have pi_ne_zero_2 : ι π ≠ 0 := by
    intro h
    have h' : t - algebraMap F K a = 0 := by rw [← hπ, h]; rfl
    exact hG.transcendental (by rw [sub_eq_zero.1 h']; exact isAlgebraic_algebraMap a)
  have bounded_integer_matrix_span : ¬ IsField L.toSubring := by
    rw [IsLocalRing.isField_iff_maximalIdeal_eq, hprinc, Ideal.span_singleton_eq_bot]
    exact pi_ne_zero_2
  have : ValuationRing L.toSubring :=
    ((IsDiscreteValuationRing.TFAE L.toSubring bounded_integer_matrix_span).out 5 2).mp
      (show Submodule.IsPrincipal (IsLocalRing.maximalIdeal L.toSubring) from ⟨⟨ι π, hprinc⟩⟩)
  obtain ⟨O, hle, hloc⟩ := L.exists_le_valuationSubring
  have a_jl_decomposition : ∀ z : A, (z : K) ∈ O := fun z => hle (LocalSubring.le_ofPrime A P z.2)
  have aeval_psi_eq_aeval_cone_gen : ∀ q, ψ q ∈ O := fun q => a_jl_decomposition (r q)
  have h_j_bound_2 : ∀ x : L.toSubring, x ∈ IsLocalRing.maximalIdeal L.toSubring → O.valuation (x : K) < 1 := by
    intro x hx
    have h_x_ne_zero : (x : K) ∈ O := hle x.2
    refine lt_of_le_of_ne ((O.valuation_le_one_iff _).2 h_x_ne_zero) fun h1 => hx ?_
    have hu : IsUnit (⟨x, h_x_ne_zero⟩ : O) := (O.valuation_eq_one_iff ⟨x, h_x_ne_zero⟩).2 h1
    exact (isUnit_map_iff (Subring.inclusion hle) x).1 hu
  have hinv : ∀ c : L.toSubring, ((c : K))⁻¹ ∈ O → ((c : K))⁻¹ ∈ L.toSubring := by
    intro c hc
    by_cases hc0 : (c : K) = 0
    · rw [hc0, inv_zero]
      exact zero_mem _
    have hu : IsUnit (Subring.inclusion hle c) :=
      IsUnit.of_mul_eq_one (⟨(c : K)⁻¹, hc⟩ : O.toLocalSubring.toSubring)
        (Subtype.ext (mul_inv_cancel₀ hc0))
    obtain ⟨u, hu'⟩ := (isUnit_map_iff (Subring.inclusion hle) c).1 hu
    have : ((c : K))⁻¹ = ((u⁻¹ : (L.toSubring)ˣ) : L.toSubring) := by
      rw [← hu']
      refine inv_eq_of_mul_eq_one_right ?_
      rw [← Subring.coe_mul, Units.mul_inv]
      rfl
    rw [this]
    exact Subtype.coe_prop _
  have hadj : ∀ z ∈ Algebra.adjoin F {t, y}, z ∈ A := by
    intro z hz
    let S : Subalgebra F K :=
      { A.toSubsemiring with algebraMap_mem' := fun c => show _ ∈ ψ.range from ⟨C (C c), by simp [hψ]⟩ }
    have hS : Algebra.adjoin F {t, y} ≤ S := Algebra.adjoin_le (by
      rintro _ (rfl | rfl)
      · exact show _ ∈ ψ.range from ⟨C X, by simp [hψ]⟩
      · exact show _ ∈ ψ.range from ⟨X, by simp [hψ]⟩)
    exact hS hz
  have h_extension_4 : ∀ x ∈ O, x ∈ L.toSubring := by
    intro x hx
    have hmem : x ∈ F⟮t, y⟯ := by
      rw [hG.adjoin_eq]
      trivial
    obtain ⟨p, hp, q, hq, rfl⟩ := mem_adjoin_iff_div.1 hmem
    let p' : L.toSubring := ι ⟨p, hadj p hp⟩
    let q' : L.toSubring := ι ⟨q, hadj q hq⟩
    by_cases zero_character_bounded_denominator : q = 0
    · rw [zero_character_bounded_denominator, div_zero]
      exact zero_mem _
    obtain ⟨c, hc | hc⟩ := ValuationRing.cond p' q'
    · have hc' : p * (c : K) = q := congrArg Subtype.val hc
      have hp0 : p ≠ 0 := by
        rintro rfl
        rw [zero_mul] at hc'
        exact zero_character_bounded_denominator hc'.symm
      have : p / q = ((c : K))⁻¹ := by rw [← hc', div_mul_cancel_left₀ hp0]
      rw [this] at hx ⊢
      exact hinv c hx
    · have hc' : q * (c : K) = p := congrArg Subtype.val hc
      rw [← hc', mul_div_cancel_left₀ _ zero_character_bounded_denominator]
      exact c.2
  refine ⟨O, ⟨fun c => ?_, fun z hz => ?_⟩, ?_, ?_, ?_, ?_⟩
  · simpa [hψ] using aeval_psi_eq_aeval_cone_gen (C (C c))
  · obtain ⟨⟨n, d⟩, hnd⟩ := IsLocalization.surj P.primeCompl (⟨z, h_extension_4 z hz⟩ : L.toSubring)
    have h_not_diff : (⟨z, h_extension_4 z hz⟩ : L.toSubring) * ι d = ι n := hnd
    have hd : φ d ≠ 0 := d.2
    refine ⟨φ n / φ d, ?_⟩
    let κ : A := r (C (C (φ n / φ d)))
    have h_kappa_2 : ((ι κ : L.toSubring) : K) = algebraMap F K (φ n / φ d) := by
      change ψ (C (C (φ n / φ d))) = _
      simp [hψ]
    have he : n - κ * d ∈ P := by
      change φ (n - κ * d) = 0
      rw [map_sub, map_mul, hφ, show ε (C (C (φ n / φ d))) = φ n / φ d from evalEval_CC _ _ _,
        div_mul_cancel₀ _ hd, sub_self]
    obtain ⟨u, hu⟩ := hunit d d.2
    have heq : (⟨z, h_extension_4 z hz⟩ : L.toSubring) - ι κ = ι (n - κ * d) * ↑u⁻¹ := by
      calc (⟨z, h_extension_4 z hz⟩ : L.toSubring) - ι κ
          = ((⟨z, h_extension_4 z hz⟩ : L.toSubring) - ι κ) * (ι d * ↑u⁻¹) := by
            rw [← hu, Units.mul_inv, mul_one]
        _ = ι (n - κ * d) * ↑u⁻¹ := by
            rw [map_sub, map_mul, ← h_not_diff]
            ring
    have hm : (⟨z, h_extension_4 z hz⟩ : L.toSubring) - ι κ ∈ IsLocalRing.maximalIdeal L.toSubring := by
      rw [heq]
      exact Ideal.mul_mem_right _ _ (aeval_in_k0 _ he)
    rw [← h_kappa_2]
    exact h_j_bound_2 _ hm
  · simpa [hψ] using aeval_psi_eq_aeval_cone_gen (C X)
  · simpa [hψ] using aeval_psi_eq_aeval_cone_gen X
  · rw [← hπ]
    exact h_j_bound_2 _ (aeval_in_k0 π h_log_norm_eq)
  · rw [← hσ]
    exact h_j_bound_2 _ (aeval_in_k0 σ h_witness_35)

end bounded_height_framework.valuation_transcendence_main
