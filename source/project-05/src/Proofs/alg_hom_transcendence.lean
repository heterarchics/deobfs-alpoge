module
public import Proofs.bivariate_poly_bijection
public import Proofs.valuation_approximation
public import Proofs.transcendental_evaluation
public import Proofs.aeval_composition_eval

@[expose] public section

noncomputable section
namespace bounded_height_framework.valid_construction.bivariate_transcendence_valuation
open Polynomial IntermediateField

namespace transcendental_evaluation_and_approximation

theorem aeval_alg_hom_compat {R A B : Type*} [CommSemiring R] [CommSemiring A] [CommSemiring B]
    [Algebra R A] [Algebra R B] (k : A →ₐ[R] B) (a b : A) (p : R[X][X]) :
    k (aevalAeval a b p) = aevalAeval (k a) (k b) p := by
  have : k.comp (aevalAeval a b) = aevalAeval (k a) (k b) := by
    apply (aevalAevalEquiv R B).symm.injective
    simp
  exact DFunLike.congr_fun this p

theorem element_outside_valuation_ring_is_transcendental {Ω : Type} [Field Ω] [Algebra E Ω] (O : ValuationSubring Ω)
    (hE : ∀ c : E, algebraMap E Ω c ∈ O) {x : Ω} (hx : x ∉ O) : Transcendental E x := by
  intro halg
  have hO : IsIntegral O x := by
    simpa using halg.isIntegral.map_of_comp_eq (T := O) ((algebraMap E Ω).codRestrict O hE)
      (RingHom.id Ω) (by ext; rfl)
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp hO
  exact hx (hy ▸ y.2)

theorem ring_hom_agree_on_adjoin {Ω : Type} [Field Ω] (f : lie_adjoint_and_bilinear_forms) (j k : E →+* Ω) (h : j (ι f) = k (ι f))
    (c : E) (hc : c ∈ ℚ⟮ι f⟯) : j c = k c := by
  have hle : (ℚ⟮ι f⟯).toSubfield ≤ j.eqLocusField k := by
    refine IntermediateField.adjoin_le_subfield (F := ℚ) (S := {ι f}) ?_ ?_
    · rintro _ ⟨q, rfl⟩
      change j _ = k _
      simp
    · simpa using h
  exact hle hc

theorem exists_nonneg_degree_factor_of_root {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω] (R : K[X][X]) (hR : R ≠ 0)
    (t w : Ω) (ht : t ≠ 0) (h : aevalAeval t w R = 0) :
    ∃ R' : K[X][X], ¬ C X ∣ R' ∧ aevalAeval t w R' = 0 := by
  have hp : Prime (C X : K[X][X]) := Polynomial.prime_C_iff.mpr Polynomial.prime_X
  obtain ⟨n, R', hR', rfl⟩ := WfDvdMonoid.max_power_factor' hR hp.not_isUnit
  refine ⟨R', hR', ?_⟩
  rw [map_mul, map_pow, aevalAeval_X] at h
  exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ ht)

end transcendental_evaluation_and_approximation

open transcendental_evaluation_and_approximation in
theorem algHom_aeval_bundle : transcendental_evaluation_and_approximation := by
  intro f φ hm hd hφ Ω _ _ _ _ O x ρ hE hx hρ
  have hxE : Transcendental E x := element_outside_valuation_ring_is_transcendental O hE hx
  have hinj := aeval_injective_transcendental f hd x ρ hxE hρ
  let j : E →+* Ω := IsFractionRing.lift (g := (aevalAeval (R := ℚ) x ρ).toRingHom) hinj
  have hj : ∀ g, j (ι g) = aevalAeval x ρ g := fun g => IsFractionRing.lift_algebraMap _ _
  have h_s_lt_j_plus_l : ∀ c ∈ ℚ⟮ι f⟯, j c = algebraMap E Ω c :=
    ring_hom_agree_on_adjoin f j (algebraMap E Ω) (by rw [hj, hρ])
  have h_j_single : j (ι (C X)) = x := by rw [hj, aevalAeval_X]
  have h_extra_32 : valuation_ring_contains_adjoin f (O.comap j) := by
    refine ⟨fun c hc => ?_, ?_⟩
    · rw [ValuationSubring.mem_comap, h_s_lt_j_plus_l c hc]; exact hE c
    · rw [ValuationSubring.mem_comap, h_j_single]; exact hx
  have hw : aevalAeval x ρ φ / x ∈ O := by
    have := hφ _ h_extra_32
    rwa [ValuationSubring.mem_comap, map_div₀, hj, h_j_single] at this
  obtain ⟨R, r_nonneg, hR⟩ := exists_nonzero_aeval_annihilator f φ hm hd
  let j_invariant_from_period_pair : E →ₐ[ℚ⟮ι f⟯] Ω := { j with commutes' := fun c => h_s_lt_j_plus_l c c.2 }
  have ball_mem : aevalAeval x⁻¹ (aevalAeval x ρ φ / x) R = 0 := by
    have := congrArg j_invariant_from_period_pair hR
    have h1 : j_invariant_from_period_pair (ι (C X))⁻¹ = x⁻¹ := by
      change j _ = _
      rw [map_inv₀, h_j_single]
    have h2 : j_invariant_from_period_pair (ι φ / ι (C X)) = aevalAeval x ρ φ / x := by
      change j _ = _
      rw [map_div₀, hj, h_j_single]
    rwa [map_zero, aeval_alg_hom_compat, h1, h2] at this
  have hx1 : 1 < O.valuation x := by
    rw [← not_le, ValuationSubring.valuation_le_one_iff]; exact hx
  have hx0 : x ≠ 0 := fun h => hx (h ▸ O.zero_mem)
  obtain ⟨R', hR', h_r_ne_zero_2⟩ := exists_nonneg_degree_factor_of_root R r_nonneg x⁻¹ _ (inv_ne_zero hx0) ball_mem
  have ht : O.valuation x⁻¹ < 1 := by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ hx1
  exact approx_root_algebraic (K := ℚ⟮ι f⟯) O (fun c => hE c) x⁻¹ _ ht hw R' hR' h_r_ne_zero_2

end bounded_height_framework.valid_construction.bivariate_transcendence_valuation
