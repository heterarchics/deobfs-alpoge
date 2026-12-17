import Proofs.empty_module_29
import Proofs.primitive_root_unity
import Proofs.quadratic_fourier_lattice
import Proofs.twisted_pair_action
import Proofs.padic_unit_norm
import Proofs.padic_norm_integral_element
import Proofs.finite_aut_orbit_range
import Proofs.integral_lattice_valuation
import Proofs.theta_function_lattice_3
import Proofs.integral_closure_analytic
import Proofs.padic_algebraic_closure_map

namespace vanishing_ideal_cone_geometry.integral_lattice_valuation

open Complex ring_automorphism_lifting ring_automorphism_lifting.K galois_stabilizer_arithmetic Polynomial Matrix

theorem ring_hom_image_is_algebraic {q : ℕ} [Fact q.Prime] {R : Subring algebraic_closure_Q_galois_stabilizer_arithmetic} {F : Type} [Field F] [Algebra (ZMod q) F]
    (ρ : R →+* F) (x : R) : IsAlgebraic (ZMod q) (ρ x) := by
  obtain ⟨p, p0, hp⟩ : IsAlgebraic ℤ (x : algebraic_closure_Q_galois_stabilizer_arithmetic) :=
    (IsFractionRing.isAlgebraic_iff ℤ ℚ algebraic_closure_Q_galois_stabilizer_arithmetic).2 ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic _)
  have h1 : aeval (x : algebraic_closure_Q_galois_stabilizer_arithmetic) p.primPart = 0 := by
    rw [p.eq_C_content_mul_primPart, map_mul, aeval_C, mul_eq_zero] at hp
    refine hp.resolve_left ?_
    simpa [content_eq_zero_iff] using p0
  have h2 : aeval x p.primPart = 0 := Subtype.val_injective
    ((aeval_algHom_apply R.subtype.toIntAlgHom x _).symm.trans h1)
  refine ⟨p.primPart.map (algebraMap ℤ (ZMod q)), fun k => ?_, ?_⟩
  · have := p.isPrimitive_primPart (q : ℤ) ((C_dvd_iff_dvd_coeff _ _).2 fun i => by
      have := congrArg (coeff · i) k
      simp only [coeff_map, eq_intCast, coeff_zero] at this
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 this)
    exact (Nat.prime_iff_prime_int.1 Fact.out).not_isUnit this
  · have := aeval_algHom_apply ρ.toIntAlgHom x p.primPart
    rw [h2, map_zero] at this
    rw [aeval_map_algebraMap]
    exact this

theorem valuation_subring_surjective_integral_lattice_valuation {q : ℕ} [Fact q.Prime] {F : Type} [Field F] [Algebra (ZMod q) F]
    (e : integral_closure_of_integers_in_algebraic_closure →+* F) {y : F} (alg_independent_y : IsIntegral (ZMod q) y) : ∃ x, e x = y := by
  obtain ⟨p, h1, -, h2⟩ := lifts_and_natDegree_eq_and_monic
    ((mem_lifts (f := Int.castRingHom (ZMod q)) _).2
      (map_surjective _ (ZMod.ringHom_surjective _) _)) (minpoly.monic alg_independent_y)
  have sp : (p.map (Int.castRingHom integral_closure_of_integers_in_algebraic_closure)).Splits := by
    refine Splits.of_splits_map_of_injective (i := algebraMap integral_closure_of_integers_in_algebraic_closure algebraic_closure_Q_galois_stabilizer_arithmetic) Subtype.val_injective
      (IsAlgClosed.splits _) fun a ha => ⟨⟨a, p, h2, ?_⟩, rfl⟩
    have := (mem_roots'.1 ha).2
    rwa [Polynomial.map_map, IsRoot, eval_map, RingHom.ext_int (RingHom.comp _ _)
      (algebraMap ℤ algebraic_closure_Q_galois_stabilizer_arithmetic)] at this
  have root_of_mapped_polynomial : ((p.map (Int.castRingHom integral_closure_of_integers_in_algebraic_closure)).map e).IsRoot y := by
    have := minpoly.aeval (ZMod q) y
    rw [← h1, aeval_def, eval₂_map] at this
    rwa [Polynomial.map_map, IsRoot, eval_map, RingHom.ext_int (RingHom.comp _ _)
      ((algebraMap (ZMod q) F).comp (Int.castRingHom _))]
  have ne := ((h2.map (Int.castRingHom integral_closure_of_integers_in_algebraic_closure)).map e).ne_zero
  rw [← mem_roots ne, sp.roots_map_of_ne_zero ne, Multiset.mem_map] at root_of_mapped_polynomial
  exact root_of_mapped_polynomial.imp fun _ h => h.2

theorem var_selector {q : ℕ} [Fact q.Prime] (ε : algebraic_closure_Q_galois_stabilizer_arithmetic →+* PadicAlgCl q) : ∃ (R : Subring algebraic_closure_Q_galois_stabilizer_arithmetic) (F : Type)
    (_ : Field F) (_ : IsAlgClosed F) (_ : CharP F q) (ρ : R →+* F) (e : integral_closure_of_integers_in_algebraic_closure →+* F),
    (∀ x, x ∈ R ↔ ‖ε x‖ ≤ 1) ∧ (∀ x : R, ρ x = 0 ↔ ‖ε x‖ < 1) ∧ Function.Surjective e := by
  obtain ⟨R, F, _, _, _, ρ, hR, hρ⟩ := prime_ideal_algebraic_closure.var_selector ε
  let _ : Algebra (ZMod q) F := ZMod.algebra F q
  let F' := algebraicClosure (ZMod q) F
  have : IsAlgClosed F' := IsAlgClosure.isAlgClosed (ZMod q)
  have : CharP F' q := charP_of_injective_algebraMap (algebraMap (ZMod q) F').injective q
  let ρ' : R →+* F' := ρ.codRestrict F' fun x => mem_algebraicClosure_iff.2 (ring_hom_image_is_algebraic ρ x)
  let e₀ : integral_closure_of_integers_in_algebraic_closure →+* R := (algebraMap integral_closure_of_integers_in_algebraic_closure algebraic_closure_Q_galois_stabilizer_arithmetic).codRestrict R fun x =>
    (hR _).2 (padic_norm_roots_of_unity.norm_of_integral_le_one (map_isIntegral_int ε x.2))
  exact ⟨R, F', inferInstance, inferInstance, inferInstance, ρ', ρ'.comp e₀, hR,
    fun x => Subtype.ext_iff.trans (hρ x), fun y =>
      valuation_subring_surjective_integral_lattice_valuation (q := q) _ (Algebra.IsIntegral.isIntegral y)⟩

section
variable {n : Type}

variable [Fintype n]

end

variable {σ : RingAut ℂ} {M : ℕ}
end vanishing_ideal_cone_geometry.integral_lattice_valuation
