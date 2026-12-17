import Proofs.prime_predicate_lift
import Proofs.valuation_subring_galois_descent

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.valuation_integral_closure_convergence.differential_matrix_data
open Matrix almost_complex_lattice_automorphic.arithmetic_galois_representation_data almost_complex_lattice_automorphic.valuation_frobenius_approximation almost_complex_lattice_automorphic.L
open matrix_degree_bounded (transcendental_witness multiplier_structure Eqv growth_param_conditions map_int_to_rat le_pow_base_bound transpose_2 toroidal_decomposition_data)

theorem den {V : ValuationSubring ℂ} {p : ℕ} (hp : p.Prime) (l : V.valuation p < 1) {a : ℂ} (m : a ∈ V) (h : IsAlgebraic ℚ a) :
    ∃ s, V.valuation s = 1 ∧ IsIntegral ℤ s ∧ IsIntegral ℤ (s * a) := by
  obtain ⟨f, f_i_nonzero, z⟩ := (IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2 h
  have z' := Polynomial.aeval_primPart_eq_zero f_i_nonzero z
  rw [Polynomial.aeval_eq_sum_range] at z'
  obtain ⟨s, -, u, i, j⟩ := cell_lifting_data.T.unit_avoidance_subset V (integralClosure ℤ ℂ).toSubring (fun a h => cell_lifting_data.T.integral_element_in_valuation_subring_valuation_galois_descent h V (intCast_mem V)) m _
    (fun i => (f.primPart.coeff i : ℂ)) (fun i => intCast_mem _ _) (by simpa using z') (by_contra fun n =>
      (Nat.prime_iff_prime_int.1 hp).not_unit (f.isPrimitive_primPart p ((Polynomial.C_dvd_iff_dvd_coeff _ _).2 fun i => by_contra fun d =>
        n ⟨i, Nat.lt_succ_of_le (Polynomial.le_natDegree_of_ne_zero fun e => d (e ▸ dvd_zero _)), not_dvd_implies_valuation_eq_one (v := ⟨V, l⟩) hp d⟩)))
  exact ⟨s, u, isIntegral_trans (A := integralClosure ℤ ℂ) _ i, isIntegral_trans (A := integralClosure ℤ ℂ) _ j⟩

theorem reduction_type_nonempty (property_N : matrix_quadratic_form_bounds.F.structural_axioms) : complex_matrix_G.valuation_ring_sigma_existence_approximate_eigen_valuation := fun p V hp l => by
  have := Fact.mk hp
  let G := Gal(algebraic_closure_Q_in_C/ℚ)
  let B := (integralClosure ℤ algebraic_closure_Q_in_C).toSubring
  have : IsInvariantSubring G B := ⟨fun g a ha => map_isIntegral_int g ha⟩
  letI : TopologicalSpace B := ⊥
  have : DiscreteTopology B := ⟨rfl⟩
  have : ContinuousSMul G B := continuousSMul_iff_stabilizer_isOpen.2 fun x => by
    convert stabilizer_isOpen_of_isIntegral (K := ℚ) x.1 using 1
    exact Set.ext fun g => Subtype.ext_iff
  let A := FixedPoints.subring B G
  have : Algebra.IsInvariant A B G := ⟨fun b h => ⟨⟨b, h⟩, rfl⟩⟩
  have inv_apply_2 : ∀ {a : ℂ}, IsIntegral ℤ a → a ∈ V := fun h => cell_lifting_data.T.integral_element_in_valuation_subring_valuation_galois_descent h V (intCast_mem V)
  obtain ⟨Q, _, hQ⟩ := cell_lifting_data.T.sequence_term ((algebraMap algebraic_closure_Q_in_C ℂ).comp B.subtype) V fun a => inv_apply_2 (map_isIntegral_int (algebraMap algebraic_closure_Q_in_C ℂ) a.2)
  have : CharP (B ⧸ Q) p := (CharP.charP_iff_prime_eq_zero hp).2 ((map_natCast (Ideal.Quotient.mk Q) p).symm.trans
    (Ideal.Quotient.eq_zero_iff_mem.2 ((hQ _).2 (by rwa [map_natCast]))))
  have : IsAlgClosed algebraic_closure_Q_in_C := IsAlgClosure.isAlgClosed ℚ
  have h1 : Function.Surjective (frobenius (B ⧸ Q) p) := fun x => by
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq b.1 hp.pos
    exact ⟨Ideal.Quotient.mk Q ⟨c, IsIntegral.of_pow hp.pos (hc ▸ b.2)⟩, (map_pow _ _ _).symm.trans (congrArg _ (Subtype.ext hc))⟩
  have h2 : ∀ x, frobenius (B ⧸ Q) p (algebraMap (A ⧸ Q.under A) _ x) = algebraMap (A ⧸ Q.under A) _ x := fun x => by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨y, hy⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := ℚ) a.1.1).2 fun g => congrArg Subtype.val (a.2 g)
    obtain ⟨n, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 ((isIntegral_algebraMap_iff (R := ℤ) (B := algebraic_closure_Q_in_C) (x := y)).1 (hy ▸ a.1.2))
    show frobenius _ p (Ideal.Quotient.mk Q a.1) = Ideal.Quotient.mk Q a.1
    rw [show a.1 = n from Subtype.ext (hy.symm.trans (by simp)), map_intCast, map_intCast]
  obtain ⟨g, hg⟩ := Ideal.Quotient.stabilizerHom_surjective_of_profinite (G := G) (Q.under A) Q
    (AlgEquiv.ofRingEquiv (f := RingEquiv.ofBijective _ ⟨frobenius_inj _ p, h1⟩) h2)
  obtain ⟨σ, s⟩ := (property_N algebraic_closure_Q_in_C.toSubfield ((Algebraic.countable ℚ ℂ).mono fun _ a => mem_algebraicClosure_iff.1 a).to_subtype).1
    ((algebraMap algebraic_closure_Q_in_C ℂ).comp (g.1 : algebraic_closure_Q_in_C →+* algebraic_closure_Q_in_C))
  have k : ∀ a, IsIntegral ℤ a → V.valuation (σ a - a ^ p) < 1 := fun a h => by
    let b : B := ⟨⟨a, mem_algebraicClosure_iff'.2 h.tower_top⟩, (isIntegral_algebraMap_iff (B := ℂ)).1 h⟩
    have h3 : Ideal.Quotient.mk Q (g.1 • b) = Ideal.Quotient.mk Q (b ^ p) := by
      rw [map_pow, ← frobenius_def]
      exact DFunLike.congr_fun hg (Ideal.Quotient.mk Q b)
    rw [show σ a = _ from s b.1]
    exact (hQ _).1 (Ideal.Quotient.eq.1 h3)
  refine ⟨σ, fun a m h => ?_⟩
  obtain ⟨t, u, i, j⟩ := den hp l m h
  have w : V.valuation (σ t) = 1 := by
    rw [← sub_add_cancel (σ t) (t ^ p), V.valuation.map_add_eq_of_lt_right (by simpa [u] using k t i), map_pow, u, one_pow]
  have := V.valuation.map_sub_lt (k _ j) (submatrix_2 (v := ⟨V, l⟩) (pow_mem m p) (k t i))
  rwa [show σ (t * a) - (t * a) ^ p - (σ t - t ^ p) * a ^ p = σ t * (σ a - a ^ p) by rw [map_mul]; ring, map_mul, w, one_mul] at this

end almost_complex_lattice_automorphic.valuation_integral_closure_convergence.differential_matrix_data
