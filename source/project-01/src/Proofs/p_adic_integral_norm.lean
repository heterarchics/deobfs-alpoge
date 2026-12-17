module
public import Proofs.height_discriminant_bounds
import Mathlib.RingTheory.Invariant.Profinite
import Mathlib.NumberTheory.RamificationInertia.Galois
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.RingTheory.DedekindDomain.Dvr

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open NumberField IsDedekindDomain
open scoped Pointwise

section short_element_data

variable {p : ℕ} [Fact p.Prime]

private theorem ring_hom_integral_norm_le_one (e : AlgebraicClosure ℚ →+* PadicAlgCl p)
    (b : 𝓞 (AlgebraicClosure ℚ)) : ‖e (b : AlgebraicClosure ℚ)‖ ≤ 1 := by
  let v : Valuation (PadicAlgCl p) NNReal := Valued.v
  have hint : IsIntegral ℤ (e (b : AlgebraicClosure ℚ)) :=
    (RingOfIntegers.isIntegral_coe b).map e.toIntAlgHom
  have hint' : IsIntegral v.integer (e (b : AlgebraicClosure ℚ)) := hint.tower_top
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint'
  have ratio_le_sum_cross : v (e (b : AlgebraicClosure ℚ)) ≤ 1 := hy ▸ y.2
  have h2 : ‖e (b : AlgebraicClosure ℚ)‖₊ ≤ 1 := ratio_le_sum_cross
  exact_mod_cast h2

private def norm_lt_one_ideal_gaussian_theta_transformations (e : AlgebraicClosure ℚ →+* PadicAlgCl p) :
    Ideal (𝓞 (AlgebraicClosure ℚ)) where
  carrier := {b | ‖e (b : AlgebraicClosure ℚ)‖ < 1}
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    push_cast
    rw [map_add]
    exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ha hb)
  zero_mem' := by simp
  smul_mem' := by
    intro c x hx
    simp only [Set.mem_ofPred_eq, smul_eq_mul] at hx ⊢
    push_cast
    rw [map_mul, norm_mul]
    calc ‖e (c : AlgebraicClosure ℚ)‖ * ‖e (x : AlgebraicClosure ℚ)‖
        ≤ 1 * ‖e (x : AlgebraicClosure ℚ)‖ :=
          mul_le_mul_of_nonneg_right (ring_hom_integral_norm_le_one e c) (norm_nonneg _)
      _ < 1 := by rw [one_mul]; exact hx

private theorem mem_norm_lt_one_ideal (e : AlgebraicClosure ℚ →+* PadicAlgCl p)
    (b : 𝓞 (AlgebraicClosure ℚ)) : b ∈ norm_lt_one_ideal_gaussian_theta_transformations e ↔ ‖e (b : AlgebraicClosure ℚ)‖ < 1 :=
  Iff.rfl

private instance norm_lt_one_ideal_is_prime_gaussian_theta_transformations (e : AlgebraicClosure ℚ →+* PadicAlgCl p) :
    (norm_lt_one_ideal_gaussian_theta_transformations e).IsPrime := by
  refine ⟨?_, ?_⟩
  · rw [Ne, Ideal.eq_top_iff_one, mem_norm_lt_one_ideal]
    simp
  · intro a b hab
    rw [mem_norm_lt_one_ideal, mem_norm_lt_one_ideal]
    rw [mem_norm_lt_one_ideal] at hab
    push_cast at hab
    rw [map_mul, norm_mul] at hab
    by_contra hc
    simp only [not_or, not_lt] at hc
    have := mul_le_mul hc.1 hc.2 zero_le_one (norm_nonneg _)
    linarith

private theorem exists_denominator_clearing_gaussian_theta_transformations (e : AlgebraicClosure ℚ →+* PadicAlgCl p)
    (z : AlgebraicClosure ℚ) (hz : ‖e z‖ ≤ 1) :
    ∃ b s : 𝓞 (AlgebraicClosure ℚ), ‖e (s : AlgebraicClosure ℚ)‖ = 1 ∧
      (s : AlgebraicClosure ℚ) * z = b := by
  rcases eq_or_ne z 0 with rfl | norm_nonneg_z
  · exact ⟨0, 1, by simp, by simp⟩
  let M : IntermediateField ℚ (AlgebraicClosure ℚ) := IntermediateField.adjoin ℚ {z}
  have : FiniteDimensional ℚ M :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral z)
  have : NumberField M := ⟨⟩
  let ι : 𝓞 M →+* 𝓞 (AlgebraicClosure ℚ) := algebraMap _ _
  have hι : ∀ a : 𝓞 M, ((ι a : 𝓞 (AlgebraicClosure ℚ)) : AlgebraicClosure ℚ) =
      ((a : M) : AlgebraicClosure ℚ) := fun _ => rfl
  let Q : Ideal (𝓞 M) := (norm_lt_one_ideal_gaussian_theta_transformations e).comap ι
  have : Q.IsPrime := Ideal.comap_isPrime _ _
  have hQ : ∀ a : 𝓞 M, a ∈ Q ↔ ‖e ((a : M) : AlgebraicClosure ℚ)‖ < 1 := fun _ => Iff.rfl
  have h_log_height_nonneg_2 : Q ≠ ⊥ := by
    intro h
    have hpQ : (p : 𝓞 M) ∈ Q := by
      rw [hQ]
      have h1 : e (((p : 𝓞 M) : M) : AlgebraicClosure ℚ) = ((p : ℚ_[p]) : PadicAlgCl p) := by
        simp
      rw [h1, PadicAlgCl.norm_extends, Padic.norm_p]
      exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)
    rw [h, Ideal.mem_bot] at hpQ
    exact (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero) hpQ
  let R := Localization.subalgebra.ofField M Q.primeCompl Q.primeCompl_le_nonZeroDivisors
  have : IsDiscreteValuationRing R :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain (𝓞 M) h_log_height_nonneg_2 R
  have hs1 : ∀ s ∈ Q.primeCompl, ‖e ((s : M) : AlgebraicClosure ℚ)‖ = 1 := fun s hs =>
    le_antisymm (ring_hom_integral_norm_le_one e (ι s)) (not_lt.mp hs)
  let z' : M := ⟨z, IntermediateField.mem_adjoin_simple_self ℚ z⟩
  have hz' : ((z' : M) : AlgebraicClosure ℚ) = z := rfl
  rcases ValuationRing.isInteger_or_isInteger R z' with ⟨r, hr⟩ | ⟨r, hr⟩
  · obtain ⟨a, s, hs, adjoint_kernel_orthogonality⟩ := r.2
    refine ⟨ι a, ι s, hs1 s hs, ?_⟩
    have hsne : (algebraMap (𝓞 M) M s) ≠ 0 := by
      intro h0
      apply hs
      change s ∈ Q
      rw [hQ, show ((s : M)) = algebraMap (𝓞 M) M s from rfl, h0]
      simp
    have h2 : (z' : M) = algebraMap (𝓞 M) M a * (algebraMap (𝓞 M) M s)⁻¹ := by
      rw [← hr]; exact adjoint_kernel_orthogonality
    have h3 : algebraMap (𝓞 M) M s * z' = algebraMap (𝓞 M) M a := by
      rw [h2]; field_simp
    rw [hι, hι, ← hz']
    exact congrArg (fun t : M => (t : AlgebraicClosure ℚ)) h3
  · obtain ⟨a, s, hs, adjoint_kernel_orthogonality⟩ := r.2
    have hsne : (algebraMap (𝓞 M) M s) ≠ 0 := by
      intro h0
      apply hs
      change s ∈ Q
      rw [hQ, show ((s : M)) = algebraMap (𝓞 M) M s from rfl, h0]
      simp
    have h2 : (z' : M)⁻¹ = algebraMap (𝓞 M) M a * (algebraMap (𝓞 M) M s)⁻¹ := by
      rw [← hr]; exact adjoint_kernel_orthogonality
    have h_z_ne_zero_4 : z' ≠ 0 := fun h0 => norm_nonneg_z (by rw [← hz', h0]; rfl)
    have h3 : algebraMap (𝓞 M) M a * z' = algebraMap (𝓞 M) M s := by
      have h4 : z' * (z' : M)⁻¹ = 1 := mul_inv_cancel₀ h_z_ne_zero_4
      rw [h2] at h4
      field_simp at h4
      linear_combination h4
    have h_log_deriv_2 : a ∉ Q := by
      intro ha
      have h5 := congrArg (fun t : M => ‖e (t : AlgebraicClosure ℚ)‖) h3
      simp only [IntermediateField.coe_mul, map_mul, norm_mul] at h5
      rw [hs1 s hs] at h5
      rw [hQ] at ha
      have : ‖e ((algebraMap (𝓞 M) M a : M) : AlgebraicClosure ℚ)‖ * ‖e (z' : AlgebraicClosure ℚ)‖
          < 1 := by
        calc _ ≤ ‖e ((algebraMap (𝓞 M) M a : M) : AlgebraicClosure ℚ)‖ * 1 :=
              mul_le_mul_of_nonneg_left hz (norm_nonneg _)
          _ < 1 := by rw [mul_one]; exact ha
      linarith
    refine ⟨ι s, ι a, hs1 a h_log_deriv_2, ?_⟩
    rw [hι, hι, ← hz']
    exact congrArg (fun t : M => (t : AlgebraicClosure ℚ)) h3

private theorem norm_lt_one_extends_to_integral_closure {p : ℕ} [Fact p.Prime]
    (e : AlgebraicClosure ℚ →+* PadicAlgCl p) (g : AlgebraicClosure ℚ →+* AlgebraicClosure ℚ)
    (hg : ∀ c : 𝓞 (AlgebraicClosure ℚ), ‖e (g c - c)‖ < 1) (z : AlgebraicClosure ℚ)
    (hz : ‖e z‖ ≤ 1) : ‖e (g z - z)‖ < 1 := by
  obtain ⟨b, s, hs, log_height_upper_bound_height_bounds_and_monotonicity⟩ := exists_denominator_clearing_gaussian_theta_transformations e z hz
  have hb := ring_hom_integral_norm_le_one e b
  have hgs : 1 ≤ ‖e (g s)‖ := by
    have h1 := IsUltrametricDist.norm_add_le_max (e (g s)) (e (s - g s))
    rw [← map_add, add_sub_cancel, hs] at h1
    have h2 : ‖e ((s : AlgebraicClosure ℚ) - g s)‖ < 1 := by
      rw [← neg_sub, map_neg, norm_neg]; exact hg s
    rcases le_max_iff.mp h1 with h3 | h3
    · exact h3
    · exact absurd h3 (not_le.mpr h2)
  have key : (s : AlgebraicClosure ℚ) * g s * (g z - z) =
      s * (g b - b) - b * (g s - s) := by
    have hgb : g (b : AlgebraicClosure ℚ) = g s * g z := by rw [← log_height_upper_bound_height_bounds_and_monotonicity, map_mul]
    rw [hgb, ← log_height_upper_bound_height_bounds_and_monotonicity]; ring
  have hlt : ‖e ((s : AlgebraicClosure ℚ) * g s * (g z - z))‖ < 1 := by
    rw [key, sub_eq_add_neg, map_add]
    refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ?_ ?_)
    · rw [map_mul, norm_mul, hs, one_mul]; exact hg b
    · rw [map_neg, norm_neg, map_mul, norm_mul]
      calc ‖e b‖ * ‖e (g s - s)‖ ≤ 1 * ‖e (g s - s)‖ := by gcongr
        _ < 1 := by rw [one_mul]; exact hg s
  rw [map_mul, map_mul, norm_mul, norm_mul, hs, one_mul] at hlt
  by_contra independent_on_Z
  rw [not_lt] at independent_on_Z
  have := mul_le_mul hgs independent_on_Z zero_le_one (norm_nonneg _)
  linarith

end short_element_data

section Profinite

variable (F : Type) [Field F] [Algebra F (AlgebraicClosure ℚ)] [IsGalois F (AlgebraicClosure ℚ)]

omit [IsGalois F (AlgebraicClosure ℚ)] in
private theorem smul_comm_galois_integral_closure :
    SMulCommClass (AlgebraicClosure ℚ ≃ₐ[F] AlgebraicClosure ℚ) (𝓞 F) (𝓞 (AlgebraicClosure ℚ)) where
  smul_comm g a b := by
    apply RingOfIntegers.ext
    change g ((algebraMap F (AlgebraicClosure ℚ) (a : F)) * (b : AlgebraicClosure ℚ)) =
      (algebraMap F (AlgebraicClosure ℚ) (a : F)) * g (b : AlgebraicClosure ℚ)
    rw [map_mul, AlgEquiv.commutes]

private theorem algebra_is_invariant_galois_integral_closure :
    Algebra.IsInvariant (𝓞 F) (𝓞 (AlgebraicClosure ℚ))
      (AlgebraicClosure ℚ ≃ₐ[F] AlgebraicClosure ℚ) := by
  constructor
  intro b hb
  have hfix : ∀ g : AlgebraicClosure ℚ ≃ₐ[F] AlgebraicClosure ℚ,
      g (b : AlgebraicClosure ℚ) = b := fun g => congrArg (fun c : 𝓞 (AlgebraicClosure ℚ) =>
        (c : AlgebraicClosure ℚ)) (hb g)
  obtain ⟨f, hf⟩ :=
    (InfiniteGalois.mem_range_algebraMap_iff_fixed (b : AlgebraicClosure ℚ)).mpr hfix
  have hint : IsIntegral ℤ f := by
    have hb' : IsIntegral ℤ (b : AlgebraicClosure ℚ) := b.2
    rw [← hf] at hb'
    exact (isIntegral_algHom_iff (IsScalarTower.toAlgHom ℤ F (AlgebraicClosure ℚ))
      (algebraMap F (AlgebraicClosure ℚ)).injective).mp hb'
  exact ⟨⟨f, hint⟩, RingOfIntegers.ext hf⟩

private theorem continuous_smul_galois_integral_closure [TopologicalSpace (𝓞 (AlgebraicClosure ℚ))]
    [DiscreteTopology (𝓞 (AlgebraicClosure ℚ))] :
    ContinuousSMul (AlgebraicClosure ℚ ≃ₐ[F] AlgebraicClosure ℚ) (𝓞 (AlgebraicClosure ℚ)) := by
  refine continuousSMul_iff_stabilizer_isOpen.mpr fun b => ?_
  convert stabilizer_isOpen_of_isIntegral (K := F) (b : AlgebraicClosure ℚ) using 2
  ext g
  simp only [MulAction.mem_stabilizer_iff]
  exact RingOfIntegers.ext_iff

private theorem prime_ideals_above_same_base_are_galois_equivalent (P₁ P₂ : Ideal (𝓞 (AlgebraicClosure ℚ))) [P₁.IsPrime]
    [P₂.IsPrime] (h : P₁.under (𝓞 F) = P₂.under (𝓞 F)) :
    ∃ g : AlgebraicClosure ℚ ≃ₐ[F] AlgebraicClosure ℚ, P₂ = g • P₁ := by
  let _ : TopologicalSpace (𝓞 (AlgebraicClosure ℚ)) := ⊥
  have : DiscreteTopology (𝓞 (AlgebraicClosure ℚ)) := ⟨rfl⟩
  have := continuous_smul_galois_integral_closure F
  have := smul_comm_galois_integral_closure F
  have := algebra_is_invariant_galois_integral_closure F
  exact Algebra.IsInvariant.exists_smul_of_under_eq_of_profinite (A := 𝓞 F)
    (G := AlgebraicClosure ℚ ≃ₐ[F] AlgebraicClosure ℚ) P₁ P₂ h

private theorem galois_realizes_quotient_automorphism (P : Ideal (𝓞 F)) (Q : Ideal (𝓞 (AlgebraicClosure ℚ)))
    [Q.IsPrime] [Q.LiesOver P]
    (ρ : (𝓞 (AlgebraicClosure ℚ) ⧸ Q) ≃ₐ[𝓞 F ⧸ P] (𝓞 (AlgebraicClosure ℚ) ⧸ Q)) :
    ∃ g : AlgebraicClosure ℚ ≃ₐ[F] AlgebraicClosure ℚ, g • Q = Q ∧
      ∀ b : 𝓞 (AlgebraicClosure ℚ), Ideal.Quotient.mk Q (g • b) = ρ (Ideal.Quotient.mk Q b) := by
  let _ : TopologicalSpace (𝓞 (AlgebraicClosure ℚ)) := ⊥
  have : DiscreteTopology (𝓞 (AlgebraicClosure ℚ)) := ⟨rfl⟩
  have := continuous_smul_galois_integral_closure F
  have := smul_comm_galois_integral_closure F
  have := algebra_is_invariant_galois_integral_closure F
  obtain ⟨g, hg⟩ := Ideal.Quotient.stabilizerHom_surjective_of_profinite
    (G := AlgebraicClosure ℚ ≃ₐ[F] AlgebraicClosure ℚ) P Q ρ
  refine ⟨g.1, g.2, fun b => ?_⟩
  rw [← hg]
  rfl

end Profinite

private theorem prime_above_p_divisibility (p : ℕ) [hp : Fact p.Prime] (Q : Ideal (𝓞 (AlgebraicClosure ℚ)))
    [Q.IsPrime] (hpQ : (p : 𝓞 (AlgebraicClosure ℚ)) ∈ Q) (n : ℤ) :
    (n : 𝓞 (AlgebraicClosure ℚ)) ∈ Q ↔ (p : ℤ) ∣ n := by
  have hmax : (Ideal.span {(p : ℤ)}).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.mp hp.out).irreducible
  have hle : Ideal.span {(p : ℤ)} ≤ Q.comap (Int.castRingHom (𝓞 (AlgebraicClosure ℚ))) := by
    rw [Ideal.span_le, Set.singleton_subset_iff]
    simpa using hpQ
  have kernel_nonzero : Q.comap (Int.castRingHom (𝓞 (AlgebraicClosure ℚ))) ≠ ⊤ :=
    (inferInstance : (Q.comap (Int.castRingHom (𝓞 (AlgebraicClosure ℚ)))).IsPrime).ne_top
  have heq := hmax.eq_of_le kernel_nonzero hle
  have h1 : (n : 𝓞 (AlgebraicClosure ℚ)) ∈ Q ↔ n ∈ Q.comap (Int.castRingHom _) := by simp
  rw [h1, ← heq, Ideal.mem_span_singleton]

private theorem prime_ideal_contains_p_gives_embedding (p : ℕ) [Fact p.Prime]
    (Q : Ideal (𝓞 (AlgebraicClosure ℚ)))
    [Q.IsPrime] (hp : (p : 𝓞 (AlgebraicClosure ℚ)) ∈ Q) :
    ∃ e : AlgebraicClosure ℚ →+* PadicAlgCl p, ∀ b : 𝓞 (AlgebraicClosure ℚ),
      b ∈ Q ↔ ‖e (b : AlgebraicClosure ℚ)‖ < 1 := by
  let e₀ : AlgebraicClosure ℚ →+* PadicAlgCl p :=
    (IsAlgClosed.lift : AlgebraicClosure ℚ →ₐ[ℚ] PadicAlgCl p).toRingHom
  have h0 : (norm_lt_one_ideal_gaussian_theta_transformations e₀).IsPrime := norm_lt_one_ideal_is_prime_gaussian_theta_transformations e₀
  have hp0 : (p : 𝓞 (AlgebraicClosure ℚ)) ∈ norm_lt_one_ideal_gaussian_theta_transformations e₀ := by
    change ‖e₀ ((p : 𝓞 (AlgebraicClosure ℚ)) : AlgebraicClosure ℚ)‖ < 1
    push_cast
    rw [map_natCast, ← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)), PadicAlgCl.norm_extends]
    exact Padic.norm_p_lt_one
  have under_eq_p'' : (norm_lt_one_ideal_gaussian_theta_transformations e₀).under (𝓞 ℚ) = Q.under (𝓞 ℚ) := by
    ext a
    obtain ⟨n, rfl⟩ : ∃ n : ℤ, (n : 𝓞 ℚ) = a :=
      ⟨Rat.ringOfIntegersEquiv a, (map_intCast Rat.ringOfIntegersEquiv.symm _).symm.trans
        (Rat.ringOfIntegersEquiv.symm_apply_apply a)⟩
    simp only [Ideal.under, Ideal.mem_comap, map_intCast]
    rw [prime_above_p_divisibility p _ hp0, prime_above_p_divisibility p Q hp]
  obtain ⟨g, hg⟩ := prime_ideals_above_same_base_are_galois_equivalent ℚ (norm_lt_one_ideal_gaussian_theta_transformations e₀) Q under_eq_p''
  refine ⟨e₀.comp (g.symm : AlgebraicClosure ℚ →+* AlgebraicClosure ℚ), fun b => ?_⟩
  rw [hg, Ideal.mem_pointwise_smul_iff_inv_smul_mem]
  rfl

private theorem height_one_spectrum_contains_prime (K : Type) [Field K] [NumberField K]
    (w : HeightOneSpectrum (𝓞 K)) :
    ∃ p : ℕ, p.Prime ∧ (p : 𝓞 K) ∈ w.asIdeal := by
  have : w.asIdeal.IsMaximal := w.isMaximal
  have : Finite (𝓞 K ⧸ w.asIdeal) := inferInstance
  refine ⟨ringChar (𝓞 K ⧸ w.asIdeal), CharP.char_is_prime (𝓞 K ⧸ w.asIdeal) _, ?_⟩
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast]
  exact CharP.cast_eq_zero _ _

private theorem algebra_instance_from_finite_dimensional_extension (K L : IntermediateField ℚ (AlgebraicClosure ℚ))
    [FiniteDimensional ℚ L] (h : K ≤ L) (hs : hull_encoding K L) :
    letI : Algebra K L := (IntermediateField.inclusion h).toRingHom.toAlgebra
    IsGalois K L := by
  let : Algebra K L := (IntermediateField.inclusion h).toRingHom.toAlgebra
  have : Algebra.IsAlgebraic K (AlgebraicClosure ℚ) := Algebra.IsAlgebraic.tower_top (K := ℚ) K
  let E : IntermediateField K (AlgebraicClosure ℚ) := IntermediateField.extendScalars h
  have hE : Normal K E := by
    rw [IntermediateField.normal_iff_forall_map_le']
    rintro σ _ ⟨y, hy, rfl⟩
    exact hs (σ.restrictScalars ℚ) (fun x => σ.commutes x) y hy
  have : IsGalois K E := isGalois_iff.mpr ⟨inferInstance, hE⟩
  let f : E ≃ₐ[K] L :=
    { toFun := fun x => ⟨x.1, x.2⟩
      invFun := fun x => ⟨x.1, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  exact f.transfer_galois.mp inferInstance

private theorem algebra_instance_from_number_field_extension (K L : IntermediateField ℚ (AlgebraicClosure ℚ))
    [NumberField K]
    [NumberField L] (h : K ≤ L) (w : HeightOneSpectrum (𝓞 K)) :
    letI : Algebra K L := (IntermediateField.inclusion h).toRingHom.toAlgebra
    IsGalois K L → ¬ Algebra.IsUnramifiedIn (𝓞 L) w.asIdeal →
      ∃ (P : Ideal (𝓞 L)) (_ : P.IsPrime), P.LiesOver w.asIdeal ∧
        ∃ σ : L ≃ₐ[K] L, σ ≠ 1 ∧ ∀ x : 𝓞 L, σ • x - x ∈ P := by
  let : Algebra K L := (IntermediateField.inclusion h).toRingHom.toAlgebra
  intro hG hn
  have : IsScalarTower ℚ K L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : FiniteDimensional K L := Module.Finite.of_restrictScalars_finite ℚ K L
  have : IsGaloisGroup (L ≃ₐ[K] L) (𝓞 K) (𝓞 L) :=
    IsGaloisGroup.of_isFractionRing (L ≃ₐ[K] L) (𝓞 K) (𝓞 L) K L
  rw [Algebra.isUnramifiedIn_iff_forall_ramificationIdx_eq_one] at hn
  push Not at hn
  obtain ⟨P, hP, hlo, kernel_nonzero⟩ := hn
  refine ⟨P, hP, hlo, ?_⟩
  have hcard : Nat.card (P.inertia (L ≃ₐ[K] L)) ≠ 1 := by
    rw [Ideal.card_inertia_eq_ramificationIdxIn (G := L ≃ₐ[K] L) w.asIdeal P,
      Ideal.ramificationIdxIn_eq_ramificationIdx w.asIdeal P (L ≃ₐ[K] L)]
    exact kernel_nonzero
  have hbot : P.inertia (L ≃ₐ[K] L) ≠ ⊥ := fun hb => hcard (by rw [hb]; exact Subgroup.card_bot)
  obtain ⟨⟨σ, hσ⟩, hσ1⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hbot
  exact ⟨σ, fun h1 => hσ1 (Subtype.ext h1), fun x => hσ x⟩

private theorem height_one_spectrum_algebra_instance (K L : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K]
    [NumberField L] (h : K ≤ L) (w : HeightOneSpectrum (𝓞 K)) :
    letI : Algebra K L := (IntermediateField.inclusion h).toRingHom.toAlgebra
    ∀ (P : Ideal (𝓞 L)) [P.IsPrime], P.LiesOver w.asIdeal → ∀ σ : L ≃ₐ[K] L,
      (∀ x : 𝓞 L, σ • x - x ∈ P) →
        ∃ γ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ, (∀ x : K, γ x = x) ∧
          proper_integral_group_scheme.has_good_galois_action w γ ∧ ∀ x : L, γ x = σ x := by
  let : Algebra K L := (IntermediateField.inclusion h).toRingHom.toAlgebra
  intro P _ sup_tangent_det_pos σ hσ
  have : IsScalarTower K L (AlgebraicClosure ℚ) := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  obtain ⟨Q, -, hQ, hQP⟩ := Ideal.exists_ideal_over_prime_of_isIntegral P
    (⊥ : Ideal (𝓞 (AlgebraicClosure ℚ)))
    (Ideal.comap_bot_le_of_injective _ (FaithfulSMul.algebraMap_injective _ _))
  have : Q.LiesOver P := ⟨hQP.symm⟩
  obtain ⟨p, hp, h_submodule_pow_le⟩ := height_one_spectrum_contains_prime K w
  have : Fact p.Prime := ⟨hp⟩
  have hpQ : (p : 𝓞 (AlgebraicClosure ℚ)) ∈ Q := by
    have h1 := (Ideal.mem_of_liesOver P w.asIdeal (p : 𝓞 K)).mp h_submodule_pow_le
    have h2 := (Ideal.mem_of_liesOver Q P _).mp h1
    simpa using h2
  obtain ⟨e, he⟩ := prime_ideal_contains_p_gives_embedding p Q hpQ
  have hcoe : ∀ {F : Type} [Field F] [Algebra F (AlgebraicClosure ℚ)]
      (g : AlgebraicClosure ℚ ≃ₐ[F] AlgebraicClosure ℚ) (b : 𝓞 (AlgebraicClosure ℚ)),
      ((g • b : 𝓞 (AlgebraicClosure ℚ)) : AlgebraicClosure ℚ) = g b := fun _ _ ↦ rfl
  have h_alg_map_coe : ∀ a : 𝓞 L, ((algebraMap (𝓞 L) (𝓞 (AlgebraicClosure ℚ)) a : 𝓞 (AlgebraicClosure ℚ)) :
      AlgebraicClosure ℚ) = ((a : L) : AlgebraicClosure ℚ) := fun _ ↦ rfl
  have h_g_smul_coe : ∀ (g : L ≃ₐ[K] L) (a : 𝓞 L), ((g • a : 𝓞 L) : L) = g a := fun _ _ ↦ rfl
  let γ₀ : AlgebraicClosure ℚ ≃ₐ[K] AlgebraicClosure ℚ := σ.liftNormal (AlgebraicClosure ℚ)
  have bdd_above_cond : ∀ x : L, γ₀ x = σ x := fun x ↦ σ.liftNormal_commutes (AlgebraicClosure ℚ) x
  have h_witness_101 : ∀ a : 𝓞 L, σ⁻¹ • a ∈ P ↔ a ∈ P := by
    intro a
    have h1 := hσ (σ⁻¹ • a)
    rw [smul_inv_smul] at h1
    constructor
    · intro ha
      simpa using P.add_mem h1 ha
    · intro ha
      simpa using P.sub_mem ha h1
  have hinv : ∀ a : 𝓞 L, γ₀⁻¹ • algebraMap (𝓞 L) (𝓞 (AlgebraicClosure ℚ)) a =
      algebraMap (𝓞 L) (𝓞 (AlgebraicClosure ℚ)) (σ⁻¹ • a) := by
    intro a
    apply RingOfIntegers.ext
    rw [hcoe, h_alg_map_coe, h_alg_map_coe, h_g_smul_coe]
    change γ₀.symm _ = _
    rw [AlgEquiv.symm_apply_eq, bdd_above_cond]
    simp [AlgEquiv.aut_inv]
  have under_eq_p'' : (γ₀ • Q).under (𝓞 L) = Q.under (𝓞 L) := by
    ext a
    rw [Ideal.under_def, Ideal.under_def, Ideal.mem_comap, Ideal.mem_comap,
      Ideal.mem_pointwise_smul_iff_inv_smul_mem, hinv, ← Ideal.mem_of_liesOver Q P,
      ← Ideal.mem_of_liesOver Q P, h_witness_101]
  obtain ⟨δ, hδ⟩ := prime_ideals_above_same_base_are_galois_equivalent L (γ₀ • Q) Q under_eq_p''
  have hres : ∀ (g : AlgebraicClosure ℚ ≃ₐ[L] AlgebraicClosure ℚ)
      (I : Ideal (𝓞 (AlgebraicClosure ℚ))),
      g.restrictScalars K • I = g • I := by
    intro g I
    ext x
    rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, Ideal.mem_pointwise_smul_iff_inv_smul_mem]
    rfl
  let γ₁ : AlgebraicClosure ℚ ≃ₐ[K] AlgebraicClosure ℚ := δ.restrictScalars K * γ₀
  have h_smul_eq : γ₁ • Q = Q := by
    rw [mul_smul, hres, ← hδ]
  have h_symplectic_5 : ∀ x : L, γ₁ x = σ x := by
    intro x
    change δ (γ₀ x) = _
    rw [bdd_above_cond]
    exact δ.commutes (σ x)
  have map_commutes_homogeneous_component_linear_forms_and_integrality_conditions : Q = Q.map (MulSemiringAction.toRingEquiv _ (𝓞 (AlgebraicClosure ℚ)) γ₁ :
      𝓞 (AlgebraicClosure ℚ) →+* 𝓞 (AlgebraicClosure ℚ)) := by
    conv_lhs => rw [← h_smul_eq]
    rw [Ideal.pointwise_smul_def]
    rfl
  let ρ₀ := Ideal.quotientEquiv Q Q (MulSemiringAction.toRingEquiv _ _ γ₁) map_commutes_homogeneous_component_linear_forms_and_integrality_conditions
  have h_q_pow_le_rho : ∀ b, ρ₀ (Ideal.Quotient.mk Q b) = Ideal.Quotient.mk Q (γ₁ • b) := fun _ ↦ rfl
  have hfix : ∀ a : 𝓞 L, Ideal.Quotient.mk Q (γ₁ • algebraMap (𝓞 L) (𝓞 (AlgebraicClosure ℚ)) a) =
      Ideal.Quotient.mk Q (algebraMap (𝓞 L) (𝓞 (AlgebraicClosure ℚ)) a) := by
    intro a
    have e1 : γ₁ • algebraMap (𝓞 L) (𝓞 (AlgebraicClosure ℚ)) a =
        algebraMap (𝓞 L) (𝓞 (AlgebraicClosure ℚ)) (σ • a) := by
      apply RingOfIntegers.ext
      rw [hcoe, h_alg_map_coe, h_alg_map_coe, h_g_smul_coe, h_symplectic_5]
    rw [e1, Ideal.Quotient.eq, ← map_sub, ← Ideal.mem_of_liesOver Q P]
    exact hσ a
  let ρ : (𝓞 (AlgebraicClosure ℚ) ⧸ Q) ≃ₐ[𝓞 L ⧸ P] (𝓞 (AlgebraicClosure ℚ) ⧸ Q) :=
    AlgEquiv.ofRingEquiv (f := ρ₀) (by
      intro x
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      change ρ₀ (Ideal.Quotient.mk Q (algebraMap _ _ a)) = Ideal.Quotient.mk Q (algebraMap _ _ a)
      rw [h_q_pow_le_rho, hfix])
  obtain ⟨δ₂, -, hδ₂⟩ := galois_realizes_quotient_automorphism L P Q ρ
  let γ : AlgebraicClosure ℚ ≃ₐ[K] AlgebraicClosure ℚ := (δ₂.restrictScalars K)⁻¹ * γ₁
  have hγ : ∀ x : L, γ x = σ x := by
    intro x
    change δ₂.symm (γ₁ x) = _
    rw [h_symplectic_5, AlgEquiv.symm_apply_eq]
    exact (δ₂.commutes (σ x)).symm
  have posDef_trivial_identity : ∀ c : 𝓞 (AlgebraicClosure ℚ), ‖e (γ c - c)‖ < 1 := by
    intro c
    have h1 : δ₂ • (γ • c) = γ₁ • c := by
      apply RingOfIntegers.ext
      rw [hcoe, hcoe, hcoe]
      change δ₂ (δ₂.symm (γ₁ c)) = _
      simp
    have h2 : ρ (Ideal.Quotient.mk Q (γ • c)) = ρ (Ideal.Quotient.mk Q c) := by
      rw [← hδ₂, h1]
      rfl
    have h3 := (he _).mp (Ideal.Quotient.eq.mp (ρ.injective h2))
    simpa [hcoe] using h3
  refine ⟨γ.restrictScalars ℚ, fun x ↦ γ.commutes x, ⟨p, inferInstance, e, ?_, ?_⟩, fun x ↦ hγ x⟩
  · intro z
    rw [Ideal.mem_of_liesOver P w.asIdeal, Ideal.mem_of_liesOver Q P, he]
    rfl
  · intro z hz
    exact norm_lt_one_extends_to_integral_closure e (γ : AlgebraicClosure ℚ →+* AlgebraicClosure ℚ) posDef_trivial_identity z hz

public theorem unramified_in_statement_gaussian_theta_transformations_2 : unramified_in_statement_gaussian_theta_transformations_3 := by
  intro K L _ _ h hs w hfix
  let : Algebra K L := (IntermediateField.inclusion h).toRingHom.toAlgebra
  by_contra hn
  obtain ⟨P, hP, hlo, σ, hσ, opaque_X_property_from_group_data⟩ := algebra_instance_from_number_field_extension K L h w (algebra_instance_from_finite_dimensional_extension K L h hs) hn
  obtain ⟨γ, hK, hI, hL⟩ := height_one_spectrum_algebra_instance K L h w P hlo σ opaque_X_property_from_group_data
  apply hσ
  ext x
  have h1 := hfix γ hK hI x x.2
  rw [hL x] at h1
  simpa using h1

end bounded_height_framework_2.gaussian_theta_transformations
