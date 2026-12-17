module
public import Proofs.basis_evaluation_hom
public import Proofs.galois_ideal_short_vector
public import Proofs.embeddings_frobenius_kernel

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace additive_combinatorics_sieve.Field
open entropy_decomposition_determinant probabilistic_independence_bounds

section valuation_linear_combination_transcendence

variable {O : Type} [CommRing O] {D : Type} [Fintype D] {T : Type} [Fintype T] {m : ℕ}

theorem basis_map_eval_simp (b : Module.Basis D ℤ O) (ρ : T → O →+* ZMod m) (V : O) (τ : T) :
    basis_evaluation_map b ρ (basis_repr_to_zmod b m V) τ = ρ τ V := by
  unfold basis_evaluation_map basis_repr_to_zmod
  conv_rhs => rw [← b.sum_repr V]
  simp [map_sum, map_zsmul, zsmul_eq_mul]

theorem bijective_basis_map_preserves_surjectivity [NeZero m] [DecidableEq D] [DecidableEq T] {σ : Type} [Fintype σ] [DecidableEq σ]
    (b : Module.Basis D ℤ O) (ρ : T → O →+* ZMod m) (hb : Function.Bijective (basis_evaluation_map b ρ))
    {E : saturation_set → σ → uniform_ball D m} (hE : proper_analytic_action_data E) :
    proper_analytic_action_data fun o (p : σ × T) => basis_evaluation_map b ρ (E o p.1) p.2 := by
  let e : (σ → uniform_ball D m) ≃ (σ × T → ZMod m) :=
    (Equiv.piCongrRight fun _ => Equiv.ofBijective _ hb).trans (Equiv.curry σ T (ZMod m)).symm
  exact independent_family_measure.equiv_preserves_valid_config hE e

end valuation_linear_combination_transcendence

section Galois

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def twist_ring_homomorphism {m : ℕ} (ρ : 𝓞 L →+* ZMod m) (τ : L ≃ₐ[ℚ] L) : 𝓞 L →+* ZMod m :=
  ρ.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ)

theorem twist_ring_homomorphism_eval {m : ℕ} (ρ : 𝓞 L →+* ZMod m) (τ : L ≃ₐ[ℚ] L) (x : 𝓞 L) :
    twist_ring_homomorphism ρ τ x = ρ (τ • x) := by
  rfl

theorem twisted_basis_map_bijective {D : Type} [Fintype D] {P : Nat.Primes} (hP : good_function_structure_probabilistic_independence_bounds L P) {n : ℕ}
    (ρ : 𝓞 L →+* ZMod ((P : ℕ) ^ n)) (b : Module.Basis D ℤ (𝓞 L)) :
    Function.Bijective (basis_evaluation_map b (twist_ring_homomorphism ρ)) := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · haveI : Subsingleton (ZMod ((P : ℕ) ^ 0)) := by rw [pow_zero]; infer_instance
    exact ⟨fun x y _ => Subsingleton.elim x y, fun y => ⟨0, Subsingleton.elim _ _⟩⟩
  haveI hPf : Fact (P : ℕ).Prime := ⟨P.2⟩
  haveI : NeZero ((P : ℕ) ^ n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  have hcard : Fintype.card (L ≃ₐ[ℚ] L) = Fintype.card D := by
    rw [← Module.finrank_eq_card_basis b, NumberField.RingOfIntegers.rank, ← Nat.card_eq_fintype_card,
      IsGalois.card_aut_eq_finrank]
  let e : (L ≃ₐ[ℚ] L) ≃ D := Fintype.equivOfCardEq hcard
  let ψ : ZMod ((P : ℕ) ^ n) →+* AlgebraicClosure (ZMod (P : ℕ)) :=
    (algebraMap (ZMod (P : ℕ)) (AlgebraicClosure (ZMod (P : ℕ)))).comp
      (ZMod.castHom (dvd_pow_self _ hn.ne') _)
  let ι : (L ≃ₐ[ℚ] L) → (𝓞 L →+* AlgebraicClosure (ZMod (P : ℕ))) := fun τ => ψ.comp (twist_ring_homomorphism ρ τ)
  have hι : ∀ τ x, ι τ x = ψ (ρ (τ • x)) := fun _ _ => rfl
  have hfix : ∀ τ x, ι τ x ^ (P : ℕ) = ι τ x := by
    intro τ x
    simp only [ι, ψ, RingHom.comp_apply]
    rw [← map_pow, ZMod.pow_card]
  have hinj : Function.Injective ι := by
    intro τ τ' tau_in_coset
    obtain ⟨h_prime_order, -, huniq⟩ := exists_unique_artin_frobenius (L := L) (P : ℕ) hP (ι 1)
    have h1 : (1 : L ≃ₐ[ℚ] L) = h_prime_order := huniq 1 fun x => by rw [one_smul, hfix]
    have key : ∀ x : 𝓞 L, ι 1 ((τ * τ'⁻¹) • x) = ι 1 x ^ (P : ℕ) := by
      intro x
      rw [hfix, hι, hι, one_smul, one_smul, mul_smul]
      have := congrArg (fun f : 𝓞 L →+* AlgebraicClosure (ZMod (P : ℕ)) => f (τ'⁻¹ • x)) tau_in_coset
      simp only [hι] at this
      rw [this, smul_inv_smul]
    have h2 := huniq _ key
    rw [← h1] at h2
    exact mul_inv_eq_one.mp h2
  have hli := (linear_indep_reduction_mod_p (L := L) (P : ℕ) hP b).comp ι hinj
  let A : Matrix (L ≃ₐ[ℚ] L) (L ≃ₐ[ℚ] L) (ZMod ((P : ℕ) ^ n)) := fun τ k => twist_ring_homomorphism ρ τ (b (e k))
  have hAK : IsUnit (ψ.mapMatrix A) := by
    rw [← Matrix.linearIndependent_rows_iff_isUnit]
    have := hli.map' (LinearEquiv.funCongrLeft (AlgebraicClosure (ZMod (P : ℕ)))
      (AlgebraicClosure (ZMod (P : ℕ))) e).toLinearMap (LinearEquiv.ker _)
    convert this using 1
    funext τ k
    rfl
  have det_ne_zero_3 : (ψ.mapMatrix A).det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).mp hAK).ne_zero
  rw [← RingHom.map_det] at det_ne_zero_3
  have differentiability_of_matrix_determinant : IsUnit A.det := by
    rw [← ZMod.natCast_zmod_val A.det, ZMod.isUnit_natCast_iff_not_dvd_pow P.2 hn]
    intro hdvd
    apply det_ne_zero_3
    have h0 : ((A.det.val : ℕ) : ZMod (P : ℕ)) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    rw [ZMod.natCast_val] at h0
    simp only [ψ, RingHom.comp_apply, ZMod.castHom_apply, h0, map_zero]
  have mul_vec_surj : Function.Surjective A.mulVec :=
    Matrix.mulVec_surjective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det A).mpr differentiability_of_matrix_determinant)
  have hsurj : Function.Surjective (basis_evaluation_map b (twist_ring_homomorphism ρ)) := by
    intro y
    obtain ⟨z, hz⟩ := mul_vec_surj y
    refine ⟨z ∘ e.symm, ?_⟩
    rw [← hz]
    funext τ
    simp only [basis_evaluation_map, Matrix.mulVec, dotProduct, A, Function.comp_apply]
    rw [← Equiv.sum_comp e]
    simp [mul_comm]
  refine (Fintype.bijective_iff_surjective_and_card _).mpr ⟨hsurj, ?_⟩
  simp [Fintype.card_fun, hcard]

theorem twisted_surjectivity_on_galois_pairs {D : Type} [Fintype D] [DecidableEq D] [DecidableEq (L ≃ₐ[ℚ] L)] {P : Nat.Primes}
    (hP : good_function_structure_probabilistic_independence_bounds L P) {n : ℕ} (ρ : 𝓞 L →+* ZMod ((P : ℕ) ^ n)) (b : Module.Basis D ℤ (𝓞 L))
    {σ : Type} [Fintype σ] [DecidableEq σ] {E : saturation_set → σ → uniform_ball D ((P : ℕ) ^ n)} (hE : proper_analytic_action_data E) :
    proper_analytic_action_data fun o (p : σ × (L ≃ₐ[ℚ] L)) => basis_evaluation_map b (twist_ring_homomorphism ρ) (E o p.1) p.2 := by
  haveI : NeZero ((P : ℕ) ^ n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  exact bijective_basis_map_preserves_surjectivity b (twist_ring_homomorphism ρ) (twisted_basis_map_bijective hP ρ b) hE

theorem galois_action_commutes_with_omega (h : Ext L) (τ : L ≃ₐ[ℚ] L) {q : ℕ} (x : uniform_ball h.D q) :
    inv_apply_2 (h.ext_galois_basis τ) x = τ • inv_apply_2 h.ω x := by
  unfold inv_apply_2 Ext.ext_galois_basis
  have hs : ∀ y : 𝓞 L, τ • y = (MulSemiringAction.toAlgEquiv ℤ (𝓞 L) τ) y := fun _ => rfl
  rw [hs, map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [map_zsmul, Module.Basis.map_apply]
  rfl

end Galois

end additive_combinatorics_sieve.Field
