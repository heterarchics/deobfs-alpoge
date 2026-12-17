import Proofs.localization_subalgebra
import Proofs.valuation_transfer_chains

noncomputable section

namespace bounded_height_framework.height_valuation_transfer

open bounded_height_framework.V.extended_scheme_height_properties

namespace main_theorem_9

theorem exterior_power_basis_det {R M N ι : Type} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
    [Module R N] [Fintype ι] [DecidableEq ι] (e : Module.Basis ι R M) (f : M [⋀^ι]→ₗ[R] N)
    (v : ι → M) : f v = e.det v • f e := by
  have : f = e.det.smulRight (f e) := by
    refine Module.Basis.ext_alternating e fun i h => ?_
    let σ : Equiv.Perm ι := Equiv.ofBijective i (Finite.injective_iff_bijective.1 h)
    change f (e ∘ σ) = (e.det.smulRight (f e)) (e ∘ σ)
    simp [AlternatingMap.map_perm, Module.Basis.det_self, AlternatingMap.smulRight_apply]
  rw [this]; simp [AlternatingMap.smulRight_apply, Module.Basis.det_self]

theorem kaehler_differential_determinant {L E : Type} [Field L] [Field E] [Algebra L E] {p : ℕ} (τ y : Fin p → E)
    (c : Fin p → Fin p → E)
    (hc : ∀ i, KaehlerDifferential.D L E (y i) = ∑ a, c i a • KaehlerDifferential.D L E (τ a)) :
    kaehler_differential_wedge L p y = (Matrix.of c).det • kaehler_differential_wedge L p τ := by
  let g : (Fin p → E) →ₗ[E] Ω[E⁄L] :=
    ∑ a, (LinearMap.proj a : (Fin p → E) →ₗ[E] E).smulRight (KaehlerDifferential.D L E (τ a))
  have hg : ∀ v : Fin p → E, g v = ∑ a, v a • KaehlerDifferential.D L E (τ a) := by
    intro v; simp [g]
  let f := (exteriorPower.ιMulti E p).compLinearMap g
  have key := exterior_power_basis_det (Pi.basisFun E (Fin p)) f c
  have h1 : f c = kaehler_differential_wedge L p y := by
    simp only [f, AlternatingMap.compLinearMap_apply, kaehler_differential_wedge]
    congr 1; funext i; rw [hg, hc]
  have h2 : f (Pi.basisFun E (Fin p)) = kaehler_differential_wedge L p τ := by
    simp only [f, AlternatingMap.compLinearMap_apply, kaehler_differential_wedge]
    congr 1; funext i; rw [hg]; simp [Pi.single_apply]
  have h3 : (Pi.basisFun E (Fin p)).det c = (Matrix.of c).det := by
    rw [Module.Basis.det_apply, ← Matrix.det_transpose]; congr 1
  rw [← h1, ← h2, ← h3, key]

end main_theorem_9

theorem main_theorem_9 : prop_chain_to_m := by
  intro hD L K _ _ _ _ E p τ y hτ
  obtain ⟨-, hB, -⟩ := hD L E p
  have h_deformation := (hB τ hτ).1
  have hc : ∀ i, ∃ c : Fin p → E,
      ∑ a, c a • KaehlerDifferential.D L E (τ a) = KaehlerDifferential.D L E (y i) := by
    intro i
    have : KaehlerDifferential.D L E (y i) ∈
        Submodule.span E (Set.range fun a => KaehlerDifferential.D L E (τ a)) := by
      rw [h_deformation]; trivial
    exact (Submodule.mem_span_range_iff_exists_fun E).mp this
  choose c hc using hc
  refine ⟨(Matrix.of c).det, main_theorem_9.kaehler_differential_determinant τ y c (fun i => (hc i).symm), ?_⟩
  intro D
  have h_d_eq_eval : ∀ a i, D a (y i : K) = ∑ b, (c i b : K) * D a (τ b : K) := by
    intro a i
    let D' : Derivation L E K := (D a).compAlgebraMap E
    have h := congrArg D'.liftKaehlerDifferential (hc i)
    simp only [map_sum, map_smul, Derivation.liftKaehlerDifferential_comp_D] at h
    rw [← show D' (y i) = D a (y i : K) from rfl, ← h]
    rfl
  dsimp only [reindexed_matrix_det]
  have h_matrix_def_2 : (Matrix.of fun a i => D a (y i : K)) =
      (Matrix.of fun a i => D a (τ i : K)) * (Matrix.of fun i b => (c i b : K)).transpose := by
    ext a i; simp [Matrix.mul_apply, h_d_eq_eval, mul_comm]
  rw [h_matrix_def_2, Matrix.det_mul, Matrix.det_transpose, mul_comm]
  congr 1
  rw [show ((Matrix.of c).det : K) = algebraMap E K (Matrix.of c).det from rfl, RingHom.map_det]
  rfl

end bounded_height_framework.height_valuation_transfer
