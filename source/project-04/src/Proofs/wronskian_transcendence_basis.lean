import Proofs.transcendence_basis_transfer_2
import Proofs.dvr_transcendence_basis

set_option autoImplicit false
namespace derivation_approximation_framework.wronskian_resultant_transcendence_invariance
open IntermediateField transcendence_bounded_freeness.dual_pair_separation.J Set

theorem wronskian_of_derivations_is_one {k K σ : Type} [Field k] [Field K] [Algebra k K] [Fintype σ] [DecidableEq σ] {D : σ → Derivation k K K} {z : σ → K}
    (h : ∀ a b, D a (z b) = if a = b then 1 else 0) : wronskian_det_derivation_valuation_bounds_6 D z = 1 := by
  have e : (Matrix.of fun a b => D a (z b)) = 1 := Matrix.ext fun a b => (h a b).trans Matrix.one_apply.symm
  unfold wronskian_det_derivation_valuation_bounds_6
  rw [e, Matrix.det_one]

theorem transcendence_basis_invariance (lifted_char_poly_eval : derivation_approximation_framework.implies_full_data) {k Ω R L L' τ κ I I' : Type} [Field k] [CharZero k] [Field Ω] [Field R] [Field L] [Field L']
    [Algebra k Ω] [Algebra Ω R] [Algebra Ω L] [Algebra Ω L'] [Algebra k L] [Algebra k L'] [IsScalarTower k Ω L] [IsScalarTower k Ω L']
    [Fintype τ] [DecidableEq τ] [Fintype κ] [DecidableEq κ] [Fintype I] [DecidableEq I] [Fintype I'] [DecidableEq I']
    {t : τ → Ω} {y : κ → R} {ι : I → R →ₐ[Ω] L} {ι' : I' → R →ₐ[Ω] L'} (e : I ≃ I') (α : L →ₐ[Ω] L')
    (hα : ∀ i a, α (ι i a) = ι' (e i) a) (fg : field_extension_finitely_generated k L) (tb : IsTranscendenceBasis k (Z t y ι)) {m c l : ℕ} {b : Fin l → Ω} {g : L}
    (h : good_function_structure_probabilistic_independence_bounds k t y ι m c b g) : good_function_structure_probabilistic_independence_bounds k t y ι' m c b (α g) := by
  intro D' hD' O hO
  obtain ⟨D, hD, -⟩ := (lifted_char_poly_eval k L fg _ _ tb).1
  have := hD.adjoin_separable
  obtain ⟨ε, hz⟩ : ∃ ε : τ ⊕ I × κ ≃ τ ⊕ I' × κ, ∀ a, α (Z t y ι a) = Z t y ι' (ε a) :=
    ⟨Equiv.sumCongr (Equiv.refl τ) (e.prodCongr (Equiv.refl κ)), fun a => by
      rcases a with a | ⟨i, a⟩
      · exact α.commutes _
      · exact hα i _⟩
  have key : ∀ u : τ ⊕ I × κ → L, wronskian_det_derivation_valuation_bounds_6 D' (fun a => α (u (ε.symm a))) = α (wronskian_det_derivation_valuation_bounds_6 D u) := by
    intro u
    have e1 : wronskian_det_derivation_valuation_bounds_6 (D' ∘ ε) (α.restrictScalars k ∘ u) = wronskian_det_derivation_valuation_bounds_6 D' (fun a => α (u (ε.symm a))) := by
      refine Eq.trans (congrArg Matrix.det ?_) (Matrix.det_submatrix_equiv_self ε _)
      ext a b
      exact congrArg (fun x => D' (ε a) (α (u x))) (ε.symm_apply_apply b).symm
    have e2 : wronskian_det_derivation_valuation_bounds_6 (D' ∘ ε) (α.restrictScalars k ∘ Z t y ι) = 1 := wronskian_of_derivations_is_one fun a b =>
      ((congrArg (D' (ε a)) (hz b)).trans (hD'.dual _ _)).trans (if_congr ε.apply_eq_iff_eq rfl rfl)
    rw [← e1, wronskian_jacobian_factorization (du := hD.dual) (j := α.restrictScalars k) (D' ∘ ε) u, e2, one_mul]
    rfl
  have ex : ∃ (u : τ ⊕ I × κ → L) (β a : L), (∀ i, α (u i) ∈ O) ∧ β ∈ insert 1 (range (algebraMap Ω L ∘ b)) ∧ α a ∈ O ∧
      a * (β ^ c * wronskian_det_derivation_valuation_bounds_6 D u ^ m) = g := by
    rcases valuation_ring_comap_dichotomy O hO.1 (α : L →+* L') with o | o
    · exact ⟨Z t y ι, 1, g, fun i => o _, mem_insert _ _, o _, by rw [wronskian_of_derivations_is_one hD.dual, one_pow, one_pow, mul_one, mul_one]⟩
    · obtain ⟨u, hu, l⟩ := h D hD _ ⟨o, fun a => by
        show α.restrictScalars k (algebraMap k L a) ∈ O
        rw [AlgHom.commutes]
        exact hO.2 a⟩
      obtain ⟨β, m, -, eβ⟩ := height_attained (algebraMap Ω L ∘ b) (O.comap (α : L →+* L'))
      beta_reduce at l
      rw [← eβ, ← map_pow, ← map_pow, ← map_mul] at l
      obtain ⟨a, idempotent_commutes_with_a⟩ := (ValuationSubring.valuation_le_iff _ _ _).1 l
      exact ⟨u, β, a, hu, m, a.2, idempotent_commutes_with_a⟩
  obtain ⟨u, β, a, hu, hβ, ha, rfl⟩ := ex
  refine ⟨fun a => α (u (ε.symm a)), fun _ => hu _, ?_⟩
  have l : O.valuation (α β) ≤ ht (algebraMap Ω L' ∘ b) O := by
    rcases hβ with rfl | ⟨i, rfl⟩
    · rw [map_one, map_one]
      exact height_one_le_derivation_approximation_framework _ _
    · exact (congrArg O.valuation (α.commutes (b i))).trans_le (valuation_le_height (algebraMap Ω L' ∘ b) O i)
  rw [key, map_mul α, map_mul α, map_pow α, map_pow α, map_mul, map_mul, map_pow, map_pow]
  exact (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 ha)).trans (mul_le_mul' (pow_le_pow_left' l c) le_rfl)

end derivation_approximation_framework.wronskian_resultant_transcendence_invariance
