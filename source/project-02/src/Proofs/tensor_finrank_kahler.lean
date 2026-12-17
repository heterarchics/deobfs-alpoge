import Proofs.kaehler_differential_basis

namespace bounded_height_framework.main_multivariable_approximation.formally_smooth_jacobian

open TensorProduct bounded_height_framework.V.extended_scheme_height_properties

theorem finrank_tensor_at_bottom_stalk {S M F : Type} [CommRing S] [IsDomain S]
    [AddCommGroup M] [Module S M] [Module.Flat S M] [Module.Finite S M] [Field F] [Algebra S F] :
    Module.finrank F (F ⊗[S] M) = Module.rankAtStalk M (⊥ : PrimeSpectrum S) := by
  calc Module.finrank F (F ⊗[S] M) = Module.rankAtStalk (F ⊗[S] M) (⊥ : PrimeSpectrum F) :=
        (congrFun (Module.rankAtStalk_eq_finrank_of_free (R := F) (M := F ⊗[S] M)) ⊥).symm
    _ = Module.rankAtStalk M ((⊥ : PrimeSpectrum F).comap (algebraMap S F)) :=
        Module.rankAtStalk_baseChange _
    _ = Module.rankAtStalk M (⊥ : PrimeSpectrum S) :=
        (Module.rankAtStalk_eq_of_le_of_finite_of_flat M bot_le).symm

theorem finrank_kahler_constant_across_fields {k S L F : Type} [Field k] [CommRing S] [IsDomain S]
    [Algebra k S] [Algebra.Smooth k S] [Field L] [Algebra S L] [Field F] [Algebra S F] {d : ℕ}
    (hd : Module.finrank L (L ⊗[S] Ω[S⁄k]) = d) : Module.finrank F (F ⊗[S] Ω[S⁄k]) = d := by
  rw [finrank_tensor_at_bottom_stalk, ← hd, finrank_tensor_at_bottom_stalk]

theorem is_fraction_ring_of_subalgebra {k K : Type} [Field k] [Field K] [Algebra k K] (Y : auxiliary_polynomial_system_height_bound_transcendence k K)
    (b : Fin (Y.M + 1)) : IsFractionRing (Y.local_deriv_bound b) K := by
  set T : Set K := Set.range fun i => Y.x i / Y.x b
  have htop : IntermediateField.adjoin k T = ⊤ := by
    rw [eq_top_iff, ← Y.adjoin_eq_top_4, IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    have hx : Y.x i = (Y.x i / Y.x b) / (Y.x 0 / Y.x b) := by
      rw [Y.x_zero, div_div_div_cancel_right₀ (Y.x_ne b), div_one]
    rw [hx]
    exact div_mem (IntermediateField.subset_adjoin k T ⟨i, rfl⟩)
      (IntermediateField.subset_adjoin k T ⟨0, rfl⟩)
  refine .of_field _ _ fun z => ?_
  have hz : z ∈ IntermediateField.adjoin k T := htop ▸ IntermediateField.mem_top
  obtain ⟨a, ha, c, hc, rfl⟩ := IntermediateField.mem_adjoin_iff_div.mp hz
  exact ⟨⟨a, ha⟩, ⟨c, hc⟩, rfl⟩

theorem tensor_finrank_eq_n {k K : Type} [Field k] [CharZero k] [Field K] [Algebra k K] {n : ℕ}
    (Y : auxiliary_polynomial_system_height_bound_transcendence k K) (hK : has_transcendence_basis k K n) (b : Fin (Y.M + 1)) :
    Module.finrank K (K ⊗[Y.local_deriv_bound b] Ω[Y.local_deriv_bound b⁄k]) = n := by
  have := is_fraction_ring_of_subalgebra Y b
  have : Algebra.FormallyEtale (Y.local_deriv_bound b) K :=
    .of_isLocalization (nonZeroDivisors (Y.local_deriv_bound b))
  obtain ⟨ξ, hξ⟩ := hK
  obtain ⟨B, -⟩ := kaehler_differential_basis_exists_main_multivariable_approximation hξ
  rw [(KaehlerDifferential.isBaseChange_of_formallyEtale k (Y.local_deriv_bound b) K).equiv.finrank_eq,
    Module.finrank_eq_card_basis B, Fintype.card_fin]

end bounded_height_framework.main_multivariable_approximation.formally_smooth_jacobian
