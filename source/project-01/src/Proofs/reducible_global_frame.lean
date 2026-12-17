import Proofs.jacobian_valuation_model
import Proofs.valuation_subring_extension_4
set_option autoImplicit false

namespace derivation_frame_existence

theorem reducible_system_implies_global_frame_existence : reducible_to_good_system → global_frame_existence_property := by
  intro desc k K _ _ _ _ p m τ s m0 s0 h_intro_68
  obtain ⟨M, f, pair_zero_eq_eq, hσ, e⟩ := p_adic_quotient_completion.norm (K := K) s0
  choose σ hσ using hσ
  refine ⟨m * (M.card + 1), f, pair_zero_eq_eq, fun O Z h => ?_⟩
  obtain ⟨h_valuation_subring_6, e₀⟩ := p_adic_quotient_completion.ext (L := AlgebraicClosure K) O
  have n : ∀ i, s * algebraMap K _ (one_2 τ i) ≠ 0 := fun i => mul_ne_zero s0 ((map_ne_zero _).2 (Fin.cases one_ne_zero h_intro_68 i))
  have c : ∀ g : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K, (h_valuation_subring_6.comap (g : AlgebraicClosure K →+* AlgebraicClosure K)).comap (algebraMap K _) = O := fun g => by
    rw [← e₀]
    ext x
    show g (algebraMap K _ x) ∈ h_valuation_subring_6 ↔ algebraMap K _ x ∈ h_valuation_subring_6
    rw [g.commutes]
  have : Finite {t // t ∈ M} := M.finite_toSet
  obtain ⟨ρ, fr, hρ⟩ := desc k K (AlgebraicClosure K) (Fin (p + 1) ⊕ {t // t ∈ M}) p m O Z τ
    (Sum.elim (fun _ => h_valuation_subring_6) fun t => h_valuation_subring_6.comap (σ t.1 t.2 : AlgebraicClosure K →+* AlgebraicClosure K))
    (Sum.elim (fun i => s * algebraMap K _ (one_2 τ i)) fun _ => s * algebraMap K _ (one_2 τ 0)) m0 (by
      rintro (i | t)
      exacts [⟨e₀, n i, h _ e₀ i⟩, ⟨c _, n 0, h _ (c _) 0⟩])
  refine ⟨ρ, fr, fun i => ?_⟩
  have a : s * algebraMap K _ (one_2 τ i) * algebraMap K _ ρ ^ m ∈ h_valuation_subring_6 := hρ (.inl i)
  have b := p_adic_quotient_completion.pm h_valuation_subring_6 (algebraMap K _ ρ ^ m) M fun t ht => by
    have q : σ t ht (s * algebraMap K _ 1 * algebraMap K _ ρ ^ m) ∈ h_valuation_subring_6 := hρ (.inr ⟨t, ht⟩)
    rwa [map_one, mul_one, map_mul, map_pow, AlgEquiv.commutes, hσ] at q
  rw [← e₀]
  show algebraMap K (AlgebraicClosure K) _ ∈ h_valuation_subring_6
  rw [map_mul, map_mul, map_pow, e, pow_mul, pow_succ]
  convert neg_mem (mul_mem a b) using 1
  ring

end derivation_frame_existence
