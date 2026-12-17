import Proofs.degree_finrank_bounds
import Proofs.hilbert_nullstellensatz_alg_indep

set_option autoImplicit false
noncomputable section
namespace transcendence_main_conjectures.degree_bounds_nullstellensatz.S
open MvPolynomial Set

theorem S_isomorphism_implies_property (iso : transcendence_main_conjectures.S.isolated_zero_encard_bound) : transcendence_main_conjectures.S.variety_cover_bound := by
  intro k _ _ _ ι _ δ T h
  classical
  refine ⟨_, (encard_image_le _ _).trans ?_, block_to_move_alt T, ?_⟩
  · obtain ⟨Ω, _, _, _, t, ht⟩ : ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra k Ω) (_ : IsAlgClosed Ω) (t : ι → Ω), AlgebraicIndependent k t := ⟨_, _, _, inferInstance, _, ite_one_zero⟩
    have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap k Ω).injective
    choose T' a b using fun I : Set ι => exists_extension_with_degree_bound T I t h
    refine (encard_le_encard fun p m => ?_).trans ((encard_cover_bound Finset.univ _ _ fun I : Set ι =>
      (encard_image_le (fun x : ι → Ω => RingHom.ker (aeval x : MvPolynomial ι k →ₐ[k] Ω)) _).trans (iso Ω ι (δ + 1) (T' I) (a I))).trans_eq ?_)
    · obtain ⟨I, x, e, q⟩ := weighted_pair_construction ht m
      refine mem_iUnion₂.2 ⟨I, Finset.mem_univ I, x, ?_, e.symm⟩
      rw [b I]
      exact q
    · rw [Finset.card_univ, Fintype.card_set, ← Nat.cast_mul, ← mul_pow]
      rfl
  · rintro _ ⟨p, m, rfl⟩
    have := m.1.1
    refine ⟨⟨p, Set.ext fun x => ⟨fun a => ⟨trivial, a⟩, fun a => a.2⟩⟩, nonempty_iff_ne_empty.2 fun e => this.one_notMem ((hilbert_nullstellensatz p 1).1 (by simp [e])), fun A B z => ?_⟩
    exact (this.mem_or_mem ((hilbert_nullstellensatz p _).1 z)).imp (hilbert_nullstellensatz p A).2 (hilbert_nullstellensatz p B).2
end transcendence_main_conjectures.degree_bounds_nullstellensatz.S
