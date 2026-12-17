import Proofs.span_submodule_heights
import Proofs.discriminant_splitting_bounds
import Proofs.discriminant_log_bounds_2
import Proofs.discriminant_local_ring_bounds
set_option autoImplicit false

open theta_abelian_variety_heights.P.number_field_discriminant_bounds in
theorem theta_abelian_variety_heights.P.exponential_growth_bound_main : theta_abelian_variety_heights.subfield_existence_discriminant_bound := by
  intro k Ω _ h0
  refine from_avg (I := fun p s => ∃ v, theta_abelian_variety_heights.Ab p v ∧ ∀ z, v z ≤ 1 → v (s z - z) < 1) (fun K _ _ => elliptic_torsion_conjecture.F.discriminant_and_local_ring_bounds.discriminant_factorization_bound) (fun L _ p hp d => ?_) k h0
    fun s P l h => ⟨P, l, fun p m => (h p m).elim fun s' a => a.1.elim fun v b => ⟨v, s', b.1, b.2, a.2⟩⟩
  obtain ⟨_, b⟩ := app_bot
  have := Fact.mk hp
  by_contra n
  refine discriminant_bound_number_field.unramified_prime_preserved_under_extension (K := ⊥) (by rw [b]; exact hp.not_dvd_one) (fun w m g a => by_contra fun o => ?_) d
  obtain ⟨E, a⟩ := a
  obtain ⟨v, v1, v2, v3⟩ := index_to_variable hp E.e (by simpa using (E.above _).1 m)
  exact n ⟨g.1, ⟨v, ⟨hp, v1, v2⟩, fun z l => by
    rw [v3] at l ⊢
    simpa only [pow_one] using a z l⟩, o⟩
