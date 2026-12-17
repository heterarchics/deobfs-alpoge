import Mathlib
import Background.differential_ideal_closure
import Background.derivation_ideal_closure
import Background.derivation_descend_quotient

namespace ideal_sheaf_smooth_resolution

variable (k : Type*) [CommRing k] {S T : Type*} [CommRing S] [CommRing T]
  [Algebra k S] [Algebra k T]

theorem saturation_map_le_variety (f : S →ₐ[k] T)
    (hf : Function.Surjective f) (J : Ideal S) :
    Ideal.map f.toRingHom (deriv_closure_of_ideal k (RingHom.ker f.toRingHom) J)
      ≤ derivation_closure_ideal k (Ideal.map f.toRingHom J) := by
  rw [Ideal.map_le_iff_le_comap, colon_mem_iff]
  constructor
  · intro x hx
    rw [Ideal.mem_comap]
    exact differential_ideal_contains_original k (Ideal.map f.toRingHom J) (Ideal.mem_map_of_mem f.toRingHom hx)
  · intro D hD x hx
    have hD' : ∀ s ∈ RingHom.ker f.toRingHom, D s ∈ RingHom.ker f.toRingHom :=
      (derivations_stabilizing_ideal_iff k (RingHom.ker f.toRingHom) D).mp hD
    have hmem : f x ∈ Ideal.map f.toRingHom J := Ideal.mem_map_of_mem f.toRingHom hx
    have h2 := derivation_maps_into_differential_ideal k (Ideal.map f.toRingHom J)
      (derivation_pushforward f hf D hD') hmem
    rw [derivation_pushforward_apply] at h2
    rw [Ideal.mem_comap]
    exact h2

theorem saturation_r_map_le_variety_r (f : S →ₐ[k] T)
    (hf : Function.Surjective f) (r : ℕ) (J : Ideal S) :
    Ideal.map f.toRingHom (colon_iterate k (RingHom.ker f.toRingHom) r J)
      ≤ jacobic_iterate k r (Ideal.map f.toRingHom J) := by
  induction r with
  | zero => exact le_rfl
  | succ r ih =>
      rw [colon_iterate_succ, jacobic_iterate_succ]
      exact (saturation_map_le_variety k f hf _).trans (differential_ideal_monotone k ih)

theorem saturation_map_le_variety_ker (f : S →ₐ[k] T)
    (hf : Function.Surjective f) {P : Ideal S} (hP : P = RingHom.ker f.toRingHom)
    (J : Ideal S) :
    Ideal.map f.toRingHom (deriv_closure_of_ideal k P J) ≤ derivation_closure_ideal k (Ideal.map f.toRingHom J) := by
  subst hP
  exact saturation_map_le_variety k f hf J

theorem saturation_r_map_le_variety_r_ker (f : S →ₐ[k] T)
    (hf : Function.Surjective f) {P : Ideal S} (hP : P = RingHom.ker f.toRingHom)
    (r : ℕ) (J : Ideal S) :
    Ideal.map f.toRingHom (colon_iterate k P r J)
      ≤ jacobic_iterate k r (Ideal.map f.toRingHom J) := by
  subst hP
  exact saturation_r_map_le_variety_r k f hf r J

end ideal_sheaf_smooth_resolution
