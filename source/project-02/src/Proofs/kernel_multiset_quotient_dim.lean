import Proofs.fiberwise_factorization_shift
import Proofs.rank_quotient_kernel
import Proofs.dedekind_from_aeval

noncomputable section

open Set Polynomial
open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.resolution_approximation_system.analytic_shift_and_subalgebra
open discriminant_fiber_algebra (dual_tangent_basis_schmidt_evertse_ferretti_toolkit_3 adjoin_element_of_sequence)

private theorem multiset_ker_lift {A : Type} [CommRing A] [Algebra ℂ A] {S : Set (A →ₐ[ℂ] ℂ)}
    (t : Multiset (Ideal A)) (ht : ∀ P ∈ t, ∃ x ∈ S, RingHom.ker x = P) :
    ∃ s : Multiset (A →ₐ[ℂ] ℂ), (∀ x ∈ s, x ∈ S) ∧ (s.map fun x => RingHom.ker x) = t := by
  induction t using Multiset.induction_on with
  | empty => exact ⟨0, by simp, rfl⟩
  | cons P t ih =>
    obtain ⟨x, hx, rfl⟩ := ht P (Multiset.mem_cons_self P t)
    obtain ⟨s, hs, rfl⟩ := ih fun Q hQ => ht Q (Multiset.mem_cons_of_mem hQ)
    exact ⟨x ::ₘ s, Multiset.forall_mem_cons.2 ⟨hx, hs⟩, Multiset.map_cons _ _ _⟩

private theorem kernel_inequality_implies_equality_of_homomorphisms {A : Type} [CommRing A] [Algebra ℂ A] {x x' : A →ₐ[ℂ] ℂ}
    (h : RingHom.ker x ≤ RingHom.ker x') : x = x' := by
  ext y
  have : y - algebraMap ℂ A (x y) ∈ RingHom.ker x' := h (by simp [RingHom.mem_ker])
  rw [RingHom.mem_ker, map_sub, AlgHom.commutes, sub_eq_zero] at this
  exact this.symm

private theorem multiset_replicate_two_exists {α : Type*} [DecidableEq α] {s : Multiset α}
    (h : s.toFinset.card < Multiset.card s) : ∃ x, Multiset.replicate 2 x ≤ s := by
  by_contra hc
  push Not at hc
  have hnd : s.Nodup := Multiset.nodup_iff_count_le_one.2 fun x => by
    by_contra hx
    exact hc x (Multiset.le_count_iff_replicate_le.1 (by omega))
  rw [Multiset.toFinset_card_of_nodup hnd] at h
  exact lt_irrefl _ h

theorem quotient_finite_dim_over_base : quotient_finite_over_base := by
  classical
  intro A k φ b hb hA
  have := hb.dedekind_domain_from_hypothesis hA
  have kernel_nonzero : ∀ β : ℂ, φ - algebraMap ℂ A β ≠ 0 := fun β h =>
    X_sub_C_ne_zero β (hb.alg_indep_eval_injective (by simpa using h))
  have existence_of_differentiable_determinant_function : ∀ x : A →ₐ[ℂ] ℂ, RingHom.ker x ≠ ⊥ := fun x h =>
    kernel_nonzero (x φ) (Ideal.mem_bot.1 (h ▸ by simp [RingHom.mem_ker]))
  refine ⟨fun l => ?_, fun β hk => ?_⟩
  · have h := discriminant_fiber_algebra.rank_quotient_multiset_kernel_prod (l : Multiset (A →ₐ[ℂ] ℂ)) fun x _ => existence_of_differentiable_determinant_function x
    rwa [Multiset.map_coe, Multiset.prod_coe, Multiset.coe_card] at h
  have hI : Ideal.span {φ - algebraMap ℂ A β} ≠ ⊥ := by simpa using kernel_nonzero β
  obtain ⟨s, hs, hst⟩ := multiset_ker_lift (S := adjoin_element_of_sequence φ β)
    (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {φ - algebraMap ℂ A β})) fun P hP =>
      hb.prime_ideal_complex_point β P (Ideal.isPrime_of_prime (UniqueFactorizationMonoid.prime_of_normalized_factor P hP))
        (Ideal.dvd_span_singleton.1 (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hP))
  have H_product_rule : (s.map fun x => RingHom.ker x).prod = Ideal.span {φ - algebraMap ℂ A β} := by
    rw [hst, Ideal.prod_normalizedFactors_eq_self hI]
  have hcard : Multiset.card s = k := by
    have h := discriminant_fiber_algebra.rank_quotient_multiset_kernel_prod s fun x _ => existence_of_differentiable_determinant_function x
    rw [H_product_rule, hb.quotient_rank_equals_k] at h
    exact_mod_cast h.symm
  have h_cone_admissibility : adjoin_element_of_sequence φ β = s.toFinset := by
    refine Set.ext fun x => ⟨fun hx => ?_, fun hx => hs x (Multiset.mem_toFinset.1 hx)⟩
    have hle : (s.map fun x => RingHom.ker x).prod ≤ RingHom.ker x := by
      rw [H_product_rule, Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, map_sub, show x φ = β from hx]
      simp
    obtain ⟨x', hx', h⟩ := ((RingHom.ker_isPrime x).multiset_prod_map_le _).1 hle
    exact Multiset.mem_toFinset.2 (kernel_inequality_implies_equality_of_homomorphisms h ▸ hx')
  rw [h_cone_admissibility, Set.ncard_coe_finset, ← hcard] at hk
  obtain ⟨x, hx⟩ := multiset_replicate_two_exists hk
  refine ⟨x, ?_⟩
  have e2 : ((Multiset.replicate 2 x).map fun x => RingHom.ker x).prod = RingHom.ker x ^ 2 := by
    simp [pow_two]
  rw [← e2, ← Ideal.dvd_span_singleton, ← H_product_rule]
  exact Multiset.prod_dvd_prod_of_le (Multiset.map_le_map hx)

end bounded_height_framework.height_bound_conjectures_2.resolution_approximation_system.analytic_shift_and_subalgebra
