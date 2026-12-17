import Proofs.rank_quotient_kernel
import Proofs.dedekind_from_aeval

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.discriminant_fiber_algebra
open integral_covering_and_lifting

private theorem multiset_repeated_element_existence {α : Type*} [DecidableEq α] {s : Multiset α}
    (h : s.toFinset.card + 1 < s.card) : ∃ x x', {x, x, x} ≤ s ∨ {x, x, x', x'} ≤ s := by
  have hc : 1 < (s - s.dedup).card := by
    rw [Multiset.card_sub (Multiset.dedup_le s), ← Multiset.card_toFinset]
    omega
  obtain ⟨x, hx⟩ := Multiset.card_pos_iff_exists_mem.1 (zero_lt_one.trans hc)
  obtain ⟨x', hx'⟩ := Multiset.card_pos_iff_exists_mem.1
    (show 0 < ((s - s.dedup).erase x).card by rw [Multiset.card_erase_of_mem hx, Nat.pred_eq_sub_one]; omega)
  have h1 := Multiset.one_le_count_iff_mem.2 hx
  have h2 := Multiset.one_le_count_iff_mem.2 hx'
  rw [Multiset.count_sub, Multiset.count_dedup] at h1
  refine ⟨x, x', ?_⟩
  rcases eq_or_ne x' x with rfl | kernel_nonzero
  · rw [Multiset.count_erase_self, Multiset.count_sub, Multiset.count_dedup,
      ite_eq_left (Multiset.mem_of_le (Multiset.sub_le_self _ _) hx)] at h2
    exact Or.inl (Multiset.le_count_iff_replicate_le.1 (show 3 ≤ _ by omega))
  · rw [Multiset.count_erase_of_ne kernel_nonzero, Multiset.count_sub, Multiset.count_dedup,
      ite_eq_left (Multiset.mem_of_le (Multiset.sub_le_self _ _) (Multiset.mem_of_mem_erase hx'))] at h2
    rw [ite_eq_left (Multiset.mem_of_le (Multiset.sub_le_self _ _) hx)] at h1
    refine Or.inr (Multiset.le_iff_count.2 fun y => ?_)
    simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton]
    split_ifs <;> subst_vars <;> first | omega | exact absurd rfl kernel_nonzero

private theorem multiset_ker_lift {A : Type} [CommRing A] [Algebra ℂ A] {S : Set (A →ₐ[ℂ] ℂ)} (t : Multiset (Ideal A))
    (ht : ∀ P ∈ t, ∃ x ∈ S, RingHom.ker x = P) :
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

theorem kaehler_differential_rank_bound : sphere_quadruple_bounds := by
  classical
  intro A k φ b β hb hA
  have := hb.dedekind_domain_from_hypothesis hA
  have kernel_nonzero : ∀ β : ℂ, φ - algebraMap ℂ A β ≠ 0 := fun β h =>
    X_sub_C_ne_zero β (hb.alg_indep_eval_injective (by simpa using h))
  have existence_of_differentiable_determinant_function : ∀ x : A →ₐ[ℂ] ℂ, RingHom.ker x ≠ ⊥ := fun x h =>
    kernel_nonzero (x φ) (Ideal.mem_bot.1 (h ▸ by simp [RingHom.mem_ker]))
  have eval_one_neg_three_sum_twelve : ∀ x : A →ₐ[ℂ] ℂ, (({x, x, x} : Multiset _).map fun x => RingHom.ker x).prod = RingHom.ker x ^ 3 :=
    fun x => by simp [pow_succ, mul_assoc]
  have eval_one_plus_three_sum_twelve : ∀ x x' : A →ₐ[ℂ] ℂ, (({x, x, x', x'} : Multiset _).map fun x => RingHom.ker x).prod =
      RingHom.ker x ^ 2 * RingHom.ker x' ^ 2 := fun x x' => by simp [pow_succ, mul_assoc]
  refine ⟨fun x x' => ⟨?_, ?_⟩, fun hk => ?_⟩
  · rw [← eval_one_neg_three_sum_twelve, rank_quotient_multiset_kernel_prod _ fun x _ => existence_of_differentiable_determinant_function x]
    simp
  · rw [← eval_one_plus_three_sum_twelve, rank_quotient_multiset_kernel_prod _ fun x _ => existence_of_differentiable_determinant_function x]
    simp
  have hI : Ideal.span {φ - algebraMap ℂ A β} ≠ ⊥ := by simpa using kernel_nonzero β
  obtain ⟨s, hs, hst⟩ := multiset_ker_lift (S := adjoin_element_of_sequence φ β)
    (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {φ - algebraMap ℂ A β})) fun P hP =>
      hb.prime_ideal_complex_point β P (Ideal.isPrime_of_prime (UniqueFactorizationMonoid.prime_of_normalized_factor P hP))
        (Ideal.dvd_span_singleton.1 (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hP))
  have H_product_rule : (s.map fun x => RingHom.ker x).prod = Ideal.span {φ - algebraMap ℂ A β} := by
    rw [hst, Ideal.prod_normalizedFactors_eq_self hI]
  have hcard : s.card = k := by
    have h := rank_quotient_multiset_kernel_prod s fun x _ => existence_of_differentiable_determinant_function x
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
  obtain ⟨x, x', h⟩ := multiset_repeated_element_existence hk
  refine ⟨x, x', h.imp (fun h => ?_) fun h => ?_⟩
  · rw [← eval_one_neg_three_sum_twelve, ← Ideal.dvd_span_singleton, ← H_product_rule]
    exact Multiset.prod_dvd_prod_of_le (Multiset.map_le_map h)
  · rw [← eval_one_plus_three_sum_twelve, ← Ideal.dvd_span_singleton, ← H_product_rule]
    exact Multiset.prod_dvd_prod_of_le (Multiset.map_le_map h)

end bounded_height_framework.height_bound_conjectures_2.discriminant_fiber_algebra
