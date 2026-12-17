import Proofs.valuation_approximation_hierarchy
import Proofs.ultraproduct_reduction_compat

noncomputable section
namespace bounded_height_framework.filter_structure_shift_lift_convexity.valuation_approximation_hierarchy
open valuation_derivation_degree.V Module IntermediateField Filter
open smooth_proper_integral_curve smooth_proper_integral_curve.derivation_interpolation_data ultraproduct_valuation_hierarchy

namespace transcendental_extension_generation

section
variable {K L : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field L] [Algebra K L] [transcendence_cone_data K L]

theorem transcendental_extension_degree_n (h : combinatorial_structure_probabilistic_independence_bounds_2) (n : ℕ) (hn : 2 * genus_2 K L ≤ n) :
    ∃ x : L, Transcendental K x ∧ finrank K⟮x⟯ L = n + 1 := by
  classical
  obtain ⟨t, ht, -⟩ := transcendence_cone_data.ex (k := K) (F := L)
  obtain ⟨P, -⟩ := exists_place_over_prime ht 0
  have a := (h K L).1 (Finsupp.single P (n : ℤ)) (by rw [Finsupp.degree_single]; omega)
  have b := (h K L).1 (Finsupp.single P (n + 1 : ℤ)) (by rw [Finsupp.degree_single]; omega)
  rw [Finsupp.degree_single] at a b
  have le : bounded_element_submodule (Finsupp.single P (n : ℤ)) ≤ bounded_element_submodule (Finsupp.single P (n + 1 : ℤ)) :=
    frame_rank_monotone (Finsupp.single_le_single.2 (by omega))
  obtain ⟨x, x1, C0prime_lower_bound⟩ := SetLike.exists_of_lt (le.lt_of_ne fun e => by
    rw [bounded_dimension, ← e, ← bounded_dimension] at b
    omega)
  have x0 : x ≠ 0 := fun e => C0prime_lower_bound (e ▸ zero_mem _)
  rw [mem_bounded_iff_valuation_lower_bound x0] at x1 C0prime_lower_bound
  have off : ∀ Q ≠ P, 0 ≤ Q.to_fin_conversion x := fun Q q => by simpa [Finsupp.single_eq_of_ne q] using x1 Q
  have o : P.to_fin_conversion x = -(n + 1) := by
    have := x1 P
    rw [Finsupp.single_eq_same] at this
    by_contra c
    refine C0prime_lower_bound fun Q => ?_
    rcases eq_or_ne Q P with rfl | q
    · rw [Finsupp.single_eq_same]; omega
    · simpa [Finsupp.single_eq_of_ne q] using off Q q
  have tr : Transcendental K x := transcendental_iff_not_in_range.2 fun ⟨c, e⟩ => by
    rw [← e, P.valuation_complex_scalar_zero] at o
    omega
  have e : (monomial_weight K x)⁻ = Finsupp.single P (n + 1 : ℤ) := Finsupp.ext fun Q => by
    change (monomial_weight K x Q)⁻ = _
    rw [valuation_of_element]
    rcases eq_or_ne Q P with rfl | q
    · rw [Finsupp.single_eq_same, o, negPart_neg, posPart_eq_self.2 (by omega)]
    · rw [Finsupp.single_eq_of_ne q, negPart_eq_zero.2 (off Q q)]
  have := transcendental_negative_degree tr
  rw [e, Finsupp.degree_single] at this
  exact ⟨x, tr, by omega⟩

theorem divisor_equiv_exists (h : combinatorial_structure_probabilistic_independence_bounds_2) : ∃ x y : L, Transcendental K x ∧ finrank K⟮x⟯ L ≤ 2 * genus_2 K L + 2 ∧
    (monomial_weight K y)⁻.degree ≤ (2 * genus_2 K L + 2 : ℕ) ∧ K⟮x, y⟯ = ⊤ := by
  obtain ⟨x, x1, C0prime_lower_bound⟩ := transcendental_extension_degree_n (K := K) (L := L) h _ le_rfl
  obtain ⟨y, parameter_y_at_least_one, y2⟩ := transcendental_extension_degree_n (K := K) (L := L) h _ (Nat.le_succ _)
  refine ⟨x, y, x1, by omega, by rw [transcendental_negative_degree parameter_y_at_least_one, y2], finrank_eq_one_iff_eq_top.1 ?_⟩
  have a := finrank_dvd_of_le_left (adjoin.mono K {x} {x, y} (by simp))
  have b := finrank_dvd_of_le_left (adjoin.mono K {y} {x, y} (by simp))
  rw [C0prime_lower_bound] at a
  rw [y2] at b
  exact Nat.dvd_one.1 ((Nat.dvd_add_right a).1 b)

end

theorem transcendental_restrict_scalars_finite_dim {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {x : Ω} (tr : Transcendental K x)
    (F : IntermediateField K⟮x⟯ Ω) [FiniteDimensional K⟮x⟯ F] : transcendence_cone_data K (F.restrictScalars K) := by
  let L : IntermediateField K Ω := F.restrictScalars K
  let t : L := ⟨x, F.algebraMap_mem (AdjoinSimple.gen K x)⟩
  have tt : Transcendental K t := (transcendental_algebraMap_iff (algebraMap L Ω).injective).1 tr
  have e0 : K⟮t⟯.map L.val = K⟮x⟯ := by rw [adjoin_map]; simp [t]
  exact ⟨t, tt, Module.Finite.of_equiv_equiv (A₁ := K⟮x⟯) (B₁ := F)
    ((K⟮t⟯.equivMap L.val).trans (equivOfEq e0)).symm.toRingEquiv (RingEquiv.refl _) (by
      ext a
      obtain ⟨a, rfl⟩ := ((K⟮t⟯.equivMap L.val).trans (equivOfEq e0)).surjective a
      exact congrArg (fun z : K⟮t⟯ => ((z : L) : Ω)) (AlgEquiv.symm_apply_apply _ a))⟩

end transcendental_extension_generation

open transcendental_extension_generation in
theorem core_existence_from_depth (h : prop_level_13) : valuation_approximation_hierarchy.Core := by
  classical
  intro 𝒰 E L _ _ _ K Ω _ _ _ _ e ℓ he hl hψ _ _ _ _ g hg
  choose x y x1 C0prime_lower_bound parameter_y_at_least_one top using fun k => divisor_equiv_exists (K := E k) (L := L k) h.construct_jacket_instance
  simp only [hg] at C0prime_lower_bound parameter_y_at_least_one
  have tr := (pole_instance.ultraproduct_transfer_3 𝒰 E L K Ω e ℓ he hl hψ x x1).1
  have alg : ∀ (n : ℕ) (w : ∀ k, L k), (∀ᶠ k in 𝒰, (monomial_weight (E k) (w k))⁻.degree ≤ n) → IsAlgebraic K⟮ℓ x⟯ (ℓ w) := by
    intro n w hw
    by_cases ev : ∀ᶠ k in 𝒰, w k ∈ Set.range (algebraMap (E k) (L k))
    · have : ∀ k, ∃ a, w k ∈ Set.range (algebraMap (E k) (L k)) → algebraMap (E k) (L k) a = w k := fun k => by
        by_cases c : w k ∈ Set.range (algebraMap (E k) (L k))
        · exact c.imp fun _ a _ => a
        · exact ⟨0, fun c' => (c c').elim⟩
      choose a ha using this
      rw [← (ultraproduct_reduction_compatibility.map_eq_iff_x hl).2 (ev.mono ha), ← hψ]
      exact (isAlgebraic_algebraMap _).tower_top _
    rw [← Ultrafilter.eventually_not] at ev
    let N := max n (2 * g + 2)
    have : ∀ k, ∃ G : MvPolynomial (Fin 2) (E k), (G ≠ 0 ∧ G.totalDegree ≤ 2 * N) ∧ ((∀ j,
        Transcendental (E k) (![x, w] j k) ∧ FiniteDimensional (E k)⟮![x, w] j k⟯ (L k) ∧
        finrank (E k)⟮![x, w] j k⟯ (L k) ≤ N) → MvPolynomial.aeval (fun j => ![x, w] j k) G = 0) := fun k => by
      by_cases c : ∀ j, Transcendental (E k) (![x, w] j k) ∧ FiniteDimensional (E k)⟮![x, w] j k⟯ (L k) ∧
        finrank (E k)⟮![x, w] j k⟯ (L k) ≤ N
      · obtain ⟨G, a1, a2, a3⟩ := pole_instance.integral_degree_bound_2 _ _ _ _ c
        exact ⟨G, ⟨a1, a2⟩, fun _ => a3⟩
      · exact ⟨1, ⟨one_ne_zero, by simp⟩, fun c' => (c c').elim⟩
    choose G g1 g2 using this
    obtain ⟨G', a1, -, -, a_le_t_minus_invR_times_J_with_Q⟩ := pole_instance.fin_two_finiteness 𝒰 E L K Ω e ℓ he hl hψ _ G g1
    refine ((pole_instance.transc_deg_bound K Ω 0 (fun i => ℓ (![x, w] i)) G').2 0 tr).1 a1 ((a_le_t_minus_invR_times_J_with_Q _).trans ((hl.2 _).2 ?_)) 1
    filter_upwards [ev, hw] with k a b
    have t := transcendental_iff_not_in_range.2 a
    rw [transcendental_negative_degree t, Nat.cast_le] at b
    exact g2 k (Fin.forall_fin_two.2 ⟨⟨x1 k, transcendental_finite_dimensional_valuation_derivation_degree (x1 k), (C0prime_lower_bound k).trans (le_max_right _ _)⟩, t, transcendental_finite_dimensional_valuation_derivation_degree t,
      b.trans (le_max_left _ _)⟩)
  have ay := alg _ y (.of_forall parameter_y_at_least_one)
  let F : IntermediateField K⟮ℓ x⟯ Ω := K⟮ℓ x⟯⟮ℓ y⟯
  have fin : FiniteDimensional K⟮ℓ x⟯ F := adjoin.finiteDimensional ay.isIntegral
  have hx : ℓ x ∈ F.restrictScalars K := F.algebraMap_mem (AdjoinSimple.gen K (ℓ x))
  have cl : ∀ z, IsAlgebraic K⟮ℓ x⟯ z → z ∈ F.restrictScalars K := fun z hz => by
    refine (sup_le (adjoin_simple_le_iff.2 hx) (adjoin_le_iff.2 (Set.range_subset_iff.2 ?_)) : _ ≤ F.restrictScalars K)
      (pole_instance.ultraproduct_adjoin_transfer 𝒰 E L K Ω e ℓ he hl hψ x (2 * g + 2) 2 ![x, y]
        (fun k => ⟨x1 k, transcendental_finite_dimensional_valuation_derivation_degree (x1 k), C0prime_lower_bound k, top_le_iff.1 ((top k).ge.trans (adjoin.mono _ _ _ ?_))⟩)
        (Fin.forall_fin_two.2 ⟨isAlgebraic_algebraMap (AdjoinSimple.gen K (ℓ x)), ay⟩) z hz)
    · exact Fin.forall_fin_two.2 ⟨hx, mem_adjoin_simple_self K⟮ℓ x⟯ (ℓ y)⟩
    · exact Set.pair_subset ⟨0, rfl⟩ ⟨1, rfl⟩
  exact ⟨F.restrictScalars K, transcendental_restrict_scalars_finite_dim tr F, fun z hz => cl z ((show IsAlgebraic F z from hz).restrictScalars _),
    fun n w hw => cl _ (alg n w hw)⟩

end bounded_height_framework.filter_structure_shift_lift_convexity.valuation_approximation_hierarchy
