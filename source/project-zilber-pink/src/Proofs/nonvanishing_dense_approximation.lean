module
public import Proofs.integral_criterion_algebra_homs

@[expose] public section

namespace bounded_height_framework.gaussian_theta_transformations

open Filter Topology

private theorem nonzero_poly_dense_approximation {d : ℕ} {p : MvPolynomial (Fin d) ℂ} (hp : p ≠ 0)
    (z : Fin d → ℂ) : ∃ s : ℕ → Fin d → ℂ, Tendsto s atTop (𝓝 z) ∧
      ∀ n, MvPolynomial.eval (s n) p ≠ 0 := by
  refine (frequently_iff_seq_forall (l := 𝓝 z)
    (p := fun x => MvPolynomial.eval x p ≠ 0)).mp ?_
  by_contra h
  rw [not_frequently] at h
  apply hp
  have h0 : Set.EqOn (fun x => MvPolynomial.eval x p) 0 Set.univ :=
    (AnalyticOnNhd.eval_mvPolynomial p).eqOn_zero_of_preconnected_of_eventuallyEq_zero
      isPreconnected_univ (Set.mem_univ z) (h.mono fun x hx => not_not.mp hx)
  exact MvPolynomial.funext fun x => by simpa using h0 (Set.mem_univ x)

theorem algebra_hom_extension_implies_nonvanishing : implication_prop_2 := by
  intro hlift B _ _ _ _ u hu y₀
  obtain ⟨d, g, hg, hgi⟩ := exists_integral_inj_algHom_of_fg ℂ B
  set t : Fin d → B := fun i => g (MvPolynomial.X i)
  have h_sum_le_tower : MvPolynomial.aeval t = g := (MvPolynomial.aeval_unique g).symm
  have hind : AlgebraicIndependent ℂ t := by
    rw [algebraicIndependent_iff_injective_aeval, h_sum_le_tower]
    exact hg
  have hmem : ∀ q, g q ∈ Algebra.adjoin ℂ (Set.range t) := fun q => by
    rw [Algebra.adjoin_range_eq_range_aeval, h_sum_le_tower]
    exact g.mem_range_self q
  let ψ := g.codRestrict (Algebra.adjoin ℂ (Set.range t)) hmem
  have hint : Algebra.IsIntegral (Algebra.adjoin ℂ (Set.range t)) B := by
    refine ⟨fun b => ?_⟩
    obtain ⟨q, hqm, hq⟩ := hgi b
    refine ⟨q.map ψ.toRingHom, hqm.map _, ?_⟩
    rw [Polynomial.eval₂_map]
    exact hq
  obtain ⟨c, hc, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (Ideal.under_ne_bot_of_integral_mem (R := Algebra.adjoin ℂ (Set.range t)) hu
      (Ideal.mem_span_singleton_self u) (Algebra.IsIntegral.isIntegral u))
  have hdvd : u ∣ (c : B) := Ideal.mem_span_singleton.mp hc
  obtain ⟨p, hp⟩ : ∃ p, g p = c := by
    have h_basis_ext : (c : B) ∈ (MvPolynomial.aeval (R := ℂ) t).range := by
      rw [← Algebra.adjoin_range_eq_range_aeval ℂ t]
      exact c.2
    rw [h_sum_le_tower] at h_basis_ext
    exact h_basis_ext
  have hp0 : p ≠ 0 := by
    rintro rfl
    apply hc0
    ext
    simp [← hp]
  obtain ⟨s, hs, exists_integer_valued_element_sharing_kernel⟩ := nonzero_poly_dense_approximation hp0 fun i => y₀ (t i)
  obtain ⟨x, hxt, hx⟩ := hlift B d t hind hint y₀ s hs
  refine ⟨x, fun n h0 => exists_integer_valued_element_sharing_kernel n ?_, hx⟩
  have key : x n (g p) = MvPolynomial.eval (fun i => x n (t i)) p := by
    rw [← h_sum_le_tower]
    change ((x n).comp (MvPolynomial.aeval t)) p = _
    rw [MvPolynomial.comp_aeval]
    rfl
  obtain ⟨a, ha⟩ := hdvd
  have hs' : (fun i => x n (t i)) = s n := funext (hxt n)
  rw [← hs', ← key, hp, ha, map_mul, h0, zero_mul]

end bounded_height_framework.gaussian_theta_transformations
