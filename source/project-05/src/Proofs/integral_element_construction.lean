module
public import Proofs.denominator_clearing

@[expose] public section

noncomputable section
namespace bounded_height_framework.valid_construction.bivariate_transcendence_valuation
open Polynomial IntermediateField

namespace prop_lift_preservation_f

section Cases
variable {f : lie_adjoint_and_bilinear_forms}

theorem derivative_leading_coeff_nonzero (hd : 1 ≤ f.natDegree) : ι (derivative f) ≠ 0 := by
  rw [ι, ne_eq, map_eq_zero_iff _ (IsFractionRing.injective lie_adjoint_and_bilinear_forms E)]
  intro h
  have := derivative_eq_zero.1 h
  omega

theorem integral_element_times_coefficient {z : E} (hz : IsIntegral (Algebra.adjoin (ℚ⟮ι f⟯) {ι (C X)}) z) :
    ∃ c ∈ range_comp_through_C f, c ≠ 0 ∧ ∃ g : lie_adjoint_and_bilinear_forms, algebraMap lie_adjoint_and_bilinear_forms E g = c * z := by
  obtain ⟨p, hp, hpz⟩ := hz
  set q : E[X] := p.map (algebraMap (Algebra.adjoin (ℚ⟮ι f⟯) {ι (C X)}) E) with h_def_q
  have hq : q.Monic := hp.map _
  have hden : ∀ i ∈ Finset.range (q.natDegree + 1),
      exists_nz_mul_mem (range_comp_through_C f) range_algebra_map (q.coeff i) := by
    intro i _
    rw [h_def_q, coeff_map]
    exact adjoin_CX_X_algebraic f (Algebra.adjoin_mono (Set.singleton_subset_iff.2 (Set.mem_insert _ _))
      (p.coeff i).2)
  obtain ⟨c, hc, hc0, cq_ne_zero⟩ := exists_nz_mul_mem.exists_nz_mul_mem_finset (range_g_le_range_g f) _ _ hden
  have hlift : q.scaleRoots c ∈ lifts (algebraMap lie_adjoint_and_bilinear_forms E) := by
    rw [lifts_iff_coeff_lifts]
    intro n
    rw [coeff_scaleRoots]
    rcases lt_trichotomy n q.natDegree with h | h | h
    · obtain ⟨e, he⟩ : ∃ e, q.natDegree - n = e + 1 := ⟨q.natDegree - n - 1, by omega⟩
      have e2 : q.coeff n * c ^ (q.natDegree - n) = c ^ e * (c * q.coeff n) := by
        rw [he]
        ring
      rw [e2]
      exact RingHom.mem_range.1 (range_algebra_map.mul_mem
        (range_algebra_map.pow_mem (range_g_le_range_g f hc) e)
        (cq_ne_zero n (Finset.mem_range.2 (by omega))))
    · rw [h, hq.coeff_natDegree, Nat.sub_self, pow_zero, mul_one]
      exact ⟨1, map_one _⟩
    · rw [coeff_eq_zero_of_natDegree_lt h, zero_mul]
      exact ⟨0, map_zero _⟩
  obtain ⟨Q, hQ, -, h_witness_exists_2⟩ := lifts_and_natDegree_eq_and_monic hlift ((monic_scaleRoots_iff c).2 hq)
  have hqz : eval₂ (RingHom.id E) z q = 0 := by
    rw [h_def_q, eval₂_map, RingHom.id_comp]
    exact hpz
  have hint : IsIntegral lie_adjoint_and_bilinear_forms (c * z) := by
    refine ⟨Q, h_witness_exists_2, ?_⟩
    rw [← eval_map, hQ]
    simpa using scaleRoots_eval₂_eq_zero (RingHom.id E) (s := c) hqz
  obtain ⟨g, hg⟩ := IsIntegrallyClosed.isIntegral_iff.1 hint
  exact ⟨c, hc, hc0, g, hg⟩

theorem integral_inverse_in_valuation_subring (O : ValuationSubring E) (hk : ∀ c ∈ ℚ⟮ι f⟯, c ∈ O)
    (hx : ι (C X) ∉ O) {z : E} (hz : IsIntegral (Algebra.adjoin (ℚ⟮ι f⟯) {(ι (C X))⁻¹}) z) :
    z ∈ O := by
  have hinv : (ι (C X))⁻¹ ∈ O := (O.mem_or_inv_mem _).resolve_left hx
  have comap_witness : ∀ w ∈ Algebra.adjoin (ℚ⟮ι f⟯) {(ι (C X))⁻¹}, w ∈ O := by
    intro w hw
    induction hw using Algebra.adjoin_induction with
    | mem w hw =>
      rw [Set.mem_singleton_iff.1 hw]
      exact hinv
    | algebraMap c => exact hk _ c.2
    | add _ _ _ _ h1 h2 => exact add_mem h1 h2
    | mul _ _ _ _ h1 h2 => exact mul_mem h1 h2
  let ρ : Algebra.adjoin (ℚ⟮ι f⟯) {(ι (C X))⁻¹} →+* O :=
    (algebraMap _ E).codRestrict O.toSubring (fun w => comap_witness w w.2)
  obtain ⟨p, hp, hpz⟩ := hz
  have hint : IsIntegral O z := by
    refine ⟨p.map ρ, hp.map ρ, ?_⟩
    rw [eval₂_map]
    exact hpz
  obtain ⟨w, hw⟩ := IsIntegrallyClosed.isIntegral_iff.1 hint
  rw [← hw]
  exact w.2

theorem linear_independent_integral_extension (n : ℕ) (hn : n = f.natDegree) (φ : Fin n → E)
    (hli : LinearIndependent (ℚ⟮ι f⟯) φ) (hx : ∃ i, φ i = ι (C X))
    (hint : ∀ i, IsIntegral (Algebra.adjoin (ℚ⟮ι f⟯) {ι (C X)}) (φ i) ∧
      IsIntegral (Algebra.adjoin (ℚ⟮ι f⟯) {(ι (C X))⁻¹}) (φ i / ι (C X))) :
    ∃ φ', basis_valuation_condition_bivariate_transcendence_valuation f φ' := by
  subst hn
  have key : ∀ i, ∃ c : E, c ∈ range_comp_through_C f ∧ c ≠ 0 ∧ ∃ g : lie_adjoint_and_bilinear_forms, algebraMap lie_adjoint_and_bilinear_forms E g = c * φ i ∧
      (φ i = ι (C X) → g = C X) := by
    intro i
    by_cases h : φ i = ι (C X)
    · exact ⟨1, (range_comp_through_C f).one_mem, one_ne_zero, C X, by rw [one_mul, h]; rfl, fun _ => rfl⟩
    · obtain ⟨c, hc, hc0, g, hg⟩ := integral_element_times_coefficient (hint i).1
      exact ⟨c, hc, hc0, g, hg, fun h' => absurd h' h⟩
  choose c hc hc0 g hg hgx using key
  refine ⟨g, ?_, ?_, ?_⟩
  · let w : Fin f.natDegree → (ℚ⟮ι f⟯)ˣ := fun i =>
      Units.mk0 ⟨c i, mem_range_implies_mem_adjoin f (hc i)⟩
        (fun h0 => hc0 i (congrArg Subtype.val h0))
    convert hli.units_smul w using 1
    funext i
    rw [Pi.smul_apply', Units.smul_def, Units.val_mk0, Algebra.smul_def,
      IntermediateField.algebraMap_apply]
    exact hg i
  · obtain ⟨i, hi⟩ := hx
    exact ⟨i, hgx i hi⟩
  · intro i O hO
    have e : ι (g i) / ι (C X) = c i * (φ i / ι (C X)) := by
      rw [← mul_div_assoc]
      exact congrArg (· / ι (C X)) (hg i)
    rw [e]
    exact mul_mem (hO.1 _ (mem_range_implies_mem_adjoin f (hc i)))
      (integral_inverse_in_valuation_subring O hO.1 hO.2 (hint i).2)

theorem minpoly_div_coeff_in_adjoin (hf : f.Monic) (hd : 1 ≤ f.natDegree) (i : ℕ) :
    (minpolyDiv (K_def f) (ι X)).coeff i ∈ Algebra.adjoin (ℚ⟮ι f⟯) {ι (C X), ι X} := by
  have hy : ι X ∈ Algebra.adjoin (ℚ⟮ι f⟯) {ι (C X), ι X} :=
    Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have co_intertwining : ∀ j, algebraMap (K_def f) E ((minpoly (K_def f) (ι X)).coeff (j + 1)) ∈
      Algebra.adjoin (ℚ⟮ι f⟯) {ι (C X), ι X} := by
    intro j
    rw [minpoly_eq_monic_image hf hd, g_def, coeff_sub, coeff_C_succ, sub_zero, coeff_map]
    exact Algebra.adjoin_mono (Set.singleton_subset_iff.2 (Set.mem_insert _ _)) (algebra_map_C_mem_adjoin f _)
  by_contra H
  have : ∀ j, (minpolyDiv (K_def f) (ι X)).coeff (i + j) ∉
      Algebra.adjoin (ℚ⟮ι f⟯) {ι (C X), ι X} := by
    intro j
    induction j with
    | zero => exact H
    | succ j IH =>
      intro H'
      apply IH
      rw [coeff_minpolyDiv]
      exact add_mem (co_intertwining _) (mul_mem H' hy)
  apply this ((minpolyDiv (K_def f) (ι X)).natDegree + 1)
  rw [coeff_eq_zero_of_natDegree_lt (by omega)]
  exact zero_mem _

theorem trace_integral_times_derivative (hf : f.Monic) (hd : 1 ≤ f.natDegree) (α : E)
    (hα : ∀ g : E, IsIntegral (Algebra.adjoin (ℚ⟮ι f⟯) {ι (C X)}) g →
      (Algebra.trace (K_def f) E (α * g) : E) ∈ Algebra.adjoin (ℚ⟮ι f⟯) {ι (C X)}) :
    ∃ c ∈ range_comp_through_C f, c ≠ 0 ∧ ∃ A : lie_adjoint_and_bilinear_forms, algebraMap lie_adjoint_and_bilinear_forms E A = c * (α * ι (derivative f)) := by
  have : FiniteDimensional (K_def f) E := (power_basis_construction hf hd).finite
  have hfy := derivative_leading_coeff_nonzero hd
  have hF : aeval (ι X) (derivative (minpoly (K_def f) (ι X))) = ι (derivative f) := by
    rw [minpoly_eq_monic_image hf hd, g_def, derivative_sub, derivative_C, sub_zero, derivative_map,
      aeval_def,
      eval₂_map]
    exact eval2_comp_C_eq _
  have exp_nilpotent_intertiner : α * ι (derivative f) = ∑ i : Fin (power_basis_construction hf hd).dim,
      (Algebra.trace (K_def f) E (α * ι X ^ (i : ℕ)) : E) *
        (minpolyDiv (K_def f) (ι X)).coeff (i : ℕ) := by
    conv_lhs => rw [← (power_basis_construction hf hd).basis.traceDual.sum_repr α]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Module.Basis.traceDual_repr_apply, Module.Basis.traceDual_powerBasis_eq,
      Algebra.traceForm_apply, PowerBasis.coe_basis, power_basis_gen_eq_integrality_and_valuation_conditions, hF, Algebra.smul_def,
      IntermediateField.algebraMap_apply]
    field_simp
  have hmem : α * ι (derivative f) ∈ Algebra.adjoin (ℚ⟮ι f⟯) {ι (C X), ι X} := by
    rw [exp_nilpotent_intertiner]
    refine Subalgebra.sum_mem _ fun i _ => mul_mem ?_ (minpoly_div_coeff_in_adjoin hf hd i)
    exact Algebra.adjoin_mono (Set.singleton_subset_iff.2 (Set.mem_insert _ _))
      (hα _ ((X_is_integral hf hd).pow _))
  obtain ⟨c, hc, hc0, preservation⟩ := adjoin_CX_X_algebraic f hmem
  obtain ⟨A, hA⟩ := RingHom.mem_range.1 preservation
  exact ⟨c, hc, hc0, A, hA⟩

theorem linear_independent_integral_pair (hf : f.Monic) (hd : 1 ≤ f.natDegree) (α : Fin 2 → E)
    (hli : LinearIndependent (ℚ⟮ι f⟯) α)
    (h : ∀ i, (∀ g : E, IsIntegral (Algebra.adjoin (ℚ⟮ι f⟯) {ι (C X)}) g →
      (Algebra.trace (K_def f) E (α i * g) : E) ∈ Algebra.adjoin (ℚ⟮ι f⟯) {ι (C X)}) ∧
      ∀ O : ValuationSubring E, (∀ c : ℚ⟮ι f⟯, algebraMap (ℚ⟮ι f⟯) E c ∈ O) → ι (C X) ∉ O →
        O.valuation (ι (C X) * α i) < 1) :
    ∃ A : Fin 2 → lie_adjoint_and_bilinear_forms, LinearIndependent (ℚ⟮ι f⟯) (fun i => ι (A i)) ∧
      ∀ i, derivative_valuation_bound_bivariate_transcendence_valuation f (A i) := by
  choose c hc hc0 A hA using fun i => trace_integral_times_derivative hf hd (α i) (h i).1
  have hfy := derivative_leading_coeff_nonzero hd
  refine ⟨A, ?_, fun i O hO => ?_⟩
  · let w : Fin 2 → (ℚ⟮ι f⟯)ˣ := fun i =>
      Units.mk0 ⟨c i, mem_range_implies_mem_adjoin f (hc i)⟩
        (fun h0 => hc0 i (congrArg Subtype.val h0))
    have existence_of_differentiable_determinant_function : LinearMap.ker (LinearMap.mulRight (ℚ⟮ι f⟯) (ι (derivative f))) = ⊥ :=
      LinearMap.ker_eq_bot.2 (mul_left_injective₀ hfy)
    convert (hli.units_smul w).map' _ existence_of_differentiable_determinant_function using 1
    funext i
    rw [Function.comp_apply, LinearMap.mulRight_apply, Pi.smul_apply', Units.smul_def,
      Units.val_mk0, Algebra.smul_def, IntermediateField.algebraMap_apply]
    change algebraMap lie_adjoint_and_bilinear_forms E (A i) = _
    rw [hA, mul_assoc]
  · have e : ι (C X) * ι (A i) / ι (derivative f) = c i * (ι (C X) * α i) := by
      change ι (C X) * algebraMap lie_adjoint_and_bilinear_forms E (A i) / ι (derivative f) = _
      rw [hA]
      field_simp
    rw [e, map_mul]
    calc O.valuation (c i) * O.valuation (ι (C X) * α i)
        ≤ 1 * O.valuation (ι (C X) * α i) :=
          mul_le_mul_left (O.valuation_le_one ⟨_, hO.1 _ (mem_range_implies_mem_adjoin f (hc i))⟩) _
      _ < 1 := by
          rw [one_mul]
          exact (h i).2 O (fun c => hO.1 _ c.2) hO.2

end Cases

end prop_lift_preservation_f

open prop_lift_preservation_f in
theorem integral_construction_package : prop_lift_preservation_f := by
  intro R f hf hd hc
  have hfin : FiniteDimensional (K_def f) E := (power_basis_construction hf hd).finite
  have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat : ∀ z : E, IsAlgebraic (ℚ⟮ι f⟯) z → ∃ c : ℚ⟮ι f⟯, algebraMap (ℚ⟮ι f⟯) E c = z :=
    fun z hz => ⟨⟨z, hc z hz⟩, rfl⟩
  rcases R (ℚ⟮ι f⟯) E (ι (C X)) (CX_transcendental hd) hfin nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat with ⟨φ, hli, hx, hint⟩ | ⟨α, hli, h⟩
  · exact Or.inl (linear_independent_integral_extension _ (finrank_eq_nat_degree hf hd) φ hli hx hint)
  · exact Or.inr (linear_independent_integral_pair hf hd α hli h)

end bounded_height_framework.valid_construction.bivariate_transcendence_valuation
