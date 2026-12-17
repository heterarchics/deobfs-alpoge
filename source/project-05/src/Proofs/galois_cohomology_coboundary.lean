module
public import Proofs.local_galois_implications
public import Mathlib.NumberTheory.RamificationInertia.Galois

@[expose] public section

noncomputable section
namespace bounded_height_framework.height_bound_implications.Loc
open Polynomial NumberField IsDedekindDomain bounded_height_framework.height_bound_implications.Core

section
variable {L : Type} [Field L] [NumberField L] (w : well_typed_assignment L)

def galois_coboundary_map (g : L ≃ₐ[ℚ] L) : 𝓞 L →+ 𝓞 L where
  toFun x := g • x - x
  map_zero' := by simp
  map_add' a b := by rw [smul_add]; abel

def galois_coboundary_to_field (g : L ≃ₐ[ℚ] L) : 𝓞 L →+ L := (algebraMap (𝓞 L) L).toAddMonoidHom.comp (galois_coboundary_map g)

def galois_fixed_addsubgroup_of_ideal (g : L ≃ₐ[ℚ] L) : AddSubgroup (𝓞 L) := w.asIdeal.toAddSubgroup.comap (galois_coboundary_map g)

def galois_invariant_addsubgroup (H : Subgroup (L ≃ₐ[ℚ] L)) : AddSubgroup (𝓞 L) where
  carrier := {x | ∀ h ∈ H, h • x = x}
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at *
    intro h hh
    rw [smul_add, ha h hh, hb h hh]
  zero_mem' := by
    simp only [Set.mem_ofPred_eq]
    intro h _
    exact smul_zero h
  neg_mem' {a} ha := by
    simp only [Set.mem_ofPred_eq] at *
    intro h hh
    rw [smul_neg, ha h hh]

theorem smul_coe_eq_coe_map (g : L ≃ₐ[ℚ] L) (x : 𝓞 L) :
    algebraMap (𝓞 L) L (g • x) = g (algebraMap (𝓞 L) L x) := rfl

theorem mem_fixed_addsubgroup_iff {g : L ≃ₐ[ℚ] L} {x : 𝓞 L} : x ∈ galois_fixed_addsubgroup_of_ideal w g ↔ g • x - x ∈ w.asIdeal := Iff.rfl

theorem mem_invariant_addsubgroup_iff {H : Subgroup (L ≃ₐ[ℚ] L)} {x : 𝓞 L} : x ∈ galois_invariant_addsubgroup H ↔ ∀ h ∈ H, h • x = x :=
  Iff.rfl

theorem coboundary_formula (g : L ≃ₐ[ℚ] L) (x : 𝓞 L) :
    galois_coboundary_to_field g x = g (algebraMap (𝓞 L) L x) - algebraMap (𝓞 L) L x := by
  show algebraMap (𝓞 L) L (g • x - x) = _
  rw [map_sub, smul_coe_eq_coe_map]

theorem valuation_le_one_on_integers_local_embedding_approximation (x : 𝓞 L) : w.valuation L (algebraMap (𝓞 L) L x) ≤ 1 :=
  HeightOneSpectrum.valuation_le_one w x

theorem valuation_le_one_galois_image (g : L ≃ₐ[ℚ] L) (x : 𝓞 L) : w.valuation L (g (algebraMap (𝓞 L) L x)) ≤ 1 := by
  rw [← smul_coe_eq_coe_map]
  exact valuation_le_one_on_integers_local_embedding_approximation w _

theorem valuation_le_one_nat (q : ℕ) : w.valuation L (q : L) ≤ 1 := by
  rw [← map_natCast (algebraMap (𝓞 L) L) q]
  exact valuation_le_one_on_integers_local_embedding_approximation w _

theorem divisibility_of_algebraMap_integral (q : ℕ) (x : 𝓞 L) : valuation_le_power_local_embedding_approximation w q 0 (algebraMap (𝓞 L) L x) := by
  show w.valuation L _ ≤ w.valuation L ((q : L) ^ (0 : ℤ))
  rw [zpow_zero, map_one]
  exact valuation_le_one_on_integers_local_embedding_approximation w x

theorem divisibility_of_coboundary (q : ℕ) (g : L ≃ₐ[ℚ] L) (x : 𝓞 L) : valuation_le_power_local_embedding_approximation w q 0 (galois_coboundary_to_field g x) :=
  divisibility_of_algebraMap_integral w q (galois_coboundary_map g x)

theorem valuation_bound_from_nondivisibility (q C : ℕ) (N : ℤ) (h0 : 0 ≤ N) (hN : N ≤ C) (y : L)
    (h : ¬ valuation_le_power_local_embedding_approximation w q N y) : w.valuation L ((q : L) ^ C) ≤ w.valuation L y := by
  lift N to ℕ using h0
  unfold valuation_le_power_local_embedding_approximation at h
  rw [not_le, zpow_natCast] at h
  refine le_trans ?_ h.le
  rw [map_pow, map_pow]
  exact pow_le_pow_right_of_le_one' (valuation_le_one_nat w q) (by exact_mod_cast hN)

theorem ideal_fixed_implies_galois_condition (g : L ≃ₐ[ℚ] L) (hg : ∀ x : 𝓞 L, g • x - x ∈ w.asIdeal) : valuation_approximately_fixed w g := by
  intro y hy
  obtain ⟨n, d, hnd⟩ := HeightOneSpectrum.exists_primeCompl_mul_eq_of_integer (K := L) (v := w) y hy
  have hd : (d : 𝓞 L) ∉ w.asIdeal := d.prop
  have hgd : g • (d : 𝓞 L) ∉ w.asIdeal := fun h => hd (by
    simpa using sub_mem h (hg (d : 𝓞 L)))
  have h1 : g y * g (algebraMap (𝓞 L) L d) = g (algebraMap (𝓞 L) L n) := by rw [← map_mul, hnd]
  have key : (g y - y) * algebraMap (𝓞 L) L ((d : 𝓞 L) * g • (d : 𝓞 L)) =
      algebraMap (𝓞 L) L ((g • n - n) * d - n * (g • (d : 𝓞 L) - d)) := by
    have e1 : algebraMap (𝓞 L) L (g • (d : 𝓞 L)) = g (algebraMap (𝓞 L) L d) := rfl
    have e2 : algebraMap (𝓞 L) L (g • n) = g (algebraMap (𝓞 L) L n) := rfl
    simp only [map_mul, map_sub, e1, e2]
    linear_combination (algebraMap (𝓞 L) L d) * h1 - g (algebraMap (𝓞 L) L d) * hnd
  have boolean_component_weight : w.valuation L (algebraMap (𝓞 L) L ((d : 𝓞 L) * g • (d : 𝓞 L))) = 1 :=
    (HeightOneSpectrum.valuation_eq_one_iff_notMem (v := w) (K := L)).mpr
      fun h => (w.isPrime.mem_or_mem h).elim hd hgd
  have hlt : w.valuation L (algebraMap (𝓞 L) L ((g • n - n) * d - n * (g • (d : 𝓞 L) - d))) < 1 :=
    (HeightOneSpectrum.valuation_lt_one_iff_mem (K := L) w
    ((g • n - n) * d - n * (g • (d : 𝓞 L) - d))).mpr
    (sub_mem (Ideal.mul_mem_right _ _ (hg n)) (Ideal.mul_mem_left _ _ (hg (d : 𝓞 L))))
  rw [← key, map_mul, boolean_component_weight, mul_one] at hlt
  exact hlt

theorem not_galois_condition_implies_nonfixed (g : L ≃ₐ[ℚ] L) (hg : ¬ valuation_approximately_fixed w g) :
    ∃ x : 𝓞 L, g • x - x ∉ w.asIdeal := by
  by_contra h
  push Not at h
  exact hg (ideal_fixed_implies_galois_condition w g h)

theorem q_smul_mem_fixed_addsubgroup (q : ℕ) (hq : Over w q) (g : L ≃ₐ[ℚ] L) (x : 𝓞 L) :
    q • x ∈ galois_fixed_addsubgroup_of_ideal w g := by
  show galois_coboundary_map g (q • x) ∈ w.asIdeal
  rw [map_nsmul, nsmul_eq_mul]
  exact Ideal.mul_mem_right _ _ hq.2

open Classical in
theorem coeff_product_is_invariant (H : Subgroup (L ≃ₐ[ℚ] L)) [Fintype H] (θ : 𝓞 L) (k : ℕ) :
    ∃ z ∈ galois_invariant_addsubgroup H, algebraMap (𝓞 L) L z =
      (∏ h : H, (X - C ((h : L ≃ₐ[ℚ] L) (algebraMap (𝓞 L) L θ)))).coeff k := by
  set P := ∏ h : H, (X - C ((h : L ≃ₐ[ℚ] L) (algebraMap (𝓞 L) L θ))) with hP
  set Q : (𝓞 L)[X] := ∏ h : H, (X - C ((h : L ≃ₐ[ℚ] L) • θ)) with hQ
  have hPQ : P = Q.map (algebraMap (𝓞 L) L) := by
    simp only [hP, hQ, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, smul_coe_eq_coe_map]
  have h_map_p_eq_p : ∀ h ∈ H, P.map (h : L →+* L) = P := by
    intro h hh
    rw [hP, Polynomial.map_prod]
    refine Fintype.prod_equiv (Equiv.mulLeft (⟨h, hh⟩ : H)) _ _ (fun x => ?_)
    simp [AlgEquiv.mul_apply]
  refine ⟨Q.coeff k, (mem_invariant_addsubgroup_iff).2 fun h hh => ?_, by rw [hPQ, Polynomial.coeff_map]⟩
  apply RingOfIntegers.coe_injective
  have e := congrArg (fun p => Polynomial.coeff p k) (h_map_p_eq_p h hh)
  simp only [Polynomial.coeff_map] at e
  have hz : algebraMap (𝓞 L) L (Q.coeff k) = P.coeff k := by rw [hPQ, Polynomial.coeff_map]
  change algebraMap (𝓞 L) L (h • Q.coeff k) = algebraMap (𝓞 L) L (Q.coeff k)
  rw [smul_coe_eq_coe_map, hz]
  exact e

open Classical in
theorem galois_approximation_with_valuation_separation (hI : galois_interpolation) [IsGalois ℚ L] {ι : Type} [Fintype ι] (Φ : approximation_structure_probabilistic_independence_bounds L ι) (q C : ℕ)
    (y : 𝓞 L) (hfix : y ∈ galois_invariant_addsubgroup (MulAction.stabilizer (L ≃ₐ[ℚ] L) (Φ.ρ Φ.i₀)))
    (hsep : ∀ γ ∉ MulAction.stabilizer (L ≃ₐ[ℚ] L) (Φ.ρ Φ.i₀),
      w.valuation L ((q : L) ^ C) ≤ w.valuation L (γ (algebraMap (𝓞 L) L y) - algebraMap (𝓞 L) L y)) :
    ∃ a : ℚ[X], a.degree < Fintype.card ι ∧ (∀ i, valuation_le_power_local_embedding_approximation w q 0 (aeval (Φ.ρ i) a)) ∧
      ∀ i ≠ Φ.i₀, w.valuation L ((q : L) ^ C) ≤ w.valuation L (aeval (Φ.ρ i) a - aeval (Φ.ρ Φ.i₀) a) := by
  set H := MulAction.stabilizer (L ≃ₐ[ℚ] L) (Φ.ρ Φ.i₀)
  have hmem : ∀ g : L ≃ₐ[ℚ] L, g ∈ H ↔ g (Φ.ρ Φ.i₀) = Φ.ρ Φ.i₀ := fun g => MulAction.mem_stabilizer_iff
  have h_g_invariant_transfer : ∀ h ∈ H, h (algebraMap (𝓞 L) L y) = algebraMap (𝓞 L) L y := fun h hh => by
    rw [← smul_coe_eq_coe_map, (mem_invariant_addsubgroup_iff).1 hfix h hh]
  set Y : L := algebraMap (𝓞 L) L y
  have h_extend_scalars : w.valuation L ((q : L) ^ C) ≤ 1 := by
    rw [map_pow]
    simpa using pow_le_pow_right_of_le_one' (valuation_le_one_nat w q) (Nat.zero_le C)
  obtain ⟨c, hc, hc1⟩ : ∃ c : ℚ, w.valuation L ((c : L) - Y) = 1 ∧ w.valuation L (c : L) ≤ 1 := by
    by_cases h1 : w.valuation L Y = 1
    · exact ⟨0, by simp [h1], by simp⟩
    · refine ⟨1, ?_, by simp⟩
      rw [Rat.cast_one]
      exact Valuation.map_one_sub_of_lt _ (lt_of_le_of_ne (valuation_le_one_on_integers_local_embedding_approximation w y) h1)
  have key : ∀ γ δ : L ≃ₐ[ℚ] L, γ (Φ.ρ Φ.i₀) = δ (Φ.ρ Φ.i₀) → γ Y = δ Y := by
    intro γ δ h
    have hm : δ⁻¹ * γ ∈ H := by
      rw [hmem, AlgEquiv.mul_apply, h, ← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]
    calc γ Y = (δ * (δ⁻¹ * γ)) Y := by rw [mul_inv_cancel_left]
      _ = δ ((δ⁻¹ * γ) Y) := AlgEquiv.mul_apply _ _ _
      _ = δ Y := by rw [h_g_invariant_transfer _ hm]
  let y' : ι → L := fun i =>
    if hi : ∃ γ : L ≃ₐ[ℚ] L, γ (Φ.ρ Φ.i₀) = Φ.ρ i then (Classical.choose hi) Y else (c : L)
  have hequiv : ∀ (γ : L ≃ₐ[ℚ] L) i j, γ (Φ.ρ i) = Φ.ρ j → γ (y' i) = y' j := by
    intro γ i j hij
    by_cases hi : ∃ δ : L ≃ₐ[ℚ] L, δ (Φ.ρ Φ.i₀) = Φ.ρ i
    · have hj : ∃ δ : L ≃ₐ[ℚ] L, δ (Φ.ρ Φ.i₀) = Φ.ρ j :=
        ⟨γ * Classical.choose hi, by rw [AlgEquiv.mul_apply, Classical.choose_spec hi, hij]⟩
      simp only [y', dite_eq_left hi, dite_eq_left hj]
      rw [← AlgEquiv.mul_apply]
      exact key _ _ (by rw [AlgEquiv.mul_apply, Classical.choose_spec hi, hij, Classical.choose_spec hj])
    · have hj : ¬ ∃ δ : L ≃ₐ[ℚ] L, δ (Φ.ρ Φ.i₀) = Φ.ρ j := by
        rintro ⟨δ, hδ⟩
        exact hi ⟨γ⁻¹ * δ, by
          rw [AlgEquiv.mul_apply, hδ, ← hij, ← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]⟩
      simp only [y', dite_eq_right hi, dite_eq_right hj, map_ratCast]
  obtain ⟨a, total_coeff_degree, complex_sign_to_zmod2⟩ := hI L ι Φ y' hequiv
  have h0 : ∃ δ : L ≃ₐ[ℚ] L, δ (Φ.ρ Φ.i₀) = Φ.ρ Φ.i₀ := ⟨1, rfl⟩
  have hy0 : y' Φ.i₀ = Y := by
    simp only [y', dite_eq_left h0]
    exact (key _ 1 (by rw [Classical.choose_spec h0, AlgEquiv.one_apply])).trans (AlgEquiv.one_apply Y)
  refine ⟨a, total_coeff_degree, fun i => ?_, fun i hi => ?_⟩
  · rw [complex_sign_to_zmod2 i]
    show w.valuation L (y' i) ≤ w.valuation L ((q : L) ^ (0 : ℤ))
    rw [zpow_zero, map_one]
    simp only [y']
    split_ifs with h
    · exact valuation_le_one_galois_image w _ y
    · exact hc1
  · rw [complex_sign_to_zmod2 i, complex_sign_to_zmod2 Φ.i₀, hy0]
    simp only [y']
    split_ifs with h
    · apply hsep
      intro h_log_height_bound_10
      rw [hmem] at h_log_height_bound_10
      apply hi
      apply Φ.inj
      rw [← Classical.choose_spec h, h_log_height_bound_10]
    · rw [hc]
      exact h_extend_scalars

open Classical in
theorem galois_approximation_with_degree_bound (hI : galois_interpolation) (hM : galois_integral_element_existence) (hL : step_approximation_condition) (hD : ramification_height) [IsGalois ℚ L]
    {ι : Type} [Fintype ι] (Φ : approximation_structure_probabilistic_independence_bounds L ι) (q : ℕ) (hq : Over w q) :
    ∃ a : ℚ[X], a.degree < Fintype.card ι ∧ (∀ i, valuation_le_power_local_embedding_approximation w q 0 (aeval (Φ.ρ i) a)) ∧
      ∀ i ≠ Φ.i₀, w.valuation L ((q : L) ^ ((Nat.card (L ≃ₐ[ℚ] L) + 1) ^ 4)) ≤
        w.valuation L (aeval (Φ.ρ i) a - aeval (Φ.ρ Φ.i₀) a) := by
  have := Fact.mk hq.1
  set H := MulAction.stabilizer (L ≃ₐ[ℚ] L) (Φ.ρ Φ.i₀)
  obtain ⟨n, hn⟩ : ∃ n, n = Nat.card (L ≃ₐ[ℚ] L) := ⟨_, rfl⟩
  have cont_diff_composed : n = Fintype.card (L ≃ₐ[ℚ] L) := hn.trans Nat.card_eq_fintype_card
  obtain ⟨C1, spectrum_map_comp⟩ : ∃ C1, C1 = padicValNat q n + 1 := ⟨_, rfl⟩
  have h_nonneg_10 : C1 ≤ n + 1 := by
    have := (padicValNat_le_nat_log (p := q) n).trans (Nat.log_le_self q n)
    omega
  have hr1 : Fintype.card {g : L ≃ₐ[ℚ] L // g ≠ 1} ≤ n := cont_diff_composed ▸ Fintype.card_subtype_le _
  have norm_inv_two_real_le_one : Fintype.card {g : L ≃ₐ[ℚ] L // g ∉ H} ≤ n := cont_diff_composed ▸ Fintype.card_subtype_le _
  have hH : Nat.card H ≤ n := hn ▸ Subgroup.card_le_card_group H
  let e1 := (Fintype.equivFin {g : L ≃ₐ[ℚ] L // g ≠ 1}).symm
  obtain ⟨θ, hθ⟩ := hL L (𝓞 L) w q C1 _ (fun j => galois_coboundary_to_field (e1 j).1) 0 0 hq
    (fun j x => divisibility_of_coboundary w q _ x) (fun j => by
      obtain ⟨y, hy, kernel_nonzero⟩ := hM L w q (e1 j).1 hq (e1 j).2
      have hy' : y ∈ integralClosure ℤ L := hy
      obtain ⟨x, rfl⟩ : ∃ x : 𝓞 L, algebraMap (𝓞 L) L x = y := ⟨⟨y, hy'⟩, rfl⟩
      refine ⟨x, ?_⟩
      show ¬ valuation_le_power_local_embedding_approximation w q C1 (galois_coboundary_to_field (e1 j).1 x)
      rw [coboundary_formula, spectrum_map_comp, hn, Nat.cast_add, Nat.cast_one]
      exact kernel_nonzero)
  have h_theta_2 : ∀ g : L ≃ₐ[ℚ] L, g ∉ (⊥ : Subgroup (L ≃ₐ[ℚ] L)) →
      ¬ valuation_le_power_local_embedding_approximation w q ((Fintype.card {g : L ≃ₐ[ℚ] L // g ≠ 1} * C1 : ℕ) : ℤ)
        (g (algebraMap (𝓞 L) L θ) - algebraMap (𝓞 L) L θ) := by
    intro g hg
    have hg1 : g ≠ 1 := fun h => hg (h ▸ Subgroup.one_mem _)
    have h := hθ (e1.symm ⟨g, hg1⟩)
    simpa [coboundary_formula] using h
  have h_disjoint := hD L w q (Fintype.card {g : L ≃ₐ[ℚ] L // g ≠ 1} * C1) ⊥ H (algebraMap (𝓞 L) L θ) hq
    bot_le (fun g => valuation_le_one_galois_image w g θ) h_theta_2
  obtain ⟨galois_ring_of_integers, implication_chain⟩ : ∃ galois_ring_of_integers, galois_ring_of_integers = Nat.card H * (Fintype.card {g : L ≃ₐ[ℚ] L // g ≠ 1} * C1) := ⟨_, rfl⟩
  let e2 := (Fintype.equivFin {g : L ≃ₐ[ℚ] L // g ∉ H}).symm
  obtain ⟨y, hy⟩ := hL L (galois_invariant_addsubgroup H) w q galois_ring_of_integers _ (fun j => (galois_coboundary_to_field (e2 j).1).comp (galois_invariant_addsubgroup H).subtype)
    0 0 hq (fun j x => divisibility_of_coboundary w q _ x.1) (fun j => by
      obtain ⟨k, hk⟩ := h_disjoint (e2 j).1 (e2 j).2
      obtain ⟨z, h_indexed_eq, hz⟩ := coeff_product_is_invariant H θ k
      refine ⟨⟨z, h_indexed_eq⟩, ?_⟩
      show ¬ valuation_le_power_local_embedding_approximation w q galois_ring_of_integers (galois_coboundary_to_field (e2 j).1 z)
      rw [coboundary_formula, hz, implication_chain]
      push_cast at hk ⊢
      convert hk)
  have hb : Fintype.card {g : L ≃ₐ[ℚ] L // g ∉ H} * galois_ring_of_integers ≤ (Nat.card (L ≃ₐ[ℚ] L) + 1) ^ 4 := by
    rw [implication_chain, ← hn]
    calc Fintype.card {g : L ≃ₐ[ℚ] L // g ∉ H} * (Nat.card H * (Fintype.card {g : L ≃ₐ[ℚ] L // g ≠ 1} * C1))
        ≤ (n + 1) * ((n + 1) * ((n + 1) * (n + 1))) := by gcongr <;> omega
      _ = (n + 1) ^ 4 := by ring
  refine galois_approximation_with_valuation_separation w hI Φ q _ y.1 y.2 (fun γ hγ => ?_)
  have h := hy (e2.symm ⟨γ, hγ⟩)
  have h' : ¬ valuation_le_power_local_embedding_approximation w q ((Fintype.card {g : L ≃ₐ[ℚ] L // g ∉ H} * galois_ring_of_integers : ℕ) : ℤ)
      (γ (algebraMap (𝓞 L) L y.1) - algebraMap (𝓞 L) L y.1) := by
    simpa [coboundary_formula] using h
  exact valuation_bound_from_nondivisibility w q _ _ (by positivity) (by exact_mod_cast hb) _ h'

open Classical in
theorem galois_approximation_trivial_valuation (hI : galois_interpolation) (hA : chinese_remainst_avoidance) (h_mul_le_10 : subgroup_polynomial_coefficient_valuation) [IsGalois ℚ L]
    {ι : Type} [Fintype ι] (Φ : approximation_structure_probabilistic_independence_bounds L ι) (q : ℕ) (hq : Over w q) (hn : Nat.card (L ≃ₐ[ℚ] L) < q)
    (opaque_X_property_from_group_data : ∀ h, valuation_approximately_fixed w h → h (Φ.ρ Φ.i₀) = Φ.ρ Φ.i₀) :
    ∃ a : ℚ[X], a.degree < Fintype.card ι ∧ (∀ i, valuation_le_power_local_embedding_approximation w q 0 (aeval (Φ.ρ i) a)) ∧
      ∀ i ≠ Φ.i₀, w.valuation L ((q : L) ^ 0) ≤ w.valuation L (aeval (Φ.ρ i) a - aeval (Φ.ρ Φ.i₀) a) := by
  set H := MulAction.stabilizer (L ≃ₐ[ℚ] L) (Φ.ρ Φ.i₀)
  have hmem : ∀ g : L ≃ₐ[ℚ] L, g ∈ H ↔ g (Φ.ρ Φ.i₀) = Φ.ρ Φ.i₀ := fun g => MulAction.mem_stabilizer_iff
  have hcard : ((Finset.univ.filter (· ∉ H)).image (galois_fixed_addsubgroup_of_ideal w)).card < q := by
    calc _ ≤ (Finset.univ.filter (· ∉ H)).card := Finset.card_image_le
      _ ≤ (Finset.univ : Finset (L ≃ₐ[ℚ] L)).card := Finset.card_filter_le _ _
      _ = Nat.card (L ≃ₐ[ℚ] L) := by rw [Finset.card_univ, Nat.card_eq_fintype_card]
      _ < q := hn
  have kernel_nonzero : ∀ g ∉ H, galois_fixed_addsubgroup_of_ideal w g ≠ ⊤ := by
    intro g hg htop
    obtain ⟨x, hx⟩ := not_galois_condition_implies_nonfixed w g (fun hi => hg ((hmem g).2 (opaque_X_property_from_group_data g hi)))
    have hxm : x ∈ galois_fixed_addsubgroup_of_ideal w g := by rw [htop]; exact AddSubgroup.mem_top x
    exact hx ((mem_fixed_addsubgroup_iff w).1 hxm)
  obtain ⟨θ, hθ⟩ := hA (𝓞 L) q _ hq.1 hcard (by
    intro K hK
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hK
    exact ⟨kernel_nonzero g (Finset.mem_filter.1 hg).2, fun x => q_smul_mem_fixed_addsubgroup w q hq g x⟩)
  have h_theta_2 : ∀ g ∉ H, g • θ - θ ∉ w.asIdeal := fun g hg hm =>
    hθ _ (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hg⟩)) ((mem_fixed_addsubgroup_iff w).2 hm)
  have hU := h_mul_le_10 L w H H (algebraMap (𝓞 L) L θ) le_rfl (fun g => valuation_le_one_galois_image w g θ) (fun g hg => by
    rw [← smul_coe_eq_coe_map, ← map_sub]
    exact (HeightOneSpectrum.valuation_eq_one_iff_notMem (v := w) (K := L)).mpr (h_theta_2 g hg))
  have hne2 : ∀ γ ∉ H, (galois_fixed_addsubgroup_of_ideal w γ).comap (galois_invariant_addsubgroup H).subtype ≠ ⊤ := by
    intro γ hγ htop
    obtain ⟨k, hk⟩ := hU γ hγ
    obtain ⟨z, h_indexed_eq, hz⟩ := coeff_product_is_invariant H θ k
    have obtain_decomp : (⟨z, h_indexed_eq⟩ : galois_invariant_addsubgroup H) ∈ (galois_fixed_addsubgroup_of_ideal w γ).comap (galois_invariant_addsubgroup H).subtype := by
      rw [htop]; exact AddSubgroup.mem_top _
    have h2 : w.valuation L (algebraMap (𝓞 L) L (γ • z - z)) < 1 :=
      (HeightOneSpectrum.valuation_lt_one_iff_mem (K := L) w (γ • z - z)).2 ((mem_fixed_addsubgroup_iff w).1 obtain_decomp)
    have h3 : w.valuation L (γ (algebraMap (𝓞 L) L z) - algebraMap (𝓞 L) L z) = 1 := by
      rw [hz]; convert hk
    rw [map_sub, smul_coe_eq_coe_map, h3] at h2
    exact lt_irrefl _ h2
  have card_ge_two : ((Finset.univ.filter (· ∉ H)).image
      (fun γ => (galois_fixed_addsubgroup_of_ideal w γ).comap (galois_invariant_addsubgroup H).subtype)).card < q := by
    calc _ ≤ (Finset.univ.filter (· ∉ H)).card := Finset.card_image_le
      _ ≤ (Finset.univ : Finset (L ≃ₐ[ℚ] L)).card := Finset.card_filter_le _ _
      _ = Nat.card (L ≃ₐ[ℚ] L) := by rw [Finset.card_univ, Nat.card_eq_fintype_card]
      _ < q := hn
  obtain ⟨y, hy⟩ := hA (galois_invariant_addsubgroup H) q _ hq.1 card_ge_two (by
    intro K hK
    obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.1 hK
    refine ⟨hne2 γ (Finset.mem_filter.1 hγ).2, fun x => ?_⟩
    show (galois_invariant_addsubgroup H).subtype (q • x) ∈ galois_fixed_addsubgroup_of_ideal w γ
    rw [map_nsmul]
    exact q_smul_mem_fixed_addsubgroup w q hq γ _)
  refine galois_approximation_with_valuation_separation w hI Φ q 0 y.1 y.2 (fun γ hγ => ?_)
  have hy' : γ • y.1 - y.1 ∉ w.asIdeal := fun hm =>
    hy _ (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hγ⟩)) ((mem_fixed_addsubgroup_iff w).2 hm)
  have boolean_component_weight : w.valuation L (algebraMap (𝓞 L) L (γ • y.1 - y.1)) = 1 :=
    (HeightOneSpectrum.valuation_eq_one_iff_notMem (v := w) (K := L)).mpr hy'
  rw [pow_zero, map_one, ← smul_coe_eq_coe_map, ← map_sub, boolean_component_weight]

end

theorem local_prop_proof : galois_main_implication_chain := by
  unfold galois_main_implication_chain interpolation_polynomial_existence_local_embedding_approximation
  intro hI hA hM hL hD h_mul_le_10 L _ _ _ ι _ Φ w q C hq hC
  rcases hC with rfl | ⟨rfl, hn, opaque_X_property_from_group_data⟩
  · exact galois_approximation_with_degree_bound w hI hM hL hD Φ q hq
  · exact galois_approximation_trivial_valuation w hI hA h_mul_le_10 Φ q hq hn opaque_X_property_from_group_data

end bounded_height_framework.height_bound_implications.Loc
