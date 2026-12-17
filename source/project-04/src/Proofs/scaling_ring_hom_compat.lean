import Proofs.fast_growing_iterate_bounds
import Proofs.poly_coefficient_norms
import Proofs.monomial_adjoin_degree
import Proofs.trace_valuation_adjoin
import Proofs.algebraic_independence_inversion
import Proofs.cone_valuation_extension

noncomputable section

namespace bounded_height_framework.height_bound_conjectures_2.Cone

open MvPolynomial Module bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding reduction_axioms
open MvPolynomial Module bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding reduction_axioms

namespace cone_scaling_ring_hom_compat

variable (Q : System)

theorem aeval_composition_aeval_homogeneous_representation {σ K L : Type} [Field K] [Field L] (ρ : K →+* L) (y : σ → K)
    (P : MvPolynomial σ ℤ) : aeval (ρ ∘ y) P = ρ (aeval y P) := by
  rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, eval₂_comp_left]
  congr 1
  exact RingHom.ext_int _ _

theorem scaling_commutes_with_ring_hom {K L : Type} [Field K] [Field L] (ρ : K →+* L) (μ : K) (y : Fin Q.N → K) :
    ρ ∘ Q.loc_scale μ y = Q.loc_scale (ρ μ) (ρ ∘ y) := by
  funext p
  simp only [Function.comp_apply, System.loc_scale, map_mul, map_zpow₀]

theorem scaling_inverse_left {L : Type} [Field L] {μ : L} (hμ : μ ≠ 0) (y : Fin Q.N → L) :
    Q.loc_scale μ (Q.loc_scale μ⁻¹ y) = y := by
  funext p
  simp only [System.loc_scale]
  rw [← mul_assoc, ← mul_zpow, mul_inv_cancel₀ hμ, one_zpow, one_mul]

theorem scaling_inverse_right {L : Type} [Field L] {μ : L} (hμ : μ ≠ 0) (y : Fin Q.N → L) :
    Q.loc_scale μ⁻¹ (Q.loc_scale μ y) = y := by
  funext p
  simp only [System.loc_scale]
  rw [← mul_assoc, ← mul_zpow, inv_mul_cancel₀ hμ, one_zpow, one_mul]

theorem nonvanishing_preserved_under_ring_hom {K L : Type} [Field K] [Field L] (ρ : K →+* L) (x : Fin Q.N → K)
    (hx : Q.is_cone_point x) : Q.is_cone_point (ρ ∘ x) := by
  obtain ⟨h1, l, h2⟩ := hx
  refine ⟨fun i => by rw [aeval_composition_aeval_homogeneous_representation, h1 i, map_zero], l, ?_⟩
  rw [aeval_composition_aeval_homogeneous_representation]
  exact (map_ne_zero ρ).mpr h2

theorem membership_preserved_under_ring_hom {K L : Type} [Field K] [Field L] (ρ : K →+* L) (y : Fin Q.N → K)
    (z : Fin Q.r × (Fin Q.N → K)) (hz : z ∈ Q.triple_from_pair y) :
    (z.1, ρ ∘ z.2) ∈ Q.triple_from_pair (ρ ∘ y) := by
  rw [System.triple_from_pair, Set.mem_ofPred_eq] at hz ⊢
  obtain ⟨b, hb⟩ := hz
  refine ⟨ρ ∘ b, fun i => ?_⟩
  have e : Sum.elim (ρ ∘ y) (Sum.elim (ρ ∘ z.2) (ρ ∘ b)) =
      ρ ∘ Sum.elim y (Sum.elim z.2 b) := by
    funext t
    rcases t with t | t | t <;> rfl
  show aeval (Sum.elim (ρ ∘ y) (Sum.elim (ρ ∘ z.2) (ρ ∘ b))) (Q.constrained_kernel_image_submodule z.1 i) = 0
  rw [e, aeval_composition_aeval_homogeneous_representation, hb i, map_zero]

theorem scaled_set_image_characterization {K L : Type} [Field K] [CharZero K] [Field L] (ρ : K →+* L)
    (x : Fin Q.N → K) (μ : L) (hQ : Q.entropy_admissibility) (hx : Q.is_cone_point x) (hμ : μ ≠ 0)
    (hs : Q.is_local_section_tuple x) :
    Q.triple_from_pair (Q.loc_scale μ (ρ ∘ x)) = (fun z => (z.1, Q.loc_scale μ (ρ ∘ z.2))) '' Q.triple_from_pair x := by
  have : CharZero L := (RingHom.charZero_iff ρ.injective).mp inferInstance
  have h_aeval_zero_12 : Q.is_cone_point (ρ ∘ x) := nonvanishing_preserved_under_ring_hom Q ρ x hx
  have hp := (hQ.point L (ρ ∘ x) h_aeval_zero_12).2.2.2
  ext z
  constructor
  · intro hz
    have h1 := ((hQ.point L _ (hp μ hμ).1).2.2.2 μ⁻¹ (inv_ne_zero hμ)).2 z hz
    rw [scaling_inverse_right Q hμ] at h1
    obtain ⟨z', hz', e⟩ := hs L ρ _ h1
    refine ⟨z', hz', ?_⟩
    rw [Prod.mk.injEq] at e
    obtain ⟨e1, e2⟩ := e
    show (z'.1, Q.loc_scale μ (ρ ∘ z'.2)) = z
    rw [← e1, ← e2, scaling_inverse_left Q hμ]
  · rintro ⟨z', hz', rfl⟩
    have h2 := (hp μ hμ).2 (z'.1, ρ ∘ z'.2) (membership_preserved_under_ring_hom Q ρ x z' hz')
    dsimp only at h2 ⊢
    exact h2

theorem scaled_power_formula {K L : Type} [Field K] [Field L] (ρ : K →+* L) (x : Fin Q.N → K) (μ : L)
    (hQ : Q.entropy_admissibility) (p : Fin Q.N) : Q.pow (Q.loc_scale μ (ρ ∘ x)) p = μ ^ Q.W * ρ (Q.pow x p) := by
  unfold System.pow System.loc_scale
  split_ifs with h
  · obtain ⟨t, ht⟩ : ∃ t : ℕ, Q.wt p = t :=
      ⟨(Q.wt p).toNat, (Int.toNat_of_nonneg h.le).symm⟩
    have hdvd : t ∣ Q.W := by
      have := hQ.weights.2.1 p h.ne'
      rw [ht] at this
      exact Int.natCast_dvd_natCast.mp this
    rw [ht, Int.toNat_natCast, zpow_natCast, mul_pow, ← pow_mul, Nat.mul_div_cancel' hdvd,
      Function.comp_apply, map_pow]
  · simp

theorem boundedness_preserved_under_scaling {K L : Type} [Field K] [CharZero K] [Field L] (ρ : K →+* L)
    (x : Fin Q.N → K) (μ : L) (hQ : Q.entropy_admissibility) (hx : Q.is_cone_point x) (hμ : μ ≠ 0) (hs : Q.is_local_section_tuple x)
    (O : ValuationSubring L) (a : K) (hb : Q.equiv_structure x (O.comap ρ) a) :
    Q.equiv_structure (Q.loc_scale μ (ρ ∘ x)) O (μ * ρ a) := by
  intro z hz
  rw [scaled_set_image_characterization Q ρ x μ hQ hx hμ hs] at hz
  obtain ⟨z', hz', rfl⟩ := hz
  obtain ⟨p, hp, hle⟩ := hb z' hz'
  refine ⟨p, hp, ?_⟩
  obtain ⟨c, hc⟩ := (ValuationSubring.valuation_le_iff _ _ _).mp hle
  refine (ValuationSubring.valuation_le_iff _ _ _).mpr
    ⟨⟨ρ c, ValuationSubring.mem_comap.mp c.2⟩, ?_⟩
  show ρ c * (Q.loc_scale μ (ρ ∘ z'.2) p) = (μ * ρ a) ^ Q.wt p
  simp only [System.loc_scale, Function.comp_apply]
  rw [mul_zpow, ← map_zpow₀ ρ, ← hc, map_mul]
  ring

end cone_scaling_ring_hom_compat

theorem cone_scaling_ring_hom_compat : system_scaling_and_embedding := by
  intro Q K L _ _ _ ρ x μ hQ hx hμ
  have : CharZero L := (RingHom.charZero_iff ρ.injective).mp inferInstance
  have h_aeval_zero_12 := cone_scaling_ring_hom_compat.nonvanishing_preserved_under_ring_hom Q ρ x hx
  refine ⟨((hQ.point L _ h_aeval_zero_12).2.2.2 μ hμ).1, cone_scaling_ring_hom_compat.scaled_power_formula Q ρ x μ hQ,
    fun hs => ⟨?_,
    cone_scaling_ring_hom_compat.scaled_set_image_characterization Q ρ x μ hQ hx hμ hs,
    fun O a hb => cone_scaling_ring_hom_compat.boundedness_preserved_under_scaling Q ρ x μ hQ hx hμ hs O a hb⟩⟩
  intro L' _ ρ' z hz
  have e : ρ' ∘ Q.loc_scale μ (ρ ∘ x) = Q.loc_scale (ρ' μ) ((ρ'.comp ρ) ∘ x) := by
    rw [cone_scaling_ring_hom_compat.scaling_commutes_with_ring_hom]
    rfl
  rw [e, cone_scaling_ring_hom_compat.scaled_set_image_characterization Q (ρ'.comp ρ) x (ρ' μ) hQ hx ((map_ne_zero ρ').mpr hμ) hs]
    at hz
  obtain ⟨z', hz', rfl⟩ := hz
  refine ⟨(z'.1, Q.loc_scale μ (ρ ∘ z'.2)), ?_, ?_⟩
  · rw [cone_scaling_ring_hom_compat.scaled_set_image_characterization Q ρ x μ hQ hx hμ hs]
    exact ⟨z', hz', rfl⟩
  · show (z'.1, Q.loc_scale (ρ' μ) ((ρ'.comp ρ) ∘ z'.2)) =
      (z'.1, ρ' ∘ Q.loc_scale μ (ρ ∘ z'.2))
    rw [cone_scaling_ring_hom_compat.scaling_commutes_with_ring_hom]
    rfl

end bounded_height_framework.height_bound_conjectures_2.Cone
