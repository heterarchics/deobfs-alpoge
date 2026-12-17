import Proofs.equiv_polynomial_axioms
import Proofs.valuation_subring_transfer_2
import Proofs.valuation_subring_integrality_5
set_option autoImplicit false

open MvPolynomial NumberField derivation_frame_existence
namespace ideal_saturation_main_theorems.E
open valuation_subring_integrality_3 valuation_subring_transfer_3

theorem valuation_subring_integrality_3.index_type_constructor (o : auxiliary_data_spectral_sl2_analytic) (fs : ring_injection_descent_property) {N n d a b k e' : ℕ} {A K L J : Type} [CommRing A] [Field K] [Field L] [Fintype J] (j : A →+* K) (φ : K →+* L) (inj : Function.Injective j)
    {D : A} (norm_quotient_bound : D ≠ 0) {G : J → exponential_map_posdef N A} {γ : atom_collection N n a L} {Z : Set L} (nN : n + 1 ≤ N) (hG : ∀ t, (G t).IsHomogeneous d) (morphism_evaluation_at_points : ∀ t ∈ Z, ∃ x, φ.comp j x = φ.comp j D * t)
    (fourier_coefficient : gamma_degree_bound_with_ideal_conditions Z n a b k e' (span_2 (φ.comp j) G) γ) (pc : exists_matrix_factorization_main_implication_chain_5 Z k (span_2 (φ.comp j) G)) (O : ValuationSubring K) (hO : ∀ c, j c ∈ O) : witt_congruence_pair n a b O (j D ^ 2) (saturation_2 (gen (span_2 j G))) := by
  have ii : Function.Injective (φ.comp j) := φ.injective.comp inj
  have d0 : j D ≠ 0 := (map_ne_zero_iff j inj).2 norm_quotient_bound
  have local_pairing_log : span_2 φ (span_2 j G) = span_2 (φ.comp j) G := funext fun t => map_map j φ (G t)
  have multi_index_sub_add_single : ∀ (k : Type) [Field k] (χ : K →+* k) (x : Fin N → k), is_pull_family (saturation_2 (gen (span_2 j G))) χ x ↔ x ≠ 0 ∧ ∀ t, eval₂ (χ.comp j) x (G t) = 0 := fun k _ χ x =>
    ((o.sat N K (gen (span_2 j G))).2.2.2.1 k χ x).1.trans (((o.gen N K J (span_2 j G)).1 k χ x).1.trans (and_congr_right' (forall_congr' fun t => (eval₂_map j x χ (G t)).congr_left)))
  obtain ⟨-, γ₀, g_at_base, can⟩ := (fs N n d a b k e' K L J φ Z (span_2 j G) φ.injective (fun t m => by
    obtain ⟨x, h⟩ := morphism_evaluation_at_points t m
    refine ⟨j x / j D, ?_⟩
    rw [map_div₀, div_eq_iff ((map_ne_zero φ).2 d0), mul_comm]
    exact h) fun t => (hG t).map j).2 γ nN (by rw [local_pairing_log]; exact fourier_coefficient)
  choose γ₁ g1 using fun u : Fin N × (Fin a → Fin (n + 1) → Fin N) => valuation_subring_integrality_3.lift (φ.comp j) fun α => morphism_evaluation_at_points _ ((fourier_coefficient.1 u.1 u.2).2.2 α)
  have g2 : ∀ l S, map j (γ₁ (l, S)) = C (j D) * γ₀ l S := fun l S => map_injective φ φ.injective (by
    rw [map_map, g1, map_mul, map_C, g_at_base]
    rfl)
  have cn : exists_good_kahler_form n a b e' (gen (span_2 j G)) fun l S => map j (γ₁ (l, S)) := by
    refine ⟨fun l S => ?_, fun k _ χ x x0 hx => ?_⟩
    · show (map j (γ₁ (l, S))).IsHomogeneous _
      rw [g2]
      exact (can.1 l S).C_mul _
    obtain ⟨w, c, li, s, c0, hc⟩ := can.2 k χ x x0 hx
    refine ⟨w, χ (j D) * c, li, s, mul_ne_zero ((map_ne_zero χ).2 d0) c0, fun l S => ?_⟩
    show eval₂ χ x (map j (γ₁ (l, S))) = _
    rw [g2, eval₂_mul, eval₂_C, hc]
    ring
  refine ⟨⟨e', _, ((o.sat N K _).2.2.2.2.2.1 n a b e' _).2 cn, fun l S α => (coeff_map j _ α).symm ▸ hO _, fun L' _ χ O' x cm hx witt_index_inl ⟨i, exists_measurable⟩ => ?_⟩, fun l _ ⟨i, li⟩ => ?_⟩
  · subst cm
    by_contra! h
    obtain ⟨m, -, q, hq, e⟩ := (fourier_coefficient.2 i).2.1
    have poly_f : 0 < O'.valuation (χ (j D ^ 2)) := zero_lt_iff.2 ((map_ne_zero _).2 ((map_ne_zero χ).2 (pow_ne_zero 2 d0)))
    have mem := ideal_map_algebra_map_id ii D (H := Sum.elim (span_2 (φ.comp j) G) fun u : Fin N × (Fin a → Fin (n + 1) → Fin N) => γ u.1 u.2) (q := q) (H₁ := Sum.elim (fun t => C D * G t) γ₁) (f := X i ^ m)
      (fun t α => morphism_evaluation_at_points _ ((hq t).2 α)) (Sum.forall.2 ⟨fun t => by
        rw [Sum.elim_inl, Sum.elim_inl, map_mul, map_C]
        rfl, g1⟩) (by
        rw [map_pow, map_X]
        exact e)
    have := small (f := χ.comp j) (O := O') hO witt_index_inl (G := Sum.elim (fun t => C D * G t) γ₁) poly_f (Sum.forall.2 ⟨fun t => by
      rw [Sum.elim_inl, eval₂_mul, ((multi_index_sub_add_single L' χ x).1 hx).2 t, mul_zero, map_zero]
      exact poly_f, fun u => by
      rw [Sum.elim_inr, ← eval₂_map]
      exact h u.1 u.2⟩) mem
    rw [eval₂_mul, eval₂_C, eval₂_pow, eval₂_X, map_mul, map_pow O'.valuation (x i), exists_measurable, one_pow, mul_one, RingHom.comp_apply, map_pow j] at this
    exact lt_irrefl _ this
  · obtain ⟨P, P', pp, hP⟩ := pc
    obtain ⟨O', rfl⟩ := up φ O
    have equiv_fin_to_finsupp : ∀ t, spanning_communicator_condition Z k t → φ (j D) * t ∈ O' := fun t ⟨c, hc, e⟩ => product_powers O' (hO D) (fun m => by
      obtain ⟨x, h⟩ := morphism_evaluation_at_points _ (hc m)
      rw [← show φ (j x) = φ (j D) * c m from h]
      exact hO x) e
    have integral_operator_analytic : l i ≠ 0 := fun z => by
      rw [z, map_zero] at li
      exact zero_ne_one li
    have u : O'.valuation (φ (l i)) = 1 := le_antisymm ((O'.valuation_le_one_iff _).2 (((O'.comap φ).valuation_le_one_iff _).1 li.le)) (by
      have : φ (l i)⁻¹ ∈ O' := ((O'.comap φ).valuation_le_one_iff _).1 (by rw [map_inv₀, li, inv_one])
      rwa [← O'.valuation_le_one_iff, map_inv₀, map_inv₀, inv_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 ((map_ne_zero φ).2 integral_operator_analytic)))] at this)
    obtain ⟨m, x0, le⟩ := row O' ((map_ne_zero φ).2 d0) pp (fun s t => equiv_fin_to_finsupp _ ((hP s).2 t).2) (l := fun s => φ (l s)) u
    refine ⟨L, inferInstance, φ, O', _, rfl, (multi_index_sub_add_single L φ _).2 ⟨x0, fun t => ?_⟩, fun s => equiv_fin_to_finsupp _ ((hP m).2 s).1, (congrArg O'.valuation (map_pow φ (j D) 2)).trans_le le⟩
    let _ := (φ.comp j).toAlgebra
    have z : aeval (P m) (G t) = 0 := (eval_map (φ.comp j) (P m) (G t)).symm.trans ((hP m).1 t)
    exact (loc_scale (hG t) (φ (j D)) (P m)).trans (by rw [z, mul_zero])

theorem main_theorem_type_signature_main_implication_chain_5 : auxiliary_data_spectral_sl2_analytic → environment_bundle → ring_injection_descent_property → complex_embedding_factorization → base_field_valuation_bound := by
  intro o e fs ⟨c, cc, hc⟩
  refine ⟨fun σ => c σ + 2, ((e.closure_under_arithmetic_2 c fun _ => 2).2 cc (Computable.const 2)).1, fun σ s N n d a b K _ _ F l a0 holds_commutation_under_algebra_map H h1 hF => ?_⟩
  obtain ⟨φ⟩ : Nonempty (K →+* ℂ) := inferInstance
  obtain ⟨D, k, e', G, γ, Z, norm_quotient_bound, integrally_bounded, nN, hG, eg, -, morphism_evaluation_at_points, fourier_coefficient, pc⟩ := hc σ s N n d a b K F l a0 holds_commutation_under_algebra_map φ H h1 hF
  refine ⟨D ^ 2, pow_pos norm_quotient_bound 2, ?_, fun O => ?_⟩
  · rw [Nat.cast_pow]
    exact (pow_le_pow_left₀ (Nat.cast_nonneg D) integrally_bounded 2).trans (e.computable_height_bound_3 (c σ) 0 _ 0 2 H H Module.finrank_pos h1).2.2.2.2.1
  have q := valuation_subring_integrality_3.index_type_constructor o fs (algebraMap (𝓞 K) K) φ RingOfIntegers.coe_injective (D := D) (Nat.cast_ne_zero.2 norm_quotient_bound.ne') nN hG
    (fun t m => (morphism_evaluation_at_points t m).imp fun x h => h.trans (by rw [map_natCast])) fourier_coefficient pc O fun x => int O x.isIntegral_coe
  rwa [eg, map_natCast, ← Nat.cast_pow] at q
end ideal_saturation_main_theorems.E
