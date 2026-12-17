module
public import Proofs.derivation_span_jacobian

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.adelic_transcendence_setup.commuting_basis_and_diophantine_invariance

namespace commuting_basis_and_diophantine_invariance

theorem derivation_span_vanishes {K : Type} [Field K] [CharZero K] {s : Set (Derivation ℚ K K)} {x : K}
    (hs : ∀ d ∈ s, d x = 0) {d : Derivation ℚ K K} (hd : d ∈ Submodule.span K s) : d x = 0 := by
  induction hd using Submodule.span_induction with
  | mem d h => exact hs d h
  | zero => simp
  | add d e _ _ hd he => simp [hd, he]
  | smul c d _ hd => simp [hd]

theorem wronskian_nonvanishing_existence {K L : Type} [Field K] [CharZero K] [Field L] (ι : K →+* L) (wronskian : jacobian_nonsingular)
    {r : ℕ} {τ : Type} [Fintype τ] [DecidableEq τ] (v : Fin r → Derivation ℚ K K) (x : τ → K)
    (hx : independent_under_derivations v x) (y : τ → L) (hy : y ≠ 0) :
    ∃ (m : ℕ) (a : Fin m → Fin r), ∑ b, y b * ι (product_eval (v ∘ a) (x b)) ≠ 0 := by
  obtain ⟨m, a, det_bound_divisibility⟩ := wronskian K r τ v x hx
  set M : Matrix τ τ K := Matrix.of fun b l => product_eval (v ∘ a b) (x l) with matrix_def_proof
  have hM : (ι.mapMatrix M).det ≠ 0 := by
    rw [← RingHom.map_det]
    exact (map_ne_zero ι).mpr det_bound_divisibility
  have kernel_nonzero : Matrix.mulVec (ι.mapMatrix M) y ≠ 0 := by
    intro h
    apply hy
    apply Matrix.mulVec_injective_of_det_ne_zero hM
    rw [h, Matrix.mulVec_zero]
  obtain ⟨b, hb⟩ := Function.ne_iff.mp kernel_nonzero
  refine ⟨m b, a b, fun h => hb ?_⟩
  simp only [Matrix.mulVec, dotProduct, RingHom.mapMatrix_apply, Matrix.map_apply, matrix_def_proof, Matrix.of_apply,
    Pi.zero_apply]
  rw [← h]
  exact Finset.sum_congr rfl fun l _ => mul_comm _ _

end commuting_basis_and_diophantine_invariance

theorem wronskian_dependence_condition_commuting_basis_and_diophantine_invariance : wronskian_dependence_condition_proposition := by
  intro commuting span wronskian independent small order 𝒮 X Φ r v lam is_homogeneous_2 hΦ boolean_component_weight h_rho_short
  by_contra hno
  obtain ⟨v', h_generic, h_deformation, hcomm⟩ := commuting 𝒮 X r v boolean_component_weight
  have invertible_bounded_for_all_fibers : ∀ Φ', X.fiber_data_structure Φ' → Φ ⊆ Φ' → X.invertible_bounded Φ' v' (-lam) :=
    fun Φ' h₁ h₂ => span 𝒮 X Φ' r v v' (-lam) boolean_component_weight.1 h_deformation (h_rho_short Φ' h₁ h₂)
  have h_valuation_le : ¬ X.completable_to_basis v' := by
    rintro ⟨b, t, hb, ht, h_forall_b_y⟩
    refine hno ⟨b, t, hb, ht, fun a k => ?_⟩
    refine commuting_basis_and_diophantine_invariance.derivation_span_vanishes (s := Set.range v') ?_ ?_
    · rintro d ⟨c, rfl⟩
      exact h_forall_b_y c k
    · rw [h_deformation]
      exact Submodule.subset_span ⟨a, rfl⟩
  obtain ⟨t, height_of_finite_family_nonneg, hind⟩ := independent 𝒮 X r v' h_generic h_valuation_le
  obtain ⟨H, hH⟩ := order 𝒮 X (r + 1) t height_of_finite_family_nonneg
  obtain ⟨k, y, hy0, h_small_bound, h_homogeneous_in_set⟩ := small 𝒮 X r v' t (⌈H / lam⌉₊ + 1) h_generic hcomm
  have hk : 0 < k := Nat.pos_of_ne_zero (by
    rintro rfl
    exact hy0 (funext fun b => (b 0).elim0))
  classical
  have hex : ∃ m, ∃ a : Fin m → Fin r, ∑ b, y b * X.ι (product_eval (v' ∘ a) (curried_module t b)) ≠ 0 :=
    commuting_basis_and_diophantine_invariance.wronskian_nonvanishing_existence X.ι wronskian v' (curried_module t) (hind k) y hy0
  have hm : (Nat.find hex : ℝ) * lam ≤ k * H := hH Φ r k (Nat.find hex) v' lam y hΦ h_generic invertible_bounded_for_all_fibers h_small_bound
    (fun j hj a => by
      by_contra h
      exact Nat.find_min hex hj ⟨a, h⟩)
    (Nat.find_spec hex)
  have integral_sq_bound : (⌈H / lam⌉₊ + 1) * k ≤ Nat.find hex := by
    by_contra h
    obtain ⟨a, ha⟩ := Nat.find_spec hex
    exact ha (h_homogeneous_in_set _ (not_le.mp h) a)
  have h_alg_map_eq : ((⌈H / lam⌉₊ : ℝ) + 1) * k ≤ Nat.find hex := by exact_mod_cast integral_sq_bound
  have hA : H < ((⌈H / lam⌉₊ : ℝ) + 1) * lam := by
    have h := Nat.le_ceil (H / lam)
    rw [div_le_iff₀ is_homogeneous_2] at h
    nlinarith
  have h_k_le_d : (0 : ℝ) < k := by exact_mod_cast hk
  nlinarith [mul_le_mul_of_nonneg_right h_alg_map_eq is_homogeneous_2.le, mul_lt_mul_of_pos_left hA h_k_le_d]

end bounded_height_framework.V.adelic_transcendence_setup.commuting_basis_and_diophantine_invariance
