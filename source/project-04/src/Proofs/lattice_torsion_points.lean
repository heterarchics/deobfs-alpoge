module
public import Proofs.det_over_linear_form
import Proofs.lattice_quotient_projection
import Proofs.weierstrass_p_differential

@[expose] public section

namespace valuation_height_bounds_4.entropy_structure

open diophantine_approximation_height_bounds IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

private lemma lattice_div_by_p (L : PeriodPair) (p : ℕ) [NeZero p] (m n : ℤ) :
    ((m : ℂ) * L.ω₁ + n * L.ω₂) / p ∈ L.lattice ↔ (m : ZMod p) = 0 ∧ (n : ZMod p) = 0 := by
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hp' : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  constructor
  · intro h
    obtain ⟨k, l, e⟩ := PeriodPair.mem_lattice.mp h
    rw [eq_div_iff hp'] at e
    obtain ⟨h₁, h₂⟩ := LinearIndependent.pair_iff.mp L.indep ((p : ℝ) * k - m) ((p : ℝ) * l - n)
      (by simp only [Complex.real_smul]; push_cast; linear_combination e)
    exact ⟨⟨k, by exact_mod_cast (sub_eq_zero.mp h₁).symm⟩,
      ⟨l, by exact_mod_cast (sub_eq_zero.mp h₂).symm⟩⟩
  · rintro ⟨⟨k, rfl⟩, ⟨l, rfl⟩⟩
    exact PeriodPair.mem_lattice.mpr ⟨k, l, by push_cast; field_simp⟩

private lemma lattice_membership_iff_zmod_coords (p : ℕ) [NeZero p] (τ : ℍ) (v : Fin 2 → ZMod p)
    (m n : ℤ) : combined_index_map p v τ - ((m : ℂ) - n * τ) / p ∈ (period_pair_from_tau τ).lattice ↔
      v 0 = m ∧ v 1 = n := by
  have e : combined_index_map p v τ - ((m : ℂ) - n * τ) / p =
      (((((v 0).val : ℤ) - m : ℤ) : ℂ) * (period_pair_from_tau τ).ω₁ +
        (((n - ((v 1).val : ℤ)) : ℤ) : ℂ) * (period_pair_from_tau τ).ω₂) / p := by
    simp only [combined_index_map, period_pair_from_tau]
    push_cast
    ring
  rw [e, lattice_div_by_p]
  simp only [Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val, sub_eq_zero]
  exact and_congr Iff.rfl eq_comm

theorem torsion_points_via_scaled_lattice {W' : WeierstrassCurve ℂ} {Λ : PeriodPair} {c : ℂ} (τ : ℍ)
    (p : ℕ) [Fact p.Prime] (hΛ : period_pair_matches_invariants W' Λ) (hc : c ≠ 0)
    (h_reduce_poly_id : ∀ z, z ∈ Λ.lattice ↔ ∃ ω ∈ (period_pair_from_tau τ).lattice, z = c * ω) :
    ∃ e : (Fin 2 → ZMod p) →+ W'.toAffine.Point, is_full_p_torsion_embedding W' p e ∧
      ∀ v, e v = shift_vector W' Λ (c * combined_index_map p v τ) := by
  have hF := weierstrass_p_main_result
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have h_map_algebra : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  have hmul : ∀ ω, c * ω ∈ Λ.lattice ↔ ω ∈ (period_pair_from_tau τ).lattice := fun ω ↦
    ⟨fun h ↦ by
      obtain ⟨ω', h_omega_ge_half, e⟩ := (h_reduce_poly_id _).mp h
      rwa [mul_left_cancel₀ hc e],
    fun h ↦ (h_reduce_poly_id _).mpr ⟨ω, h, rfl⟩⟩
  have heq : ∀ a b, a - b ∈ Λ.lattice → shift_vector W' Λ a = shift_vector W' Λ b := by
    intro a b h
    rw [← sub_add_cancel a b, add_comm, additivity_main_theorem hF hΛ,
      (kernel_equals_lattice hF hΛ _).mpr h, add_zero]
  let e : (Fin 2 → ZMod p) →+ W'.toAffine.Point :=
    AddMonoidHom.mk' (fun v ↦ shift_vector W' Λ (c * combined_index_map p v τ)) fun v w ↦ by
      rw [← additivity_main_theorem hF hΛ]
      apply heq
      rw [← mul_add, ← mul_sub, hmul]
      have hsum : combined_index_map p v τ + combined_index_map p w τ =
          ((((v 0).val + (w 0).val : ℤ) : ℂ) - (((v 1).val + (w 1).val : ℤ) : ℂ) * τ) / p := by
        simp only [combined_index_map]
        push_cast
        ring
      rw [hsum, lattice_membership_iff_zmod_coords]
      simp
  refine ⟨e, ⟨(injective_iff_map_eq_zero e).mpr fun v fatou_component ↦ ?_, fun T hT ↦ ?_⟩, fun v ↦ rfl⟩
  · have h := (hmul _).mp ((kernel_equals_lattice hF hΛ _).mp fatou_component)
    have h0 := (lattice_membership_iff_zmod_coords p τ v 0 0).mp (by simpa using h)
    funext i
    fin_cases i
    · simpa using h0.1
    · simpa using h0.2
  · obtain ⟨z, rfl⟩ := surjective_affine_map hF hΛ T
    have hz : (p : ℂ) * z ∈ Λ.lattice := by
      rw [← kernel_equals_lattice hF hΛ, ← nsmul_eq_mul]
      change add_monoid_hom_to_points hF hΛ (p • z) = 0
      rw [map_nsmul]
      exact hT
    obtain ⟨ω, hω, h_weight⟩ := (h_reduce_poly_id _).mp hz
    obtain ⟨m, n, hmn⟩ := PeriodPair.mem_lattice.mp hω
    refine ⟨![(m : ZMod p), ((-n : ℤ) : ZMod p)], heq _ _ ?_⟩
    have hz' : z = c * (((m : ℂ) - ((-n : ℤ) : ℂ) * τ) / p) := by
      rw [mul_div_assoc', eq_div_iff h_map_algebra, mul_comm z, h_weight, ← hmn]
      simp only [period_pair_from_tau]
      push_cast
      ring
    rw [hz', ← mul_sub, hmul, lattice_membership_iff_zmod_coords]
    simp

end valuation_height_bounds_4.entropy_structure
