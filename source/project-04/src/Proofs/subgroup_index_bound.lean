module
public import Proofs.gl2_subgroup_dichotomy_3
public import Proofs.trace_zero_det_mod_p

@[expose] public section

namespace valuation_height_bounds_4

open UpperHalfPlane Matrix
open scoped MatrixGroups

variable {p : ℕ} [Fact p.Prime]

theorem subgroup_index_bound_with_conjugation (hD : dichotomy_gl2_subgroup) (hp : 7 ≤ p) (G : Subgroup (GL (Fin 2) (ZMod p)))
    (hG : ¬ ∀ s : SL(2, ZMod p), (s : GL (Fin 2) (ZMod p)) ∈ G) (r₀ : GL (Fin 2) (ZMod p)) (hr₀ : r₀ ∈ G)
    (r0_not_scalar : ∀ s : ZMod p, (r₀ : Matrix (Fin 2) (Fin 2) (ZMod p)) ≠ s • 1) :
    ∃ (a : ZMod p) (J : Matrix (Fin 2) (Fin 2) (ZMod p)) (H : Subgroup (GL (Fin 2) (ZMod p))),
      J ≠ 0 ∧ J.trace = 0 ∧ (a = 1 ∨ a = 2) ∧ (a • 1 + J).det ≠ 0 ∧ H ≤ G ∧ H.relIndex G ≤ 60 ∧
      ∀ g ∈ H, ∃ c : ZMod p, ((g * r₀ * g⁻¹ : GL (Fin 2) (ZMod p)) : Matrix (Fin 2) (Fin 2) (ZMod p)) * J =
        c • (J * ((g * r₀ * g⁻¹ : GL (Fin 2) (ZMod p)) : Matrix (Fin 2) (Fin 2) (ZMod p))) := by
  have h2 : (2 : ZMod p) ≠ 0 := by
    have h : ((2 : ℕ) : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      intro hd
      have := Nat.le_of_dvd two_pos hd
      omega
    exact_mod_cast h
  suffices key : ∃ (J : Matrix (Fin 2) (Fin 2) (ZMod p)) (H : Subgroup (GL (Fin 2) (ZMod p))),
      J ≠ 0 ∧ J.trace = 0 ∧ H ≤ G ∧ H.relIndex G ≤ 60 ∧
      ∀ g ∈ H, ∃ c : ZMod p, ((g * r₀ * g⁻¹ : GL (Fin 2) (ZMod p)) : Matrix (Fin 2) (Fin 2) (ZMod p)) * J =
        c • (J * ((g * r₀ * g⁻¹ : GL (Fin 2) (ZMod p)) : Matrix (Fin 2) (Fin 2) (ZMod p))) by
    obtain ⟨J, H, j_squared_eq_neg_one, hJt, hHG, h_inv_hermitian, homogeneous_component_preserved_under_move⟩ := key
    obtain ⟨a, ha, det_bound_divisibility⟩ := trace_zero_det_nonzero_mod_p (by omega) J hJt
    exact ⟨a, J, H, j_squared_eq_neg_one, hJt, ha, det_bound_divisibility, hHG, h_inv_hermitian, homogeneous_component_preserved_under_move⟩
  rcases hD p G with sl_condition | ⟨-, center_eq_comap_3⟩ | ⟨ψ, psi_zero_eq, h_tendsto, hψ⟩
  · exact absurd sl_condition hG
  · set R : Matrix (Fin 2) (Fin 2) (ZMod p) := (r₀ : Matrix (Fin 2) (Fin 2) (ZMod p)) with hR
    refine ⟨R - (R.trace / 2) • 1, Subgroup.center _ ⊓ G, ?_, ?_, inf_le_right, ?_, ?_⟩
    · intro h
      exact r0_not_scalar _ (sub_eq_zero.mp h)
    · rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
      push_cast
      rw [div_mul_cancel₀ _ h2, sub_self]
    · rwa [Subgroup.inf_relIndex_right]
    · intro g hg
      have hc : g * r₀ * g⁻¹ = r₀ := by
        rw [← Subgroup.mem_center_iff.mp hg.1 r₀, mul_inv_cancel_right]
      refine ⟨1, ?_⟩
      rw [hc, one_smul, ← hR, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_one, Matrix.one_mul]
  · refine ⟨ψ, G, psi_zero_eq, h_tendsto, le_rfl, by rw [Subgroup.relIndex_self]; norm_num, ?_⟩
    intro g hg
    exact hψ _ (G.mul_mem (G.mul_mem hg hr₀) (G.inv_mem hg))

end valuation_height_bounds_4
