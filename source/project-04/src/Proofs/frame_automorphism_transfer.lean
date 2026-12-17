module
public import Proofs.matrix_quadratic_relation
public import Proofs.elliptic_lattice_scaling
public import Proofs.weierstrass_invariant_transfer
public import Proofs.alg_closed_field_iso
public import Proofs.weierstrass_lattice_eq
public import Proofs.zeta_eisenstein_identities
public import Proofs.weierstrass_p_differential

@[expose] public section

namespace valuation_height_bounds_4.entropy_structure

open diophantine_approximation_height_bounds IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

variable {F : Type} [Field F] [NumberField F] {W : WeierstrassCurve F} {p : ℕ} [Fact p.Prime] {L : Type}
  [Field L] [NumberField L]

omit [NumberField F] in
theorem frame_automorphism_transfer (f : Frame W p L) (hΔ : W.Δ ≠ 0) (s : L ≃ₐ[ℚ] L) (a b : F →+* L)
    (h : ∃ X, perm_preserves_agreement_sets X (f.τ a) (f.τ b)) :
    ∃ X', perm_preserves_agreement_sets X' (f.τ ((s : L →+* L).comp a)) (f.τ ((s : L →+* L).comp b)) := by
  obtain ⟨X, hX⟩ := h
  have beta_ne_zero_2 := nonzero_j_invariant_torsion hX
  have hβ := in_coset hX
  obtain ⟨period_pair_2, mv_poly_add_coeff, h_analytic_at_5, hca, h_a_in_z⟩ := period_pair_lattice_scaling f hΔ a
  obtain ⟨h_good_structure, tuple_x, h_scaled_2, hcb, adjoin_membership⟩ := period_pair_lattice_scaling f hΔ b
  have h_resultant_map : ∀ c : F →+* L, (W.map c).Δ ≠ 0 := fun c => by
    rw [WeierstrassCurve.map_Δ]; exact (map_ne_zero _).2 hΔ
  have hmul : manin_condition_with_exponent (W.map a) (W.map b) f.ι (tuple_x * determinant_over_linear_form X (f.τ a) / mv_poly_add_coeff) := by
    refine ⟨period_pair_2, h_good_structure, by rwa [WeierstrassCurve.map_map], by rwa [WeierstrassCurve.map_map], ?_⟩
    intro z hz
    obtain ⟨ω, hω, rfl⟩ := (h_a_in_z z).1 hz
    refine (adjoin_membership _).2 ⟨determinant_over_linear_form X (f.τ a) * ω, hβ ω hω, ?_⟩
    field_simp
  obtain ⟨σ, hσ⟩ := exists_ring_equiv_conjugating_embeddings f.ι (f.ι.comp (s : L →+* L))
  obtain ⟨M₁, M₂, hM₁, hM₂, hM⟩ :=
    lattice_inclusion_automorphism_invariance_main existence_of_period_pair_valuation_height_bounds_5_3 weierstrass_p_main_result L (W.map a) (W.map b) f.ι _ σ
      (h_resultant_map a) (h_resultant_map b) hmul
  have hcomp : ∀ c : F →+* L,
      (W.map c).map ((σ : ℂ →+* ℂ).comp f.ι) = W.map (f.ι.comp ((s : L →+* L).comp c)) := fun c => by
    rw [WeierstrassCurve.map_map]
    congr 1
    ext x
    exact hσ (c x)
  rw [hcomp] at hM₁ hM₂
  obtain ⟨Λ₁, c₁, h_lambda1, hc₁, h_mem_witness_2⟩ := period_pair_lattice_scaling f hΔ ((s : L →+* L).comp a)
  obtain ⟨Λ₂, c₂, def_x, hc₂, h_submodule_mem⟩ := period_pair_lattice_scaling f hΔ ((s : L →+* L).comp b)
  have h₁ : M₁.lattice = Λ₁.lattice :=
    lattice_eq_of_g2_g3 (hM₁.1.trans h_lambda1.1.symm) (hM₁.2.trans h_lambda1.2.symm)
  have h₂ : M₂.lattice = Λ₂.lattice :=
    lattice_eq_of_g2_g3 (hM₂.1.trans def_x.1.symm) (hM₂.2.trans def_x.2.symm)
  set α := σ (tuple_x * determinant_over_linear_form X (f.τ a) / mv_poly_add_coeff)
  have hα : α ≠ 0 := (map_ne_zero _).2 (div_ne_zero (mul_ne_zero hcb beta_ne_zero_2) hca)
  have hγ : α * c₁ / c₂ ∈ annihilator_set (period_pair_from_tau (f.τ ((s : L →+* L).comp a)))
      (period_pair_from_tau (f.τ ((s : L →+* L).comp b))) := by
    intro ω hω
    have hz : c₁ * ω ∈ M₁.lattice := h₁ ▸ (h_mem_witness_2 _).2 ⟨ω, hω, rfl⟩
    have hw := hM _ hz
    rw [h₂] at hw
    obtain ⟨ω', h_omega_ge_half, heq⟩ := (h_submodule_mem _).1 hw
    have : α * c₁ / c₂ * ω = ω' := by
      rw [div_mul_eq_mul_div, div_eq_iff hc₂, mul_assoc, heq, mul_comm]
    rwa [this]
  obtain ⟨X', hX', -⟩ := existence_of_matrix_for_target hγ (div_ne_zero (mul_ne_zero hα hc₁) hc₂)
  exact ⟨X', hX'⟩

end valuation_height_bounds_4.entropy_structure
