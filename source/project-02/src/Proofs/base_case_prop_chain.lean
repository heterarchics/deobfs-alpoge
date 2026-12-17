import Proofs.derivation_lift_submodule

namespace bounded_height_framework.reduced_basis_valuation.derivation_extension_lattice_reduction

open bounded_height_framework.reduced_basis_valuation derivation_lifts_and_valuation_bounds

theorem base_case_prop_chain_a : prop_chain_a_derivation_extension_lattice_reduction := by
  intro hL hP hD hS g hg
  have hcop : (2 * g + 1).Coprime (2 * g + 2) := by
    rw [show 2 * g + 2 = 1 + (2 * g + 1) by ring]
    exact Nat.coprime_add_self_right.mpr (Nat.coprime_one_right _)
  obtain ⟨Ω, F, _, _, _, _, _, c, x, y, P, s, intertwining_structured_decomposition_partition_3, hgen, pred_trace, hs, halg⟩ :=
    hS g (2 * g + 1) (2 * g + 2) (by omega) (by omega) hcop (by
      rw [show 2 * g + 1 - 1 = 2 * g by omega, show 2 * g + 2 - 1 = 2 * g + 1 by omega]
      nlinarith)
  have hx0 : ∀ e : Ω, x ≠ algebraMap Ω F e := by
    intro e he
    have h1 := intertwining_structured_decomposition_partition_3.pole.1
    by_cases he0 : e = 0
    · rw [he, he0, map_zero, P.valuation_alt_zero_maps_to_zero] at h1
      omega
    · rw [he, hL.trivial_on_base Ω F P e he0] at h1
      omega
  obtain ⟨D, rep_zero_witness⟩ := hL.exists_derivation_unit Ω F x hx0
  let X : Frame Ω F := ⟨x, D, rep_zero_witness⟩
  obtain ⟨θ, theta_exists, h_theta_bound_3, -, -⟩ := (hP Ω F X).2
  obtain ⟨finrank_eq_m, h_vanishing_deriv⟩ := vanishing_derivations_finite_dimensional hD Ω pred_trace
  obtain ⟨h_finite_set_2, h_finrank_bound_2⟩ := finrank_upper_bound_coprime hL hP hD X rfl intertwining_structured_decomposition_partition_3 hcop (by omega) (by omega)
    (by omega) (by omega) halg
  have existence_of_differentiable_determinant_function := laplacian_kernel_finrank_le_one hL hP X θ h_theta_bound_3
  have valuation_compat := frame_rank_formula_derivation_lifts_and_valuation_bounds hL X
  have : FiniteDimensional Ω (X.R 2 0) := hL.h_finite_dim_7 Ω F _
  have hrn := LinearMap.finrank_range_add_finrank_ker (θ.domRestrict (vanishing_derivations_submodule Ω))
  have hle : Module.finrank Ω (LinearMap.range (θ.domRestrict (vanishing_derivations_submodule Ω))) ≤
      Module.finrank Ω (X.R 2 0) :=
    (Submodule.finrank_le _).trans (Subspace.dual_finrank_eq).le
  have h_matrix_identity_2 := Subspace.dual_finrank_eq (K := Ω) (V := X.R 2 0)
  have h_estimate_2 : genus_2 Ω F = g := by
    omega
  have htop : LinearMap.range (θ.domRestrict (vanishing_derivations_submodule Ω)) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [h_matrix_identity_2]
    omega
  refine ⟨Ω, F, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, X, s,
    h_estimate_2, pred_trace, ?_⟩
  intro q hq homomorphism_lift_via_surjection
  by_contra zero_character_bounded_denominator
  have h_res_eq_zero : (⟨q, hq⟩ : X.R 2 0) ≠ 0 := fun h => zero_character_bounded_denominator (congrArg Subtype.val h)
  obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual Ω (X.R 2 0), φ ⟨q, hq⟩ ≠ 0 := by
    by_contra h
    exact h_res_eq_zero ((Module.forall_dual_apply_eq_zero_iff Ω _).mp fun φ => by_contra fun h' => h ⟨φ, h'⟩)
  obtain ⟨d, hd⟩ : φ ∈ LinearMap.range (θ.domRestrict (vanishing_derivations_submodule Ω)) := htop ▸ Submodule.mem_top
  obtain ⟨hlift, -⟩ := lift_specification hP X ((d : Derivation ℤ Ω Ω), 0)
  have h1 := homomorphism_lift_via_surjection d _ d.2 hlift
  rw [theta_exists d _ hlift ⟨q, hq⟩] at h1
  apply hφ
  rw [← hd]
  exact h1

end bounded_height_framework.reduced_basis_valuation.derivation_extension_lattice_reduction
