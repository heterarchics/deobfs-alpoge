import Proofs.spectral_operator_sl2
import Proofs.operator_completion_approximation
set_option autoImplicit false

open Filter Topology
open scoped InnerProductSpace
namespace ideal_saturation_main_theorems.spectral_sl2_analytic

theorem structural_identities_domain_invariance_finite_dim_approximation : structural_identities_prop → domain_invariance_prop → finite_dim_approximation_prop := by
  intro G_i_w_is_eval sl S _ _ P hP
  obtain ⟨k, e1, e2, -, -, -, -, -, -, -, -, -, -, -, -, -, nn⟩ := G_i_w_is_eval S P hP.1
  have st := (sl S P hP).1
  obtain ⟨J, left_kernel_of_one_minus_eps⟩ := hP.2
  have ad : ∀ u v, ⟪P.d u, v⟫_ℂ = ⟪u, P.d' v⟫_ℂ := fun u v => by
    rw [e1, e2, LinearMap.add_apply, LinearMap.add_apply, inner_add_left, inner_add_right, k.adj u v, k.h_weight_split u v]
  have mem_A_j_div_mem_A_j : ∀ u v, ⟪P.d' u, v⟫_ℂ = ⟪u, P.d v⟫_ℂ := fun u v => by rw [← inner_conj_symm, ← ad v u, inner_conj_symm]
  obtain ⟨n, A, R, hA, hR, e⟩ := (left_kernel_of_one_minus_eps.homotopy (1 / 4) (by norm_num)).exists
  obtain ⟨m, F, hF⟩ := left_kernel_of_one_minus_eps.compact n (1 / 4) (by norm_num)
  refine etale_lifting.distance_p1X_2L (P.d + P.d') (fun u v => ?_) P.joint_orthogonal_complement (fun u => (st u).2.2.2) (fun u hu => ?_) F fun s =>
    etale_lifting.monoid_inequality_bound ad hA hR (e s) (hF s) (nn s).1 (norm_nonneg _) (norm_nonneg _)
  · rw [LinearMap.add_apply, LinearMap.add_apply, inner_add_left, inner_add_right, ad, mem_A_j_div_mem_A_j, add_comm]
  · obtain ⟨s, s1, s2⟩ := (st u).1.1 hu
    have := ((s2 P.d_plus (by simp)).add (s2 P.d_minus (by simp))).add ((s2 P.neg_composite_sigma_hodge_spectral_operators_and_structures_2 (by simp)).add (s2 P.neg_composite_sigma_hodge_spectral_operators_and_structures_3 (by simp)))
    rw [add_zero, add_zero] at this
    refine ⟨s, s1, this.congr fun j => ?_⟩
    exact (congrArg₂ (· + ·) (LinearMap.congr_fun e1 (s j)) (LinearMap.congr_fun e2 (s j))).symm

end ideal_saturation_main_theorems.spectral_sl2_analytic
