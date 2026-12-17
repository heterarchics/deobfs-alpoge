import Mathlib
import Proofs.transcendence_approximation
import Proofs.hecke_relation_upper_half_plane
import Proofs.germ_ring_properties
import Proofs.modular_cusp_analyticity

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace transcendence_approximation_main.B

open Filter Topology MvPolynomial
open ideal_geometry_conjectures.Z (height_growth_analytic unit_interval)

noncomputable section

theorem derivation_aeval_multivariate_poly {k F κ : Type} [Field k] [Field F] [Algebra k ℂ] [Algebra ℂ F] [Algebra k F]
    [IsScalarTower k ℂ F] [Fintype κ] (D : Derivation ℂ F F) (y : κ → F) (G : MvPolynomial κ k) :
    D (aeval y G) = ∑ j, aeval y (pderiv j G) * D (y j) := by
  classical
  induction G using MvPolynomial.induction_on with
  | C c => simp [IsScalarTower.algebraMap_apply k ℂ F]
  | add p q hp hq => simp [add_mul, Finset.sum_add_distrib, hp, hq]
  | mul_X p i hp =>
    simp only [pderiv_mul, map_add, map_mul, aeval_X, add_mul, Finset.sum_add_distrib, D.leibniz, hp, smul_eq_mul,
      Finset.mul_sum]
    rw [add_comm]
    congr 1
    · exact Finset.sum_congr rfl fun k _ => by ring
    · rw [Finset.sum_eq_single i (fun k _ hk => by simp [pderiv_X_of_ne hk.symm]) (by simp)]
      simp

def bind1_into_constant_is_eval (s : unit_interval) : height_growth_analytic →ₐ[ℂ] ℂ := (Pi.evalAlgHom ℂ (fun _ : unit_interval => ℂ) s).comp height_growth_analytic.val

theorem eval_at_point_eq_coe_apply (s : unit_interval) (f : height_growth_analytic) : bind1_into_constant_is_eval s f = (f : unit_interval → ℂ) s := rfl

theorem eval_separates_points {f g : height_growth_analytic} (h : ∀ s, bind1_into_constant_is_eval s f = bind1_into_constant_is_eval s g) : f = g := Subtype.ext (funext h)

theorem nonzero_eval_implies_nonzero_in_fraction_ring [IsDomain height_growth_analytic] {f : height_growth_analytic} (s : unit_interval) (hs : bind1_into_constant_is_eval s f ≠ 0) : algebraMap height_growth_analytic (FractionRing height_growth_analytic) f ≠ 0 :=
  fun h => hs (by rw [(map_eq_zero_iff _ (IsFractionRing.injective height_growth_analytic (FractionRing height_growth_analytic))).1 h, map_zero])

def sigma_k_component (z : height_growth_analytic) (hz : ∀ s, 0 < ((z : unit_interval → ℂ) s).im) : height_growth_analytic := ⟨_, (ideal_geometry_conjectures.Z.j_invariant_differential_relation_for_Z _ z.2 hz).1⟩
def sigma_k1_component (z : height_growth_analytic) (hz : ∀ s, 0 < ((z : unit_interval → ℂ) s).im) : height_growth_analytic := ⟨_, (ideal_geometry_conjectures.Z.j_invariant_differential_relation_for_Z _ z.2 hz).2.1⟩
def sigma_k2_component (z : height_growth_analytic) (hz : ∀ s, 0 < ((z : unit_interval → ℂ) s).im) : height_growth_analytic := ⟨_, (ideal_geometry_conjectures.Z.j_invariant_differential_relation_for_Z _ z.2 hz).2.2.1⟩
def sigma_k3_component (z : height_growth_analytic) (hz : ∀ s, 0 < ((z : unit_interval → ℂ) s).im) : height_growth_analytic := ⟨_, (ideal_geometry_conjectures.Z.j_invariant_differential_relation_for_Z _ z.2 hz).2.2.2.1⟩
def real_embedding : height_growth_analytic := ⟨fun s => ((s : ℝ) : ℂ), ⟨Complex.ofRealCLM, fun t _ => Complex.ofRealCLM.analyticAt t,
  fun t => (Complex.ofRealCLM_apply _).symm⟩⟩

theorem sigma_k0_eval_eq (z : height_growth_analytic) (hz : ∀ s, 0 < ((z : unit_interval → ℂ) s).im) (s : unit_interval) :
    bind1_into_constant_is_eval s (sigma_k_component z hz) = action_e_n_k_definable z s := rfl

theorem derivation_sigma_relations [IsDomain height_growth_analytic] (norm_quotient_bound : Derivation ℂ (FractionRing height_growth_analytic) (FractionRing height_growth_analytic))
    (hD0 : ∀ f : height_growth_analytic, ∃ g : height_growth_analytic, (g : unit_interval → ℂ) = ideal_geometry_conjectures.Z.pullback_section f ∧
      norm_quotient_bound (algebraMap height_growth_analytic (FractionRing height_growth_analytic) f) = algebraMap height_growth_analytic (FractionRing height_growth_analytic) g)
    (z : height_growth_analytic) (hz : ∀ s, 0 < ((z : unit_interval → ℂ) s).im) :
    norm_quotient_bound (algebraMap height_growth_analytic (FractionRing height_growth_analytic) (sigma_k1_component z hz)) = norm_quotient_bound (algebraMap height_growth_analytic _ (sigma_k_component z hz)) *
                         (algebraMap height_growth_analytic (FractionRing height_growth_analytic) (sigma_k1_component z hz) ^ 2 - algebraMap height_growth_analytic _ (sigma_k2_component z hz)) ∧
      norm_quotient_bound (algebraMap height_growth_analytic (FractionRing height_growth_analytic) (sigma_k2_component z hz)) = norm_quotient_bound (algebraMap height_growth_analytic _ (sigma_k_component z hz)) *
        (4 * (algebraMap height_growth_analytic (FractionRing height_growth_analytic) (sigma_k1_component z hz) * algebraMap height_growth_analytic _ (sigma_k2_component z hz) -
          algebraMap height_growth_analytic _ (sigma_k3_component z hz))) ∧
      norm_quotient_bound (algebraMap height_growth_analytic (FractionRing height_growth_analytic) (sigma_k3_component z hz)) = norm_quotient_bound (algebraMap height_growth_analytic _ (sigma_k_component z hz)) *
        (6 * (algebraMap height_growth_analytic (FractionRing height_growth_analytic) (sigma_k1_component z hz) * algebraMap height_growth_analytic _ (sigma_k3_component z hz) -
          algebraMap height_growth_analytic _ (sigma_k2_component z hz) ^ 2)) := by
  have h5 := (ideal_geometry_conjectures.Z.j_invariant_differential_relation_for_Z _ z.2 hz).2.2.2.2.1
  obtain ⟨gt, hgt, ht⟩ := hD0 (sigma_k_component z hz)
  obtain ⟨gp, hgp, hp⟩ := hD0 (sigma_k1_component z hz)
  obtain ⟨int_vec_to_rat, hgq, hq⟩ := hD0 (sigma_k2_component z hz)
  obtain ⟨subring_of_pairs, hgr, hr⟩ := hD0 (sigma_k3_component z hz)
  rw [ht, hp, hq, hr]
  refine ⟨?_, ?_, ?_⟩
  · have e : gp = gt * (sigma_k1_component z hz ^ 2 - sigma_k2_component z hz) := eval_separates_points fun s => by
      simp only [map_mul, map_sub, map_pow, eval_at_point_eq_coe_apply]
      rw [congrFun hgp s, congrFun hgt s]
      exact (h5 s).1
    rw [e]; simp only [map_mul, map_sub, map_pow]
  · have e : int_vec_to_rat = gt * (4 * (sigma_k1_component z hz * sigma_k2_component z hz - sigma_k3_component z hz)) := eval_separates_points fun s => by
      simp only [map_mul, map_sub, map_ofNat, eval_at_point_eq_coe_apply]
      rw [congrFun hgq s, congrFun hgt s]
      exact (h5 s).2.1
    rw [e]; simp only [map_mul, map_sub, map_ofNat]
  · have e : subring_of_pairs = gt * (6 * (sigma_k1_component z hz * sigma_k3_component z hz - sigma_k2_component z hz ^ 2)) := eval_separates_points fun s => by
      simp only [map_mul, map_sub, map_ofNat, map_pow, eval_at_point_eq_coe_apply]
      rw [congrFun hgr s, congrFun hgt s]
      exact (h5 s).2.2.1
    rw [e]; simp only [map_mul, map_sub, map_ofNat, map_pow]

theorem discriminant_nonzero_sigma_embedding_derivations [IsDomain height_growth_analytic] (z : height_growth_analytic) (hz : ∀ s, 0 < ((z : unit_interval → ℂ) s).im) (s0 : unit_interval) :
    algebraMap height_growth_analytic (FractionRing height_growth_analytic) (sigma_k2_component z hz) ^ 3 - algebraMap height_growth_analytic _ (sigma_k3_component z hz) ^ 2 ≠ 0 := by
  rw [← map_pow, ← map_pow, ← map_sub]
  refine nonzero_eval_implies_nonzero_in_fraction_ring s0 ?_
  simp only [map_sub, map_pow]
  exact sub_ne_zero.2 ((ideal_geometry_conjectures.Z.j_invariant_differential_relation_for_Z _ z.2 hz).2.2.2.2.1 s0).2.2.2.1

theorem j_invariant_formula_sigma_embedding_derivations [IsDomain height_growth_analytic] (z : height_growth_analytic) (hz : ∀ s, 0 < ((z : unit_interval → ℂ) s).im) (s0 : unit_interval) (eval2_hom_from_subring : height_growth_analytic)
    (eval2_eq_upper_half : ∀ s, (eval2_hom_from_subring : unit_interval → ℂ) s = ideal_geometry_conjectures.upper_half_part ((z : unit_interval → ℂ) s)) :
    1728 * algebraMap height_growth_analytic (FractionRing height_growth_analytic) (sigma_k2_component z hz) ^ 3 /
      (algebraMap height_growth_analytic (FractionRing height_growth_analytic) (sigma_k2_component z hz) ^ 3 - algebraMap height_growth_analytic _ (sigma_k3_component z hz) ^ 2) =
        algebraMap height_growth_analytic _ eval2_hom_from_subring := by
  have hxj : 1728 * sigma_k2_component z hz ^ 3 = eval2_hom_from_subring * (sigma_k2_component z hz ^ 3 - sigma_k3_component z hz ^ 2) := eval_separates_points fun s => by
    simp only [map_mul, map_sub, map_pow, map_ofNat, eval_at_point_eq_coe_apply, eval2_eq_upper_half]
    have h4 := ((ideal_geometry_conjectures.Z.j_invariant_differential_relation_for_Z _ z.2 hz).2.2.2.2.1 s).2.2.2.1
    have h5 := ((ideal_geometry_conjectures.Z.j_invariant_differential_relation_for_Z _ z.2 hz).2.2.2.2.1 s).2.2.2.2
    simp only [ideal_geometry_conjectures.append_five] at h5
    exact (div_eq_iff (sub_ne_zero.2 h4)).1 h5
  rw [div_eq_iff (discriminant_nonzero_sigma_embedding_derivations z hz s0)]
  have := congrArg (algebraMap height_growth_analytic (FractionRing height_growth_analytic)) hxj
  simpa only [map_mul, map_sub, map_pow, map_ofNat] using this

end

end transcendence_approximation_main.B
