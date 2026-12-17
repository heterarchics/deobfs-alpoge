import Mathlib
import Proofs.weierstrass_p_sigma_lattice
import Proofs.eisenstein_series_lattice
import Proofs.weierstrass_p_analytic
import Proofs.period_pair_lattice_structure
import Proofs.weierstrass_curve_parametrization

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace elliptic_torsion_conjecture.weierstrass_period_bounds.division_algebra_existence_2

open Polynomial WeierstrassCurve.Affine elliptic_torsion_conjecture.weierstrass_period_bounds.U

noncomputable section

def period_pair_divide_by_n (L : PeriodPair) (N : ℕ) (hN : 0 < N) : PeriodPair where
  ω₁ := L.ω₁ / N
  ω₂ := L.ω₂ / N
  indep := by
    have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
    refine LinearIndependent.pair_iff.mpr fun s t hst => ?_
    refine LinearIndependent.pair_iff.mp L.indep s t ?_
    rw [Complex.real_smul, Complex.real_smul] at hst ⊢
    have h2 := congrArg (· * (N : ℂ)) hst
    simp only [zero_mul, add_mul] at h2
    rw [← h2]
    field_simp

theorem lattice_extension_by_element (L : PeriodPair) (w : ℂ) (N : ℕ) (hN : 0 < N) (hw : (N : ℂ) * w ∈ L.lattice) :
    ∃ L' : PeriodPair, ∀ z : ℂ, z ∈ L'.lattice ↔ ∃ k : ℤ, z - k * w ∈ L.lattice := by
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  set S : Submodule ℤ ℂ := L.lattice ⊔ Submodule.span ℤ {w} with h_s_def_3
  have image_in_v : ∀ z, z ∈ S ↔ ∃ k : ℤ, z - k * w ∈ L.lattice := by
    intro z
    rw [Submodule.mem_sup]
    constructor
    · rintro ⟨y, hy, v, fatou_component, rfl⟩
      obtain ⟨k, rfl⟩ := Submodule.mem_span_singleton.mp fatou_component
      exact ⟨k, by simpa [zsmul_eq_mul] using hy⟩
    · rintro ⟨k, hk⟩
      exact ⟨z - k * w, hk, k * w, Submodule.mem_span_singleton.mpr ⟨k, by simp [zsmul_eq_mul]⟩,
        by ring⟩
  set strong_regular_det_property := period_pair_divide_by_n L N hN
  have h_finrank_le_s : L.lattice ≤ S := le_sup_left
  have h_le_lattice : S ≤ strong_regular_det_property.lattice := by
    apply sup_le
    · intro z hz
      obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hz
      refine PeriodPair.mem_lattice.mpr ⟨m * N, n * N, ?_⟩
      simp only [strong_regular_det_property, period_pair_divide_by_n]
      push_cast
      field_simp
    · rw [Submodule.span_le, Set.singleton_subset_iff]
      obtain ⟨m, n, h⟩ := PeriodPair.mem_lattice.mp hw
      refine PeriodPair.mem_lattice.mpr ⟨m, n, ?_⟩
      simp only [strong_regular_det_property, period_pair_divide_by_n]
      field_simp
      linear_combination h
  let tower_bound_intermediate := Submodule.basisOfPidOfLE h_le_lattice strong_regular_det_property.latticeBasis
  have bilinear_form_action_on_f_i : Module.finrank ℤ S = tower_bound_intermediate.1 := by
    rw [Module.finrank_eq_card_basis tower_bound_intermediate.2, Fintype.card_fin]
  have : Module.Finite ℤ S := Module.Finite.of_basis tower_bound_intermediate.2
  have h_card_sum : Module.finrank ℤ S ≤ 2 := by
    have := Submodule.finrank_mono h_le_lattice
    rwa [PeriodPair.finrank_lattice] at this
  have h_finrank_ge_two : 2 ≤ Module.finrank ℤ S := by
    have := Submodule.finrank_mono h_finrank_le_s
    rwa [PeriodPair.finrank_lattice] at this
  have hn2 : tower_bound_intermediate.1 = 2 := by omega
  let box_scalar_multiple : Module.Basis (Fin 2) ℤ S := tower_bound_intermediate.2.reindex (finCongr hn2)
  have hsum : ∀ s : S, (s : ℂ) = ((box_scalar_multiple.repr s 0 : ℤ) : ℂ) * (box_scalar_multiple 0 : ℂ) + ((box_scalar_multiple.repr s 1 : ℤ) : ℂ) * (box_scalar_multiple 1 : ℂ) := by
    intro s
    have e := box_scalar_multiple.sum_repr s
    rw [Fin.sum_univ_two] at e
    have e2 := congrArg (fun x : S => (x : ℂ)) e
    simp only [Submodule.coe_add, Submodule.coe_smul, zsmul_eq_mul] at e2
    exact e2.symm
  have h_deformation : ⊤ ≤ Submodule.span ℝ (Set.range ![(box_scalar_multiple 0 : ℂ), (box_scalar_multiple 1 : ℂ)]) := by
    have key : ∀ s ∈ S, s ∈ Submodule.span ℝ (Set.range ![(box_scalar_multiple 0 : ℂ), (box_scalar_multiple 1 : ℂ)]) := by
      intro s hs
      rw [show s = _ from hsum ⟨s, hs⟩]
      refine add_mem ?_ ?_
      · rw [← Complex.ofReal_intCast, ← Complex.real_smul]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, by simp⟩)
      · rw [← Complex.ofReal_intCast, ← Complex.real_smul]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, by simp⟩)
    intro z _
    rw [← L.basis.sum_repr z, Fin.sum_univ_two]
    refine add_mem (Submodule.smul_mem _ _ ?_) (Submodule.smul_mem _ _ ?_)
    · rw [PeriodPair.basis_zero]; exact key _ (h_finrank_le_s L.ω₁_mem_lattice)
    · rw [PeriodPair.basis_one]; exact key _ (h_finrank_le_s L.ω₂_mem_lattice)
  have hind : LinearIndependent ℝ ![(box_scalar_multiple 0 : ℂ), (box_scalar_multiple 1 : ℂ)] :=
    linearIndependent_of_top_le_span_of_card_eq_finrank h_deformation (by simp)
  refine ⟨⟨(box_scalar_multiple 0 : ℂ), (box_scalar_multiple 1 : ℂ), hind⟩, fun z => ?_⟩
  rw [← image_in_v]
  constructor
  · intro hz
    obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hz
    rw [← zsmul_eq_mul, ← zsmul_eq_mul]
    exact add_mem (S.smul_mem m (box_scalar_multiple 0).2) (S.smul_mem n (box_scalar_multiple 1).2)
  · intro hz
    refine PeriodPair.mem_lattice.mpr ⟨box_scalar_multiple.repr ⟨z, hz⟩ 0, box_scalar_multiple.repr ⟨z, hz⟩ 1, ?_⟩
    exact (hsum ⟨z, hz⟩).symm


theorem torsion_point_lattice_existence (l : ℂ) (h_last_bound_2 : l ≠ 0) (l_ne_one : l ≠ 1) (T : (augmented_label l).toAffine.Point) (N : ℕ)
    (hN : 1 ≤ N) (hT : addOrderOf T = N) :
    ∃ Λ : lattice_relation_data l, Λ.N = N ∧ Λ.lattice_relation_polynomial_family 2 = g l (AddSubgroup.zmultiples T) := by
  obtain ⟨L1, h_l1, modular_param_prop⟩ := elliptic_torsion_conjecture.weierstrass_period_bounds.u_modular_parametrization_property_theorem l h_last_bound_2 l_ne_one
  obtain ⟨bound_add_diophantine_approximation_bounds_7, existence_of_differentiable_determinant_function, hsurj⟩ := elliptic_torsion_conjecture.weierstrass_period_bounds.period_pair_lattice_structure.weierstrass_sigma_additive_surjective l L1 modular_param_prop
  obtain ⟨z0, norm_nonneg_z⟩ := hsurj T
  have weierstrass_point_eq_smul_t : ∀ k : ℤ, weierstrass_parametrization_point L1 (a_le_t_minus_invR_times_J_t_eq_one l) (augmented_label l) ((k : ℂ) * z0) = k • T := by
    intro k
    have := map_zsmul (elliptic_torsion_conjecture.weierstrass_period_bounds.period_pair_lattice_structure.wp_add_monoid_hom l L1 bound_add_diophantine_approximation_bounds_7) k z0
    rw [zsmul_eq_mul] at this
    rw [← norm_nonneg_z]
    exact this
  have h_weierstrass_param_point : ∀ k : ℕ, weierstrass_parametrization_point L1 (a_le_t_minus_invR_times_J_t_eq_one l) (augmented_label l) ((k : ℂ) * z0) = k • T := by
    intro k
    have := weierstrass_point_eq_smul_t k
    rwa [Int.cast_natCast, natCast_zsmul] at this
  have theta_nonvanishing : (N : ℂ) * z0 ∈ L1.lattice := by
    rw [← existence_of_differentiable_determinant_function, h_weierstrass_param_point, ← hT, addOrderOf_nsmul_eq_zero]
  have add_order_eq_n : ∀ k : ℕ, 0 < k → (k : ℂ) * z0 ∈ L1.lattice → N ≤ k := by
    intro k hk h_k_lt_z
    rw [← existence_of_differentiable_determinant_function, h_weierstrass_param_point] at h_k_lt_z
    rw [← hT]
    exact Nat.le_of_dvd hk (addOrderOf_dvd_of_nsmul_eq_zero h_k_lt_z)
  obtain ⟨L', hL'⟩ := lattice_extension_by_element L1 z0 N (by omega) theta_nonvanishing
  obtain ⟨L2, lattice_existence, normalized_lattice_witness⟩ := elliptic_torsion_conjecture.weierstrass_period_bounds.normalized_lattice_existence_theorem L'
  have hL2 : ∀ z, z ∈ L2.lattice ↔ ∃ k : ℤ, z - k * z0 ∈ L1.lattice := by
    intro z; rw [lattice_existence]; exact hL' z
  have hle : L1.lattice ≤ L2.lattice := fun z hz => (hL2 z).2 ⟨0, by simpa using hz⟩
  obtain ⟨a, b, hab⟩ := PeriodPair.mem_lattice.mp (hle L1.ω₁_mem_lattice)
  obtain ⟨c, e, hce⟩ := PeriodPair.mem_lattice.mp (hle L1.ω₂_mem_lattice)
  set M : Matrix (Fin 2) (Fin 2) ℤ := !![a, b; c, e]
  have h0 : L1.ω₁ = (M 0 0 : ℂ) * L2.ω₁ + (M 0 1 : ℂ) * L2.ω₂ := by simp [M, hab]
  have h1 : L1.ω₂ = (M 1 0 : ℂ) * L2.ω₁ + (M 1 1 : ℂ) * L2.ω₂ := by simp [M, hce]
  have h_zero_locus_prop : point_subgroup_from_lattice L1 L2 (a_le_t_minus_invR_times_J_t_eq_one l) (augmented_label l) = AddSubgroup.zmultiples T := by
    rw [elliptic_torsion_conjecture.weierstrass_period_bounds.period_pair_lattice_structure.image_eq_lattice_map l L1 L2 bound_add_diophantine_approximation_bounds_7]
    ext P
    rw [AddSubgroup.mem_map, AddSubgroup.mem_zmultiples_iff]
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨k, hk⟩ := (hL2 z).1 hz
      refine ⟨k, ?_⟩
      have e1 : z = (z - k * z0) + k * z0 := by ring
      show k • T = weierstrass_parametrization_point L1 (a_le_t_minus_invR_times_J_t_eq_one l) (augmented_label l) z
      rw [e1, bound_add_diophantine_approximation_bounds_7, (existence_of_differentiable_determinant_function _).2 hk, zero_add, weierstrass_point_eq_smul_t]
    · rintro ⟨k, rfl⟩
      exact ⟨(k : ℂ) * z0, (hL2 _).2 ⟨k, by simp⟩, weierstrass_point_eq_smul_t k⟩
  obtain ⟨_, _, h_weierstrass_period_bounds, h_period_bound, h_unified_bundle⟩ := elliptic_torsion_conjecture.weierstrass_period_bounds.universe_satisfies_unified_hypotheses_bundle
  have det_bound_divisibility : M.det.natAbs = N := by
    rw [← h_period_bound l L1 L2 M modular_param_prop h0 h1, h_zero_locus_prop, to_fin_conversion, Nat.card_zmultiples, hT]
  have hprim := h_unified_bundle L1 L2 M h0 h1
    ⟨z0, (hL2 z0).2 ⟨1, by simp⟩, fun k hk h_k_lt_z => det_bound_divisibility ▸ add_order_eq_n k hk h_k_lt_z⟩
  refine ⟨⟨L1, L2, M, h_l1, normalized_lattice_witness, h0, h1, hprim, modular_param_prop⟩, det_bound_divisibility, ?_⟩
  show shifted_weierstrass_polynomial (if ((2 : Fin 4) : ℕ) < 2 then L1 else L2) (a_le_t_minus_invR_times_J_t_eq_one l) = _
  rw [if_neg (by decide), h_weierstrass_period_bounds l L1 L2 modular_param_prop hle, h_zero_locus_prop]

end

end elliptic_torsion_conjecture.weierstrass_period_bounds.division_algebra_existence_2
