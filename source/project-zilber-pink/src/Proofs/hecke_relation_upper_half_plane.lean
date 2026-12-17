import Mathlib
import Proofs.transcendence_approximation
import Proofs.pohl_automorphism_extension
import Proofs.upper_half_plane_countability
import Proofs.germ_ring_properties
import Proofs.sl2_matrix_divisibility

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace transcendence_approximation_main.B

open Filter Topology MvPolynomial
open ideal_geometry_conjectures.Z (matrix_entrywise_analytic_complex_structure_analytic_matrices unit_interval)

noncomputable section

def commuting_subalgebra_def (f : matrix_entrywise_analytic_complex_structure_analytic_matrices) (s : unit_interval) : ℂ := 2 * (Real.pi : ℂ) * Complex.I * (f : unit_interval → ℂ) s / 12

def galois_orbit_finiteness_2 {n : ℕ} (z : Fin n → matrix_entrywise_analytic_complex_structure_analytic_matrices) (o : Option (Fin n)) (s : unit_interval) : ℂ :=
  o.elim ((s : ℝ) : ℂ) fun b => commuting_subalgebra_def (z b) s

theorem positive_det_nonzero_entry {M : Matrix (Fin 2) (Fin 2) ℤ} (hM : 0 < M.det) {w : ℂ} (hw : 0 < w.im) :
    (M 1 0 : ℂ) * w + M 1 1 ≠ 0 := by
  intro h
  have h1 := congrArg Complex.im h
  simp at h1
  rcases h1 with h1 | h1
  · rw [h1] at h
    simp at h
    rw [Matrix.det_fin_two, h, h1] at hM
    simp at hM
  · exact hw.ne' h1

theorem hecke_relation_implies_integer_matrix {N : ℕ} {a b : ℂ} (ha : 0 < a.im) (hb : 0 < b.im)
    (h : abc_analytic_foundation.j_related_by_hecke N (ideal_geometry_conjectures.upper_half_part a) (ideal_geometry_conjectures.upper_half_part b)) : ∃ M : Matrix (Fin 2) (Fin 2) ℤ, abc_analytic_foundation.mobius_fixed_point M b a := by
  have hN := abc_analytic_foundation.J.sl2z_matrix_mobius_j_invariant.quadratic_form_N_positive h
  obtain ⟨τ, τ', hτ', h1, h2⟩ := h
  obtain ⟨α, hα⟩ := abc_analytic_foundation.J.j_invariant_fundamental_domain_alt τ ⟨a, ha⟩ (h1.symm.trans (dif_pos ha))
  obtain ⟨β, hβ⟩ := abc_analytic_foundation.J.j_invariant_fundamental_domain_alt τ' ⟨b, hb⟩ (h2.symm.trans (dif_pos hb))
  have m1 : abc_analytic_foundation.mobius_fixed_point ((β⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) b τ' := by
    have := abc_analytic_foundation.J.sl2z_matrix_mobius_j_invariant.mobius_inverse_action β τ'
    rwa [← hβ] at this
  have double_poly_map : abc_analytic_foundation.mobius_fixed_point (ideal_geometry_conjectures.Z.mobius_transfer.transpose_adjugate (abc_analytic_foundation.J.digit_weighted_with_piecewise_gamma N)) τ' τ :=
    ideal_geometry_conjectures.Z.mobius_transfer.adjugate_relation_swap (by rw [hτ']; exact abc_analytic_foundation.J.sl2z_matrix_mobius_j_invariant.scaling_mobius_relation N hN τ)
  have ad_J_is_idempotent_cubed : abc_analytic_foundation.mobius_fixed_point (α : Matrix (Fin 2) (Fin 2) ℤ) τ a := by
    have := abc_analytic_foundation.J.sl2z_matrix_mobius_j_invariant.sl2z_mobius_action α τ
    rwa [← hα] at this
  exact ⟨_, abc_analytic_foundation.J.sl2z_matrix_mobius_j_invariant.mobius_transcomposition (abc_analytic_foundation.J.sl2z_matrix_mobius_j_invariant.mobius_transcomposition m1 double_poly_map) ad_J_is_idempotent_cubed⟩

theorem matrix_relation_from_upper_half_plane {N : ℕ} (z w : matrix_entrywise_analytic_complex_structure_analytic_matrices) (hz : ∀ s, 0 < ((z : unit_interval → ℂ) s).im) (hw : ∀ s, 0 < ((w : unit_interval → ℂ) s).im)
    (h : ∀ s, abc_analytic_foundation.j_related_by_hecke N (ideal_geometry_conjectures.upper_half_part ((z : unit_interval → ℂ) s)) (ideal_geometry_conjectures.upper_half_part ((w : unit_interval → ℂ) s))) :
    ∃ M : Matrix (Fin 2) (Fin 2) ℤ, ∀ s, abc_analytic_foundation.mobius_fixed_point M ((w : unit_interval → ℂ) s) ((z : unit_interval → ℂ) s) := by
  have : Countable (Matrix (Fin 2) (Fin 2) ℤ) := inferInstanceAs (Countable (Fin 2 → Fin 2 → ℤ))
  obtain ⟨M, -, hM⟩ := ideal_geometry_conjectures.Z.mobius_transfer.integer_weight_existence ideal_geometry_conjectures.Z.mobius_transfer.index_type_uncountable_mobius_transfer
    (Set.countable_univ (α := Matrix (Fin 2) (Fin 2) ℤ))
    (fun M => {s | abc_analytic_foundation.mobius_fixed_point M ((w : unit_interval → ℂ) s) ((z : unit_interval → ℂ) s)}) (fun s _ => by
      obtain ⟨M, hM⟩ := hecke_relation_implies_integer_matrix (hz s) (hw s) (h s)
      exact Set.mem_biUnion (Set.mem_univ M) hM)
  exact ⟨M, ideal_geometry_conjectures.Z.mobius_transfer.relation_extension_uncountable ideal_geometry_conjectures.Z.germ_properties.analytic_subring_zero_sets_countable w.2 z.2 M _ hM fun s hs => hs⟩

theorem mv_polynomial_characterizes_relation (hΦ : pairwise_relation_polynomial) {n : ℕ} (k : IntermediateField ℚ ℂ) (i a : Fin n) (N : ℕ) (hN : 0 < N) :
    ∃ G : MvPolynomial (Fin n) k, ∀ y : Fin n → ℂ, aeval y G = 0 ↔ abc_analytic_foundation.j_related_by_hecke N (y i) (y a) := by
  obtain ⟨Φ, -, diagonalize_cover_result⟩ := hΦ N hN
  refine ⟨rename ![i, a] (Φ.map (algebraMap ℚ k)), fun y => ?_⟩
  have e : y ∘ ![i, a] = ![y i, y a] := by funext j; fin_cases j <;> rfl
  rw [aeval_rename, MvPolynomial.aeval_map_algebraMap, e, diagonalize_cover_result]

theorem existence_of_upper_half_plane_lift (hΦ : pairwise_relation_polynomial) {n : ℕ} (k : IntermediateField ℚ ℂ) (x : Fin n → ℂ) (J T1 I : Finset (Fin n))
    (hP : transcendence_setup_transcendence_approximation_main k x J T1 I) :
    ∃ z : Fin n → matrix_entrywise_analytic_complex_structure_analytic_matrices, (∀ i s, 0 < ((z i : unit_interval → ℂ) s).im) ∧
      (∀ i, (fun s => ideal_geometry_conjectures.upper_half_part ((z i : unit_interval → ℂ) s)) ∈ matrix_entrywise_analytic_complex_structure_analytic_matrices) ∧
      (∀ G : MvPolynomial (Fin n) k,
        (∀ s, aeval (fun i => ideal_geometry_conjectures.upper_half_part ((z i : unit_interval → ℂ) s)) G = 0) ↔ aeval x G = 0) ∧
      (∀ i, (∃ c, ∀ s, (z i : unit_interval → ℂ) s = c) ↔ i ∈ J) ∧
      ∀ i, i ∉ J → ∃ (o : Option (Fin n)) (c0 c1 c2 abs_le_one_cases : ℂ), (∀ b, o = some b → b ∈ T1 \ I) ∧
        ∀ s, c2 * galois_orbit_finiteness_2 z o s + abs_le_one_cases ≠ 0 ∧ commuting_subalgebra_def (z i) s * (c2 * galois_orbit_finiteness_2 z o s + abs_le_one_cases) = c0 * galois_orbit_finiteness_2 z o s + c1 := by
  obtain ⟨z, hasFDeriv_im_of_hasDerivAt, hj, hrel, normalized_ratio_eq_p, hcst⟩ := pohl_automorphism_extension k x J T1 I hP
  refine ⟨z, hasFDeriv_im_of_hasDerivAt, hj, hrel, hcst, fun i hi => ?_⟩
  obtain ⟨a, h_23, N, hN⟩ := hP.existence_of_nonzero_scalar_j i hi
  obtain ⟨G, hG⟩ := mv_polynomial_characterizes_relation hΦ k i a N (abc_analytic_foundation.J.sl2z_matrix_mobius_j_invariant.quadratic_form_N_positive hN)
  obtain ⟨M, hM⟩ := matrix_relation_from_upper_half_plane (z i) (z a) (hasFDeriv_im_of_hasDerivAt i) (hasFDeriv_im_of_hasDerivAt a) fun s => (hG _).1 ((hrel G).2 ((hG x).2 hN) s)
  have hd : ∀ s, (M 1 0 : ℂ) * (z a : unit_interval → ℂ) s + M 1 1 ≠ 0 := fun s => positive_det_nonzero_entry (hM s).1 (hasFDeriv_im_of_hasDerivAt a s)
  by_cases haI : a ∈ I
  · obtain ⟨u, v, huv⟩ := normalized_ratio_eq_p a haI
    refine ⟨none, 2 * Real.pi * Complex.I / 12 * M 0 0 * v, 2 * Real.pi * Complex.I / 12 * (M 0 0 * u + M 0 1),
      M 1 0 * v, M 1 0 * u + M 1 1, fun b hb => absurd hb (by simp), fun s => ?_⟩
    have e : (M 1 0 : ℂ) * v * galois_orbit_finiteness_2 z none s + (M 1 0 * u + M 1 1) = M 1 0 * (z a : unit_interval → ℂ) s + M 1 1 := by
      rw [huv]; simp only [galois_orbit_finiteness_2, Option.elim_none]; ring
    refine ⟨by rw [e]; exact hd s, ?_⟩
    rw [e]
    have h2 := (hM s).2
    simp only [galois_orbit_finiteness_2, Option.elim_none, commuting_subalgebra_def]
    rw [huv] at h2 ⊢
    linear_combination (-(2 * (Real.pi : ℂ) * Complex.I / 12)) * h2
  · have hκ : (2 * (Real.pi : ℂ) * Complex.I / 12) ≠ 0 := by simp [Real.pi_ne_zero]
    refine ⟨some a, M 0 0, 2 * Real.pi * Complex.I / 12 * M 0 1, M 1 0 / (2 * Real.pi * Complex.I / 12), M 1 1,
      fun b hb => by cases hb; exact Finset.mem_sdiff.2 ⟨h_23, haI⟩, fun s => ?_⟩
    have e : (M 1 0 : ℂ) / (2 * Real.pi * Complex.I / 12) * galois_orbit_finiteness_2 z (some a) s + M 1 1 =
        M 1 0 * (z a : unit_interval → ℂ) s + M 1 1 := by
      simp only [galois_orbit_finiteness_2, Option.elim_some, commuting_subalgebra_def]
      rw [show 2 * (Real.pi : ℂ) * Complex.I * (z a : unit_interval → ℂ) s / 12 =
        2 * Real.pi * Complex.I / 12 * (z a : unit_interval → ℂ) s by ring, ← mul_assoc, div_mul_cancel₀ _ hκ]
    refine ⟨by rw [e]; exact hd s, ?_⟩
    rw [e]
    have h2 := (hM s).2
    simp only [galois_orbit_finiteness_2, Option.elim_some, commuting_subalgebra_def]
    linear_combination (-(2 * (Real.pi : ℂ) * Complex.I / 12)) * h2

end

end transcendence_approximation_main.B
