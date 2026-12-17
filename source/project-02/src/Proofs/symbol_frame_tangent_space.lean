import Proofs.frame_coefficient_vanishing

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation.lattice_reduction_core

open Module
open scoped Classical

namespace frame_coefficient_approximation

variable {k F : Type} [Field k] [Field F] [Algebra k F] [alg_closed_char_zero_with_transcendental_ext k F]

theorem symbol (hL : conjecture_bundle_reduced_basis_valuation) (hC : has_valuation_axioms) (hA : has_derivative_axioms) (hO : has_compatible_deriv_val_axioms) (X : Frame k F) (n : ℤ)
    (z : valuation_subring_data_reduced_basis_valuation k F → F) (hz : ∀ P : valuation_subring_data_reduced_basis_valuation k F, P.to_fin_conversion (z P) = 1) (Y : zeta_function_structure k F (valuation_subring_data_reduced_basis_valuation k F))
    (hc : ∀ P i q, Y.c P i q = dual_coefficient_map X n (z P) P i q) (ht : ∀ P i, Y.t P i = z P ^ i * X.D (z P) ^ n)
    (f : F) : ∃ T : End k F, (∀ q, T q = twisted_derivation_apply_lattice_reduction_core X n (node_image X f) q) ∧
      Y.branch_data n T fun P i => P.basis_enum (z P) i (f * X.D (z P)) := by
  obtain ⟨hlift, h_dual_result_2⟩ := (hA k F X).2.1 f
  obtain ⟨-, hP⟩ := hO k F X 0 (node_image X f) hlift
  have hG : ∀ P i g, Y.G P i g ↔ P.upper_tail_sup (i - n * X.K P) g := fun P i g => by
    simp only [zeta_function_structure.G, hc]
    exact coefficient_vanishing_iff_truncation hC X n (hz P) i g
  have hα : ∀ P i, P.basis_enum (z P) i (f * X.D (z P)) = dual_coefficient_map X (-1) (z P) P i f := fun P i => by
    simp only [dual_coefficient_map, zpow_neg_one, div_inv_eq_mul]
  have hB := bad_place_set_finite hL hC X z hz (-1) f
  simp only [zpow_neg_one, div_inv_eq_mul, ← h_dual_result_2] at hB
  set N := 1 + ∑ P ∈ hB.toFinset, (-(P.to_fin_conversion (node_image X f (z P)))).toNat with card_def_2
  have hN : ∀ P : valuation_subring_data_reduced_basis_valuation k F, P.upper_tail_sup (1 - N) (node_image X f (z P)) := fun P => by
    by_cases h : P.upper_tail_sup 0 (node_image X f (z P))
    · exact h.imp_right fun h' => le_trans (by omega) h'
    · have h1 : (-(P.to_fin_conversion (node_image X f (z P)))).toNat ≤ ∑ P ∈ hB.toFinset, (-(P.to_fin_conversion (node_image X f (z P)))).toNat :=
        Finset.single_le_sum (f := fun P => (-(P.to_fin_conversion (node_image X f (z P)))).toNat) (fun _ _ => Nat.zero_le _)
          (hB.mem_toFinset.2 h)
      have h2 := Int.self_le_toNat (-(P.to_fin_conversion (node_image X f (z P))))
      right
      omega
  let T : End k F :=
    { toFun := twisted_derivation_apply_lattice_reduction_core X n (node_image X f)
      map_add' := fun a b => by simp only [twisted_derivation_apply_lattice_reduction_core, map_add]; ring
      map_smul' := fun c a => by
        simp only [twisted_derivation_apply_lattice_reduction_core, h_dual_result_2, RingHom.id_apply, Algebra.smul_def]
        simp only [Derivation.leibniz, Derivation.map_algebraMap, smul_eq_mul, mul_zero, add_zero]
        ring }
  refine ⟨T, fun q => rfl, ⟨⟨hB.toFinset, N, fun P i g hg => ?_, fun P h_product_bound_6 g hg => ?_⟩, fun P j l => ?_, ?_⟩⟩
  · obtain ⟨h2, -⟩ := hP P (z P) (hz P)
    rw [hG] at hg ⊢
    rw [show i - (N : ℤ) - n * X.K P = i - n * X.K P - N by ring]
    exact (h2 N (hN P) _ g hg).2 n
  · obtain ⟨-, h3, -⟩ := hP P (z P) (hz P)
    have independent_on_Z : P.upper_tail_sup 0 (node_image X f (z P)) := by simpa using h_product_bound_6
    rw [hG, zero_sub] at hg ⊢
    exact (h3 independent_on_Z g).2 n hg
  · obtain ⟨-, -, -, h5⟩ := hP P (z P) (hz P)
    simp only [zeta_function_structure.m, hc, ht]
    show dual_coefficient_map X n (z P) P j (twisted_derivation_apply_lattice_reduction_core X n (node_image X f) _) = _
    rw [h5, h_dual_result_2]
  · simpa only [hα] using finite_support_of_approximation_function hL hC X z hz (-1) f

end frame_coefficient_approximation

theorem lattice_valuation_derivative_imply_tangent_space : main_implication_4_lattice_reduction_core := by
  intro hL hC hA hO k F _ _ _ _ X n z hz
  let Y : zeta_function_structure k F (valuation_subring_data_reduced_basis_valuation k F) :=
    { c := fun P i => frame_coefficient_approximation.linear_map_from_frame_division hC X n (hz P) i
      t := fun P i => z P ^ i * X.D (z P) ^ n
      fin := fun q => frame_coefficient_approximation.finite_support_of_approximation_function hL hC X z hz n q
      dual := fun P i j => frame_coefficient_approximation.coefficient_orthogonality hC X n (hz P) i j }
  have hG : ∀ P i q, Y.G P i q ↔ P.upper_tail_sup (i - n * X.K P) q := fun P i q =>
    frame_coefficient_approximation.coefficient_vanishing_iff_truncation hC X n (hz P) i q
  refine ⟨Y, fun _ _ _ => rfl, hG, fun Q v => ?_,
    frame_coefficient_approximation.symbol hL hC hA hO X n z hz Y (fun _ _ _ => rfl) (fun _ _ => rfl)⟩
  obtain ⟨q, hq⟩ := frame_coefficient_approximation.approx hL hC X n z hz Q v
  exact ⟨q, fun y hy => by rw [zeta_function_structure.dual_basis_finsupp_eval]; exact hq y hy⟩

end bounded_height_framework.reduced_basis_valuation.lattice_reduction_core
