import Proofs.eigenvalue_decomposition
import Proofs.valuation_ring_hom_props_3

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation.lattice_reduction_main

open Module Finset
open scoped NNReal Classical

theorem lift_preserves_flat_composition_condition_lattice_reduction_main : universal_sum_bound := by
  intro hA hB hM hP hS hc hpo left_kernel_of_one_minus_eps hL hK L Ω F _ _ _ _ _ _ t hb hg C h_det_norm_lower_bound r d₀ d a₀ a hs
  have left_mul_end := hA.mean L Ω t hb
  have lie_algebra_map_abbrev := hA.degree L Ω t hb F F F
  have hI := left_mul_end.integral_axioms_2
  obtain ⟨hν, hh, -, hle, -⟩ := hB L Ω F t hb hg C 2 le_rfl
  obtain ⟨h_witness_25, -, -⟩ := hM L Ω F t hb hg C
  obtain ⟨hka, hde, -, -⟩ := hP L Ω F t hb hg C
  obtain ⟨sc, int_matrix_to_complex_matrix⟩ := hc L Ω t hb C.N
  obtain ⟨frame_derivative_formula, -, ⟨f, hf, hft⟩, ⟨e, he⟩, hj⟩ := left_kernel_of_one_minus_eps L Ω F t hb hg C r d₀ d a₀ a hs
  obtain ⟨hi, hj0, -⟩ := hj e he
  have hl := hL L Ω F t hb hg C r d₀ d a₀ a hs h_det_norm_lower_bound e he
  obtain ⟨product_cardinality_term, mv, -, -⟩ := lie_algebra_map_abbrev.basis (C.ν 2) _ e (he ▸ hν) hi
  rw [he] at mv
  obtain ⟨sj, three_p_pow_j_pos⟩ := left_mul_end.product _ hj0
  have lin : ∀ (x y : ℝ) (φ ψ : ring_hom_data L t → ℝ), finite_dg_structure φ → finite_dg_structure ψ →
      finite_dg_structure (fun b => x * φ b + y * ψ b) ∧ step_mean (fun b => x * φ b + y * ψ b) = x * step_mean φ + y * step_mean ψ := by
    intro x y φ ψ h1 h2
    refine ⟨left_mul_end.map₂ (fun u v => x * u + y * v) φ ψ (by simp) h1 h2, ?_⟩
    rw [← hI.smul x φ h1, ← hI.smul y ψ h2]
    exact hI.add (x • φ) (y • ψ) (left_mul_end.map₂ (fun u _ => x * u) φ φ (by simp) h1 h1)
      (left_mul_end.map₂ (fun u _ => y * u) ψ ψ (by simp) h2 h2)
  obtain ⟨s1, m1⟩ := lin 1 (-1) _ _ product_cardinality_term sj
  obtain ⟨s2, double_poly_map⟩ := lin 1 (-1) _ _ s1 sc
  have e2 : (fun b => 1 * (1 * neg_log (atom_2 Ω (C.ν 2 b) e) + -1 * neg_log (b.1 (derivative_product C.X a₀ a e))) + -1 * defect_bound_expression C.N b) =
      negative_inner_sum C a₀ a e := by
    funext b
    simp only [negative_inner_sum]
    ring
  rw [e2] at s2 double_poly_map
  rw [m1, ← mv, three_p_pow_j_pos, int_matrix_to_complex_matrix] at double_poly_map
  have slope := hS L Ω F t hb hg C (le_trans (by norm_num) h_det_norm_lower_bound) frame_derivative_formula _ s2 fun b => (hl b).1
  have hk : C.scaled_la_minus_delta = 12 * ((volume_of_submodule (C.ν 2) (C.X.R 2 0) + C.ultrametric_delta_infimum) / 13) - C.ultrametric_delta_infimum := rfl
  have hd : step_mean (fun b : ring_hom_data L t => delta L C.X b.1) = C.ultrametric_delta_infimum := rfl
  obtain ⟨sd, half_dim_intersection⟩ := lie_algebra_map_abbrev.drop_eq _ _ _ hν hh
  obtain ⟨main_theorem_chain_2_main_implication_chains, implication_chain_7⟩ := lin (2000 * 10 ^ 12) (-4000) _ _ h_witness_25 s2
  have h3 := hI.mono left_mul_end.both sd main_theorem_chain_2_main_implication_chains fun b => ((hl b).2.1).trans (le_of_eq (by ring))
  obtain ⟨main_theorem_chain_3_main_implication_chains, galois_division_valuation⟩ := lin (10 ^ 12) (-1) _ _ h_witness_25 s2
  obtain ⟨hypotheses_implication_chain, transfer_integral_closure⟩ := lin 1 1 _ _ sc main_theorem_chain_3_main_implication_chains
  have h5 := hK L Ω F t hb (C.hat 2) _ f _ hh hft hypotheses_implication_chain fun b v frame_derivative_formula => by
    rw [hf v frame_derivative_formula]
    refine ((hl b).2.2 v frame_derivative_formula).trans (mul_le_mul (le_of_eq ?_) (by exact_mod_cast (hle b v frame_derivative_formula).1) (by positivity)
      (by positivity))
    congr 1
    ring
  have hW : Submodule.span Ω {q | q ∈ C.X.R 2 0 ∧ frame_deriv_sum C.X a₀ q = 0} = C.X.R 2 0 ⊓ LinearMap.ker f := by
    rw [← Submodule.span_eq (C.X.R 2 0 ⊓ LinearMap.ker f)]
    congr 1
    ext q
    exact and_congr_right fun hq => by simp [hf q hq]
  rw [implication_chain_7, hd, ← half_dim_intersection] at h3
  rw [transfer_integral_closure, galois_division_valuation, int_matrix_to_complex_matrix, hd] at h5
  rw [hW]
  refine ⟨by linarith, by linarith, by linarith, fun b i q hq h0 => ?_⟩
  obtain ⟨-, ⟨w, hw, hwu⟩, -⟩ := left_mul_end.pair_AD_satisfies C.N b
  simpa [h0] using (hpo L Ω F t hb hg C r d₀ d a₀ a hs b w hw hwu q hq).2 i

end bounded_height_framework.reduced_basis_valuation.lattice_reduction_main
