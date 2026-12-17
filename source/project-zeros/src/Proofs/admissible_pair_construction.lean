module

public import Proofs.mollifier_step_functions
public import Proofs.zmod_gauss_sum_equiv

@[expose] public section

noncomputable section
open scoped NNReal
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds

theorem construct_admissible_pair {q D Ω P : ℕ} [NeZero q] [NeZero D] (hP : 1 ≤ P) (sym_implies : 1 ≤ Ω) {X'' : product_finite_type → ZMod q}
    {Y₀ : product_finite_type → ZMod D} (hU : uniform_random_variable (shifted_pair X'' Y₀)) :
    let X : product_finite_type → ZMod q := fun ω => X'' ω - ((P * (Y₀ ω).val : ℕ) : ZMod q)
    let τ₀ : ℝ := 10 * ((P : ℝ) * D / q + (Ω : ℝ) / D + (P : ℝ) / Ω)
    ∃ (C : product_finite_type → ℕ) (Y' : product_finite_type → ZMod D), measurable_wrt C (shifted_pair X'' Y₀) ∧ Indep C X'' ∧ measurable_wrt Y' (shifted_pair X Y₀) ∧
      measurable_wrt Y₀ (shifted_pair X Y') ∧ uniform_random_variable (shifted_pair X Y') ∧
      ∃ (f : ZMod q × ℕ → ZMod P × ℕ × ZMod D) (g : ZMod P × ℕ × ZMod D → ZMod q × ℕ),
        probability_x (fun ω => f (X'' ω, C ω) ≠ (((X ω).val : ZMod P), (X ω).val / Ω, Y' ω)) ≤ τ₀ ∧
        probability_x (fun ω => g (((X ω).val : ZMod P), (X ω).val / Ω, Y' ω) ≠ (X'' ω, C ω)) ≤ τ₀ := by
  intro X τ₀
  have hPp : 0 < P := hP
  have h_omega_pos : 0 < Ω := sym_implies
  refine ⟨fun ω => zmod_encode_decode.div_nat_map P Ω (X'' ω) (Y₀ ω), fun ω => zmod_encode_decode.zmod_corrected_residual P Ω (X'' ω) (Y₀ ω),
    ?_, ?_, ?_, ?_, ?_, zmod_encode_decode.encode_triple_forward P Ω, zmod_encode_decode.decode_triple_to_pair P Ω, ?_, ?_⟩
  · intro ω ω' h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    show zmod_encode_decode.div_nat_map P Ω (X'' ω) (Y₀ ω) = zmod_encode_decode.div_nat_map P Ω (X'' ω') (Y₀ ω')
    rw [h1, h2]
  · have implies_euclidean_plane : uniform_random_variable (shifted_pair X'' fun ω => zmod_encode_decode.zmod_residual_component P Ω (X'' ω) (Y₀ ω)) :=
      hU.comp (equiv_is_valid (zmod_encode_decode.zmod_prod_equiv_second_shift P Ω))
    obtain ⟨-, -, hind⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 implies_euclidean_plane
    refine hind.symm.mono ?_ (independent_family_measure.indep_self X'')
    intro ω ω' h
    have h' : zmod_encode_decode.zmod_residual_component P Ω (X'' ω) (Y₀ ω) = zmod_encode_decode.zmod_residual_component P Ω (X'' ω') (Y₀ ω') := h
    show zmod_encode_decode.div_nat_map P Ω (X'' ω) (Y₀ ω) = zmod_encode_decode.div_nat_map P Ω (X'' ω') (Y₀ ω')
    unfold zmod_encode_decode.div_nat_map
    rw [h']
  · intro ω ω' h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    have h_coeff_eq_5 : zmod_encode_decode.zmod_adjust_by_b P (X'' ω) (Y₀ ω) = zmod_encode_decode.zmod_adjust_by_b P (X'' ω') (Y₀ ω') := h1
    show zmod_encode_decode.zmod_corrected_residual P Ω (X'' ω) (Y₀ ω) = zmod_encode_decode.zmod_corrected_residual P Ω (X'' ω') (Y₀ ω')
    unfold zmod_encode_decode.zmod_corrected_residual
    rw [h_coeff_eq_5, h2]
  · intro ω ω' h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    have h_coeff_eq_5 : zmod_encode_decode.zmod_adjust_by_b P (X'' ω) (Y₀ ω) = zmod_encode_decode.zmod_adjust_by_b P (X'' ω') (Y₀ ω') := h1
    have h2' : zmod_encode_decode.zmod_corrected_residual P Ω (X'' ω) (Y₀ ω) = zmod_encode_decode.zmod_corrected_residual P Ω (X'' ω') (Y₀ ω') := h2
    unfold zmod_encode_decode.zmod_corrected_residual at h2'
    rw [h_coeff_eq_5] at h2'
    exact add_right_cancel h2'
  · exact (hU.comp (equiv_is_valid (zmod_encode_decode.affine_equiv P))).comp (equiv_is_valid (zmod_encode_decode.zmod_prod_equiv_second_shift_inv P Ω))
  · refine le_trans (zmod_encode_decode.filter_measure_monotone_filter_measure_lattice ?_) (zmod_encode_decode.non_density_bound P Ω hP sym_implies hU)
    intro ω hω hg
    exact hω (zmod_encode_decode.encode_decode_roundtrip_zmod_encode_decode P Ω hPp h_omega_pos hg).1
  · refine le_trans (zmod_encode_decode.filter_measure_monotone_filter_measure_lattice ?_) (zmod_encode_decode.non_density_bound P Ω hP sym_implies hU)
    intro ω hω hg
    exact hω (zmod_encode_decode.encode_decode_roundtrip_zmod_encode_decode P Ω hPp h_omega_pos hg).2

end additive_combinatorics_sieve
