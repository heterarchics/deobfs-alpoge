import Proofs.bounded_integral_coefficients
import Proofs.galois_trace_integral
set_option autoImplicit false

namespace derivation_frame_existence
open NumberField Module derivation_frame_existence.gl_scaling_invariance

theorem partial_derivative_degree_bounds : valuation_theoretic_facts → derivations_existence_statement → trace_span_decomposition → trace_bounded_implies_norm_bounded_derivation_frame_existence_3 → dual_extension_main_theorem := by
  intro interleave_sequences_arithmetical_definability fourier_transform_sum_b_identity specialized_dimension ta n r
  obtain ⟨c, hc⟩ := fourier_transform_sum_b_identity n r
  refine ⟨2 * c * r * r, fun K L _ _ _ _ _ implies_4 g b N B hr index_three theta_nonvanishing_bound co hO => ?_⟩
  have := Module.Finite.of_restrictScalars_finite ℚ K L
  have := IsGalois.tower_top_of_isGalois ℚ K L
  obtain ⟨γ, hγ⟩ := hc K L g hr
  have k := fun z i j => hγ (fun l => Algebra.trace K L (z * (g⁻¹).val i l)) j
  simp only [trace_galois_sum_identity, trdeg_quotient_eq_m, Algebra.trace_trace] at k
  have standard_derivative_on_ratfunc : ∀ O : ValuationSubring L, O.valuation (N : L) = 1 → ∀ l j, (discr K : L) * algebraMap K L (γ.val l j) ∈ O := fun O o l j => by
    obtain ⟨e, he⟩ := bool_generator fun m => (interleave_sequences_arithmetical_definability.1 L N (g.val l m) theta_nonvanishing_bound).1 fun O o => (hO O o l m).1
    have a := ring_hom_preserves_integral (algebraMap K L) (specialized_dimension K ((N : K) ^ e * γ.val l j) fun w hw => by
      have q := (hγ (Pi.single l (w * (N : K) ^ e)) j).1 fun m => by
        rw [indicator_expansion (algebraMap K L) l _ fun l => g.val l m, map_mul, map_pow, map_natCast, mul_assoc]
        exact (ring_hom_preserves_integral _ hw).mul (he m)
      exact q.imp fun t u => (congrArg _ ((mul_assoc _ _ _).symm.trans (indicator_expansion (RingHom.id K) l _ fun l => γ.val l j).symm)).trans u).1
    rw [map_mul, map_mul, map_pow, map_natCast, map_intCast, mul_left_comm] at a
    exact (interleave_sequences_arithmetical_definability.1 L N _ theta_nonvanishing_bound).2 ⟨e, a⟩ O o
  obtain ⟨γ', h'⟩ := gl_one_section_exists (L := L) γ (s := ((finrank ℚ L * N : ℕ) : K) * ((discr K : K) * b)) (mul_ne_zero (Nat.cast_ne_zero.2 (mul_pos finrank_pos theta_nonvanishing_bound).ne')
    (mul_ne_zero (Int.cast_ne_zero.2 (discr_ne_zero K)) (Nat.cast_ne_zero.2 index_three.ne')))
  refine ⟨γ', fun i j => ?_⟩
  rw [h', map_mul, map_mul, map_natCast, map_natCast, map_intCast, mul_assoc ((finrank ℚ L * N : ℕ) : L), mul_assoc (discr K : L)]
  refine ⟨(specialized_dimension L _ fun z hz => ?_).2 N implies_4 fun O o => ?_, fun e => size e _ hr (ta L _ _ (fun z A hz => ?_) e)⟩
  · rw [← mul_assoc, ← mul_assoc]
    refine (k _ i j).1 fun m => IsIntegral.sum _ fun σ _ => ring_hom_preserves_integral (σ : L →+* L) ?_
    rw [mul_assoc]
    exact (hz.mul (int_coe_is_integral _)).mul (co σ.symm i m).1
  · rw [mul_left_comm, Matrix.mul_apply, Finset.mul_sum]
    refine mul_mem (natCast_mem O b) (sum_mem fun l _ => ?_)
    rw [mul_left_comm]
    exact mul_mem (hO O o i l).2 (standard_derivative_on_ratfunc O o l j)
  · exact ((k z i j).2 _ fun e m => galois_sum_norm_bound hr hz (fun σ => (co σ.symm i m).2) e).trans_eq (by ring)
end derivation_frame_existence
