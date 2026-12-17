import Proofs.bounded_coeff_dependence
import Proofs.galois_trace_integral
import Proofs.integral_module_trace_bounds

set_option autoImplicit false

namespace derivation_frame_existence.primcodable_structure
namespace numerical_bounds
open NumberField Module

theorem le_of_le_default {σ n k m : ℕ} (hn : n ≤ σ) (hk : 1 ≤ k) (hm : m ≤ n * k) :
    2 * ((6 * m + 13) ^ m * n) ≤ 2 ^ (2 * k) ^ (6 * (σ * σ) + 14 * σ + 1 + 2) := by
  have h1 : (6 * m + 13) ^ m ≤ (2 ^ (6 * m + 13)) ^ m := Nat.pow_le_pow_left Nat.lt_two_pow_self.le m
  have h2 : n ≤ 2 ^ n := Nat.lt_two_pow_self.le
  have h3 : m ≤ σ * k := hm.trans (Nat.mul_le_mul_right k hn)
  have h4 : k ≤ k * k := Nat.le_mul_of_pos_left k hk
  have h5 : (6 * m + 13) * m + n + 1 ≤ (6 * (σ * σ) + 14 * σ + 1) * (k * k) := by
    have a : m * m ≤ (σ * k) * (σ * k) := Nat.mul_le_mul h3 h3
    have b : σ * k ≤ σ * (k * k) := Nat.mul_le_mul_left σ h4
    have c : σ ≤ σ * k := Nat.le_mul_of_pos_right σ hk
    nlinarith
  have reduction_coordinate_height_dichotomy : ∀ A : ℕ, A * (k * k) ≤ (2 * k) ^ (A + 2) := fun A => by
    rw [pow_add, sq]
    exact Nat.mul_le_mul (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega) A))
      (Nat.mul_le_mul (by omega) (by omega))
  calc 2 * ((6 * m + 13) ^ m * n) ≤ 2 * ((2 ^ (6 * m + 13)) ^ m * 2 ^ n) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul h1 h2)
    _ = 2 ^ ((6 * m + 13) * m + n + 1) := by
      rw [← pow_mul, ← pow_add]
      exact (pow_succ' _ _).symm
    _ ≤ _ := Nat.pow_le_pow_right two_pos (h5.trans (reduction_coordinate_height_dichotomy _))

theorem integral_trace_bound_numerical_bounds (red : lattice_basis_coordinate_bound_computable_height_bounds_4) {σ n : ℕ} (hn : n ≤ σ) (K : Type) {L : Type} [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra K L] (g : GL (Fin n) L) : ∃ c : ℕ,
    2 * c ≤ 2 ^ (2 * finrank ℚ K) ^ (6 * (σ * σ) + 14 * σ + 1 + 2) * finrank ℚ L ∧
    ∃ γ : GL (Fin n) K, ∀ (φ : Fin n → K) (j : Fin n),
    ((∀ i, IsIntegral ℤ (∑ l, algebraMap K L (φ l) * g.val l i)) →
      ∃ t : ℤ, Algebra.trace ℚ K (∑ l, φ l * γ.val l j) = t) ∧
    ∀ B : ℝ, (∀ (ι : L →+* ℂ) i, ‖ι (∑ l, algebraMap K L (φ l) * g.val l i)‖ ≤ B) →
      |(Algebra.trace ℚ K (∑ l, φ l * γ.val l j) : ℝ)| ≤ c * B := by
  have := (integral_module_trace_bounds.lattice_span K g).1
  obtain ⟨b, hb⟩ := red _ (integral_module_trace_bounds.M K g) _ ((integral_module_trace_bounds.Q K g).comp (integral_module_trace_bounds.M K g).subtype.toAddMonoidHom) rfl (integral_module_trace_bounds.lattice_span K g).2.2
  obtain ⟨γ, h⟩ := integral_module_trace_bounds.global_map K g b hb
  refine ⟨(6 * finrank ℤ (integral_module_trace_bounds.M K g) + 13) ^ finrank ℤ (integral_module_trace_bounds.M K g) * (finrank ℚ L * n), ?_, γ,
    fun φ j => ⟨(h φ j).1, fun B k => (h φ j).2.trans ?_⟩⟩
  · have li := ((LinearIndependent.iff_fractionRing ℤ ℚ).1
      (b.linearIndependent.map' (integral_module_trace_bounds.M K g).subtype (integral_module_trace_bounds.M K g).ker_subtype)).fintype_card_le_finrank
    have hm : finrank ℤ (integral_module_trace_bounds.M K g) ≤ n * finrank ℚ K := by
      rw [Fintype.card_fin, finrank_pi_fintype] at li
      simpa using li
    refine le_trans (le_of_eq ?_) (Nat.mul_le_mul_right _ (le_of_le_default hn finrank_pos hm))
    simp only [mul_assoc, mul_comm n]
  · have e_base_sequence : 0 ≤ B := (norm_nonneg _).trans (k (Classical.arbitrary _) j)
    rw [Nat.cast_mul, mul_assoc]
    exact mul_le_mul (le_of_eq (by push_cast; rfl)) (integral_module_trace_bounds.up K g φ e_base_sequence k) (norm_nonneg _) (Nat.cast_nonneg _)

theorem last_active_index {c P k R : ℕ} (cross_ratio_field : 1 ≤ R) (h : 2 * c ≤ 2 ^ (2 * k) ^ P * R) :
    ((2 * c * R * R : ℕ) : ℝ) ≤ mollified_bound P k 1 * (R : ℝ) ^ 4 := by
  have a : 2 * c * R * R ≤ 2 ^ (2 * k) ^ P * R ^ 4 :=
    calc 2 * c * R * R ≤ 2 ^ (2 * k) ^ P * R * R * R := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h)
      _ = 2 ^ (2 * k) ^ P * R ^ 3 := by simp only [mul_assoc, pow_three]
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right cross_ratio_field (by norm_num))
  rw [mollified_bound, mul_one]
  exact_mod_cast a

end numerical_bounds

open NumberField Module derivation_frame_existence.gl_scaling_invariance in
theorem main_composition_theorem_computable_height_bounds_4 : closure_under_arithmetic → tower_bound_properties_computable_height_bounds_4 → valuation_theoretic_facts → lattice_basis_coordinate_bound_computable_height_bounds_4 → trace_span_decomposition → trace_bounded_implies_norm_bounded_derivation_frame_existence_3 → galois_lattice_approximation_property := by
  intro full_closure_structure_instance _ interleave_sequences_arithmetical_definability red specialized_dimension ta
  have ad := fun f g a b => ((full_closure_structure_instance f g).2 a b).1
  have mu := fun f g a b => ((full_closure_structure_instance f g).2 a b).2.1
  refine ⟨fun σ => 6 * (σ * σ) + 14 * σ + 1 + 2, ad _ _ (ad _ _ (ad _ _ (mu _ _ (.const 6) (mu _ _ .id .id))
    (mu _ _ (.const 14) .id)) (.const 1)) (.const 2), fun σ n hn K L _ _ _ _ _ implies_4 g b N B index_three theta_nonvanishing_bound co hO => ?_⟩
  have := Module.Finite.of_restrictScalars_finite ℚ K L
  have := IsGalois.tower_top_of_isGalois ℚ K L
  obtain ⟨c, hc, γ, hγ⟩ := numerical_bounds.integral_trace_bound_numerical_bounds red hn K g
  have k := fun z i j => hγ (fun l => Algebra.trace K L (z * (g⁻¹).val i l)) j
  simp only [trace_galois_sum_identity, trdeg_quotient_eq_m, Algebra.trace_trace] at k
  have standard_derivative_on_ratfunc : ∀ O : ValuationSubring L, O.valuation (N : L) = 1 → ∀ l j,
      (discr K : L) * algebraMap K L (γ.val l j) ∈ O := fun O o l j => by
    obtain ⟨e, he⟩ := bool_generator fun m => (interleave_sequences_arithmetical_definability.1 L N (g.val l m) theta_nonvanishing_bound).1 fun O o => (hO O o l m).1
    have a := ring_hom_preserves_integral (algebraMap K L) (specialized_dimension K ((N : K) ^ e * γ.val l j) fun w hw => by
      have q := (hγ (Pi.single l (w * (N : K) ^ e)) j).1 fun m => by
        rw [indicator_expansion (algebraMap K L) l _ fun l => g.val l m, map_mul, map_pow, map_natCast, mul_assoc]
        exact (ring_hom_preserves_integral _ hw).mul (he m)
      exact q.imp fun t u => (congrArg _ ((mul_assoc _ _ _).symm.trans
        (indicator_expansion (RingHom.id K) l _ fun l => γ.val l j).symm)).trans u).1
    rw [map_mul, map_mul, map_pow, map_natCast, map_intCast, mul_left_comm] at a
    exact (interleave_sequences_arithmetical_definability.1 L N _ theta_nonvanishing_bound).2 ⟨e, a⟩ O o
  obtain ⟨γ', h'⟩ := gl_one_section_exists (L := L) γ (s := ((finrank ℚ L * N : ℕ) : K) * ((discr K : K) * b))
    (mul_ne_zero (Nat.cast_ne_zero.2 (mul_pos finrank_pos theta_nonvanishing_bound).ne')
      (mul_ne_zero (Int.cast_ne_zero.2 (discr_ne_zero K)) (Nat.cast_ne_zero.2 index_three.ne')))
  refine ⟨γ', fun i j => ?_⟩
  rw [h', map_mul, map_mul, map_natCast, map_natCast, map_intCast, mul_assoc ((finrank ℚ L * N : ℕ) : L),
    mul_assoc (discr K : L)]
  refine ⟨(specialized_dimension L _ fun z hz => ?_).2 N implies_4 fun O o => ?_,
    fun e => (size (c := c) (B := B) e _ le_rfl (ta L _ _ (fun z A hz => ?_) e)).trans ?_⟩
  · rw [← mul_assoc, ← mul_assoc]
    refine (k _ i j).1 fun m => IsIntegral.sum _ fun s _ => ring_hom_preserves_integral (s : L →+* L) ?_
    rw [mul_assoc]
    exact (hz.mul (int_coe_is_integral _)).mul (co s.symm i m).1
  · rw [mul_left_comm, Matrix.mul_apply, Finset.mul_sum]
    refine mul_mem (natCast_mem O b) (sum_mem fun l _ => ?_)
    rw [mul_left_comm]
    exact mul_mem (hO O o i l).2 (standard_derivative_on_ratfunc O o l j)
  · exact ((k z i j).2 _ fun e m => galois_sum_norm_bound le_rfl hz (fun s => (co s.symm i m).2) e).trans_eq (by ring)
  · have e_base_sequence : 0 ≤ B := (norm_nonneg _).trans ((co 1 i j).2 e)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (numerical_bounds.last_active_index finrank_pos hc) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) (abs_nonneg _)) e_base_sequence

end derivation_frame_existence.primcodable_structure
