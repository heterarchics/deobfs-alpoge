module

public import Proofs.automorphism_energy
public import Proofs.universe_compatibility
public import Proofs.gluon_element_construction
public import Proofs.independent_family_props
public import Proofs.event_probability_bounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.sieve_data_structure_spectral_character_approximation.independent_family_galois_universe
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem galois_orbit_disagreement_bound (w : main_construction_data_additive_combinatorics_sieve L) {P : Nat.Primes} (hP : P ∈ w.multiplicative_submultiplicative) (n : ℕ) {q q' : ℕ} [NeZero q]
    [NeZero q'] {κ : Type} [Fintype κ] [DecidableEq κ] (Y : product_finite_type → vec_mod_q w.D q') (X : κ → product_finite_type → vec_mod_q w.D q)
    (hU : uniform_random_variable (shifted_pair Y fun o k => X k o)) (k : κ) (τ : L ≃ₐ[ℚ] L) :
    probability_x (fun o => w.sieve_map_definition P n (τ • w.twisted_module_map 1 (X k) o) ≠
      w.sieve_map_definition P n (τ • lift_vec_to_O (w.basis_poly_term 1) (w.elementary_row_map 1 (X k) (fun o' => -w.twisted_module_map 1 Y o') o)) + w.sieve_map_definition P n (τ • w.twisted_module_map 1 Y o)) ≤
      (Fintype.card w.D : ℝ) * q' / q := by
  classical
  set A : product_finite_type → vec_mod_q w.D q := w.elementary_row_map 1 (X k) (fun o' => -w.twisted_module_map 1 Y o') with hA
  obtain ⟨hY, h_good_sequence, h_ae_linear⟩ := entropy_decomposition_determinant.probabilistic_independence_bounds.indep_pair_iff_probabilistic_independence_bounds_3.1 (universe_compatibility w Y X hU)
  have integral_sq_bound : uniform_random_variable A :=
    ((entropy_decomposition_determinant.probabilistic_independence_bounds.indep_pi_iff (E := fun k o => w.elementary_row_map 1 (X k) (fun o' => -w.twisted_module_map 1 Y o') o)).1 h_good_sequence).1 k
  have indep_pi_family_5 : Indep A Y :=
    (h_ae_linear.mono (entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure.indep_self Y) (fun o o' h => congrFun h k)).symm
  have h_at_a_eq_y : uniform_random_variable (shifted_pair A Y) := entropy_decomposition_determinant.probabilistic_independence_bounds.indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨integral_sq_bound, hY, indep_pi_family_5⟩
  have hw := additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.gluon_element_construction.off_diagonal_bound w h_at_a_eq_y 1
  have h_rk_apply : w.elementary_row_map 1 A (fun o => ((1 : ℤ) : 𝓞 L) * w.twisted_module_map 1 Y o) = X k := by
    funext o j
    show (X k o + basis_repr_to_zmod (w.basis_poly_term 1) q (-lift_vec_to_O (w.basis_poly_term 1) (Y o))) j +
      basis_repr_to_zmod (w.basis_poly_term 1) q (((1 : ℤ) : 𝓞 L) * lift_vec_to_O (w.basis_poly_term 1) (Y o)) j = X k o j
    simp only [basis_repr_to_zmod, Int.cast_one, one_mul, Pi.add_apply, map_neg, Finsupp.coe_neg, Pi.neg_apply,
      Int.cast_neg]
    ring
  calc probability_x _ ≤ probability_x (fun o => w.twisted_module_map 1 (w.elementary_row_map 1 A (fun o => ((1 : ℤ) : 𝓞 L) * w.twisted_module_map 1 Y o)) o ≠
        w.twisted_module_map 1 A o + ((1 : ℤ) : 𝓞 L) * w.twisted_module_map 1 Y o) := by
        refine entropy_decomposition_determinant.probabilistic_independence_bounds.modular_update_probability.entropy_monotone_in_event fun o kernel_nonzero_2 heq => kernel_nonzero_2 ?_
        rw [h_rk_apply] at heq
        simp only [Int.cast_one, one_mul] at heq
        rw [heq, smul_add, map_add]
    _ ≤ _ := by simpa using hw

end spectral_character_approximation.sieve_data_structure_spectral_character_approximation.independent_family_galois_universe
