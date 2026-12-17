module
public import Proofs.diophantine_approximation_stability
public import Proofs.approximant_distance_bound

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.density_estimate_extension
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field spectral_character_approximation.lattice_approximation_and_height_bounds

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

structure extension_data_structure (E : main_structure_spectral_character_approximation L) (m r : ℕ) (F : ℕ → main_structure_spectral_character_approximation.quotient_valid_sections L) (c : ℕ) where
  approximation_step_frobenius_approximation_convergence : ℕ → (L ≃ₐ[ℚ] L)
  G : field_data_structure_field_valuation_galois (E.w.basis_poly_term 1) E.w.supported_by_K_only
  C : sieve_data_structure_lattice_approximation_and_height_bounds E.g m G.n approximation_step_frobenius_approximation_convergence (((G.q₀ : ℕ) : ℝ) * (1 - 1 / E.sc.T))
  p_eq_q : (G.q₀ : ℕ) = E.P
  n_eq : G.n = r
  S_N_recurrence : G.N = 2
  pi_eq_iff_eventually_eq : ∀ k, G.π k = ((G.q₀ : ℕ) : 𝓞 L)
  M_eq : G.M 0 = E.top
  step_value_eq_word : ∀ i ≤ G.n, C.weighted_step_function i = E.mk_word (F i)
  field_holds_lipschitz_homomorphism_fiber_function : auxiliary_hypotheses_structure E.w G c (sieve_parameter_context.depth E.sc m) E.g E.p approximation_step_frobenius_approximation_convergence
  to_witness : ∀ i ≤ G.n, chain_and_tails_property E.w E.sc E.nat_matrix_to_real E.B m (C.weighted_step_function i)
  adm : ∀ k < G.n, is_admissible_packing E.w E.sc m (G.modulus_exponent_shifted k) ∧ is_admissible_packing E.w E.sc m (G.M k)
  g : Fin 2 → equiv_relabeling_as_monodromy_matrix
  mv : ∀ j : Fin 2, ∀ k < G.n,
    loc_action (g j) (G.X k) = E.w.elementary_row_map 1 (G.X k) fun o => G.weighted_sum_motive k * E.w.twisted_module_map 1 (G.sign_order_encard_bounds j.1) o
  Ê : product_finite_type → vec_mod_q E.w.D (E.P ^ r)
  H : Fin 2 → product_finite_type → vec_mod_q E.w.D (E.complement_power r)
  unit_interval_measure : uniform_random_variable fun ω => (Ê ω, H 0 ω, H 1 ω, fun k : {k : Fin G.n // 1 ≤ k.1} => G.X k.1 ω)
  agree : ∀ j : Fin 2, probability_x (fun ω =>
    E.w.twisted_module_map 1 (loc_action (g j) fun ω => basis_repr_to_zmod (E.w.basis_poly_term 1) (G.M 0) (G.lambda_at_least_100 0 ω)) ω ≠
      E.w.twisted_module_map 1 Ê ω + ((E.P ^ r : ℕ) : 𝓞 L) * E.w.twisted_module_map 1 (H j) ω) ≤ E.sc.τ / 4

end spectral_character_approximation.density_estimate_extension

end
