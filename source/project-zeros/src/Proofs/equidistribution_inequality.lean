module

public import Proofs.fractional_ideal_sieve
public import Proofs.prime_constrained_approximation
public import Proofs.move_group_energy_bounds

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant normed_smul_metric_space entropy_decomposition_determinant.probabilistic_independence_bounds

variable (w : main_construction_data_additive_combinatorics_sieve)

theorem main_field_estimate (hI : isometry_on_units w.A) {Γ type_2 : Type} [Fintype Γ] [Fintype type_2] (Θ : Nat.Primes → Type)
    [∀ P, Fintype (Θ P)] [∀ P, Nonempty (Θ P)] (Ps : Finset Nat.Primes)
    (param_index_for_constant : (product_finite_type → Γ) → w.A.M.F) (h_diag_eq_pow : Eqv param_index_for_constant) (h_ring_int_ne_zero : ∀ X, uniform_random_variable X → (param_index_for_constant X).step_mean = 0)
    {R D ε' ζ δ : ℝ} (hR : 1 ≤ R) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hy₀ : ∀ X, uniform_random_variable X → ∃ y₀, IsRat w.d y₀ R D ∧ dist y₀ (param_index_for_constant X) ≤ ε') (hζ : ∀ X, uniform_random_variable X → norm_from_origin (param_index_for_constant X) ≤ ζ)
    (t : Nat.Primes → (product_finite_type → Γ × type_2) → w.A.M.F) (ht : ∀ P, eqv_and_measurable_structure (t P))
    (htp : ∀ P E, uniform_random_variable E → field_surj_onto w.A (t P E))
    (r : (P : Nat.Primes) → (product_finite_type → Θ P) → w.A.M.F) (hr : ∀ P, Eqv (r P))
    (hr0 : ∀ P G, uniform_random_variable G → (r P G).step_mean = 0) (γ ϱ : Nat.Primes → ℝ)
    (hγ : ∀ P ∈ Ps, ∀ (X : product_finite_type → Γ) (Rx : product_finite_type → type_2) (G : product_finite_type → Θ P), uniform_random_variable (shifted_pair (shifted_pair X Rx) G) →
      γ P ≤ (w.A.pl P).b (param_index_for_constant X) ((w.A.pl P).base_point (t P (shifted_pair X Rx) ⊞₂ r P G)))
    (h_kernel_cond : ∀ P ∈ Ps, ∀ (X : product_finite_type → Γ) (Rx : product_finite_type → type_2) (G : product_finite_type → Θ P), uniform_random_variable (shifted_pair (shifted_pair X Rx) G) →
      norm_from_origin (t P (shifted_pair X Rx) ⊞₂ r P G) ≤ ϱ P ∧ norm_from_origin (r P G) ≤ ϱ P)
    {N : ℕ} (hN : 1 ≤ N) (is_bounded_element_bounded_integer_matrix_constructions : Fin N → product_finite_type → Γ) (h_matrix_map : Fin N → product_finite_type → type_2)
    (hU : uniform_random_variable fun ω i => (is_bounded_element_bounded_integer_matrix_constructions i ω, h_matrix_map i ω))
    (I : Fin N → Finset pair_index_type_entropy_decomposition_determinant) (hIn : ∀ i, DependsOn (shifted_pair (is_bounded_element_bounded_integer_matrix_constructions i) (h_matrix_map i)) (I i : Set pair_index_type_entropy_decomposition_determinant))
    (hId : Pairwise fun i j => Disjoint (I i) (I j)) (ν : matroid_structure_entropy_decomposition_determinant_3.geometric_data w.A) (hν : ν.supp = Ps)
    (h_pos_pow : ∀ P ∈ Ps, ν.n P = (w.A.pl P).base_point (span_of_finset_pairwise Finset.univ fun i => t P (shifted_pair (is_bounded_element_bounded_integer_matrix_constructions i) (h_matrix_map i)))) :
    let S : ℝ := N * (R + 2)
    let error_term_def : ℝ := N * 2000 * S * Real.log (2 * S / δ)
    ∃ y : w.A.M.F, IsRat w.d y (2 * S) (N * D + error_term_def) ∧
      dist y (span_of_finset_pairwise Finset.univ fun i => param_index_for_constant (is_bounded_element_bounded_integer_matrix_constructions i)) ≤ √N * ε' + 4 * N * δ ∧
      w.d.corrected_integral_def ν y ≤ N * D - ∑ P ∈ Ps, Real.log P *
        (N * (γ P - ε' * ϱ P) - (√N * (ζ + ε') + 16 * N ^ 2 * δ) * ϱ P) + error_term_def := by
  obtain ⟨y, x, rho_pos_3, hy, hyb, hb, hx0, hxb, hxn, scale_step_eq⟩ := approximation_with_prime_constraints w hI Θ Ps param_index_for_constant h_diag_eq_pow h_ring_int_ne_zero hy₀ hζ t ht
    htp r hr hr0 γ ϱ hγ h_kernel_cond hN is_bounded_element_bounded_integer_matrix_constructions h_matrix_map hU I hIn hId ν h_pos_pow
  exact support_approximation_bound w hN Ps ν hν hR hδ hδ1 γ ϱ rho_pos_3 _ y hy hyb hb x hx0 hxb hxn scale_step_eq

end additive_combinatorics_sieve
