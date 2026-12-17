import Proofs.empty_module_29
import Proofs.primitive_root_unity
import Proofs.quadratic_fourier_lattice
import Proofs.twisted_pair_action
import Proofs.standard_etale_chart
import Proofs.theta_lattice_closure
import Proofs.exponential_retraction_derivative
import Proofs.integer_matrix_linear_bound
import Proofs.analytic_image_density
import Proofs.monotone_domination
import Proofs.homogeneous_poly_vanishing_2

set_option linter.unusedSectionVars false
open Module Matrix ring_automorphism_lifting.K vanishing_ideal_cone_geometry galois_stabilizer_arithmetic
noncomputable section
namespace lattice_reindexing_linear_maps.K.dual_basis_structure_galois_valuation_descent

variable {g r : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

theorem algebraic_independence_preserved_under_embedding_analytic_bounds_quadratic_forms {k : Type} [Field k] (e : k →+* ℂ) {ζ : k} {D : ℕ} {y : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) r → k} (h : bezout_coprime_data ζ D ⊤ y) :
    bezout_coprime_data (e ζ) D ⊤ fun b => e (y b) := by
  intro l hl x hx
  let _ := e.toAlgebra
  let B := Basis.ofVectorSpace k ℂ
  have R : ∀ (m : Fin l → extended_index_type_sieve_bilinear_intersection_axioms (Fin g) r) M, row m (e ζ) M = e (row m ζ M) := fun m M => by
    simp only [row, map_sum, map_zpow₀]
  have L : ∀ (a : (Fin l → extended_index_type_sieve_bilinear_intersection_axioms (Fin g) r) → k) i,
      B.repr (∑ m, x m * e (a m)) i = ∑ m, B.repr (x m) i * a m := fun a i => by
    rw [map_sum, Finsupp.finsetSum_apply]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [mul_comm, show e (a m) * x m = a m • x m from (Algebra.smul_def _ _).symm, map_smul,
      Finsupp.smul_apply, smul_eq_mul, mul_comm]
  simp only [← map_prod]
  refine B.repr.injective (Finsupp.ext fun i => ?_)
  rw [L, map_zero]
  refine h l hl _ fun M k => ?_
  have := hx M k
  simp only [R] at this
  rw [← L, this, map_zero, Finsupp.zero_apply]

open MvPolynomial in
theorem vanishing_on_grid_implies_vanishing (z : r ≠ 0) {D : ℕ} {y : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) r → ℂ} (h : bezout_coprime_data (ex (1 / r ^ 2)) D ⊤ y)
    {Q : MvPolynomial (extended_index_type_sieve_bilinear_intersection_axioms (Fin g) r) ℂ} (d : Q.totalDegree ≤ D) (q : ∀ v ∈ theta_lattice_set g r, eval v Q = 0) :
    eval y Q = 0 := by
  rw [← sum_homogeneousComponent Q, map_sum]
  refine Finset.sum_eq_zero fun l hl => ?_
  obtain ⟨x, hx⟩ := (divisibility_constraints_full.H.homogeneous_poly_eval_char id (fun v => eval v (homogeneousComponent l Q)) l).1
    ⟨_, homogeneousComponent_isHomogeneous l Q, fun _ => rfl⟩
  refine (hx y).trans (h l ((Nat.lt_succ_iff.1 (Finset.mem_range.1 hl)).trans d) x fun M _ =>
    (row_at_label z x).1 (fun Ω s => (hx (fin_function_fin_equiv_combinatorics r Ω)).symm.trans (transcendence_period_bounds.transcendence_valuation_approximation.homogeneous_component_vanishing_on_scaled_eval (fun c => ?_) l)) M)
  refine congrFun (Continuous.ext_on (dense_compl_singleton (0 : ℂ)) (f := fun c : ℂ => eval (c • fin_function_fin_equiv_combinatorics r Ω) Q)
    (g := fun _ => 0) ((continuous_eval Q).comp (by fun_prop)) continuous_const fun c k => ?_) c
  exact q _ ⟨Ω, c, s, k, rfl⟩

open MvPolynomial in
theorem membership_in_grid_via_polynomial_relations (d : 8 ∣ r) (z : r ≠ 0) {D : ℕ} (D₁ : 1 ≤ D)
    (rel : ∀ L : Fin (finrank ℂ (monomial_product_eval_multilinear_expansion_and_weighted_bounds g) + 1) → extended_index_type_sieve_bilinear_intersection_axioms (Fin g) r → ℂ, ∃ Q : MvPolynomial _ ℂ, Q ≠ 0 ∧
      Q.totalDegree ≤ D ∧ ∀ v ∈ theta_lattice_set g r, eval (fun j => L j ⬝ᵥ v) Q = 0) {y : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) r → ℂ}
    (p : bounded_matrix_structure (y · ≠ 0)) (h : bezout_coprime_data (ex (1 / r ^ 2)) D ⊤ y) : y ∈ theta_lattice_set g r := by
  obtain ⟨o, c, u₀, s₀⟩ := positive_def_set_open_connected_nonempty (g := g)
  have im := fun u (s : u ∈ {u : monomial_product_eval_multilinear_expansion_and_weighted_bounds g | symmetric_positive_definite_imaginary (sum_is_type_fn u)}) => frechet_derivative_injective_when_four_divides ((by norm_num : 4 ∣ 8).trans d) z s
  have mem : ∀ u ∈ {u : monomial_product_eval_multilinear_expansion_and_weighted_bounds g | symmetric_positive_definite_imaginary (sum_is_type_fn u)}, count_ones r u ∈ theta_lattice_set g r := fun u s => cayley_image_equals_target_set ▸ ⟨u, s, rfl⟩
  obtain ⟨I, morphism_lift_with_section, hI⟩ := transcendence_period_bounds.transcendence_valuation_approximation.kernel_is_prime_analytic_family o c ⟨u₀, s₀⟩ (cayley_map_analytic_on_positive_def (r := r))
  obtain ⟨w, hw⟩ := transcendence_period_bounds.transcendence_valuation_approximation.injective_analytic_map_transcendence (cayley_map_analytic_on_positive_def u₀ s₀) (im u₀ s₀)
  have a := transcendence_period_bounds.transcendence_valuation_approximation.step_indicator_diff_orthogonal_pair_lattice_steps morphism_lift_with_section D₁ (X ∘ w) (fun Q q => hw Q (Filter.mem_of_superset (o.mem_nhds s₀) fun u s =>
    (hI _).1 (by rwa [rename_eq_aeval]) u s)) (fun L => by
      obtain ⟨Q, q₀, q₁, q⟩ := rel L
      refine ⟨Q, q₀, q₁, (hI _).2 fun u s => ?_⟩
      rw [eval_aeval_commute_complex_exponential_fundamentals]
      simpa [dotProduct] using q _ (mem u s)) (x := y) fun Q q k => vanishing_on_grid_implies_vanishing z h k (by
        rw [← cayley_image_equals_target_set]
        rintro _ ⟨u, s, rfl⟩
        exact (hI _).1 q u s)
  choose b b₁ b₂ using nonzero_discriminant_condition ((by norm_num : 2 ∣ 8).trans d) z s₀
  refine implies_alg_closed d z ?_ p
  rw [← cayley_image_equals_target_set]
  refine cone_zero_set_characterization o c cayley_map_analytic_on_positive_def im (fun t => ?_) (x := ∏ i, X (b i)) ⟨u₀, s₀, ?_⟩ (fun v k e => ?_)
    fun P k => a P ((hI P).2 k)
  · obtain ⟨Q, q₀, -, q⟩ := rel fun j => Pi.single (t j) 1
    refine ⟨Q, q₀, fun u s => ?_⟩
    rw [eval_rename]
    simpa [Function.comp_def] using q _ (mem u s)
  · simpa [Finset.prod_eq_zero_iff, count_ones] using b₂
  · rw [cayley_image_equals_target_set] at k ⊢
    refine implies_alg_closed d z k fun i => ⟨b i, b₁ i, ?_⟩
    revert i
    simpa [Finset.prod_eq_zero_iff] using e

theorem nonvanishing_of_matrix_transformed_vector {g r : ℕ} (d : 8 ∣ r) (z : r ≠ 0) {Ω : Matrix (Fin g) (Fin g) ℂ} (s : symmetric_positive_definite_imaginary Ω) :
    bounded_matrix_structure fun b : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) r => relation_data_fast_growing_bounds_algebraic Ω (replace_form (project_to_tail b)) ≠ 0 := nonzero_discriminant_condition ((by norm_num : 2 ∣ 8).trans d) z s

open divisibility_constraints_full.H in
theorem computable_degree_bound_for_algebraic_independence : ∃ D : ℕ → ℕ, Computable D ∧ ∀ (g r : ℕ) (k : Type) [Field k] (e : k →+* ℂ) (ζ : k),
    e ζ = ex (1 / r ^ 2) → 8 ∣ r → r ≠ 0 → ∀ y : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) r → k, bounded_matrix_structure (y · ≠ 0) →
      bezout_coprime_data ζ (D (g + r)) ⊤ y → dynamical_system_structure e y := by
  obtain ⟨A, combined_param, hA⟩ := n_lt_T_bound
  obtain ⟨B, tower_height_base, hB⟩ := computable_function_dominated_by_monotone combined_param
  have q := identity_is_computable_monotone.mul identity_is_computable_monotone
  refine ⟨_, ((q.add (constant_is_computable_monotone 2)).mul (((tower_height_base.lift_mv_poly.mul (q.add (constant_is_computable_monotone 3))).pow (q.add (constant_is_computable_monotone 1))).add
    (constant_is_computable_monotone 1))).1, fun g r k _ e ζ derivative_bound_2 d z y p h => ?_⟩
  obtain ⟨Ω, c, s, c₀, t⟩ := membership_in_grid_via_polynomial_relations d z (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) (fun L => by
    obtain ⟨Q, q₀, q₁, q⟩ := transcendence_period_bounds.transcendence_valuation_approximation.existence_nonzero_polynomial_vanishing_on_linear_independent_set (fun u : theta_lattice_set g r => u.1) (hA g r ((by norm_num : 2 ∣ 8).trans d) z) L
    refine ⟨Q, q₀, q₁.trans ?_, fun v k => q ⟨v, k⟩⟩
    have : finrank ℂ (monomial_product_eval_multilinear_expansion_and_weighted_bounds g) ≤ (g + r) * (g + r) + 1 := by
      have := Fintype.card_le_of_surjective _ (Sym2.mk_surjective (α := Fin g))
      simp only [finrank_prod, finrank_self, finrank_pi, Fintype.card_prod, Fintype.card_fin] at this ⊢
      nlinarith
    have b := hB _ _ (le_refl (g + r))
    refine Nat.mul_le_mul (by omega) (Nat.succ_le_succ ((Nat.pow_le_pow_left (Nat.le_succ_of_le
      (Nat.mul_le_mul b (by omega))) _).trans (Nat.pow_le_pow_right (Nat.succ_pos _) this))))
    (fun b => (p b).imp fun b' k => ⟨k.1, (map_ne_zero e).2 k.2⟩) (derivative_bound_2 ▸ algebraic_independence_preserved_under_embedding_analytic_bounds_quadratic_forms e h)
  refine ⟨c⁻¹, Ω, inv_ne_zero c₀, s, fun b => ?_⟩
  rw [congrFun t b, Pi.smul_apply, smul_eq_mul, inv_mul_cancel_left₀ c₀, fin_function_fin_equiv_combinatorics]

end lattice_reindexing_linear_maps.K.dual_basis_structure_galois_valuation_descent

end
