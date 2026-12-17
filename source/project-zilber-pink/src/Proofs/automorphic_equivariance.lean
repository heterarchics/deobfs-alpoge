import Proofs.automorphic_bound_estimates
import Proofs.uniform_span_approximation
import Proofs.symplectic_growth_bounds
import Proofs.denominator_bound_matrix
import Proofs.scalar_mul_congruence

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.strong_group_action_data
open MvPolynomial Matrix W W.weighted_homogeneous_constructions smoothness_elimination_density.A matrix_determinant_diophantine_approximation.algebraic_dependence_evaluation
open almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices.P almost_complex_lattice_automorphic.L matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds Filter Topology
open matrix_entrywise_analytic_complex_structure_analytic_matrices (integer_cast_bound_at_level inner_product_of_Z_up image_density_property fiber_set_bounded_dependence_structure algebra_closure_property)
variable {D : data_bundle_almost_complex_lattice_automorphic} {Γ Γ' : Subgroup (gl_int D.n)} {γ : gl_int D.n} {y : vec_2 D.n ℝ} {k p n : ℕ} {f 𝒥 : vec_2 D.n ℝ → ℂ} {κ : Type}
  {z : vec_2 D.n ℝ → κ → ℂ}
theorem equivariant_function_characterization_filtered_ring_approximation : poly_degree_bound_structure D Γ 1 k f ↔ f ∈ D.tempered_analytic_functions ∧ ∀ γ ∈ Γ, ∀ y ∈ D.X, f (multiplicative_action_instance γ y) = D.twisted_determinant (integer_cast_bound_at_level D γ) y ^ k * f y := by
  exact J.equivariant_function_characterization_filtered_ring_approximation
theorem gamma_in_level3_implies_L_property (h : γ ∈ D.tag_of 3) : preserves_structure D.L D.y₀ γ := by
  exact (((field_property_instance D 3).1 γ).1 h).1
theorem level3_preserves_B_predicate (h : γ ∈ D.tag_of 3) (m : multiplicative_submultiplicative D k y) : multiplicative_submultiplicative D k (multiplicative_action_instance γ y) := by
  have e : integrality_conditions_main (map_int_to_rat γ) y = multiplicative_action_instance γ y := congrArg (· *ᵥ y) (Matrix.ext fun _ _ => Rat.cast_intCast _)
  have i : map_int_to_rat γ * map_int_to_rat γ⁻¹ = 1 := (gl_int_to_matrix_R_inv γ).1
  simpa only [one_pow, mul_one, e] using descent_approximation_framework.transfer_data_structure_weight_decomposition_proximity.scaled_by_alpha_centralizer_extension_3 (α := map_int_to_rat γ) ((field_property_instance D 3).2 γ (gamma_in_level3_implies_L_property h)) (descent_approximation_framework.transfer_data_structure_weight_decomposition_proximity.scaled_aeval_is_integer _)
    ((congrArg (denominators_bounded_by 1) (inv_eq_right_inv i)).mpr (descent_approximation_framework.transfer_data_structure_weight_decomposition_proximity.scaled_aeval_is_integer γ⁻¹.1)) m

theorem coeff_is_integral {ι : Type} {g h : ι → vec_2 D.n ℝ → ℂ} (hg : ∀ j, D.smooth_decay_condition (g j)) (hh : ∀ j, D.smooth_decay_condition (h j)) (n0 : ∀ y ∈ D.X, ∃ j, g j y ≠ 0)
    (e : ∀ i j, ∀ y ∈ D.X, h i y * g j y = h j y * g i y) : ∃ φ, D.smooth_decay_condition φ ∧ ∀ j, ∀ y ∈ D.X, h j y = φ y * g j y := by
  choose G g1 g2 using hg
  choose H h1 h2 using hh
  have : Nonempty ι := (n0 _ zero_mem_V).nonempty
  choose! j hj using show ∀ v ∈ D.co D.y₀ '' D.X, ∃ j, G j v ≠ 0 by
    rintro _ ⟨y, m, rfl⟩
    exact (n0 y m).imp fun j a => g2 j y m ▸ a
  have e2 : ∀ i, ∀ v ∈ D.co D.y₀ '' D.X, H i v = H (j v) v * (G (j v) v)⁻¹ * G i v := by
    rintro i _ ⟨y, m, rfl⟩
    rw [mul_right_comm, eq_mul_inv_iff_mul_eq₀ (hj _ ⟨y, m, rfl⟩), ← g2 _ y m, ← g2 _ y m, ← h2 _ y m, ← h2 _ y m, e _ _ y m]
  refine ⟨_, ⟨fun v => H (j v) v * (G (j v) v)⁻¹, fun v m => ?_, fun _ _ => rfl⟩, fun i y m => by
    rw [h2 i y m, g2 i y m]; exact e2 i _ ⟨y, m, rfl⟩⟩
  refine ((h1 (j v) v m).mul ((g1 (j v) v m).inv (hj v m))).congr_of_eventuallyEq ?_ rfl
  filter_upwards [(g1 (j v) v m).continuousWithinAt.tendsto.eventually_ne (hj v m), self_mem_nhdsWithin] with w a b
  exact (eq_mul_inv_iff_mul_eq₀ a).2 (e2 _ w b).symm

variable (D Γ p n 𝒥 z) in
structure automorphic_data_structure_automorphic_equivariance_bounds : Prop where
  n0 : 0 < n
  ring_int_embedding : ∀ y ∈ D.X, 𝒥 y ≠ 0
  z0 : ∀ y ∈ D.X, z y ≠ 0
  ir : D.irreducible_set_property D.X
  product_height : ∀ P : MvPolynomial κ ℂ, P.IsHomogeneous n → (fun y => 𝒥 y * eval (z y) P) ∈ D.tempered_analytic_functions
  law : ∀ γ ∈ Γ, ∀ y ∈ D.X, ∃ σ : ℂ, z (multiplicative_action_instance γ y) = σ • z y ∧ 𝒥 (multiplicative_action_instance γ y) * σ ^ n = D.twisted_determinant (integer_cast_bound_at_level D γ) y ^ p * 𝒥 y
section
variable (h : automorphic_data_structure_automorphic_equivariance_bounds D Γ p n 𝒥 z) {j : ℕ} {P : MvPolynomial κ ℂ}
include h
theorem automorphic_data_structure_automorphic_equivariance_bounds.main_result (hP : P.IsHomogeneous (n * j)) : poly_degree_bound_structure D Γ 1 (p * j) fun y => 𝒥 y ^ j * eval (z y) P := by
  refine equivariant_function_characterization_filtered_ring_approximation.2 ⟨?_, fun γ a y m => ?_⟩
  · replace hP : P ∈ homogeneousSubmodule κ ℂ n ^ j := by
      rwa [← homogeneousSubmodule_one_pow, ← pow_mul, homogeneousSubmodule_one_pow]
    induction j generalizing P with
    | zero =>
      obtain ⟨c, rfl⟩ := Submodule.mem_one.1 (pow_zero (homogeneousSubmodule κ ℂ n) ▸ hP)
      exact membership_preserved_on_X ((symplectic_family_condition D).algebraMap_mem c) fun y _ => by simp
    | succ j ih =>
      refine Submodule.mul_induction_on (C := fun P => (fun y => 𝒥 y ^ (j + 1) * eval (z y) P) ∈ D.tempered_analytic_functions)
        (pow_succ (homogeneousSubmodule κ ℂ n) j ▸ hP) (fun a ha b hb => ?_) fun a b ha hb => ?_
      · exact membership_preserved_on_X ((symplectic_family_condition D).mul_mem (ih ha) (h.product_height b hb)) fun y _ => by simp only [map_mul, Pi.mul_apply]; ring
      · exact membership_preserved_on_X ((symplectic_family_condition D).add_mem ha hb) fun y _ => by simp only [map_add, Pi.add_apply]; ring
  · obtain ⟨σ, e1, e2⟩ := h.law γ a y m
    rw [e1, homogeneous_eval_scalar_mul hP, pow_mul, pow_mul, ← mul_assoc, ← mul_pow, e2, mul_pow, mul_assoc]
theorem automorphic_data_structure_automorphic_equivariance_bounds.nat_poly_bound_growth_bound_predicates (hP : P.IsHomogeneous j) : poly_degree_bound_structure D Γ 1 (p * j) fun y => 𝒥 y ^ j * eval (z y) P ^ n := by
  have := h.main_result (P := P ^ n) (mul_comm j n ▸ hP.pow n)
  simpa only [_root_.map_pow] using this
theorem automorphic_data_structure_automorphic_equivariance_bounds.nz (m : y ∈ D.X) {c : ℂ} (e : 𝒥 y ^ j * c ^ n = 0) : c = 0 := by
  exact pow_eq_zero_iff h.n0.ne' |>.1 ((mul_eq_zero.1 e).resolve_left (pow_ne_zero _ (h.ring_int_embedding y m)))
theorem automorphic_data_structure_automorphic_equivariance_bounds.of_stab (hf : D.smooth_decay_condition f) (hP : P.IsHomogeneous j) (e : ∀ y ∈ D.X, eval (z y) P ≠ 0 → f y = 0) :
    (∀ y ∈ D.X, f y = 0) ∨ ∀ y ∈ D.X, eval (z y) P = 0 := by
  refine (h.ir _ _ hf (equivariant_function_characterization_filtered_ring_approximation.1 (h.nat_poly_bound_growth_bound_predicates hP)).1.1 fun y m => ?_).imp_right fun a y m => h.nz m (a y m)
  by_cases c : eval (z y) P = 0
  · rw [c, zero_pow h.n0.ne', mul_zero, mul_zero]
  · rw [e y m c, zero_mul]
theorem automorphic_data_structure_automorphic_equivariance_bounds.divisor_x_is_variable : irreducible_set_property D.X 1 z := by
  intro j j' P P' a b e
  refine (h.of_stab (equivariant_function_characterization_filtered_ring_approximation.1 (h.nat_poly_bound_growth_bound_predicates a)).1.1 b fun y m c => ?_).imp_left fun a y m => h.nz m (a y m)
  rw [(mul_eq_zero.1 ((map_mul _ _ _).symm.trans (e y m))).resolve_right c, zero_pow h.n0.ne', mul_zero]
theorem automorphic_data_structure_automorphic_equivariance_bounds.submatrix_2 {e Δ Q : ℕ} {B : ℝ} (inverse_determinant_scalar : ∀ j N (f : Fin N → vec_2 D.n ℝ → ℂ), (∀ i, poly_degree_bound_structure D Γ 1 (p * j) (f i)) →
      LinearIndependent ℂ (fun i (y : D.X) => f i y) → N ≤ Δ * (j + 1) ^ e) {S : Set _} (s1 : ∀ y ∈ S, y ∈ D.X ∧ nonvanishing_up_to_scalar B (z y))
    (s2 : ∀ j ≤ Q, ∀ f, poly_degree_bound_structure D Γ 1 (p * j) f → (∀ y ∈ S, f y = 0) → ∀ y ∈ D.X, f y = 0) : theta_function_properties_trace_identities_and_valuation_bounds D.X 1 z e Δ Q B := by
  refine ⟨h.divisor_x_is_variable, fun j N P a b => ?_, S, fun y m => (s1 y m).1, fun y m => by simpa using (s1 y m).2.2, fun j l P a b y m =>
    h.nz m (s2 j l _ (h.nat_poly_bound_growth_bound_predicates a) (fun y m => by rw [b y m, zero_pow h.n0.ne', mul_zero]) y m)⟩
  obtain ⟨i, hi⟩ := Function.ne_iff.1 (h.z0 _ zero_mem_V)
  have x := isHomogeneous_X_pow (R := ℂ) i (n * j - j)
  refine inverse_determinant_scalar j N _ (fun t => h.main_result (P := P t * X i ^ (n * j - j)) ?_) (Fintype.linearIndependent_iff.2 fun c hc => ?_)
  · simpa only [Nat.add_sub_cancel' (Nat.le_mul_of_pos_left j h.n0)] using IsHomogeneous.mul (a t) x
  refine Fintype.linearIndependent_iff.1 b c (funext fun y => ?_)
  rcases h.divisor_x_is_variable _ _ (∑ t, c t • P t) _ ((homogeneousSubmodule κ ℂ j).sum_mem fun t _ => Submodule.smul_mem _ _ (a t)) x
    fun y m => mul_left_cancel₀ (pow_ne_zero j (h.ring_int_embedding y m)) (by
      simpa [Finset.sum_mul, Finset.mul_sum, smul_eval, mul_assoc, mul_left_comm] using congrFun hc ⟨y, m⟩) with q | q
  · simpa [smul_eval] using q y y.2
  · exact absurd (by simpa using q _ zero_mem_V) (not_and_of_not_left _ hi)

theorem automorphic_data_structure_automorphic_equivariance_bounds.gen [Fintype κ] {e Δ Q m ρ δ : ℕ} {B β β' : ℝ} (submatrix_2 : theta_function_properties_trace_identities_and_valuation_bounds D.X 1 z e Δ Q B) (e_base_sequence : 0 ≤ B) (index_three : 0 ≤ β)
    (hQ : n * (k + δ) + n * δ ≤ Q) {𝒟 : Fin m → MvPolynomial κ ℂ} (d1 : ∀ j, vector_weight_support β δ (𝒟 j)) (d0 : ∀ y ∈ D.X, ∃ j, eval (z y) (𝒟 j) ≠ 0)
    (hρ : (m + 1) * (Δ * (n * (k + δ) + 1) ^ e) ≤ ρ) (bound_iterated : n * β ≤ β') (k_leq_R_bound : ρ + ρ * (2 + (n * β + Q * B) + ρ) ≤ β')
    (eigenvalue_bracket_orthogonality : ∀ f g φ, poly_degree_bound_structure D Γ 1 (p * k + p * δ) f → poly_degree_bound_structure D Γ 1 (p * δ) g → (∃ y ∈ D.X, g y ≠ 0) → D.smooth_decay_condition φ →
      (∀ y ∈ D.X, f y = φ y * g y) → poly_degree_bound_structure D Γ 1 (p * k) φ) :
    ∃ N ≤ ρ, ∃ ψ : vec_2 D.n ℝ → Fin N → ℂ, (∀ t, poly_degree_bound_structure D Γ 1 (p * k) (ψ · t)) ∧ (∀ f ∈ D.tempered_analytic_functions, ∀ i (Q : MvPolynomial κ ℂ),
      Q.IsHomogeneous i → (∃ y ∈ D.X, eval (z y) Q ≠ 0) → (∀ j, ∃ R : MvPolynomial κ ℂ, R.IsHomogeneous (δ + n * k) ∧ ∀ y ∈ D.X,
        eval (z y) Q ≠ 0 → f y / 𝒥 y ^ k * eval (z y) (𝒟 j) = eval (z y) R) → ∃ c, ∀ y ∈ D.X, f y = c ⬝ᵥ ψ y) ∧
      ∀ y ∈ D.X, ∀ b, nonvanishing_up_to_scalar b (z y) → nonvanishing_up_to_scalar (β' + n * (k + δ) * b) (Sum.elim (fun i => (𝒥 y * z y i ^ n) ^ k) (ψ y)) := by
  have e1 := fun j => (d1 j).pow n
  obtain ⟨N, n1, R, r1, r2, minimum_exponential_sum_implies_zero_derivative⟩ := schwarz_lemma_for_polynomials submatrix_2 e_base_sequence (by positivity) hQ e1 hρ
  have g_at_base : ∀ y ∈ D.X, ∃ j, 𝒥 y ^ δ * eval (z y) (𝒟 j ^ n) ≠ 0 := fun y m => (d0 y m).imp fun j a c =>
    a (h.nz m (by rwa [_root_.map_pow] at c))
  choose ψ p1 p2 using fun t => coeff_is_integral (fun j => (equivariant_function_characterization_filtered_ring_approximation.1 (h.main_result (e1 j).1)).1.1) (fun j => (equivariant_function_characterization_filtered_ring_approximation.1 (h.main_result (r1 t j).1)).1.1) g_at_base
    fun i j y m => by
      have := r2 t i j y m
      rw [map_sub, map_mul, map_mul] at this
      linear_combination 𝒥 y ^ (k + δ) * 𝒥 y ^ δ * this
  refine ⟨N, n1, fun y t => ψ t y, fun t => (g_at_base _ zero_mem_V).elim fun j a => eigenvalue_bracket_orthogonality _ _ _ (mul_add p k δ ▸ h.main_result (r1 t j).1) (h.main_result (e1 j).1)
    ⟨_, zero_mem_V, a⟩ (p1 t) (p2 t j), fun f theta_specialization i Q q_bracket_bound ⟨y₀, pm_identity, ev_negation_identity⟩ four_arg_typed_product => ?_, fun y m b ⟨z0, l, p_adic_prime_nonzero, l1⟩ => ?_⟩
  · choose R' t1 t2 using four_arg_typed_product
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.n0.ne'
    have sum_bounded_by_next_growth : ∀ j, (R' j * 𝒟 j ^ n).IsHomogeneous ((n + 1) * (k + δ)) := fun j => by
      convert (t1 j).mul ((d1 j).1.pow n) using 1
      rw [Nat.succ_eq_add_one]; ring
    have opaque_implication_3 : ∀ j, ∀ y ∈ D.X, f y * (𝒥 y ^ δ * eval (z y) (𝒟 j ^ (n + 1))) - 𝒥 y ^ (k + δ) * eval (z y) (R' j * 𝒟 j ^ n) = 0 := fun j =>
      (h.of_stab ((symplectic_family_condition D).sub_mem ((symplectic_family_condition D).mul_mem theta_specialization (equivariant_function_characterization_filtered_ring_approximation.1 (h.main_result (e1 j).1)).1) (equivariant_function_characterization_filtered_ring_approximation.1 (h.main_result (sum_bounded_by_next_growth j))).1).1 q_bracket_bound fun y m c => by
        have := pow_ne_zero k (h.ring_int_embedding y m)
        simp only [Pi.sub_apply, Pi.mul_apply, map_mul, _root_.map_pow, ← t2 j y m c, Nat.succ_eq_add_one]
        field_simp
        ring).resolve_right fun a => ev_negation_identity (a _ pm_identity)
    obtain ⟨c, hc⟩ := minimum_exponential_sum_implies_zero_derivative _ sum_bounded_by_next_growth fun i j y m => mul_left_cancel₀ (pow_ne_zero (k + δ) (h.ring_int_embedding y m)) (by
      rw [map_sub, map_mul _ _ (_ ^ n.succ), map_mul _ _ (_ ^ n.succ)]
      linear_combination eval (z y) (𝒟 i ^ (n + 1)) * opaque_implication_3 j y m - eval (z y) (𝒟 j ^ (n + 1)) * opaque_implication_3 i y m)
    refine ⟨c, fun y m => (g_at_base y m).elim fun j a => mul_right_cancel₀ a ((sub_eq_zero.1 (opaque_implication_3 j y m)).trans ?_)⟩
    rw [hc j y m, dotProduct, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun t _ => by rw [mul_left_comm, p2 t j y m, mul_assoc]
  · obtain ⟨j, a⟩ := g_at_base y m
    obtain ⟨i, hi⟩ := Function.ne_iff.1 z0
    have ring_int_embedding := h.ring_int_embedding y m
    refine ⟨fun c => pow_ne_zero k (mul_ne_zero ring_int_embedding (pow_ne_zero n hi)) (congrFun c (.inl i)),
      l ^ (n * (k + δ)) * (𝒥 y ^ δ * eval (z y) (𝒟 j ^ n)) / 𝒥 y ^ (k + δ), div_ne_zero (mul_ne_zero (pow_ne_zero _ p_adic_prime_nonzero) a)
      (pow_ne_zero _ ring_int_embedding), ?_⟩
    rintro (i | t)
    · refine matrix_determinant_and_nullspace.mono (B := n * β + (n * δ : ℕ) * b + (n * k : ℕ) * b) ?_ (by push_cast; linarith)
      convert matrix_determinant_and_nullspace.mul ((e1 j).2 b (l • z y) l1) (matrix_determinant_and_nullspace.pow (l1 i) (n * k)) using 1
      rw [homogeneous_eval_scalar_mul (e1 j).1, Sum.elim_inl]
      field_simp
      ring
    · refine matrix_determinant_and_nullspace.mono ?_ (show β' + (n * (k + δ) : ℕ) * b ≤ _ by push_cast; rfl)
      convert ((r1 t j).mono k_leq_R_bound).2 b (l • z y) l1 using 1
      rw [homogeneous_eval_scalar_mul (r1 t j).1, Sum.elim_inr, div_mul_eq_mul_div, mul_assoc, mul_comm _ (ψ t y), ← p2 t j y m]
      field_simp
end

theorem mat2_mul_apply (cn : image_density_property) (δ : gl_int D.n) (h : γ ∈ D.tag_of 3) (m : y ∈ D.X) :
    fiber_set_bounded_dependence_structure D δ k f (multiplicative_action_instance γ y) = D.twisted_determinant (integer_cast_bound_at_level D γ) y ^ k * fiber_set_bounded_dependence_structure D (δ * γ) k f y := by
  rw [fiber_set_bounded_dependence_structure, fiber_set_bounded_dependence_structure, int_matrix_mul_compat_complex, (vector_x cn (gamma_in_level3_implies_L_property h) m).2.1, matrix_entrywise_analytic_complex_structure_analytic_matrices.P.action_composition_group_action_height_bounds_2, mul_pow, mul_div_assoc', mul_comm (_ ^ k) (_ ^ k),
    mul_div_mul_left _ _ (pow_ne_zero k (vector_x cn (gamma_in_level3_implies_L_property h) m).1)]
theorem twist_trivial_for_group_element (cn : image_density_property) (L : Γ ≤ D.tag_of 3) (hf : poly_degree_bound_structure D Γ 1 k f) (h : γ ∈ Γ) (m : y ∈ D.X) : fiber_set_bounded_dependence_structure D γ k f y = f y := by
  rw [fiber_set_bounded_dependence_structure, (equivariant_function_characterization_filtered_ring_approximation.1 hf).2 γ h y m, mul_div_cancel_left₀ _ (pow_ne_zero k (vector_x cn (gamma_in_level3_implies_L_property (L h)) m).1)]
theorem trace (cn : image_density_property) (h_algebra_closure_prop : algebra_closure_property) (L : Γ ≤ D.tag_of 3) (L' : Γ' ≤ D.tag_of 3) [Fintype (Γ ⧸ Γ'.subgroupOf Γ)] (hf : poly_degree_bound_structure D Γ' 1 k f) :
    poly_degree_bound_structure D Γ 1 k fun y => ∑ q : Γ ⧸ Γ'.subgroupOf Γ, fiber_set_bounded_dependence_structure D (q.out⁻¹ : Γ) k f y := by
  refine equivariant_function_characterization_filtered_ring_approximation.2 ⟨sum_preserves_S _ fun q => ((h_algebra_closure_prop D).2.2 _ k f (gamma_in_level3_implies_L_property (L (q.out⁻¹).2))).1 (equivariant_function_characterization_filtered_ring_approximation.1 hf).1, fun γ a y m => ?_⟩
  rw [Finset.mul_sum]
  refine Fintype.sum_equiv (MulAction.toPerm (⟨γ, a⟩⁻¹ : Γ)) _ _ fun q => ?_
  obtain ⟨h, e⟩ := QuotientGroup.mk_out_eq_mul (Γ'.subgroupOf Γ) ((⟨γ, a⟩⁻¹ : Γ) • q.out)
  rw [MulAction.Quotient.mk_smul_out] at e
  rw [mat2_mul_apply cn _ (L a) m, MulAction.toPerm_apply, e, smul_eq_mul, _root_.mul_inv_rev, _root_.mul_inv_rev, inv_inv]
  congr 1
  have l := L (q.out⁻¹ * ⟨γ, a⟩).2
  have := (twist_trivial_for_group_element cn L' hf (h⁻¹).2 (group_action_preserves_subset (gamma_in_level3_implies_L_property l) m)).symm.trans (mat2_mul_apply cn _ l m)
  exact (div_eq_iff (pow_ne_zero k (vector_x cn (gamma_in_level3_implies_L_property l) m).1)).2 (this.trans (mul_comm _ _))

theorem and_of_null_sets {P Q : ℕ → Prop} (a : matrix_quadratic_form_bounds.chain_threshold_structure P) (b : matrix_quadratic_form_bounds.chain_threshold_structure Q) : matrix_quadratic_form_bounds.chain_threshold_structure fun M => P M ∧ Q M := by
  obtain ⟨⟨m, m0, a⟩, m', m1, b⟩ := And.intro a b
  exact ⟨_, Nat.mul_pos m0 m1, fun M M0 d => ⟨a M M0 (dvd_of_mul_right_dvd d), b M M0 (dvd_of_mul_left_dvd d)⟩⟩
theorem embedding_multiplication {g M N : ℕ} (n0 : 0 < N) : ∃ ι : matrix_quadratic_form_bounds.separating_model_data g M → matrix_quadratic_form_bounds.separating_model_data g (M * N), ∀ τ i, matrix_quadratic_form_bounds.rational_theta_series (M * N) τ (ι i) = matrix_quadratic_form_bounds.rational_theta_series M τ i := by
  refine ⟨fun i a => ⟨i a * N, Nat.mul_lt_mul_of_pos_right (i a).2 n0⟩, fun τ i => congrArg (matrix_quadratic_form_bounds.coefficient_true_branch τ) (funext fun a => ?_)⟩
  push_cast
  exact mul_div_mul_right _ _ (Nat.cast_ne_zero.2 n0.ne')
theorem monotone_in_bound_schwarz_lemma_monotonicity_3 {x : κ → ℂ} {β β' : ℝ} (h : nonvanishing_up_to_scalar β x) (l : β ≤ β') : nonvanishing_up_to_scalar β' x := by
  exact ⟨h.1, h.2.imp fun _ a => ⟨a.1, fun i => matrix_determinant_and_nullspace.mono (a.2 i) l⟩⟩
theorem tower_growth_chain (M p b n G c₁ wronskian_growth_bound cd cr cs matrix_entry_bound_conjTranspose : ℕ) : ∃ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₀ a : ℕ, ∀ W, 2 ≤ W →
    W * (W + 6 * (M * (3 * W)) ^ 2) ^ wronskian_growth_bound ≤ W ^ a₁ ∧ W ^ cd * W ^ a₁ * p ^ n ≤ W ^ a₂ ∧ (W ^ a₂ + 2) ^ cr ≤ W ^ a₃ ∧
    W ^ a₃ + (b * (W + W ^ a₃) + b * W ^ a₃) ≤ W ^ a₄ ∧ (W + W ^ a₁ + p * W ^ a₄) ^ cs ≤ W ^ a₅ ∧
    ((W + W ^ a₅) ^ c₁ + 3 * W + 2) ^ matrix_entry_bound_conjTranspose ≤ W ^ a₆ ∧ (M * (3 * W)) ^ G ≤ W ^ a₇ ∧
    W ^ a₇ * W ^ a₃ + (W ^ a₂ + W ^ a₇ + W ^ a₆ + 2) ^ cr ≤ W ^ a₈ ∧ (W ^ a₃ + 1) * (W ^ a₂ * (b * (W + W ^ a₃) + 1) ^ n) ≤ W ^ a₉ ∧
    b * W ^ a₈ + (W ^ a₉ + W ^ a₉ * (2 + (b * W ^ a₈ + W ^ a₄ * W ^ a₆) + W ^ a₉)) ≤ W ^ a₀ ∧
    W ^ a₉ + (W ^ a₁ + W ^ a₁ * (W ^ a₀ + b * (W + W ^ a₃) * (W ^ c₁ + 3 * W + 2) ^ matrix_entry_bound_conjTranspose + W * W ^ c₁)) ≤ W ^ a := by
  obtain ⟨a₁, p1⟩ : rho_structure fun W => W * (W + 6 * (M * (3 * W)) ^ 2) ^ wronskian_growth_bound := by
    repeat' with_reducible first | exact rho_structure.const _ | exact rho_structure.identity_is_polynomial_growth | apply rho_structure.add | apply rho_structure.mul | apply rho_structure.pow
  obtain ⟨a₂, p2⟩ : rho_structure fun W => W ^ cd * W ^ a₁ * p ^ n := by
    repeat' with_reducible first | exact rho_structure.const _ | exact rho_structure.identity_is_polynomial_growth | apply rho_structure.add | apply rho_structure.mul | apply rho_structure.pow
  obtain ⟨a₃, two_pow_le_ack_three⟩ : rho_structure fun W => (W ^ a₂ + 2) ^ cr := by
    repeat' with_reducible first | exact rho_structure.const _ | exact rho_structure.identity_is_polynomial_growth | apply rho_structure.add | apply rho_structure.mul | apply rho_structure.pow
  obtain ⟨a₄, pow_four_le_two_pow⟩ : rho_structure fun W => W ^ a₃ + (b * (W + W ^ a₃) + b * W ^ a₃) := by
    repeat' with_reducible first | exact rho_structure.const _ | exact rho_structure.identity_is_polynomial_growth | apply rho_structure.add | apply rho_structure.mul | apply rho_structure.pow
  obtain ⟨a₅, ad_H_is_diagonalizable⟩ : rho_structure fun W => (W + W ^ a₁ + p * W ^ a₄) ^ cs := by
    repeat' with_reducible first | exact rho_structure.const _ | exact rho_structure.identity_is_polynomial_growth | apply rho_structure.add | apply rho_structure.mul | apply rho_structure.pow
  obtain ⟨a₆, hecke_Hv_satisfies_condition⟩ : rho_structure fun W => ((W + W ^ a₅) ^ c₁ + 3 * W + 2) ^ matrix_entry_bound_conjTranspose := by
    repeat' with_reducible first | exact rho_structure.const _ | exact rho_structure.identity_is_polynomial_growth | apply rho_structure.add | apply rho_structure.mul | apply rho_structure.pow
  obtain ⟨a₇, prime_bound_3⟩ : rho_structure fun W => (M * (3 * W)) ^ G := by
    repeat' with_reducible first | exact rho_structure.const _ | exact rho_structure.identity_is_polynomial_growth | apply rho_structure.add | apply rho_structure.mul | apply rho_structure.pow
  obtain ⟨a₈, power_eight_le_two_pow⟩ : rho_structure fun W => W ^ a₇ * W ^ a₃ + (W ^ a₂ + W ^ a₇ + W ^ a₆ + 2) ^ cr := by
    repeat' with_reducible first | exact rho_structure.const _ | exact rho_structure.identity_is_polynomial_growth | apply rho_structure.add | apply rho_structure.mul | apply rho_structure.pow
  obtain ⟨a₉, lower_bound_9⟩ : rho_structure fun W => (W ^ a₃ + 1) * (W ^ a₂ * (b * (W + W ^ a₃) + 1) ^ n) := by
    repeat' with_reducible first | exact rho_structure.const _ | exact rho_structure.identity_is_polynomial_growth | apply rho_structure.add | apply rho_structure.mul | apply rho_structure.pow
  obtain ⟨a₀, p0⟩ : rho_structure fun W => b * W ^ a₈ + (W ^ a₉ + W ^ a₉ * (2 + (b * W ^ a₈ + W ^ a₄ * W ^ a₆) + W ^ a₉)) := by
    repeat' with_reducible first | exact rho_structure.const _ | exact rho_structure.identity_is_polynomial_growth | apply rho_structure.add | apply rho_structure.mul | apply rho_structure.pow
  obtain ⟨a, p⟩ : rho_structure fun W => W ^ a₉ + (W ^ a₁ + W ^ a₁ * (W ^ a₀ + b * (W + W ^ a₃) * (W ^ c₁ + 3 * W + 2) ^ matrix_entry_bound_conjTranspose + W * W ^ c₁)) := by
    repeat' with_reducible first | exact rho_structure.const _ | exact rho_structure.identity_is_polynomial_growth | apply rho_structure.add | apply rho_structure.mul | apply rho_structure.pow
  exact ⟨_, _, _, _, _, _, _, _, _, _, _, fun W h => ⟨p1 W h, p2 W h, two_pow_le_ack_three W h, pow_four_le_two_pow W h, ad_H_is_diagonalizable W h, hecke_Hv_satisfies_condition W h, prime_bound_3 W h, power_eight_le_two_pow W h, lower_bound_9 W h, p0 W h, p W h⟩⟩

theorem teichmuller_downward (cn : image_density_property) (h_algebra_closure_prop : algebra_closure_property) {Y N : ℕ} (L : Γ ≤ D.tag_of 3) (L' : filtration_pair D Γ' Y) {ψ : vec_2 D.n ℝ → Fin N → ℂ}
    (h1 : ∀ t, poly_degree_bound_structure D Γ' 1 (p * k) (ψ · t)) (h2 : ∀ f, poly_degree_bound_structure D Γ 1 (p * k) f → ∃ c, ∀ y ∈ D.X, f y = c ⬝ᵥ ψ y) :
    ∃ φ : vec_2 D.n ℝ → Fin N → ℂ, Span D D.X (poly_degree_bound_structure D Γ 1 (p * k)) φ ∧ ∀ y ∈ D.X, ∀ β β' : ℝ, 0 ≤ β + k * β' → z y ≠ 0 →
      (∀ γ ∈ Γ, z (multiplicative_action_instance γ y) ≠ 0 ∧ nonvanishing_up_to_scalar β (Sum.elim (fun i => z (multiplicative_action_instance γ y) i ^ k) (ψ (multiplicative_action_instance γ y))) ∧
        nonvanishing_up_to_scalar β' (Sum.elim (z (multiplicative_action_instance γ y)) (D.twisted_determinant (integer_cast_bound_at_level D γ) y ^ p • z y))) → nonvanishing_up_to_scalar (Y + Y * (β + k * β')) (Sum.elim (fun i => z y i ^ k) (φ y)) := by
  have _ : Fintype (Γ ⧸ Γ'.subgroupOf Γ) := Subgroup.fintypeOfIndexNeZero (mt (Subgroup.relIndex_eq_zero_of_le_right L) L'.2.1.ne')
  have c1 : (Fintype.card (Γ ⧸ Γ'.subgroupOf Γ) : ℝ) ≤ Y := Nat.cast_le.2 (Nat.card_eq_fintype_card.ge.trans
    ((Subgroup.relIndex_le_of_le_right L L'.2.1.ne').trans L'.2.2))
  refine ⟨fun y t => ∑ q : Γ ⧸ Γ'.subgroupOf Γ, fiber_set_bounded_dependence_structure D (q.out⁻¹ : Γ) (p * k) (ψ · t) y, ⟨fun t => trace cn h_algebra_closure_prop L L'.1 (h1 t),
    fun f hf => ?_⟩, fun y m β β' index_three z0 h => ?_⟩
  · obtain ⟨c, hc⟩ := h2 f hf
    refine ⟨(Fintype.card (Γ ⧸ Γ'.subgroupOf Γ) : ℂ)⁻¹ • c, fun y m => ?_⟩
    rw [smul_dotProduct, smul_eq_mul, eq_inv_mul_iff_mul_eq₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero), ← nsmul_eq_mul,
      ← Finset.card_univ, ← Finset.sum_const]
    simp only [dotProduct, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [← twist_trivial_for_group_element cn L hf (q.out⁻¹).2 m, fiber_set_bounded_dependence_structure, hc _ (group_action_preserves_subset (gamma_in_level3_implies_L_property (L (q.out⁻¹).2)) m), dotProduct, Finset.sum_div]
    exact Finset.sum_congr rfl fun t _ => mul_div_assoc _ _ _
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 z0
    have := sum_elim_bound_homogeneous_bound_inequalities (fun e => pow_ne_zero k hi (congrFun e i)) fun q : Γ ⧸ Γ'.subgroupOf Γ => power_scaling_bound z0 (h _ (q.out⁻¹).2).1
      (pow_ne_zero p (vector_x cn (gamma_in_level3_implies_L_property (L (q.out⁻¹).2)) m).1) k (h _ (q.out⁻¹).2).2.1 (h _ (q.out⁻¹).2).2.2
    refine monotone_in_bound_schwarz_lemma_monotonicity_3 ?_ (add_le_add c1 (mul_le_mul_of_nonneg_right c1 index_three))
    simpa only [Finset.sum_fn, fiber_set_bounded_dependence_structure, pow_mul] using this

theorem main_application_U (lv : matrix_quadratic_form_bounds.self_referential_minimal_divisor_alt) (a2 : matrix_quadratic_form_bounds.differential_order) (le_H_plus_one_times_pi : F.gram_matrix_determinant) (cn : image_density_property) (h_algebra_closure_prop : algebra_closure_property) (mu : matrix_determinant_diophantine_approximation.symmetric_nonempty_conjecture) (coefficient_true_branch : matrix_determinant_diophantine_approximation.quadratic_form_bound_under_symplectic_action_matrix_determinant_diophantine_approximation) (up : matrix_determinant_diophantine_approximation.group_action_theta_compatibility) (ball_norm_equivalence : matrix_determinant_diophantine_approximation.twist_bound_statement)
    (group_span_via_action : U.diophantine_approximation_property_main_reduction_assembly_2) (inverse_determinant_scalar : matrix_determinant_diophantine_approximation.rank_transfer_property) (eigenvalue_bracket_orthogonality : matrix_determinant_diophantine_approximation.divisibility_of_factors_in_function_ring_matrix_determinant_diophantine_approximation) (bounded_vanishing_extends : matrix_determinant_diophantine_approximation.vanishing_on_threshold_implies_zero) : U.uniform_span_bound := by
  intro g
  obtain ⟨M₀, m0, H⟩ := and_of_null_sets (and_of_null_sets (lv g) (mu g)) (and_of_null_sets (coefficient_true_branch g) (and_of_null_sets (ball_norm_equivalence g) (group_span_via_action g)))
  refine ⟨M₀, m0, fun M M0 dvd_map D₀ n q p b c₁ s₀ g₀ index_three p0 graded_alg_hom_iterated => ?_⟩
  obtain ⟨⟨-, -, mu⟩, ⟨matrix_entry_bound_conjTranspose, coefficient_true_branch⟩, ball_norm_equivalence, group_span_via_action⟩ := H M M0 dvd_map
  choose C_map_subtype_commutes h_char_coeff using homogeneous_polynomial_division_exists
  obtain ⟨cr, hr⟩ := (Set.finite_range fun e : Fin (n + 1) => C_map_subtype_commutes e).bddAbove
  obtain ⟨⟨wronskian_growth_bound, up⟩, ⟨cd, inverse_determinant_scalar⟩, cs, bounded_vanishing_extends⟩ := And.intro (up n g q) (And.intro (inverse_determinant_scalar D₀ s₀ n) (bounded_vanishing_extends n))
  obtain ⟨a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈, a₉, a₀, a, pb⟩ := tower_growth_chain M p (2 * b) n (Fintype.card (matrix_quadratic_form_bounds.fin_g_coproduct g)) c₁ wronskian_growth_bound cd cr cs matrix_entry_bound_conjTranspose
  refine ⟨a, fun D ι r τ B 𝒥 Γ d k s hn quarter_min matrix_map_subtype t L d_a_param sp fr => ?_⟩
  have d0 : 0 < 3 * d := by have := sp.1; omega
  obtain ⟨⟨⟨𝒯, lv⟩, -, mu'⟩, -⟩ := H (M * (3 * d)) (Nat.mul_pos M0 d0) (dvd_map.mul_right _)
  obtain ⟨group_span_via_action, so'⟩ := group_span_via_action D r τ B q p b 𝒥 Γ B d index_three p0 s matrix_map_subtype t graded_alg_hom_iterated L sp
  obtain ⟨Γ₁, L₁, u⟩ := up D 1 r τ B hn s quarter_min.2.2.2.2.1 matrix_map_subtype rfl (6 * (M * (3 * d)) ^ 2) (by positivity)
  obtain ⟨j, hj⟩ := embedding_multiplication (g := g) (M := M) d0
  obtain ⟨_, _, -, -, sg⟩ := matrix_map_subtype.exists_commute
  obtain ⟨C, C0, fiber_norm_scaling⟩ := t.p_adic_norm_formula
  have eq := t.eqv
  rw [J.X_in_W_level_set] at sg fiber_norm_scaling eq
  have h : automorphic_data_structure_automorphic_equivariance_bounds D (Γ ⊓ Γ₁) p (2 * b) 𝒥 fun y => matrix_quadratic_form_bounds.rational_theta_series (M * (3 * d)) (τ y) := ⟨by omega, fun y m e =>
      (mul_pos C0 (pow_pos (sg y m).1.2.det_pos b)).ne (by rw [← fiber_norm_scaling y m, e]; simp), fun y m => (group_span_via_action y m).elim fun _ a => a.2.2.1,
    (Set.sep_eq_self_iff_mem_true.2 fun _ _ => mem_real_span_top : D.shifted_set ⊤ D.y₀ = D.X) ▸
      (le_H_plus_one_times_pi D ⊤ _ ⟨zero_mem_V, fun _ _ _ _ => trivial, fun _ _ => mem_real_span_top⟩).2.2.2.2.2.2.2.1,
    (ball_norm_equivalence D r τ B q p b 𝒥 s matrix_map_subtype t).1 _ d0, fun γ a y m => by
      obtain ⟨δ, d1, d2⟩ := u γ a.2
      have cg : ∀ N c : ℕ, 6 * (M * (3 * d)) ^ 2 = N * c → matrix_quadratic_form_bounds.approx_mod_integer N δ.1 1 := fun N c e i j =>
        (Int.natCast_dvd_natCast.2 ⟨c, e⟩).trans (d1 i j)
      obtain ⟨σ, -, e⟩ := ((a2 _ _ _ lv).1 δ).1 (mu' δ (cg _ 3 (by ring))) _ (sg y m).1
      refine ⟨σ, by rw [d2 y m, e], ?_⟩
      rw [graded_alg_hom_iterated δ σ _ (sg y m).1 (mu δ (cg _ (27 * d ^ 2) (by ring))) (funext fun i => by
        rw [← hj, e, Pi.smul_apply, hj, Pi.smul_apply])]
      exact eq γ (L.1 a.1) δ (cg _ (2 * (M * (3 * d)) ^ 2) (by ring)) (by simp) d2 y m⟩
  have hz : ∀ T y, multiplicative_submultiplicative D T y → trace_sequence D τ M b 𝒥 y ≠ 0 ∧ nonvanishing_up_to_scalar ((((B + T + 2) ^ c₁ + 3 * d + 2) ^ matrix_entry_bound_conjTranspose : ℕ)) (matrix_quadratic_form_bounds.rational_theta_series (M * (3 * d)) (τ y)) :=
    fun T y x => by
    obtain ⟨n0, w, w_is_grade_zero, w_of_EE_identity⟩ := fr 1 (one_mem _) T y x
    rw [matrix_entrywise_analytic_complex_structure_analytic_matrices.P.gl_rep_one] at n0 w_of_EE_identity
    have n1 : trace_sequence D τ M b 𝒥 y ≠ 0 := fun z => n0 (by rw [z, smul_zero]; exact Sum.elim_zero_zero)
    obtain ⟨v, boolean_component_weight⟩ := IsAlgClosed.exists_pow_nat_eq (w * 𝒥 y) h.n0
    refine ⟨n1, ?_⟩
    have := (coefficient_true_branch _ (sg y x.1.1).1 _ (3 * d) (by positivity) d0 ⟨fun z => n1 (funext fun i => by simp [trace_sequence, z, index_three.ne']), v,
      fun z => mul_ne_zero w_is_grade_zero (h.ring_int_embedding y x.1.1) (by rw [← boolean_component_weight, z, zero_pow h.n0.ne']), fun i => root_bound (β := (B + T + 2) ^ c₁)
        (by rw [mul_pow, boolean_component_weight, mul_assoc]; exact w_of_EE_identity (.inl i)) h.n0 (by positivity)⟩).1
    exact_mod_cast this
  have poly_size_bound : ∀ y i, trace_sequence D τ M b 𝒥 y i = 𝒥 y * matrix_quadratic_form_bounds.rational_theta_series (M * (3 * d)) (τ y) (j i) ^ (2 * b) := fun y i => by rw [hj, trace_sequence]
  have obtain_pair : Fintype.card (matrix_quadratic_form_bounds.separating_model_data g (M * (3 * d))) = (M * (3 * d)) ^ Fintype.card (matrix_quadratic_form_bounds.fin_g_coproduct g) := by rw [Fintype.card_fun, Fintype.card_fin]
  unfold embedding_data_multivariate_system_framework at fr
  unfold analytic_set_structure
  rw [J.X_in_W_level_set]
  generalize trace_sequence D τ M b 𝒥 = θ at hz poly_size_bound fr ⊢
  obtain ⟨z, e⟩ : ∃ z : vec_2 D.n ℝ → _, ∀ y, matrix_quadratic_form_bounds.rational_theta_series (M * (3 * d)) (τ y) = z y := ⟨_, fun _ => rfl⟩
  simp only [e] at h hz poly_size_bound group_span_via_action so'
  obtain ⟨W, hW⟩ : ∃ W, W = B + k + 2 := ⟨_, rfl⟩
  obtain ⟨p1, p2, two_pow_le_ack_three, pow_four_le_two_pow, ad_H_is_diagonalizable, hecke_Hv_satisfies_condition, prime_bound_3, power_eight_le_two_pow, lower_bound_9, h_w_pos_2, p11⟩ := pb W (by omega)
  have en : derivation_as_end D ≤ n := ((Nat.div_le_self _ _).trans (rank_le_width _)).trans hn
  have hc : C_map_subtype_commutes (derivation_as_end D) ≤ cr := hr ⟨⟨_, Nat.lt_succ_of_le en⟩, rfl⟩
  have determinant_explicit_formula : d ≤ W := by omega
  have L₂ : filtration_pair D (Γ ⊓ Γ₁) (W ^ a₁) := ⟨inf_le_left.trans L.1, Nat.pos_of_ne_zero (Subgroup.relIndex_inf_ne_zero L.2.1.ne' L₁.2.1.ne'),
    Subgroup.relIndex_inf_le.trans (le_trans (Nat.mul_le_mul (L.2.2.trans (by omega)) (L₁.2.2.trans (Nat.pow_le_pow_left (by
      have : 6 * (M * (3 * d)) ^ 2 ≤ 6 * (M * (3 * W)) ^ 2 := by gcongr
      omega) _))) p1)⟩
  have submatrix_2 : ∀ Q ≤ W ^ a₄, theta_function_properties_trace_identities_and_valuation_bounds D.X 1 z (derivation_as_end D) (W ^ a₂) Q (W ^ a₆ : ℕ) := fun Q hQ => h.submatrix_2 (S := {y | multiplicative_submultiplicative D (W ^ a₅) y})
    (fun j N f f1 f2 => (inverse_determinant_scalar D ι B _ _ _ N f s hn quarter_min L₂ f1 f2).trans (le_trans (by
      rw [mul_assoc _ (p ^ n)]
      refine Nat.mul_le_mul (by gcongr; omega) ((Nat.pow_le_pow_left (show _ ≤ p * (j + 1) by rw [mul_add]; omega) _).trans ?_)
      rw [mul_pow]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right p0 en)) (Nat.mul_le_mul_right _ p2)))
    (fun y x => ⟨x.1.1, monotone_in_bound_schwarz_lemma_monotonicity_3 (hz _ y x).2 (Nat.cast_le.2 (le_trans (by
      have : B + W ^ a₅ + 2 ≤ W + W ^ a₅ := by omega
      gcongr) hecke_Hv_satisfies_condition))⟩)
    fun j l f f1 f2 => bounded_vanishing_extends D B hn s quarter_min.2.2.2.2.1 _ _ _ f L₂ f1 fun y x => f2 y (descent_approximation_framework.transfer_data_structure_weight_decomposition_proximity.approximation_level_monotone x (le_trans
      (Nat.pow_le_pow_left (by have := Nat.mul_le_mul_left p (l.trans hQ); omega) _) ad_H_is_diagonalizable))
  have ev_negation_identity := (Nat.pow_le_pow_right (by omega) hc).trans two_pow_le_ack_three
  obtain ⟨δ, m, 𝒟, e1, e2, g_inverse_lipschitz⟩ := h_char_coeff (derivation_as_end D) _ _ D.X z _ _ (Nat.cast_nonneg _) (submatrix_2 _ (by omega)) group_span_via_action
  have intermediate_field_witness : δ ≤ W ^ a₃ := by omega
  have mul_W_is_zero : k ≤ W := by omega
  have h_kappa_witness : Fintype.card (matrix_quadratic_form_bounds.separating_model_data g (M * (3 * d))) ≤ W ^ a₇ := obtain_pair ▸ le_trans (by gcongr) prime_bound_3
  obtain ⟨N, n1, ψ, r1, r2, minimum_exponential_sum_implies_zero_derivative⟩ := h.gen (k := k) (ρ := W ^ a₉) (β := (W ^ a₈ : ℕ)) (β' := (W ^ a₀ : ℕ)) (submatrix_2 _ le_rfl) (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) (le_trans (by gcongr) ((Nat.le_add_left _ _).trans pow_four_le_two_pow)) (fun j => (coeff_bound_implies_poly_bound_homogeneous_bound_inequalities (g_inverse_lipschitz j).1 (g_inverse_lipschitz j).2.1).mono (by
      have := le_trans (Nat.add_le_add (Nat.mul_le_mul h_kappa_witness intermediate_field_witness) ((Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.add_le_add_right
        (Nat.add_le_add_left h_kappa_witness _) _) _) _).trans (Nat.pow_le_pow_right (by omega) hc))) power_eight_le_two_pow
      exact_mod_cast this)) e2
    (le_trans (by gcongr <;> omega) lower_bound_9) (by exact_mod_cast (Nat.le_add_right _ _).trans h_w_pos_2)
    (by exact_mod_cast (Nat.le_add_left _ _).trans h_w_pos_2) fun f g φ => eigenvalue_bracket_orthogonality D _ _ _ _ f g φ s (J.tower_one_lower_bound g₀ quarter_min) L₂
  obtain ⟨φ, f1, f2⟩ := teichmuller_downward (z := θ) cn h_algebra_closure_prop L.1 L₂ r1 fun f hf => by
    obtain ⟨i_two_ge_one, i, P, Q, inv_gamma_mul_eq_one, iterate_three_eq_compose, iterate_four_eq_compose, choice_cubic_bound⟩ := so' k f hf
    exact r2 f (equivariant_function_characterization_filtered_ring_approximation.1 hf).1 i Q iterate_three_eq_compose iterate_four_eq_compose fun j => (g_inverse_lipschitz j).2.2 _ _ i P Q i_two_ge_one inv_gamma_mul_eq_one iterate_three_eq_compose iterate_four_eq_compose choice_cubic_bound
  refine ⟨N, hW ▸ n1.trans ((Nat.le_add_right _ _).trans p11), φ, f1, fun T y _ x => monotone_in_bound_schwarz_lemma_monotonicity_3 (f2 y x.1.1 _ _ (by positivity)
    (hz T y x).1 fun γ a => ⟨(hz T _ (level3_preserves_B_predicate (L.1 a) x)).1, ?_, fr γ a T y x⟩) (show ((W ^ a₁ : ℕ) + (W ^ a₁ : ℕ) * ((W ^ a₀ : ℕ) +
      (2 * b : ℕ) * (k + δ) * (((B + T + 2) ^ c₁ + 3 * d + 2) ^ matrix_entry_bound_conjTranspose : ℕ) + k * (B + T + 2) ^ c₁) : ℝ) ≤ _ from ?_)⟩
  · have x' := level3_preserves_B_predicate (L.1 a) x
    obtain ⟨-, w, w_is_grade_zero, w_of_EE_identity⟩ := minimum_exponential_sum_implies_zero_derivative _ x'.1.1 _ (hz T _ x').2
    obtain ⟨i, hi⟩ := Function.ne_iff.1 (hz T _ x').1
    refine ⟨fun e => pow_ne_zero k hi (congrFun e (.inl i)), w, w_is_grade_zero, ?_⟩
    rintro (i | i)
    exacts [by rw [Sum.elim_inl, poly_size_bound]; exact w_of_EE_identity (.inl (j i)), w_of_EE_identity (.inr i)]
  · have eval_subst_valuation : W ≤ B + T + k + 2 := by omega
    have gl_lift_valuation_cover : B + T + 2 ≤ B + T + k + 2 := by omega
    have fourier_series_properties := determinant_explicit_formula.trans eval_subst_valuation
    have zero_counting_strip := mul_W_is_zero.trans eval_subst_valuation
    have zero_counting_open_domain := intermediate_field_witness.trans (Nat.pow_le_pow_left eval_subst_valuation a₃)
    exact_mod_cast le_trans (by gcongr)     ((Nat.le_add_left _ _).trans (pb (B + T + k + 2) (by omega)).2.2.2.2.2.2.2.2.2.2)

end almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.strong_group_action_data
