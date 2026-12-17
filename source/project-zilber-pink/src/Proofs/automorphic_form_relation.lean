import Proofs.scaled_factorization_equivariance
import Proofs.bounded_function_subalgebra
import Proofs.theta_series_fiber

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.pair_factorization_definitions.function_class_and_bijections
open almost_complex_lattice_automorphic almost_complex_lattice_automorphic.data_bundle_almost_complex_lattice_automorphic MvPolynomial
open matrix_entrywise_analytic_complex_structure_analytic_matrices (fiber_set_bounded_dependence_structure integer_cast_bound_at_level)
open matrix_entrywise_analytic_complex_structure_analytic_matrices.P (vector_x group_action_preserves_subset action_composition_group_action_height_bounds_2 int_matrix_mul_compat_complex zero_mem_V symplectic_family_condition sum_preserves_S)
open good_tuple_structure_polynomial_representation_and_determinant_solvers (hensel_structure)
variable {D : data_bundle_almost_complex_lattice_automorphic} {M N w : ℕ} {Γ : Subgroup (gl_int D.n)} {α β γ δ : gl_int D.n} {μ : Type} {u : vec_2 D.n ℝ → Fin N → μ → ℂ}
  {o q q' : Fin N}

theorem index_var {ι : Type} {e : ℕ} {P : MvPolynomial ι ℂ} {x : ι → ℂ} {a : ℂ} (h : ∀ s : ℂ, s ≠ 0 → eval (s • x) P = s ^ e * a) :
    eval x (homogeneousComponent e P) = a := by
  have q := congrArg (·.coeff e) (Polynomial.eq_of_infinite_eval_eq
    (∑ i ∈ Finset.range (P.totalDegree + 1), Polynomial.monomial i (eval x (homogeneousComponent i P))) (Polynomial.monomial e a)
    ((Set.finite_singleton 0).infinite_compl.mono fun s s0 => by
      rw [Set.mem_setOf, Polynomial.eval_monomial, mul_comm, ← h s s0, Polynomial.eval_finset_sum]
      refine (Finset.sum_congr rfl fun i _ => ?_).trans ((map_sum _ _ _).symm.trans (congrArg _ (sum_homogeneousComponent P)))
      rw [Polynomial.eval_monomial, theta_series_lie_algebra.hom_preserves_smul (homogeneousComponent_isHomogeneous i P), mul_comm]))
  simp only [Polynomial.finset_sum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq', if_true] at q
  split_ifs at q with m
  · exact q
  · rw [homogeneousComponent_eq_zero _ _ (by simpa using m), map_zero, q]

theorem aeval_sub_2 {κ ν ι : Type} (Ψ : MvPolynomial (κ ⊕ Option ν) ℂ) (f : κ → ι) (T : MvPolynomial ι ℂ) (t : ν → ℂ) (z : ι → ℂ) :
    eval z (aeval (Sum.elim (fun i => X (f i)) fun o => o.elim T fun a => C (t a)) Ψ) = ev Ψ (z ∘ f) (eval z T) t := by
  unfold ev
  induction Ψ using MvPolynomial.induction_on with
  | C c => simp
  | add p q u v => simp only [map_add, u, v]
  | mul_X p i u => simp only [map_mul, u]; rcases i with i | _ | i <;> simp

theorem transitivity_of (cn : matrix_entrywise_analytic_complex_structure_analytic_matrices.image_density_property) (a : preserves_structure D.L D.y₀ β) (h : projector_pair_structure D w u α o q) (h' : projector_pair_structure D w u β q q') : projector_pair_structure D w u (α * β) o q' := fun y m => by
  rw [action_composition_group_action_height_bounds_2, h _ (group_action_preserves_subset a m), h' y m, int_matrix_mul_compat_complex, (vector_x cn a m).2.1, smul_smul, mul_pow]

theorem opaque_relation_output_uniqueness (cn : matrix_entrywise_analytic_complex_structure_analytic_matrices.image_density_property) (a : preserves_structure D.L D.y₀ β) (i : Function.Injective (u D.y₀)) (h : projector_pair_structure D w u β o q) (h' : projector_pair_structure D w u β o q') :
    q = q' :=
  i (smul_right_injective _ (pow_ne_zero w (vector_x cn a zero_mem_V).1) ((h _ zero_mem_V).symm.trans (h' _ zero_mem_V)))

theorem automorphic_form_multiplicative_identity (cn : matrix_entrywise_analytic_complex_structure_analytic_matrices.image_density_property) {φ : vec_2 D.n ℝ → ℂ} (l : hensel_structure D Γ w φ) (d : δ ∈ Γ) (e : δ * β = α * γ) (a : preserves_structure D.L D.y₀ α)
    (b : preserves_structure D.L D.y₀ β) (c : preserves_structure D.L D.y₀ γ) {y : vec_2 D.n ℝ} (m : y ∈ D.X) :
    fiber_set_bounded_dependence_structure D α w φ (multiplicative_action_instance γ y) = D.twisted_determinant (integer_cast_bound_at_level D γ) y ^ w * fiber_set_bounded_dependence_structure D β w φ y := by
  have j := (vector_x cn b m).2.1 (integer_cast_bound_at_level D δ)
  have a0 := (vector_x cn a (group_action_preserves_subset c m)).1
  have index_three := (vector_x cn b m).1
  rw [← int_matrix_mul_compat_complex, e, int_matrix_mul_compat_complex, (vector_x cn c m).2.1] at j
  rw [fiber_set_bounded_dependence_structure, fiber_set_bounded_dependence_structure, ← action_composition_group_action_height_bounds_2, ← e, action_composition_group_action_height_bounds_2, l δ d _ (group_action_preserves_subset b m), eq_div_of_mul_eq index_three j.symm, div_pow, mul_pow]
  field_simp

theorem ratio_of_equal_relation_elements_in_group (cn : matrix_entrywise_analytic_complex_structure_analytic_matrices.image_density_property) (lv : F.theta_abelian_variety_heights) (matrix_map_subtype : transfer_structure_embedding_tower_proportionality D M w u Γ o) (a : α ∈ D.tag_of M) (b : β ∈ D.tag_of M) (h : projector_pair_structure D w u α o q)
    (h' : projector_pair_structure D w u β o q) : α * β⁻¹ ∈ Γ := by
  have d := mul_mem a (inv_mem b)
  have i := matrix_map_subtype.2.1 _ zero_mem_V
  have B := (((lv D M).1 _).1 b).1
  obtain ⟨e, he⟩ := matrix_map_subtype.1.2 _ d
  obtain ⟨f, hf⟩ := matrix_map_subtype.1.2 _ b
  have v := transitivity_of cn B (he o) (hf _)
  rw [inv_mul_cancel_right] at v
  have := he o
  rw [f.injective ((opaque_relation_output_uniqueness cn (((lv D M).1 _).1 a).1 i v h).trans (opaque_relation_output_uniqueness cn B i h' (hf o)))] at this
  exact (matrix_map_subtype.2.2.2.1 _ d).2 this

theorem analytic_solution_set [Fintype μ] (cn : matrix_entrywise_analytic_complex_structure_analytic_matrices.image_density_property) (h_algebra_closure_prop : matrix_entrywise_analytic_complex_structure_analytic_matrices.algebra_closure_property) (lv : F.theta_abelian_variety_heights) {k j i : ℕ} (matrix_map_subtype : transfer_structure_embedding_tower_proportionality D M (k * j) u Γ o) {χ φ : vec_2 D.n ℝ → ℂ}
    (c : D.symplectic_change_of_basis M (k * 1) χ) (m : φ ∈ D.tempered_analytic_functions) (l : hensel_structure D Γ (k * (j + 1) * i) φ) (t : μ → ℂ) : ∃ U : _ → Fin N → Fin 2 → ℂ,
      approx_condition_A D M (k * ((j + 1) * (i + 1))) U ∧ ∀ y ∈ D.X, U y o 1 = χ y ^ (j + 1) * φ y ∧
        ∀ q, U y q 0 = χ y ^ ((j + 1) * i + 1) * t ⬝ᵥ u y q := by
  have property_N : ∀ {γ}, γ ∈ D.tag_of M → preserves_structure D.L D.y₀ γ := fun h => (((lv D M).1 _).1 h).1
  choose ρ r1 r2 using matrix_map_subtype.2.2.2.2
  refine ⟨fun y q => ![χ y ^ ((j + 1) * i + 1) * t ⬝ᵥ u y q, χ y ^ (j + 1) * fiber_set_bounded_dependence_structure D (ρ q) (k * (j + 1) * i) φ y],
    ⟨fun q => Fin.forall_fin_two.2 ⟨(symplectic_family_condition D).mul_mem ((symplectic_family_condition D).pow_mem c.1 _) (sum_preserves_S _ fun a => (symplectic_family_condition D).smul_mem (matrix_map_subtype.1.1 q a) (t a)),
      (symplectic_family_condition D).mul_mem ((symplectic_family_condition D).pow_mem c.1 _) (((h_algebra_closure_prop D).2.2 _ _ _ (property_N (r1 q))).1 m)⟩, fun γ g => ?_⟩, fun y hy => ⟨?_, fun _ => rfl⟩⟩
  · obtain ⟨e, he⟩ := matrix_map_subtype.1.2 γ g
    refine ⟨e, fun q y hy => ?_⟩
    have c2 : χ (multiplicative_action_instance γ y) = D.twisted_determinant (integer_cast_bound_at_level D γ) y ^ (k * 1) * χ y := c.2 γ g y hy
    simp only [c2, he q y hy, automorphic_form_multiplicative_identity cn l (ratio_of_equal_relation_elements_in_group cn lv matrix_map_subtype (mul_mem (r1 q) g) (r1 _) (transitivity_of cn (property_N g) (r2 q) (he q)) (r2 _))
      (inv_mul_cancel_right _ _) (property_N (r1 q)) (property_N (r1 _)) (property_N g) hy, dotProduct_smul, Matrix.smul_cons, Matrix.smul_empty, smul_eq_mul]
    congr 1
    · ring
    · congr 1; ring
  · show _ * fiber_set_bounded_dependence_structure D _ _ _ _ = _
    rw [fiber_set_bounded_dependence_structure, l _ ((matrix_map_subtype.2.2.2.1 _ (r1 o)).2 (r2 o)) y hy, mul_div_cancel_left₀ _ (pow_ne_zero _ (vector_x cn (property_N (r1 o)) hy).1)]

theorem sub_2 {κ : Type} [Fintype μ] {𝒯 : Finset (Finset κ)} (p : {p // {p} ∈ 𝒯}) (j i : ℕ) (t : μ → ℂ)
    (Q : MvPolynomial (κ ⊕ Option (Fin 2)) ℂ) : ∃ P : MvPolynomial ({p // {p} ∈ 𝒯} × (κ ⊕ μ)) ℂ, ∀ (x : κ → ℂ) v (s a : ℂ),
      a = x p ^ ((j + 1) * i + 1) * t ⬝ᵥ v →
        eval (s • evaluate_over_D 𝒯 j x v) P = ev Q ((s * x p ^ j) • x) ((s * x p ^ j) ^ ((j + 1) * (i + 1)) * a) ![1, 0] := by
  refine ⟨aeval (Sum.elim (fun i => X (p, .inl i)) fun o => o.elim ((∑ a, C (t a) * X (p, .inr a)) * X (p, .inl p) ^ ((j + 1) * i + j))
    fun a => C (![1, 0] a)) Q, fun x v s a e => ?_⟩
  have e1 : (s • evaluate_over_D 𝒯 j x v) ∘ (fun i => (p, .inl i)) = (s * x p ^ j) • x := funext fun i => (mul_assoc _ _ _).symm
  have e2 : ∑ a, t a * (s * (x p * v a)) = s * x p * t ⬝ᵥ v := by
    rw [dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by ring
  rw [aeval_sub_2 Q fun i => (p, Sum.inl i), e1, e]
  refine congrArg (ev Q _ · _) ?_
  simp only [map_mul, map_sum, map_pow, eval_C, eval_X, Pi.smul_apply, smul_eq_mul, evaluate_over_D, Sum.elim_inl, Sum.elim_inr, e2]
  ring

theorem rho_decomposition_unique (shift_deriv : ring_homomorphism_transfer) {κ ι : Type} {Ψ : MvPolynomial (κ ⊕ Option (Fin 2)) ℂ} {J : ℕ} {x : κ → ℂ} {U : Fin N → Fin 2 → ℂ}
    (f : approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition Ψ J x U) {c : ℂ} (c0 : c ≠ 0) {z : ι → ℂ} {block_extract_lower_right : _ → MvPolynomial ι ℂ}
    (hs : ∀ Q (s : ℂ), eval (s • z) (block_extract_lower_right Q) = ev Q ((s * c) • x) ((s * c) ^ J * U o 0) ![1, 0]) :
    eval z (homogeneousComponent (J * (Finset.univ.erase o).card) (block_extract_lower_right (pderiv (.inr none) Ψ))) =
      ∏ q ∈ Finset.univ.erase o, c ^ J * (U o 0 - U q 0) ∧
    eval z (homogeneousComponent (J * (Finset.univ.erase o).card + J) (block_extract_lower_right (pderiv (.inr (some 1)) Ψ))) =
      -(c ^ J * U o 1 * ∏ q ∈ Finset.univ.erase o, c ^ J * (U o 0 - U q 0)) := by
  have e : ∀ (a : ℂ) q, ![1, 0] ⬝ᵥ (a • U) q = a * U q 0 := fun a q => by simp [dotProduct, Fin.sum_univ_two]
  have d := fun s (s0 : s ≠ 0) => (shift_deriv _ _ N Ψ _ _ (f _ (mul_ne_zero s0 c0))).2.2 ![1, 0] o
  simp only [e] at d
  have b : ∀ s : ℂ, ∏ q ∈ Finset.univ.erase o, ((s * c) ^ J * U o 0 - (s * c) ^ J * U q 0) =
      s ^ (J * (Finset.univ.erase o).card) * ∏ q ∈ Finset.univ.erase o, c ^ J * (U o 0 - U q 0) := fun s => by
    rw [pow_mul, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun q _ => by ring
  refine ⟨index_var fun s s0 => by rw [hs, (d s s0).1, b], index_var fun s s0 => ?_⟩
  rw [hs, (d s s0).2, (d s s0).1, b, Pi.smul_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem at_4 (cn : matrix_entrywise_analytic_complex_structure_analytic_matrices.image_density_property) (h_algebra_closure_prop : matrix_entrywise_analytic_complex_structure_analytic_matrices.algebra_closure_property) (lv : F.theta_abelian_variety_heights) (sym : monic_polynomial_separation) (shift_deriv : ring_homomorphism_transfer) : ring_closure_property := by
  intro D M k r θ 𝒯 _ _ bs wt h1 j N m u Γ o _ matrix_map_subtype i φ φm log_cubed_bound_fn_2 x hx
  obtain ⟨T, T1, iterated_tower_bounds⟩ := bs.model.Z_F_family x hx
  obtain ⟨p, rfl⟩ := Finset.card_eq_one.1 (h1 T T1)
  rw [Finset.prod_singleton] at iterated_tower_bounds
  obtain ⟨Φ, -, f_i_nonzero⟩ := sym D M k _ _ θ j N u wt matrix_map_subtype.1
  obtain ⟨t, ht⟩ := ((shift_deriv _ _ N Φ (θ x) (u x) (by simpa using f_i_nonzero x hx 1 one_ne_zero)).2.1 (matrix_map_subtype.2.1 x hx)).1
  obtain ⟨U, sU, hU⟩ := analytic_solution_set cn h_algebra_closure_prop lv matrix_map_subtype ((wt.2 1 (θ · p)).2 ⟨X p, isHomogeneous_X _ _, fun y _ => (eval_X _).symm⟩) φm log_cubed_bound_fn_2 t
  obtain ⟨Ψ, -, f⟩ := sym D M k _ _ θ _ N U wt sU
  obtain ⟨J, left_kernel_of_one_minus_eps⟩ : ∃ J, J = (j + 1) * (i + 1) := ⟨_, rfl⟩
  rw [← left_kernel_of_one_minus_eps] at f
  choose block_extract_lower_right hs using sub_2 (𝒯 := 𝒯) ⟨p, T1⟩ j i t
  obtain ⟨n, hn⟩ : ∃ n, n = (Finset.univ.erase o).card := ⟨_, rfl⟩
  have key := fun y hy y0_in_domain_X => hn ▸ rho_decomposition_unique shift_deriv (f y hy) (pow_ne_zero j y0_in_domain_X) fun Q s => left_kernel_of_one_minus_eps ▸ hs Q (θ y) (u y o) s _ ((hU y hy).2 o)
  have z : ∀ y, evaluate_over_D 𝒯 j (θ y) (u y o) (⟨p, T1⟩, .inl p) = θ y p ^ j * θ y p := fun _ => rfl
  refine ⟨j * i + j + 2 + J * n, X (⟨p, T1⟩, .inl p) * -homogeneousComponent (J * n + J) (block_extract_lower_right (pderiv (.inr (some 1)) Ψ)),
    X (⟨p, T1⟩, .inl p) ^ (j * i + j + 2) * homogeneousComponent (J * n) (block_extract_lower_right (pderiv (.inr none) Ψ)), ?_,
    (isHomogeneous_X_pow _ _).mul (homogeneousComponent_isHomogeneous _ _), ?_, fun y hy => ?_⟩
  · rw [show j * i + j + 2 + J * n + i = 1 + (J * n + J) by rw [left_kernel_of_one_minus_eps]; ring]
    exact (isHomogeneous_X _ _).mul (homogeneousComponent_isHomogeneous _ _).neg
  · beta_reduce
    rw [map_mul, map_pow, eval_X, z, (key x hx iterated_tower_bounds).1]
    refine mul_ne_zero (pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ iterated_tower_bounds) iterated_tower_bounds)) (Finset.prod_ne_zero_iff.2 fun q hq =>
      mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ iterated_tower_bounds)) (sub_ne_zero.2 fun e => (Finset.ne_of_mem_erase hq).symm (ht ?_)))
    rw [(hU x hx).2, (hU x hx).2] at e
    exact mul_left_cancel₀ (pow_ne_zero _ iterated_tower_bounds) e
  · beta_reduce
    rw [map_mul, map_mul, map_pow, map_neg, eval_X, z]
    by_cases y0_in_domain_X : θ y p = 0
    · simp [y0_in_domain_X]
    rw [(key y hy y0_in_domain_X).1, (key y hy y0_in_domain_X).2, (hU y hy).1, left_kernel_of_one_minus_eps]
    ring

end fast_growing_bounds_algebraic.pair_factorization_definitions.function_class_and_bijections
