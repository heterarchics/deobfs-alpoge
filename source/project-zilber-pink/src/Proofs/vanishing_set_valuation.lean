import Proofs.theta_series_continuity
import Proofs.lie_group_action_analytic
import Proofs.lie_algebra_complexification

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace almost_complex_lattice_automorphic.Z.OpSubgroupStructure
open Matrix Complex MvPolynomial almost_complex_lattice_automorphic.data_bundle_almost_complex_lattice_automorphic almost_complex_lattice_automorphic.H almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.transfer_structure_congruence
open matrix_quadratic_form_bounds (valid_params_probabilistic_independence_bounds)
open matrix_quadratic_form_bounds.F (proportional_entries_from algebraic_closure_Q_in_C)
open almost_complex_lattice_automorphic.group_action_analytic_solution (chart_data_structure)
open almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices (image_density_property)
open almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices.P (symplectic_family_condition)
variable {M k l : ℕ} {D : data_bundle_almost_complex_lattice_automorphic} {α : sq_matrix D.n ℚ} {γ : gl_int D.n} {x y : vec_2 D.n ℝ} {f f' : vec_2 D.n ℝ → ℂ} {ι ι' : Type}

def polynomial_closure (E : Set (ι → ℂ)) (z : ι → ℂ) : Prop := ∀ P : MvPolynomial ι ℂ, (∀ e ∈ E, eval e P = 0) → eval z P = 0
theorem polynomial_closure.map {E : Set (ι → ℂ)} {E' : Set (ι' → ℂ)} {z : ι → ℂ} (h : polynomial_closure E z) (g : ι' → ι) (m : ∀ e ∈ E, e ∘ g ∈ E') :
    polynomial_closure E' (z ∘ g) := fun P a => (eval_rename _ _ _).symm.trans (h _ fun e b => (eval_rename _ _ _).trans (a _ (m e b)))
theorem polynomial_closure.eq {E : Set (ι → ℂ)} {z : ι → ℂ} (h : polynomial_closure E z) (P Q : MvPolynomial ι ℂ) (a : ∀ e ∈ E, eval e P = eval e Q) :
    eval z P = eval z Q := sub_eq_zero.1 ((map_sub _ _ _).symm.trans (h _ fun e b => (map_sub _ _ _).trans (sub_eq_zero.2 (a e b))))
theorem homogeneous_eval_scalar_mul [Fintype ι] {P : MvPolynomial ι ℂ} (h : P.IsHomogeneous k) (c : ℂ) (u : ι → ℂ) :
    eval (c • u) P = c ^ k * eval u P := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d a => ?_
  rw [← h (mem_support_iff.1 a), Finsupp.weight_apply, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum, mul_left_comm,
    ← Finset.prod_mul_distrib]
  exact congrArg _ (Finset.prod_congr rfl fun i _ => by simp [mul_pow])
theorem inverse_smul (θ : vec_2 D.n ℝ → ι → ℂ) (c₀ : ι) (x : vec_2 D.n ℝ) : proportional_entries_from θ c₀ x = (θ x c₀)⁻¹ • θ x :=
  _root_.funext fun _ => div_eq_inv_mul _ _
theorem matrix_condition_approximation [Fintype ι] {θ : vec_2 D.n ℝ → ι → ℂ} {𝒯} (h : D.Base M θ 𝒯) {c₀ : ι} {u : ι → ℂ}
    (z : polynomial_closure {e | ∃ x ∈ D.X, θ x c₀ ≠ 0 ∧ e = proportional_entries_from θ c₀ x} u) (t : ∃ T ∈ 𝒯, ∏ i ∈ T, u i ≠ 0) :
    ∃ x ∈ D.X, θ x c₀ ≠ 0 ∧ u = proportional_entries_from θ c₀ x := by
  have o : u c₀ = 1 := by
    simpa only [eval_X, map_one] using z.eq (MvPolynomial.X c₀) 1 (by
      rintro _ ⟨x, -, a, rfl⟩
      rw [eval_X, map_one]; exact div_self a)
  obtain ⟨x, m, p⟩ := h.model.image u (Function.ne_iff.2 ⟨c₀, o.trans_ne one_ne_zero⟩) t fun k P a b => z P (by
    rintro _ ⟨x, m, -, rfl⟩
    rw [inverse_smul, homogeneous_eval_scalar_mul a, b x m, mul_zero])
  exact ⟨x, m, (nonzero_equivalence p c₀).1 (o.trans_ne one_ne_zero), _root_.funext fun b =>
    ((congrArg (u b / ·) o).trans (div_one _)).symm.trans (normalize_proportional p c₀ b)⟩

theorem bounded_fn_mul (h : D.symplectic_change_of_basis M k f) (h' : D.symplectic_change_of_basis M l f') : D.symplectic_change_of_basis M (k + l) fun y => f y * f' y :=
  ⟨(symplectic_family_condition D).mul_mem h.1 h'.1, fun γ g y m => by beta_reduce; rw [h.2 γ g y m, h'.2 γ g y m]; ring⟩
theorem power_of_bounded_function_q_submodule_and_formal_series (h : D.symplectic_change_of_basis M k f) (l : ℕ) : D.symplectic_change_of_basis M (k * l) fun y => f y ^ l :=
  ⟨(symplectic_family_condition D).pow_mem h.1 l, fun γ g y m => by beta_reduce; rw [h.2 γ g y m]; ring⟩
variable (cn : image_density_property) (c : chart_data_structure D) (I : D.matroid_isomorphism D α) (L : ∀ γ ∈ D.tag_of M, ∃ δ ∈ D.tag_of 3, α * int_vec_to_rat γ = int_vec_to_rat δ * α)
include cn c I L
theorem agrees_with_f_on_D_M (h : D.symplectic_change_of_basis 3 k f) : D.symplectic_change_of_basis M k (galois_descent_framework.fiber_set_bounded_dependence_structure D (map_to_real_x α) k f) := by
  refine ⟨galois_descent_framework.K.preserves_function_space cn lie_algebra_property_instance lie_instance c (galois_descent_framework.K.rational_matrix_to_real_group I) h.1, fun γ g y m => ?_⟩
  obtain ⟨δ, d, e⟩ := L γ g
  have z : ∀ γ : gl_int D.n, (gl_int_to_matrix_R ℝ γ).map ofReal = γ.1.map (Int.cast : ℤ → ℂ) := fun γ => Matrix.ext fun _ _ => ofReal_intCast _
  have e0 := congrArg (fun A => (map_to_real_x A).map ofRealHom) e
  simp only [rat_det_mul, linear_action_on_integer_vector_matches_real_embedding, Matrix.map_mul] at e0
  have e1 := ((galois_descent_framework.K.cocycle_property cn (galois_descent_framework.K.congruence_element_maps_to_group cn g) m).2 _).symm.trans ((congrArg (D.twisted_determinant · y) e0).trans
    ((galois_descent_framework.K.cocycle_property cn (galois_descent_framework.K.rational_matrix_to_real_group I) m).2 _))
  have e2 : D.twisted_determinant ((map_to_real_x α).map ofReal) (multiplicative_action_instance γ y) * D.twisted_determinant (γ.1.map Int.cast) y =
      D.twisted_determinant (δ.1.map Int.cast) (map_submodule_by_linear D α y) * D.twisted_determinant ((map_to_real_x α).map ofReal) y := by rw [← z, ← z]; exact e1
  have g_inverse_lipschitz : map_submodule_by_linear D α (multiplicative_action_instance γ y) = multiplicative_action_instance δ (map_submodule_by_linear D α y) := by rw [← of_scalar_gamma, ← of_scalar_gamma, ← transitivity_of, e, transitivity_of]
  change f (map_submodule_by_linear D α (multiplicative_action_instance γ y)) / _ = _ * (f (map_submodule_by_linear D α y) / _)
  rw [g_inverse_lipschitz, h.2 δ d _ (matvec_mem_S I m), mul_div_assoc', div_eq_div_iff (pow_ne_zero _ (galois_descent_framework.K.cocycle_property cn (galois_descent_framework.K.rational_matrix_to_real_group I) (scaled_sum_in_lattice g m)).1)
    (pow_ne_zero _ (galois_descent_framework.K.cocycle_property cn (galois_descent_framework.K.rational_matrix_to_real_group I) m).1), mul_right_comm, ← mul_pow, ← e2, mul_pow]
  ring
theorem vanishing_injection_component_determination (C : D.galois_descent_data_approximation_admissibility) (M0 : 0 < M) (block_matrix_type : 3 ∣ M) {c₀ : Fin (C.r M)} {a : Fin (C.r 3)} {z : Fin (C.r M) ⊕ Fin (C.r 3) → ℂ}
    (h : polynomial_closure {e | ∃ x ∈ D.X, C.θ M x c₀ ≠ 0 ∧ e ∘ .inl = proportional_entries_from (C.θ M) c₀ x ∧ e ∘ .inr = proportional_entries_from (C.θ 3) a (map_submodule_by_linear D α x)} z)
    (m : x ∈ D.X) (n : C.θ M x c₀ ≠ 0) (e : z ∘ .inl = proportional_entries_from (C.θ M) c₀ x) : z ∘ .inr = proportional_entries_from (C.θ 3) a (map_submodule_by_linear D α x) := by
  obtain ⟨k, -, h3⟩ := (card_le_two_pow_T C).full
  obtain ⟨K, K0, hM⟩ := (C.base M M0 block_matrix_type).1.full
  obtain ⟨K, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero K0.ne'
  have f := fun b => agrees_with_f_on_D_M cn c I L ((h3 1 fun y => C.θ 3 y b).2 ⟨_, isHomogeneous_X ℂ b, fun y _ => (eval_X _).symm⟩)
  choose B bound_iterated k_leq_R_bound using fun a b => (hM (k * 1) _).1 ((show k * 1 * K + k * 1 = (K + 1) * (k * 1) by ring) ▸
    bounded_fn_mul (power_of_bounded_function_q_submodule_and_formal_series (f a) K) (f b))
  have kappa_injective : ∀ x ∈ D.X, C.θ M x c₀ ≠ 0 → ∃ J, J ≠ 0 ∧ ∀ a b,
      eval (proportional_entries_from (C.θ M) c₀ x) (B a b) = J * (C.θ 3 (map_submodule_by_linear D α x) a ^ K * C.θ 3 (map_submodule_by_linear D α x) b) := fun x m n =>
    ⟨_, mul_ne_zero (pow_ne_zero (k * 1) (inv_ne_zero n)) (pow_ne_zero (K + 1) (inv_ne_zero (pow_ne_zero (k * 1)
      (galois_descent_framework.K.cocycle_property cn (galois_descent_framework.K.rational_matrix_to_real_group I) m).1))), fun a b => by
        rw [inverse_smul, homogeneous_eval_scalar_mul (bound_iterated a b), ← k_leq_R_bound a b x m]
        change _ * ((C.θ 3 (map_submodule_by_linear D α x) a / _) ^ K * (C.θ 3 (map_submodule_by_linear D α x) b / _)) = _
        generalize D.twisted_determinant ((map_to_real_x α).map ofReal) x ^ (k * 1) = j
        ring⟩
  have r : ∀ (s t s' t' : Fin (C.r 3)) (P Q : MvPolynomial (Fin (C.r 3)) ℂ), (∀ w : Fin (C.r 3) → ℂ,
      w s ^ K * w t * eval (fun b => w b / w a) P = w s' ^ K * w t' * eval (fun b => w b / w a) Q) →
      C.θ 3 (map_submodule_by_linear D α x) s ^ K * C.θ 3 (map_submodule_by_linear D α x) t * eval (z ∘ .inr) P =
        C.θ 3 (map_submodule_by_linear D α x) s' ^ K * C.θ 3 (map_submodule_by_linear D α x) t' * eval (z ∘ .inr) Q := fun s t s' t' P Q w => by
    have := h.eq (rename .inl (B s t) * rename .inr P) (rename .inl (B s' t') * rename .inr Q) (by
      rintro y ⟨x, m, n, e, e'⟩
      obtain ⟨J, -, left_kernel_of_one_minus_eps⟩ := kappa_injective x m n
      simp only [map_mul, eval_rename, e, e', left_kernel_of_one_minus_eps, mul_assoc J]
      exact congrArg _ (w _))
    obtain ⟨J, eisenstein_lambert_series, left_kernel_of_one_minus_eps⟩ := kappa_injective x m n
    simp only [map_mul, eval_rename, e, left_kernel_of_one_minus_eps, mul_assoc J] at this
    exact mul_left_cancel₀ eisenstein_lambert_series this
  funext b
  change z (.inr b) = C.θ 3 (map_submodule_by_linear D α x) b / C.θ 3 (map_submodule_by_linear D α x) a
  obtain ⟨s, s0⟩ := Function.ne_iff.1 ((card_le_two_pow_T C).model.ne _ (matvec_mem_S I m))
  have r1 := r a a a b (MvPolynomial.X b) (MvPolynomial.X a) fun w => by simp only [eval_X]; ring
  have r2 := r a a a a (MvPolynomial.X a) 1 fun w => by by_cases o : w a = 0 <;> simp [o]
  have minimum_exponential_sum_implies_zero_derivative := r s s a a (MvPolynomial.X b) (MvPolynomial.X s ^ (K + 1) * MvPolynomial.X b) fun w => by
    by_cases o : w a = 0
    · simp [o]
    · simp only [map_mul, map_pow, eval_X, div_pow]
      field_simp
      ring
  simp only [eval_X, map_one, Function.comp_apply] at r1 r2 minimum_exponential_sum_implies_zero_derivative
  generalize C.θ 3 (map_submodule_by_linear D α x) = w at r1 r2 minimum_exponential_sum_implies_zero_derivative s0
  by_cases o : w a = 0
  · rw [o, mul_zero, zero_mul] at minimum_exponential_sum_implies_zero_derivative
    rw [o, div_zero]
    exact (mul_eq_zero.1 minimum_exponential_sum_implies_zero_derivative).resolve_left (mul_ne_zero (pow_ne_zero _ s0) s0)
  · rw [mul_left_cancel₀ (mul_ne_zero (pow_ne_zero K o) o) r2, mul_one, mul_assoc] at r1
    exact (eq_div_iff o).2 ((mul_comm _ _).trans (mul_left_cancel₀ (pow_ne_zero K o) r1))
omit cn c I L

variable (C : D.galois_descent_data_approximation_admissibility) {σ : ℂ ≃+* ℂ}
theorem zeta_M_in_set_for_divisible_M (M0 : 0 < M) (block_matrix_type : 3 ∣ M) : C.ζ M ∈ algebraic_closure_Q_in_C := mem_algebraicClosure_iff.2 (C.base M M0 block_matrix_type).2
theorem theta_nonzero_equiv_under_relation {θ : vec_2 D.n ℝ → ι → ℂ} (h : matrix_quadratic_form_bounds.F.filtered_module_data D.X θ σ x y) (a : ι) : θ y a ≠ 0 ↔ θ x a ≠ 0 :=
  (nonzero_equivalence h.2.2 a).trans (map_ne_zero σ)
theorem sigma_preserves {θ : vec_2 D.n ℝ → ι → ℂ} (h : matrix_quadratic_form_bounds.F.filtered_module_data D.X θ σ x y) (a b : ι) : σ (proportional_entries_from θ a x b) = proportional_entries_from θ a y b :=
  (map_div₀ σ _ _).trans (normalize_proportional h.2.2 a b).symm
theorem existence_of_gamma_and_u_for_zeta3 (M0 : 0 < M) (block_matrix_type : 3 ∣ M) (power_p_minus_one_in_closure : σ (C.ζ 3) = C.ζ 3) (modular_filter_def : σ (C.ζ M) = C.ζ M) (m : x ∈ D.X) {c₁}
    (n : C.θ 3 x c₁ ≠ 0) (h : ∀ i, σ (proportional_entries_from (C.θ 3) c₁ x i) = proportional_entries_from (C.θ 3) c₁ x i) :
    ∃ γ ∈ D.tag_of 3, ∃ u, C.is_Galois_equivariant_pair σ x (multiplicative_action_instance γ x) u ∧ congruent_mod_n M (u M) 1 := by
  obtain ⟨x', u, a, b⟩ := (C.ex M σ M0 block_matrix_type modular_filter_def).1 x m
  have j := (C.ex 3 σ three_pos dvd_rfl power_p_minus_one_in_closure).2 _ _ _ a (C.wf _ _ _ _ a).2.2.1
  obtain ⟨γ, g, rfl⟩ := ((card_le_two_pow_T C).sep _ m _ j.2.1).1 (rel_from_commuting_products n ((theta_nonzero_equiv_under_relation j _).2 n) fun i => (sigma_preserves j _ i).symm.trans (h i))
  exact ⟨γ, g, u, a, b⟩

theorem tag_of (cn : image_density_property) (ch : group_action_analytic_solution.domain_topology_conditions) (property_N : matrix_quadratic_form_bounds.F.countable_subfield_galois_property_irreducible_component_dimension_3) (matrix_conjugate : galois_invariant_ideal_membership_zariski_closure_and_analytic_foundations) (ga : torus_fourier_theta_series) : subring_containment_property := by
  intro D C M a 𝒜 c₀ L p m n
  obtain ⟨c, -⟩ := ch D
  have block_matrix_type := scaled_cardinality L
  refine ⟨fun y hy t => ?_, fun c₁ j n1 => ?_⟩
  · have z : polynomial_closure {e | ∃ x ∈ D.X, C.θ M x c₀ ≠ 0 ∧ e = inv_sq C M 𝒜 c₀ x} y := fun P h => hy P (matrix_conjugate _ _ P fun σ s => by
      have modular_filter_def := s _ (zeta_M_in_set_for_divisible_M C L.1 block_matrix_type)
      obtain ⟨x, u, a1, a2⟩ := (C.ex M σ L.1 block_matrix_type modular_filter_def).1 p m
      have j := (C.ex M σ L.1 block_matrix_type modular_filter_def).2 _ _ _ a1 a2
      exact h _ ⟨x, j.2.1, (theta_nonzero_equiv_under_relation j _).2 n, _root_.funext
        (ga D C M a 𝒜 σ p x u L (s _ (zeta_M_in_set_for_divisible_M C three_pos dvd_rfl)) modular_filter_def a1 a2 c₀)⟩)
    obtain ⟨x, a1, a2, a3⟩ := matrix_condition_approximation (C.base M L.1 block_matrix_type).1 (z.map .inl (by
      rintro _ ⟨x, a1, a2, rfl⟩; exact ⟨x, a1, a2, rfl⟩)) t
    refine ⟨x, a1, a2, _root_.funext ?_⟩
    rintro (j | ⟨i, s, b⟩)
    · exact (congrFun a3 j).symm
    · exact (congrFun (vanishing_injection_component_determination cn c (L.2.1.choose_spec.2 i).1.1 (L.2.2 i) C L.1 block_matrix_type (a := s)
        (z.map (Sum.map id fun b => (i, s, b)) (by rintro _ ⟨x, a1, a2, rfl⟩; exact ⟨x, a1, a2, rfl, rfl⟩)) a1 a2 a3) b).symm
  · rw [← IntermediateField.isAlgebraic_adjoin_iff]
    have k : ∀ i, proportional_entries_from (C.θ 3) c₁ p i ∈ IntermediateField.adjoin ℚ (Set.range (proportional_entries_from (C.θ 3) c₁ p)) := fun i =>
      IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩
    haveI : Countable (IntermediateField.adjoin ℚ (Set.range (proportional_entries_from (C.θ 3) c₁ p))) := Cardinal.mk_le_aleph0_iff.1
      ((IntermediateField.cardinalMk_adjoin_le ℚ _).trans (max_le (max_le Cardinal.mk_le_aleph0
        (Set.finite_range _).countable.le_aleph0) le_rfl))
    generalize IntermediateField.adjoin ℚ (Set.range (proportional_entries_from (C.θ 3) c₁ p)) = F at *
    haveI : Countable (sq_matrix D.n ℤ) := inferInstanceAs (Countable (Fin D.n → Fin D.n → ℤ))
    haveI : Countable (gl_int D.n) := Units.val_injective.countable
    have z : ∀ M, 0 < M → 3 ∣ M → C.ζ M ∈ algebraicClosure F ℂ := fun M a b =>
      mem_algebraicClosure_iff.2 ((C.base M a b).2.tower_top F)
    have : IsAlgebraic (algebraicClosure F ℂ) (inv_sq C M 𝒜 c₀ p j) := (property_N (algebraicClosure F ℂ).toSubfield
      ((Algebraic.countable F ℂ).mono fun a h => mem_algebraicClosure_iff.1 h).to_subtype).2.1 _
        ((Set.countable_range fun γ : gl_int D.n => inv_sq C M 𝒜 c₀ (multiplicative_action_instance γ p) j).mono (by
          rintro _ ⟨σ, s, rfl⟩
          have power_p_minus_one_in_closure := s _ (z 3 three_pos dvd_rfl)
          have modular_filter_def := s _ (z M L.1 block_matrix_type)
          obtain ⟨γ, -, u, a1, a2⟩ := existence_of_gamma_and_u_for_zeta3 C L.1 block_matrix_type power_p_minus_one_in_closure modular_filter_def m n1 fun i =>
            s _ ((algebraicClosure F ℂ).algebraMap_mem ⟨_, k i⟩)
          exact ⟨γ, (ga D C M a 𝒜 σ p _ u L power_p_minus_one_in_closure modular_filter_def a1 a2 c₀ j).symm⟩))
    exact this.restrictScalars F

end almost_complex_lattice_automorphic.Z.OpSubgroupStructure
