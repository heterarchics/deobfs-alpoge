import Proofs.derivation_valuation_injectivity

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace almost_complex_lattice_automorphic.valuation_frobenius_approximation.P
open MvPowerSeries almost_complex_lattice_automorphic.arithmetic_galois_representation_data almost_complex_lattice_automorphic.arithmetic_galois_representation_data.structure_equiv_lift almost_complex_lattice_automorphic.arithmetic_galois_representation_data.structure_equiv_lift.main_structure_graded_algebra_evaluation_complex almost_complex_lattice_automorphic.derivations_valuations_frobenius almost_complex_lattice_automorphic.derivations_valuations_frobenius.P almost_complex_lattice_automorphic.cell_lifting_data.T
variable {T : structure_equiv_lift} {m : T.main_structure_graded_algebra_evaluation_complex} {V : ValuationSubring ℂ} {p : ℕ} {A : Subgroup T.G} {x : T.X} {I : separating_model_data m} {τ : root_system_parameters T}
variable {s : ℂˣ} {g : T.G} {Φ : fixed_weight_structure T}

theorem valuation_lt_one_valuation_bound_substitution (G : hypothesis_structure_nonzero_weights m V p) : V.valuation p < 1 := let ⟨_, _, _, _, _, h⟩ := G; h.div_p_in_V.1
theorem rho_equivariance (b : rho_structure s g Φ) (γ : T.G) (f : T.R) : T.ρ γ (Φ f) = Φ (T.ρ (g * γ * g⁻¹) f) := ev_eq_implies_f_eq_f fun y => by
  rw [rho_ev_commute, b, b, rho_ev_commute, T.mapped_G_satisfies_condition]; simp [mul_smul]
theorem fixes_f_under_conj (b : rho_structure s g Φ) {f : T.R} (h : f ∈ T.span_implies A) : Φ f ∈ T.span_implies (matrix_conjugate g A) := fun γ r => (rho_equivariance b γ f).trans (congrArg Φ (h _ r))
theorem degree_preservation_under_phi (b : rho_structure s g Φ) {j : ℕ} {f : T.R} (h : T.cyclic_vector_property_cartan_subalgebra_spectral j f) : T.cyclic_vector_property_cartan_subalgebra_spectral j (Φ f) := fun t y => by
  simp only [b _ f, T.mapped_G_satisfies_condition, smul_smul, mul_comm s t]; simpa only [smul_smul] using h t (s • g • y)
theorem conjugate_of_op_is_op (o : A ∈ T.Op) (g : T.G) : matrix_conjugate g A ∈ T.Op := (T.up _ ((T.up A o).2.2 g⁻¹)).1 _ (by
  rintro _ ⟨a, r, rfl⟩; simpa [mul_assoc] using r)
theorem fixed_point_membership (x : T.X) (o : A ∈ T.Op) (le : A ≤ m.Γ) (a : g ∈ m.Γ) (h : ∀ f ∈ T.span_implies A, T.ρ g f = f) : g ∈ A :=
  m.stabilizer_implies_membership_in_A (x := x) o le a fun f r => by rw [← T.evaluation_invariant_under_group_action_kth_power_subalgebra_galois_action g f x, h f r]
theorem torus_integral {H : Subgroup T.G} (le : H ≤ m.Γ) (o : A ∈ T.Op) : ∃ (ι : Type) (_ : Fintype ι) (γ : ι → T.G), (∀ i, γ i ∈ H) ∧
    (∃ i, γ i ∈ A) ∧ ∀ f ∈ T.span_implies A, (∀ h ∈ H, ∃ i, T.ρ h f = T.ρ (γ i) f) ∧ ∑ i, T.ρ (γ i) f ∈ T.span_implies H ∧
      ∏ i, T.ρ (γ i) f ∈ T.span_implies H := by
  haveI : (A.subgroupOf H).FiniteIndex := ⟨mt (Subgroup.relIndex_eq_zero_of_le_right le) (m.op.2 A o)⟩
  haveI := Fintype.ofFinite (H ⧸ A.subgroupOf H)
  refine ⟨H ⧸ A.subgroupOf H, inferInstance, fun q => q.out, fun q => q.out.2, ⟨(1 : H), ?_⟩, fun f r => ?_⟩
  · obtain ⟨t, e⟩ := QuotientGroup.mk_out_eq_mul (A.subgroupOf H) 1
    simp only [e, one_mul]; exact t.2
  have k : ∀ h : H, T.ρ (h : H ⧸ A.subgroupOf H).out f = T.ρ h f := fun h => by
    obtain ⟨t, e⟩ := QuotientGroup.mk_out_eq_mul (A.subgroupOf H) h
    rw [e]; exact (rho_mul_graded_algebra_evaluation_complex _ _ _).trans (congrArg _ (r _ t.2))
  have k' : ∀ (h : H) (q : H ⧸ A.subgroupOf H), T.ρ h (T.ρ q.out f) = T.ρ (MulAction.toPerm h q).out f := fun h q => by
    rw [MulAction.toPerm_apply, ← MulAction.Quotient.coe_smul_out, k]; exact (rho_mul_graded_algebra_evaluation_complex _ _ f).symm
  exact ⟨fun h a => ⟨_, (k ⟨h, a⟩).symm⟩, fun h a => (map_sum _ _ _).trans (Fintype.sum_equiv _ _ _ (k' ⟨h, a⟩)),
    fun h a => (map_prod _ _ _).trans (Fintype.prod_equiv _ _ _ (k' ⟨h, a⟩))⟩
theorem operator_action_property_proof : operator_action_property := by
  rintro T m V p ⟨-, _, _, _, -, h⟩ w u A o y t
  obtain ⟨B, i, l⟩ := m.mem_filter_decreasing o
  obtain ⟨ι, _, a, a1, ⟨i₀, a2⟩, a3⟩ := torus_integral (m := m) le_rfl l.op
  obtain ⟨q, _, e⟩ := u.exists_commute B
  choose R bad_reduction_condition galois_root_adjoin using fun j => prime_ideal_from_valuation (A := B) (t.smul (inv_mem (a1 j))).1
  obtain ⟨j, -, r⟩ := (Ideal.subset_union_prime (s := Finset.univ) (f := R) i₀ i₀ (fun i _ _ _ => bad_reduction_condition i) (I := q)).1 fun b hb => by
    have n := (e (∏ i, ⟨_, l.lift_matrix_invariance V (a1 i) b.2⟩)).1 (q.mem_of_dvd (Finset.dvd_prod_of_mem _ (Finset.mem_univ i₀))
      ((Subtype.ext ((m.mem_B_iff_mem_Galois_and_integral.1 b.2).1 _ a2) : ⟨_, l.lift_matrix_invariance V (a1 i₀) b.2⟩ = b).symm ▸ hb))
    rw [SubmonoidClass.coe_finset_prod] at n
    by_contra z
    refine (mv_to_univariate_eval_pointwise t.1 ((u ⟨_, h.action_preserves_membership (a3 _ (m.mem_B_iff_mem_Galois_and_integral.1 b.2).1).2.2 (m.mem_B_iff_mem_Galois_and_integral.1 (prod_mem fun i _ => l.lift_matrix_invariance V (a1 i) b.2)).2⟩).2.1 n)).ne ?_
    rw [map_prod, map_prod]
    exact Finset.prod_eq_one fun i k => (unit_mul_mem_iff V (ev_maps_into_valuation t.1 (l.lift_matrix_invariance V (a1 i) b.2))).2 fun v =>
      z (Set.mem_biUnion k ((galois_root_adjoin i b).2 (rho_ev_commute (a i) y b.1 ▸ v)))
  exact ⟨_, inv_mem (a1 j), t.smul (inv_mem (a1 j)), fun f k b => (galois_root_adjoin j _).1 (r ((e ⟨f, mem_BV_of_le i k⟩).2 b))⟩
def good_tuple_structure_polynomial_representation_and_determinant_solvers (m : T.main_structure_graded_algebra_evaluation_complex) (E : Set T.R) : Subgroup T.G where
  carrier := {γ | γ ∈ m.Γ ∧ ∀ e ∈ E, T.ρ γ e = e}
  mul_mem' a b := ⟨mul_mem a.1 b.1, fun e r => by rw [rho_mul_graded_algebra_evaluation_complex, b.2 e r, a.2 e r]⟩
  one_mem' := ⟨one_mem _, fun e _ => by simp⟩
  inv_mem' {γ} a := ⟨inv_mem a.1, fun e r => (T.ρ γ).injective (by rw [rho_inv, a.2 e r])⟩
theorem valuation_of_ev_equals_one (G : hypothesis_structure_nonzero_weights m V p) (c : bounded_spectrum_degree m V x I τ) :
    V.valuation (T.ev x (m.z (I 0) * m.J I)) = 1 ∧ V.valuation (T.ev x (m.z (I 0))) = 1 := by
  obtain ⟨d, -, u⟩ := c.2.1
  have l := fun a h => (V.valuation_le_one_iff _).2 (m.ev_preserves_valuation_on_integral_closure (K := ⊤) c.1.1 a h)
  rw [h_lift_zmod, map_mul, map_mul] at u
  have a := eq_one_of_one_le_mul_right (l _ (m.aeval_monomial_in_V V d)) (l _ (mul_mem (m.z_in_A_V_K V _) (ideal_j_in_adic_topology G I))) u.ge
  exact ⟨a, eq_one_of_one_le_mul_left (l _ (m.z_in_A_V_K V _)) (l _ (ideal_j_in_adic_topology G I)) (by rw [← map_mul, ← map_mul, a])⟩
variable (inj : good_point_characterization_derivations_valuations_frobenius) (G : hypothesis_structure_nonzero_weights m V p) (c : bounded_spectrum_degree m V x I τ)
include inj G c
theorem tau_preserves {a : T.R} (h : a ∈ m.A V ⊤) : lifting_data_pade_approximation_main V (τ a) := ((inj T m V p G x).2 I τ c ⟨a, h⟩).1
theorem tau_injective_at_zero {f : T.R} (h : τ f = 0) : f = 0 := by
  obtain ⟨w, u, k⟩ := main_injectivity_result inj T m V p G x I τ c
  obtain ⟨-, _, _, _, -, h_mu_property⟩ := G
  obtain ⟨a, e⟩ := h_mu_property.val u (T.ι f)
  obtain rfl | a0 := eq_or_ne a 0
  · exact (map_eq_zero_iff _ local_inclusion_map_is_injective_graded_algebra_evaluation_complex).1 (by simpa using e)
  have z : τ (algebraMap algebraic_closure_Q_in_C _ a⁻¹ * f) = 0 := by rw [map_mul, h, mul_zero]
  have := (k _ (by rw [z]; exact fun _ => zero_mem _)).2.2 (by rw [z]; exact fun _ => by simp)
  rw [map_mul, map_mul, e, ← map_mul, ← map_mul, ← map_mul, inv_mul_cancel₀ a0, map_one, map_one, map_one] at this
  exact absurd this (lt_irrefl _)
theorem tau_integral_element_property (r : m.rational_point_def algebraic_closure_Q_in_C x) {E : Set T.R} (fin : E.Finite) (hE : ∀ e ∈ E, lifting_data_pade_approximation_main V (τ e)) {f : T.R} (h : f ∈ T.span_implies (good_tuple_structure_polynomial_representation_and_determinant_solvers m E))
    (i : IsIntegral (m.A V ⊤) f) : lifting_data_pade_approximation_main V (τ f) := by
  let S := (power_series_subring_of_valuation V _).comap (τ : T.R →+* analytic_path_structure T ℂ)
  have pS : ∀ n : ℕ, (p : T.R) ^ n ∈ S := fun n => pow_mem (natCast_mem S p) n
  have k : ∀ y ∈ Subring.closure (T.ι '' ((T.ring_hom_agreement_on_vanishing_elements ⊤ ⊤ : Set T.R) ∪ (.range m.z ∪ E))), ∃ (n : ℕ) (a : T.R), p ^ n * a ∈ S ∧ T.ι a = y :=
    fun y t => Subring.closure_induction (by
      rintro _ ⟨_, ⟨a, -, rfl⟩ | ⟨j, rfl⟩ | t, rfl⟩
      · obtain ⟨n, q⟩ := prime_power_clears_algebraic_denominator V G.1 (valuation_lt_one_valuation_bound_substitution G) (mem_algebraicClosure_iff.1 a.2)
        exact ⟨n, _, mem_power_series_subring_iff.2 (tau_preserves inj G c (by simpa using m.coeq_mem_span (c := p ^ n * a) (by simpa using q))), rfl⟩
      · exact ⟨0, _, mul_mem (pS 0) (mem_power_series_subring_iff.2 (tau_preserves inj G c (m.z_in_A_V_K V j))), rfl⟩
      · exact ⟨0, _, mul_mem (pS 0) (mem_power_series_subring_iff.2 (hE _ t)), rfl⟩) ⟨0, 0, by simp, map_zero _⟩ ⟨0, 1, by simp, map_one _⟩ (by
      rintro _ _ - - ⟨n, a, u, rfl⟩ ⟨n', a', u', rfl⟩
      exact ⟨n + n', a + a', by convert add_mem (mul_mem (pS n') u) (mul_mem (pS n) u') using 1; ring, map_add _ _ _⟩) (by
      rintro _ - ⟨n, a, u, rfl⟩
      exact ⟨n, -a, by simpa using u, map_neg _ _⟩) (by
      rintro _ _ - - ⟨n, a, u, rfl⟩ ⟨n', a', u', rfl⟩
      exact ⟨n + n', a * a', by convert mul_mem u u' using 1; ring, map_mul _ _ _⟩) t
  obtain ⟨y, hy, y', hy', e⟩ := Subfield.mem_closure_iff.1 (e7_base_result T m E f fin fun γ a b => h γ ⟨a, b⟩)
  obtain ⟨n, a, u, rfl⟩ := k y hy
  obtain ⟨n', b, u', rfl⟩ := k y' hy'
  obtain rfl | index_three := eq_or_ne b 0
  · rw [map_zero, div_zero] at e
    rw [(map_eq_zero_iff _ local_inclusion_map_is_injective_graded_algebra_evaluation_complex).1 e.symm, map_zero]; exact fun _ => zero_mem _
  obtain rfl : a = f * b := local_inclusion_map_is_injective_graded_algebra_evaluation_complex (by rw [map_mul, ← e, div_mul_cancel₀ _ ((map_ne_zero_iff _ local_inclusion_map_is_injective_graded_algebra_evaluation_complex).2 index_three)])
  obtain ⟨Q, Q_nonneg_diagonal, bad_prime_condition, matrix_auxiliary_linear_relation_existence⟩ : ∃ Q, Q ≠ 0 ∧ Q ∈ S ∧ Q * f ∈ S := ⟨p ^ n * (p ^ n' * b), by simp [G.1.ne_zero, index_three], mul_mem (pS n) u',
    by convert mul_mem (pS n') u using 1; ring⟩
  obtain ⟨P, poly_q, lie_adjoint_and_bilinear_forms⟩ := i
  refine main_result_valuation_bound_substitution V _ _ (τ (Q ^ P.natDegree)) (fun z => pow_ne_zero _ Q_nonneg_diagonal (tau_injective_at_zero inj G c z)) (fun a => ⟨coeff_in_valuation_bound_substitution G c r _ a, coeff_in_valuation_bound_substitution G c r _ a⟩)
    fun n => mem_power_series_subring_iff.1 ?_
  rw [← map_pow, ← map_mul]
  change _ * _ ∈ S
  rw [← Polynomial.aeval_X_pow (R := m.A V ⊤) (x := f), ← Polynomial.aeval_modByMonic_eq_self_of_root (q := P) lie_adjoint_and_bilinear_forms,
    Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le (Polynomial.natDegree_modByMonic_le _ poly_q)), Finset.mul_sum]
  refine sum_mem fun j t => ?_
  obtain ⟨d, e⟩ := Nat.exists_eq_add_of_le' (Nat.le_of_lt_succ (Finset.mem_range.1 t))
  rw [Algebra.smul_def, mul_left_comm, e, pow_add, mul_assoc, ← mul_pow]
  exact mul_mem (mem_power_series_subring_iff.2 (tau_preserves inj G c (Subtype.property _))) (mul_mem (pow_mem bad_prime_condition _) (pow_mem matrix_auxiliary_linear_relation_existence _))
omit inj G c
def lift_basis_up (n : ℕ) : Fin (n + 1) → MvPowerSeries (Fin n) ℂ := Fin.cons 0 MvPowerSeries.X
theorem poly_has_zero_constant_coeff (n : ℕ) : ∀ b, constantCoeff (lift_basis_up n b) = 0 := Fin.cases (map_zero _) fun _ => constantCoeff_X _
theorem poly_in_map_range (n : ℕ) : ∀ b, lift_basis_up n b ∈ (map (E_ring_hom_W_to_O V)).range := Fin.cases (zero_mem _) fun b => ⟨.X b, map_X _ _⟩
def block_extract_lower_right {σ σ' : Type} [Finite σ] {a : σ → MvPowerSeries σ' ℂ} (z : ∀ b, constantCoeff (a b) = 0) (τ : T.R →ₐ[algebraic_closure_Q_in_C] MvPowerSeries σ ℂ) :
    T.R →ₐ[algebraic_closure_Q_in_C] MvPowerSeries σ' ℂ := ((substAlgHom (hasSubst_of_constantCoeff_zero z)).restrictScalars algebraic_closure_Q_in_C).comp τ
section
variable {σ σ' : Type} [Finite σ] {a : σ → MvPowerSeries σ' ℂ} (z : ∀ b, constantCoeff (a b) = 0) (τ : T.R →ₐ[algebraic_closure_Q_in_C] MvPowerSeries σ ℂ)
theorem subst_alg_hom_apply (f : T.R) : block_extract_lower_right z τ f = subst a (τ f) := substAlgHom_apply (hasSubst_of_constantCoeff_zero z) (τ f)
theorem subst_alg_hom_const_plus {f : T.R} {y : ℂ} {F} (h : τ f = C y + F) : block_extract_lower_right z τ f = C y + subst a F := by
  rw [← substAlgHom_apply (hasSubst_of_constantCoeff_zero z)]
  exact (congrArg (substAlgHom (R := ℂ) (hasSubst_of_constantCoeff_zero z)) h).trans ((map_add _ _ _).trans (congrArg (· + _)
    ((substAlgHom (R := ℂ) (hasSubst_of_constantCoeff_zero z)).commutes y)))
theorem subst_alg_hom_preserves_constant_coeff (f : T.R) : constantCoeff (block_extract_lower_right z τ f) = constantCoeff (τ f) := by
  rw [subst_alg_hom_const_plus z τ (add_sub_cancel (C (constantCoeff (τ f))) _).symm, map_add, constantCoeff_C,
    constantCoeff_subst_eq_zero (hasSubst_of_constantCoeff_zero z) z (by simp), add_zero]
theorem subst_alg_hom_const_plus_X {f : T.R} {y : ℂ} {b} (h : τ f = C y + .X b) : block_extract_lower_right z τ f = C y + a b := by
  rw [subst_alg_hom_const_plus z τ h, subst_X (hasSubst_of_constantCoeff_zero z)]
end
abbrev fiber_set_bounded_dependence_structure (τ : root_system_parameters T) := block_extract_lower_right (poly_has_zero_constant_coeff T.n) τ
theorem poly_subst_hom_evaluates (t : tau_condition m x I τ) : T.power_series_expansion_field_extension_approximation x (m.z (I 0)) (fun b => m.z (I b.succ)) (fiber_set_bounded_dependence_structure τ) :=
  ⟨fun f => (subst_alg_hom_preserves_constant_coeff _ _ f).trans (t.1 f), (subst_alg_hom_const_plus_X _ _ (t.2 0)).trans (add_zero _), fun b => subst_alg_hom_const_plus_X _ _ (t.2 b.succ)⟩
theorem poly_subst_hom_in_range (G : hypothesis_structure_nonzero_weights m V p) (c : bounded_spectrum_degree m V x I τ) (r : m.rational_point_def algebraic_closure_Q_in_C x) {f : T.R} (h : lifting_data_pade_approximation_main V (τ f)) : fiber_set_bounded_dependence_structure τ f ∈ (map (E_ring_hom_W_to_O V)).range :=
  subst_alg_hom_apply _ τ f ▸ subst_preserves_map_range valuation_subring_to_complex_injective (poly_has_zero_constant_coeff _) (poly_in_map_range _) (mem_relation_subalgebra.2 ⟨h, coeff_in_valuation_bound_substitution G c r f⟩)
theorem poly_subst_hom_coeff_in_subring (G : hypothesis_structure_nonzero_weights m V p) (c : bounded_spectrum_degree m V x I τ) (r : m.rational_point_def algebraic_closure_Q_in_C x) (f : T.R) (a) : coeff a (fiber_set_bounded_dependence_structure τ f) ∈ algebraic_closure_Q_in_C := by
  have k : ∀ {σ : Type} {F : MvPowerSeries σ ℂ}, F ∈ (map (algebraMap algebraic_closure_Q_in_C ℂ)).range ↔ ∀ a, coeff a F ∈ algebraic_closure_Q_in_C :=
    mem_integral_closure.trans (forall_congr' fun _ => ⟨fun ⟨y, e⟩ => e ▸ y.2, fun h => ⟨⟨_, h⟩, rfl⟩⟩)
  exact k.1 (subst_alg_hom_apply _ τ f ▸ subst_preserves_map_range Subtype.val_injective (poly_has_zero_constant_coeff _) (fun b => k.2 (mem_relation_subalgebra.1 (poly_in_map_range (V := V) _ b)).2)
    (k.2 (coeff_in_valuation_bound_substitution G c r f))) a
theorem main_result_subst (pu : normal_subgroup_transfer_statement) (G : hypothesis_structure_nonzero_weights m V p) (c : bounded_spectrum_degree m V x I τ) (r : m.rational_point_def algebraic_closure_Q_in_C x) (l : OpSubgroupStructure m A) (h : ∀ f ∈ m.B V A, lifting_data_pade_approximation_main V (fiber_set_bounded_dependence_structure τ f)) :
    m.frame_structure_pade_approximation_main V A := let ⟨hp, K, π, s, d, h_mu_property⟩ := G
  pu T m V K π s p hp d h_mu_property A l.1 l.2.1 l.2.2 (.inr ⟨x, I, fiber_set_bounded_dependence_structure τ, c.1, r, (valuation_of_ev_equals_one ⟨hp, K, π, s, d, h_mu_property⟩ c).1, poly_subst_hom_evaluates c.2.2, h⟩)
theorem injectivity_result (pu : normal_subgroup_transfer_statement) (inj : good_point_characterization_derivations_valuations_frobenius) : finite_set_extension_valuation_frobenius_approximation := by
  intro T m V p G x I τ c r E h
  obtain ⟨A, l, k⟩ := m.congruence_subset fun e : E => e.1
  obtain ⟨ι, _, γ, -, -, q⟩ := torus_integral (m := m) le_rfl l.op
  let E' := {y | ∃ f ∈ E, ∃ g ∈ m.Γ, y = T.ρ g f}
  have L : OpSubgroupStructure m (good_tuple_structure_polynomial_representation_and_determinant_solvers m E') := ⟨(T.up A l.op).1 _ fun a t => ⟨l.le t, by
      rintro _ ⟨f, u, g, v, rfl⟩; exact (m.mem_B_iff_mem_Galois_and_integral.1 (l.lift_matrix_invariance ⊤ v (valuation_top_membership (k ⟨f, u⟩)))).1 a t⟩, fun _ a => a.1, ⟨fun a t b => ⟨(b * a * b⁻¹).2, by
      rintro _ ⟨f, u, g, v, rfl⟩
      change T.ρ (b.1 * a.1 * b.1⁻¹) _ = _
      rw [rho_mul_graded_algebra_evaluation_complex, rho_mul_graded_algebra_evaluation_complex, show T.ρ a.1 (T.ρ b.1⁻¹ (T.ρ g f)) = _ from t.2 _ ⟨f, u, _, mul_mem (inv_mem b.2) v, (rho_mul_graded_algebra_evaluation_complex _ _ _).symm⟩, rho_inv]⟩⟩⟩
  refine ⟨_, L, main_result_subst pu G c r L fun f t => (mem_relation_subalgebra.1 (poly_subst_hom_in_range G c r (tau_integral_element_property inj G c r ((Set.finite_range fun i : ι × E =>
    T.ρ (γ i.1) i.2.1).subset ?_) ?_ (m.mem_B_iff_mem_Galois_and_integral.1 t).1 (m.mem_B_iff_mem_Galois_and_integral.1 t).2))).1, fun f u a t => t.2 f ⟨f, u, 1, one_mem _, by simp⟩⟩ <;>
    rintro _ ⟨f, u, g, v, rfl⟩
  exacts [let ⟨i, e⟩ := (q f (k ⟨f, u⟩)).1 g v; ⟨(i, ⟨f, u⟩), e.symm⟩, h f u g v]
theorem flat_refinement_exists (G : hypothesis_structure_nonzero_weights m V p) (c : bounded_spectrum_degree m V x I τ) (r : m.rational_point_def algebraic_closure_Q_in_C x) (fx : ∀ f, T.ev x (Φ f) = T.ev x f) (h : ∀ i, lifting_data_pade_approximation_main V (τ (Φ (m.z i)))) :
    ∃ (φ : Fin T.n → MvPowerSeries (Fin T.n) ℂ) (u u' : MvPowerSeries (Fin T.n) ℂ), (∀ b, constantCoeff (φ b) = 0 ∧ φ b ∈ (map (E_ring_hom_W_to_O V)).range) ∧
      u ∈ (map (E_ring_hom_W_to_O V)).range ∧ u' ∈ (map (E_ring_hom_W_to_O V)).range ∧ u * u' = 1 ∧ constantCoeff u = 1 ∧
      (∀ j f, T.cyclic_vector_property_cartan_subalgebra_spectral j f → fiber_set_bounded_dependence_structure τ (Φ f) * u ^ j = subst φ (fiber_set_bounded_dependence_structure τ f)) ∧ fiber_set_bounded_dependence_structure τ (Φ (m.z (I 0))) * u = C (T.ev x (m.z (I 0))) ∧
      ∀ b, fiber_set_bounded_dependence_structure τ (Φ (m.z (I b.succ))) * u = C (T.ev x (m.z (I b.succ))) + φ b := by
  obtain ⟨t1, t2, sum_bounded_by_next_growth⟩ := poly_subst_hom_evaluates c.2.2
  have c_in_o : ∀ i, (C (T.ev x (m.z i)) : MvPowerSeries (Fin T.n) ℂ) ∈ (map (E_ring_hom_W_to_O V)).range := fun i => ⟨C ⟨⟨_, r i⟩, c.1.1 i⟩, map_C _ _⟩
  obtain ⟨h', a1, a2⟩ := unit_in_restricted_map_range (poly_subst_hom_in_range G c r (h (I 0))) (by rw [t1, fx, (valuation_of_ev_equals_one G c).2])
  obtain ⟨u, exists_derivative_operator⟩ : ∃ u, u = C (T.ev x (m.z (I 0))) * h' := ⟨_, rfl⟩
  have valuation_subring_from_family : u ∈ (map (E_ring_hom_W_to_O V)).range := exists_derivative_operator ▸ mul_mem (c_in_o _) a1
  have u1 : constantCoeff u = 1 := by rw [exists_derivative_operator, map_mul, constantCoeff_C, ← fx, ← t1, ← map_mul, a2, map_one]
  obtain ⟨u', bound_iterated, k_leq_R_bound⟩ := unit_in_restricted_map_range valuation_subring_from_family (by rw [u1, map_one])
  let σ := (Polynomial.eval₂AlgHom ((fiber_set_bounded_dependence_structure τ).comp (Φ : T.R →ₐ[algebraic_closure_Q_in_C] T.R)) u fun _ => Commute.all _ _).comp T.indicator_nnreal_module_map_teichmuller
  have s1 : ∀ j f, T.cyclic_vector_property_cartan_subalgebra_spectral j f → σ f = fiber_set_bounded_dependence_structure τ (Φ f) * u ^ j := fun j f d =>
    (congrArg (Polynomial.eval₂ _ u) (graded_map_of_graded_component d)).trans (Polynomial.eval₂_monomial _ _)
  have s2 : ∀ f, constantCoeff (σ f) = T.ev x f := fun f => by
    rw [eq_sum_co f, map_sum, map_sum, map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [s1 j _ (graded_map_coeff_is_graded f j), map_mul, map_pow, u1, one_pow, mul_one, t1, fx]
  have z : ∀ b : Fin T.n, constantCoeff (σ (m.z (I b.succ)) - C (T.ev x (m.z (I b.succ)))) = 0 := fun b => by simp [s2]
  have e0 : fiber_set_bounded_dependence_structure τ (Φ (m.z (I 0))) * u = C (T.ev x (m.z (I 0))) := by rw [exists_derivative_operator, mul_left_comm, a2, mul_one]
  obtain ⟨d, k, n⟩ := evaluation_nonzero_on_character c
  refine ⟨_, u, u', fun b => ⟨z b, sub_mem (s1 1 _ (m.integer_matrix_one _) ▸ mul_mem (poly_subst_hom_in_range G c r (h _)) (pow_mem valuation_subring_from_family 1)) (c_in_o _)⟩, valuation_subring_from_family, bound_iterated, k_leq_R_bound, u1,
    fun j f t => (s1 j f t).symm.trans ((zmod_multiplication_identity G k n σ (block_extract_lower_right z (fiber_set_bounded_dependence_structure τ)) s2 (fun f => (subst_alg_hom_preserves_constant_coeff _ _ f).trans (t1 f)) (Fin.cases ?_ fun b => ?_) f).trans
      (subst_alg_hom_apply _ _ f)), e0, fun b => by rw [add_sub_cancel, s1 1 _ (m.integer_matrix_one _), pow_one]⟩
  · rw [s1 1 _ (m.integer_matrix_one _), pow_one, e0, subst_alg_hom_const_plus z _ (t2.trans (add_zero _).symm), ← substAlgHom_apply (hasSubst_of_constantCoeff_zero z),
      map_zero, add_zero]
  · rw [subst_alg_hom_const_plus_X z _ (sum_bounded_by_next_growth b), add_sub_cancel]

end almost_complex_lattice_automorphic.valuation_frobenius_approximation.P
