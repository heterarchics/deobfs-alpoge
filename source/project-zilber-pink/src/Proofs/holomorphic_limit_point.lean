import Proofs.algebraic_transfer_localization
import Proofs.integral_element_valuation
import Proofs.frame_derivation_lift
import Proofs.matrix_eval_composition
import Proofs.determinant_eval_invariance
import Proofs.scaled_homomorphism_action
import Proofs.valuation_arithmetic_laws

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.C.limit_integral_valuation
open Matrix Finset Filter Topology almost_complex_lattice_automorphic almost_complex_lattice_automorphic.evaluation_subspace almost_complex_lattice_automorphic.evaluation_subspace.P
open galois_descent_framework (matrix_inverse_data)
open matrix_degree_bounded (le_pow_base_bound)
open arithmetic_galois_representation_data (algebraic_closure_Q_in_C structure_equiv_lift arithmetic_data_structure_arithmetic_galois_representation_data Is)
open matrix_entrywise_analytic_complex_structure_analytic_matrices.P (symplectic_family_condition)
variable {D : data_bundle_almost_complex_lattice_automorphic} {K : matrix_inverse_data D} {μ : main_structure_frame_derivation_lift K} {T : structure_equiv_lift} {o : arithmetic_data_structure_arithmetic_galois_representation_data T D} {m : T.main_structure_graded_algebra_evaluation_complex} {ψ : T.F →+* μ.M} {f f' : vec_2 D.n ℝ → ℂ} {a a' : μ.M}
  {F G : T.R} {j : ℕ}
local notation "matrix_M_is_positive" => algebraMap ℂ (main_structure_frame_derivation_lift.M μ)

variable (μ) in
def morphism_data_spectral_diophantine_framework (f : vec_2 D.n ℝ → ℂ) (a : μ.M) : Prop := ∀ y ∈ D.X, set_indicator_representation μ y a (f y)
variable (μ) in
theorem morphism_data_spectral_diophantine_framework.ex (h : f ∈ D.tempered_analytic_functions) : ∃ a, morphism_data_spectral_diophantine_framework μ f a :=
  (μ.coeff_is_integral f h 1 (symplectic_family_condition D).one_mem).imp fun _ q y hy => ⟨(q y hy one_ne_zero).1, (mul_one _).symm.trans (q y hy one_ne_zero).2⟩
theorem morphism_data_spectral_diophantine_framework.eq (h : morphism_data_spectral_diophantine_framework μ f a) (h' : morphism_data_spectral_diophantine_framework μ f' a') (e : ∀ y ∈ D.X, f y = f' y) : a = a' :=
  separation_by_open_sets fun y hy _ => by rw [(h y hy).2, e y hy]; exact h' y hy
theorem morphism_data_spectral_diophantine_framework.mul (h : morphism_data_spectral_diophantine_framework μ f a) (h' : morphism_data_spectral_diophantine_framework μ f' a') : morphism_data_spectral_diophantine_framework μ (fun y => f y * f' y) (a * a') := fun y hy => (h y hy).mul hy (h' y hy)
theorem morphism_data_spectral_diophantine_framework.pow (h : morphism_data_spectral_diophantine_framework μ f a) (n : ℕ) : morphism_data_spectral_diophantine_framework μ (fun y => f y ^ n) (a ^ n) := by
  induction n with
  | zero => simp only [pow_zero]; exact fun y hy => set_indicator_representation.one_2 hy
  | succ n ih => simp only [pow_succ]; exact ih.mul h
theorem morphism_data_spectral_diophantine_framework.const (z : ℂ) : morphism_data_spectral_diophantine_framework μ (fun _ => z) (matrix_M_is_positive z) := fun _ hy => set_indicator_representation.const hy z
theorem morphism_data_spectral_diophantine_framework.shift_deriv (h : morphism_data_spectral_diophantine_framework μ f a) (p : Fin K.N) :
    morphism_data_spectral_diophantine_framework μ (fun y => fderiv ℂ (fun v => f (K.pt v)) (K.cd y) (Pi.single p 1)) (μ.ξ (K.Bᵀ p) a) := fun y hy =>
  ⟨eval_maps_into_neighborhood hy (h y hy).1 _, by
    show _ = fderiv ℂ (fun v => f (K.pt v)) (K.cd y) (Pi.single p 1)
    rw [Filter.EventuallyEq.fderiv_eq (f := fun u => μ.val (K.pt u) a) (mem_of_superset (K.op.1.mem_nhds (K.bij.2 _ hy).1)
      fun u p => (h _ (K.bij.1 u p).1).2.symm), ((μ.hom _ hy).2.2.2 _ (h _ hy).1).2.2.2.2.2]
    exact congrArg (fun z => μ.val y (μ.ξ z a)) (mulVec_single_one K.B p).symm⟩
def special_element_condition_special_element_closure_congruence (Z : Fin (K.N + 1) → μ.M) : μ.M :=
  (of fun i => Fin.cons (Z i) fun p => μ.ξ (K.Bᵀ p) (Z i) : Matrix (Fin (K.N + 1)) (Fin (K.N + 1)) μ.M).det
theorem morphism_data_spectral_diophantine_framework.taylor_determinant {Θ : Fin (K.N + 1) → vec_2 D.n ℝ → ℂ} {Z : Fin (K.N + 1) → μ.M} (h : ∀ i, morphism_data_spectral_diophantine_framework μ (Θ i) (Z i)) :
    morphism_data_spectral_diophantine_framework μ (transfer_structure_congruence.taylor_determinant K.tochart_data_structure Θ) (special_element_condition_special_element_closure_congruence Z) := fun y hy => by
  unfold special_element_condition_special_element_closure_congruence transfer_structure_congruence.taylor_determinant
  refine matrix_entrywise_approximation.det hy fun i j => ?_
  refine Fin.cases ?_ (fun p => ?_) j
  exacts [h i y hy, (h i).shift_deriv p y hy]
theorem morphism_data_spectral_diophantine_framework.relation_mul_limit_integral_valuation (h : morphism_data_spectral_diophantine_framework μ (eval_at_section o F) a) (h' : morphism_data_spectral_diophantine_framework μ (eval_at_section o G) a') : morphism_data_spectral_diophantine_framework μ (eval_at_section o (F * G)) (a * a') := fun y hy => by
  rw [eval_at_section_mul]; exact h.mul h' y hy
theorem morphism_data_spectral_diophantine_framework.relation_pow_limit_integral_valuation (h : morphism_data_spectral_diophantine_framework μ (eval_at_section o F) a) (n : ℕ) : morphism_data_spectral_diophantine_framework μ (eval_at_section o (F ^ n)) (a ^ n) := fun y hy => by
  rw [eval_at_section, map_pow]; exact h.pow n y hy
theorem trace_power_mul_index (h : T.cyclic_vector_property_cartan_subalgebra_spectral j F) (n : ℕ) : T.cyclic_vector_property_cartan_subalgebra_spectral (n * j) (F ^ n) := fun s x => by
  have := h s x
  simp only at this ⊢
  rw [map_pow, map_pow, this, mul_pow, pow_mul']

variable (μ) in
def monic_weighted_homogeneous_structure : Subring μ.M where
  carrier := {a | ∃ f ∈ D.tempered_analytic_functions, morphism_data_spectral_diophantine_framework μ f a}
  mul_mem' := fun ⟨_, p, q⟩ ⟨_, r, s⟩ => ⟨_, (symplectic_family_condition D).mul_mem p r, q.mul s⟩
  one_mem' := ⟨_, (symplectic_family_condition D).one_mem, fun _ hy => set_indicator_representation.one_2 hy⟩
  add_mem' := fun ⟨_, p, q⟩ ⟨_, r, s⟩ => ⟨_, (symplectic_family_condition D).add_mem p r, fun y hy => (q y hy).add hy (s y hy)⟩
  zero_mem' := ⟨_, (symplectic_family_condition D).zero_mem, fun _ hy => set_indicator_representation.integrable_zero_2 hy⟩
  neg_mem' := fun ⟨_, p, q⟩ => ⟨_, (symplectic_family_condition D).neg_mem p, fun y hy => (q y hy).neg_2 hy⟩
theorem complex_in_subring (z : ℂ) : matrix_M_is_positive z ∈ monic_weighted_homogeneous_structure μ := ⟨_, (symplectic_family_condition D).algebraMap_mem z, morphism_data_spectral_diophantine_framework.const z⟩
theorem basis_element_preserves_subring (product_height : group_action_analytic_solution.m_property) (p : Fin K.N) (a : μ.M) (h : a ∈ monic_weighted_homogeneous_structure μ) : μ.ξ (K.Bᵀ p) a ∈ monic_weighted_homogeneous_structure μ := by
  obtain ⟨𝓗, h1, h2, -⟩ := product_height D K.tochart_data_structure
  obtain ⟨f, hf, l⟩ := h
  exact ⟨_, (h1 _).1 (h2 (fun v => f (K.pt v)) ((h1 _).2 (group_action_analytic_solution.bordered_matrix_and_killing_form.membership_preserved_on_X hf fun y hy =>
    congrArg f (K.bij.2 y hy).2.1)) (Pi.single p 1)), l.shift_deriv p⟩
theorem general_element_preserves_subring (product_height : group_action_analytic_solution.m_property) (x : vec_2 D.n ℂ) (a : μ.M) (h : a ∈ monic_weighted_homogeneous_structure μ) : μ.ξ x a ∈ monic_weighted_homogeneous_structure μ := by
  obtain ⟨𝓗, h1, -, h3, -⟩ := product_height D K.tochart_data_structure
  have v : ∀ p, μ.v p ∈ monic_weighted_homogeneous_structure μ := fun p => ⟨_, (h1 _).1 (h3 p), fun y hy => (μ.hom y hy).2.1 p⟩
  have Z : ∀ i j, ad D.L μ.M (K.B.map matrix_M_is_positive *ᵥ μ.v) i j ∈ monic_weighted_homogeneous_structure μ :=
    ad_mem_adjoin_range_ad D.L.c (matvec_mem_S (A := K.B.map matrix_M_is_positive) (fun k p => complex_in_subring (K.B k p)) v)
  have two := complex_in_subring (μ := μ) 2⁻¹
  rw [map_inv₀, map_ofNat] at two
  rw [μ.ch]
  refine sum_mem fun p _ => mul_mem ?_ (basis_element_preserves_subring product_height p a h)
  rw [congrFun (μ.a2_2 x) p]
  exact matvec_mem_S (A := K.A.map matrix_M_is_positive) (fun p i => complex_in_subring (K.A p i)) (matvec_mem_S (x := matrix_M_is_positive ∘ x) (one_minus_Z_plus_aZ2_mem_S Z two) fun k => complex_in_subring (x k)) p
theorem det_preserves_subring (product_height : group_action_analytic_solution.m_property) {Z : Fin (K.N + 1) → μ.M} (h : ∀ i, Z i ∈ monic_weighted_homogeneous_structure μ) : special_element_condition_special_element_closure_congruence Z ∈ monic_weighted_homogeneous_structure μ := by
  unfold special_element_condition_special_element_closure_congruence
  refine (product_dimension_structure.det (e := 0) fun i j => .of_exists_and_bound ?_).bound_witness
  refine Fin.cases ?_ (fun p => ?_) j
  exacts [h i, basis_element_preserves_subring product_height p _ (h i)]
theorem inverse_matrix_identity_limit_integral_valuation (c : evaluation_subspace.derivation_basis_structure μ K.N) : (of fun b p => c.δ b (μ.v p)) * (of fun p j => μ.ξ (K.Bᵀ p) (c.t j)) = 1 :=
  Matrix.ext fun b j => (c.sp b (c.t j)).symm.trans ((c.dt b j).trans Matrix.one_apply.symm)
theorem trace_action_identity (g : T.G) (hF : T.cyclic_vector_property_cartan_subalgebra_spectral j F) {y : vec_2 D.n ℝ} (hy : y ∈ D.X) :
    eval_at_section o (T.ρ g⁻¹ F) y * D.twisted_determinant (le_pow_base_bound (o.mat g)) y ^ (T.k * j) = eval_at_section o F (map_to_real_x (o.mat g) *ᵥ y) := by
  obtain ⟨s, hs, e⟩ := (o.sc y hy).2 g
  have e1 := T.evaluation_invariant_under_group_action_kth_power_subalgebra_galois_action g⁻¹ F (g • o.sec y)
  rw [inv_smul_smul] at e1
  rw [pow_mul, ← e, eval_at_section, e1, mul_comm]
  exact (hF s _).symm.trans (congrArg (T.ev · F) hs.symm)

variable (span_of_algebra_map_image : frame_ring_homomorphism_structure μ o m ψ)
include span_of_algebra_map_image
theorem uniform_ratio_holds {u : T.F} (hF : T.cyclic_vector_property_cartan_subalgebra_spectral j F) (hG : T.cyclic_vector_property_cartan_subalgebra_spectral j G) (e : T.φ u * T.ι G = T.ι F) (h : morphism_data_spectral_diophantine_framework μ (eval_at_section o F) a)
    (h' : morphism_data_spectral_diophantine_framework μ (eval_at_section o G) a') : ψ u * a' = a := by
  by_cases z : G = 0
  · have z' : F = 0 := local_inclusion_map_is_injective_graded_algebra_evaluation_complex (by rw [← e, z, map_zero, mul_zero])
    have k : morphism_data_spectral_diophantine_framework μ (fun _ => 0) 0 := fun _ hy => set_indicator_representation.integrable_zero_2 hy
    rw [h.eq k fun y _ => by rw [z', eval_at_section, map_zero], h'.eq k fun y _ => by rw [z, eval_at_section, map_zero], mul_zero]
  obtain ⟨y, hy, n⟩ := nonzero_filtration_elem_has_nonzero_eval (o := o) hG z
  have fb : ∀ F : T.R, F ∈ T.span_implies ⊥ := fun F g k => by rw [Subgroup.mem_bot.1 k, map_one]; rfl
  refine eval_separates_points hy (((eval_eventually_nonzero μ hG hy n).and self_mem_nhdsWithin).mono fun x ⟨p, q⟩ => ⟨_, ?_, h x q⟩)
  have v := (span_of_algebra_map_image.val (o.sec x) u (eval_at_section o F x / eval_at_section o G x)).1 ⟨j, F, fb F, G, fb G, hF, hG, p, e, div_mul_cancel₀ _ p⟩
  rw [(o.sc x q).1] at v
  have := set_indicator_representation.mul q v (h' x q)
  rwa [div_mul_cancel₀ _ p] at this
theorem lam (h : K.N = T.n) : ∃ l : μ.M, ∀ (z : Fin (T.n + 1) → T.R) (J : T.R) (t : Fin T.n → T.F) (Z : Fin (K.N + 1) → μ.M) (multiplicative_map_structure : μ.M),
    (∀ i, T.cyclic_vector_property_cartan_subalgebra_spectral 1 (z i)) → z 0 ≠ 0 → T.cyclic_vector_property_cartan_subalgebra_spectral (T.k * (T.n + 1) + 1) J → (∀ b, T.φ (t b) = T.ι (z b.succ) / T.ι (z 0)) →
    T.ι J = T.ι (z 0) ^ (T.k * (T.n + 1)) * T.atom_2 t → (∀ i, morphism_data_spectral_diophantine_framework μ (eval_at_section o (z (i.cast (congrArg (· + 1) h)))) (Z i)) →
    morphism_data_spectral_diophantine_framework μ (eval_at_section o J) multiplicative_map_structure → multiplicative_map_structure = l * special_element_condition_special_element_closure_congruence Z ^ T.k := by
  obtain ⟨a₀, -⟩ := ((valuation_instance_unconditional_frame_derivation_lift T).2.2 m K.N).1 h (o.sec D.y₀)
  have c1 := (((valuation_instance_unconditional_frame_derivation_lift T).2.2 m _).2 a₀).1
  obtain ⟨c, hc, -⟩ := span_of_algebra_map_image.co _ a₀
  obtain ⟨ν, hν⟩ := morphism_data_spectral_diophantine_framework.ex μ (eval_at_section_vanishing o (j := 1) T.nu_nonzero_parabolic.2)
  have w_is_grade_zero := (isUnit_det_of_left_inverse (inverse_matrix_identity_limit_integral_valuation c)).ne_zero
  refine ⟨ν * ψ (T.h * (of fun a j : Fin K.N => T.d (a.cast h) (a₀.t j)).det ^ T.k) /
    (of fun p j => μ.ξ (K.Bᵀ p) (c.t j)).det ^ T.k, fun z J t Z multiplicative_map_structure integer_matrix_one z0 corrected_q_module_map ht hj one_point_weighted_sum_probabilistic_independence_bounds left_kernel_of_one_minus_eps => ?_⟩
  have e1 : (of fun a b => T.d a (t b)).det = (of fun a j : Fin K.N => T.d (a.cast h) (a₀.t j)).det *
      (of fun j b : Fin K.N => a₀.d j (t (b.cast h))).det := by
    rw [← det_mul, ← det_submatrix_equiv_self (finCongr h) (of fun a b => T.d a (t b))]
    exact congrArg det (Matrix.ext fun a b => c1 _ _)
  have e2 : (of fun p b : Fin K.N => μ.ξ (K.Bᵀ p) (ψ (t (b.cast h)))).det = (of fun p j => μ.ξ (K.Bᵀ p) (c.t j)).det *
      ψ (of fun j b : Fin K.N => a₀.d j (t (b.cast h))).det := by
    rw [RingHom.map_det, ← det_mul]
    exact congrArg det (Matrix.ext fun p b => (ackermann_dominating_class.construct_H_from_e ψ c1 _ _).trans (sum_congr rfl fun j _ => by rw [(hc j).1]; rfl))
  have span_inclusion : ∀ b : Fin K.N, Z b.succ = ψ (t (b.cast h)) * Z 0 := fun b => (uniform_ratio_holds span_of_algebra_map_image (integer_matrix_one (b.cast h).succ) (integer_matrix_one 0)
    (by rw [ht, div_mul_cancel₀ _ ((map_ne_zero_iff _ local_inclusion_map_is_injective_graded_algebra_evaluation_complex).2 z0)]) (one_point_weighted_sum_probabilistic_independence_bounds b.succ) (one_point_weighted_sum_probabilistic_independence_bounds 0)).symm
  have d := trace_power_mul_index (integer_matrix_one 0) (T.k * (T.n + 1))
  rw [mul_one] at d
  have g_inverse_lipschitz := uniform_ratio_holds span_of_algebra_map_image (u := T.h * (of fun a b => T.d a (t b)).det ^ T.k) corrected_q_module_map (mul_frame_derivation_lift d (j' := 1) T.nu_nonzero_parabolic.2)
    (by rw [hj, structure_equiv_lift.atom_2, map_mul T.ι, map_pow T.ι]; ring) left_kernel_of_one_minus_eps ((morphism_data_spectral_diophantine_framework.relation_pow_limit_integral_valuation (F := z 0) (one_point_weighted_sum_probabilistic_independence_bounds 0) _).relation_mul_limit_integral_valuation hν)
  have hp : Z 0 ^ (T.k * (T.n + 1)) = (Z 0 ^ (K.N + 1)) ^ T.k := by rw [← h, pow_mul']
  rw [← g_inverse_lipschitz, special_element_condition_special_element_closure_congruence, wronskian_det_formula (fun p => μ.ξ (K.Bᵀ p)) Z _ span_inclusion, e1, e2, hp, div_mul_eq_mul_div, eq_div_iff (pow_ne_zero _ w_is_grade_zero)]
  simp only [map_mul, map_pow, mul_pow]
  ring
omit span_of_algebra_map_image

theorem main_result_limit_integral_valuation (hc : Lie.main_structural_properties) (ce : Lie.coefficient_integral_formula) (cn : matrix_entrywise_analytic_complex_structure_analytic_matrices.image_density_property) (product_height : group_action_analytic_solution.m_property) (el : galois_descent_framework.group_action_closure_axioms) (spectral_sum_mul_e : nonempty_field_extension) (ln : good_matrix_product_closure) : eigenvalue_proportionality_localization_algebraic_transfer := by
  intro T D o C m hm K h
  obtain ⟨μ⟩ := spectral_sum_mul_e D K
  obtain ⟨ψ, span_of_algebra_map_image⟩ := ln T D o C m hm K μ
  obtain ⟨l, hl⟩ := lam span_of_algebra_map_image h
  obtain ⟨c, variable_in_iterated_poly_has_degree_one, r⟩ := finite_index_covering_point fun _ : Unit => l
  have main : ∀ I, ∀ y ∈ D.X, eval_at_section o (m.J I) y =
      μ.val c l * transfer_structure_congruence.taylor_determinant K.tochart_data_structure (fun i => eval_at_section o (m.z (I (i.cast (congrArg (· + 1) h))))) y ^ T.k := fun I y hy => by
    choose t ht using fun b : Fin T.n => (T.range_characterization_of_embedding _).2 ⟨1, _, _, m.integer_matrix_one (I b.succ), m.integer_matrix_one (I 0), rfl⟩
    have e := m.jac I t ht
    have corrected_q_module_map := derivations_valuations_frobenius.P.val_monomial_degree (m := m) I
    by_cases z0 : m.z (I 0) = 0
    · have f_i_nonzero : eval_at_section o (m.z (I ((0 : Fin (K.N + 1)).cast (congrArg (· + 1) h)))) = fun _ => 0 :=
        funext fun _ => (congrArg (T.ev _) z0).trans (map_zero _)
      have ring_int_embedding : m.J I = 0 := local_inclusion_map_is_injective_graded_algebra_evaluation_complex (by
        rw [e, z0, map_zero, zero_pow (Nat.mul_pos T.kpos T.n.succ_pos).ne', zero_mul])
      have w_is_grade_zero : transfer_structure_congruence.taylor_determinant K.tochart_data_structure (fun i => eval_at_section o (m.z (I (i.cast (congrArg (· + 1) h))))) y = 0 :=
        det_eq_zero_of_row_eq_zero 0 fun j => by
          refine Fin.cases (congrFun f_i_nonzero y) (fun p => ?_) j
          show fderiv ℂ (fun v => eval_at_section o (m.z (I ((0 : Fin (K.N + 1)).cast (congrArg (· + 1) h)))) (K.pt v)) _ _ = 0
          rw [f_i_nonzero]; simp
      rw [ring_int_embedding, w_is_grade_zero, zero_pow T.kpos.ne', mul_zero, eval_at_section, map_zero]
    have special_mu_set : ∀ g, galois_descent_framework.degree_bound_transfer D g → eval_at_section o (m.J I) (map_to_real_x g *ᵥ c) =
        μ.val c l * transfer_structure_congruence.taylor_determinant K.tochart_data_structure (fun i => eval_at_section o (m.z (I (i.cast (congrArg (· + 1) h))))) (map_to_real_x g *ᵥ c) ^ T.k := fun g hg => by
      obtain ⟨g, rfl⟩ := (o.inj.2 g).2 (measurable_bounded_measurable_bounded_integrability.lattice_hom_implies_scaled_hom hg.1)
      obtain ⟨π, p, -⟩ := (valuation_instance_unconditional_frame_derivation_lift T).2.1 g
      have can := o.can.1 g⁻¹
      choose Z one_point_weighted_sum_probabilistic_independence_bounds using fun i : Fin (K.N + 1) => morphism_data_spectral_diophantine_framework.ex μ (eval_at_section_vanishing o (can.2.1 1 _ (m.integer_matrix_one (I (i.cast (congrArg (· + 1) h))))))
      obtain ⟨multiplicative_map_structure, left_kernel_of_one_minus_eps⟩ := morphism_data_spectral_diophantine_framework.ex μ (eval_at_section_vanishing o (can.2.1 _ _ corrected_q_module_map))
      have q := hl (fun i => (T.ρ g⁻¹).toRingEquiv (m.z (I i))) _ (fun b => π (t b)) Z multiplicative_map_structure (fun i => can.2.1 1 _ (m.integer_matrix_one _))
        ((map_ne_zero_iff _ (T.ρ g⁻¹).toRingEquiv.injective).2 z0) (can.2.1 _ _ corrected_q_module_map)
        (fun b => (p _).trans (by rw [ht, map_div₀]; exact congrArg₂ _ (ext_iota_commutes _ _) (ext_iota_commutes _ _)))
        (by rw [can.2.2 t (fun b => π (t b)) fun b => p _, ← ext_iota_commutes _ (m.J I), ← ext_iota_commutes _ (m.z (I 0)), e, map_mul, map_pow]) one_point_weighted_sum_probabilistic_independence_bounds left_kernel_of_one_minus_eps
      have v : eval_at_section o (T.ρ g⁻¹ (m.J I)) c = _ :=
        (left_kernel_of_one_minus_eps c variable_in_iterated_poly_has_degree_one).2.symm.trans ((congrArg (μ.val c) q).trans (set_indicator_representation.mul variable_in_iterated_poly_has_degree_one ⟨r (), rfl⟩ ((morphism_data_spectral_diophantine_framework.taylor_determinant one_point_weighted_sum_probabilistic_independence_bounds).pow T.k c variable_in_iterated_poly_has_degree_one)).2)
      have w := (transcendence_flatness_framework.P.sum_family_eventually_eq K.tochart_data_structure (fun i x hx => eq_div_of_mul_eq (pow_ne_zero _ (transcendence_flatness_framework.P.eval_nonvanishing cn hg.1 hx))
        (trace_action_identity (o := o) g (m.integer_matrix_one (I (i.cast (congrArg (· + 1) h)))) hx)) variable_in_iterated_poly_has_degree_one).trans
        (transcendence_flatness_framework.P.composition_evaluation_identity K.tochart_data_structure hc ce cn (k := T.k * 1) hg.1 variable_in_iterated_poly_has_degree_one fun i => (eval_at_section_vanishing o (m.integer_matrix_one (I (i.cast (congrArg (· + 1) h))))).1)
      have w' := (eq_div_iff (pow_ne_zero _ (transcendence_flatness_framework.P.eval_nonvanishing cn hg.1 variable_in_iterated_poly_has_degree_one))).1 w
      have ex : T.k * (T.k * (T.n + 1) + 1) = ((K.N + 1) * (T.k * 1) + 1) * T.k := by rw [h]; ring
      rw [← trace_action_identity g corrected_q_module_map variable_in_iterated_poly_has_degree_one, v, ex, pow_mul, mul_assoc, ← mul_pow]
      exact congrArg (fun s => μ.val c l * s ^ T.k) w'
    obtain ⟨Y, hY, -, eval_mv_poly_map⟩ := (hc D.n D.L c (group_action_analytic_solution.polynomial_data_structure.X_subset_of_L variable_in_iterated_poly_has_degree_one)).2.2.2.2.2.1 y ((ce D c variable_in_iterated_poly_has_degree_one).1.ge hy)
    have cl := mem_closure_image (f := fun g : sq_matrix D.n ℝ => g *ᵥ c) (continuous_id.matrix_mulVec continuous_const).continuousAt
      ((el D).2.2.2.1 c variable_in_iterated_poly_has_degree_one Y ((ce D c variable_in_iterated_poly_has_degree_one).2.1.le hY))
    rw [← eval_mv_poly_map] at cl
    choose Z one_point_weighted_sum_probabilistic_independence_bounds using fun i : Fin (K.N + 1) => morphism_data_spectral_diophantine_framework.ex μ (eval_at_section_vanishing o (m.integer_matrix_one (I (i.cast (congrArg (· + 1) h)))))
    obtain ⟨W, w_of_EE_identity, w_of_WEx_identity⟩ := det_preserves_subring product_height fun i => ⟨_, eval_at_section_vanishing o (m.integer_matrix_one _), one_point_weighted_sum_probabilistic_independence_bounds i⟩
    have hG := (symplectic_family_condition D).sub_mem (eval_at_section_vanishing o corrected_q_module_map) ((symplectic_family_condition D).mul_mem ((symplectic_family_condition D).algebraMap_mem (μ.val c l)) ((symplectic_family_condition D).pow_mem
      (group_action_analytic_solution.bordered_matrix_and_killing_form.membership_preserved_on_X w_of_EE_identity fun y hy => (morphism_data_spectral_diophantine_framework.taylor_determinant one_point_weighted_sum_probabilistic_independence_bounds y hy).2.symm.trans (w_of_WEx_identity y hy).2) T.k))
    refine sub_eq_zero.1 (isClosed_singleton.closure_subset_iff.2 ?_
      (((matrix_entrywise_analytic_complex_structure_analytic_matrices.P.analytic_implies_continuous_galois_analytic_approximation K.tochart_data_structure hG.1 y hy).mono ?_).mem_closure_image cl))
    · rintro _ ⟨_, ⟨_, ⟨g, hg, rfl⟩, rfl⟩, rfl⟩
      exact sub_eq_zero.2 (special_mu_set g hg)
    · rintro _ ⟨_, ⟨g, hg, rfl⟩, rfl⟩
      exact hg.1.2.2.2 c variable_in_iterated_poly_has_degree_one
  refine ⟨μ.val c l, fun z => ?_, main⟩
  obtain ⟨I, p, -⟩ := m.derivative_injectivity (o.sec c)
  exact p (by rw [map_mul, show T.ev (o.sec c) (m.J I) = 0 from (main I c variable_in_iterated_poly_has_degree_one).trans (by rw [z, zero_mul]), mul_zero])
end fast_growing_bounds_algebraic.C.limit_integral_valuation
