import Proofs.fibonacci_growth_bounds
import Proofs.scaled_proportional_galois

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace almost_complex_lattice_automorphic.galois_analytic_division_framework.W
open MvPolynomial Set Function almost_complex_lattice_automorphic.existence_large_set almost_complex_lattice_automorphic.arithmetic_galois_representation_data Matrix
open matrix_quadratic_form_bounds (valid_params_probabilistic_independence_bounds)
open fast_growing_bounds_algebraic (vanishing_ideal_cone_geometry analytic_path_structure)
open fast_growing_bounds_algebraic.M (multiplicative_submultiplicative)
section
variable {a : galois_representation_data} {T : structure_equiv_lift} (pt : ℂˣ × a.Y ≃ T.X) (g : a.G ≃* T.G)
structure class_preserves_equivalence (Γ : Subgroup a.G) {κ : Type} [Fintype κ] (θ : κ → a.H) (𝒯 : Finset (Finset κ)) {e : ℕ} (m : T.main_structure_graded_algebra_evaluation_complex)
    (ε : m.κ ≃ (Fin (e + 1) → κ)) (s : ℂ) : Prop where
  tag_of : ∀ γ, g γ ∈ m.Γ ↔ γ ∈ Γ
  ev : s ≠ 0 ∧ ∀ y i, T.ev (pt (1, y)) (m.z i) = (∏ l, a.ev y (θ (ε i l))) * s
  deg : m.e = Fintype.card κ + 1
  Z_F_family : ∀ c, c ∈ m.χ ↔ c.degree = m.e ∧ ∃ A ∈ 𝒯, ∀ l ∈ A, ∃ i ∈ c.support, ∃ j, ε i j = l
def main_theorem_statement_polynomial_ring_hom_triangulation : Prop := ∀ Γ w (κ : Type) [Fintype κ] (θ : κ → a.H) 𝒯 e R, a.strong_group_action_data Γ w θ 𝒯 → T.k = w * (e + 1) →
  (∀ m ε, class_preserves_equivalence pt g Γ θ 𝒯 (e := e) m ε 1 → ∃ c : algebraic_closure_Q_in_C, c ≠ 0 ∧ ∀ I, multiplicative_submultiplicative m R (c • m.J I)) →
  ∃ m ε s, class_preserves_equivalence pt g Γ θ 𝒯 (e := e) m ε s ∧ (∀ I, multiplicative_submultiplicative m R (m.J I)) ∧ ∃ E : Finset algebraic_closure_Q_in_C, (∀ c ∈ E, vanishing_ideal_cone_geometry R c) ∧
    ∀ (σ : ℂ ≃+* ℂ) Λ ℛ, (∀ c ∈ E, σ c.1 = c.1) → a.structure_special_element_closure_congruence σ Λ ℛ → (∀ N, Λ N ≤ Γ) →
      (∀ y y', ℛ 1 y y' → valid_params_probabilistic_independence_bounds (fun i => σ (a.ev y (θ i))) fun i => a.ev y' (θ i)) → ∃ Φ, T.approximation_property_teichmuller_lift_congruence σ Φ ∧ (∀ i, Φ (m.z i) = m.z i) ∧
        ∀ N (A : Subgroup T.G), 0 < N → (∀ γ ∈ Λ N, g γ ∈ A) → ∀ y y' t t', ℛ N y y' →
          ∃ s : ℂˣ, T.projector_pair_structure σ Φ A (pt (t, y)) (s • pt (t', y'))
end
theorem homogeneous_component_preserves_degree_bound_polynomial_ring_hom_triangulation {κ : Type} {R : ℕ} {P : MvPolynomial κ algebraic_closure_Q_in_C} (h : analytic_path_structure R P) (j : ℕ) : analytic_path_structure R (homogeneousComponent j P) :=
  ⟨(totalDegree_le_of_support_subset fun d m => mem_support_iff.2 fun z => mem_support_iff.1 m (by
    rw [coeff_homogeneousComponent, z, ite_self])).trans h.1, fun d => by
      rw [coeff_homogeneousComponent]; split_ifs; exacts [h.2 d, fast_growing_bounds_algebraic.tower_exp_and_integral_bounds.zero_bounded_tower_exp_and_integral_bounds (fast_growing_bounds_algebraic.tower_exp_and_integral_bounds.predicate_implies_R_at_least_one (h.2 0))]⟩
namespace extended_structure_polynomial_ring_hom_triangulation
variable {a : galois_representation_data} {k e : ℕ} {S : extended_structure_polynomial_ring_hom_triangulation a k} {κ : Type} [Fintype κ] {Z : κ → a.H} {V : κ → S.F} {Γ : Subgroup a.G} {χ : Finset (κ →₀ ℕ)}
theorem coeff_preserves_kernel (r : ∀ i, S.is_valuation_weight_element (k * 1) (V i) (Z i)) (P : MvPolynomial κ algebraic_closure_Q_in_C) (j : ℕ) :
    (aeval (fun i => (r i).monomial_two_var) P).1.coeff j = aeval V (homogeneousComponent j P) := by
  induction P using MvPolynomial.induction_on' with
  | add p q u v => simp only [map_add, Subalgebra.coe_add, Polynomial.coeff_add, u, v]
  | monomial d c =>
    have h := isHomogeneous_monomial c (rfl : d.degree = _)
    rw [homogeneous_aeval_monomial r h, Polynomial.coeff_monomial, homogeneousComponent_of_mem h]
    simp only [eq_comm (a := j), apply_ite (aeval V), map_zero]
theorem ring_hom_preserves_ratio_power {I : Fin (a.n + 1) → κ} {Q : MvPolynomial κ algebraic_closure_Q_in_C} (q : Q.IsHomogeneous (k * (a.n + 1) + 1))
    (h : V (I 0) ^ (k * (a.n + 1)) * S.dot_product_eval (fun b => V (I b.succ) / V (I 0)) ^ k = aeval V Q) (n : V (I 0) ≠ 0) (n' : aeval V Q ≠ 0)
    (π : S.F →+* S.F) (c : ∀ c ∈ Q.coeffs, π (algebraMap algebraic_closure_Q_in_C _ c) = algebraMap algebraic_closure_Q_in_C _ c) (r : ∀ i l, V l ≠ 0 → π (V i / V l) = V i / V l)
    (i : κ) : π (V i) * S.twisted_discriminant π ^ k = V i := by
  replace r := fun i => r i _ n
  have e : aeval V Q = aeval (fun i => V i / V (I 0)) Q * V (I 0) ^ (k * (a.n + 1) + 1) := by
    rw [← aeval_scaled_homogeneous_subring_filter_adjoin q]; simp only [div_mul_cancel₀ _ n]
  have p : π (aeval (fun i => V i / V (I 0)) Q) = aeval (fun i => V i / V (I 0)) Q := by
    rw [aeval_def, eval₂_eq, map_sum]
    exact Finset.sum_congr rfl fun d m => by
      rw [map_mul, c _ (coeff_mem_coeffs d (mem_support_iff.1 m))]; simp only [r, map_prod, map_pow]
  have d := S.discriminant_ring_hom_identity π fun b => V (I b.succ) / V (I 0)
  simp only [r] at d
  rw [e] at h n'
  rw [pow_succ, mul_left_comm, mul_right_inj' (pow_ne_zero _ n)] at h
  have t := congrArg π h
  rw [map_mul, p, map_pow] at t
  rw [← div_mul_cancel₀ (V i) n, map_mul, r, mul_assoc]
  exact congrArg _ (mul_left_cancel₀ (left_ne_zero_of_mul n') (by rw [← mul_assoc, ← t, ← mul_pow, mul_comm (π _), ← d, h]))
variable (m : good_point_struct Z V Γ e χ)
include m
theorem good_point_struct.smul {b : algebraic_closure_Q_in_C} (index_three : b ≠ 0) : good_point_struct (fun i => Z i * algebraMap ℂ a.H b.1) (fun i => V i * algebraMap algebraic_closure_Q_in_C S.F b) Γ e χ := by
  have n : b.1 ≠ 0 := fun z => index_three (Subtype.ext z)
  have v : ∀ y f, a.ev y (f * algebraMap ℂ a.H b.1) = a.ev y f * b.1 := fun y f => by rw [map_mul, AlgHom.commutes]; rfl
  refine ⟨fun i => (m.re i).mul (S.algebra_map_mul_zero_is_kth_power b), m.op, fun i γ g => by rw [map_mul, AlgEquiv.commutes, ← mul_assoc, m.theta_specialization i γ g],
    fun j f u => ?_, m.free, m.embed_to_r_vector, fun y => (m.wz y).imp fun I h => ⟨(v _ _).trans_ne (mul_ne_zero h.1 n), ?_⟩, m.degree_eq_e,
    fun y => (m.p1 y).imp fun c h => ⟨h.1, fun i t => (v _ _).trans_ne (mul_ne_zero (h.2 i t) n)⟩, fun w c u => ?_⟩
  · obtain ⟨P, p, rfl⟩ := m.full j f u
    exact ⟨_, p.C_mul (b.1⁻¹ ^ j), by rw [aeval_scaled_homogeneous_subring_filter_adjoin (p.C_mul _), map_mul, aeval_C, mul_right_comm, ← map_pow, ← map_mul, ← mul_pow,
      inv_mul_cancel₀ n, one_pow, map_one, one_mul]⟩
  · rw [show a.taylor_determinant ((fun i => Z i * algebraMap ℂ a.H b.1) ∘ I) = algebraMap ℂ a.H b.1 ^ _ * a.taylor_determinant (Z ∘ I) from (congrArg det (Matrix.ext fun i => Fin.cases (mul_comm _ _)
      fun p => ((a.d p).leibniz _ _).trans (by rw [Derivation.map_algebraMap, smul_zero, zero_add]; rfl))).trans (det_smul _ _),
      map_mul, map_pow, AlgHom.commutes]
    exact mul_ne_zero (pow_ne_zero _ n) h.2
  obtain ⟨y, h⟩ := m.p2 w c fun j P p z => u j P p (by rw [aeval_scaled_homogeneous_subring_filter_adjoin p, z, zero_mul])
  exact ⟨((Units.mk0 _ n)⁻¹ * y.1, y.2), fun i => (h i).trans (by
    rw [v, pow_one, pow_one, mul_assoc]; exact congrArg _ ((Units.mk0 _ n).mul_inv_cancel_left _).symm)⟩
theorem good_point_struct.fixed_element_existence {E : Finset algebraic_closure_Q_in_C} (fx : ∀ π : S.F →+* S.F, (∀ c ∈ E, π (algebraMap algebraic_closure_Q_in_C _ c) = algebraMap algebraic_closure_Q_in_C _ c) →
    (∀ i l, V l ≠ 0 → π (V i / V l) = V i / V l) → ∀ i, π (V i) * S.twisted_discriminant π ^ k = V i) {σ : ℂ ≃+* ℂ} {Λ ℛ} (s : ∀ c ∈ E, σ c.1 = c.1)
    (r : a.structure_special_element_closure_congruence σ Λ ℛ) (l : ∀ N, Λ N ≤ Γ) (p : ∀ y y', ℛ 1 y y' → valid_params_probabilistic_independence_bounds (fun i => σ (a.ev y (Z i))) fun i => a.ev y' (Z i)) :
    ∃ Φ, S.T.approximation_property_teichmuller_lift_congruence σ Φ ∧ (∀ i, Φ (m.product_height.z i) = m.product_height.z i) ∧ ∀ N (A : Subgroup a.G), 0 < N → (∀ γ ∈ Λ N, γ ∈ A) → ∀ y y' : S.X,
      ℛ N y.2 y'.2 → ∃ s : ℂˣ, S.T.projector_pair_structure σ Φ A y (s • y' : S.X) := by
  have key : ∀ (σ : ℂ ≃+* ℂ) ℛ, (∀ c ∈ E, σ c.1 = c.1) → a.structure_special_element_closure_congruence σ Λ ℛ → (∀ y y', ℛ 1 y y' →
      valid_params_probabilistic_independence_bounds (fun i => σ (a.ev y (Z i))) fun i => a.ev y' (Z i)) → ∃ π : S.F →+* S.F, (∀ x, respects_quadratic_scaling σ ℛ x (π x)) ∧
        ∀ i, π (V i) * S.twisted_discriminant π ^ k = V i := fun σ ℛ s r p =>
    (exists_ring_endomorphism_satisfying_relation r).imp fun π q => ⟨q, fx π (fun c h => (relation_functional r (q _) (algebra_map_scaled_proportional c)).trans (congrArg _ (Subtype.ext (s c h)))) fun i j n =>
      have n := mt (m.re j).z.1 n
      have h := (m.re i).bounded_div_instance (m.re j) n
      relation_functional r (q _) ⟨1, one_pos, _, _, _, _, n, n, h, h, fun y y' z => (p y y' z).imp fun c z => ⟨z.1, congrFun z.2 i, congrFun z.2 j⟩⟩⟩
  obtain ⟨π, q, f⟩ := key σ ℛ s r p
  obtain ⟨π', q', f'⟩ := key σ.symm _ (fun c h => σ.symm_apply_eq.2 (s c h).symm) (with_flipped_relation r) fun y' y z =>
    (p y y' z).elim fun c z => ⟨σ.symm c⁻¹, by simp [z.1], _root_.funext fun i => ring_equiv_symm_solve z.1 (congrFun z.2 i)⟩
  refine ⟨gamma_in_level3_implies_L_property (fun x => relation_functional r (q _) (q' x).symm) (fun x => relation_functional (with_flipped_relation r) (q' _) (q x).symm)
    (lift_matrix_invariance r m q f) (lift_matrix_invariance (with_flipped_relation r) m q' f'), S.epsilon_lift_satisfies_predicate (fun _ => rfl) fun c => ⟨_, rfl, relation_functional r (q _) (algebra_map_scaled_proportional c)⟩,
    fun i => Subtype.ext (pi_fixes_component m f i), fun N A n h y y' z => ?_⟩
  obtain ⟨c, c0, d⟩ := p _ _ (((r.tot N n).2.2 _ _ z).2 1 (one_dvd N))
  have c1 := mul_ne_zero c0 y'.1.ne_zero
  exact ⟨.mk0 _ (div_ne_zero ((map_ne_zero σ).2 y.1.ne_zero) c1), fun g z' => map_submodule_by_linear r m q f (fun _ => rfl) n (l N)
    (y := y) (y' := _ • y') (c := c) z (congrFun d) ((mul_left_comm _ _ _).trans (div_mul_cancel₀ _ c1)) g fun γ o => z' γ (h γ o)⟩
omit m in
theorem refl_instance_from_structure (S : extended_structure_polynomial_ring_hom_triangulation a k) : main_theorem_statement_polynomial_ring_hom_triangulation (a := a) (T := S.T) (.refl _) (.refl _) := fun Γ w κ _ θ 𝒯 e R b hk H => by
  classical
  replace hk : k = w * (e + 1) := hk
  obtain ⟨v, u, -⟩ := S.base_three_property_automorphism_valuation_transfer b.tocartan_matrix_condition
  obtain ⟨χ, hχ⟩ : ∃ χ : Finset ((Fin (e + 1) → κ) →₀ ℕ), ∀ c, c ∈ χ ↔
      c.degree = Fintype.card κ + 1 ∧ ∃ A ∈ 𝒯, ∀ l ∈ A, ∃ i ∈ c.support, ∃ j, i j = l :=
    ⟨_, fun _ => Finset.mem_filter.trans (and_congr_left' (Finsupp.finite_of_degree_eq _).mem_toFinset)⟩
  have m := identity_map_ofReal b u hk hχ
  obtain ⟨c, c0, h⟩ := H m.product_height (.refl _) ⟨fun _ => Iff.rfl, ⟨one_ne_zero, fun y i => (eval_monomial_formula_kth_power_subalgebra_galois_action (m.re i) rfl (1, y)).trans
    (congrArg₂ (· * ·) (map_prod _ _ _) (one_pow 1))⟩, rfl, hχ⟩
  choose P p1 p2 using h
  have c1 := inv_ne_zero c0
  have c2 : c⁻¹.1 ≠ 0 := fun z => c1 (Subtype.ext z)
  have m' := m.smul c1
  have z : ∀ y (i : Fin (e + 1) → κ), a.ev y ((∏ l, θ (i l)) * algebraMap ℂ a.H c⁻¹.1) = (∏ l, a.ev y (θ (i l))) * c⁻¹.1 :=
    fun y i => by rw [map_mul, map_prod, AlgHom.commutes]; rfl
  have q := fun I => homogeneousComponent_isHomogeneous (k * (a.n + 1) + 1) (P I)
  replace p2 := fun I => ((Polynomial.coeff_smul _ _ _).trans (congrArg _ (Polynomial.coeff_monomial_same _ _))).symm.trans
    ((congrArg (fun f : S.R => f.1.coeff (k * (a.n + 1) + 1)) (p2 I)).trans (coeff_preserves_kernel m.re (P I) _))
  have two_pow_le_ack_three : ∀ I : Fin (a.n + 1) → Fin (e + 1) → κ, ((∏ l, v (I 0 l)) * algebraMap algebraic_closure_Q_in_C S.F c⁻¹) ^ (k * (a.n + 1)) * S.dot_product_eval (fun b =>
      (∏ l, v (I b.succ l)) * algebraMap algebraic_closure_Q_in_C S.F c⁻¹ / ((∏ l, v (I 0 l)) * algebraMap algebraic_closure_Q_in_C S.F c⁻¹)) ^ k =
      aeval (fun i : Fin (e + 1) → κ => (∏ l, v (i l)) * algebraMap algebraic_closure_Q_in_C S.F c⁻¹) (homogeneousComponent (k * (a.n + 1) + 1) (P I)) :=
    fun I => ((aeval_scaled_homogeneous_subring_filter_adjoin (q I) _ _).trans ((congrArg (· * _) (p2 I).symm).trans (by
      have t : algebraMap algebraic_closure_Q_in_C S.F c * algebraMap algebraic_closure_Q_in_C S.F c⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ c0, map_one]
      simp only [mul_div_mul_right _ _ (right_ne_zero_of_mul_eq_one t), Algebra.smul_def]
      rw [pow_succ', mul_mul_mul_comm, t, one_mul, mul_pow, mul_right_comm]))).symm
  obtain ⟨y⟩ := space_nonempty a
  obtain ⟨I, n, n'⟩ := m'.wz y
  replace n := mt (fun z => (congrArg (a.ev y) z).trans (map_zero _)) n
  refine ⟨m'.product_height, .refl _, c⁻¹.1, ⟨fun _ => Iff.rfl, ⟨c2, fun y i => (eval_monomial_formula_kth_power_subalgebra_galois_action (m'.re i) rfl (1, y)).trans
    ((congrArg₂ (· * ·) (z y i) (one_pow 1)).trans (mul_one _))⟩, rfl, hχ⟩, fun I => ⟨_, homogeneous_component_preserves_degree_bound_polynomial_ring_hom_triangulation (p1 I) _,
      Subtype.ext ((congrArg _ (two_pow_le_ack_three I)).trans (homogeneous_aeval_monomial m'.re (q I)).symm)⟩, _, fun x t => ?_, fun σ Λ ℛ s r l p =>
    (m'.fixed_element_existence (ring_hom_preserves_ratio_power (q I) (two_pow_le_ack_three I) (mt (m'.re _).z.2 n) ((two_pow_le_ack_three I).symm.trans_ne (mt (jacobian_determinant_nonzero_kth_power_subalgebra_galois_action m'.re n).z.2 (pow_ne_zero _ fun z =>
      n' ((congrArg _ z).trans (map_zero _)))))) s r l fun y y' t => ?_).imp fun Φ f => ⟨f.1, f.2.1, fun N A o h y y' t t' =>
        f.2.2 N A o h (t, y) (t', y')⟩⟩
  · obtain ⟨d, -, rfl⟩ := mem_coeffs_iff.1 t
    exact (homogeneous_component_preserves_degree_bound_polynomial_ring_hom_triangulation (p1 I) _).2 d
  obtain ⟨d, d0, t⟩ := p y y' t
  have abs_le_one_cases := (map_ne_zero σ).2 c2
  refine ⟨d ^ (e + 1) * c⁻¹.1 / σ c⁻¹.1, div_ne_zero (mul_ne_zero (pow_ne_zero _ d0) c2) abs_le_one_cases, _root_.funext fun i => ?_⟩
  simp only [z, Pi.smul_apply, smul_eq_mul, map_mul σ, map_prod σ, fun i => show a.ev y' (θ i) = d * σ (a.ev y (θ i)) from congrFun t i,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
  rw [mul_comm _ (σ _), ← mul_assoc, div_mul_cancel₀ _ abs_le_one_cases, mul_right_comm]
end extended_structure_polynomial_ring_hom_triangulation
end almost_complex_lattice_automorphic.galois_analytic_division_framework.W
namespace almost_complex_lattice_automorphic.galois_analytic_division_framework.W
open almost_complex_lattice_automorphic.arithmetic_galois_representation_data
theorem existence_of_triangulation_with_property (a : galois_representation_data) (k : ℕ) (c : a.admissible_subgroup_condition k) : ∃ T : structure_equiv_lift, T.k = k ∧ ∃ K : a.germ_data_structure T, main_theorem_statement_polynomial_ring_hom_triangulation K.pt K.g := by
  classical
  obtain ⟨S⟩ := nonempty_extended_structure c
  refine ⟨S.T, rfl, ⟨.refl _, .refl _, fun _ _ _ => rfl, fun γ y => ⟨S.pair_well_formed γ y, Prod.ext (mul_div_cancel _ _).symm rfl, rfl⟩,
    fun _ => Iff.rfl, ⟨fun γ => S.epsilon_lift_satisfies_predicate (fun _ => rfl) fun c => ⟨c, rfl, extended_structure_polynomial_ring_hom_triangulation.pi_fixes_algebra_map γ c⟩, rfl⟩,
    fun b => ⟨(S.r b).eval 1, fun y => (Polynomial.eval₂_at_one (a.ev y).toRingHom).symm⟩, fun A o i f m => ?_,
    fun Γ w κ _ θ 𝒯 e b hk => ?_⟩, S.refl_instance_from_structure⟩
  · obtain ⟨l, c, x, h, q, rfl⟩ := S.weight_element_decomposition_galois_invariant o m
    exact ⟨l, c, fun t => (q t).1.monomial_two_var, fun t => ⟨extended_structure_polynomial_ring_hom_triangulation.digit_weighted_with_piecewise_gamma.2 ⟨_, _, (q t).1, rfl⟩, fun γ g => Subtype.ext ((S.group_action_monomial_coefficient γ rfl).trans
      (congrArg _ ((q t).2 γ g)))⟩, fun y => (map_sum _ _ _).trans (Finset.sum_congr rfl fun t _ => (map_smul _ _ _).trans
        (congrArg _ ((extended_structure_polynomial_ring_hom_triangulation.eval_monomial_formula_kth_power_subalgebra_galois_action (q t).1 rfl (1, y)).trans ((congrArg _ (one_pow i)).trans (mul_one _))).symm))⟩
  replace hk : k = w * (e + 1) := hk
  obtain ⟨v, u, E, fx⟩ := S.base_three_property_automorphism_valuation_transfer b.tocartan_matrix_condition
  obtain ⟨χ, hχ⟩ : ∃ χ : Finset ((Fin (e + 1) → κ) →₀ ℕ), ∀ c, c ∈ χ ↔
      c.degree = Fintype.card κ + 1 ∧ ∃ A ∈ 𝒯, ∀ l ∈ A, ∃ i ∈ c.support, ∃ j, i j = l :=
    ⟨_, fun _ => Finset.mem_filter.trans (and_congr_left' (Finsupp.finite_of_degree_eq _).mem_toFinset)⟩
  have m := extended_structure_polynomial_ring_hom_triangulation.identity_map_ofReal b u hk hχ
  refine ⟨m.product_height, .refl _, fun _ => Iff.rfl, fun y i => (extended_structure_polynomial_ring_hom_triangulation.eval_monomial_formula_kth_power_subalgebra_galois_action (m.re i) rfl (1, y)).trans ((congrArg _ (one_pow 1)).trans
    ((mul_one _).trans (map_prod _ _ _))), fun A _ => A.card_le_univ.trans (Nat.le_succ _), hχ, E, fun σ Λ ℛ s r l p => ?_⟩
  have key : ∀ (σ : ℂ ≃+* ℂ) ℛ, (∀ c ∈ E, σ c.1 = c.1) → a.structure_special_element_closure_congruence σ Λ ℛ → (∀ y y', ℛ 1 y y' →
      matrix_quadratic_form_bounds.valid_params_probabilistic_independence_bounds (fun i => σ (a.ev y (θ i))) fun i => a.ev y' (θ i)) → ∃ π : S.F →+* S.F, (∀ x, extended_structure_polynomial_ring_hom_triangulation.respects_quadratic_scaling σ ℛ x (π x)) ∧
        ∀ I : Fin (e + 1) → κ, π (∏ l, v (I l)) * S.twisted_discriminant π ^ k = ∏ l, v (I l) := fun σ ℛ s r p =>
    (extended_structure_polynomial_ring_hom_triangulation.exists_ring_endomorphism_satisfying_relation r).imp fun π q => ⟨q, fun I => Eq.trans (by
      rw [congrArg (S.twisted_discriminant π ^ ·) hk]; simp [Finset.prod_mul_distrib, pow_mul]) (Finset.prod_congr rfl fun t _ => fx π
      (fun c h => (extended_structure_polynomial_ring_hom_triangulation.relation_functional r (q _) (extended_structure_polynomial_ring_hom_triangulation.algebra_map_scaled_proportional c)).trans (congrArg _ (Subtype.ext (s c h)))) (fun i j x n h => extended_structure_polynomial_ring_hom_triangulation.relation_functional r (q x)
        ⟨1, one_pos, _, _, _, _, n, n, h, h, fun y y' z => (p y y' z).imp fun c z =>
          ⟨z.1, congrFun z.2 i, congrFun z.2 j⟩⟩) (I t))⟩
  obtain ⟨π, q, f⟩ := key σ ℛ s r p
  obtain ⟨π', q', f'⟩ := key σ.symm _ (fun c h => σ.symm_apply_eq.2 (s c h).symm) (extended_structure_polynomial_ring_hom_triangulation.with_flipped_relation r) fun y' y z =>
    (p y y' z).elim fun c z => ⟨σ.symm c⁻¹, by simp [z.1], funext fun i => extended_structure_polynomial_ring_hom_triangulation.ring_equiv_symm_solve z.1 (congrFun z.2 i)⟩
  refine ⟨extended_structure_polynomial_ring_hom_triangulation.gamma_in_level3_implies_L_property (fun x => extended_structure_polynomial_ring_hom_triangulation.relation_functional r (q _) (q' x).symm) (fun x => extended_structure_polynomial_ring_hom_triangulation.relation_functional (extended_structure_polynomial_ring_hom_triangulation.with_flipped_relation r) (q' _) (q x).symm)
    (extended_structure_polynomial_ring_hom_triangulation.lift_matrix_invariance r m q f) (extended_structure_polynomial_ring_hom_triangulation.lift_matrix_invariance (extended_structure_polynomial_ring_hom_triangulation.with_flipped_relation r) m q' f'), S.epsilon_lift_satisfies_predicate (fun _ => rfl) fun c => ⟨_, rfl, extended_structure_polynomial_ring_hom_triangulation.relation_functional r (q _) (extended_structure_polynomial_ring_hom_triangulation.algebra_map_scaled_proportional c)⟩,
    fun i => Subtype.ext (extended_structure_polynomial_ring_hom_triangulation.pi_fixes_component m f i), fun N A n h y y' t t' z => ?_⟩
  obtain ⟨c, c0, d⟩ := p y y' (((r.tot N n).2.2 y y' z).2 1 (one_dvd N))
  have c1 := mul_ne_zero (pow_ne_zero (e + 1) c0) t'.ne_zero
  refine ⟨.mk0 _ (div_ne_zero ((map_ne_zero σ).2 t.ne_zero) c1), fun g z' => extended_structure_polynomial_ring_hom_triangulation.map_submodule_by_linear r m q f (fun _ => rfl) n (l N)
    (y := (t, y)) (c := c ^ (e + 1)) z (fun I => ?_) ((mul_left_comm _ _ _).trans (div_mul_cancel₀ _ c1)) g
    fun γ o => z' γ (h γ o)⟩
  show a.ev y' _ = _ * σ (a.ev y _)
  simp [fun i => show a.ev y' (θ i) = c * σ (a.ev y (θ i)) from congrFun d i, Finset.prod_mul_distrib]

end almost_complex_lattice_automorphic.galois_analytic_division_framework.W
