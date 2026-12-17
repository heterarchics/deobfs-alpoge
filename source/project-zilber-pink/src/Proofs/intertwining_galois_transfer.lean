import Proofs.lattice_inverse_pair
import Proofs.filtration_integral_dependence
import Proofs.distinguished_set_properties

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace almost_complex_lattice_automorphic.galois_analytic_division_framework.G
open Matrix Complex MvPolynomial almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices.P
open matrix_quadratic_form_bounds (valid_params_probabilistic_independence_bounds)
open almost_complex_lattice_automorphic.group_action_analytic_solution (chart_data_structure)
open matrix_degree_bounded (multiplier_structure transpose_2 le_pow_base_bound map_int_to_rat)
variable {D D' : data_bundle_almost_complex_lattice_automorphic} {α : Matrix (Fin D'.n) (Fin D.n) ℚ} {β : Matrix (Fin D.n) (Fin D'.n) ℚ} {M N w : ℕ} {j : vec_2 D.n ℝ → ℂ}
  {f : vec_2 D'.n ℝ → ℂ} {F : theta_submodule D}

structure intertwining_matrix_structure_galois_transfer_and_transition_matrices (α : Matrix (Fin D'.n) (Fin D.n) ℚ) (j : vec_2 D.n ℝ → ℂ) : Prop where
  (m : j ∈ D.tempered_analytic_functions) (inverse_right_mul_eq_one : j⁻¹ ∈ D.tempered_analytic_functions) (nz : ∀ y ∈ D.X, j y ≠ 0)
  cocycle_property : ∀ g g', D.matroid_isomorphism D g → D'.matroid_isomorphism D' g' → α * g = g' * α → ∀ y ∈ D.X, D'.twisted_determinant (le_pow_base_bound g') (transpose_2 α y) * j y = j (transpose_2 g y) * D.twisted_determinant (le_pow_base_bound g) y
  wr : ∀ (c : chart_data_structure D) (c' : chart_data_structure D'), ∃ (e : c'.N + 1 = c.N + 1) (s : ℂ), s ≠ 0 ∧ ∀ f, (∀ i, f i ∈ D'.tempered_analytic_functions) → ∀ y ∈ D.X,
    transfer_structure_congruence.taylor_determinant c (fun i x => f i (transpose_2 α x)) y * j y = s * transfer_structure_congruence.taylor_determinant c' (f ∘ Fin.cast e) (transpose_2 α y)
variable (α j) in
def transcendental_witness (w : ℕ) (f : vec_2 D'.n ℝ → ℂ) (F : theta_submodule D) : Prop := ∀ y : D.X, F.1 y = f (transpose_2 α y.1) * (j y)⁻¹ ^ w
theorem ext {F G : theta_submodule D} (h : ∀ y, ev y F = ev y G) : F = G := Subtype.ext (funext h)
theorem tensor_factorization_of_related_vectors {κ : Type} {a b : κ → ℂ} (h : valid_params_probabilistic_independence_bounds a b) {s t : ℂ} (s0 : s ≠ 0) (t0 : t ≠ 0) : valid_params_probabilistic_independence_bounds (fun i => a i * s) fun i => b i * t := by
  obtain ⟨r, height_zero_real, rfl⟩ := h
  exact ⟨r * t / s, div_ne_zero (mul_ne_zero height_zero_real t0) s0, funext fun i => by simp only [Pi.smul_apply, smul_eq_mul]; field_simp⟩
theorem integrality_transfer_through_injective_map {W E s t a l : ℂ} {n : ℕ} (k : W ^ w = a * E) (e : s = t ^ w * a) :
    E * (s * l ^ w) ^ (n * w + 1) = ((s * l ^ w) ^ n * (t * W * l)) ^ w := by
  rw [mul_pow _ (t * W * l), mul_pow _ l, mul_pow t, k, ← mul_assoc _ a, ← e, pow_succ, pow_mul]
  ring
theorem permutation_nonvanishing (a : galois_representation_data) {y : a.Y} {f : Fin (a.n + 1) → a.H} (h : a.ev y (a.taylor_determinant f) ≠ 0) :
    ∃ σ : Fin (a.n + 1) → Fin (a.n + 1), a.ev y (f (σ 0) * a.taylor_determinant (f ∘ σ)) ≠ 0 := by
  obtain ⟨i, k⟩ := not_forall.1 fun z : ∀ i, a.ev y (f i) = 0 => h (((a.ev y).map_det _).trans (det_eq_zero_of_column_eq_zero 0 z))
  refine ⟨Equiv.swap 0 i, ?_⟩
  rw [Equiv.swap_apply_left, show a.taylor_determinant (f ∘ Equiv.swap 0 i) = _ * a.taylor_determinant f from det_permute (Equiv.swap 0 i)
    (of fun i => Fin.cons (f i) fun p => a.d p (f i) : Matrix (Fin (a.n + 1)) (Fin (a.n + 1)) a.H), map_mul, map_mul, map_intCast]
  exact mul_ne_zero k (mul_ne_zero (Int.cast_ne_zero.2 (Units.ne_zero _)) h)
variable (c : chart_data_structure D) (Y : good_element_structure_graded_factorization_step) (reflection_fixes_v : analytic_division_lemma) (h : matrix_inverse_pair D D' α β) (J : intertwining_matrix_structure_galois_transfer_and_transition_matrices α j)
theorem equivariance_characterization (g : exists_renaming_subgroup D) : (exists_decomposition c Y reflection_fixes_v).j g ^ w * (exists_decomposition c Y reflection_fixes_v).π g F = F ↔ ∀ y : D.X, F.1 (g • y) = D.twisted_determinant (le_pow_base_bound g.1.1) y ^ w * F.1 y := by
  have : ∀ y : D.X, ev (g • y) ((ideal_map_preservation c Y g).det ^ w * polynomial_nat_bounded_by_power c Y g⁻¹ F) = D.twisted_determinant (le_pow_base_bound g.1.1) y ^ w * F.1 y := fun y => by
    rw [map_mul, map_pow, determinant_eval_identity]; exact congrArg (_ * F.1 ·) (inv_smul_smul g y)
  exact ⟨fun e y => (congrArg (ev (g • y)) e).symm.trans (this y), fun e => ext ((MulAction.surjective g).forall.2 fun y =>
    (this y).trans (e y).symm)⟩
theorem evaluation_computation (f : Fin (c.N + 1) → theta_submodule D) (y : D.X) : ev y ((exists_decomposition c Y reflection_fixes_v).taylor_determinant f) = transfer_structure_congruence.taylor_determinant c (fun i => block_embed (f i).1) y :=
  ((ev y).map_det _).trans (congrArg det (Matrix.ext fun i => Fin.cases (extend_by_zero_on_subtype (f i).1 y.2).symm fun _ => rfl))
include h
theorem surjectivity_alpha {x} (m : x ∈ D'.X) : ∃ y : D.X, transpose_2 α y.1 = x := ⟨⟨transpose_2 β x, h.2.1.2 x m⟩, h.symm.make_tuple x⟩
theorem inj {y y' : D.X} (e : transpose_2 α y.1 = transpose_2 α y'.1) : y = y' := Subtype.ext ((h.make_tuple _).symm.trans ((congrArg _ e).trans (h.make_tuple _)))
theorem meet_with_conjugate_is_open (p : 0 < M) : h.OpSubgroupStructure M ∈ (exists_decomposition c Y reflection_fixes_v).Op := conjugation_refl.co_y_x_fixed_by_l_and_pm h p
theorem operator_dominance {A} (o : A ∈ (exists_decomposition c Y reflection_fixes_v).Op) (M : ℕ) : ∃ N, 0 < N ∧ h.OpSubgroupStructure (M * N) ≤ A :=
  let ⟨_, p, l⟩ := o; (h.co_y_x_fixed_by_l_and_pm conjugation_refl p).imp fun N k => ⟨k.1, (h.le (dvd_mul_left N M)).trans (k.2.trans l)⟩
include Y J
theorem existence_twisted_element (m : f ∈ D'.tempered_analytic_functions) (w : ℕ) : ∃ F, transcendental_witness α j w f F := ⟨mk ((symplectic_family_condition D).mul_mem (pullback_preserves_function_class_galois_transfer_and_transition_matrices (Y.matrix_entry_bound_conjTranspose D).choose (Y.matrix_entry_bound_conjTranspose D').choose Y.hc Y.ce h.1 m)
  ((symplectic_family_condition D).pow_mem J.inverse_right_mul_eq_one w)), fun _ => rfl⟩
theorem exists_function_satisfying_condition (F : theta_submodule D) (w : ℕ) : ∃ f ∈ D'.tempered_analytic_functions, transcendental_witness α j w f F := ⟨_, pullback_preserves_function_class_galois_transfer_and_transition_matrices (Y.matrix_entry_bound_conjTranspose D').choose (Y.matrix_entry_bound_conjTranspose D).choose Y.hc Y.ce h.2.1
  ((symplectic_family_condition D).mul_mem (action_membership F) ((symplectic_family_condition D).pow_mem J.m w)), fun y => by
    simp only [h.make_tuple, Pi.mul_apply, Pi.pow_apply, extend_by_zero_on_subtype _ y.2, inv_pow, mul_inv_cancel_right₀ (pow_ne_zero w (J.nz _ y.2))]⟩
theorem measure_m_equals_opaque_constant (p : transcendental_witness α j w f F) (γ : D'.tag_of 1) : (exists_decomposition c Y reflection_fixes_v).j (h.lam γ) ^ w * (exists_decomposition c Y reflection_fixes_v).π (h.lam γ) F = F ↔
    ∀ x ∈ D'.X, f (multiplicative_action_instance γ.1 x) = D'.twisted_determinant (integer_cast_bound_at_level D' γ.1) x ^ w * f x := by
  have : ∀ y : D.X, F.1 (h.lam γ • y) = D.twisted_determinant (le_pow_base_bound (h.lam γ).1.1) y ^ w * F.1 y ↔
      f (multiplicative_action_instance γ.1 (transpose_2 α y.1)) = D'.twisted_determinant (integer_cast_bound_at_level D' γ.1) (transpose_2 α y.1) ^ w * f (transpose_2 α y.1) := fun y => by
    have e : D'.twisted_determinant (le_pow_base_bound (map_int_to_rat γ.1.1)) _ * _ = j (h.lam γ • y).1 * _ := J.cocycle_property _ _ (automorphism_is_inverse_pair _).lift_map_ring_equiv_compat (group_element_gives_hom γ.2) (h.conjugation_hom_eq_iff.1 rfl) _ y.2
    rw [p, p, h.conjugation_action_compat, show integer_cast_bound_at_level D' γ.1 = le_pow_base_bound (map_int_to_rat γ.1.1) from Matrix.ext fun _ _ => (Rat.cast_intCast _).symm,
      (eq_mul_inv_iff_mul_eq₀ (J.nz _ y.2)).2 e, inv_pow, mul_inv_eq_iff_eq_mul₀ (pow_ne_zero w (J.nz _ (h.lam γ • y).2))]
    exact Eq.congr_right (by ring)
  exact (equivariance_characterization c Y reflection_fixes_v _).trans ⟨fun e x m => (surjectivity_alpha h m).elim fun y k => k ▸ (this y).1 (e y), fun e y => (this y).2 (e _ (h.1.2 _ y.2))⟩
theorem equivalence_galois_transfer_and_transition_matrices (m : f ∈ D'.tempered_analytic_functions) (p : transcendental_witness α j w f F) : (exists_decomposition c Y reflection_fixes_v).symplectic_change_of_basis (h.OpSubgroupStructure N) w F ↔ D'.symplectic_change_of_basis N w f :=
  ⟨fun e => ⟨m, fun γ a => (measure_m_equals_opaque_constant c Y reflection_fixes_v h J p ⟨γ, transfer_structure_congruence.set_antitone_in_M (one_dvd N) a⟩).1 (e _ ⟨_, a, rfl⟩)⟩,
    fun e _ ⟨γ, a, k⟩ => k ▸ (measure_m_equals_opaque_constant c Y reflection_fixes_v h J p γ).2 (e.2 γ a)⟩
theorem approximation_main_estimate (C : D'.galois_descent_data_approximation_admissibility) (p : 0 < M) (d : 3 ∣ M) (wt : good_tuple_structure_polynomial_representation_and_determinant_solvers.p_adic_condition D' M (C.θ M) w) : ∃ (s : ℂ) (θ : Fin (C.r M) → theta_submodule D), s ≠ 0 ∧
    (∀ y i, ev y (θ i) = C.θ M (transpose_2 α y.1) i * (s * (j y)⁻¹ ^ w)) ∧ (exists_decomposition c Y reflection_fixes_v).strong_group_action_data (h.OpSubgroupStructure M) w θ (C.𝒯 M) := by
  obtain ⟨c', -⟩ := Y.matrix_entry_bound_conjTranspose D'
  obtain ⟨e, t, t0, W⟩ := J.wr c c'
  obtain ⟨a, a0, theta_power_homogeneous_poly⟩ := transcendence_flatness_framework.P.theta_power_homogeneous_poly c' Y.a2 L.field_property_instance Y.le_H_plus_one_times_pi Y.field_special_element_in_closure Y.combined_symplectic_specialization_result Y.wo Y.wz Y.disjoint_complement_and_subgroup Y.pc Y.hk p d wt
  have B := (C.base M p d).1
  obtain ⟨s, hs⟩ : ∃ s, s = t ^ w * a := ⟨_, rfl⟩
  have s0 : s ≠ 0 := hs ▸ mul_ne_zero (pow_ne_zero w t0) a0
  choose θ hθ using fun i => existence_twisted_element Y h J ((symplectic_family_condition D').mul_mem (B.jet_implies i) ((symplectic_family_condition D').algebraMap_mem s)) w
  replace hθ : ∀ y i, ev y (θ i) = C.θ M (transpose_2 α y.1) i * (s * (j y)⁻¹ ^ w) := fun y i => (hθ i y).trans (mul_assoc _ _ _)
  have p_adic_prime_nonzero : ∀ y : D.X, s * (j y)⁻¹ ^ w ≠ 0 := fun y => mul_ne_zero s0 (pow_ne_zero w (inv_ne_zero (J.nz _ y.2)))
  have volume_bound_measure : ∀ {i} {P : MvPolynomial _ ℂ}, P.IsHomogeneous i → ∀ y, aeval (fun l => ev y (θ l)) P =
      eval (C.θ M (transpose_2 α y.1)) P * (s * (j y)⁻¹ ^ w) ^ i := fun k y => by simp only [hθ]; exact lie_adjugation_intertwining.scaled_convexity_bound.submatrix_2 k _ _
  have wr : ∀ (I : Fin (c.N + 1) → _) y, ev y ((exists_decomposition c Y reflection_fixes_v).taylor_determinant (θ ∘ I)) = (s * (j y)⁻¹ ^ w) ^ (c.N + 1) *
      (t * transfer_structure_congruence.taylor_determinant c' (fun i x => C.θ M x (I (Fin.cast e i))) (transpose_2 α y.1) * (j y)⁻¹) := fun I y => by
    refine (evaluation_computation c Y reflection_fixes_v (θ ∘ I) y).trans ((transcendence_flatness_framework.P.sum_family_eventually_eq c (F' := fun i x => s * (j x)⁻¹ ^ w * C.θ M (transpose_2 α x) (I i)) (fun i x m =>
      (extend_by_zero_on_subtype _ m).trans ((hθ ⟨x, m⟩ (I i)).trans (mul_comm _ _))) y.2).trans ?_)
    exact (transcendence_flatness_framework.P.scalar_factor_pulls_from_vandermonde c Y.hc Y.ce Y.cn y.2 ((symplectic_family_condition D).mul_mem ((symplectic_family_condition D).algebraMap_mem s) ((symplectic_family_condition D).pow_mem J.inverse_right_mul_eq_one w)).1 fun i =>
      (pullback_preserves_function_class_galois_transfer_and_transition_matrices c c' Y.hc Y.ce h.1 (B.jet_implies (I i))).1).trans (congrArg _ ((eq_mul_inv_iff_mul_eq₀ (J.nz _ y.2)).2
        (W (fun i x => C.θ M x (I i)) (fun i => B.jet_implies (I i)) _ y.2)))
  have X := fun y : D.X => h.1.2 _ y.2
  refine ⟨s, θ, s0, hθ, ⟨⟨meet_with_conjugate_is_open c Y reflection_fixes_v h p, wt.1⟩, fun i F => ⟨fun k => ?_, ?_⟩, fun y m i l => ?_, fun I => ?_, fun y => ?_⟩,
    fun A o => ?_, ?_, fun A l y y' n => ?_, fun y _ z => B.model.ne _ (X y) (funext fun i => (mul_eq_zero_iff_right (p_adic_prime_nonzero y)).1
      ((hθ y i).symm.trans (congrFun z i))), fun y _ => (B.model.Z_F_family _ (X y)).imp fun T k => ⟨k.1, Finset.prod_ne_zero_iff.2 fun i m =>
        (hθ y i).trans_ne (mul_ne_zero (Finset.prod_ne_zero_iff.1 k.2 i m) (p_adic_prime_nonzero y))⟩, fun x u v z => ?_⟩
  · obtain ⟨f, m, q⟩ := exists_function_satisfying_condition Y h J F (w * i)
    obtain ⟨P, b, k⟩ := (wt.2 i f).1 ((equivalence_galois_transfer_and_transition_matrices c Y reflection_fixes_v h J m q).1 k)
    refine ⟨_, b.C_mul (s⁻¹ ^ i), ext fun y => (q y).trans (.symm ((comp_aeval_apply θ (ev y) _).trans ((volume_bound_measure (b.C_mul _) y).trans ?_)))⟩
    rw [map_mul, eval_C, k (transpose_2 α y.1) (X y), mul_pow, pow_mul, mul_comm (_ ^ i), mul_assoc, inv_pow, inv_mul_cancel_left₀ (pow_ne_zero i s0)]
  · rintro ⟨P, b, rfl⟩
    have k := (wt.2 i _).2 ⟨_, b.C_mul (s ^ i), fun _ _ => rfl⟩
    exact (equivalence_galois_transfer_and_transition_matrices c Y reflection_fixes_v h J k.1 fun y => (comp_aeval_apply θ (ev y) P).trans ((volume_bound_measure b y).trans (by rw [map_mul, eval_C]; ring))).2 k
  · exact ((congrArg₂ (· / ·) (hθ y i) (hθ y l)).trans (mul_div_mul_right _ _ (p_adic_prime_nonzero y))).symm.subst (motive := (· ∈ arithmetic_galois_representation_data.algebraic_closure_Q_in_C))
      (transfer_structure_congruence.matroid_structure_entropy_decomposition_determinant_4.ratio_of_theta_values_in_field Y.a2 Y.field_special_element_in_closure Y.combined_symplectic_specialization_result C p d (hom_preserves_lattice_property Y h.lift_map_ring_equiv_compat m) i l)
  · obtain ⟨Q, q_bracket_bound, pm_identity, ev_negation_identity⟩ := theta_power_homogeneous_poly fun i => I (Fin.cast e i)
    obtain ⟨Q, rfl⟩ := mem_range_map_iff_coeffs_subset (f := algebraMap arithmetic_galois_representation_data.algebraic_closure_Q_in_C ℂ).2 fun x (m : x ∈ Q.coeffs) =>
      let ⟨ν, _, k⟩ := mem_coeffs_iff.1 m; ⟨⟨_, mem_algebraicClosure_iff.2 (pm_identity ν)⟩, k.symm⟩
    rw [e] at q_bracket_bound
    refine ⟨Q, q_bracket_bound.of_map (algebraMap arithmetic_galois_representation_data.algebraic_closure_Q_in_C ℂ).injective, ext fun y => (map_pow (ev y) _ w).trans ((congrArg (· ^ w) (wr I y)).trans
      (.symm ((comp_aeval_apply θ (ev y) _).trans ((volume_bound_measure q_bracket_bound y).trans ?_))))⟩
    exact integrality_transfer_through_injective_map (ev_negation_identity (transpose_2 α y.1) (X y)) hs
  · obtain ⟨I, k⟩ := (Y.wz D' M _ _ _ p d B c' _ (X y)).2
    exact (permutation_nonvanishing (exists_decomposition c Y reflection_fixes_v) (f := θ ∘ I ∘ Fin.cast e.symm) ((wr _ y).trans_ne (mul_ne_zero (pow_ne_zero _ (p_adic_prime_nonzero y)) (mul_ne_zero
      (mul_ne_zero t0 k) (inv_ne_zero (J.nz _ y.2)))))).elim fun σ k => ⟨(I ∘ Fin.cast e.symm) ∘ σ, k⟩
  · obtain ⟨N, q, l⟩ := operator_dominance c Y reflection_fixes_v h o 1
    have := ((Y.fintype_index D').1 _ (mul_pos one_pos q)).2
    have := Subgroup.finiteIndex_of_le (Subgroup.map_le_iff_le_comap.1 l)
    exact (Subgroup.relIndex_comap _ h.lam _).symm.trans_ne Subgroup.FiniteIndex.index_ne_zero
  · rintro _ ⟨γ, m, rfl⟩ y k
    rw [show γ = 1 from Subtype.ext (Y.fderiv_re_eq_mul_re D' γ (transfer_structure_congruence.set_antitone_in_M d m) _ (X y) ((h.conjugation_action_compat γ y).symm.trans (congrArg (transpose_2 α ·.1) k)))]
    exact h.lam.map_one
  · obtain ⟨b, -, embed_to_r_vector⟩ := Y.embed_to_r_vector D' ((Subgroup.comap h.lam A).map (D'.tag_of 1).subtype) (Subgroup.map_subtype_le _)
    obtain ⟨f, ⟨k, u⟩, f1, f_i_nonzero⟩ := embed_to_r_vector _ (X y') {transpose_2 α y.1} (Set.singleton_subset_iff.2 (X y)) (Set.finite_singleton _) (by
      rintro ⟨_, ⟨γ, m, rfl⟩, _, rfl, z⟩
      exact n _ m (inj h (z.trans (h.conjugation_action_compat γ y).symm)))
    obtain ⟨F, q⟩ := existence_twisted_element Y h J (b ⟨k, u⟩) k
    refine ⟨k, F, fun g m => ?_, (q y').trans_ne (mul_ne_zero f1 (pow_ne_zero k (inv_ne_zero (J.nz _ y'.2)))),
      (q y).trans (mul_eq_zero_of_left (f_i_nonzero _ rfl) _)⟩
    obtain ⟨γ, -, rfl⟩ := l m
    exact (measure_m_equals_opaque_constant c Y reflection_fixes_v h J q γ).2 (u.2.1 γ ⟨γ, m, rfl⟩)
  obtain ⟨τ, m, k⟩ := B.model.image x u v fun k P b n => z k P b fun y _ => (volume_bound_measure b y).trans (mul_eq_zero_of_left (n _ (X y)) _)
  obtain ⟨y, rfl⟩ := surjectivity_alpha h m
  have := tensor_factorization_of_related_vectors k (p_adic_prime_nonzero y) one_ne_zero
  simp only [mul_one, ← hθ] at this
  exact ⟨y, trivial, this⟩
theorem co_y_x_fixed_by_l_and_pm (C : D'.galois_descent_data_approximation_admissibility) (A) (o : A ∈ (exists_decomposition c Y reflection_fixes_v).Op) : (∃ Γ ≤ A, ∃ (w r : ℕ) (θ : Fin r → theta_submodule D), (exists_decomposition c Y reflection_fixes_v).cartan_matrix_condition Γ w θ) ∧
    ∀ w (f : Option (Fin (c.N + 1)) → theta_submodule D), (∀ o, (exists_decomposition c Y reflection_fixes_v).symplectic_change_of_basis A w (f o)) →
      ∃ (i : ℕ) (P : MvPolynomial _ ℂ), P ≠ 0 ∧ P.IsHomogeneous i ∧ aeval f P = 0 := by
  obtain ⟨N, q, l⟩ := operator_dominance c Y reflection_fixes_v h o 3
  have p := mul_pos three_pos q
  have B := (C.base _ p (dvd_mul_right 3 N)).1
  obtain ⟨w, wt⟩ := B.full
  obtain ⟨_, θ, -, -, m⟩ := approximation_main_estimate c Y reflection_fixes_v h J C p (dvd_mul_right 3 N) wt
  refine ⟨⟨_, l, w, _, θ, m.tocartan_matrix_condition⟩, fun w F k => ?_⟩
  choose f f1 f2 using fun o => exists_function_satisfying_condition Y h J (F o) w
  obtain ⟨c', -⟩ := Y.matrix_entry_bound_conjTranspose D'
  obtain ⟨P, P0, z⟩ := transfer_structure_congruence.polynomial_vanishing_transfer.rel Y.sl Y.du p (dvd_mul_right 3 N) ((Y.wz D' _ _ _ _ p (dvd_mul_right 3 N) B c' _ zero_mem_V).1.symm.trans
    (Nat.succ.inj (J.wr c c').1)) fun o => (equivalence_galois_transfer_and_transition_matrices c Y reflection_fixes_v h J (f1 o) (f2 o)).1 fun g m => k o g (l m)
  obtain ⟨i, -, n⟩ := Finset.exists_ne_zero_of_sum_ne_zero ((sum_homogeneousComponent P).trans_ne P0)
  refine ⟨i, _, n, homogeneousComponent_isHomogeneous i P, ext fun y => (comp_aeval_apply F (ev y) _).trans ((lie_adjugation_intertwining.scaled_convexity_bound.co _ P i).symm.trans
    (congrArg (·.coeff i) (Polynomial.funext (q := 0) fun s => (comp_aeval_apply _ (Polynomial.aeval s) P).trans (.trans
      (congrArg (aeval · P) (funext fun o => ?_)) ((z _ (h.1.2 _ y.2) (s * (j y)⁻¹ ^ w)).trans Polynomial.eval_zero.symm)))))⟩
  rw [map_mul, Polynomial.aeval_C, Polynomial.aeval_X, mul_comm, mul_assoc, mul_comm _ (f o _)]
  exact congrArg _ (f2 o y)
theorem property_under_scaling (C : D'.galois_descent_data_approximation_admissibility) (p : 0 < M) (d : 3 ∣ M) {σ x x' u} (m : C.is_Galois_equivariant_pair σ x x' u) :
    (exists_decomposition c Y reflection_fixes_v).structure_special_element_closure_congruence σ (fun N => h.OpSubgroupStructure (M * N)) fun N (y y' : D.X) => C.transfer_relation_at_N σ u (M * N) (transpose_2 α y.1) (transpose_2 α y'.1) := by
  obtain ⟨⟨u', -, m', inv_apply_2⟩, -, -, galois_division_valuation⟩ := transfer_structure_congruence.zero_ring_subsingleton D' (transfer_structure_congruence.transfer_from_class C) σ x x' u m
  have t : ∀ {σ x x' u}, C.is_Galois_equivariant_pair σ x x' u → ∀ N, 0 < N → ∀ y : D.X, ∃ y' : D.X, C.transfer_relation_at_N σ u (M * N) (transpose_2 α y.1) (transpose_2 α y'.1) :=
    fun m N q y => by
      obtain ⟨z, v, k⟩ := ((C.lin _ _ _ _ _ (mul_pos p q) (d.mul_right N) m).choose_spec.2 _ (h.1.2 _ y.2)).1
      obtain ⟨y', rfl⟩ := surjectivity_alpha h (C.wf _ _ _ _ k.1).2.1
      exact ⟨y', v, k⟩
  have cm : ∀ {σ v} {y y' : D.X}, C.is_Galois_equivariant_pair σ (transpose_2 α y.1) (transpose_2 α y'.1) v → D.matrix_entrywise_bounded_analytic y → D.matrix_entrywise_bounded_analytic y' := fun {_ _ _ y'} k a =>
    (h.make_tuple y'.1).subst (motive := D.matrix_entrywise_bounded_analytic) (hom_preserves_lattice_property Y h.symm.lift_map_ring_equiv_compat (Y.combined_symplectic_specialization_result D' C _ _ _ _ k (hom_preserves_lattice_property Y h.lift_map_ring_equiv_compat a)).1)
  refine ⟨fun A o => operator_dominance c Y reflection_fixes_v h o M, fun N q => ⟨t m N q, fun y' => (t m' N q y').imp fun y => (inv_apply_2 _ (mul_pos p q) _ _).2,
    fun y y' k => ⟨⟨cm k.choose_spec.1, cm (C.inv _ _ _ _ k.choose_spec.1).choose_spec.1⟩, fun L l =>
      (galois_division_valuation _ _ _ (mul_pos p q) (d.mul_right N) k).1 _ (mul_dvd_mul_left M l)⟩⟩, fun N q => ?_⟩
  obtain ⟨w, wt⟩ := (C.base _ (mul_pos p q) (d.mul_right N)).1.full
  obtain ⟨s, θ, s0, e, b⟩ := approximation_main_estimate c Y reflection_fixes_v h J C (mul_pos p q) (d.mul_right N) wt
  obtain ⟨B, e_base_sequence, k⟩ := C.lin _ _ _ _ _ (mul_pos p q) (d.mul_right N) m
  refine ⟨w, _, θ, B, b.tocartan_matrix_condition, e_base_sequence, fun (y y' : D.X) ⟨v, a⟩ => ?_⟩
  have p_adic_prime_nonzero : ∀ y : D.X, s * (j y)⁻¹ ^ w ≠ 0 := fun y => mul_ne_zero s0 (pow_ne_zero w (inv_ne_zero (J.nz _ y.2)))
  have := tensor_factorization_of_related_vectors ((k (transpose_2 α y.1) (h.1.2 _ y.2)).2 _ v a.1 a.2) ((map_ne_zero σ).2 (p_adic_prime_nonzero y)) (p_adic_prime_nonzero y')
  simp only [← map_mul, mulVec, dotProduct, Finset.sum_mul, mul_assoc _ (C.θ _ _ _), ← e] at this
  exact this

end almost_complex_lattice_automorphic.galois_analytic_division_framework.G
