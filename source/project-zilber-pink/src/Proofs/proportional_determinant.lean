import Proofs.polynomial_growth_subring
import Proofs.exponential_decay_covering
import Proofs.bounded_lattice_approximation_2

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.derivation_basis_structure.is_eisenstein_conjugate
open Set almost_complex_lattice_automorphic.good_tuple_structure_polynomial_representation_and_determinant_solvers MvPolynomial
open matrix_quadratic_form_bounds (valid_params_probabilistic_independence_bounds)
open almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices (integer_cast_bound_at_level shift_le_out inner_product_of_Z_up)
section
variable {ι Q : Type} [Fintype ι] [Fintype Q] {w w' : Q → ι → ℂ}
def product_sum_eval (w : Q → ι → ℂ) (a : ι → Fin (Fintype.card Q + 1)) : ℂ := ∏ q, ∑ i, ((a i : ℕ) : ℂ) * w q i
theorem approx_const {M : Type} [CommMonoid M] (x : M) : x ^ Fintype.card Q = ∏ _ : Q, x := (Finset.prod_const x).symm
theorem scaled_product_sum {s : ℂ} (h : product_sum_eval w' = s • product_sum_eval w) (a : ι → ℂ) : ∏ q, ∑ i, a i * w' q i = s * ∏ q, ∑ i, a i * w q i := by
  classical
  have H : ∀ w : Q → ι → ℂ, (∏ q, ∑ i, C (w q i) * X i : MvPolynomial ι ℂ).IsHomogeneous (Fintype.card Q) := fun w => by
    simpa using IsHomogeneous.prod Finset.univ (fun q => ∑ i, C (w q i) * X i) (fun _ => 1) fun q _ =>
      IsHomogeneous.sum _ _ _ fun i _ => isHomogeneous_C_mul_X _ _
  have := eq_zero_of_eval_zero_at_prod_finset ((∏ q, ∑ i, C (w' q i) * X i) - C s * ∏ q, ∑ i, C (w q i) * X i : MvPolynomial ι ℂ)
    (fun _ => Finset.univ.image (Nat.cast ∘ Fin.val (n := Fintype.card Q + 1))) (fun i => by
    rw [Finset.card_image_of_injective _ (Nat.cast_injective.comp Fin.val_injective), Finset.card_fin]
    exact Nat.lt_succ_of_le ((degreeOf_le_totalDegree _ i).trans ((H w').sub ((H w).C_mul s)).totalDegree_le)) fun x u => by
    choose a _ e using fun i => Finset.mem_image.1 (u i)
    simpa [product_sum_eval, ← e, mul_comm, sub_eq_zero] using congrFun h a
  simpa [mul_comm, sub_eq_zero] using congrArg (eval a) this
theorem volume_bound_measure (H : Submodule ℂ (ι → ℂ)) (h : ∀ a ∈ H, ∏ q, ∑ i, a i * w q i = 0) : ∃ q, ∀ a ∈ H, ∑ i, a i * w q i = 0 := by
  obtain ⟨q, e⟩ := Subspace.exists_eq_top_of_iUnion_eq_univ (p := fun q => (Fintype.linearCombination ℂ (w q) ∘ₗ H.subtype).ker)
    (eq_univ_of_forall fun a => mem_iUnion.2 ((Finset.prod_eq_zero_iff.1 (h a a.2)).imp fun _ u => u.2))
  exact ⟨q, fun a u => e.ge (x := ⟨a, u⟩) trivial⟩
theorem all_nonzero_implies_det_nonzero (h : ∀ q, w q ≠ 0) : product_sum_eval w ≠ 0 := fun z => by
  classical
  obtain ⟨q, e⟩ := volume_bound_measure (w := w) ⊤ fun a _ => (scaled_product_sum (s := 0) (w := w) (by rw [z, smul_zero]) a).trans (zero_mul _)
  exact h q (funext fun i => by simpa [Pi.single_apply] using e (Pi.single i 1) trivial)
theorem orthogonality_transfer_transcendence_degree_bounds_5 (h : ∀ q, w q ≠ 0) (q₀ : Q) (h' : w' q₀ ≠ 0) (p : valid_params_probabilistic_independence_bounds (product_sum_eval w) (product_sum_eval w')) : ∃ q, valid_params_probabilistic_independence_bounds (w q) (w' q₀) := by
  classical
  obtain ⟨s, s0, e⟩ := p
  obtain ⟨q, z⟩ := volume_bound_measure (w := w) (Fintype.linearCombination ℂ (w' q₀)).ker fun a u => (mul_eq_zero.1 ((scaled_product_sum e a).symm.trans
    (Finset.prod_eq_zero (Finset.mem_univ q₀) u))).resolve_left s0
  obtain ⟨k, (kappa_injective : w' q₀ k ≠ 0)⟩ := Function.ne_iff.1 h'
  have r : ∀ i, w' q₀ k * w q i = w' q₀ i * w q k := fun i => by
    have : (Pi.single i (w' q₀ k) - Pi.single k (w' q₀ i)) ⬝ᵥ w q = 0 := z _ (by simp [mul_comm])
    rwa [sub_dotProduct, single_dotProduct, single_dotProduct, sub_eq_zero] at this
  have matrix_right_inverse : w q k ≠ 0 := fun t => h q (funext fun i => (mul_eq_zero.1 ((r i).trans (by rw [t, mul_zero]))).resolve_left kappa_injective)
  exact ⟨q, w' q₀ k / w q k, div_ne_zero kappa_injective matrix_right_inverse, funext fun i => by
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, r, mul_div_cancel_right₀ _ matrix_right_inverse]⟩
def proportional_to_algebraic (x : ι → ℂ) : Prop := ∃ s : ℂ, ∀ i, ∃ b ∈ algebraicClosure ℚ ℂ, x i = s * b
theorem proportional_to_algebraic.product_sum_eval (h : ∀ q, proportional_to_algebraic (w q)) : proportional_to_algebraic (product_sum_eval w) := by
  choose s b m e using h
  exact ⟨∏ q, s q, fun a => ⟨is_eisenstein_conjugate.product_sum_eval b a, prod_mem fun q _ => sum_mem fun i _ => mul_mem (natCast_mem _ (a i)) (m q i), by
    simp only [is_eisenstein_conjugate.product_sum_eval, e, mul_left_comm _ (s _), ← Finset.mul_sum, Finset.prod_mul_distrib]⟩⟩
omit [Fintype ι] in
theorem proportional_to_algebraic.bounded_div_instance {x : ι → ℂ} (h : proportional_to_algebraic x) (i j) : IsAlgebraic ℚ (x i / x j) := by
  obtain ⟨s, h⟩ := h
  obtain ⟨b, m, e⟩ := h i
  obtain ⟨b', m', e'⟩ := h j
  rw [e, e', mul_div_mul_comm]
  refine mem_algebraicClosure_iff.1 (mul_mem ?_ (div_mem m m'))
  by_cases z : s = 0
  · rw [z, zero_div]; exact zero_mem _
  · rw [div_self z]; exact one_mem _
end
theorem ex_norm_bounded {C : ℝ} (c : 0 < C) (n : ℕ) : ∃ B : ℝ, ∀ t, 0 ≤ t → Real.exp (-(t / C)) * (1 + t) ^ n ≤ B :=
  ⟨Real.exp (1 / C) * n.factorial * C ^ n, fun t u => by
    have := Real.pow_div_factorial_le_exp ((1 + t) / C) (by positivity) n
    rw [div_pow, div_le_iff₀ (by positivity), div_le_iff₀ (by positivity), add_div, Real.exp_add] at this
    rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]
    exact this.trans_eq (by ring)⟩
variable {D : data_bundle_almost_complex_lattice_automorphic} {Γ Λ : Subgroup (gl_int D.n)} {k w : ℕ} {y : vec_2 D.n ℝ} {ι κ : Type} [Fintype ι] [Fintype κ]
structure good_function_structure_probabilistic_independence_bounds (D : data_bundle_almost_complex_lattice_automorphic) (Λ Γ : Subgroup (gl_int D.n)) (w : ℕ) (f : vec_2 D.n ℝ → ι → ℂ) : Prop where
  theta_specialization : ∀ i, D.smooth_decay_condition (f · i) ∧ hensel_structure D Λ w (f · i) ∧ shift_le_out D w (f · i)
  ne : ∀ y ∈ D.X, f y ≠ 0
  sep : ∀ x ∈ D.X, ∀ y ∈ D.X, valid_params_probabilistic_independence_bounds (f x) (f y) → y ∈ jet_universe_contains_special_set Γ {x}
  alg : ∀ y, D.matrix_entrywise_bounded_analytic y → proportional_to_algebraic (f y)
theorem good_function_structure_probabilistic_independence_bounds.fin {f : vec_2 D.n ℝ → ι → ℂ} (G : good_function_structure_probabilistic_independence_bounds D Λ Γ w f) : ∃ (r : ℕ) (u : vec_2 D.n ℝ → Fin r → ℂ), good_function_structure_probabilistic_independence_bounds D Λ Γ w u :=
  have e := (Fintype.equivFin ι).symm
  ⟨_, fun y i => f y (e i), fun i => G.theta_specialization (e i), fun y v z => G.ne y v (funext (e.surjective.forall.2 (congrFun z))),
    fun x u y v ⟨s, s0, r⟩ => G.sep x u y v ⟨s, s0, funext (e.surjective.forall.2 (congrFun r))⟩, fun y h => (G.alg y h).imp fun _ u i => u (e i)⟩
theorem algebraic_preserved_under_action (lv : F.theta_abelian_variety_heights) (le_H_plus_one_times_pi : F.gram_matrix_determinant) (action_preserves_subspace_and_rank : F.axiom_equivariance) (field_special_element_in_closure : F.special_element_in_closure) {γ} (g : γ ∈ D.tag_of 1) (h : D.matrix_entrywise_bounded_analytic y) : D.matrix_entrywise_bounded_analytic (multiplicative_action_instance γ y) := by
  obtain ⟨-, -, a, b, -⟩ := action_preserves_subspace_and_rank D D _ _ y ((lv D 1).2 γ (gamma_in_level3_implies_L_property lv g)) (bounded_lattice_approximation.strong_implies_weak_condition (le_H_plus_one_times_pi D ⊥ y (bounded_lattice_approximation.trivial_submodule_point_properties h.1)).2.2.2.2.1)
  rw [bounded_lattice_approximation.linear_action_on_integer_vector_matches_real_embedding] at a b
  rw [(field_special_element_in_closure D).2.1 _ (group_action_preserves_subset lv g h.1), data_bundle_almost_complex_lattice_automorphic.sd, b, a]
  exact ((field_special_element_in_closure D).2.1 y h.1).1 h
theorem algebraicity_transfer (a2 : matrix_quadratic_form_bounds.F.countable_subfield_galois_property_irreducible_component_dimension_3) (field_special_element_in_closure : F.special_element_in_closure) (combined_symplectic_specialization_result : F.product_ideal_membership_ideal_membership_bounds) (C : D.galois_descent_data_approximation_admissibility) {N : ℕ} (triangular_action_conditions : 0 < N) (projective_three_points : 3 ∣ N) (h : D.matrix_entrywise_bounded_analytic y) : proportional_to_algebraic (C.θ N y) := by
  obtain ⟨j, (z : C.θ N y j ≠ 0)⟩ := Function.ne_iff.1 ((C.base N triangular_action_conditions projective_three_points).1.model.ne y h.1)
  refine ⟨C.θ N y j, fun i => ⟨C.θ N y i / C.θ N y j, mem_algebraicClosure_iff.2 (IsAlgebraic.restrictScalars (S := algebraicClosure ℚ ℂ) ℚ
    ((a2 (algebraicClosure ℚ ℂ).toSubfield ((Algebraic.countable ℚ ℂ).mono fun _ => mem_algebraicClosure_iff.1).to_subtype).2.1 _
      (((field_special_element_in_closure D).1.image fun y => C.θ N y i / C.θ N y j).mono ?_))), (mul_div_cancel₀ _ z).symm⟩⟩
  rintro _ ⟨σ, f, rfl⟩
  obtain ⟨a, b⟩ := C.ex N σ triangular_action_conditions projective_three_points (f _ (mem_algebraicClosure_iff.2 (C.base N triangular_action_conditions projective_three_points).2))
  obtain ⟨y', u, m, c⟩ := a y h.1
  obtain ⟨s, s0, e⟩ := (b y y' u m c).2.2
  exact ⟨y', (combined_symplectic_specialization_result D C σ y y' u m h).1, by simp only [e, Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ s0, map_div₀]⟩
variable (lv : F.theta_abelian_variety_heights) (ho : automorphic_function_algebra) (nu : ackermann_growth_bounds_3)
include lv ho nu
theorem good_function_structure_probabilistic_independence_bounds.norm {f : vec_2 D.n ℝ → ι → ℂ} (G : good_function_structure_probabilistic_independence_bounds D Λ Γ w f) (le : Γ ≤ D.tag_of 1) [(Λ.subgroupOf Γ).FiniteIndex]
    (cm : ∀ γ ∈ Γ, ∀ y, D.matrix_entrywise_bounded_analytic y → D.matrix_entrywise_bounded_analytic (multiplicative_action_instance γ y)) : ∃ (N : ℕ) (u : vec_2 D.n ℝ → (ι → Fin (N + 1)) → ℂ), good_function_structure_probabilistic_independence_bounds D Γ Γ (w * N) u := by
  have K := (nu D).2 Γ le
  have := Fintype.ofFinite (Γ ⧸ Λ.subgroupOf Γ)
  obtain ⟨sl, e⟩ : ∃ sl : Γ → vec_2 D.n ℝ → ι → ℂ, ∀ γ y i, sl γ y i = f (multiplicative_action_instance γ.1 y) i / D.twisted_determinant (integer_cast_bound_at_level D γ.1) y ^ w := ⟨_, fun _ _ _ => rfl⟩
  have ring_int_embedding := fun γ y (v : y ∈ D.X) => pow_ne_zero w (K.nonvanishing_of_jacobian γ v)
  have s1 : ∀ i γ δ, ∀ y ∈ D.X, sl γ (multiplicative_action_instance δ.1 y) i = D.twisted_determinant (integer_cast_bound_at_level D δ.1) y ^ w * sl (γ * δ) y i := fun i γ δ y v => by
    rw [e, e, (K.mul γ δ y v).1, (K.mul γ δ y v).2, mul_pow, ← mul_div_assoc, mul_comm (D.twisted_determinant _ y ^ _), mul_div_mul_right _ _ (ring_int_embedding δ y v)]
  have s0 : ∀ i (s : Γ), s.1 ∈ Λ → ∀ y ∈ D.X, sl s y i = f y i := fun i s t y v =>
    (e _ _ _).trans ((div_eq_iff (ring_int_embedding s y v)).2 (((G.theta_specialization i).2.1 s.1 t y v).trans (mul_comm _ _)))
  have s2 : ∀ i (γ : Γ), ∀ y ∈ D.X, sl (γ : _ ⧸ Λ.subgroupOf Γ).out⁻¹ y i = sl γ⁻¹ y i := fun i γ y v => by
    obtain ⟨s, e⟩ := QuotientGroup.mk_out_eq_mul (Λ.subgroupOf Γ) γ
    refine mul_left_cancel₀ (ring_int_embedding γ⁻¹ y v) ?_
    rw [e, _root_.mul_inv_rev, ← s1 _ _ _ y v, s0 _ _ (Λ.inv_mem s.2) _ (K.mem _ y v), ← s0 _ 1 Λ.one_mem _ (K.mem _ y v),
      s1 _ _ _ y v, one_mul]
  have cancellation_mod_three : ∀ γ y, sl γ y = (D.twisted_determinant (integer_cast_bound_at_level D γ.1) y ^ w)⁻¹ • f (multiplicative_action_instance γ.1 y) := fun γ y => funext fun i => (e _ _ _).trans (div_eq_inv_mul _ _)
  have existence_bound_nat_param : ∀ γ, ∀ y ∈ D.X, sl γ y ≠ 0 := fun γ y v => cancellation_mod_three γ y ▸ smul_ne_zero (inv_ne_zero (ring_int_embedding γ y v)) (G.ne _ (K.mem γ y v))
  choose B b using fun i => matrix_bounded_iff_entrywise.1 (G.theta_specialization i).2.2
  refine ⟨_, fun y => product_sum_eval fun q : Γ ⧸ Λ.subgroupOf Γ => sl q.out⁻¹ y, fun a => ⟨prod_preserves_S (R := jet_implies D) fun q _ => sum_preserves_S fun i _ =>
    mul_mem (const_mem_bounded_diff_on _).1 ?_, fun δ t y v => ?_, matrix_bounded_iff_entrywise.2 ⟨∏ _ : Γ ⧸ Λ.subgroupOf Γ, ∑ i, a i * B i, fun y v => ?_⟩⟩,
    fun y v => all_nonzero_implies_det_nonzero fun q => existence_bound_nat_param _ y v, fun x u y v p => ?_, fun y v => proportional_to_algebraic.product_sum_eval fun q => ?_⟩
  · simp only [e, div_eq_mul_inv]
    exact mul_mem (((ho D).2.1 _ (G.theta_specialization i).1).2.2 _ (gamma_in_level3_implies_L_property lv (le q.out⁻¹.2))) (inverse_of_nonvanishing_diff ((jet_implies D).pow_mem ((ho D).1 _) w) (ring_int_embedding q.out⁻¹))
  · simp only [product_sum_eval]
    rw [pow_mul, approx_const, ← Finset.prod_mul_distrib]
    refine Fintype.prod_equiv (MulAction.toPerm (⟨δ, t⟩⁻¹ : Γ)) _ _ fun q => ?_
    rw [Finset.mul_sum, MulAction.toPerm_apply, ← MulAction.Quotient.coe_smul_out]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [s2 _ _ y v, smul_eq_mul, _root_.mul_inv_rev, inv_inv, s1 _ _ ⟨δ, t⟩ y v, mul_left_comm]
  · rw [product_sum_eval, norm_prod, pow_mul, approx_const, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun _ _ => by positivity) fun q _ =>
      (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (by positivity)).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [norm_mul, Complex.norm_natCast, mul_assoc, e]
    exact mul_le_mul_of_nonneg_left ((K.norm (h := (f · i)) w _ v).trans_le (b i _ (K.mem _ y v))) (Nat.cast_nonneg _)
  · obtain ⟨q, s, s0, r⟩ := orthogonality_transfer_transcendence_degree_bounds_5 (fun q => existence_bound_nat_param _ x u) ((1 : Γ) : Γ ⧸ Λ.subgroupOf Γ) (existence_bound_nat_param _ y v) p
    generalize q.out⁻¹ = γ at r
    generalize (((1 : Γ) : Γ ⧸ Λ.subgroupOf Γ)).out⁻¹ = δ at r
    rw [cancellation_mod_three, cancellation_mod_three, inv_smul_eq_iff₀ (ring_int_embedding δ y v), smul_smul, smul_smul] at r
    obtain ⟨ε, c, _, rfl, d⟩ := G.sep _ (K.mem γ x u) _ (K.mem δ y v)
      ⟨_, mul_ne_zero (mul_ne_zero (ring_int_embedding δ y v) s0) (inv_ne_zero (ring_int_embedding γ x u)), r⟩
    exact ⟨_, mul_mem (inv_mem δ.2) (mul_mem c γ.2), x, rfl, by rw [action_composition_group_action_height_bounds_2, action_composition_group_action_height_bounds_2, ← d, action_inv_right]⟩
  · obtain ⟨s, h⟩ := G.alg _ (cm _ q.out⁻¹.2 y v)
    exact ⟨s / _, fun i => (h i).imp fun b u => ⟨u.1, by rw [e, u.2, div_mul_eq_mul_div]⟩⟩
theorem smoothness_of_product (cone : matrix_entrywise_analytic_complex_structure_analytic_matrices.image_density_property) (analytic_nullstellensatz_bound : H.exponential_decay_bound_transcendence_main_hypotheses) {θ : vec_2 D.n ℝ → κ → ℂ} {𝒯} (B : D.Base 3 θ 𝒯) (f : symmetric_matrix_def D 3 Λ) {h φ : vec_2 D.n ℝ → ℂ} {a : ℕ}
    (l : hensel_structure D (D.tag_of 3) k h) (s : ∀ y ∈ D.X, ‖h y‖ ≤ H.product_norm_ratio_sum D θ 𝒯 y * ‖θ y‖ ^ a) (m : φ ∈ product_height D) (l' : hensel_structure D Λ w φ) :
    shift_le_out D (k + w) (h * φ) := by
  have K := (nu D).2 (D.tag_of 3) fun _ v => congruent_implies_filtration_one lv (gamma_in_level3_implies_L_property lv v)
  have := f.2
  have := Fintype.ofFinite (D.tag_of 3 ⧸ Λ.subgroupOf (D.tag_of 3))
  have nm : ∀ (k : ℕ) (u u' : ℂ) (γ : D.tag_of 3), ∀ y ∈ D.X, u' = D.twisted_determinant (integer_cast_bound_at_level D γ.1) y ^ k * u →
      ‖u‖ * √(inner_product_of_Z_up D y) ^ k = ‖u'‖ * √(inner_product_of_Z_up D (multiplicative_action_instance γ.1 y)) ^ k := fun k u u' γ y v e => by
    rw [e, ← K.teichm_ller_lift γ y v, norm_mul, norm_pow, mul_pow]; ring
  have g1 : ∀ (k : ℕ) (t : ℝ), 0 ≤ t → ∀ y ∈ D.X, t * √(inner_product_of_Z_up D y) ^ k ≤ t := fun k t u y v => by
    obtain ⟨-, -, -, -, _, _, c, -⟩ := cone D
    exact mul_le_of_le_one_right u (pow_le_one₀ (Real.sqrt_nonneg _) (Real.sqrt_le_one.2 (c y v).2.1))
  have sum_of_coefficients : ∀ u ∈ product_height D, (fun y => ‖u y‖) ∈ growth_subalgebra D.X ℝ := fun u v => v.2.imp fun _ v => v.imp fun _ v y t => (norm_norm _).trans_le (v y t)
  obtain ⟨Z, n, z⟩ := mul_mem (pow_mem (sum_preserves_S (s := Finset.univ) fun i _ => sum_of_coefficients _ (B.jet_implies i)) a) (sum_preserves_S (s := Finset.univ)
    fun (q : D.tag_of 3 ⧸ Λ.subgroupOf (D.tag_of 3)) _ => sum_of_coefficients _ (compose_group_action_preserves_subring ho (gamma_in_level3_implies_L_property lv q.out⁻¹.2) m))
  choose C C0 c using analytic_nullstellensatz_bound D κ θ 𝒯 B
  choose E e using fun p => ex_norm_bounded (C0 p) n
  obtain ⟨𝒞, proper_subgroup_existence, matrix_map_subtype, -⟩ := B.low
  obtain ⟨R, r⟩ := (proper_subgroup_existence.image fun p => C p * |Z| * E p).bddAbove
  refine matrix_bounded_iff_entrywise.2 ⟨R, fun y v => ?_⟩
  obtain ⟨γ, g, p, p1, p2⟩ := matrix_map_subtype y v
  obtain ⟨t, o⟩ := QuotientGroup.mk_out_eq_mul (Λ.subgroupOf (D.tag_of 3)) ⟨γ, g⟩
  have v1 := group_action_preserves_subset lv g v
  have a1 := (nm k _ _ ⟨γ, g⟩ y v (l γ g y v)).trans_le ((g1 _ _ (norm_nonneg _) _ v1).trans ((s _ v1).trans (mul_le_mul (c p _ p2).2
    (pow_le_pow_left₀ (norm_nonneg _) ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => Finset.single_le_sum
      (f := fun i => ‖θ (multiplicative_action_instance γ y) i‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ i)) a) (by positivity) (mul_pos (C0 p) (Real.exp_pos _)).le)))
  have a2 := (nm w _ _ t.1⁻¹ y v (l' _ (Λ.inv_mem t.2) y v)).trans_le ((g1 _ _ (norm_nonneg _) _ (K.mem _ y v)).trans ((le_of_eq (by
    rw [o, _root_.mul_inv_rev, Subgroup.coe_mul, action_composition_group_action_height_bounds_2]; exact congrArg (fun x => ‖φ (multiplicative_action_instance _ x)‖) (action_inv_right γ y).symm)).trans (Finset.single_le_sum
      (f := fun q : D.tag_of 3 ⧸ Λ.subgroupOf (D.tag_of 3) => ‖φ (multiplicative_action_instance q.out⁻¹.1 (multiplicative_action_instance γ y))‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_univ ((⟨γ, g⟩ : D.tag_of 3) : _ ⧸ Λ.subgroupOf (D.tag_of 3))))))
  rw [Pi.mul_apply, norm_mul, pow_add, mul_mul_mul_comm]
  refine (mul_le_mul a1 a2 (by positivity) (le_trans (by positivity) a1)).trans (le_trans ?_ (r ⟨p, p1, rfl⟩))
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left ((le_abs_self _).trans ((z _ v1).trans (mul_le_mul_of_nonneg_right (le_abs_self Z) (by positivity))))
    (mul_pos (C0 p) (Real.exp_pos _)).le).trans ?_
  rw [mul_mul_mul_comm]
  exact mul_le_mul_of_nonneg_left (e p _ (norm_nonneg _)) (mul_nonneg (C0 p).le (abs_nonneg Z))
theorem lift_preserves_property_probabilistic_independence_bounds (cone : matrix_entrywise_analytic_complex_structure_analytic_matrices.image_density_property) (analytic_nullstellensatz_bound : H.exponential_decay_bound_transcendence_main_hypotheses) {θ : vec_2 D.n ℝ → κ → ℂ} {θ' : vec_2 D.n ℝ → ι → ℂ} {𝒯 hl_bound M} (B : D.Base 3 θ 𝒯) (B' : D.Base M θ' hl_bound)
    (f : symmetric_matrix_def D 3 (D.tag_of M)) (le : D.tag_of M ≤ Γ) (al : ∀ y, D.matrix_entrywise_bounded_analytic y → proportional_to_algebraic (θ y) ∧ proportional_to_algebraic (θ' y)) :
    ∃ (w : ℕ) (u : vec_2 D.n ℝ → (𝒯 × κ) × ι → ℂ), good_function_structure_probabilistic_independence_bounds D (D.tag_of M) Γ w u := by
  obtain ⟨k, -, triple_y_one_one_y_inv⟩ := B.full
  obtain ⟨k', -, finite_step_range⟩ := B'.full
  have cd : ∀ T : Finset κ, T.card + (Fintype.card κ - T.card) = Fintype.card κ := fun T => Nat.add_sub_cancel' T.card_le_univ
  obtain ⟨h, e⟩ : ∃ h : 𝒯 × κ → vec_2 D.n ℝ → ℂ, ∀ t y, h t y = (∏ i ∈ t.1.1, θ y i) * θ y t.2 ^ (Fintype.card κ - t.1.1.card) := ⟨_, fun _ _ => rfl⟩
  have h0 : ∀ y ∈ D.X, ∃ t, h t y ≠ 0 := fun y v => by
    obtain ⟨T, t, p⟩ := B.model.Z_F_family y v
    obtain ⟨j, q⟩ := Function.ne_iff.1 (B.model.ne y v)
    exact ⟨(⟨T, t⟩, j), e _ _ ▸ mul_ne_zero p (pow_ne_zero _ q)⟩
  refine ⟨k * Fintype.card κ + k' * 1, fun y t => h t.1 y * θ' y t.2, fun ⟨t, i⟩ => ?_, fun y v => ?_, fun x u y v ⟨s, _, r⟩ => ?_, fun y v => ?_⟩
  · obtain ⟨a1, a2⟩ := (triple_y_one_one_y_inv (Fintype.card κ) (h t)).2 ⟨(∏ i ∈ t.1.1, X i) * X t.2 ^ (Fintype.card κ - t.1.1.card), by
      simpa [cd] using (IsHomogeneous.prod t.1.1 X (fun _ => 1) fun i _ => isHomogeneous_X ℂ i).mul
        (isHomogeneous_X_pow t.2 (Fintype.card κ - t.1.1.card)), fun y _ => by simp [e]⟩
    obtain ⟨bound_iterated, k_leq_R_bound⟩ := (finite_step_range 1 (θ' · i)).2 ⟨X i, isHomogeneous_X ℂ i, fun y _ => (eval_X i).symm⟩
    refine ⟨(jet_implies D).mul_mem a1.1 bound_iterated.1, fun γ g y v => ?_, smoothness_of_product lv ho nu cone analytic_nullstellensatz_bound B f (a := Fintype.card κ) a2 (fun y v => ?_) bound_iterated k_leq_R_bound⟩
    · exact (congrArg₂ (· * ·) (a2 γ (f.1 g) y v) (k_leq_R_bound γ g y v)).trans (by rw [pow_add, mul_mul_mul_comm]; rfl)
    · have p := norm_pos_iff.2 (B.model.ne y v)
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (Finset.single_le_sum (f := fun T => ∏ i ∈ T, ‖θ y i‖ / ‖θ y‖)
        (fun _ _ => by positivity) t.1.2) (by positivity))
      rw [e, norm_mul, norm_prod, norm_pow, Finset.prod_div_distrib, Finset.prod_const, show ‖θ y‖ ^ Fintype.card κ = _ by
        rw [← cd t.1.1, pow_add], ← mul_assoc, div_mul_cancel₀ _ (by positivity)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm _ _) _) (by positivity)
  · obtain ⟨t, p⟩ := h0 y v
    obtain ⟨i, q⟩ := Function.ne_iff.1 (B'.model.ne y v)
    exact Function.ne_iff.2 ⟨(t, i), mul_ne_zero p q⟩
  · obtain ⟨t, p⟩ := h0 y v
    have q : θ' y = (s * h t x / h t y) • θ' x := funext fun i => by
      rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff p, mul_comm, mul_assoc]; exact congrFun r (t, i)
    obtain ⟨γ, g, o⟩ := (B'.sep x u y v).1 ⟨_, fun z => B'.model.ne y v (by rw [q, z, zero_smul]), q⟩
    exact ⟨γ, le g, x, rfl, o⟩
  · obtain ⟨⟨s, p⟩, s', p'⟩ := al y v
    choose b m q using p
    refine ⟨s ^ Fintype.card κ * s', fun ⟨t, i⟩ => (p' i).elim fun b' u => ⟨_, mul_mem (mul_mem (prod_mem (t := t.1.1) fun i _ => m i)
      (pow_mem (m t.2) (Fintype.card κ - t.1.1.card))) u.1, ?_⟩⟩
    simp only [e, q, u.2, Finset.prod_mul_distrib, Finset.prod_const, mul_pow]
    rw [show s ^ Fintype.card κ = _ by rw [← cd t.1.1, pow_add]]
    ring
end almost_complex_lattice_automorphic.derivation_basis_structure.is_eisenstein_conjugate
