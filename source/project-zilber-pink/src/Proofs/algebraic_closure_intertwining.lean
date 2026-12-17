import Proofs.polynomial_matrix_determinant
import Proofs.bounded_integrality
import Proofs.continuity_lie_algebra_maps

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.transcendence_flatness_framework.P
open Matrix Complex MvPolynomial automorphic_forms_lie_algebra.B almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices.P almost_complex_lattice_automorphic.transfer_structure_congruence.Ab almost_complex_lattice_automorphic.H almost_complex_lattice_automorphic.N.bounded_integrality matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds
open almost_complex_lattice_automorphic.transfer_structure_congruence (taylor_determinant SL determinant_cross_symmetry nonvanishing_jacobian_condition)
open almost_complex_lattice_automorphic.transfer_structure_congruence.polynomial_vanishing_transfer (eval_pair_in)
open almost_complex_lattice_automorphic.group_action_analytic_solution (chart_data_structure)
open almost_complex_lattice_automorphic.group_action_analytic_solution.bordered_matrix_and_killing_form (fromBlocks_2 det_border_extension)
open matrix_quadratic_form_bounds.F (algebraic_closure_Q_in_C proportional_entries_from)

theorem eval_polynomial_algebraic {σ : Type} {P : MvPolynomial σ ℂ} {v : σ → ℂ} (h : ∀ ν, vanishing_ideal_cone_geometry (P.coeff ν)) (h' : ∀ i, vanishing_ideal_cone_geometry (v i)) : vanishing_ideal_cone_geometry (aeval v P) := by
  rw [aeval_def, eval₂_eq]
  exact iff_is_algebraic.1 (sum_mem fun ν _ => mul_mem (iff_is_algebraic.2 (h ν)) (prod_mem fun i _ => _root_.pow_mem (iff_is_algebraic.2 (h' i)) _))
theorem intertwining_preserves_algebraicity {n : ℕ} {J W T : sq_matrix n ℂ} (j : ∀ a b, vanishing_ideal_cone_geometry (J a b)) (w : ∀ a b, vanishing_ideal_cone_geometry (W a b)) (d : W.det ≠ 0) (e : J * W = W * T) :
    vanishing_ideal_cone_geometry W.det ∧ ∀ a b, vanishing_ideal_cone_geometry (T a b) := by
  obtain ⟨J, rfl⟩ : ∃ J₀, algebraic_closure_Q_in_C.subtype.mapMatrix J₀ = J := ⟨of fun a b => ⟨_, iff_is_algebraic.2 (j a b)⟩, rfl⟩
  obtain ⟨W, rfl⟩ : ∃ W₀, algebraic_closure_Q_in_C.subtype.mapMatrix W₀ = W := ⟨of fun a b => ⟨_, iff_is_algebraic.2 (w a b)⟩, rfl⟩
  have := congrArg (adjugate (algebraic_closure_Q_in_C.subtype.mapMatrix W) * ·) e
  simp only [← mul_assoc, adjugate_mul, smul_mul_assoc, one_mul] at this
  rw [← RingHom.map_adjugate, ← map_mul, ← map_mul] at this
  rw [← RingHom.map_det] at this d ⊢
  exact ⟨iff_is_algebraic.1 W.det.2, fun a b => iff_is_algebraic.1 ((eq_div_of_mul_eq d ((mul_comm _ _).trans (congrFun₂ this a b).symm)).symm ▸
    div_mem (Subtype.prop _) W.det.2)⟩
theorem existence_algebraic_additive_map : ∃ l : ℂ →+ ℂ, l 1 = 1 ∧ ∀ x, vanishing_ideal_cone_geometry (l x) ∧ ∀ a, vanishing_ideal_cone_geometry a → l (a * x) = a * l x := by
  obtain ⟨l, hl⟩ := (LinearMap.toSpanSingleton algebraic_closure_Q_in_C ℂ 1).exists_leftInverse_of_injective (LinearMap.ker_toSpanSingleton algebraic_closure_Q_in_C one_ne_zero)
  exact ⟨algebraic_closure_Q_in_C.subtype.toAddMonoidHom.comp l.toAddMonoidHom, congrArg Subtype.val (by simpa using LinearMap.congr_fun hl 1 : l 1 = 1),
    fun x => ⟨iff_is_algebraic.1 (l x).2, fun a h => congrArg Subtype.val (l.map_smul ⟨a, iff_is_algebraic.2 h⟩ x)⟩⟩
theorem diagonal_cons_identity {N : ℕ} (Λ : Fin N → ℂ) : fromBlocks_2 1 0 (diagonal Λ) = diagonal (Fin.cons 1 Λ) := by
  ext i j
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;>
    simp [fromBlocks_2, diagonal_apply, Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm]

variable {D : data_bundle_almost_complex_lattice_automorphic} {C : D.galois_descent_data_approximation_admissibility} (c : chart_data_structure D) {k : ℕ} {α : sq_matrix D.n ℚ} {y : vec_2 D.n ℝ} {ζ z : ℂ}
theorem lift_matrix_invariance (hy : y ∈ D.X) : ∃ m : ℕ, 0 < m ∧ ∀ (K : vector_field_and_frame_conditions) q g, 0 < q → character_span_and_polynomial_separation D q g → map_submodule_by_linear D g y = y → ∀ i j, bounded_integral_element_bounded_integrality K (q * m) (g i j) := by
  obtain ⟨s, s0, hs⟩ := group_action_analytic_solution.bilinear_symplectic_bounds.pos_def_lower_bound_bilinear_symplectic_bounds (bounded_lattice_approximation.posDef_bounded_lattice_approximation hy)
  obtain ⟨m, hm⟩ := Finite.exists_le fun j => ⌈Pi.single j 1 ⬝ᵥ D.real_quadratic_operator y *ᵥ Pi.single j 1 / s⌉₊
  refine ⟨m + 1, m.succ_pos, fun K q g p a e i j => ⟨SubfieldClass.ratCast_mem K _, ?_, fun τ => ?_⟩⟩
  · obtain ⟨r, rfl⟩ := a.2 i j
    convert (nat_is_integral_bounded_integrality (r * (m + 1))).mul (isIntegral_algebraMap (R := ℤ) (A := ℂ) (x := (g i j).num)) using 1
    rw [eq_intCast, ← Rat.cast_intCast, ← Rat.mul_den_eq_num]
    push_cast; ring
  have b := (submonoid_element_is_nonsingular a.1).1
  have h1 := hs (map_to_real_x g *ᵥ Pi.single j 1)
  have h2 := inverse_transform_action b y
  rw [show map_to_real_x g *ᵥ y = y from e] at h2
  rw [h2, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, ← mulVec_mulVec, mulVec_mulVec _ _ (map_to_real_x g), nonsing_inv_mul _ b.1,
    one_mulVec, ← le_div_iff₀' s0] at h1
  have h3 := norm_le_pi_norm (map_to_real_x g *ᵥ Pi.single j 1) i
  have h4 : (1 : ℝ) ≤ q := Nat.one_le_cast.2 p
  rw [show (map_to_real_x g *ᵥ Pi.single j 1) i = g i j from congrFun (mulVec_single_one _ j) i] at h3
  rw [map_ratCast, ← ofReal_ratCast, norm_real]
  push_cast
  nlinarith [Nat.ceil_le.1 (hm j), sq_nonneg (‖map_to_real_x g *ᵥ Pi.single j 1‖ - 1), norm_nonneg (map_to_real_x g *ᵥ Pi.single j 1), m.cast_nonneg (α := ℝ)]

variable {A : Type} [CommRing A] [Algebra ℂ A]
structure root_system_parameters (y : vec_2 D.n ℝ) (R : derivation_eval_structure A c.N) (τ : symplectic_family_condition D →ₐ[ℂ] A) (e : A) (B : Matrix (Fin D.n) (Fin c.N) ℂ)
    (G : Matrix (Fin c.N) (Fin D.n) ℂ) (ν : ℂ) : Prop where
  dom : IsDomain A
  loc : R.Loc
  gb : G * B = 1 ∧ B * G = D.pm y
  ne : R.ev e ≠ 0 ∧ ν ≠ 0
  ev : ∀ f, R.ev (τ f) = f.1 y ∧ (τ f = 0 ↔ ∀ x ∈ D.X, f.1 x = 0)
  wr : ∀ k (f : Fin (c.N + 1) → symplectic_family_condition D) (w : symplectic_family_condition D), w.1 = taylor_determinant c (fun i => (f i).1) →
    ν • (e ^ ((c.N + 1) * k + 1) * τ w) = (R.ideal_map_preservation fun i => e ^ k * τ (f i)).det
  sub : ∀ g, D.matroid_isomorphism D g → map_submodule_by_linear D g y = y → ∃ ψ, R.Sub ψ (G * le_pow_base_bound g * B) ∧
    ∀ k (f f' : symplectic_family_condition D), f'.1 = e_is_idempotent g k f.1 → e ^ k * τ f' = (G * le_pow_base_bound g * B).det ^ k • ψ (e ^ k * τ f)
variable {c} {R : derivation_eval_structure A c.N} {τ : symplectic_family_condition D →ₐ[ℂ] A} {e e' : A} {B : Matrix (Fin D.n) (Fin c.N) ℂ} {G : Matrix (Fin c.N) (Fin D.n) ℂ} {ν : ℂ}
  (X : root_system_parameters c y R τ e B G ν)
include X
theorem root_system_parameters.quarter_min {P : sq_matrix c.N ℂ} (p : P.det ≠ 0) : root_system_parameters c y (quarter_min R P) τ e (B * P) (P⁻¹ * G) (P.det * ν) :=
  ⟨X.dom, X.loc, ⟨by rw [Matrix.mul_assoc, ← Matrix.mul_assoc G, X.gb.1, one_mul, nonsing_inv_mul _ p.isUnit],
    by rw [Matrix.mul_assoc, mul_nonsing_inv_cancel_left _ _ p.isUnit, X.gb.2]⟩, ⟨X.ne.1, mul_ne_zero p X.ne.2⟩, X.ev,
    fun k f w h => by rw [scaled_matrix_det_scalar, ← X.wr k f w h, mul_smul], fun g a b => by
      obtain ⟨ψ, s, t⟩ := X.sub g a b
      rw [show P⁻¹ * G * le_pow_base_bound g * (B * P) = P⁻¹ * (G * le_pow_base_bound g * B * P) by simp only [Matrix.mul_assoc], det_mul, det_mul,
        det_nonsing_inv, Ring.inverse_eq_inv, mul_comm _ P.det, inv_mul_cancel_left₀ p]
      exact ⟨ψ, sub_preservation_under_conjugation s (mul_nonsing_inv_cancel_left _ _ p.isUnit).symm, t⟩⟩
theorem root_system_parameters.iterated_power_tower_bounded_height_finiteness (a : D.matroid_isomorphism D α) (b : map_submodule_by_linear D α y = y) : D.pm y * B = B ∧ le_pow_base_bound α * B = B * (G * le_pow_base_bound α * B) ∧ G * le_pow_base_bound α * B * G = G * le_pow_base_bound α := by
  have := pm_intertwining_relation (submonoid_element_is_nonsingular a).1 y
  rw [show map_to_real_x α *ᵥ y = y from b, map_of_real_equals_embedding] at this
  have e : D.pm y * B = B := by rw [← X.gb.2, Matrix.mul_assoc, X.gb.1, Matrix.mul_one]
  exact ⟨e, by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, X.gb.2, ← this, Matrix.mul_assoc, e], by
    rw [Matrix.mul_assoc, X.gb.2, Matrix.mul_assoc, this, ← Matrix.mul_assoc, ← X.gb.2, ← Matrix.mul_assoc, X.gb.1, Matrix.one_mul]⟩
theorem root_system_parameters.log_ratio_expr {n : ℂ} (he : e' = n • e ^ k) (f : Fin (c.N + 1) → symplectic_family_condition D) (w : symplectic_family_condition D) (h : w.1 = transfer_structure_congruence.taylor_determinant c fun i => (f i).1) :
    (R.ideal_map_preservation fun i => e' * τ (f i)).det = (n ^ (c.N + 1) * ν) • (e ^ ((c.N + 1) * k + 1) * τ w) := by
  simp only [he, smul_mul_assoc]
  rw [matrix_smul_linearity, det_smul_of_tower, ← X.wr k f w h, Fintype.card_fin, mul_smul]

variable (a2 : matrix_quadratic_form_bounds.F.countable_subfield_galois_property_irreducible_component_dimension_3) (hc : Lie.main_structural_properties) (ce : Lie.coefficient_integral_formula) (cn : image_density_property) (lv : almost_complex_lattice_automorphic.F.theta_abelian_variety_heights) (le_H_plus_one_times_pi : almost_complex_lattice_automorphic.F.gram_matrix_determinant) (field_special_element_in_closure : almost_complex_lattice_automorphic.F.special_element_in_closure) (combined_symplectic_specialization_result : almost_complex_lattice_automorphic.F.product_ideal_membership_ideal_membership_bounds)
  (wo : group_action_analytic_solution.jacobian_determinant_bound_group_action_analytic_solution) (wz : nonvanishing_jacobian_condition) (disjoint_complement_and_subgroup : determinant_cross_symmetry) (sl : SL) (pc : transfer_structure_congruence.expressible_by_small_circuit) (hk : transfer_structure_congruence.tensor_extension_with_matrix_compatibility) (w : good_tuple_structure_polynomial_representation_and_determinant_solvers.p_adic_condition D 3 (C.θ 3) k) (g : diophantine_approximation_condition_form_preservation_diophantine C c k ζ z) (h : D.matrix_entrywise_bounded_analytic y)
  {i₀ : Fin (C.r 3)} {I : Fin (c.N + 1) → Fin (C.r 3)} (h0 : coefficient_true_branch C i₀ y ≠ 0) (hI : taylor_determinant c (witt_vector_twist C 3 ∘ I) y ≠ 0)
  (he : e' = (R.ev e ^ k * coefficient_true_branch C i₀ y)⁻¹ • e ^ k)
include a2 hc ce cn lv le_H_plus_one_times_pi field_special_element_in_closure combined_symplectic_specialization_result wo wz disjoint_complement_and_subgroup sl pc hk w g h h0 hI he
theorem existence_polynomial_relation_system (a : D.matroid_isomorphism D α) : ∃ (ι : Type) (_ : Fintype ι) (Γ : ι → A) (u : Fin (C.r 3) ⊕ Fin (C.r 3) → ι) (P : MvPolynomial ι ℂ)
    (Q : ι → Fin (c.N + 1) → MvPolynomial ι ℂ), (∀ ν, vanishing_ideal_cone_geometry (P.coeff ν) ∧ ∀ t r, vanishing_ideal_cone_geometry ((Q t r).coeff ν)) ∧ (∀ t, vanishing_ideal_cone_geometry (R.ev (Γ t))) ∧
    R.ev (aeval Γ P) = 1 ∧ (∀ j (f : symplectic_family_condition D), f.1 = h_lift_zmod C k α j → Γ (u j) = e' * τ f) ∧
    ∀ t, aeval Γ P * Γ t = ∑ r, aeval Γ (Q t r) * Γ (u (.inl (I r))) ∧
      ∀ a, aeval Γ P * R.d a (Γ t) = ∑ r, aeval Γ (Q t r) * R.d a (Γ (u (.inl (I r)))) := by
  haveI := X.dom
  obtain ⟨M, p, d, f₁, -⟩ := existence_of_divisibility_bound c lv wo sl w a
  have index_three := (C.base M p d).1
  obtain ⟨k', w'⟩ : ∃ k', good_tuple_structure_polynomial_representation_and_determinant_solvers.p_adic_condition D M (C.θ M) k' := index_three.full
  obtain ⟨t₀, n0⟩ : ∃ t, witt_vector_twist C M t y ≠ 0 := Function.ne_iff.1 (index_three.model.ne y h.1)
  have paired_weight_bracket_h_e_op_o : ∀ j, D.symplectic_change_of_basis M k (h_lift_zmod C k α j) := Sum.rec (fun i => divisibility_preserves_modular_property lv d (componentwise_preserves_property w i)) f₁
  have twist_map := fun J => iterated_product_property c wo (F := real_to_complex C k M α ∘ J) fun _ => bounded_fn_mul (componentwise_preserves_property w' _) (paired_weight_bracket_h_e_op_o _)
  have vanishing_propagation := (product_function_factorization c (α := α) hc ce cn w w' t₀ I h.1).trans_ne (mul_ne_zero (pow_ne_zero _ n0) hI)
  have al := fun x m => ratio_of_products_nonvanishing c (x := x) a2 hc ce cn lv field_special_element_in_closure combined_symplectic_specialization_result wo wz disjoint_complement_and_subgroup sl pc hk w p d w' g m a t₀ I
  have ar := fun x m => theta_entry_algebraicity (C := C) (x := x) a2 field_special_element_in_closure combined_symplectic_specialization_result pc hk p d m a t₀
  let m : _ → symplectic_family_condition D := fun t => ⟨witt_vector_twist C M t, index_three.jet_implies t⟩
  let η : _ → symplectic_family_condition D := fun j => ⟨h_lift_zmod C k α j, (paired_weight_bracket_h_e_op_o j).1⟩
  let H : _ × _ → A := fun q => e ^ (k' + k) * τ (m q.1 * η q.2)
  have hD : ∀ J, (R.ideal_map_preservation (H ∘ J)).det = ν • (e ^ ((c.N + 1) * (k' + k) + 1) * τ ⟨_, (twist_map J).1⟩) := fun J =>
    (X.wr (k' + k) (fun i => m (J i).1 * η (J i).2) _ rfl).symm
  generalize hb : (fun r => (t₀, Sum.inl (I r))) = b at vanishing_propagation al
  generalize (c.N + 1) * (k' + k) + 1 = j at twist_map hD
  choose Q q_bracket_bound pm_identity using fun J => (w'.2 j fun x => taylor_determinant c (real_to_complex C k M α ∘ J) x * taylor_determinant c (real_to_complex C k M α ∘ b) x ^ (k' - 1)).1
    (by rw [mul_decompose_succ w'.1]; exact bounded_fn_mul (twist_map J) (power_preserves_property_diagonalization_polynomial_relations (twist_map b) _))
  have hs : ∀ x, witt_vector_twist C M t₀ x ≠ 0 → ∀ Q : MvPolynomial _ ℂ, Q.IsHomogeneous j →
      eval (C.θ M x) Q = witt_vector_twist C M t₀ x ^ j * eval (proportional_entries_from (C.θ M) t₀ x) Q := fun x n Q q =>
    (congrArg (eval · Q) (funext fun j => (mul_div_cancel₀ _ n).symm)).trans (solution_constraints.hom_preserves_smul q _ _)
  obtain ⟨l, Λ, l1, choice_q_H_pi_bound, m_divisible_by_three⟩ := proj (Fin (C.r M)) (right_ne_zero_of_mul ((hs y n0 _ (q_bracket_bound b)).symm.trans_ne
    ((pm_identity b y h.1).symm.trans_ne (mul_ne_zero vanishing_propagation (pow_ne_zero _ vanishing_propagation)))))
  have ev_negation_identity := fun J => (m_divisible_by_three _).1 _ (q_bracket_bound J)
  have vec_mul_matrix_col_expansion : ∀ Q x, (aeval m Q).1 x = eval (C.θ M x) Q := fun Q x => aeval_map_subtype_eq_aeval ((Pi.evalAlgHom ℂ _ x).comp (symplectic_family_condition D).val) m Q
  have rel : ∀ J, τ (aeval m (map algebraic_closure_Q_in_C.subtype (Λ (Q b))) * ⟨_, (twist_map J).1⟩ - aeval m (map algebraic_closure_Q_in_C.subtype (Λ (Q J))) * ⟨_, (twist_map b).1⟩) = 0 :=
    fun J => (X.ev _).2.2 (den c le_H_plus_one_times_pi field_special_element_in_closure (Subtype.prop _) (mul_mem (m t₀).2 (twist_map b).1) h.1 (mul_ne_zero n0 vanishing_propagation) fun x o n => by
      obtain ⟨n1, shift_two⟩ : witt_vector_twist C M t₀ x ≠ 0 ∧ taylor_determinant c (real_to_complex C k M α ∘ b) x ≠ 0 := mul_ne_zero_iff.1 n
      have e : eval (proportional_entries_from (C.θ M) t₀ x) (Q J) = eval (proportional_entries_from (C.θ M) t₀ x) (Q b) *
          (taylor_determinant c (real_to_complex C k M α ∘ J) x / taylor_determinant c (real_to_complex C k M α ∘ b) x) := mul_left_cancel₀ (pow_ne_zero j n1) (by
        rw [← mul_assoc, ← hs x n1 _ (q_bracket_bound J), ← hs x n1 _ (q_bracket_bound b), ← pm_identity J x o.1, ← pm_identity b x o.1]
        field_simp)
      change (aeval m _).1 x * taylor_determinant c (real_to_complex C k M α ∘ J) x - (aeval m _).1 x * taylor_determinant c (real_to_complex C k M α ∘ b) x = 0
      rw [vec_mul_matrix_col_expansion, vec_mul_matrix_col_expansion, hs x n1 _ (ev_negation_identity b), hs x n1 _ (ev_negation_identity J), (m_divisible_by_three _).2 _ (ar x o), (m_divisible_by_three _).2 _ (ar x o), e, choice_q_H_pi_bound _ _ (al x o J)]
      field_simp
      ring)
  have e0 := X.ne.1
  obtain ⟨omega_singleton, hω⟩ := (X.loc (e ^ k' * τ (m t₀)) (by
    rw [map_mul, map_pow, (X.ev _).1]; exact mul_ne_zero (pow_ne_zero _ e0) n0)).exists_left_inv
  obtain ⟨ω, h_omega_ge_half⟩ : ∃ ω, ω = (R.ev e ^ k * coefficient_true_branch C i₀ y)⁻¹ • omega_singleton := ⟨_, rfl⟩
  have h_eval_expand : ∀ q, R.ev (ω * H q) = proportional_entries_from (C.θ M) t₀ y q.1 * (h_lift_zmod C k α q.2 y / coefficient_true_branch C i₀ y) := fun q => by
    have := congrArg R.ev hω
    rw [map_mul, map_one] at this
    simp only [h_omega_ge_half, H, map_mul, map_pow, map_smul, eq_inv_of_mul_eq_one_left this, (X.ev _).1, smul_eq_mul]
    change _ * (_ * witt_vector_twist C M t₀ y)⁻¹ * (_ * (witt_vector_twist C M q.1 y * h_lift_zmod C k α q.2 y)) = witt_vector_twist C M q.1 y / witt_vector_twist C M t₀ y * _
    field_simp
    ring
  let Q' := fun J => rename (fun t => (t, Sum.inl (β := Fin (C.r 3)) i₀)) (map algebraic_closure_Q_in_C.subtype (Λ (Q J)))
  have volume_bound_measure : ∀ J, aeval (fun q => ω * H q) (Q' J) =
      τ (aeval m (map algebraic_closure_Q_in_C.subtype (Λ (Q J)))) * (ω * e ^ (k' + k) * τ (η (.inl i₀))) ^ j := fun J => by
    rw [aeval_rename, aeval_map_subtype_eq_aeval, ← matrix_entrywise_analytic_complex_structure_analytic_matrices.graded_finite_generation.aeval_scaled_homogeneous_graded_module_integrality _ _ (ev_negation_identity J)]
    exact congrArg (aeval · _) (funext fun t => by simp only [Function.comp, H, map_mul]; ring)
  have zero_pos_def : (R.ideal_map_preservation (H ∘ b)).det ≠ 0 := fun q => by
    have := congrArg R.ev q
    rw [hD, map_smul, map_mul, map_pow, (X.ev _).1, map_zero] at this
    exact mul_ne_zero X.ne.2 (mul_ne_zero (pow_ne_zero _ e0) vanishing_propagation) this
  have key : ∀ t (x : A) (y : _ → A), (R.ideal_map_preservation (H ∘ b)).det * x = ∑ r, (R.ideal_map_preservation (Function.update (H ∘ b) r (H t))).det * y r →
      aeval (fun q => ω * H q) (Q' b) * x = ∑ r, aeval (fun q => ω * H q) (Q' (Function.update b r t)) * y r :=
    fun t x y q => mul_left_cancel₀ zero_pos_def (by
      rw [mul_left_comm, q, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      have := rel (Function.update b r t)
      rw [map_sub, map_mul, map_mul] at this
      rw [← Function.comp_update, hD, hD, volume_bound_measure, volume_bound_measure, Algebra.smul_def, Algebra.smul_def]
      linear_combination (ω * e ^ (k' + k) * τ (η (.inl i₀))) ^ j * algebraMap ℂ A ν * e ^ j * y r * this)
  have ac : ∀ J ν, vanishing_ideal_cone_geometry ((Q' J).coeff ν) := fun J ν => by
    simp only [Q', ← map_rename, coeff_map]; exact iff_is_algebraic.1 (Subtype.prop _)
  refine ⟨_, inferInstance, fun q => ω * H q, fun j => (t₀, j), Q' b, fun t r => Q' (Function.update b r t),
    fun ν => ⟨ac _ _, fun _ _ => ac _ _⟩, fun q => ?_, ?_, fun j f q => ?_, fun t => ?_⟩
  · exact (h_eval_expand q).symm ▸ (ar y h _).mul ((ratio_nonvanishing_and_growth_bound c a2 field_special_element_in_closure combined_symplectic_specialization_result pc hk g h a i₀).1 _)
  · rw [aeval_map_subtype_eq_aeval, aeval_rename, ← l1, ← (m_divisible_by_three _).2 _ (ar y h)]
    exact congrArg (eval · _) (funext fun t => (h_eval_expand _).trans ((congrArg _ (div_self h0)).trans (mul_one _)))
  · obtain rfl : f = η j := Subtype.ext q
    simp only [H, he, h_omega_ge_half, map_mul, smul_mul_assoc]
    exact congrArg _ (by linear_combination e ^ k * τ (η j) * hω)
  obtain ⟨c1, c2⟩ := det_divides_d_power_n R (H ∘ b) (H t)
  subst hb
  refine ⟨key t _ _ ?_, fun a => key t _ _ ?_⟩
  · rw [mul_left_comm, c1, Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ => mul_left_comm _ _ _
  · simp only [Derivation.leibniz, smul_eq_mul]
    rw [mul_add, mul_left_comm, ← mul_assoc _ (H t), c1, c2, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun r _ => by simp only [Function.comp]; ring

variable {t : Fin (C.r 3) → symplectic_family_condition D} (ht : ∀ i, (t i).1 = coefficient_true_branch C i) (a : D.matroid_isomorphism D α) (b : map_submodule_by_linear D α y = y)
include ht
omit a2 hc ce cn lv le_H_plus_one_times_pi field_special_element_in_closure combined_symplectic_specialization_result wz disjoint_complement_and_subgroup sl pc hk g h hI h0 in
theorem determinant_explicit_formula : (embed_single_slice R ((fun i => e' * τ (t i)) ∘ I)).det = (R.ev e ^ k * coefficient_true_branch C i₀ y)⁻¹ ^ (c.N + 1) * ν *
    (R.ev e ^ ((c.N + 1) * k + 1) * taylor_determinant c (witt_vector_twist C 3 ∘ I) y) := by
  rw [← ev_of_matrix_det_eq_det, show (R.ideal_map_preservation ((fun i => e' * τ (t i)) ∘ I)).det = _ from X.log_ratio_expr he (t ∘ I) ⟨_, (iterated_product_property c wo (F := witt_vector_twist C 3 ∘ I)
    fun _ => componentwise_preserves_property w _).1⟩ (congrArg (taylor_determinant c) (funext fun i => (ht (I i)).symm)), map_smul, map_mul, map_pow, (X.ev _).1]
  rfl
omit a2 hc ce cn lv le_H_plus_one_times_pi field_special_element_in_closure combined_symplectic_specialization_result wz disjoint_complement_and_subgroup sl pc hk g h in
theorem determinant_nonzero_diagonalization_polynomial_relations : (embed_single_slice R ((fun i => e' * τ (t i)) ∘ I)).det ≠ 0 := (determinant_explicit_formula X wo w he ht).trans_ne (mul_ne_zero (mul_ne_zero (pow_ne_zero _
  (inv_ne_zero (mul_ne_zero (pow_ne_zero _ X.ne.1) h0))) X.ne.2) (mul_ne_zero (pow_ne_zero _ X.ne.1) hI))
include a b
theorem posdef_inverse_sum_quadratic_bound : ∃ ψ, R.Sub ψ (G * le_pow_base_bound α * B) ∧ ∃ l, l = (G * le_pow_base_bound α * B).det ^ k ∧ (∀ i (f : symplectic_family_condition D), f.1 = e_is_idempotent α k (coefficient_true_branch C i) →
    e' * τ f = l • ψ (e' * τ (t i))) ∧ vanishing_ideal_cone_geometry l ∧ l ≠ 0 ∧ ∃ (ι : Type) (_ : Fintype ι) (Γ : ι → A) (u u' : Fin (C.r 3) → ι)
    (P : MvPolynomial ι ℂ) (Q : ι → Fin (c.N + 1) → MvPolynomial ι ℂ), (∀ ν, vanishing_ideal_cone_geometry (P.coeff ν) ∧ ∀ t r, vanishing_ideal_cone_geometry ((Q t r).coeff ν)) ∧
    (∀ t, vanishing_ideal_cone_geometry (R.ev (Γ t))) ∧ R.ev (aeval Γ P) = 1 ∧ (∀ i, Γ (u i) = e' * τ (t i) ∧ Γ (u' i) = l • ψ (e' * τ (t i))) ∧
    (∀ a t, aeval Γ P * R.d a (Γ t) = ∑ r, aeval Γ (Q t r) * R.d a (Γ (u (I r)))) ∧
    ∃ J, (∀ r s, vanishing_ideal_cone_geometry (J r s)) ∧ (of fun r s => R.ev (aeval Γ (Q (u' (I r)) s))) = l • J ∧
      J * embed_single_slice R ((fun i => e' * τ (t i)) ∘ I) = embed_single_slice R ((fun i => e' * τ (t i)) ∘ I) * fromBlocks_2 1 0 (G * le_pow_base_bound α * B) := by
  obtain ⟨ψ, s1, s2⟩ := X.sub α a b
  obtain ⟨M, -, -, f₁, -⟩ := existence_of_divisibility_bound c lv wo sl w a
  obtain ⟨ι, _, Γ, u, P, Q, p1, p2, two_pow_le_ack_three, pow_four_le_two_pow, ad_H_is_diagonalizable⟩ := existence_polynomial_relation_system X a2 hc ce cn lv le_H_plus_one_times_pi field_special_element_in_closure combined_symplectic_specialization_result wo wz disjoint_complement_and_subgroup sl pc hk w g h h0 hI he a
  generalize G * le_pow_base_bound α * B = T at s1 s2 ⊢
  have e1 : ∀ i (f : symplectic_family_condition D), f.1 = e_is_idempotent α k (coefficient_true_branch C i) → e' * τ f = T.det ^ k • ψ (e' * τ (t i)) := fun i f q => by
    rw [he, smul_mul_assoc, smul_mul_assoc, s2 k (t i) f (by rw [q, ht]), map_smul, smul_comm]
  have e2 := fun i => pow_four_le_two_pow (.inl i) _ (ht i)
  have g_inverse_lipschitz := fun i => pow_four_le_two_pow (.inr i) ⟨_, (f₁ i).1⟩ rfl
  have eventually_property_c_at_top := fun i => (g_inverse_lipschitz i).trans (e1 i _ rfl)
  have bounded_height_and_index_main_implication : R.ev e' * coefficient_true_branch C i₀ y = 1 := by
    rw [he, map_smul, map_pow, smul_eq_mul, mul_assoc, inv_mul_cancel₀ (mul_ne_zero (pow_ne_zero _ X.ne.1) h0)]
  have nonzero_weight_existence_main_implication_chains_2 : R.ev (Γ (u (.inr i₀))) = T.det ^ k := by rw [eventually_property_c_at_top, map_smul, (s1 _).1, map_mul, (X.ev _).1, ht, bounded_height_and_index_main_implication, smul_eq_mul, mul_one]
  have p_adic_prime_nonzero : T.det ^ k ≠ 0 := by
    rw [← nonzero_weight_existence_main_implication_chains_2, g_inverse_lipschitz, map_mul, (X.ev _).1]
    exact mul_ne_zero (left_ne_zero_of_mul_eq_one bounded_height_and_index_main_implication) (div_ne_zero (b.symm ▸ h0) (pow_ne_zero _ (eval_nonvanishing cn a h.1)))
  refine ⟨ψ, s1, _, rfl, e1, nonzero_weight_existence_main_implication_chains_2 ▸ p2 _, p_adic_prime_nonzero, ι, inferInstance, Γ, u ∘ .inl, u ∘ .inr, P, Q, p1, p2, two_pow_le_ack_three, fun i => ⟨e2 i, eventually_property_c_at_top i⟩,
    fun a t => (ad_H_is_diagonalizable t).2 a, _, fun r s => ?_, (smul_inv_smul₀ p_adic_prime_nonzero _).symm, ?_⟩
  · exact (nonzero_weight_existence_main_implication_chains_2 ▸ p2 _ : vanishing_ideal_cone_geometry _).inv.mul (by rw [of_apply, aeval_map_subtype_eq_aeval]; exact eval_polynomial_algebraic (fun ν => (p1 ν).2 _ _) p2)
  rw [smul_mul_assoc, inv_smul_eq_iff₀ p_adic_prime_nonzero, ← sub_composition s1]
  ext r j
  refine Fin.cases ?_ (fun j => ?_) j
  · have := congrArg R.ev (ad_H_is_diagonalizable (u (.inr (I r)))).1
    simp only [map_mul R.ev (aeval _ _), two_pow_le_ack_three, one_mul, map_sum, e2, eventually_property_c_at_top, map_smul] at this
    exact this.symm
  · have := congrArg R.ev ((ad_H_is_diagonalizable (u (.inr (I r)))).2 j)
    simp only [map_mul R.ev (aeval _ _), two_pow_le_ack_three, one_mul, map_sum, e2, eventually_property_c_at_top, Derivation.map_smul, map_smul] at this
    exact this.symm

variable {O : ValuationSubring ℂ} {γ : O.ValueGroup} (h_gamma_lt : 1 < γ)
  (hγ : ∀ v μ, v ≠ 0 → D.pm y *ᵥ v = v → le_pow_base_bound α *ᵥ v = μ • v → O.valuation μ = γ)
include hγ
omit a2 hc ce cn lv le_H_plus_one_times_pi field_special_element_in_closure combined_symplectic_specialization_result wo wz disjoint_complement_and_subgroup sl pc hk w g h h0 hI he ht in
theorem eigenvalue_valuation_equals_gamma {ξ : Fin c.N → ℂ} {μ : ℂ} (n : ξ ≠ 0) (q : (G * le_pow_base_bound α * B) *ᵥ ξ = μ • ξ) : O.valuation μ = γ :=
  hγ (B *ᵥ ξ) μ (fun z => n (by rw [← one_mulVec ξ, ← X.gb.1, ← mulVec_mulVec, z, mulVec_zero]))
    (by rw [mulVec_mulVec, (X.iterated_power_tower_bounded_height_finiteness a b).1]) (by rw [mulVec_mulVec, (X.iterated_power_tower_bounded_height_finiteness a b).2.1, ← mulVec_mulVec, q, mulVec_smul])
include h_gamma_lt
theorem residue_field_frobenius_power_identity (block_index_injection : nonsingular_matrix_diagonalization) (sp : ⨆ μ, Module.End.eigenspace (le_pow_base_bound α).mulVecLin μ = ⊤) : ∃ (P : sq_matrix c.N ℂ) (Λ : Fin c.N → ℂ), P.det ≠ 0 ∧
    P⁻¹ * G * le_pow_base_bound α * (B * P) = diagonal Λ ∧ (∀ a, vanishing_ideal_cone_geometry (Λ a)) ∧ ∀ i j, vanishing_ideal_cone_geometry (embed_single_slice (quarter_min R P) ((fun i => e' * τ (t i)) ∘ I) i j) := by
  obtain ⟨ψ, -, l, -, -, -, -, ι, _, Γ, u, u', P, Q, -, p2, -, pow_four_le_two_pow, -, J, delta_x_expansion_sum, -, delta_eq_difference⟩ :=
    posdef_inverse_sum_quadratic_bound X a2 hc ce cn lv le_H_plus_one_times_pi field_special_element_in_closure combined_symplectic_specialization_result wo wz disjoint_complement_and_subgroup sl pc hk w g h h0 hI he ht a b
  obtain ⟨P, Λ, p, q_bracket_bound, pm_identity, ev_negation_identity⟩ := block_index_injection _ J _ _ delta_x_expansion_sum (fun i => by have := p2 (u (I i)); rwa [(pow_four_le_two_pow _).1] at this) (determinant_nonzero_diagonalization_polynomial_relations X wo w h0 hI he ht) delta_eq_difference
    (eq_top_iff.2 fun ξ _ => by
      rw [← one_mulVec ξ, ← X.gb.1, ← mulVec_mulVec]
      refine (sp.ge.trans (iSup_le fun μ v q => ?_ : _ ≤ Submodule.comap G.mulVecLin
        (⨆ μ, Module.End.eigenspace (G * le_pow_base_bound α * B).mulVecLin μ))) (Submodule.mem_top (x := B *ᵥ ξ))
      refine Submodule.mem_iSup_of_mem μ (Module.End.mem_eigenspace_iff.2 ?_)
      rw [mulVecLin_apply, mulVecLin_apply, mulVec_mulVec, (X.iterated_power_tower_bounded_height_finiteness a b).2.2, ← mulVec_mulVec,
        show le_pow_base_bound α *ᵥ v = μ • v from Module.End.mem_eigenspace_iff.1 q, mulVec_smul]) fun q => by
      obtain ⟨ξ, n, q⟩ := exists_mulVec_eq_zero_iff.2 q
      rw [sub_mulVec, sub_eq_zero, one_mulVec] at q
      exact h_gamma_lt.ne ((map_one _).symm.trans (eigenvalue_valuation_equals_gamma X a b hγ n (q.trans (one_smul _ _).symm)))
  exact ⟨P, Λ, p, by rw [← nonsing_inv_mul_cancel_left _ (diagonal Λ) p.isUnit, ← q_bracket_bound]; simp only [Matrix.mul_assoc], pm_identity,
    (scaled_factorization R P _).symm ▸ ev_negation_identity⟩
theorem bounded_denominators_over_number_field (li : derivative_evaluation_bound) {Λ : Fin c.N → ℂ} (d : G * le_pow_base_bound α * B = diagonal Λ) (pm_identity : ∀ a, vanishing_ideal_cone_geometry (Λ a))
    (ev_negation_identity : ∀ i j, vanishing_ideal_cone_geometry (embed_single_slice R ((fun i => e' * τ (t i)) ∘ I) i j)) :
    ∃ (K : vector_field_and_frame_conditions) (c : ℕ), FiniteDimensional ℚ K ∧ ∀ M, N.spectral_gap_data K (R.derivation_orbit_set (fun i => e' * τ (t i)) M) (2 ^ (M + 2) ^ c) := by
  obtain ⟨ψ, s, l, -, -, l1, p_adic_prime_nonzero, ι, _, Γ, u, u', P, Q, p1, p2, two_pow_le_ack_three, pow_four_le_two_pow, ad_H_is_diagonalizable, J, -, delta_x_expansion_sum, delta_eq_difference⟩ :=
    posdef_inverse_sum_quadratic_bound X a2 hc ce cn lv le_H_plus_one_times_pi field_special_element_in_closure combined_symplectic_specialization_result wo wz disjoint_complement_and_subgroup sl pc hk w g h h0 hI he ht a b
  have v : ∀ i, O.valuation (Λ i) = γ := fun i => eigenvalue_valuation_equals_gamma X a b hγ (ξ := Pi.single i 1) (by simp) (by
    rw [d, diagonal_mulVec_single, ← Pi.single_smul]; rfl)
  rw [d] at s delta_eq_difference
  obtain ⟨K, m, f, H⟩ := li A _ R ι _ Γ (u ∘ I) (u' ∘ I) P Q l Λ p1 l1 (fun i => ⟨pm_identity i, fun r => by
    rw [Function.comp_apply, (pow_four_le_two_pow _).1]; exact ev_negation_identity r i.succ⟩) p2 two_pow_le_ack_three ad_H_is_diagonalizable (fun w r => by
      rw [Function.comp_apply, Function.comp_apply, (pow_four_le_two_pow _).1, (pow_four_le_two_pow _).2, smul_linearity_diagonalization_polynomial_relations, diagonal_sub_formula s, mul_assoc]) fun w' n => by
    have valuation_power_set_bound : O.valuation (w'.map Λ).prod = γ ^ w'.length := by
      clear n
      induction w' with
      | nil => simp
      | cons i w ih => rw [List.map_cons, List.prod_cons, map_mul, ih, v, List.length_cons, pow_succ']
    refine left_ne_zero_of_mul (b := (embed_single_slice R ((fun i => e' * τ (t i)) ∘ I)).det) ?_
    rw [← det_mul, show (of fun r s => R.ev (aeval Γ (Q ((u' ∘ I) r) s))) = l • J from delta_x_expansion_sum, mul_smul, ← smul_sub, smul_mul_assoc,
      sub_mul, delta_eq_difference, smul_mul_assoc, one_mul, ← mul_one (_ • embed_single_slice R _), smul_mul_assoc, ← mul_smul_comm, ← mul_sub, diagonal_cons_identity,
      smul_one_eq_diagonal, diagonal_sub, det_smul, det_mul, det_diagonal]
    refine mul_ne_zero (pow_ne_zero _ p_adic_prime_nonzero) (mul_ne_zero (determinant_nonzero_diagonalization_polynomial_relations X wo w h0 hI he ht) (Finset.prod_ne_zero_iff.2 fun i _ q => ?_))
    have q := valuation_power_set_bound.symm.trans (congrArg O.valuation (sub_eq_zero.1 q))
    have := pow_lt_pow_right₀ h_gamma_lt (show 1 < w'.length from n)
    rw [pow_one, q] at this
    revert this
    exact Fin.cases (fun q => h_gamma_lt.not_gt (q.trans_eq (map_one _))) (fun i q => q.ne (v i).symm) i
  exact ⟨K, m, f, fun M => (H M).imp fun _ q => ⟨q.1, q.2.1, fun x ⟨i, w, n, e⟩ => q.2.2 x ⟨u i, w, n, (pow_four_le_two_pow i).1.symm ▸ e⟩⟩⟩

omit X w g h h0 hI he ht a b h_gamma_lt hγ in
theorem eval2_hom_from_subring (ex : integral_extension_existence) (fiber_norm_scaling : eigenspace_valuation_result) (block_index_injection : nonsingular_matrix_diagonalization) (li : derivative_evaluation_bound) (sz : self_referential_le_bound_2) : integral_domain_embedding_with_height_bound := fun D C c k w ζ z y g h => by
  classical
  obtain ⟨A, _, _, R₀, τ, e, B₀, G₀, x1, c0_prime_bound, n0_times_c0_cubed_bound, delta_le_v0_times_two_pow_T, n_is_positive_choice_cardinality_bounds, n_le_T_choice_cardinality_bounds_3, bound_256C_h_le_C0_v0_2T, bound_512C_sq_le_C0⟩ := ex D c y h.1
  have X₀ : root_system_parameters c y R₀ τ e B₀ G₀ 1 :=
    ⟨x1, c0_prime_bound, ⟨n0_times_c0_cubed_bound, delta_le_v0_times_two_pow_T⟩, ⟨n_is_positive_choice_cardinality_bounds, one_ne_zero⟩, n_le_T_choice_cardinality_bounds_3, fun k f w q => (one_smul _ _).trans (bound_256C_h_le_C0_v0_2T k f w q), bound_512C_sq_le_C0⟩
  have index_three := (C.base 3 three_pos dvd_rfl).1
  obtain ⟨i₀, h0⟩ : ∃ i, coefficient_true_branch C i y ≠ 0 := Function.ne_iff.1 (index_three.model.ne y h.1)
  obtain ⟨I, hI⟩ : ∃ I, taylor_determinant c (witt_vector_twist C 3 ∘ I) y ≠ 0 := (wz D 3 _ _ _ three_pos dvd_rfl index_three c y h.1).2
  obtain ⟨t, ht⟩ : ∃ t : _ → symplectic_family_condition D, ∀ i, (t i).1 = coefficient_true_branch C i := ⟨fun i => ⟨coefficient_true_branch C i, index_three.jet_implies i⟩, fun _ => rfl⟩
  obtain ⟨e', he⟩ : ∃ e', e' = (R₀.ev e ^ k * coefficient_true_branch C i₀ y)⁻¹ • e ^ k := ⟨_, rfl⟩
  obtain ⟨g₀, a₀, b₀, sp, O, γ, h_gamma_lt, hγ⟩ := fiber_norm_scaling D y h
  obtain ⟨P, Λ, p, q_bracket_bound, pm_identity, ev_negation_identity⟩ := residue_field_frobenius_power_identity X₀ a2 hc ce cn lv le_H_plus_one_times_pi field_special_element_in_closure combined_symplectic_specialization_result wo wz disjoint_complement_and_subgroup sl pc hk w g h h0 hI he ht a₀ b₀ h_gamma_lt hγ block_index_injection sp
  have X := X₀.quarter_min p
  replace he : e' = ((quarter_min R₀ P).ev e ^ k * coefficient_true_branch C i₀ y)⁻¹ • e ^ k := he
  generalize quarter_min R₀ P = R, B₀ * P = B, P⁻¹ * G₀ = G, P.det * 1 = ν at X he q_bracket_bound ev_negation_identity
  obtain ⟨K₁, c₁, f₁, H₁⟩ := bounded_denominators_over_number_field X a2 hc ce cn lv le_H_plus_one_times_pi field_special_element_in_closure combined_symplectic_specialization_result wo wz disjoint_complement_and_subgroup sl pc hk w g h h0 hI he ht a₀ b₀ h_gamma_lt hγ li q_bracket_bound pm_identity ev_negation_identity
  have vanishing_propagation := determinant_nonzero_diagonalization_polynomial_relations X wo w h0 hI he ht
  have e0 := X.ne.1
  have weight_bound_mul := X.ne.2
  have PD : ∀ α, D.matroid_isomorphism D α → map_submodule_by_linear D α y = y → ∃ ψ, R.Sub ψ (G * le_pow_base_bound α * B) ∧ (∀ i (f : symplectic_family_condition D), f.1 = e_is_idempotent α k (coefficient_true_branch C i) →
      e' * τ f = (G * le_pow_base_bound α * B).det ^ k • ψ (e' * τ (t i))) ∧ ∀ r s, vanishing_ideal_cone_geometry ((G * le_pow_base_bound α * B) r s) := fun α a b => by
    obtain ⟨ψ, s, l, rfl, q, -, -, ι, _, Γ, u, u', P, Q, -, -, -, -, -, J, delta_x_expansion_sum, -, delta_eq_difference⟩ :=
      posdef_inverse_sum_quadratic_bound X a2 hc ce cn lv le_H_plus_one_times_pi field_special_element_in_closure combined_symplectic_specialization_result wo wz disjoint_complement_and_subgroup sl pc hk w g h h0 hI he ht a b
    exact ⟨ψ, s, q, fun r s => (intertwining_preserves_algebraicity delta_x_expansion_sum ev_negation_identity vanishing_propagation delta_eq_difference).2 r.succ s.succ⟩
  choose ψ s1 s2 cancellation_mod_three using PD
  obtain ⟨n, hn⟩ : ∃ n, n = (R.ev e ^ k * coefficient_true_branch C i₀ y)⁻¹ := ⟨_, rfl⟩
  have n0 : n ≠ 0 := hn ▸ inv_ne_zero (mul_ne_zero (pow_ne_zero _ e0) h0)
  obtain ⟨z', hz⟩ : ∃ z', z' = z * n ^ ((c.N + 1) * k + 1) / (n ^ (c.N + 1) * ν) ^ k := ⟨_, rfl⟩
  have az : vanishing_ideal_cone_geometry z' := by
    have o := (D.tag_of 3).one_mem
    have := ((ratio_nonvanishing_and_growth_bound c a2 field_special_element_in_closure combined_symplectic_specialization_result pc hk g h ((lv D 3).2 1 (group_action_analytic_solution.polynomial_data_structure.membership_implies_condition o)) i₀).2 (I, 0, I 0)).mul
      ((intertwining_preserves_algebraicity ev_negation_identity ev_negation_identity vanishing_propagation rfl).1.pow k).inv
    rw [sign_form, sum_family_eventually_eq c (F' := coefficient_true_branch C ∘ I) (fun j x m => by
      rcases eq_or_ne j 0 with rfl | n
      · rw [Function.update_self, eval_equiv_construction]; exact twist_trivial_on_invariant cn (componentwise_preserves_property w _) o m
      · rw [Function.update_of_ne n]) h.1, ← pow_succ', Nat.sub_add_cancel w.1, determinant_explicit_formula X wo w he ht, ← hn] at this
    convert this using 1
    replace hI : taylor_determinant c (coefficient_true_branch C ∘ I) y ≠ 0 := hI
    change _ = _ * ((_ * (_ * taylor_determinant c (coefficient_true_branch C ∘ I) y)) ^ k)⁻¹
    have mu_is_nonzero := mul_ne_zero (pow_ne_zero (c.N + 1) n0) weight_bound_mul
    generalize n ^ (c.N + 1) * ν = μ, (c.N + 1) * k + 1 = j at hz mu_is_nonzero ⊢
    rw [hz, hn, inv_pow]
    simp only [mul_pow, ← pow_mul, mul_comm j k]
    field_simp
  rw [← hn] at he
  obtain ⟨l, l1, choice_q_H_pi_bound⟩ := existence_algebraic_additive_map
  let E : Option (Fin c.N × Fin c.N × Fin D.n × Fin D.n) → ℂ := fun o => o.elim z' fun q => l (G q.1 q.2.2.1 * B q.2.2.2 q.2.1)
  haveI := IntermediateField.finiteDimensional_adjoin (S := Set.range E) (K := ℚ) (Set.forall_mem_range.2 fun o =>
    IsAlgebraic.isIntegral (Option.rec az (fun _ => (choice_q_H_pi_bound _).1) o))
  let K := K₁ ⊔ IntermediateField.adjoin ℚ (Set.range E)
  obtain ⟨d₀, d1, d2⟩ := finite_set_integrality_bound (k := K) (Finset.univ.image E) fun a m => (le_sup_right : _ ≤ K)
    (IntermediateField.subset_adjoin _ _ (by simpa using m))
  replace d2 := fun o => d2 _ (Finset.mem_image_of_mem E (Finset.mem_univ o))
  obtain ⟨m, m0, hm⟩ := lift_matrix_invariance h.1
  obtain ⟨c₂, H₂⟩ := sz K c.N k
  obtain ⟨c₀, H₀⟩ : rho_structure fun W => (W + (2 * W ^ c₁ + m * d₀ * (D.n * D.n + 1))) ^ c₂ := by pb
  refine ⟨A, inferInstance, inferInstance, R, τ, e', K, c₀, t, X.dom, X.loc, fun q => ?_, inferInstance, fun f => (X.ev f).2, ht,
    ⟨I, (ev_of_matrix_det_eq_det R _).trans_ne vanishing_propagation⟩, fun q M p => ?_⟩
  · have := congrArg R.ev (he.symm.trans q)
    rw [map_smul, map_pow, map_zero] at this
    exact mul_ne_zero n0 (pow_ne_zero _ e0) this
  obtain ⟨d₁, p₁, b₁, j₁⟩ := integrality_bound_existence (H₁ (M + 1))
  have pp : 0 < d₁ * (q * (m * d₀ * (D.n * D.n + 1))) := by positivity
  obtain ⟨d, u1, double_submodule_via_product, triple_product_of_t_minus_one_is_zero⟩ := H₂ A R _ {α // character_span_and_polynomial_separation D q α ∧ map_submodule_by_linear D α y = y} (fun i => e' * τ (t i)) (fun α => ψ α α.2.1.1 α.2.2)
    (fun α => G * le_pow_base_bound α.1 * B) z' M (2 * (M + q + 2) ^ c₁ + (q + m * d₀ * (D.n * D.n + 1))) (fun α => s1 _ _ _) (integral_set_from_bound pp (by
      rw [pow_add, pow_add]
      exact Nat.mul_le_mul (b₁.trans (Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))))
        (Nat.mul_le_mul Nat.lt_two_pow_self.le Nat.lt_two_pow_self.le)) (by
      rintro x (o | rfl | ⟨α, r, s, rfl⟩)
      · exact bounded_integral_element_bounded_integrality.up ⟨(le_sup_left : _ ≤ K) (j₁ x o).1, (j₁ x o).2⟩ (dvd_mul_right _ _) pp
      · exact (d2 none).up ⟨d₁ * q * m * (D.n * D.n + 1), by ring⟩ pp
      have := (choice_q_H_pi_bound 1).2 _ (cancellation_mod_three _ α.2.1.1 α.2.2 r s)
      rw [l1, mul_one] at this
      rw [← this, show (G * le_pow_base_bound α.1 * B) r s = ∑ o : Fin D.n × Fin D.n, α.1 o.2 o.1 * (G r o.2 * B o.1 s) by
        simp only [mul_apply, Fintype.sum_prod_type, Finset.sum_mul, map_apply, mul_comm (G _ _), mul_assoc], map_sum]
      refine (integrality_sum_finite (D := q * m * d₀) (m := D.n * D.n + 1) (fun o _ => ?_) (by simp)).up ⟨d₁, by ring⟩ pp
      rw [(choice_q_H_pi_bound _).2 _ (isAlgebraic_rat ℚ _)]
      exact (hm K q _ p α.2.1 α.2.2 _ _).mul (d2 (some (r, s, o.2, o.1)))))
  have le : (2 : ℝ) ^ (M + (2 * (M + q + 2) ^ c₁ + (q + m * d₀ * (D.n * D.n + 1))) + 2) ^ c₂ ≤ 2 ^ (M + q + 2) ^ c₀ :=
    pow_le_pow_right₀ one_le_two (le_of_eq_of_le (congrArg (· ^ c₂) (by ring)) (H₀ _ (by omega)))
  refine ⟨d, u1, double_submodule_via_product.trans le, fun x o => (triple_product_of_t_minus_one_is_zero x (o.imp_right ?_)).imp_right (And.imp_right fun q τ => (q τ).trans le)⟩
  rintro ⟨⟨f, α, a, one_le_I_one, one_le_two_pow_nat, positive_definite_preserved_by⟩, w', n', rfl⟩
  refine ⟨(⟨α, one_le_I_one, one_le_two_pow_nat⟩, a), w', n', congrArg _ ?_⟩
  obtain ⟨M', -, d', f₂, -⟩ := existence_of_divisibility_bound c lv wo sl w one_le_I_one.1
  have f₀ : ∀ i, D.symplectic_change_of_basis M' k ((coefficient_true_branch C ∘ a.1) i) := fun i => divisibility_preserves_modular_property lv d' (componentwise_preserves_property w (a.1 i))
  have tt : Subtype.val ∘ t = coefficient_true_branch C := funext ht
  let w₁ : symplectic_family_condition D := ⟨_, (iterated_product_property c wo (product_update_split _ f₀ (f₂ a.2.2) a.2.1)).1⟩
  let w₂ : symplectic_family_condition D := ⟨_, (iterated_product_property c wo f₀).1⟩
  have e1 := X.log_ratio_expr he (Function.update (t ∘ a.1) a.2.1 ⟨_, (f₂ a.2.2).1⟩) w₁ (congrArg (taylor_determinant c)
    ((Function.comp_update Subtype.val _ _ _).trans (by rw [← Function.comp_assoc, tt])).symm)
  have e2 := X.log_ratio_expr he (t ∘ a.1) w₂ (congrArg (taylor_determinant c) (congrArg (· ∘ a.1) tt).symm)
  obtain rfl : f = z • (w₁ * w₂ ^ (k - 1)) := Subtype.ext positive_definite_preserved_by
  refine Eq.trans ?_ (congrArg₂ (fun u v => z' • (u * v ^ (k - 1))) ((congrArg (fun F => (R.ideal_map_preservation F).det)
    ((congrArg (Function.update _ _) (s2 α one_le_I_one.1 one_le_two_pow_nat a.2.2 ⟨_, (f₂ a.2.2).1⟩ rfl).symm).trans
      (Function.comp_update (fun f => e' * τ f) (t ∘ a.1) _ _).symm)).trans e1) e2).symm
  change e' ^ ((c.N + 1) * k + 1) * τ (z • (w₁ * w₂ ^ (k - 1))) = _
  generalize (c.N + 1) * k + 1 = j at hz ⊢
  rw [he, smul_pow, ← pow_mul, mul_decompose_succ w.1, smul_pow, smul_mul_smul_comm, ← pow_succ', Nat.sub_add_cancel w.1, smul_smul, hz,
    div_mul_cancel₀ _ (pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ n0) weight_bound_mul)), map_smul, smul_mul_smul_comm, mul_comm z, map_mul, map_pow]
  exact congrArg _ (by ring)

end almost_complex_lattice_automorphic.transcendence_flatness_framework.P
