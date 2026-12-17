import Proofs.equivariance_antisymmetric_forms
import Proofs.polynomial_growth_subring
import Proofs.matrix_trace_growth_bounds

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.transfer_structure_congruence.def_family_of_subgroups
open Matrix Complex automorphic_forms_lie_algebra.B almost_complex_lattice_automorphic.good_tuple_structure_polynomial_representation_and_determinant_solvers Filter Topology Metric
open matrix_quadratic_form_bounds (matrix_over triplet_structure fin_g_coproduct multiplicative_submultiplicative anti_commutes_with_J symm_implies cast_to_complex omega_is_good toR toC extract_row_from_torus den differentiable_on_matrix_subset)
open almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices (integer_cast_bound_at_level)
variable {g : ℕ}

theorem det_power_from_ring_hom {m q : ℕ} (f : triplet_structure (m + 1) →* ℂ) (h : ∀ c : ℂ, f (c • 1) = c ^ q) (a : triplet_structure (m + 1)) (d : a.det ≠ 0) :
    f a ^ (m + 1) = a.det ^ q := by
  have z : ∀ u : triplet_structure (m + 1), u.det ≠ 0 → f u ≠ 0 := fun u p => (((isUnit_iff_isUnit_det u).2 p.isUnit).map f).ne_zero
  have matrix_conjugate : ∀ u a a' : triplet_structure (m + 1), u.det ≠ 0 → u * a = a' * u → f a = f a' := fun u a a' p e =>
    mul_left_cancel₀ (z u p) (by rw [← map_mul, e, map_mul, mul_comm])
  refine diagonal_transvection_induction_of_det_ne_zero (fun a => f a ^ (m + 1) = a.det ^ q) a d (fun D _ => ?_)
    (fun ⟨i, j, nat_log_eval, c⟩ => ?_) fun A B _ _ p p' => by rw [map_mul, det_mul, mul_pow, mul_pow, p, p']
  · have k : ∀ c, f (diagonal D) = f (diagonal fun p => D (p + c)) := fun c =>
      matrix_conjugate ((1 : triplet_structure (m + 1)).submatrix (Equiv.addRight c) id) _ _ (by
        rw [det_permute, det_one, mul_one]; exact Int.cast_ne_zero.2 (Units.ne_zero _)) (Matrix.ext fun p r => by
          rw [mul_diagonal, diagonal_mul]
          by_cases e : p + c = r <;> simp [one_apply, e])
    have := map_prod (f.comp (diagonalRingHom (Fin (m + 1)) ℂ : (Fin (m + 1) → ℂ) →* _)) (fun c p => D (p + c)) Finset.univ
    rw [show (∏ c, fun p => D (p + c)) = fun _ => ∏ p, D p from funext fun p =>
      (Finset.prod_apply _ _ _).trans (Equiv.prod_comp (Equiv.addLeft p) D)] at this
    rw [det_diagonal, ← h, smul_one_eq_diagonal]
    refine Eq.trans ?_ this.symm
    rw [← Fin.prod_const]
    exact Finset.prod_congr rfl fun c _ => k c
  · change f (transvection i j c) ^ _ = (transvection i j c).det ^ q
    have d1 := det_transvection_of_ne i j nat_log_eval c
    have := matrix_conjugate (diagonal fun p => if i = p then 2 else 1) (transvection i j c) (transvection i j (c + c)) (by
      rw [det_diagonal]; simp) (Matrix.ext fun p r => by
        rw [mul_diagonal, diagonal_mul]
        simp only [transvection, Matrix.add_apply, one_apply, single_apply]
        split_ifs <;> first | ring1 | (exfalso; grind))
    rw [← transvection_mul_transvection_same i j nat_log_eval, map_mul] at this
    rw [d1, one_pow, mul_left_cancel₀ (z _ (d1 ▸ one_ne_zero)) (this.symm.trans (mul_one _).symm), one_pow]

def twist_map (τ : triplet_structure g) : triplet_structure g →ₗ[ℂ] matrix_over g ℂ := ⟨⟨fun s => extract_row_from_torus τ * s * ((extract_row_from_torus τ)ᵀ * J (Fin g) ℂ), fun _ _ => by
  rw [Matrix.mul_add, Matrix.add_mul]⟩, fun _ _ => (congrArg (· * _) (Matrix.mul_smul _ _ _)).trans (Matrix.smul_mul _ _ _)⟩
theorem twist_map_apply (τ s : triplet_structure g) : twist_map τ s = extract_row_from_torus τ * s * ((extract_row_from_torus τ)ᵀ * J (Fin g) ℂ) := rfl
theorem twist_map_preserves_symmetry (τ : triplet_structure g) {s : triplet_structure g} (h : s.IsSymm) : anti_commutes_with_J (twist_map τ s) := by
  simp only [anti_commutes_with_J, twist_map_apply, transpose_mul, transpose_transpose, J_transpose, h.eq, Matrix.neg_mul, Matrix.mul_assoc, neg_add_cancel]
theorem twist_map_injective (τ s : triplet_structure g) (h : twist_map τ s = 0) : s = 0 := by
  have e : fromCols (0 : triplet_structure g) (1 : triplet_structure g) * extract_row_from_torus τ = 1 := by simp [extract_row_from_torus, fromCols_mul_fromRows]
  have := congrArg (fun M => fromCols (0 : triplet_structure g) (1 : triplet_structure g) * (M * J (Fin g) ℂ) * (fromCols (0 : triplet_structure g) (1 : triplet_structure g))ᵀ) h
  simp only [twist_map_apply, Matrix.mul_assoc _ _ (J (Fin g) ℂ), J_squared, Matrix.zero_mul, Matrix.mul_zero, Matrix.mul_neg, Matrix.mul_one,
    Matrix.neg_mul, neg_eq_zero] at this
  rwa [← Matrix.mul_assoc, ← Matrix.mul_assoc, e, Matrix.mul_assoc, ← transpose_mul, e, transpose_one, one_mul, mul_one] at this
theorem twist_map_commutator_relation {τ : triplet_structure g} (t : τ ∈ symm_implies g) (s : triplet_structure g) : toC (cast_to_complex τ) * twist_map τ s - twist_map τ s * toC (cast_to_complex τ) = (2 : ℂ) • I • twist_map τ s := by
  obtain ⟨a, -, -, b⟩ := automorphic_forms.integer_matrix_properties.eigenvalue_and_symmetry_properties t
  rw [twist_map_apply, Matrix.mul_assoc _ _ (toC _), Matrix.mul_assoc _ _ (toC _), ← b, ← transpose_mul, Matrix.mul_assoc (J _ _), a,
    ← Matrix.mul_assoc (toC _), ← Matrix.mul_assoc (toC _), a, Matrix.mul_smul, transpose_smul, transpose_mul, J_transpose,
    Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_neg, Matrix.mul_neg, smul_neg, sub_neg_eq_add, two_smul]
theorem twist_map_intertwining (β : multiplicative_submultiplicative g) {τ : triplet_structure g} (t : τ ∈ symm_implies g) (s : triplet_structure g) : β.1.map (Int.castRingHom ℂ) * twist_map τ s =
    twist_map (matrix_quadratic_form_bounds.multiplicative_action_instance β.1 τ) (den β.1 τ * s * (den β.1 τ)ᵀ) * β.1.map (Int.castRingHom ℂ) := by
  have a : β.1.map (Int.castRingHom ℂ) * extract_row_from_torus τ = extract_row_from_torus (matrix_quadratic_form_bounds.multiplicative_action_instance β.1 τ) * den β.1 τ := by
    rw [← fromBlocks_toBlocks (β.1.map _), extract_row_from_torus, extract_row_from_torus, fromBlocks_mul_fromRows, fromRows_mul, matrix_quadratic_form_bounds.multiplicative_action_instance,
      nonsing_inv_mul_cancel_right _ _ (((matrix_quadratic_form_bounds.helper_lemma g).2.1 β).2 τ t).1.isUnit, mul_one, mul_one, one_mul]
    rfl
  have b := congrArg (Int.castRingHom ℂ).mapMatrix (SymplecticGroup.mem_iff'.1 β.2)
  rw [map_mul, map_mul, show (Int.castRingHom ℂ).mapMatrix (J (Fin g) ℤ) = J (Fin g) ℂ by
    ext (i | i) (j | j) <;> simp [J, one_apply]] at b
  replace b : (β.1.map (Int.castRingHom ℂ))ᵀ * (J (Fin g) ℂ * β.1.map (Int.castRingHom ℂ)) = J (Fin g) ℂ :=
    (mul_assoc _ _ _).symm.trans b
  simp only [twist_map_apply, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (den β.1 τ)ᵀ, ← transpose_mul, ← Matrix.mul_assoc _ (den β.1 τ), ← a, transpose_mul, Matrix.mul_assoc,
    Matrix.mul_assoc, b]
theorem twist_map_ring_membership {A : Type} {R : Subring (A → ℂ)} (c : ∀ z, (fun _ => z) ∈ R) {t : A → triplet_structure g} (h : ∀ i j, (fun a => t a i j) ∈ R)
    (φ : matrix_over g ℂ →ₗ[ℂ] ℂ) (s : triplet_structure g) : (fun a => φ (twist_map (t a) s)) ∈ R := by
  have e : ∀ M, φ M = ∑ p, ∑ q, M p q * φ (single p q 1) := fun M => by
    conv_lhs => rw [matrix_eq_sum_single M]
    simp only [map_sum]
    exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by
      rw [← smul_eq_mul, ← map_smul, smul_single, smul_eq_mul, mul_one]
  have o : ∀ p q, (fun a => extract_row_from_torus (t a) p q) ∈ R := Sum.rec h fun p q => c ((1 : triplet_structure g) p q)
  rw [funext fun a => e (twist_map (t a) s)]
  simp only [twist_map_apply, Matrix.mul_apply, transpose_apply]
  exact sum_preserves_S fun p _ => sum_preserves_S fun q _ => mul_mem (sum_preserves_S fun _ _ => mul_mem (sum_preserves_S fun _ _ => mul_mem (o _ _) (c _))
    (sum_preserves_S fun _ _ => mul_mem (o _ _) (c _))) (c _)
def tau_difference_formula (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] : Subring (E → ℂ) where
  carrier := {f | Differentiable ℂ f}
  one_mem' := differentiable_const _
  zero_mem' := differentiable_const _
  neg_mem' := Differentiable.neg
  mul_mem' := Differentiable.mul
  add_mem' := Differentiable.add

variable {D : data_bundle_almost_complex_lattice_automorphic} {b : Fin D.n → matrix_over g ℤ} {π : triplet_structure g → vec_2 D.n ℝ} (h : main_structure_graded_algebra_evaluation_complex D b π)
include h
theorem main_structure_graded_algebra_evaluation_complex.block_to_move_alt : ∃ c : automorphic_forms_lie_algebra.group_action_separation_structure D.L D.y₀ g 0, (∀ τ ∈ symm_implies g, c.morphism_compatibility_structure τ (π τ)) ∧ ∀ Y, anti_commutes_with_J Y → Y ∈ matrix_quadratic_form_bounds.real_span_lie c.h_lift_zmod := by
  obtain ⟨τ₀, t₀, e⟩ := h.bij.2.2 (lift_to_extended_index D)
  let c : automorphic_forms_lie_algebra.group_action_separation_structure D.L D.y₀ g 0 := ⟨fun i => omega_is_good (b i), Fin.elim0, Fin.elim0, τ₀,
    Fintype.linearIndependent_iff.2 fun x e => congrFun (h.coord_injective (R := ℚ) (a₁ := x) (a₂ := 0) (e.trans (map_zero _).symm)),
    fun i j => by
      have := congrArg (Int.castRingHom ℚ).mapMatrix (h.lie i j)
      rw [map_sub, map_mul, map_mul, map_sum] at this
      exact this.trans (Finset.sum_congr rfl fun k _ => (map_zsmul _ _ _).trans (Int.cast_smul_eq_zsmul ℚ _ _).symm),
    fun i => antisymmetric_map (Int.castRingHom ℚ) (h.sp i), fun k => k.elim0, fun k => k.elim0, t₀,
    (((matrix_quadratic_form_bounds.period_domain_axiom_holds_matrix_quadratic_form_bounds g).1 _ t₀).2.2.2.2 _).2 (by rw [Fin.sum_univ_zero, add_zero, h.cast_to_complex _ t₀, rank_equals_kR, e]; simp only [rat_cast_map_compat])⟩
  have r : ∀ x, continuous_linear_map_pi_proj ℝ c x = threshold_count ℝ b x := fun x => by rw [rho_linear_map_apply, rank_equals_kR]; simp only [c, rat_cast_map_compat]
  refine ⟨c, fun τ t => tau_relation_implies c matrix_quadratic_form_bounds.period_domain_axiom_holds_matrix_quadratic_form_bounds t ?_, fun Y y => ?_⟩
  · rw [card_eq_double, z_linear_map_apply, Fin.sum_univ_zero, add_zero, r, h.cast_to_complex τ t]
  · obtain ⟨x, rfl⟩ := h.coord_surjective_onto_special y
    exact (toR_mem_span_toR c _).2 ⟨x, 0, by rw [map_zero, add_zero, r]⟩
theorem main_structure_graded_algebra_evaluation_complex.sym : ∃ S : Submodule ℂ (triplet_structure g), (∀ s, s ∈ S ↔ s.IsSymm) ∧ Module.finrank ℂ S = good_dim D.L D.y₀ := by
  obtain ⟨c, -, y⟩ := h.block_to_move_alt
  obtain ⟨a1, -, -, a2⟩ := matrix_quadratic_form_bounds.slice_lie_algebra_structure_instance g _ c.mem
  obtain ⟨s1, -, s2, -⟩ := a2 _ ((matrix_quadratic_form_bounds.maximal_lie_algebra_slice_properties_hold g _).2.1 _ (good_filter matrix_quadratic_form_bounds.gl_secondary_theorem (tau_relation_holds c matrix_quadratic_form_bounds.period_domain_axiom_holds_matrix_quadratic_form_bounds))).1
  exact ⟨_, fun s => (s1 s).trans ⟨And.left, fun u => ⟨u, y _ (a1 s u).1⟩⟩,
    s2.trans (ext_galois_basis matrix_quadratic_form_bounds.period_domain_axiom_holds_matrix_quadratic_form_bounds matrix_quadratic_form_bounds.gl_secondary_theorem g _ 0 _ _ c D.mem).2.2.1.symm⟩
theorem main_structure_graded_algebra_evaluation_complex.lifted_char_poly_eval : ∃ (F : triplet_structure g → period_domain_seminorm_axiom_bundle D.L D.y₀) (p q : ℕ), 0 < p ∧ 0 < q ∧ (∀ i j, ∃ (φ : matrix_over g ℂ →ₗ[ℂ] ℂ) (s : triplet_structure g), ∀ τ,
    F τ i j = φ (twist_map τ s)) ∧ ∀ τ ∈ symm_implies g, matrix_factorization_of_submodule D.L D.y₀ (π τ) (F τ) ∧ ∀ (β : multiplicative_submultiplicative g) (γ : gl_int D.n), structure_equiv_lift b β.1 γ.1 →
      ∃ u : Matrix _ _ ℂ, integer_cast_bound_at_level D γ * of (F τ) = of (F (matrix_quadratic_form_bounds.multiplicative_action_instance β.1 τ)) * u ∧ u.det ^ p = (den β.1 τ).det ^ q := by
  obtain ⟨S, s, product_distribution_via_fin⟩ := h.sym
  let B := Module.finBasisOfFinrankEq ℂ S product_distribution_via_fin
  obtain ⟨l, hl⟩ := (threshold_count ℂ b).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 h.coord_injective)
  let cg : triplet_structure g →* Module.End ℂ S := ⟨⟨fun a => (LinearMap.mulLeftRight ℂ (a, aᵀ)).restrict fun x u => (s _).2 (by
      rw [LinearMap.mulLeftRight_apply, IsSymm, transpose_mul, transpose_mul, transpose_transpose, ((s x).1 u).eq, mul_assoc]),
    LinearMap.ext fun x => Subtype.ext (show 1 * x.1 * 1ᵀ = x.1 by rw [transpose_one, one_mul, mul_one])⟩,
    fun a a' => LinearMap.ext fun x => Subtype.ext (show a * a' * x.1 * (a * a')ᵀ = a * (a' * x.1 * a'ᵀ) * aᵀ by
      simp only [transpose_mul, mul_assoc])⟩
  obtain ⟨p, q, p0, q0, of_symm_c⟩ : ∃ p q : ℕ, 0 < p ∧ 0 < q ∧ ∀ a : triplet_structure g, a.det ≠ 0 → LinearMap.det (cg a) ^ p = a.det ^ q := by
    cases g with
    | zero => exact ⟨1, 1, one_pos, one_pos, fun a _ => by rw [Subsingleton.elim a 1, map_one, map_one, det_one]⟩
    | succ m =>
      have : Nontrivial S := ⟨⟨1, (s _).2 isSymm_one⟩, 0, fun e => one_ne_zero (congrArg Subtype.val e)⟩
      refine ⟨m + 1, 2 * Module.finrank ℂ S, m.succ_pos, mul_pos two_pos Module.finrank_pos,
        det_power_from_ring_hom (LinearMap.det.comp cg) fun c => ?_⟩
      rw [MonoidHom.comp_apply, show cg (c • 1) = c ^ 2 • 1 from LinearMap.ext fun x => Subtype.ext
        (show c • 1 * x.1 * (c • 1)ᵀ = c ^ 2 • x.1 by
          rw [transpose_smul, transpose_one, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_smul, pow_two]),
        LinearMap.det_smul, map_one, mul_one, pow_mul]
  have k : ∀ τ x, threshold_count ℂ b ((of fun i j => l (twist_map τ (B j)) i) *ᵥ x) = twist_map τ (B.equivFun.symm x) := fun τ x => by
    obtain ⟨z, e⟩ := h.coord_surjective_onto_special (twist_map_preserves_symmetry τ ((s _).1 (B.equivFun.symm x).2))
    rw [← e, ← show l (threshold_count ℂ b z) = z from LinearMap.congr_fun hl z, e, Module.Basis.equivFun_symm_apply, Submodule.coe_sum, map_sum,
      map_sum]
    exact congrArg _ (funext fun i => by simp [mulVec, dotProduct, Finset.sum_apply, mul_comm])
  have max_bound_bounded_arithmetic_instances_3_2 : ∀ {A A' : Matrix (Fin D.n) (Fin (good_dim D.L D.y₀)) ℂ}, (∀ x, threshold_count ℂ b (A *ᵥ x) = threshold_count ℂ b (A' *ᵥ x)) → A = A' := fun e =>
    Matrix.ext fun i j => by simpa using congrFun (h.coord_injective (e (Pi.single j 1))) i
  refine ⟨fun τ i j => l (twist_map τ (B j)) i, p, q, p0, q0, fun i j => ⟨LinearMap.proj i ∘ₗ l, B j, fun _ => rfl⟩, fun τ t =>
    ⟨⟨h.bij.1 t, max_bound_bounded_arithmetic_instances_3_2 fun x => smul_right_injective _ (two_ne_zero (α := ℂ)) ?_, ?_⟩, fun β γ a =>
      ⟨LinearMap.toMatrix B B (cg (den β.1 τ)), max_bound_bounded_arithmetic_instances_3_2 fun x => lift_factorization_existence (w := β.1.map (Int.castRingHom ℂ)) (w' := β⁻¹.1.map (Int.castRingHom ℂ))
        (by rw [← Matrix.map_mul, matrix_quadratic_form_bounds.poly_q.unit_mul_inv]; exact map_one (Int.castRingHom ℂ).mapMatrix) ?_,
        by rw [LinearMap.det_toMatrix, of_symm_c _ (((matrix_quadratic_form_bounds.helper_lemma g).2.1 β).2 τ t).1]⟩⟩⟩
  · have e : toC (matrix_quadratic_form_bounds.cast_to_complex τ) = (2 : ℂ) • threshold_count ℂ b fun i => π τ i := by
      rw [h.cast_to_complex τ t, ← map_smul, ← map_smul]
      exact (coord_map_ring_hom ofRealHom _).trans (congrArg _ (funext fun i => by simp))
    change (2 : ℂ) • _ = (2 : ℂ) • _
    rw [← mulVec_mulVec, automorphic_forms_lie_algebra.gram_matrix_invariance.ad_map_ofReal_compat, h.commutator_x, smul_mulVec, map_smul, k, ← twist_map_commutator_relation t, e, smul_sub, smul_mul_assoc, mul_smul_comm]
  · refine (LinearMap.finrank_range_of_inj ((injective_iff_map_eq_zero _).2 fun x e => ?_)).trans (Module.finrank_fin_fun ℂ)
    exact B.equivFun.symm.map_eq_zero_iff.1 (Subtype.ext (twist_map_injective τ _ ((k τ x).symm.trans ((congrArg _ e).trans (map_zero _)))))
  · obtain ⟨z, rfl⟩ := B.equivFun.surjective x
    refine Eq.trans ?_ (congrArg (fun y => threshold_count ℂ b y * _) (mulVec_mulVec _ _ _))
    rw [← mulVec_mulVec, k, show LinearMap.toMatrix B B (cg (den β.1 τ)) *ᵥ B.equivFun z =
      B.equivFun (cg (den β.1 τ) z) from LinearMap.toMatrix_mulVec_repr B B _ z, LinearEquiv.symm_apply_apply]
    refine (a.map (Int.castRingHom ℂ) _).symm.trans ?_
    rw [k, LinearEquiv.symm_apply_apply, twist_map_intertwining β t]
    rfl

variable {t : vec_2 D.n ℝ → triplet_structure g} (ht : ∀ τ ∈ symm_implies g, t (π τ) = τ)
include ht
theorem main_structure_graded_algebra_evaluation_complex.product_height (fr : realization_and_frame_condition) (theta_specialization : automorphic_forms_lie_algebra.analytic_torsor_property) {f : triplet_structure g → ℂ} (a : differentiable_on_matrix_subset f) (p : automorphic_forms.matrix_trace_polynomial_growth.polynomially_bounded_polynomial_bounded_homomorphism fun τ => ‖f τ‖) : (fun y => f (t y)) ∈ good_tuple_structure_polynomial_representation_and_determinant_solvers.product_height D := by
  obtain ⟨c, o, -⟩ := h.block_to_move_alt
  obtain ⟨_, T, _, -, analytic, -, k⟩ := theta_specialization g _ 0 _ _ c D.mem
  obtain ⟨B, _, _, _, -, -, -, k'⟩ := fr D
  have e : ∀ τ ∈ symm_implies g, of (T fun i j => ∑ l, D.e2 (D.co D.y₀ (π τ)) i l * B l j) = τ := fun τ m =>
    ((k τ _ (o τ m)).2.2 _ (k' _ (h.bij.1 m)).1).1
  refine ⟨⟨fun ξ => f (of (T fun i j => ∑ l, D.e2 ξ i l * B l j)), a.comp (analytic.differentiableOn.comp
    (Differentiable.differentiableOn (differentiable_pi.2 fun i => differentiable_pi.2 fun j => sum_preserves_S (R := tau_difference_formula _) fun l _ =>
      mul_mem (fun ξ => (analytic_matrix_coefficient ξ i l).differentiableAt) (differentiable_const _))) ?_) ?_, fun y m₀ => ?_⟩, ?_⟩
  · rintro _ ⟨y, m, rfl⟩
    exact ⟨y, (k' y m).1⟩
  · rintro _ ⟨y, m₀, rfl⟩
    obtain ⟨τ, m, rfl⟩ := h.bij.2.2 m₀
    exact (congrArg (· ∈ symm_implies g) (e τ m)).mpr m
  · obtain ⟨τ, m, rfl⟩ := h.bij.2.2 m₀
    exact congrArg f ((ht τ m).trans (e τ m).symm)
  · obtain ⟨C, n, c0, p⟩ := p
    have r : matrix_structured_properties D.X fun y => (2 : ℝ) • threshold_count ℝ b y := fun i j => by
      simp only [rank_equals_kR, Matrix.smul_apply, Matrix.sum_apply]
      exact mul_mem (constant_in_growth_subring _) (sum_preserves_S fun l _ => mul_mem ⟨1, 1, fun y _ => (norm_le_pi_norm y l).trans (by simp)⟩ (constant_in_growth_subring _))
    obtain ⟨C', n', p'⟩ := mul_mem (constant_in_growth_subring C) (pow_mem (add_mem (constant_in_growth_subring 1) (sum_preserves_S (s := Finset.univ) fun i _ =>
      matrix_structured_properties.mul (A := fun y => ((2 : ℝ) • threshold_count ℝ b y)ᵀ) (fun i j => r j i) r i i)) n)
    refine ⟨C', n', fun y m₀ => le_trans ?_ ((le_abs_self _).trans (p' y m₀))⟩
    obtain ⟨τ, m, rfl⟩ := h.bij.2.2 m₀
    have := (le_abs_self _).trans (p τ m)
    rw [automorphic_forms.matrix_trace_polynomial_growth.trace_norm_weight, h.cast_to_complex τ m] at this
    beta_reduce
    rw [ht τ m]
    exact this
theorem main_structure_graded_algebra_evaluation_complex.matrix_eq_entrywise (fr : realization_and_frame_condition) (theta_specialization : automorphic_forms_lie_algebra.analytic_torsor_property) (i j : Fin g) : (fun y => t y i j) ∈ good_tuple_structure_polynomial_representation_and_determinant_solvers.product_height D :=
  h.product_height ht fr theta_specialization (f := fun τ => τ i j) (Differentiable.differentiableOn (by simp only [of_apply]; fun_prop))
    ⟨g + 1, 2, by positivity, fun τ m => by
      have a := (automorphic_forms.matrix_trace_polynomial_growth.weight_function_sieve_bilinear_intersection_axioms m).1 i j
      have := automorphic_forms.matrix_trace_polynomial_growth.at_least_one_matrix_trace_polynomial_growth τ
      rw [abs_norm]
      exact (norm_le_abs_re_add_abs_im _).trans ((add_le_add a.2 a.1).trans (by nlinarith))⟩
theorem main_structure_graded_algebra_evaluation_complex.wt (fr : realization_and_frame_condition) (theta_specialization : automorphic_forms_lie_algebra.analytic_torsor_property) : (∀ y, D.is_good_embedding_p_adic_galois_framework y → HasDerivAt (fun s i j => t (y s) i j) 0 0 →
    ∀ i, deriv (fun s => D.co D.y₀ (y s) i) 0 = 0) ∧ ∃ H ∈ good_tuple_structure_polynomial_representation_and_determinant_solvers.product_height D, ∃ p q : ℕ, 0 < p ∧ 0 < q ∧ ∀ τ ∈ symm_implies g, H (π τ) ≠ 0 ∧
      ∀ (β : multiplicative_submultiplicative g) (γ : gl_int D.n), structure_equiv_lift b β.1 γ.1 →
        H (π (matrix_quadratic_form_bounds.multiplicative_action_instance β.1 τ)) ^ p * (den β.1 τ).det ^ q = D.twisted_determinant (integer_cast_bound_at_level D γ) (π τ) ^ p * H (π τ) ^ p := by
  obtain ⟨F, p, q, p0, q0, f1, f2⟩ := h.lifted_char_poly_eval
  obtain ⟨B, T, d, _, -, analytic, ⟨E, e⟩, k⟩ := fr D
  choose φ s f1 using f1
  have k' := fun τ m => (k _ (h.bij.1 m)).2.2.2.2.2 _ (f2 τ m).1
  have d0 : ∀ τ ∈ symm_implies g, d (F τ) ≠ 0 := fun τ m => let ⟨_, a, _, c⟩ := (k' τ m).2; c.trans_ne a
  refine ⟨fun y a z i => ?_, fun y => d (F (t y)), ?_, p, q, p0, q0, fun τ m => ⟨(congrArg (fun x => d (F x)) (ht τ m)).trans_ne (d0 τ m), fun β γ a => ?_⟩⟩
  · have m : ∀ r ∈ ball (0 : ℂ) 1, t (y r) ∈ symm_implies g ∧ D.co D.y₀ (y r) = T (F (t (y r))) := fun r u => by
      obtain ⟨τ, m, c⟩ := h.bij.2.2 (a.2.1 r u)
      rw [← c, ht τ m]
      exact ⟨m, (k' τ m).1.symm⟩
    have vec_val_fin_to_nat_valued : Differentiable ℂ fun x : Fin g → Fin g → ℂ => F (of x) := differentiable_pi.2 fun i => differentiable_pi.2 fun j => by
      simp only [f1]
      exact twist_map_ring_membership (R := tau_difference_formula _) (t := of) differentiable_const (fun i j => show Differentiable ℂ fun x : Fin g → Fin g → ℂ => x i j by
        fun_prop) _ _
    have formal_derivative_coeffwise : DifferentiableAt ℂ (T ∘ fun x : Fin g → Fin g → ℂ => F (of x)) fun i j => t (y 0) i j :=
      .comp _ ((analytic _).2 (d0 _ (m 0 (mem_ball_self one_pos)).1)).differentiableAt (vec_val_fin_to_nat_valued _)
    have d2 := formal_derivative_coeffwise.hasFDerivAt.comp_hasDerivAt 0 z
    have := d2.congr_of_eventuallyEq (f₁ := fun r => D.co D.y₀ (y r))
      (mem_of_superset (ball_mem_nhds 0 one_pos) fun r u => (m r u).2)
    rw [map_zero] at this
    exact (hasDerivAt_pi.1 this i).deriv
  · simp only [e, det_apply', Matrix.mul_apply, of_apply, f1]
    exact sum_preserves_S fun _ _ => mul_mem (const_mem_bounded_diff_on _) (prod_preserves_S fun _ _ => sum_preserves_S fun _ _ => mul_mem (const_mem_bounded_diff_on _) (twist_map_ring_membership const_mem_bounded_diff_on (h.matrix_eq_entrywise ht fr theta_specialization) _ _))
  · obtain ⟨u, u1, double_submodule_via_product⟩ := (f2 τ m).2 β γ a
    obtain ⟨w, -, w_of_EE_identity, w_of_WEx_identity⟩ := (k' τ m).2
    beta_reduce
    rw [ht τ m, ht _ (matrix_quadratic_form_bounds.poly_q.group_action_preserves_subset matrix_quadratic_form_bounds.helper_lemma β m), ← double_submodule_via_product, ← mul_pow, ← mul_pow, w_of_WEx_identity, ← (k _ (h.bij.1 m)).2.2.2.2.1, e,
      show d (integer_cast_bound_at_level D γ * special_theta_set D B (π τ) :) = (E * (integer_cast_bound_at_level D γ * special_theta_set D B (π τ))).det from e _, ← det_mul, ← det_mul]
    exact congrArg (fun M => det M ^ p) ((Matrix.mul_assoc _ _ _).trans ((congrArg (E * ·) (u1.symm.trans
      (by rw [w_of_EE_identity]; exact (Matrix.mul_assoc _ _ _).symm : _ = integer_cast_bound_at_level D γ * special_theta_set D B (π τ) * w))).trans (Matrix.mul_assoc _ _ _).symm))

end almost_complex_lattice_automorphic.transfer_structure_congruence.def_family_of_subgroups
