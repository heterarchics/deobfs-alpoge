import Proofs.block_matrix_sum_equiv_2
set_option autoImplicit false

noncomputable section
namespace matrix_quadratic_form_bounds.compatible_complex_real_algebra_structure
open Matrix Complex Filter Topology Metric matrix_quadratic_form_bounds.number_theoretic_transfer
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (topologically_generates upper_triangle_function sym restrict_upper transcendence_flatness_framework extend_action upper_to_real_block coord_is_special conjugate_by_gamma_group_action_analytic_solution approximation_structure_probabilistic_independence_bounds full_point fiber_action_on_point good_set_conditions generic_lower_right_block matrix_fderiv)
open scoped Kronecker
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

theorem kronecker_from_hypotheses_main : kronecker_from_hypotheses := by
  intro _ h_main_implication g p _ _ R
  have e : ∀ J, generic_lower_right_block (fun a b : p × p => R.Hp a.1 b.1 * R.Hp a.2 b.2) J = generic_lower_right_block R.Hp J ⊗ₖ generic_lower_right_block R.Hp J := fun J => by
    ext a b; simp [generic_lower_right_block]
  refine ⟨⟨⟨⟨fun γ => R.ρ γ ⊗ₖ R.ρ γ, by simp⟩, fun γ δ => by simp only [map_mul, mul_kronecker_mul]⟩,
    ⟨⟨fun a => R.to_matrix_map a ⊗ₖ 1 + 1 ⊗ₖ R.to_matrix_map a, fun a b => by rw [map_add, add_kronecker, kronecker_add]; abel⟩,
      fun c a => by simp [smul_kronecker, kronecker_smul]⟩, fun a b => R.Hp a.1 b.1 * R.Hp a.2 b.2,
    fun v h => e _ ▸ (R.pos v h).kronecker (R.pos v h), fun γ v h => ?_, fun v h w => ?_⟩, fun _ => rfl, fun _ => rfl⟩
  · have : (R.ρ γ ⊗ₖ R.ρ γ).map (Int.cast : ℤ → ℝ) = (R.ρ γ).map Int.cast ⊗ₖ (R.ρ γ).map Int.cast := by ext; simp
    simp only [MonoidHom.coe_mk, OneHom.coe_mk, e, this, ← kroneckerMap_transpose, ← mul_kronecker_mul, R.inv γ v h]
  · have d : ∀ i j, DifferentiableAt ℝ (fun y => generic_lower_right_block R.Hp (upper_to_real_block y) i j) v := fun i j =>
      (AnalyticAt.aeval_mvPolynomial (fun e : topologically_generates g × topologically_generates g => (h_main_implication g).2.1 e.1 e.2 v h) (R.Hp i j)).differentiableAt
    simp only [LinearMap.coe_mk, AddHom.coe_mk, e, mul_add, ← mul_kronecker_mul, mul_one, ← R.shift_deriv v h w]
    ext a b
    simp only [matrix_fderiv, of_apply, kroneckerMap_apply, Matrix.add_apply, fderiv_fun_mul (d _ _) (d _ _), ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, smul_eq_mul]
    ring

theorem span_membership_via_generators {R M N : Type} [CommRing R] [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N] (f : M →ₗ[R] N)
    {s : Set M} {p : Submodule R N} {y : M} (hy : y ∈ Submodule.span R s) (h : ∀ x ∈ s, f x ∈ p) : f y ∈ p :=
  (Submodule.span_le (p := p.comap f)).2 h hy

theorem a1_2 {p R : Type} [Fintype p] [CommRing R] (s : p ≃ p) (A B y : Matrix p p R) :
    (A ⊗ₖ Bᵀ.submatrix s s) *ᵥ (fun e => y e.1 (s e.2)) = fun e => (A * y * B) e.1 (s e.2) := by
  funext e
  simp only [mulVec, dotProduct, kroneckerMap_apply, Matrix.mul_apply, Finset.sum_mul, Fintype.sum_prod_type_right]
  rw [← s.sum_comp fun i => ∑ j, A e.1 j * y j i * B i (s e.2)]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_right_comm _ _ _

theorem stabilizer_uniformity_implication_main : stabilizer_uniformity_implication := by
  intro block_sign_matrix ht pair_four_eq_neg_2 g d e _ _ h S Γ hc hH cn Λ hΛ p hp q hq
  obtain ⟨R, r1, r2⟩ := block_sign_matrix g
  obtain ⟨R', t1, t2⟩ := ht g _ R
  let s := Equiv.prodComm (topologically_generates g) (topologically_generates g)
  replace r1 : ∀ γ, R.ρ γ = kronecker_conjugation_matrix γ := fun γ => ext_iff_mulVec.2 fun x =>
    (r1 γ (of (Function.curry x))).trans (a1_2 (.refl _) _ _ _).symm
  replace r2 : ∀ a, R.to_matrix_map a = commutator_kronecker a := fun a => ext_iff_mulVec.2 fun x => (r2 a (of (Function.curry x))).trans (by
    have u := a1_2 (.refl _) a 1 (of (Function.curry x))
    have v := a1_2 (.refl _) 1 a (of (Function.curry x))
    rw [transpose_one, mul_one] at u
    rw [one_mul] at v
    exact ((sub_mulVec _ _ _).trans (congrArg₂ _ u v)).symm)
  let Φ : ((topologically_generates g × topologically_generates g) × topologically_generates g × topologically_generates g → ℝ) →ₗ[ℝ] indexed_function g ℝ := ⟨⟨fun t => of fun a b => t (a, s b), fun _ _ => rfl⟩, fun _ _ => rfl⟩
  refine fun y hy => span_membership_via_generators _ hy ?_
  rintro _ ⟨y, hy, rfl⟩
  have k := pair_four_eq_neg_2 g d e h S Γ hc cn g ⟨id, Γ.subtype, fun p a => ⟨analyticAt_id, hH p a⟩, fun _ _ _ => rfl⟩ _ R'
    (.span ℤ ((fun (y : indexed_function g ℤ) e => y e.1 (s e.2)) '' Λ)) (fun γ b hb => span_membership_via_generators (mulVecLin (R'.ρ γ.1)) hb (by
      rintro _ ⟨y, hy, rfl⟩
      refine Submodule.subset_span ⟨_, hΛ γ γ.2 y hy, (a1_2 s _ _ y).symm.trans ?_⟩
      rw [mulVecLin_apply, t1, r1]
      congr 2
      ext a b
      simp [kronecker_conjugation_matrix, s, mul_comm])) p hp q hq _ (Submodule.subset_span ⟨y, hy, rfl⟩)
  replace k := span_membership_via_generators (p := span_of_integer_set Λ) Φ k (by
    rintro _ ⟨b, hb, rfl⟩
    change (Φ.toAddMonoidHom.comp ((Int.castAddHom ℝ).compLeft _)) b ∈ span_of_integer_set Λ
    induction hb using Submodule.span_induction with
    | mem x a => obtain ⟨y, hy, rfl⟩ := a; exact Submodule.subset_span ⟨y, hy, rfl⟩
    | zero => rw [map_zero]; exact zero_mem _
    | add a b _ _ u v => rw [map_add]; exact add_mem u v
    | smul c a _ u => rw [map_zsmul]; exact zsmul_mem u c)
  rw [t2, r2] at k
  simp only [id] at k
  generalize upper_to_real_block p.2.1 - upper_to_real_block q.2.1 = a at k ⊢
  have u := a1_2 s (commutator_kronecker a) 1 (int_to_real_matrix y)
  have v := a1_2 s 1 (-commutator_kronecker a) (int_to_real_matrix y)
  rw [transpose_one, submatrix_one_equiv, mul_one] at u
  rw [show (-commutator_kronecker a)ᵀ.submatrix s s = commutator_kronecker a by ext x z; simp [commutator_kronecker, s, Matrix.one_apply, eq_comm], one_mul, mul_neg] at v
  erw [add_mulVec, u, v] at k
  exact (sub_eq_add_neg (commutator_kronecker a * int_to_real_matrix y) (int_to_real_matrix y * commutator_kronecker a)).symm.subst (motive := (· ∈ span_of_integer_set Λ)) k

section
variable (R : Type) [CommRing R]
theorem norm_mul_group_action_estimates (γ δ : multiplicative_submultiplicative g) : coord_is_special R (γ * δ) = coord_is_special R γ * coord_is_special R δ := Matrix.map_mul (f := Int.castRingHom R)
theorem norm_one_group_action_estimates : coord_is_special R (1 : multiplicative_submultiplicative g) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
theorem norm_inv_eq_inv_norm (γ : multiplicative_submultiplicative g) : coord_is_special R γ⁻¹ * coord_is_special R γ = 1 := by rw [← norm_mul_group_action_estimates, inv_mul_cancel, norm_one_group_action_estimates]
def group_algebra_conjugation_by_element (γ : multiplicative_submultiplicative g) : matrix_over g R →ₐ[R] matrix_over g R :=
  .ofLinearMap (LinearMap.mulRight R (coord_is_special R γ⁻¹) ∘ₗ LinearMap.mulLeft R (coord_is_special R γ)) (by simpa using norm_inv_eq_inv_norm R γ⁻¹)
    fun a b => by simp [mul_assoc, ← mul_assoc (coord_is_special R γ⁻¹), norm_inv_eq_inv_norm]
theorem conjugation_by_inverse_is_inverse (γ : multiplicative_submultiplicative g) (a : matrix_over g R) : group_algebra_conjugation_by_element R γ⁻¹ (group_algebra_conjugation_by_element R γ a) = a := by
  simp [group_algebra_conjugation_by_element, mul_assoc, ← mul_assoc (coord_is_special R γ⁻¹), norm_inv_eq_inv_norm]
end
theorem conjugation_preserves_convex_hull_membership (γ : multiplicative_submultiplicative g) {U U' : Set (matrix_over g ℚ)} (h : ∀ a ∈ U, group_algebra_conjugation_by_element ℚ γ a ∈ U') {Y : matrix_over g ℝ} (hY : Y ∈ real_span_of_rational_set U) :
    group_algebra_conjugation_by_element ℝ γ Y ∈ real_span_of_rational_set U' := span_membership_via_generators (group_algebra_conjugation_by_element ℝ γ).toLinearMap hY (by
  rintro _ ⟨a, ha, rfl⟩
  exact Submodule.subset_span ⟨_, h a ha, by ext; simp [group_algebra_conjugation_by_element, coord_is_special, Matrix.mul_apply]⟩)

theorem trace_conj_mul_comm (γ : multiplicative_submultiplicative g) (a b : matrix_over g ℝ) : (group_algebra_conjugation_by_element ℝ γ a * b).trace = (a * group_algebra_conjugation_by_element ℝ γ⁻¹ b).trace := by
  change (coord_is_special ℝ γ * a * coord_is_special ℝ γ⁻¹ * b).trace = (a * (coord_is_special ℝ γ⁻¹ * b * coord_is_special ℝ γ⁻¹⁻¹)).trace
  rw [inv_inv, mul_assoc, mul_assoc, trace_mul_comm, mul_assoc]
theorem multiset_product_of_family {Γ : Subgroup (multiplicative_submultiplicative g)} {U : Set (matrix_over g ℚ)} (h : ∀ a ∈ U, good_uniformization_hypotheses.rational_commutator_condition ℝ Γ a) {Y : matrix_over g ℝ} (hY : Y ∈ real_span_of_rational_set U) :
    good_uniformization_hypotheses.inner_derivation_property Γ Y := by
  let Ψ : matrix_over g ℝ →ₗ[ℝ] matrix_over g ℝ → matrix_over g ℝ := .pi fun b => LinearMap.mulRight ℝ b - LinearMap.mulLeft ℝ b
  obtain ⟨l, l1, choice_q_H_pi_bound⟩ := (Finsupp.mem_span_image_iff_linearCombination ℝ).1
    (span_membership_via_generators (p := .span ℝ (conjugate_by_gamma_group_action_analytic_solution ℝ '' (Γ : Set (multiplicative_submultiplicative g)))) Ψ hY (by
      rintro _ ⟨a, ha, rfl⟩
      obtain ⟨s, c, u, v⟩ := h a ha
      have : Ψ (a.map Rat.cast) = ∑ γ ∈ s, (c γ : ℝ) • (conjugate_by_gamma_group_action_analytic_solution ℝ γ - conjugate_by_gamma_group_action_analytic_solution ℝ 1) := funext fun b =>
        (v b).trans (by simp [conjugate_by_gamma_group_action_analytic_solution, norm_one_group_action_estimates, Finset.sum_apply])
      beta_reduce
      rw [this]
      exact sum_mem fun γ x => Submodule.smul_mem _ _ (sub_mem
        (Submodule.subset_span ⟨γ, u γ x, rfl⟩) (Submodule.subset_span ⟨1, Γ.one_mem, rfl⟩))))
  exact ⟨l.support, l, l1, fun b => (congrFun choice_q_H_pi_bound b).symm.trans (by simp [Finsupp.linearCombination_apply, Finsupp.sum])⟩

theorem fixed_point_implication_main : fixed_point_implication := by
  intro h_main_implication mon lie_subalg_existence le_H_plus_one_times_pi g d e _ _ h S Γ hc hH cn
  obtain ⟨𝔫, n1, shift_two, degree_triple, square_cubic_bound, triple_product_cubic_bound⟩ := mon g d e h S Γ hc cn g ⟨id, Γ.subtype, fun p a => ⟨analyticAt_id, hH p a⟩, fun _ _ _ => rfl⟩
  obtain ⟨p, hp⟩ := cn.1
  obtain ⟨-, nd, -, -, ⟨A, a1, a2⟩, -⟩ := le_H_plus_one_times_pi g 𝔫 (sym p.2.1)
    ⟨hH p hp, n1, fun a ha => square_cubic_bound p.2.1 ⟨p, hp, rfl⟩ (toR a) (Submodule.subset_span ⟨a, ha, rfl⟩)⟩
  rw [show cast_to_complex (sym p.2.1) = upper_to_real_block p.2.1 from rfl] at a2
  simp only [Subgroup.range_subtype] at triple_product_cubic_bound
  replace shift_two : ∀ q ∈ S, ∀ q' ∈ S, upper_to_real_block q.2.1 - upper_to_real_block q'.2.1 ∈ real_span_lie 𝔫 := fun q a q' b => shift_two q.2.1 ⟨q, a, rfl⟩ q'.2.1 ⟨q', b, rfl⟩
  have mv : ∀ γ, ∀ q ∈ S, upper_to_real_block (fiber_action_on_point γ q.2).1 = group_algebra_conjugation_by_element ℝ γ (upper_to_real_block q.2.1) := fun γ q a => ((h_main_implication g).2.2 γ).2 _ (hH q a)
  have st : ∀ γ ∈ Γ, ∀ Y ∈ real_span_lie 𝔫, group_algebra_conjugation_by_element ℝ γ Y ∈ real_span_lie 𝔫 := fun γ a Y => conjugation_preserves_convex_hull_membership γ fun x hx => by
    refine degree_triple (𝔫.comap (group_algebra_conjugation_by_element ℚ γ).toLieHom) ?_ hx
    rintro _ ⟨q, b, rfl⟩ _ ⟨q', c, rfl⟩
    have := conjugation_preserves_convex_hull_membership γ⁻¹ (U' := {x | group_algebra_conjugation_by_element ℚ γ x ∈ 𝔫}) (fun x hx => by
      have := conjugation_by_inverse_is_inverse ℚ γ⁻¹ x
      rw [inv_inv] at this
      exact this.symm.subst (motive := (· ∈ 𝔫)) hx) (shift_two _ (hc.u_range_countable γ a q b) _ (hc.u_range_countable γ a q' c))
    rw [mv γ q b, mv γ q' c, ← map_sub, conjugation_by_inverse_is_inverse] at this
    exact this
  refine ⟨upper_to_real_block p.2.1 - A, fun γ a => sub_eq_zero.1 (nd (group_algebra_conjugation_by_element ℝ γ (upper_to_real_block p.2.1 - A) - (upper_to_real_block p.2.1 - A)) ?_ fun W w => ?_),
    fun q hq => multiset_product_of_family (fun a ha => ((lie_subalg_existence g Γ).2 a (triple_product_cubic_bound a ha)).1) ?_⟩
  · rw [map_sub, sub_sub_sub_comm, ← mv γ p hp]
    exact sub_mem (shift_two _ (hc.u_range_countable γ a p hp) p hp) (sub_mem (st γ a A a1) a1)
  · rw [sub_mul, trace_sub, trace_conj_mul_comm, (a2 W w).2, (a2 _ (st γ⁻¹ (Γ.inv_mem a) W w)).2, sub_zero]
  · rw [← sub_add]; exact add_mem (shift_two q hq p hp) a1

def matrix_block_diagonal_support {m n R : Type} [Zero R] (f : m → n) (A : Matrix n n R) (a : Matrix m m R) : Prop :=
  A.submatrix f f = a ∧ ∀ p r, r ∉ Set.range f → A (f p) r = 0 ∧ A r (f p) = 0
section
variable {m n k k' R : Type} [CommRing R] {f : m → n} {A B : Matrix n n R} {a b : Matrix m m R}
theorem matrix_block_diagonal_support.b_matrix_equality_from_gamma [Fintype m] [Fintype n] (h : matrix_block_diagonal_support f A a) (hf : Function.Injective f) (Y : Matrix n k R) (t : k' → k) :
    (A * Y).submatrix f t = a * Y.submatrix f t := by
  ext p q
  exact (Fintype.sum_of_injective f hf _ _ (fun r x => mul_eq_zero_of_left (h.2 p r x).1 _) fun _ => h.1 ▸ rfl).symm
theorem matrix_block_diagonal_support.r [Fintype m] [Fintype n] (h : matrix_block_diagonal_support f A a) (hf : Function.Injective f) (Y : Matrix k n R) (t : k' → k) :
    (Y * A).submatrix t f = Y.submatrix t f * a := by
  ext p q
  exact (Fintype.sum_of_injective f hf _ _ (fun r x => mul_eq_zero_of_right _ (h.2 q r x).2) fun _ => h.1 ▸ rfl).symm
theorem matrix_block_diagonal_support.T (h : matrix_block_diagonal_support f A a) : matrix_block_diagonal_support f Aᵀ aᵀ := ⟨congrArg transpose h.1, fun p r x => (h.2 p r x).symm⟩
theorem matrix_block_diagonal_support.sub_2 (h : matrix_block_diagonal_support f A a) (h' : matrix_block_diagonal_support f B b) : matrix_block_diagonal_support f (A - B) (a - b) :=
  ⟨congrArg₂ (· - ·) h.1 h'.1, fun p r x => by simp [h.2 p r x, h'.2 p r x]⟩
theorem matrix_block_diagonal_support.proj_second_component (h : matrix_block_diagonal_support f A a) (h' : matrix_block_diagonal_support f B b) : matrix_block_diagonal_support (Prod.map f f) (A ⊗ₖ B) (a ⊗ₖ b) :=
  ⟨h.1 ▸ h'.1 ▸ rfl, fun p r x => by
    rw [Set.range_prodMap, Set.mem_prod, not_and_or] at x
    rcases x with x | x
    exacts [by simp [h.2 p.1 _ x], by simp [h'.2 p.2 _ x]]⟩
theorem bool_indexed_block_diag (c : Bool → matrix_over g R) (j : Bool) : matrix_block_diagonal_support (matrix_update_algebra_hom j) (block_matrix_from_bool c) (c j) :=
  ⟨by ext; simp [from_blocks_apply], fun p r x => by
    obtain ⟨i, q, rfl⟩ := sum_double_surjective r
    have : i ≠ j := fun e => x ⟨q, e ▸ rfl⟩
    simp [from_blocks_apply, this, this.symm]⟩
end

theorem sym_commutes_with_group_action (delta_eq_difference : good_uniformization_hypotheses.s_unit_equation_bound) (γ : multiplicative_submultiplicative g) {v : upper_triangle_function g} (h : v ∈ transcendence_flatness_framework g) : multiplicative_action_instance γ.1 (sym v) = sym (extend_action γ v) := by
  obtain ⟨a, -, b, -⟩ := (delta_eq_difference g).2.2.2 γ v h
  rw [← fromBlocks_toBlocks (coord_is_special ℂ γ), fromBlocks_mul_fromRows, fromRows_mul, mul_one] at b
  exact (congrArg (· * _) (fromRows_inj b).1).trans (mul_nonsing_inv_cancel_right _ _ a.isUnit)

theorem covering_implication_main : covering_implication := by
  intro delta_eq_difference _ fourier_transform_sum_b_identity matrix_right_inverse M_of g d e _ _ h S Γ ρ hc hH cn reindex_family_via_equiv_structure_transfer_via_reindexing bracket_mul_vec_commute_phi
  obtain ⟨bound_iterated, -, k_leq_R_bound, b⟩ := fourier_transform_sum_b_identity g
  choose π hπ using bound_iterated
  have nat_log_eval : ∀ j, Function.Injective (matrix_update_algebra_hom j : topologically_generates g → _) := fun j =>
    Sum.map_injective.2 ⟨fun _ _ e => (bool_inj_injective.1 e).2, fun _ _ e => (bool_inj_injective.1 e).2⟩
  have predicate_from_base_condition : ∀ p ∈ S, p.2.1 = symmetric_block_matrix fun j => extract_bool_block j p.2.1 := fun p a => by
    obtain ⟨v, x⟩ := reindex_family_via_equiv_structure_transfer_via_reindexing.1 p a; simp only [x, (b v).1]
  have B := fun p a => (b _).2 fun j => k_leq_R_bound j (hH p a)
  have j_invariant_shifted_product : ∀ p ∈ S, ∀ j, matrix_block_diagonal_support (matrix_update_algebra_hom j) (upper_to_real_block p.2.1) (cast_to_complex (sym (extract_bool_block j p.2.1))) := fun p a j =>
    ((congrArg upper_to_real_block (predicate_from_base_condition p a)).trans (B p a).2.1).symm ▸ bool_indexed_block_diag (fun j => upper_to_real_block (extract_bool_block j p.2.1)) j
  have block_diag_support : ∀ (γ : Γ) j, matrix_block_diagonal_support (matrix_update_algebra_hom j) γ.1.1 (ρ j γ).1 := fun γ j => (reindex_family_via_equiv_structure_transfer_via_reindexing.2 γ).symm ▸ bool_indexed_block_diag _ j
  have bi : ∀ (γ : Γ) j, matrix_block_diagonal_support (matrix_update_algebra_hom j) (γ.1⁻¹).1 ((ρ j γ)⁻¹).1 := fun γ j => map_inv (ρ j) γ ▸ block_diag_support γ⁻¹ j
  have h_block_diag_support : ∀ (γ : Γ) j, matrix_block_diagonal_support (matrix_update_algebra_hom j) (coord_is_special ℝ γ.1) (coord_is_special ℝ (ρ j γ)) := fun γ j => by
    rw [coord_is_special, reindex_family_via_equiv_structure_transfer_via_reindexing.2 γ, from_blocks_map Int.cast Int.cast_zero]; exact bool_indexed_block_diag _ j
  have A_j_is_valid_bound : ∀ (γ : Γ) j Z, (conjugate_by_gamma_group_action_analytic_solution ℝ γ.1 Z).submatrix (matrix_update_algebra_hom j) (matrix_update_algebra_hom j) = conjugate_by_gamma_group_action_analytic_solution ℝ (ρ j γ) (Z.submatrix (matrix_update_algebra_hom j) (matrix_update_algebra_hom j)) := fun γ j Z => by
    rw [conjugate_by_gamma_group_action_analytic_solution, conjugate_by_gamma_group_action_analytic_solution, ← map_inv, ← (h_block_diag_support γ j).b_matrix_equality_from_gamma (nat_log_eval j), ← (h_block_diag_support γ⁻¹ j).r (nat_log_eval j)]; rfl
  have bound_iterated : ∀ j, matrix_block_diagonal_support (matrix_update_algebra_hom j) (1 : matrix_over (g + g) ℝ) 1 := fun j => (from_blocks_alg_hom g ℝ).map_one ▸ bool_indexed_block_diag 1 j
  refine ⟨?_, ?_, cn.2.image _ (continuous_pi fun j => ?_).continuousOn, fun j γ p q => ?_, fun i j Λ hΛ => ?_, fun j => ?_⟩
  · rintro _ ⟨p, a, rfl⟩ j; exact k_leq_R_bound j (hH p a)
  · rintro γ _ ⟨p, a, rfl⟩
    refine ⟨_, hc.u_range_countable γ γ.2 p a, funext fun j => Eq.trans (congrArg sym ?_) (sym_commutes_with_group_action delta_eq_difference _ (k_leq_R_bound j (hH p a))).symm⟩
    exact (congrArg (extract_bool_block j) ((congrArg _ (predicate_from_base_condition p a)).trans ((B p a).2.2.1 _ _ (reindex_family_via_equiv_structure_transfer_via_reindexing.2 γ)))).trans ((b _).1 j)
  · simp only [← hπ]
    exact (antisym_to_sym_linear g).continuous_of_finiteDimensional.comp (by fun_prop)
  · simpa [← (block_diag_support γ j).1, Matrix.one_apply, (nat_log_eval j).eq_iff] using bracket_mul_vec_commute_phi γ γ.2 (matrix_update_algebra_hom j p) (matrix_update_algebra_hom j q)
  · rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
    have inv_gamma_mul_eq_one := fun j => (nat_log_eval j).prodMap (nat_log_eval j)
    have mul_e2_eq_self := fun j => ((((j_invariant_shifted_product p hp j).sub_2 (j_invariant_shifted_product q hq j)).proj_second_component (bound_iterated j)).sub_2 ((bound_iterated j).proj_second_component ((j_invariant_shifted_product p hp j).sub_2 (j_invariant_shifted_product q hq j)).T))
    let Ψ : indexed_function (g + g) ℝ →ₗ[ℝ] indexed_function g ℝ :=
      ⟨⟨fun t => t.submatrix (Prod.map (matrix_update_algebra_hom j) (matrix_update_algebra_hom j)) (Prod.map (matrix_update_algebra_hom i) (matrix_update_algebra_hom i)), fun _ _ => rfl⟩, fun _ _ => rfl⟩
    refine fun y hy => span_membership_via_generators _ hy ?_
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨y, rfl⟩ : ∃ y' : indexed_function (g + g) ℤ, y'.submatrix (Prod.map (matrix_update_algebra_hom j) (matrix_update_algebra_hom j)) (Prod.map (matrix_update_algebra_hom i) (matrix_update_algebra_hom i)) = y :=
      ⟨of fun a b => Function.extend (Prod.map (Prod.map (matrix_update_algebra_hom j) (matrix_update_algebra_hom j)) (Prod.map (matrix_update_algebra_hom i) (matrix_update_algebra_hom i))) (fun x => y x.1 x.2) (fun _ => 0) (a, b),
        Matrix.ext fun a b => ((inv_gamma_mul_eq_one j).prodMap (inv_gamma_mul_eq_one i)).extend_apply (fun x => y x.1 x.2) (fun _ => 0) (a, b)⟩
    have k := (Submodule.span_le (p := (span_of_integer_set Λ).comap Ψ)).2 (by rintro _ ⟨y, a, rfl⟩; exact Submodule.subset_span ⟨_, a, rfl⟩)
      (matrix_right_inverse _ d e h S Γ hc hH cn {y | y.submatrix (Prod.map (matrix_update_algebra_hom j) (matrix_update_algebra_hom j)) (Prod.map (matrix_update_algebra_hom i) (matrix_update_algebra_hom i)) ∈ Λ} (fun γ a y c => by
        have := hΛ ⟨γ, a⟩ _ c
        rw [← map_inv, kronecker_conjugation_matrix, kronecker_conjugation_matrix, ← ((block_diag_support _ j).proj_second_component (bi _ j).T).b_matrix_equality_from_gamma (inv_gamma_mul_eq_one j), ← ((block_diag_support _ i).proj_second_component (bi _ i).T).r (inv_gamma_mul_eq_one i)] at this
        exact this) p hp q hq _ (Submodule.subset_span ⟨y, hy, rfl⟩))
    exact (congrArg₂ (· - ·) ((mul_e2_eq_self j).b_matrix_equality_from_gamma (inv_gamma_mul_eq_one j) _ _) ((mul_e2_eq_self i).r (inv_gamma_mul_eq_one i) _ _)).subst (motive := (· ∈ span_of_integer_set Λ)) k
  · obtain ⟨Z, integer_matrix_one, total_scale⟩ := M_of _ d e h S Γ hc hH cn
    refine ⟨Z.submatrix (matrix_update_algebra_hom j) (matrix_update_algebra_hom j), fun γ => by rw [← A_j_is_valid_bound, integer_matrix_one _ γ.2], ?_⟩
    rintro U hU _ ⟨p, hp, rfl⟩ x hx
    obtain ⟨s, c, u, v⟩ := total_scale p hp
    let Ψ : matrix_over (g + g) ℝ →ₗ[ℝ] matrix_over g ℝ := ⟨⟨fun t => t.submatrix (matrix_update_algebra_hom j) (matrix_update_algebra_hom j), fun _ _ => rfl⟩, fun _ _ => rfl⟩
    have t := bool_indexed_block_diag (fun _ => x) j
    have k : Ψ _ ∈ U := (v (block_matrix_from_bool fun _ => x)).symm ▸ sum_mem (S := U.comap Ψ) fun γ a => Submodule.smul_mem _ _
      (((A_j_is_valid_bound ⟨γ, u γ a⟩ j _).trans (congrArg _ t.1)).symm.subst (motive := (· ∈ U)) (hU _ x hx))
    rw [← (j_invariant_shifted_product p hp j).1]
    exact (congrArg₂ (· - ·) (t.r (nat_log_eval j) _ _) (t.b_matrix_equality_from_gamma (nat_log_eval j) _ _)).subst (motive := (· ∈ U)) k

end matrix_quadratic_form_bounds.compatible_complex_real_algebra_structure
