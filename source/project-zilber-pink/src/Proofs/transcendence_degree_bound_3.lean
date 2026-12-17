import Proofs.covering_density_bounds
import Proofs.galois_orbit_membership_2
import Proofs.congruence_subgroup_action

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.F.rational_polynomial_bounds
open almost_complex_lattice_automorphic almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.data_bundle_almost_complex_lattice_automorphic Matrix Module IntermediateField
open matrix_quadratic_form_bounds (valid_params_probabilistic_independence_bounds)
open transfer_structure_congruence.p_adic_density_averaging (normalize_proportional)

theorem scaled_polynomial_bound {D : data_bundle_almost_complex_lattice_automorphic} {P s : gl_int D.n} {c : ℝ} {y} (a : preserves_structure D.L D.y₀ s) (h : D.approximable_by_witness P c y) : D.approximable_by_witness (s * P) c (multiplicative_action_instance s y) := by
  have e : (gl_int_to_matrix_R ℝ s)ᵀ * D.real_quadratic_operator (multiplicative_action_instance s y) * gl_int_to_matrix_R ℝ s = D.real_quadratic_operator y := by
    have : ad D.L ℝ (multiplicative_action_instance s y) * gl_int_to_matrix_R ℝ s = gl_int_to_matrix_R ℝ s * ad D.L ℝ y := (ad_int_equivariance a y).symm
    rw [real_quadratic_operator, real_quadratic_operator, mul_neg, neg_mul, ← mul_assoc, mul_assoc _ _ (gl_int_to_matrix_R ℝ s), add_mul, smul_mul_assoc, sq, mul_assoc (ad _ _ _), this,
      ← mul_assoc (ad _ _ _), this, mul_assoc (gl_int_to_matrix_R ℝ s), ← mul_smul_comm, one_mul, ← mul_one_add, ← mul_assoc, M_invariant_under_int_symplectic a, sq]
  refine ⟨a.2.le ⟨y, h.1, rfl⟩, h.2.imp fun χ k => ?_⟩
  rw [← e] at k
  change matrix_quadratic_form_bounds.p_adic_condition c ((gl_int_to_matrix_R ℝ (s * P))ᵀ * _ * gl_int_to_matrix_R ℝ (s * P)) χ
  rw [gl_int_to_matrix_R_mul, transpose_mul]
  simpa only [mul_assoc] using k
open Classical in
theorem finset_product_bound (lv : almost_complex_lattice_automorphic.F.theta_abelian_variety_heights) {D : data_bundle_almost_complex_lattice_automorphic} {M M' : ℕ} {PP T : Finset (gl_int D.n)} {c : ℝ} (h : uniform_bounded_approximation D M' PP c)
    (t : ∀ γ ∈ D.tag_of M', ∃ s ∈ T, s * γ ∈ D.tag_of M) : uniform_bounded_approximation D M (Finset.image₂ (· * ·) T PP) c := fun y m => by
  obtain ⟨γ, a, P, b, r⟩ := h y m
  obtain ⟨s, u, v⟩ := t γ a
  have := mul_mem (transfer_structure_congruence.set_antitone_in_M (one_dvd _) v) (inv_mem (transfer_structure_congruence.set_antitone_in_M (one_dvd _) a))
  rw [mul_inv_cancel_right] at this
  exact ⟨_, v, _, Finset.mem_image₂_of_mem u b, bounded_lattice_approximation.action_composition_group_action_height_bounds_2 s γ y ▸ scaled_polynomial_bound (((lv D 1).1 s).1 this).1 r⟩
theorem existence_positive_bound_from_hypotheses (lv : almost_complex_lattice_automorphic.F.theta_abelian_variety_heights) (red : self_referential_property) (idx : good_tuple_structure_polynomial_representation_and_determinant_solvers.refined_iterate_covering) : existence_positive_bound := fun D M M0 => by
  classical
  obtain ⟨c, PP, c0, h⟩ := red D
  have := ((idx D).1 M M0).2
  have := Fintype.ofFinite (D.tag_of 1 ⧸ (D.tag_of M).subgroupOf (D.tag_of 1))
  exact ⟨c, _, c0, finset_product_bound lv (T := Finset.univ.image fun q : D.tag_of 1 ⧸ (D.tag_of M).subgroupOf (D.tag_of 1) => q.out⁻¹.1) h fun γ a =>
    let δ : D.tag_of 1 := ⟨γ, transfer_structure_congruence.set_antitone_in_M (one_dvd _) a⟩
    ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ (QuotientGroup.mk δ)),
      (Subgroup.mem_subgroupOf.1 (QuotientGroup.eq.1 (QuotientGroup.out_eq' (QuotientGroup.mk (s := (D.tag_of M).subgroupOf (D.tag_of 1)) δ))) :)⟩⟩

theorem is_poly_of_degree_le_iff_coeff_zero {κ : Type} {d : ℕ} {x : κ → ℂ} : matrix_quadratic_form_bounds.F.bounded_field_degree ⊥ d x ↔
    ∃ k : IntermediateField ℚ ℂ, FiniteDimensional ℚ k ∧ finrank ℚ k ≤ d ∧ ∀ i j, x i / x j ∈ k := by
  have e : ∀ (F : Subfield ℂ) a b, finrank ℚ (F.toIntermediateField (K := ℚ) a) =
      finrank (⊥ : Subfield ℂ) (F.toIntermediateField (K := (⊥ : Subfield ℂ)) b) := fun F a b => Algebra.finrank_eq_of_equiv_equiv
    (.ofBijective (Rat.castHom (⊥ : Subfield ℂ)) ⟨RingHom.injective _, fun x => by
      obtain ⟨q, hq⟩ := (bot_le (a := (Rat.castHom ℂ).fieldRange)) x.2
      exact ⟨q, Subtype.ext (by simpa using hq)⟩⟩) (.refl _) (Subsingleton.elim _ _)
  constructor
  · rintro ⟨L, f, l, h⟩
    have : _ = finrank (⊥ : Subfield ℂ) L := e L.toSubfield (fun q => SubfieldClass.ratCast_mem _ q) L.algebraMap_mem
    exact ⟨_, Module.finite_of_finrank_pos (this ▸ Module.finrank_pos), this.trans_le l, fun i j => h j i⟩
  · rintro ⟨k, f, l, h⟩
    have : finrank ℚ k = _ := e k.toSubfield k.algebraMap_mem fun x => (bot_le (a := k.toSubfield)) x.2
    exact ⟨_, Module.finite_of_finrank_pos (this ▸ Module.finrank_pos), this.symm.trans_le l, fun i j => h j i⟩

theorem degree_reduction_mod_3 (f1 : bilinear_form_shift_operator.solve_linear_system) {D : data_bundle_almost_complex_lattice_automorphic} (C : D.galois_descent_data_approximation_admissibility) {M d : ℕ} (M0 : 0 < M) (block_matrix_type : 3 ∣ M) {p} (m : p ∈ D.X) (h : matrix_quadratic_form_bounds.F.bounded_field_degree ⊥ d (C.θ M p)) :
    matrix_quadratic_form_bounds.F.bounded_field_degree ⊥ (finrank ℚ ℚ⟮C.ζ M⟯ * finrank ℚ ℚ⟮C.ζ 3⟯ * d) (C.θ 3 p) := by
  obtain ⟨k, f, l, h⟩ := is_poly_of_degree_le_iff_coeff_zero.1 h
  obtain ⟨B, z⟩ := C.base M M0 block_matrix_type
  obtain ⟨B', z'⟩ := C.base 3 three_pos dvd_rfl
  have := adjoin.finiteDimensional z.isIntegral
  have := adjoin.finiteDimensional z'.isIntegral
  obtain ⟨k', f', -, l', h'⟩ := f1 (ℚ⟮C.ζ M⟯ ⊔ ℚ⟮C.ζ 3⟯ ⊔ k) _ (fun i : _ × _ => C.θ 3 p i.1 / C.θ 3 p i.2) {_} fun σ s => by
    obtain ⟨e1, e2⟩ := C.ex M σ M0 block_matrix_type (s _ (SetLike.le_def.1 (le_sup_of_le_left le_sup_left) (mem_adjoin_simple_self _ _)))
    obtain ⟨y, u, a, b⟩ := e1 p m
    obtain ⟨-, m', t, t0, e⟩ := e2 p y u a b
    obtain ⟨j, ring_int_embedding⟩ := Function.ne_iff.1 (B.model.ne p m)
    replace ring_int_embedding : C.θ M p j ≠ 0 := ring_int_embedding
    obtain ⟨γ, g, e'⟩ := (B.sep p m y m').1 ⟨t * (σ (C.θ M p j) / C.θ M p j), mul_ne_zero t0 (div_ne_zero (σ.map_ne_zero_iff.2 ring_int_embedding) ring_int_embedding),
      e.trans (funext fun i => by
        rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_assoc, div_mul_comm, ← s _ (le_sup_right (b := k) (h i j)),
          ← map_mul, div_mul_cancel₀ _ ring_int_embedding])⟩
    exact Finset.mem_singleton.2 (funext fun i => (map_div₀ σ _ _).trans ((normalize_proportional ((C.ex 3 σ three_pos dvd_rfl (s _ (SetLike.le_def.1
      (le_sup_of_le_left le_sup_right) (mem_adjoin_simple_self _ _)))).2 p y u a (C.wf _ _ _ _ a).2.2.1).2.2 i.1 i.2).symm.trans
        (normalize_proportional ((B'.sep p m y m').2 ⟨γ, transfer_structure_congruence.set_antitone_in_M block_matrix_type g, e'⟩) i.1 i.2)))
  exact is_poly_of_degree_le_iff_coeff_zero.2 ⟨k', f', (l'.trans_eq (mul_one _)).trans ((finrank_sup_le _ _).trans (Nat.mul_le_mul (finrank_sup_le _ _) l)),
    fun i j => h' (i, j)⟩

theorem diophantine_approximation_from_degree_bound (f1 : bilinear_form_shift_operator.solve_linear_system) (t0 : minimal_set_structure) {D : data_bundle_almost_complex_lattice_automorphic} (C : D.galois_descent_data_approximation_admissibility) {M c k e b : ℕ} (M0 : 0 < M) (block_matrix_type : 3 ∣ M)
    (h : ∀ d, ∀ p ∈ D.X, matrix_quadratic_form_bounds.F.bounded_field_degree ⊥ d (C.θ 3 p) → ∃ N ≤ c * d ^ k, D.def_is_adelic_cover (D.neighborhood_set_construction p) N)
    (he : finrank ℚ ℚ⟮C.ζ M⟯ * finrank ℚ ℚ⟮C.ζ 3⟯ ≤ e) (hb : c * e ^ k + k ≤ b) : subalgebra_existence_property D M (C.θ M) b := fun d p m a => by
  obtain ⟨N, l, x⟩ := h _ p m (degree_reduction_mod_3 f1 C M0 block_matrix_type m a)
  obtain ⟨L, f, d0, -⟩ := a
  refine ⟨N, l.trans ?_, (((t0 D M _ _ _ M0 block_matrix_type (C.base M M0 block_matrix_type).1).2 p m).2.2 N).2
    ((((t0 D 3 _ _ _ three_pos dvd_rfl (C.base 3 three_pos dvd_rfl).1).2 p m).2.2 N).1 x)⟩
  rw [mul_pow, ← mul_assoc]
  exact Nat.mul_le_mul ((Nat.mul_le_mul_left c (Nat.pow_le_pow_left he k)).trans (le_of_add_le_left hb))
    (Nat.pow_le_pow_right (Module.finrank_pos.trans_le d0) (le_of_add_le_right hb))
theorem main_result_34 (f1 : bilinear_form_shift_operator.solve_linear_system) (t0 : minimal_set_structure) : function_property := fun S cast_to_complex D _ M0 block_matrix_type =>
  let ⟨_, _, h⟩ := cast_to_complex D
  ⟨_, fun _ => diophantine_approximation_from_degree_bound f1 t0 (S.C D) M0 block_matrix_type h le_rfl⟩

end fast_growing_bounds_algebraic.F.rational_polynomial_bounds
