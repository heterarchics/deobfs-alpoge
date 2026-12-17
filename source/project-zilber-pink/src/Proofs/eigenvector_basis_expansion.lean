import Proofs.derivation_lift_frame_structure
import Proofs.linear_combination_lie
import Proofs.continuity_lie_algebra_maps
import Proofs.bordered_matrix_killing_form

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.evaluation_subspace.P
open Matrix Finset Complex Filter Topology almost_complex_lattice_automorphic.L
open galois_descent_framework (matrix_inverse_data)
open group_action_analytic_solution.polynomial_data_structure (w_is_grade_zero neg_I_squared uniform_ball shift J_pm_eigenvalue J_eigenvalue pm_fixes_neg_I_eigenvector X_subset_of_L pm_commutes_with_group_action decomposition_anticommutation_and_eigenvalue_decomposition)
variable {D : data_bundle_almost_complex_lattice_automorphic} {K : matrix_inverse_data D} {μ : main_structure_frame_derivation_lift K} {n n' : ℕ} (c : derivation_basis_structure μ n) {y : vec_2 D.n ℝ} {x : vec_2 D.n ℂ}

theorem eigenvector_orthogonality_evaluation_lift_propagation (h : y ∈ D.X) {u z : vec_2 D.n ℂ} (a : D.embed_right_real y *ᵥ u = -I • u) (b : D.embed_right_real y *ᵥ z = -I • z) : ad D.L ℂ u *ᵥ z = 0 :=
  w_is_grade_zero (E := (D.embed_right_real y).mulVecLin) (W := (ad D.L ℂ _).mulVecLin) neg_I_squared (uniform_ball (X_subset_of_L h)) (shift a) b
theorem basis_eigenvector_property (p : Fin K.N) : D.embed_right_real D.y₀ *ᵥ K.Bᵀ p = -I • K.Bᵀ p := by
  have := group_action_analytic_solution.bordered_matrix_and_killing_form.mulvec_KB_eq_neg_I_smul K.tochart_data_structure (Pi.single p 1)
  rwa [mulVec_single_one] at this
theorem multiset_product_of_family (s : Fin K.N → μ.M) (a : μ.M) :
    ∑ p, s p * μ.ξ (K.Bᵀ p) a = ∑ i, (∑ p, s p * μ.ξ (K.Bᵀ p) (c.t i)) * c.δ i a := by
  simp only [c.ch _ a, mul_sum, sum_mul, mul_assoc]
  exact sum_comm
theorem delta_basis_expansion (c' : derivation_basis_structure μ n') (j : Fin n') (a : μ.M) : c'.δ j a = ∑ i, c'.δ j (c.t i) * c.δ i a := by
  rw [c'.sp j a, multiset_product_of_family c]
  simp only [← c'.sp]
theorem delta_commute (i j : Fin n) (a : μ.M) : c.δ i (c.δ j a) = c.δ j (c.δ i a) := by
  have e : ∀ i j a, c.δ i (c.δ j a) = ∑ p, c.δ i (c.δ j (μ.v p)) * μ.ξ (K.Bᵀ p) a +
      ∑ p, ∑ q, c.δ j (μ.v p) * c.δ i (μ.v q) * μ.ξ (K.Bᵀ q) (μ.ξ (K.Bᵀ p) a) := fun i j a => by
    rw [c.sp j a, map_sum, ← sum_add_distrib]
    refine sum_congr rfl fun p _ => ?_
    rw [Derivation.leibniz, c.sp i (μ.ξ _ _), smul_eq_mul, smul_eq_mul, mul_sum, add_comm, mul_comm]
    simp only [mul_assoc]
  have k : ∀ a, c.δ i (c.δ j a) - c.δ j (c.δ i a) =
      ∑ p, (c.δ i (c.δ j (μ.v p)) - c.δ j (c.δ i (μ.v p))) * μ.ξ (K.Bᵀ p) a := fun a => by
    rw [e i j a, e j i a, sum_comm]
    simp only [sub_mul, sum_sub_distrib]
    refine (congrArg (_ + · - _) (sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_)).trans (add_sub_add_right_eq_sub _ _ _)
    have := μ.commutator_x (K.Bᵀ p) (K.Bᵀ q) a
    rw [eigenvector_orthogonality_evaluation_lift_propagation matrix_entrywise_analytic_complex_structure_analytic_matrices.P.zero_mem_V (basis_eigenvector_property p) (basis_eigenvector_property q), map_zero, Derivation.zero_apply, neg_zero, sub_eq_zero] at this
    rw [this, mul_comm (c.δ j _)]
  rw [← sub_eq_zero, k, multiset_product_of_family c]
  simp [← k, c.dt, apply_ite (c.δ _)]

theorem is_evaluation_lift_propagation : bounded_conjugate_existence := fun D K μ n c => ⟨delta_commute c, fun n' c' B h k => by
  have submatrix_2 : ∀ {k} {b r}, b ∈ B → r ∈ Submodule.span B {r | ∃ u a, u.length < k ∧ r = c.row u a} →
      b • r ∈ Submodule.span B {r | ∃ u a, u.length < k ∧ r = c.row u a} := fun p q => Submodule.smul_mem _ (⟨_, p⟩ : B) q
  have scalar_mul_preserves_valuation : ∀ i (b : μ.M) (r : vec_2 D.n μ.M), c.δ i ∘ (b • r) = b • c.δ i ∘ r + c.δ i b • r := fun i b r =>
    funext fun l => by simp [mul_comm]
  have up : ∀ k i, ∀ r ∈ Submodule.span B {r | ∃ u a, u.length < k ∧ r = c.row u a},
      c.δ i ∘ r ∈ Submodule.span B {r | ∃ u a, u.length < k + 1 ∧ r = c.row u a} := fun k i r m => by
    induction m using Submodule.span_induction with
    | mem r a => obtain ⟨u, a, p, rfl⟩ := a; exact Submodule.subset_span ⟨i :: u, a, Nat.succ_lt_succ p, rfl⟩
    | zero => exact (congrArg (· ∈ _) (funext fun l => map_zero (c.δ i))).mpr (zero_mem _)
    | add r r' _ _ a b => exact (congrArg (· ∈ _) (funext fun l => map_add (c.δ i) _ _)).mpr (add_mem a b)
    | smul b r m a => exact (congrArg (· ∈ _) (scalar_mul_preserves_valuation i b r)).mpr (add_mem (submatrix_2 b.2 a) (submatrix_2 ((h i).1 _ b.2)
        (Submodule.span_mono (by rintro _ ⟨u, a, p, e⟩; exact ⟨u, a, p.trans k.lt_succ_self, e⟩) m)))
  induction k with
  | zero => exact fun w b => (congrArg (· ∈ _) (funext fun l => by simp [derivation_basis_structure.row, c.ch _ (c'.t b), mul_comm])).mpr (zero_mem _)
  | succ k ih =>
    intro w b
    refine (congrArg (· ∈ _) (funext fun l => ?_)).mpr (sum_mem (t := univ) fun i _ => submatrix_2 ((h i).2 (w 0)).2 (add_mem
      (up k i _ (ih (fun j => w j.succ) b)) (sum_mem (t := univ) fun u : Fin k → Fin n => fun _ => sum_mem (t := univ) fun a _ =>
        submatrix_2 ((h i).1 _ (B.mul_mem (B.prod_mem (t := univ) fun j _ => ((h (u j)).2 (w j.succ)).2) ((h a).2 b).1))
          (Submodule.subset_span ⟨List.ofFn u, a, by simp, rfl⟩))))
    rw [← (Fin.consEquiv fun _ => Fin n).sum_comp, Fintype.sum_prod_type, List.ofFn_succ, Pi.sub_apply, Finset.sum_apply,
      Finset.sum_apply, show c'.row (_ :: _) b l = c'.δ (w 0) (c'.row _ b l) from rfl, delta_basis_expansion c c', ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    simp only [Fin.consEquiv_apply, List.ofFn_succ, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, Finset.sum_apply,
      Pi.smul_apply, Pi.add_apply, Pi.sub_apply, Function.comp_apply, map_sub, map_sum, smul_eq_mul,
      show ∀ u a, c.row (i :: u) a l = c.δ i (c.row u a l) from fun _ _ => rfl, fun x u a => (c.δ i).leibniz x (c.row u a l)]
    rw [sub_add, mul_sub, ← sum_sub_distrib, mul_sum]
    refine congrArg _ (sum_congr rfl fun u _ => ?_)
    rw [← sum_sub_distrib, mul_sum]
    exact sum_congr rfl fun a _ => by ring⟩

variable (μ y) in
def set_indicator_representation (a : μ.M) (z : ℂ) : Prop := a ∈ μ.O y ∧ μ.val y a = z
section
variable (hy : y ∈ D.X) {a a' : μ.M} {z z' : ℂ}
include hy
theorem set_indicator_representation.add (h : set_indicator_representation μ y a z) (h' : set_indicator_representation μ y a' z') : set_indicator_representation μ y (a + a') (z + z') :=
  let ⟨ε, e⟩ := (μ.hom y hy).1
  ⟨add_mem h.1 h'.1, (e (⟨a, h.1⟩ + ⟨a', h'.1⟩)).symm.trans (by rw [map_add, e, e, h.2, h'.2])⟩
theorem set_indicator_representation.mul (h : set_indicator_representation μ y a z) (h' : set_indicator_representation μ y a' z') : set_indicator_representation μ y (a * a') (z * z') :=
  let ⟨ε, e⟩ := (μ.hom y hy).1
  ⟨mul_mem h.1 h'.1, (e (⟨a, h.1⟩ * ⟨a', h'.1⟩)).symm.trans (by rw [map_mul, e, e, h.2, h'.2])⟩
theorem set_indicator_representation.const (z : ℂ) : set_indicator_representation μ y (algebraMap ℂ μ.M z) z :=
  let ⟨ε, e⟩ := (μ.hom y hy).1
  ⟨algebraMap_mem _ z, (e (algebraMap ℂ _ z)).symm.trans (ε.commutes z)⟩
theorem set_indicator_representation.integrable_zero_2 : set_indicator_representation μ y 0 0 := map_zero (algebraMap ℂ μ.M) ▸ set_indicator_representation.const hy 0
theorem set_indicator_representation.one_2 : set_indicator_representation μ y 1 1 := map_one (algebraMap ℂ μ.M) ▸ set_indicator_representation.const hy 1
theorem set_indicator_representation.smul (s : ℂ) (h : set_indicator_representation μ y a z) : set_indicator_representation μ y (s • a) (s * z) := Algebra.smul_def s a ▸ (set_indicator_representation.const hy s).mul hy h
theorem set_indicator_representation.neg_2 (h : set_indicator_representation μ y a z) : set_indicator_representation μ y (-a) (-z) := by simpa using h.smul hy (-1)
theorem set_indicator_representation.height_sum_le_bounded_arithmetic_instances_3 {ι : Type} {a : ι → μ.M} {z : ι → ℂ} (h : ∀ i, set_indicator_representation μ y (a i) (z i)) (s : Finset ι) :
    set_indicator_representation μ y (∑ i ∈ s, a i) (∑ i ∈ s, z i) := by
  induction s using Finset.cons_induction with
  | empty => exact set_indicator_representation.integrable_zero_2 hy
  | cons i s m ih => rw [sum_cons, sum_cons]; exact (h i).add hy ih
theorem set_indicator_representation.height_prod_le {ι : Type} {a : ι → μ.M} {z : ι → ℂ} (h : ∀ i, set_indicator_representation μ y (a i) (z i)) (s : Finset ι) :
    set_indicator_representation μ y (∏ i ∈ s, a i) (∏ i ∈ s, z i) := by
  induction s using Finset.cons_induction with
  | empty => exact set_indicator_representation.one_2 hy
  | cons i s m ih => rw [prod_cons, prod_cons]; exact (h i).mul hy ih
theorem set_indicator_representation.evaluates_to_sum_with_vanishing {ι : Type} [Fintype ι] {a b : ι → μ.M} (h : ∀ i, a i ∈ μ.O y ∧ set_indicator_representation μ y (b i) 0) : set_indicator_representation μ y (∑ i, a i * b i) 0 := by
  simpa using set_indicator_representation.height_sum_le_bounded_arithmetic_instances_3 hy (fun i => set_indicator_representation.mul hy ⟨(h i).1, rfl⟩ (h i).2) univ
theorem eval_maps_into_neighborhood (h : a ∈ μ.O y) (x : vec_2 D.n ℂ) : μ.ξ x a ∈ μ.O y := ((μ.hom y hy).2.2.2 a h).2.1 x
theorem componentwise_eigenvalue_identity (x : vec_2 D.n ℂ) (p : Fin K.N) : set_indicator_representation μ y (μ.ξ x (μ.v p)) ((K.A *ᵥ D.e2 (-D.co D.y₀ y) *ᵥ x) p) := by
  have mv : ∀ {ι κ : Type} [Fintype κ] {S : Matrix ι κ μ.M} {S' : Matrix ι κ ℂ} {u u'}, (∀ i j, set_indicator_representation μ y (S i j) (S' i j)) →
      (∀ j, set_indicator_representation μ y (u j) (u' j)) → ∀ i, set_indicator_representation μ y ((S *ᵥ u) i) ((S' *ᵥ u') i) := fun h h' i =>
    set_indicator_representation.height_sum_le_bounded_arithmetic_instances_3 hy (fun j => (h i j).mul hy (h' j)) univ
  have Z : ∀ i j, set_indicator_representation μ y (ad D.L μ.M (K.B.map (algebraMap ℂ μ.M) *ᵥ μ.v) i j) (ad D.L ℂ (D.co D.y₀ y) i j) := fun i j => by
    rw [← (K.bij.2 y hy).2.2, ad, ad, Matrix.sum_apply, Matrix.sum_apply]
    exact set_indicator_representation.height_sum_le_bounded_arithmetic_instances_3 hy (fun k => (mv (fun i j => set_indicator_representation.const hy (K.B i j)) (μ.hom y hy).2.1 k).mul hy
      ((congrArg (set_indicator_representation μ y · _) (map_intCast (algebraMap ℂ μ.M) (D.L.c k i j))).mp (set_indicator_representation.const hy _))) univ
  have cast_to_complex := fun j => set_indicator_representation.const (μ := μ) hy (x j)
  rw [congrFun (μ.a2_2 x) p, data_bundle_almost_complex_lattice_automorphic.e2, ad_negation_simultaneous_diagonalization_lie, neg_sq, sub_eq_add_neg]
  simp only [add_mulVec, one_mulVec, neg_mulVec, smul_mulVec, sq, ← mulVec_mulVec]
  exact mv (fun i j => set_indicator_representation.const hy (K.A i j)) (fun j => ((cast_to_complex j).add hy ((mv Z cast_to_complex j).neg_2 hy)).add hy
    (set_indicator_representation.mul hy (by simpa only [map_inv₀, map_ofNat] using set_indicator_representation.const (μ := μ) hy 2⁻¹) (mv Z (mv Z cast_to_complex) j))) p
end

theorem row_dot_product_foldr (w : List (Fin n)) (b : Fin n) (x : vec_2 D.n ℂ) :
    c.row w b ⬝ᵥ (algebraMap ℂ μ.M ∘ x) = w.foldr (c.δ · ·) (μ.ξ x (c.t b)) := by
  induction w with
  | nil =>
    conv_rhs => rw [pi_eq_sum_univ' x, map_sum]
    exact (sum_congr rfl fun k _ => by rw [map_smul, Derivation.smul_apply, Algebra.smul_def, mul_comm]; rfl).trans
      (singletons_iInf _ _ _).symm
  | cons i w ih =>
    rw [List.foldr_cons, ← ih, dotProduct, dotProduct, map_sum]
    exact sum_congr rfl fun k _ => by simp [derivation_basis_structure.row, mul_comm]
variable {c}
theorem foldr_delta_preserves_ideal (r : c.structure_morphism y) (w : List (Fin n)) {a : μ.M} (h : a ∈ μ.O y) : w.foldr (c.δ · ·) a ∈ μ.O y := by
  induction w with
  | nil => exact h
  | cons i w ih => exact (r.2 i).2 _ ih
theorem row_entries_in_ideal (r : c.structure_morphism y) (w : List (Fin n)) (b : Fin n) (k : Fin D.n) : c.row w b k ∈ μ.O y :=
  foldr_delta_preserves_ideal r w (eval_maps_into_neighborhood r.1 (r.2 b).1 _)
theorem row_dot_product_vanishes_evaluation_lift_propagation_2 (r : c.structure_morphism y) (w : List (Fin n)) (b : Fin n) (x : vec_2 D.n ℂ) :
    set_indicator_representation μ y (w.foldr (c.δ · ·) (μ.ξ x (c.t b))) ((μ.val y ∘ c.row w b) ⬝ᵥ x) :=
  row_dot_product_foldr c w b x ▸ set_indicator_representation.height_sum_le_bounded_arithmetic_instances_3 r.1 (fun k => set_indicator_representation.mul r.1 ⟨row_entries_in_ideal r w b k, rfl⟩ (set_indicator_representation.const r.1 (x k))) univ
theorem ideal_membership_iff_all_rows_vanish (r : c.structure_morphism y) {k : ℕ} : c.vanishing_up_to_order_k y k x ↔ ∀ (w : List (Fin n)) b, w.length ≤ k →
    set_indicator_representation μ y (w.foldr (c.δ · ·) (μ.ξ x (c.t b))) 0 :=
  forall₃_congr fun w b _ => ⟨fun e => e ▸ row_dot_product_vanishes_evaluation_lift_propagation_2 r w b x, fun e => (row_dot_product_vanishes_evaluation_lift_propagation_2 r w b x).2.symm.trans e.2⟩

variable (ch : N.arc_relation_property) (property_N : N.structural_axioms)
include ch property_N
theorem pm_range_iff_eigenvalue (hy : y ∈ D.X) : D.pm D.y₀ *ᵥ D.e2 (-D.co D.y₀ y) *ᵥ x = 0 ↔ D.pm y *ᵥ x = 0 := by
  have m := matrix_entrywise_analytic_complex_structure_analytic_matrices.P.E_relates_diag_y0_diag_y ch property_N hy
  have i := mul_nonsing_inv _ m.u
  have p := (((ch D).1 _ matrix_entrywise_analytic_complex_structure_analytic_matrices.P.zero_mem_V).2 y hy).1
  rw [← inv_eq_left_inv (group_action_analytic_solution.polynomial_data_structure.e2_product_one D.mem (p ▸ J_pm_eigenvalue D.mem _))]
  have k : ∀ u z, group_action_analytic_solution.bordered_matrix_and_killing_form.fixed_subfield_def D (matrix_entrywise_analytic_complex_structure_analytic_matrices.P.E D y *ᵥ u) z = group_action_analytic_solution.bordered_matrix_and_killing_form.fixed_subfield_def D u ((matrix_entrywise_analytic_complex_structure_analytic_matrices.P.E D y)⁻¹ *ᵥ z) := fun u z => by
    conv_lhs => rw [← one_mulVec z, ← i, ← mulVec_mulVec, group_action_analytic_solution.bordered_matrix_and_killing_form.bilinear_form_matrix_repr, parabolic_automorphism_structure.transpose_relation (matrix_entrywise_analytic_complex_structure_analytic_matrices.P.p_adic_lift_bound ch property_N hy).1.2 i]
    exact (toBilin'_apply' _ _ _).symm
  have nd : ∀ z, (∀ u, group_action_analytic_solution.bordered_matrix_and_killing_form.fixed_subfield_def D u z = 0) → z = 0 := fun z h => eq_zero_of_mulVec_eq_zero (M_nonsingular D.mem) (funext fun j =>
    (single_one_dotProduct j _).symm.trans ((toBilin'_apply' _ _ _).symm.trans (h _)))
  refine ⟨fun h => nd _ fun u => ?_, fun h => nd _ fun u => ?_⟩
  · rw [group_action_analytic_solution.bordered_matrix_and_killing_form.bilinear_form_pm_conjugate, ← mul_nonsing_inv_cancel_left _ (D.filter_add_step y) m.u, ← m.b, ← mulVec_mulVec, k, ← mulVec_mulVec,
      ← group_action_analytic_solution.bordered_matrix_and_killing_form.bilinear_form_pm_conjugate, h, map_zero]
  · rw [group_action_analytic_solution.bordered_matrix_and_killing_form.bilinear_form_pm_conjugate, ← k, mulVec_mulVec, ← m.a, ← mulVec_mulVec, ← group_action_analytic_solution.bordered_matrix_and_killing_form.bilinear_form_pm_conjugate, h, map_zero]
theorem adic_complete_add_hom_zero (hy : y ∈ D.X) : (∀ a ∈ μ.O y, set_indicator_representation μ y (μ.ξ x a) 0) ↔ D.pm y *ᵥ x = 0 := by
  rw [← pm_range_iff_eigenvalue ch property_N hy, ← K.ad_orthogonality.2, ← mulVec_mulVec]
  refine ⟨fun h => by rw [funext fun p => (componentwise_eigenvalue_identity hy x p).2.symm.trans (h _ ((μ.hom y hy).2.1 p).1).2]; exact mulVec_zero _,
    fun h a m => ?_⟩
  have := K.op.2.2.2.1 (h.trans (mulVec_zero _).symm)
  rw [μ.ch]
  simpa only [mul_comm] using set_indicator_representation.evaluates_to_sum_with_vanishing hy fun p => ⟨eval_maps_into_neighborhood hy m (K.Bᵀ p), (congrArg (set_indicator_representation μ y _) (congrFun this p)).mp (componentwise_eigenvalue_identity hy x p)⟩
theorem eigenvector_implies_special_property (sp : subvariety_rank_equivalence) (hy : y ∈ D.X) (h : ∀ z, D.embed_right_real y *ᵥ z = -I • z → D.pm y *ᵥ D.e2 z *ᵥ x = 0) : power_bound_property D x :=
  sp D x (.inl fun y' m => (pm_range_iff_eigenvalue (D := matrix_entrywise_analytic_complex_structure_analytic_matrices.P.bool_flag_fin4 hy) ch property_N ((matrix_entrywise_analytic_complex_structure_analytic_matrices.P.localized_domain_carrier_is_X hy).ge m)).1 (h _ (by
    change D.embed_right_real y *ᵥ -D.co y y' = -I • -D.co y y'
    rw [← (((ch D).1 _ hy).2 y' m).1, mulVec_neg, smul_neg]; exact congrArg _ (J_pm_eigenvalue (X_subset_of_L hy) _))))

theorem cons_vector (sp : subvariety_rank_equivalence) : frame_orthogonality_property := fun D K μ n c => by
  have conditional_select : ∀ x y, D.embed_right_real y *ᵥ x = 0 → D.pm y *ᵥ x = 0 := fun x y h => by simp [pm_commutes_with_group_action, h]
  have z : ∀ x, power_bound_property D x → ∀ (w : List (Fin n)) a, w.foldr (c.δ · ·) (μ.ξ x a) = 0 := fun x h w a => by
    rw [μ.ch, sum_eq_zero fun p _ => mul_eq_zero_of_left (((μ.hom _ matrix_entrywise_analytic_complex_structure_analytic_matrices.P.zero_mem_V).2.2.2 _ (componentwise_eigenvalue_identity matrix_entrywise_analytic_complex_structure_analytic_matrices.P.zero_mem_V x p).1).2.2.2.2.1
      (eventually_mem_nhdsWithin.mono fun y hy => ((adic_complete_add_hom_zero ch property_N hy).2 (conditional_select x y (h y hy)) _ ((μ.hom y hy).2.1 p).1).2)) _]
    induction w with
    | nil => rfl
    | cons i w ih => rw [List.foldr_cons, ih, map_zero]
  refine ⟨fun x h w b => (row_dot_product_foldr c w b x).trans (z x h w _), fun y r => ?_⟩
  have hy := r.1
  have t := fun x b => eval_maps_into_neighborhood hy (r.2 b).1 x
  have d := fun i => (r.2 i).2
  have ex : ∀ x, (∀ b, set_indicator_representation μ y (μ.ξ x (c.t b)) 0) → D.pm y *ᵥ x = 0 := fun x h => (adic_complete_add_hom_zero ch property_N hy).1 fun a m => by
    rw [c.ch]; simpa only [mul_comm] using set_indicator_representation.evaluates_to_sum_with_vanishing hy fun b => ⟨d b a m, h b⟩
  have commutator_x : ∀ x z b, μ.ξ (ad D.L ℂ z *ᵥ x) (c.t b) = ∑ i, c.δ i (μ.ξ z (c.t b)) * μ.ξ x (c.t i) +
      -∑ i, μ.ξ z (c.t i) * c.δ i (μ.ξ x (c.t b)) := fun x z b => by
    simp only [mul_comm (c.δ _ _), ← c.ch]
    linear_combination μ.commutator_x z x (c.t b)
  have s0 : ∀ x, c.vanishing_up_to_order_k y 1 x → D.pm y *ᵥ x = 0 ∧ ∀ z, D.pm y *ᵥ ad D.L ℂ z *ᵥ x = 0 := fun x h =>
    have h := (ideal_membership_iff_all_rows_vanish r).1 h
    ⟨ex x fun b => h [] b zero_le_one, fun z => ex _ fun b => by
      simpa only [commutator_x, neg_zero, add_zero, List.foldr] using (set_indicator_representation.evaluates_to_sum_with_vanishing hy fun i => ⟨d i _ (t z b), h [] i zero_le_one⟩).add hy
        ((set_indicator_representation.evaluates_to_sum_with_vanishing hy fun i => ⟨t z i, h [i] b le_rfl⟩).neg_2 hy)⟩
  have matrix_right_inverse : ∀ x, (∀ b, set_indicator_representation μ y (μ.ξ x (c.t b)) 0 ∧ ∀ i, set_indicator_representation μ y (c.δ i (μ.ξ x (c.t b))) 0) → c.vanishing_up_to_order_k y 1 x := fun x h =>
    (ideal_membership_iff_all_rows_vanish r).2 fun w b l => match w, l with
      | [], _ => (h b).1
      | [i], _ => (h b).2 i
  have one : ∀ x (s : ℂ), D.pm y *ᵥ x = 0 → (∀ z, D.pm y *ᵥ (ad D.L ℂ z *ᵥ x + s • z) = 0) → ∀ i b,
      set_indicator_representation μ y (c.δ i (μ.ξ x (c.t b)) + -(s • c.δ i (c.t b))) 0 := fun x s h h' i b => by
    rw [c.sp i (μ.ξ _ _), c.sp i (c.t b), smul_sum, ← sum_neg_distrib, ← sum_add_distrib]
    simp only [← mul_smul_comm, ← mul_neg, ← mul_add]
    refine set_indicator_representation.evaluates_to_sum_with_vanishing hy fun p => ⟨d i _ ((μ.hom y hy).2.1 p).1, ?_⟩
    have := ((adic_complete_add_hom_zero ch property_N hy).2 h _ (t (K.Bᵀ p) b)).add hy (((adic_complete_add_hom_zero ch property_N hy).2 (h' (K.Bᵀ p)) _ (r.2 b).1).neg_2 hy)
    rw [neg_zero, add_zero, map_add, map_smul, Derivation.add_apply, Derivation.smul_apply] at this
    exact (congrArg (set_indicator_representation μ y · 0) (by linear_combination μ.commutator_x (K.Bᵀ p) x (c.t b))).mpr this
  have tuple_x := uniform_ball (X_subset_of_L hy)
  have mp : ∀ x, D.pm y *ᵥ D.filter_add_step y *ᵥ x = 0 := fun x => by
    rw [pm_commutes_with_group_action, J_eigenvalue (X_subset_of_L hy), sub_eq_zero.2 (by rw [mulVec_smul, J_eigenvalue (X_subset_of_L hy)]), smul_zero]
  have h_self_bound : ∀ x z, D.pm y *ᵥ ad D.L ℂ z *ᵥ D.filter_add_step y *ᵥ x = 0 := fun x z => eq_zero_of_mulVec_eq_zero (M_nonsingular D.mem)
    (funext fun j => (single_one_dotProduct j _).symm.trans ((toBilin'_apply' _ _ _).symm.trans (by
      change group_action_analytic_solution.bordered_matrix_and_killing_form.fixed_subfield_def D _ _ = 0
      rw [group_action_analytic_solution.bordered_matrix_and_killing_form.bilinear_form_pm_conjugate, ad_antisymmetric_simultaneous_diagonalization_lie, map_neg, group_action_analytic_solution.bordered_matrix_and_killing_form.bilinear_form_ad_antisymmetry, mulVec_mulVec, matrix_entrywise_analytic_complex_structure_analytic_matrices.P.ad_orthogonality hy (J_eigenvalue (X_subset_of_L hy) x), zero_mulVec]
      simp)))
  refine ⟨fun x => ⟨⟨fun h => ex x fun b => (ideal_membership_iff_all_rows_vanish r).1 h [] b le_rfl, fun h => (ideal_membership_iff_all_rows_vanish r).2 fun w b l =>
    List.length_eq_zero_iff.1 (Nat.le_zero.1 l) ▸ (adic_complete_add_hom_zero ch property_N hy).2 h _ (r.2 b).1⟩, ⟨fun h => eigenvector_implies_special_property ch property_N sp hy fun u e => ?_,
      fun h w b l => ?_⟩, fun h => eigenvector_implies_special_property ch property_N sp hy fun u _ => ?_, fun h => (ideal_membership_iff_all_rows_vanish r).2 fun w b _ =>
        (z x h w _).symm ▸ set_indicator_representation.integrable_zero_2 hy⟩, fun i b => ?_⟩
  · obtain ⟨h0, h1⟩ := s0 x h
    have a0 : D.embed_right_real y *ᵥ (x - D.filter_add_step y *ᵥ x) = 0 := by
      rw [pm_commutes_with_group_action, smul_eq_zero_iff_right (by simp), sub_eq_zero] at h0
      rw [mulVec_sub, J_eigenvalue (X_subset_of_L hy), decomposition_anticommutation_and_eigenvalue_decomposition, ← h0, ← two_smul ℂ, inv_smul_smul₀ two_ne_zero, smul_neg, smul_smul, I_mul_I]
      simp
    have a1 : ad D.L ℂ u *ᵥ (x - D.filter_add_step y *ᵥ x) = 0 := by
      rw [← pm_fixes_neg_I_eigenvector ((shift e _).trans (by rw [show ad D.L ℂ (unit_conjugate y) *ᵥ _ = 0 from a0, mulVec_zero, zero_add])), mulVec_sub,
        mulVec_sub, h1, h_self_bound, sub_zero]
    simp only [data_bundle_almost_complex_lattice_automorphic.e2, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec, a1, mulVec_zero, smul_zero, add_zero, conditional_select _ _ a0]
  · rw [← sub_add_cancel x (D.filter_add_step y *ᵥ x), dotProduct_add, ← (row_dot_product_vanishes_evaluation_lift_propagation_2 r w b _).2, z _ h, (set_indicator_representation.integrable_zero_2 hy).2, zero_add]
    exact matrix_right_inverse _ (fun b => ⟨(adic_complete_add_hom_zero ch property_N hy).2 (mp x) _ (r.2 b).1, fun i => by
      simpa using one _ 0 (mp x) (fun z => by rw [zero_smul, add_zero, h_self_bound]) i b⟩) w b l
  · obtain ⟨h0, h1⟩ := s0 x fun w b l => h w b (l.trans one_le_two)
    have h := (ideal_membership_iff_all_rows_vanish r).1 h
    have h2 := (s0 _ (matrix_right_inverse (ad D.L ℂ u *ᵥ x) fun b => ⟨(adic_complete_add_hom_zero ch property_N hy).2 (h1 u) _ (r.2 b).1, fun j => by
      simp only [commutator_x, map_add, map_neg, map_sum, Derivation.leibniz, smul_eq_mul, sum_add_distrib,
        fun i => mul_comm (μ.ξ x (c.t i)), fun i => mul_comm (c.δ i (μ.ξ x (c.t b)))]
      simpa only [neg_zero, add_zero, List.foldr] using ((set_indicator_representation.evaluates_to_sum_with_vanishing hy fun i => ⟨d i _ (t u b), h [j] i one_le_two⟩).add hy
          (set_indicator_representation.evaluates_to_sum_with_vanishing hy fun i => ⟨d j _ (d i _ (t u b)), h [] i zero_le_two⟩)).add hy (((set_indicator_representation.evaluates_to_sum_with_vanishing hy fun i =>
            ⟨t u i, h [j, i] b le_rfl⟩).add hy (set_indicator_representation.evaluates_to_sum_with_vanishing hy fun i => ⟨d j _ (t u i), h [i] b one_le_two⟩)).neg_2 hy)⟩)).2 u
    simp only [data_bundle_almost_complex_lattice_automorphic.e2, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec, mulVec_add, mulVec_smul, h0, h1, h2, smul_zero,
      add_zero]
  · have := (one (unit_conjugate y) (-I) (conditional_select _ _ (funext fun k => CharZero.eq_neg_self_iff.1 (congrFun (ad_antisymmetric_simultaneous_diagonalization_lie (unit_conjugate y) (unit_conjugate y)) k))) (fun z => by
      rw [ad_antisymmetric_simultaneous_diagonalization_lie, pm_commutes_with_group_action]
      simp only [data_bundle_almost_complex_lattice_automorphic.embed_right_real, mulVec_add, mulVec_neg, mulVec_smul, tuple_x]
      match_scalars <;> ring_nf <;> simp) i b).add hy (set_indicator_representation.smul hy (-I) (a := c.δ i (c.t b)) (z := if i = b then 1 else 0) (by
        rw [c.dt]; split_ifs; exacts [set_indicator_representation.one_2 hy, set_indicator_representation.integrable_zero_2 hy]))
    rw [neg_add_cancel_right] at this
    exact (row_dot_product_vanishes_evaluation_lift_propagation_2 r [i] b _).2.symm.trans (this.2.trans (by split_ifs <;> simp))

end almost_complex_lattice_automorphic.evaluation_subspace.P
