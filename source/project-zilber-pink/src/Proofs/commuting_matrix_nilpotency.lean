import Proofs.galois_subgroup_conditions
import Proofs.ad_stable_ideal
import Proofs.twisted_lie_algebra_projection
import Proofs.exp_conjugation_automorphism

set_option autoImplicit false
set_option pp.maxSteps 400
noncomputable section
namespace almost_complex_lattice_automorphic.valuation_integrality_spectral.germ_valuation_axioms
open Matrix almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.LT almost_complex_lattice_automorphic.LT.A.K almost_complex_lattice_automorphic.lie_adjugation_intertwining.R Filter Topology
open Algebra (adjoin commute_of_mem_adjoin_singleton_of_commute commute_of_mem_adjoin_self)
open lie_adjugation_intertwining (is_symplectic_form top_divides_y0 matrix_spectrum_cardinality closure_transfer_across_spans unit_coefficient_in_valuation_ring)
open matrix_determinant_diophantine_approximation (map_ofReal_formula)
variable {n : ℕ} {L : structure_alt_jac n} {A B M N X e ω : sq_matrix n ℂ} {S W : is_symplectic_form n ℂ} {a b u v w x : vec_2 n ℂ} {μ : ℂ}

theorem nilpotent_lower_central_series (h : ∀ μ ∈ spectrum ℂ A, μ = 0) : IsNilpotent A := by
  have e := (IsAlgClosed.splits A.charpoly).eq_prod_roots_of_monic A.charpoly_monic
  rw [Multiset.eq_replicate_card.2 fun μ m => h μ (mem_spectrum_iff_isRoot_charpoly.2 (Polynomial.isRoot_of_mem_roots m))] at e
  exact ⟨A.charpoly.roots.card, by simpa using (congrArg (Polynomial.aeval A) e).symm.trans A.aeval_self_charpoly⟩
theorem nilpotent_eigenvector_is_zero (h : IsNilpotent N) (e : N *ᵥ v = μ • v) : N *ᵥ v = 0 := by
  obtain ⟨k, h⟩ := h
  have := aeval_eigenvalue_map N (.X ^ k) μ v e
  simp only [map_pow, Polynomial.aeval_X, h, zero_mulVec, Polynomial.eval_pow, Polynomial.eval_X] at this
  rw [e]
  exact smul_eq_zero.2 ((smul_eq_zero.1 this.symm).imp_left eq_zero_of_pow_eq_zero)
theorem commuting_matrices_apply_commutatively (c : Commute A B) (v : vec_2 n ℂ) : A *ᵥ B *ᵥ v = B *ᵥ A *ᵥ v := by
  rw [mulVec_mulVec, c.eq, mulVec_mulVec]
theorem simultaneous_eigenvector_of_commuting_matrices (c : Commute B A) (m : μ ∈ spectrum ℂ B) : ∃ w, w ≠ 0 ∧ B *ᵥ w = μ • w ∧ ∃ χ : ℂ, A *ᵥ w = χ • w := by
  obtain ⟨v, z, e⟩ := spectrum_iff_eigenvalue_cartan_subalgebra_spectral.1 m
  obtain ⟨w, p, q⟩ := invariant_subspace_has_eigenvector (A := A) (W := LinearMap.eqLocus B.mulVecLin (μ • (.id : vec_2 n ℂ →ₗ[ℂ] vec_2 n ℂ)))
    (fun w (k : B *ᵥ w = μ • w) => show B *ᵥ A *ᵥ w = μ • A *ᵥ w by rw [commuting_matrices_apply_commutatively c, k, mulVec_smul]) e z
  exact ⟨w, q.1, p, q.2⟩
theorem one_2 (c : Commute A B) (h : ∀ z : ℂ, matrix_spectrum_cardinality (A + z • B) ≤ matrix_spectrum_cardinality A) : ∃ M ∈ adjoin ℂ {A}, IsNilpotent (B - M) := by
  obtain ⟨P, hP⟩ : ∃ P : Set (ℂ × ℂ), ∀ p, p ∈ P ↔ ∃ v, v ≠ 0 ∧ A *ᵥ v = p.1 • v ∧ B *ᵥ v = p.2 • v := ⟨setOf _, fun _ => Iff.rfl⟩
  have f : P.Finite := (A.finite_spectrum.prod B.finite_spectrum).subset fun p m => ((hP p).1 m).elim fun v k =>
    ⟨spectrum_iff_eigenvalue_cartan_subalgebra_spectral.2 ⟨v, k.1, k.2.1⟩, spectrum_iff_eigenvalue_cartan_subalgebra_spectral.2 ⟨v, k.1, k.2.2⟩⟩
  obtain ⟨z, hz⟩ := (f.image2 (fun p q : ℂ × ℂ => (p.1 - q.1) / (q.2 - p.2)) f).exists_notMem
  have i : Set.InjOn Prod.fst P := Set.injOn_of_ncard_image_eq (le_antisymm (Set.ncard_image_le f)
    ((Set.ncard_le_ncard_of_injOn (fun p => p.1 + z * p.2) (fun p m => ((hP p).1 m).elim fun v k => spectrum_iff_eigenvalue_cartan_subalgebra_spectral.2 ⟨v, k.1, by
      rw [add_mulVec, smul_mulVec, k.2.1, k.2.2, add_smul, mul_smul]⟩) (fun p m q m' (t : _ + _ = _ + _) => by
        have : q.2 = p.2 := by_contra fun k => hz ⟨p, m, q, m', (div_eq_iff (sub_ne_zero.2 k)).2 (by linear_combination t)⟩
        exact Prod.ext (by rw [this] at t; exact add_right_cancel t) this.symm) (A + z • B).finite_spectrum).trans
      ((h z).trans (Set.ncard_le_ncard (fun χ m => by
        obtain ⟨w, a, b, l, d⟩ := simultaneous_eigenvector_of_commuting_matrices c m
        exact ⟨(χ, l), (hP _).2 ⟨w, a, b, d⟩, rfl⟩) (f.image _))))) f
  obtain ⟨M, m, k⟩ := normalizer_element_has_weight A fun χ => (Function.invFunOn Prod.fst P χ).2
  refine ⟨M, m, nilpotent_lower_central_series fun μ t => ?_⟩
  obtain ⟨w, a, b, χ, d⟩ := simultaneous_eigenvector_of_commuting_matrices (c.symm.sub_left (commute_of_mem_adjoin_self m).symm) t
  rw [sub_mulVec, k χ w d, sub_eq_iff_eq_add, ← add_smul] at b
  exact add_eq_right.1 (congrArg Prod.snd (i.leftInvOn_invFunOn ((hP (χ, _)).2 ⟨w, a, d, b⟩))).symm
theorem to_mvpolynomial (variable_in_iterated_poly_has_degree_one : Commute X A) (cN : Commute N A) (k : IsNilpotent N) (h : ∃ M ∈ adjoin ℂ {A}, IsNilpotent (X - M))
    (h' : ∃ M ∈ adjoin ℂ {A}, IsNilpotent (N + X - M)) : (N * X).trace = 0 := by
  obtain ⟨M, m, h⟩ := h
  obtain ⟨M', m', h'⟩ := h'
  have z : ∀ {P Q : sq_matrix n ℂ}, Commute P Q → IsNilpotent Q → (P * Q).trace = 0 := fun c q =>
    (isNilpotent_trace_of_isNilpotent (c.isNilpotent_mul_left q)).eq_zero
  have c := fun {Y} => commute_of_mem_adjoin_singleton_of_commute (a := Y) m
  have c' := fun {Y} => commute_of_mem_adjoin_singleton_of_commute (a := Y) m'
  have d := c' (c (.refl A)).symm
  have t1 := z ((Commute.refl X).sub_right (c variable_in_iterated_poly_has_degree_one)) h
  have sum_bounded_by_next_growth := z ((Commute.refl _).sub_right (c' (cN.add_left variable_in_iterated_poly_has_degree_one))) h'
  have implies_four_properties := z ((c (cN.add_left variable_in_iterated_poly_has_degree_one)).symm.sub_right d) h'
  have implies_conjunction_of_properties := z ((c' variable_in_iterated_poly_has_degree_one).symm.sub_right d.symm) h
  simp only [mul_sub, mul_add, add_mul, trace_add, trace_sub, trace_mul_comm X N, (c variable_in_iterated_poly_has_degree_one).eq, (c' variable_in_iterated_poly_has_degree_one).eq, (c' cN).eq, d.eq,
    z (c cN).symm k, z (c' cN).symm k, z (.refl N) k] at t1 sum_bounded_by_next_growth implies_four_properties implies_conjunction_of_properties
  linear_combination (sum_bounded_by_next_growth - t1 + implies_conjunction_of_properties - implies_four_properties) / 2
theorem matrix_zero_from_common_eigenvector_annihilation (d : cyclic_vector_property_cartan_subalgebra_spectral A) (d' : cyclic_vector_property_cartan_subalgebra_spectral B) (c : Commute B A) (h : ∀ (μ ν : ℂ) v, A *ᵥ v = μ • v → B *ᵥ v = ν • v → M *ᵥ v = 0) : M = 0 := by
  classical
  refine d.ext fun μ v e => ?_
  obtain ⟨P, m, k⟩ := normalizer_element_has_weight A fun t => if t = μ then 1 else 0
  have p : A * P = μ • P := d.ext fun t w f => by
    rw [← mulVec_mulVec, smul_mulVec, k t w f, mulVec_smul, f]
    by_cases q : t = μ <;> simp [q]
  have q : M * P = 0 := d'.ext fun ν w f => by
    rw [← mulVec_mulVec, zero_mulVec]
    exact h μ ν _ (by rw [mulVec_mulVec, p, smul_mulVec]) (by
      rw [commuting_matrices_apply_commutatively (commute_of_mem_adjoin_singleton_of_commute m c), f, mulVec_smul])
  simpa [← mulVec_mulVec, k μ v e] using congrArg (· *ᵥ v) q
theorem row_update_single (h : ∀ᶠ t in 𝓝 (0 : ℂ), (A + t • B).det = 0) : (A + B).det = 0 := by
  have d : Differentiable ℂ fun t : ℂ => (A + t • B).det := by
    simp only [det_apply', Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    fun_prop
  simpa using congrFun (AnalyticOnNhd.eq_of_eventuallyEq (fun t _ => d.analyticAt t) (analyticOnNhd_const (v := 0)) h) 1
open scoped Matrix.Norms.Operator in
theorem cocycle_ray_open (a : vec_2 n ℂ →ₗ[ℂ] sq_matrix n ℂ) (h : ∀ v, M *ᵥ v + a v *ᵥ u = v) : ∀ᶠ x in 𝓝 u, ∃ v, NormedSpace.exp (a v) *ᵥ (u + M *ᵥ v) = x := by
  let B : sq_matrix n ℂ →L[ℂ] vec_2 n ℂ →L[ℂ] vec_2 n ℂ := (toLin'.trans LinearMap.toContinuousLinearMap).toLinearMap.toContinuousLinearMap
  have h1 : HasStrictFDerivAt NormedSpace.exp (1 : sq_matrix n ℂ →L[ℂ] sq_matrix n ℂ) (a.toContinuousLinearMap 0) :=
    (map_zero a.toContinuousLinearMap).symm ▸ hasStrictFDerivAt_exp_zero
  obtain ⟨f, f1, f2⟩ : ∃ f : vec_2 n ℂ →L[ℂ] vec_2 n ℂ, (∀ v, f v = M *ᵥ v + a v *ᵥ u) ∧
      HasStrictFDerivAt (fun v => NormedSpace.exp (a v) *ᵥ (u + M *ᵥ v)) f 0 := ⟨_, fun v => by simp [B, add_comm]; rfl,
    ((B.hasStrictFDerivAt.comp 0 (h1.comp 0 a.toContinuousLinearMap.hasStrictFDerivAt)).clm_apply
      ((B M).hasStrictFDerivAt.const_add u) :)⟩
  have := f2.map_nhds_eq_of_surj (LinearMap.range_eq_top.2 fun v => ⟨v, (f1 v).trans (h v)⟩)
  rw [map_zero, NormedSpace.exp_zero, mulVec_zero, add_zero, one_mulVec] at this
  exact this.ge range_mem_map

variable (L S) in
def differential_matrix_data : is_symplectic_form n ℂ := ⨅ a ∈ S, LinearMap.ker (ad L ℂ a).mulVecLin
theorem mem_joint_ker_iff : x ∈ differential_matrix_data L S ↔ ∀ a ∈ S, ad L ℂ a *ᵥ x = 0 := by
  simp only [differential_matrix_data, Submodule.mem_iInf, LinearMap.mem_ker, mulVecLin_apply]
theorem trace_form_separates_points (s : bounded_sum_inductive L S) (m : x ∈ differential_matrix_data L S) (h : ∀ y ∈ differential_matrix_data L S, fixed_subfield_def L x y = 0) : x = 0 := by
  obtain ⟨c, c1, c2, abs_le_one_cases⟩ := s.inv
  exact abs_le_one_cases x (h _ (mem_joint_ker_iff.2 fun a k => abs_le_one_cases _ (by
    rw [show c (ad L ℂ a *ᵥ c x) = 0 from (c1 a x).trans (mem_joint_ker_iff.1 m _ (c2 a k)), fixed_subfield_def, mulVec_zero, dotProduct_zero])))
theorem main_prop_holds_height_reduction (d : cyclic_vector_property_cartan_subalgebra_spectral (ad L ℂ a)) (N : ∀ y ∈ W, ad L ℂ a *ᵥ y ∈ W) (k : ad L ℂ a *ᵥ x = 0)
    (h : ∀ y ∈ W, ad L ℂ a *ᵥ y = 0 → fixed_subfield_def L x y = 0) : ∀ y ∈ W, fixed_subfield_def L x y = 0 := by
  intro y m
  obtain ⟨M, p, q⟩ := d.M_of
  have := h _ (sub_mem m (lift_matrix_invariance p N _ (N y m))) (q y).1
  rwa [fixed_subfield_def, mulVec_sub, dotProduct_sub, (q y).2, sub_eq_add_neg, ← ad_skew_orthogonality, k, zero_dotProduct, add_zero] at this
variable (L S e) in
def good_pair_structure_good_pair_approximation : Prop := e * e = e ∧ (∀ a b, fixed_subfield_def L (e *ᵥ a) b = fixed_subfield_def L a (e *ᵥ b)) ∧ LinearMap.range e.mulVecLin = S
theorem good_pair_structure_good_pair_approximation.lift_zero_mem (p : good_pair_structure_good_pair_approximation L e S) : x ∈ S ↔ e *ᵥ x = x := by
  exact ⟨fun m => (p.2.2.ge m).elim fun y k => by rw [← k, mulVecLin_apply, mulVec_mulVec, p.1], fun k => p.2.2.le ⟨x, k⟩⟩
theorem good_pair_structure_good_pair_approximation.le (p : good_pair_structure_good_pair_approximation L e S) (x : vec_2 n ℂ) : e *ᵥ x ∈ S := by
  exact p.2.2.le ⟨x, rfl⟩
theorem good_pair_structure_good_pair_approximation.mapped_G_satisfies_condition (p : good_pair_structure_good_pair_approximation L e W) (s : bounded_sum_inductive L S) (N : ∀ y ∈ W, ad L ℂ a *ᵥ y ∈ W) : Commute (ad L ℂ a) e := by
  refine ext_iff_mulVec.2 fun x => s.ext fun y => ?_
  rw [← mulVec_mulVec, ← mulVec_mulVec, ← p.lift_zero_mem.1 (N _ (p.le x)), p.2.1, p.2.1, fixed_subfield_def, fixed_subfield_def, ad_skew_orthogonality, ad_skew_orthogonality]
  exact congrArg _ ((p.2.1 _ _).trans (congrArg _ (p.lift_zero_mem.1 (N _ (p.le y)))))
theorem ad_complex_rational_compatibility (x : vec_2 n ℚ) : ad L ℂ (rational_to_complex_matrix_embedding n x) = map_ofReal_formula (ad L ℚ x) := by
  change ad L ℂ (fun i => (x i : ℂ)) = _
  ext i j; simp [ad, map_ofReal_formula, Matrix.sum_apply]
theorem jac_times_prod (φ : ℂ →ₗ[ℚ] ℚ) {x : vec_2 n ℚ} (h : ad L ℂ (rational_to_complex_matrix_embedding n x) *ᵥ w = 0) : ad L ℚ x *ᵥ (φ ∘ w) = 0 := by
  rw [ad_complex_rational_compatibility] at h
  exact funext fun i => by simpa [map_ofReal_formula, mulVec, dotProduct, ← Rat.smul_def] using congrArg φ (congrFun h i)
theorem kernel_decomposition_membership (s : bounded_sum_inductive L S) (d : cyclic_vector_property_cartan_subalgebra_spectral (ad L ℂ a)) (N : ∀ y ∈ S, ad L ℂ a *ᵥ y ∈ S) (m : x ∈ S)
    (r : ∀ w, ad L ℂ x *ᵥ w = 0 → w ∈ S ⊔ differential_matrix_data L S) (h : ∀ t ∈ S, ad L ℂ a *ᵥ t = 0 → ad L ℂ t *ᵥ b = 0) :
    b ∈ S ⊓ LinearMap.ker (ad L ℂ a).mulVecLin ⊔ differential_matrix_data L S := by
  obtain ⟨e, perm_cond_apply : good_pair_structure_good_pair_approximation L e S⟩ := proj (M := S) fun w => s.bilinear_form_nondegenerate_on_S
  obtain ⟨g, growth_subalgebra : good_pair_structure_good_pair_approximation L g (S ⊔ differential_matrix_data L S)⟩ := proj (L := L) (M := S ⊔ differential_matrix_data L S) fun w k t => by
    obtain ⟨y, p, c, q, rfl⟩ := Submodule.mem_sup.1 k
    obtain rfl := s.bilinear_form_nondegenerate_on_S p fun z o => by
      have := t z (Submodule.mem_sup_left o)
      rwa [fixed_subfield_def, add_dotProduct, show c ⬝ᵥ _ = 0 from s.affine_transform c (mem_joint_ker_iff.1 q) z o, add_zero] at this
    exact trace_form_separates_points s (add_mem (zero_mem _) q) fun z o => t z (Submodule.mem_sup_right o)
  have cg : ∀ z ∈ S, Commute (ad L ℂ z) g := fun z k => growth_subalgebra.mapped_G_satisfies_condition s fun y o => by
    obtain ⟨y, p, c, q, rfl⟩ := Submodule.mem_sup.1 o
    rw [mulVec_add, mem_joint_ker_iff.1 q z k, add_zero]
    exact Submodule.mem_sup_left (s.sub z k y p)
  obtain ⟨u, u1, double_submodule_via_product⟩ := c_vertex_element s.sub (fun w => s.bilinear_form_nondegenerate_on_S) N
  replace double_submodule_via_product : ∀ y ∈ S, ad L ℂ a *ᵥ y = ad L ℂ u *ᵥ y := fun y k => by
    rw [← sub_eq_zero, ← sub_mulVec, ← ad_subtractive_simultaneous_diagonalization_lie, (double_submodule_via_product y k).2]
  have triple_product_of_t_minus_one_is_zero := (double_submodule_via_product u u1).trans (ad_self_zero u)
  suffices k : b - g *ᵥ b = 0 by
    obtain ⟨y, p, c, q, rfl⟩ := Submodule.mem_sup.1 (growth_subalgebra.lift_zero_mem.2 (sub_eq_zero.1 k).symm)
    refine Submodule.add_mem_sup ⟨p, (double_submodule_via_product y p).trans ?_⟩ q
    rw [← h u u1 triple_product_of_t_minus_one_is_zero, mulVec_add, mem_joint_ker_iff.1 q u u1, add_zero]
  by_contra z
  obtain ⟨M, p, q⟩ := d.M_of
  have ce := perm_cond_apply.mapped_G_satisfies_condition s N
  have o := cocycle_ray_open (M := 1 - M * ad L ℂ a * e) (u := u) (ad_linear_map_simultaneous_diagonalization_lie L ℂ ∘ₗ (-(M * e)).mulVecLin) fun v => by
    change _ + ad L ℂ (-(M * e) *ᵥ v) *ᵥ u = v
    rw [ad_antisymmetric_simultaneous_diagonalization_lie, neg_mulVec, mulVec_neg, neg_neg, ← mulVec_mulVec, ← double_submodule_via_product _ (lift_matrix_invariance p N _ (perm_cond_apply.le v)), ← (q _).2, sub_mulVec, one_mulVec,
      ← mulVec_mulVec, ← mulVec_mulVec, sub_add_cancel]
  have t : Tendsto (fun t : ℂ => u + t • (x - u)) (𝓝 0) (𝓝 u) := Continuous.tendsto' (by fun_prop) _ _ (by simp)
  have gg : g * (1 - g) = 0 := by rw [mul_sub, mul_one, growth_subalgebra.1, sub_self]
  obtain ⟨w, w_is_grade_zero, k⟩ := exists_mulVec_eq_zero_iff.2 (row_update_single (A := g + ad L ℂ u * (1 - g)) (B := ad L ℂ (x - u) * (1 - g))
    ((t.eventually o).mono fun t ⟨v, k⟩ => by
      obtain ⟨y, one_le_y_x, k⟩ : ∃ y ∈ S, NormedSpace.exp (ad L ℂ y) *ᵥ (u + (1 - M * ad L ℂ a * e) *ᵥ v) = u + t • (x - u) :=
        ⟨-(M * e) *ᵥ v, by rw [neg_mulVec, ← mulVec_mulVec]; exact neg_mem (lift_matrix_invariance p N _ (perm_cond_apply.le v)), k⟩
      have g_at_base : g *ᵥ NormedSpace.exp (ad L ℂ y) *ᵥ (b - g *ᵥ b) = 0 := by
        rw [← commuting_matrices_apply_commutatively (cg y one_le_y_x).exp_left, mulVec_sub, mulVec_mulVec, growth_subalgebra.1, sub_self, mulVec_zero]
      refine exists_mulVec_eq_zero_iff.1 ⟨NormedSpace.exp (ad L ℂ y) *ᵥ (b - g *ᵥ b), fun k => z (by
        rw [← one_mulVec (b - _), ← mul_eq_one_comm.1 (exp_delta_mul_exp_neg_delta (ad L ℂ y)), ← mulVec_mulVec, k, mulVec_zero]), ?_⟩
      rw [add_assoc, ← smul_mul_assoc, ← add_mul, ← ad_smul_linear_bilinear_symplectic_bounds, ← ad_additive_adjoint_structure_constants, ← perm_cond_apply.lift_zero_mem.1 (add_mem u1 (S.smul_mem t (sub_mem m u1))), ← k,
        ← commuting_matrices_apply_commutatively (perm_cond_apply.mapped_G_satisfies_condition s (s.sub y one_le_y_x)).exp_left, add_mulVec, g_at_base, zero_add, ← mulVec_mulVec, sub_mulVec 1 g, g_at_base, sub_zero, one_mulVec,
        ← parabolic_automorphism_structure.commutator_x (exp_conjugation_formula y), mulVec_sub, commuting_matrices_apply_commutatively (cg _ (perm_cond_apply.le _)), h _ (perm_cond_apply.le _) (by
          rw [mulVec_add, perm_cond_apply.lift_zero_mem.1 u1, mulVec_add, triple_product_of_t_minus_one_is_zero, zero_add, sub_mulVec, one_mulVec, mulVec_sub, ← mulVec_mulVec, ← mulVec_mulVec,
            perm_cond_apply.lift_zero_mem.1 (lift_matrix_invariance p N _ (N _ (perm_cond_apply.le v))), (q _).1]), mulVec_zero, sub_zero, mulVec_zero]))
  rw [add_assoc, ← add_mul, ← ad_additive_adjoint_structure_constants, add_sub_cancel] at k
  have g_at_base := congrArg (g *ᵥ ·) k
  simp only [mulVec_mulVec, mul_add, ← mul_assoc, ← (cg x m).eq, growth_subalgebra.1, mulVec_zero] at g_at_base
  rw [mul_assoc, gg, mul_zero, add_zero] at g_at_base
  rw [add_mulVec, ← mulVec_mulVec, sub_mulVec, g_at_base, zero_add, sub_zero, one_mulVec] at k
  exact w_is_grade_zero ((growth_subalgebra.lift_zero_mem.1 (r w k)).symm.trans g_at_base)

variable {D : data_bundle_almost_complex_lattice_automorphic} {V : nat_le_mul_class D.n}
theorem joint_ker_compatible_with_derivation : cons_bit (D.exists_commute V) = differential_matrix_data D.L (cons_bit V) := by
  refine le_antisymm (fun x m => mem_joint_ker_iff.2 fun a k => (span_le_iff (S := ⊥)).2 (fun y (z : y = 0) => (congrArg _ z).trans (map_zero (rational_to_complex_matrix_embedding D.n)))
    (bracket_span_closure (W' := ⊥) (fun a k b m => mem_iff_ad_zero.1 m a k) a k x m)) fun x m => lie_algebra_galois_descent.2 fun φ => mem_iff_ad_zero.2 fun a k =>
      jac_times_prod φ (mem_joint_ker_iff.1 m _ (set_Q_membership k))
theorem central_element_exists_for_ker {a : vec_2 D.n ℂ} {X : sq_matrix D.n ℂ} (m : X ∈ integrality_transfer_through_injective_map D (ad D.L ℂ a)) : ∃ ω, (∀ x, Commute ω (ad D.L ℂ x)) ∧
    ∀ b, ad D.L ℂ a *ᵥ b = 0 → X *ᵥ b = ω *ᵥ b := by
  induction m using Algebra.adjoin_induction with
  | mem X m =>
    obtain rfl | ⟨ω, k, rfl⟩ := m
    · exact ⟨0, fun _ => .zero_left _, fun b k => k.trans (zero_mulVec b).symm⟩
    · refine ⟨_, fun x => (span_le_iff (W := ⊤) (S := LinearMap.eqLocus (LinearMap.mulLeft ℂ (map_ofReal_formula ω) ∘ₗ ad_linear_map_simultaneous_diagonalization_lie D.L ℂ)
        (LinearMap.mulRight ℂ (map_ofReal_formula ω) ∘ₗ ad_linear_map_simultaneous_diagonalization_lie D.L ℂ))).2 (fun x _ => ?_) (lie_algebra_galois_descent.2 fun _ => trivial), fun _ _ => rfl⟩
      change map_ofReal_formula ω * ad D.L ℂ _ = ad D.L ℂ _ * map_ofReal_formula ω
      rw [ad_complex_rational_compatibility]
      exact (Matrix.map_mul (f := Rat.castHom ℂ)).symm.trans ((congrArg map_ofReal_formula (k x)).trans (Matrix.map_mul (f := Rat.castHom ℂ)))
  | algebraMap r => exact ⟨_, fun _ => Algebra.commute_algebraMap_left r _, fun _ _ => rfl⟩
  | add X Y _ _ p q =>
    exact p.elim fun ω p => q.elim fun ω' q => ⟨ω + ω', fun x => (p.1 x).add_left (q.1 x), fun b k => by
      rw [add_mulVec, add_mulVec, p.2 b k, q.2 b k]⟩
  | mul X Y _ _ p q =>
    exact p.elim fun ω p => q.elim fun ω' q => ⟨ω * ω', fun x => (p.1 x).mul_left (q.1 x), fun b k => by
      rw [← mulVec_mulVec, ← mulVec_mulVec, q.2 b k, p.2 _ (by rw [← commuting_matrices_apply_commutatively (q.1 a), k, mulVec_zero])]⟩
theorem main_result_from_hypothesis_spectral_bounds_and_nilpotency (field_descent_valuation_3 : F.field_descent_valuation) : kernel_decomposition_property := by
  intro D U y a sc_inv_lam_pow_c ⟨x, m, r⟩ ⟨N, d, k⟩
  have s := separable_poly_implies_diagonalizable sc_inv_lam_pow_c.1 ((field_descent_valuation_3 D _ y).2 sc_inv_lam_pow_c).2.1.ge
  replace d := separable_minpoly_implies_diagonalizable d
  rw [joint_ker_compatible_with_derivation]
  refine ⟨fun b h t p => ?_, fun b h => kernel_decomposition_membership s d (mem_ad_stabilizer_iff.1 N) (set_Q_membership m) (fun w z => ?_) fun t p q => h t ⟨p, q⟩⟩
  · obtain ⟨ω, c, e⟩ := central_element_exists_for_ker (k t p.1 p.2)
    have o : ∀ b, ad D.L ℂ (ω *ᵥ b) = ω * ad D.L ℂ b := fun b => ext_iff_mulVec.2 fun v => by
      rw [ad_antisymmetric_simultaneous_diagonalization_lie, ← commuting_matrices_apply_commutatively (c v), ad_antisymmetric_simultaneous_diagonalization_lie v, mulVec_neg, neg_neg, mulVec_mulVec]
    refine s.Q_to_B fun v => main_prop_holds_height_reduction (W := ⊤) d (fun _ _ => trivial) (by rw [e b h, ← commuting_matrices_apply_commutatively (c a), h, mulVec_zero])
      (fun v _ q => self_eq_neg.1 ((ad_skew_orthogonality t b v).trans (congrArg _ ?_))) v trivial
    rw [fixed_subfield_def, e b h, e v q, ad_trace_bilinear_form, ad_trace_bilinear_form, o, o, ← mul_assoc, (c b).eq]
  · rw [← joint_ker_compatible_with_derivation]
    refine (span_le_iff (W := closure_transfer_across_spans D U ⊔ D.exists_commute (closure_transfer_across_spans D U))).2 (fun v o => ?_) (lie_algebra_galois_descent.2 fun φ => r _ (jac_times_prod φ z))
    obtain ⟨v, p, c, q, rfl⟩ := Submodule.mem_sup.1 o
    exact (map_add (rational_to_complex_matrix_embedding D.n) v c).symm ▸ Submodule.add_mem_sup (set_Q_membership p) (set_Q_membership q)
theorem main_result_with_additional_hypothesis (field_descent_valuation_3 : F.field_descent_valuation) (complex_analytic_bound : centralizer_and_idempotent_decomposition) : separable_element_valuation_bound_valuation_integrality_spectral := by
  refine fun D U y a sc_inv_lam_pow_c N sep h => ⟨N, sep, fun b m k => ?_⟩
  have s := separable_poly_implies_diagonalizable sc_inv_lam_pow_c.1 ((field_descent_valuation_3 D _ y).2 sc_inv_lam_pow_c).2.1.ge
  have d := separable_minpoly_implies_diagonalizable sep
  replace N := mem_ad_stabilizer_iff.1 N
  generalize cons_bit (closure_transfer_across_spans D U) = S at *
  obtain ⟨-, E, e1, e2, g_inverse_lipschitz, -⟩ := complex_analytic_bound D
  have c : ∀ ε ∈ E, ∀ x, Commute ε (ad D.L ℂ x) := fun ε p => ((e1 ε).1 p).2.1
  have c' : ∀ ε ∈ E, ∀ b, ad D.L ℂ a *ᵥ b = 0 → Commute (ε * ad D.L ℂ a) (ε * ad D.L ℂ b) := fun ε p b k =>
    ((Commute.refl ε).mul_right (c ε p b)).mul_left ((c ε p a).symm.mul_right (ad_orthogonal_implies_commute k))
  have o := fun ε p b (m : b ∈ S) k => one_2 (c' ε p b k) fun z => by
    rw [← mul_smul_comm, ← mul_add, ← ad_smul_linear_bilinear_symplectic_bounds, ← ad_additive_adjoint_structure_constants]
    exact h ε ((e1 ε).1 p) _ (S.smul_mem z m)
  obtain ⟨t, t1, t2, sum_bounded_by_next_growth⟩ := jordan_decomposition_alg_closed D.mem b
  have z : ∀ v, ad D.L ℂ b *ᵥ v = 0 → ad D.L ℂ v *ᵥ (b - t) = 0 := fun v q => ad_orthogonal_symmetric (by
    rw [ad_subtractive_simultaneous_diagonalization_lie, sub_mulVec, q, adjoin_preserves_annihilation D.mem t1 q, sub_self])
  obtain ⟨u, u1, double_submodule_via_product⟩ := c_vertex_element (z := b - t) s.sub (fun w => s.bilinear_form_nondegenerate_on_S) fun w q => by
    rw [ad_subtractive_simultaneous_diagonalization_lie, sub_mulVec]; exact sub_mem (s.sub b m w q) (lift_matrix_invariance t1 (s.sub b m) w q)
  obtain rfl := sub_eq_zero.1 (trace_form_separates_points s (mem_joint_ker_iff.2 fun w q => ad_orthogonal_symmetric (double_submodule_via_product w q).2) fun v q => by
    rw [fixed_subfield_def, dot_product_symmetry, mulVec_sub, dotProduct_sub]
    exact sub_eq_zero.2 ((ad_killing_form_nilpotent_orthogonal_zero (z v (mem_joint_ker_iff.1 q b m)) sum_bounded_by_next_growth).trans (s.affine_transform v (mem_joint_ker_iff.1 q) u u1).symm))
  have k' := z a (ad_orthogonal_symmetric k)
  obtain rfl := sub_eq_zero.1 (s.bilinear_form_nondegenerate_on_S u1 (main_prop_holds_height_reduction d N k' fun v p q => by
    rw [fixed_subfield_def, ad_trace_bilinear_form, ← one_mul (_ * _), ← e2, Finset.sum_mul, trace_sum]
    refine Finset.sum_eq_zero fun ε r => .trans (congrArg _ ?_) (to_mvpolynomial (c' ε r v q).symm (c' ε r _ k').symm
      ((c ε r _).isNilpotent_mul_left sum_bounded_by_next_growth) (o ε r v p q) (by
        rw [← mul_add, ← ad_additive_adjoint_structure_constants]; exact o ε r _ (add_mem u1 p) (by rw [mulVec_add, k', q, add_zero])))
    rw [(c ε r _).symm.mul_mul_mul_comm, ((e1 ε).1 r).1]))
  rw [← mul_one (ad D.L ℂ b), ← e2, Finset.mul_sum]
  refine sum_mem fun ε r => ?_
  have i := ((e1 ε).1 r).1
  have g : ε ∈ integrality_transfer_through_injective_map D (ad D.L ℂ a) := (Submodule.span_le (p := (integrality_transfer_through_injective_map D (ad D.L ℂ a)).toSubmodule)).2
    (fun _ q => Algebra.subset_adjoin (.inr q)) (g_inverse_lipschitz.le (Submodule.subset_span r))
  obtain ⟨M, p, q⟩ := o ε r b m k
  obtain ⟨ψ, f⟩ := adjoin_element_has_eigenvalue_map_exists p
  have l : ∀ x (μ : ℂ) v, ad D.L ℂ x *ᵥ v = μ • v → (ε * ad D.L ℂ x) *ᵥ ε *ᵥ v = μ • ε *ᵥ v := fun x μ v j => by
    rw [← mulVec_mulVec, ← commuting_matrices_apply_commutatively (c ε r x), mulVec_mulVec _ ε, i, j, mulVec_smul]
  have := matrix_zero_from_common_eigenvector_annihilation (M := (ε * ad D.L ℂ b - M) * ε) d t2 (ad_orthogonal_implies_commute k).symm fun μ ν v j j' => by
    rw [← mulVec_mulVec]
    exact nilpotent_eigenvector_is_zero (μ := ν - ψ μ) q (by rw [sub_mulVec, l b ν v j', f μ _ (l a μ v j), sub_smul])
  rw [sub_mul, (c ε r b).eq, mul_assoc, i, sub_eq_zero] at this
  exact this ▸ mul_mem (Algebra.adjoin_le (Set.singleton_subset_iff.2 (mul_mem g (Algebra.subset_adjoin (.inl rfl)))) p) g

end almost_complex_lattice_automorphic.valuation_integrality_spectral.germ_valuation_axioms
