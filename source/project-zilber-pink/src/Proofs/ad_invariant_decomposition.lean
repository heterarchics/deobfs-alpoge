import Proofs.lie_algebra_rat_cast

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace almost_complex_lattice_automorphic.Top.U
open Matrix Module almost_complex_lattice_automorphic.L
variable {n m : ℕ} {L : structure_alt_jac n} {L' : structure_alt_jac m} {D F : data_bundle_almost_complex_lattice_automorphic} {U W : nat_le_mul_class D.n}

theorem theta_function_properties_trace_identities_and_valuation_bounds.of_exists_and_bound (i : vec_2 m ℚ →ₗ[ℚ] vec_2 n ℚ) (p : vec_2 n ℚ →ₗ[ℚ] vec_2 m ℚ) (a : ∀ x, p (i x) = x)
    (b : ∀ x y, ad L ℚ (i x) *ᵥ y = i (ad L' ℚ x *ᵥ p y)) (c : ∀ x y, p (ad L ℚ x *ᵥ y) = ad L' ℚ (p x) *ᵥ p y) :
    theta_function_properties_trace_identities_and_valuation_bounds L L' (LinearMap.toMatrix' i) (LinearMap.toMatrix' p) := by
  refine ⟨ext_of_mulVec_single fun _ => ?_, fun x => ext_of_mulVec_single fun _ => ?_, fun x => ext_of_mulVec_single fun _ => ?_⟩ <;>
    simp only [← mulVec_mulVec, LinearMap.toMatrix'_mulVec, a, b, c, one_mulVec]
theorem theta_function_properties_trace_identities_and_valuation_bounds.hom {ι π} (s : theta_function_properties_trace_identities_and_valuation_bounds D.L F.L ι π) (e : map_to_real_x π *ᵥ D.y₀ = F.y₀) : D.Hom F π := ⟨s.existence_of_commuting_projection, fun y a => by
  have := linear_map_preserves_solution_set (fun _ => (s.bounded_of_le ℝ).scaled_y0) a
  rwa [show map_int_poly_to_rat ℝ π *ᵥ D.y₀ = F.y₀ from e] at this⟩

variable (D) in
def is_ad_invariant (U : nat_le_mul_class D.n) : Prop := ∀ x, ∀ y ∈ U, ad D.L ℚ x *ᵥ y ∈ U
theorem is_ad_invariant.exists_compl_x (h : is_ad_invariant D U) : ∃ W, is_ad_invariant D W ∧ IsCompl U W := by
  have o : ∀ x, x ∈ (toBilin' (transpose_relation D.L ℚ)).orthogonal U ↔ ∀ u ∈ U, u ⬝ᵥ transpose_relation D.L ℚ *ᵥ x = 0 := fun x =>
    forall₂_congr fun u _ => by rw [← toBilin'_apply']
  refine ⟨(toBilin' (transpose_relation D.L ℚ)).orthogonal U, fun x y a => (o _).2 fun u b => ?_,
    (LinearMap.BilinForm.isCompl_orthogonal_iff_disjoint fun x y a => ?_).2 (Submodule.disjoint_def.2 fun x a b => ?_)⟩
  · exact neg_eq_zero.1 ((ad_skew_orthogonality x u y).symm.trans ((o y).1 a _ (h x u b)))
  · rwa [toBilin'_apply', dot_product_symmetry, ← toBilin'_apply'] at a
  · by_contra z
    have i := ad_real_span_pair_closure (L := D.L) (U := ⊤) (V := U) (W := real_span_lie U) (fun x _ y a => coe_mem_real_span (h x y a)) D.y₀ mem_real_span_top
    have t : left_mult_conjugation D.L D.y₀ *ᵥ int_to_rat_coe x ∈ real_span_lie U := by
      rw [left_mult_conjugation, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec]
      exact add_mem (coe_mem_real_span a) (Submodule.smul_mem _ _ (i _ (i _ (coe_mem_real_span a))))
    have k := real_span_le_iff (W := LinearMap.ker (toBilin' (transpose_relation D.L ℝ) (int_to_rat_coe x))).2 (fun u c => by
      have : (((u ⬝ᵥ transpose_relation D.L ℚ *ᵥ x : ℚ)) : ℝ) = 0 := by rw [(o x).1 b u c, Rat.cast_zero]
      rw [LinearMap.mem_ker, toBilin'_apply', dot_product_symmetry, ← this]
      simp [transpose_relation, int_to_rat_coe, dotProduct, mulVec]) t
    have := D.mem.2.dotProduct_mulVec_pos (x := int_to_rat_coe x) fun e => z (funext fun i => Rat.cast_eq_zero.1 (congrFun e i))
    rw [LinearMap.mem_ker, toBilin'_apply', mulVec_mulVec] at k
    rw [star_trivial, neg_mulVec, dotProduct_neg] at this
    exact this.ne' (neg_eq_zero.2 k)
theorem is_ad_invariant.exists_decomposition (h : is_ad_invariant D U) (h' : is_ad_invariant D W) (c : IsCompl U W) : ∃ (F : data_bundle_almost_complex_lattice_automorphic) (ι : Matrix (Fin D.n) (Fin F.n) ℚ), ∃ π,
    theta_function_properties_trace_identities_and_valuation_bounds D.L F.L ι π ∧ map_to_real_x π *ᵥ D.y₀ = F.y₀ ∧ F.n = finrank ℚ U ∧ (∀ x ∈ U, ι *ᵥ π *ᵥ x = x) ∧ (∀ x ∈ W, π *ᵥ x = 0) ∧
      ∀ x, ι *ᵥ x ∈ U := by
  obtain ⟨L', e, he⟩ := alternating_bilinear_jacobi_classification (V := U) (LinearMap.mk₂ ℚ (fun x y : U => ⟨ad D.L ℚ x *ᵥ y, h _ _ y.2⟩)
    (fun x y z => Subtype.ext (by simp [ad_additive_adjoint_structure_constants, add_mulVec])) (fun x y z => Subtype.ext (by simp [ad_smul_linear_bilinear_symplectic_bounds, smul_mulVec]))
    (fun x y z => Subtype.ext (by simp [mulVec_add])) fun x y z => Subtype.ext (by simp [mulVec_smul]))
    (fun x y => Subtype.ext (ad_antisymmetric_simultaneous_diagonalization_lie _ _)) fun x y z => Subtype.ext (sub_eq_of_eq_add (twisted_discriminant _ _ _))
  let q := U.projectionOnto W c
  have q_bracket_bound : ∀ x : U, q x = x := Submodule.projectionOnto_apply_left c
  have pm_identity : ∀ x ∈ W, q x = 0 := fun x a => Submodule.projectionOnto_apply_right c ⟨x, a⟩
  have d : ∀ x, ∃ u : U, ∃ w ∈ W, u + w = x := fun x =>
    let ⟨u, a, w, b, e⟩ := Submodule.mem_sup.1 (c.sup_eq_top.ge (Submodule.mem_top (x := x)))
    ⟨⟨u, a⟩, w, b, e⟩
  have z : ∀ u : U, ∀ y, ad D.L ℚ u *ᵥ y = ad D.L ℚ u *ᵥ q y := fun u y => by
    obtain ⟨v, w, a, rfl⟩ := d y
    rw [map_add, q_bracket_bound, pm_identity w a, add_zero, mulVec_add, Submodule.disjoint_def.1 c.disjoint _
      (by rw [ad_antisymmetric_simultaneous_diagonalization_lie]; exact neg_mem (h _ _ u.2)) (h' u w a), add_zero]
  have s : theta_function_properties_trace_identities_and_valuation_bounds D.L L' _ _ := theta_function_properties_trace_identities_and_valuation_bounds.of_exists_and_bound (U.subtype ∘ₗ e.symm.toLinearMap) (e.toLinearMap ∘ₗ q) (fun x => by simp [q_bracket_bound]) (fun x y => by
    obtain ⟨u, rfl⟩ := e.surjective x
    simp [← he, ← z]) fun x y => by
      obtain ⟨u, w, a, rfl⟩ := d x
      have : q (ad D.L ℚ w *ᵥ y) = 0 := pm_identity _ (by rw [ad_antisymmetric_simultaneous_diagonalization_lie]; exact neg_mem (h' _ _ a))
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, ← he, map_add q, q_bracket_bound, pm_identity w a, add_zero, ad_additive_adjoint_structure_constants, add_mulVec, this]
      rw [z]
      exact congrArg e (q_bracket_bound ⟨_, h _ _ (q y).2⟩)
  refine ⟨⟨_, L', _, (s.bounded_of_le ℝ).scaled_y0 D.mem⟩, _, _, s, rfl, rfl, fun x a => ?_, fun x a => ?_, fun x => ?_⟩ <;>
    simp only [LinearMap.toMatrix'_mulVec]
  · simp [q_bracket_bound ⟨x, a⟩]
  · simp [pm_identity x a]
  · exact (e.symm x).2

theorem zero_basepoint_implies_trivial (hc : Lie.main_structural_properties) (h : D.y₀ = 0) {y} (a : y ∈ D.X) : y = 0 := by
  obtain ⟨Y, -, -, rfl⟩ := (hc _ _ _ D.mem).2.2.2.2.2.1 y a
  rw [h, mulVec_zero]
theorem finite_hom_decomposition (hc : Lie.main_structural_properties) (N : ℕ) : ∀ D : data_bundle_almost_complex_lattice_automorphic, D.n = N → ∃ S : Set (Σ F : data_bundle_almost_complex_lattice_automorphic, Matrix (Fin F.n) (Fin D.n) ℚ), S.Finite ∧
    (∀ p ∈ S, Lie.finite_dg_structure p.1.L ∧ p.1.y₀ ≠ 0 ∧ D.Hom p.1 p.2 ∧ Function.Surjective p.2.mulVec) ∧
    ∀ x, (∀ p ∈ S, p.2 *ᵥ x = 0) → ∀ y ∈ D.X, ad D.L ℝ y *ᵥ int_to_rat_coe x = 0 := by
  induction N using Nat.strong_induction_on with | _ N ih => ?_
  rintro D rfl
  by_cases z : D.y₀ = 0
  · exact ⟨∅, Set.finite_empty, fun _ a => a.elim, fun x _ y a => by rw [zero_basepoint_implies_trivial hc z a, ad_zero_simultaneous_diagonalization_lie, zero_mulVec]⟩
  by_cases s : Lie.finite_dg_structure D.L
  · refine ⟨{⟨D, 1⟩}, Set.finite_singleton _, ?_, fun x a y _ => ?_⟩
    · rintro _ rfl
      exact ⟨s, z, ⟨by simp, fun y a => by rwa [show (1 : sq_matrix D.n ℚ).map _ = _ from coe_matrix_one, one_mulVec]⟩, fun x => ⟨x, one_mulVec x⟩⟩
    · rw [← one_mulVec x, a _ rfl, show int_to_rat_coe (0 : vec_2 D.n ℚ) = 0 from funext fun _ => Rat.cast_zero, mulVec_zero]
  have p : 0 < D.n := Nat.pos_of_ne_zero fun e => z (funext fun i => (Fin.cast e i).elim0)
  obtain ⟨U, hU⟩ := not_forall.1 fun a => s ⟨p, a⟩
  obtain ⟨i : is_ad_invariant D U, hU⟩ := Classical.not_imp.1 hU
  obtain ⟨W, i', c⟩ := i.exists_compl_x
  have key : ∀ U W, is_ad_invariant D U → is_ad_invariant D W → IsCompl U W → U ≠ ⊤ → ∃ S : Set (Σ F : data_bundle_almost_complex_lattice_automorphic, Matrix (Fin F.n) (Fin D.n) ℚ), S.Finite ∧
      (∀ p ∈ S, Lie.finite_dg_structure p.1.L ∧ p.1.y₀ ≠ 0 ∧ D.Hom p.1 p.2 ∧ Function.Surjective p.2.mulVec) ∧
      ∀ u ∈ U, ∀ w ∈ W, (∀ p ∈ S, p.2 *ᵥ (u + w) = 0) → ∀ y ∈ D.X, ad D.L ℝ y *ᵥ int_to_rat_coe u = 0 := fun U W i i' c t => by
    obtain ⟨F, ι, π, s, e, f, a, b, -⟩ := i.exists_decomposition i' c
    obtain ⟨S, x1, c0_prime_bound, n0_times_c0_cubed_bound⟩ := ih F.n (f ▸ (Submodule.finrank_lt t).trans_eq (finrank_fin_fun ℚ)) F rfl
    refine ⟨(fun p => ⟨p.1, p.2 * π⟩) '' S, x1.image _, ?_, fun u hu w hw k y hy => ?_⟩
    · rintro _ ⟨p, hp, rfl⟩
      obtain ⟨one_le_y_x, y2, h_zero_set_cover, def_delta_weighted_term⟩ := c0_prime_bound p hp
      refine ⟨one_le_y_x, y2, ⟨s.existence_of_commuting_projection.mul h_zero_set_cover.1, fun y hy => ?_⟩, fun x => ?_⟩
      · change map_to_real_x (p.2 * π) *ᵥ y ∈ _
        rw [rat_det_mul, ← mulVec_mulVec]
        exact h_zero_set_cover.2 _ ((s.hom e).2 y hy)
      · obtain ⟨v, rfl⟩ := def_delta_weighted_term x
        exact ⟨ι *ᵥ v, by rw [← mulVec_mulVec, s.iInf_mem_x]⟩
    · have := n0_times_c0_cubed_bound (π *ᵥ u) (fun p hp => by
        have := k _ ⟨p, hp, rfl⟩
        rwa [← mulVec_mulVec, mulVec_add π, b w hw, add_zero] at this) _ ((s.hom e).2 y hy)
      have t : ad D.L ℝ y * map_to_real_x ι = map_to_real_x ι * ad F.L ℝ (map_to_real_x π *ᵥ y) := (s.bounded_of_le ℝ).inverse_map_roundtrip y
      rw [← a u hu, ← coe_matrix_vecMul_commute, mulVec_mulVec, t, ← mulVec_mulVec]
      exact (congrArg _ this).trans (mulVec_zero _)
  obtain ⟨S, x1, c0_prime_bound, n0_times_c0_cubed_bound⟩ := key U W i i' c (not_or.1 hU).2
  obtain ⟨S', one_le_y_x, y2, h_zero_set_cover⟩ := key W U i' i c.symm fun e => (not_or.1 hU).1 (eq_bot_of_isCompl_top (e ▸ c))
  refine ⟨S ∪ S', x1.union one_le_y_x, fun p a => a.elim (c0_prime_bound p) (y2 p), fun x a y b => ?_⟩
  obtain ⟨u, hu, w, hw, rfl⟩ := Submodule.mem_sup.1 (c.sup_eq_top.ge (Submodule.mem_top (x := x)))
  rw [coe_add_2, mulVec_add, n0_times_c0_cubed_bound u hu w hw (fun p k => a p (.inl k)) y b,
    h_zero_set_cover w hw u hu (fun p k => add_comm u w ▸ a p (.inr k)) y b, add_zero]
theorem c_vertex_element (hc : Lie.main_structural_properties) : step_5_property := fun D => by
  obtain ⟨S, a, b, c⟩ := finite_hom_decomposition hc _ D rfl
  obtain ⟨m, f, -, rfl⟩ := a.fin_param
  refine ⟨m, fun j => (f j).1, fun j => (f j).2, fun j => ?_, fun x h => c x (Set.forall_mem_range.2 h)⟩
  obtain ⟨x, y, z, w⟩ := b _ ⟨j, rfl⟩
  exact ⟨x, y, z, by rw [Matrix.rank, LinearMap.range_eq_top (f := (f j).2.mulVecLin).2 w, finrank_top, finrank_fin_fun]⟩

structure transfer_structure_transfer_structure_and_integral_closure (D : data_bundle_almost_complex_lattice_automorphic) (F : Fin m → data_bundle_almost_complex_lattice_automorphic) (ι : ∀ j, Matrix (Fin D.n) (Fin (F j).n) ℚ) (π : ∀ j, Matrix (Fin (F j).n) (Fin D.n) ℚ) :
    Prop where
  submatrix_2 : ∀ j, theta_function_properties_trace_identities_and_valuation_bounds D.L (F j).L (ι j) (π j)
  sum : ∑ j, ι j * π j = 1
  weight_equiv_negation : ∀ i j, j ≠ i → π i * ι j = 0
  y0_in_domain_X : ∀ j, map_to_real_x (π j) *ᵥ D.y₀ = (F j).y₀
section
variable {R : Type} [Field R] {k : Fin m → ℕ} {ι : ∀ j, Matrix (Fin n) (Fin (k j)) R} {π : ∀ j, Matrix (Fin (k j)) (Fin n) R}
theorem pi_mulVec_sum_eq (a : ∀ j, π j * ι j = 1) (b : ∀ i j, j ≠ i → π i * ι j = 0) (y : ∀ j, vec_2 (k j) R) (i) :
    π i *ᵥ ∑ j, ι j *ᵥ y j = y i := by
  rw [mulVec_sum, Finset.sum_eq_single i (fun j _ d => by rw [mulVec_mulVec, b i j d, zero_mulVec]) (by simp),
    mulVec_mulVec, a, one_mulVec]
theorem gaussian_sum_multidim_bound (e : ∑ j, ι j * π j = 1) (y : vec_2 n R) : ∑ j, ι j *ᵥ π j *ᵥ y = y := by
  simp only [mulVec_mulVec, ← sum_mulVec, e, one_mulVec]
theorem partition_of_unity_separation (e : ∑ j, ι j * π j = 1) {x y : vec_2 n R} (h : ∀ j, π j *ᵥ x = π j *ᵥ y) : x = y := by
  rw [← gaussian_sum_multidim_bound e x, ← gaussian_sum_multidim_bound e y]; simp only [h]
theorem partition_of_unity_matrix_separation (e : ∑ j, ι j * π j = 1) {c : ℕ} {x y : Matrix (Fin n) (Fin c) R} (h : ∀ j, π j * x = π j * y) : x = y :=
  ext_of_mulVec_single fun _ => partition_of_unity_separation e fun j => by rw [mulVec_mulVec, h, mulVec_mulVec]
end
theorem exists_partition_of_unity_for_function (F : Fin m → data_bundle_almost_complex_lattice_automorphic) : ∃ D ι π, transfer_structure_transfer_structure_and_integral_closure D F ι π := by
  obtain ⟨L, e, he⟩ := alternating_bilinear_jacobi_classification (V := ∀ j, vec_2 (F j).n ℚ) (LinearMap.mk₂ ℚ (fun x y j => ad (F j).L ℚ (x j) *ᵥ y j)
    (fun x y z => funext fun j => by simp [ad_additive_adjoint_structure_constants, add_mulVec]) (fun x y z => funext fun j => by simp [ad_smul_linear_bilinear_symplectic_bounds, smul_mulVec])
    (fun x y z => funext fun j => mulVec_add _ _ _) fun x y z => funext fun j => by simp [mulVec_smul])
    (fun x y => funext fun j => ad_antisymmetric_simultaneous_diagonalization_lie _ _) fun x y z => funext fun j => sub_eq_of_eq_add (twisted_discriminant _ _ _)
  let ι := fun j => LinearMap.toMatrix' (e.toLinearMap ∘ₗ LinearMap.single ℚ (fun j => vec_2 (F j).n ℚ) j)
  let π := fun j => LinearMap.toMatrix' (LinearMap.proj (R := ℚ) (φ := fun j => vec_2 (F j).n ℚ) j ∘ₗ e.symm.toLinearMap)
  have s : ∀ j, theta_function_properties_trace_identities_and_valuation_bounds L (F j).L (ι j) (π j) := fun j => theta_function_properties_trace_identities_and_valuation_bounds.of_exists_and_bound _ _ (fun x => by simp) (fun x y => by
    obtain ⟨z, rfl⟩ := e.surjective y
    refine (he _ _).symm.trans (congrArg e (funext fun i => ?_))
    by_cases d : i = j
    · subst d; simp
    · simp [Pi.single_eq_of_ne d, ad_zero_simultaneous_diagonalization_lie]) fun x y => by
      obtain ⟨x, rfl⟩ := e.surjective x
      obtain ⟨y, rfl⟩ := e.surjective y
      simp [← he]
  have t : ∑ j, ι j * π j = 1 := ext_of_mulVec_single fun l => by
    obtain ⟨x, hx⟩ := e.surjective (Pi.single l 1)
    rw [← hx, one_mulVec, sum_mulVec]
    simp only [ι, π, ← mulVec_mulVec, LinearMap.toMatrix'_mulVec]
    simp [← map_sum, Finset.univ_sum_single]
  have o : ∀ i j, j ≠ i → π i * ι j = 0 := fun i j d => ext_of_mulVec_single fun l => by
    simp only [ι, π, ← mulVec_mulVec, LinearMap.toMatrix'_mulVec, zero_mulVec]
    simp [Pi.single_eq_of_ne d.symm]
  have y := pi_mulVec_sum_eq (fun j => ((s j).bounded_of_le ℝ).one) (fun i j d => by rw [← matrix_map_rat_cast_mul, o i j d, matrix_rat_cast_zero]) fun j => (F j).y₀
  exact ⟨⟨_, L, _, kernel_decomposition_via_partition (fun j => (s j).bounded_of_le ℝ) (by simp only [← matrix_map_rat_cast_mul, ← matrix_rat_cast_sum, t, matrix_map_rat_cast_one]) fun j => (y j).symm ▸ (F j).mem⟩,
    ι, π, s, t, o, y⟩
end almost_complex_lattice_automorphic.Top.U
