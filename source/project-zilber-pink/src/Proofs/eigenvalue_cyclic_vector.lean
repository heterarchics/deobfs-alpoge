import Proofs.lie_adjugation_intertwining_2
import Proofs.adjoint_iterate_filtration
import Proofs.orthogonality_matrix_construction

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.LT.A.K
open Matrix almost_complex_lattice_automorphic.L Module Polynomial
open almost_complex_lattice_automorphic.lie_adjugation_intertwining (is_symplectic_form wt of_lb_and top_divides_y0 is_ad_invariant is_rat_of)
open Algebra (adjoin)
variable {n : ℕ} {L : structure_alt_jac n} {K : Type} [Field K] {A M N : sq_matrix n K} {ψ : K → K} {V W I : is_symplectic_form n K} {a b c s h u v w x y z : vec_2 n K}
  {μ : K} {p q r : ℤ → Prop}

def local_chart_independence_structure (A M : sq_matrix n K) (ψ : K → K) : Prop := ∀ μ v, A *ᵥ v = μ • v → M *ᵥ v = ψ μ • v
def cyclic_vector_property_cartan_subalgebra_spectral (A : sq_matrix n K) : Prop := ∀ W : is_symplectic_form n K, (∀ (μ : K) v, A *ᵥ v = μ • v → v ∈ W) → ∀ v, v ∈ W
theorem aeval_eigenvalue_map (A : sq_matrix n K) (f : K[X]) : local_chart_independence_structure A (aeval A f) fun μ => f.eval μ := fun μ v e => by
  have : ∀ k : ℕ, A ^ k *ᵥ v = μ ^ k • v := fun k => by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ← mulVec_mulVec, e, mulVec_smul, ih, smul_smul, pow_succ']
  simp only [aeval_eq_sum_range, eval_eq_sum_range, sum_mulVec, smul_mulVec, this, Finset.sum_smul, mul_smul]
theorem spectrum_iff_eigenvalue_cartan_subalgebra_spectral : μ ∈ spectrum K A ↔ ∃ v, v ≠ 0 ∧ A *ᵥ v = μ • v := by
  rw [mem_spectrum_iff_isRoot_charpoly, IsRoot, eval_charpoly, ← exists_mulVec_eq_zero_iff]
  simp only [sub_mulVec, sub_eq_zero, scalar_apply, diagonal_const_mulVec, eq_comm]
theorem normalizer_element_has_weight (A : sq_matrix n K) (ψ : K → K) : ∃ M ∈ adjoin K {A}, local_chart_independence_structure A M ψ := by
  classical
  refine ⟨_, aeval_mem_adjoin_singleton K A (p := Lagrange.interpolate A.finite_spectrum.toFinset id ψ), fun μ v e => ?_⟩
  obtain rfl | d := eq_or_ne v 0
  · simp
  exact (aeval_eigenvalue_map A _ μ v e).trans (congrArg (· • v) (Lagrange.eval_interpolate_at_node ψ (Set.injOn_id _)
    ((Set.Finite.mem_toFinset _).2 (spectrum_iff_eigenvalue_cartan_subalgebra_spectral.2 ⟨v, d, e⟩))))
theorem adjoin_element_has_eigenvalue_map_exists (m : M ∈ adjoin K {A}) : ∃ ψ, local_chart_independence_structure A M ψ := by
  rw [Algebra.adjoin_singleton_eq_range_aeval] at m
  obtain ⟨f, rfl⟩ := m
  exact ⟨_, aeval_eigenvalue_map A f⟩
theorem cyclic_vector_property_cartan_subalgebra_spectral.ext (d : cyclic_vector_property_cartan_subalgebra_spectral A) (e : ∀ (μ : K) v, A *ᵥ v = μ • v → M *ᵥ v = N *ᵥ v) : M = N :=
  ext_iff_mulVec.2 (d (LinearMap.eqLocus M.mulVecLin N.mulVecLin) e)
theorem cyclic_vector_property_cartan_subalgebra_spectral.of_exists_and_bound (d : cyclic_vector_property_cartan_subalgebra_spectral A) (m : M ∈ adjoin K {A}) : cyclic_vector_property_cartan_subalgebra_spectral M := fun W e => (adjoin_element_has_eigenvalue_map_exists m).elim fun _ k => d W fun μ v f => e _ v (k μ v f)
theorem cyclic_vector_property_cartan_subalgebra_spectral.lift_zero_mem (d : cyclic_vector_property_cartan_subalgebra_spectral A) (e : local_chart_independence_structure A M ψ) : M ∈ adjoin K {A} := by
  obtain ⟨N, m, f⟩ := normalizer_element_has_weight A ψ
  rwa [d.ext fun μ v k => (e μ v k).trans (f μ v k).symm]
theorem lift_matrix_invariance (m : M ∈ adjoin K {A}) (e : ∀ v ∈ W, A *ᵥ v ∈ W) : ∀ v ∈ W, M *ᵥ v ∈ W := by
  induction m using Algebra.adjoin_induction with
  | mem x k => rwa [show x = A from k]
  | algebraMap t => exact fun v k => by rw [Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec]; exact W.smul_mem t k
  | add _ _ _ _ f g => exact fun v k => by rw [add_mulVec]; exact add_mem (f v k) (g v k)
  | mul _ _ _ _ f g => exact fun v k => by rw [← mulVec_mulVec]; exact f _ (g v k)
theorem adjoin_transitive (m : M ∈ adjoin K {A}) (k : N ∈ adjoin K {M}) : N ∈ adjoin K {A} :=
  Algebra.adjoin_le (Set.singleton_subset_iff.2 m) k
theorem cyclic_vector_property_cartan_subalgebra_spectral.action_preserves_membership (d : cyclic_vector_property_cartan_subalgebra_spectral A) (μ : K) : ∃ M ∈ adjoin K {A}, ∀ v, M *ᵥ (A - μ • 1) *ᵥ (A - μ • 1) *ᵥ v = (A - μ • 1) *ᵥ v := by
  obtain ⟨M, m, f⟩ := normalizer_element_has_weight A fun t => (t - μ)⁻¹
  refine ⟨M, m, d (LinearMap.eqLocus (M.mulVecLin ∘ₗ (A - μ • 1).mulVecLin ∘ₗ (A - μ • 1).mulVecLin) (A - μ • 1).mulVecLin)
    fun t v e => show M *ᵥ (A - μ • 1) *ᵥ (A - μ • 1) *ᵥ v = (A - μ • 1) *ᵥ v from ?_⟩
  have : (A - μ • 1) *ᵥ v = (t - μ) • v := by rw [sub_mulVec, smul_mulVec, one_mulVec, e, sub_smul]
  simp only [this, mulVec_smul, f t v e, smul_smul]
  rw [mul_self_mul_inv]
theorem cyclic_vector_property_cartan_subalgebra_spectral.M_of (d : cyclic_vector_property_cartan_subalgebra_spectral A) : ∃ M ∈ adjoin K {A}, ∀ v, A *ᵥ (v - M *ᵥ A *ᵥ v) = 0 ∧ M *ᵥ A *ᵥ v = A *ᵥ M *ᵥ v := by
  obtain ⟨M, m, f⟩ := d.action_preserves_membership 0
  have c : ∀ v, M *ᵥ A *ᵥ v = A *ᵥ M *ᵥ v := fun v => by
    rw [mulVec_mulVec, mulVec_mulVec, (Algebra.commute_of_mem_adjoin_singleton_of_commute m (.refl A)).eq]
  simp only [zero_smul, sub_zero] at f
  exact ⟨M, m, fun v => ⟨by rw [mulVec_sub, ← c, f, sub_self], c v⟩⟩
theorem cyclic_vector_property_cartan_subalgebra_spectral.ext_galois_basis (d : cyclic_vector_property_cartan_subalgebra_spectral A) : ∃ (m : ℕ) (e : Basis (Fin m) K (vec_2 n K)) (t : Fin m → K), ∀ i, A *ᵥ e i = t i • e i := by
  have k : ⊤ ≤ Submodule.span K {v | ∃ μ : K, A *ᵥ v = μ • v} := fun v _ => d _ (fun μ v e => Submodule.subset_span (by exact ⟨μ, e⟩)) v
  have := FiniteDimensional.fintypeBasisIndex (Basis.ofSpan k)
  choose t ht using fun i => Basis.ofSpan_subset k ⟨(Fintype.equivFin _).symm i, rfl⟩
  exact ⟨_, (Basis.ofSpan k).reindex (Fintype.equivFin _), t, fun i => by rw [Basis.reindex_apply]; exact ht i⟩
theorem trace_equals_sum_of_eigenvalues {m : ℕ} (e : Basis (Fin m) K (vec_2 n K)) {t : Fin m → K} (k : ∀ i, A *ᵥ e i = t i • e i) : A.trace = ∑ i, t i := by
  rw [← trace_toLin'_eq, LinearMap.trace_eq_matrix_trace K e]
  exact Finset.sum_congr rfl fun i _ => by simp [LinearMap.toMatrix_apply, k]
theorem nilpotent_iff_charpoly_is_power : IsNilpotent A ↔ A.charpoly = X ^ n :=
  ⟨fun k => by simpa [sub_eq_zero] using (isNilpotent_charpoly_sub_pow_of_isNilpotent k).eq_zero,
    fun k => ⟨n, by simpa [k] using A.aeval_self_charpoly⟩⟩
section
variable [IsAlgClosed K]
theorem semisimple_implies_diagonalizable (k : End.IsSemisimple (toLinAlgEquiv' A)) : cyclic_vector_property_cartan_subalgebra_spectral A := fun W e _ =>
  (k.iSup_eigenspace_eq_top.ge.trans (iSup_le fun μ v f => e μ v (End.mem_eigenspace_iff.1 f))) trivial
theorem separable_minpoly_implies_diagonalizable (k : (minpoly K A).Separable) : cyclic_vector_property_cartan_subalgebra_spectral A := semisimple_implies_diagonalizable (End.isSemisimple_of_squarefree_aeval_eq_zero k.squarefree (by
  rw [aeval_algHom_apply, minpoly.aeval, map_zero]))
theorem invariant_subspace_has_eigenvector (e : ∀ v ∈ W, A *ᵥ v ∈ W) (m : w ∈ W) (d : w ≠ 0) : ∃ v ∈ W, v ≠ 0 ∧ ∃ μ : K, A *ᵥ v = μ • v := by
  have : Nontrivial W := ⟨⟨⟨w, m⟩, 0, fun k => d (congrArg Subtype.val k)⟩⟩
  obtain ⟨μ, k⟩ := End.exists_eigenvalue (A.mulVecLin.restrict e)
  obtain ⟨v, f⟩ := k.exists_hasEigenvector
  exact ⟨v, v.2, fun z => f.2 (Subtype.ext z), μ, congrArg Subtype.val f.apply_eq_smul⟩
end

variable (L) in
def matrix_block_diagonal_support : vec_2 n K →ₗ[K] vec_2 n K →ₗ[K] vec_2 n K := LinearMap.mk₂ K (fun x y => ad L K x *ᵥ y) (fun x y z => by rw [ad_additive_adjoint_structure_constants, add_mulVec])
  (fun c x y => by rw [ad_smul_linear_bilinear_symplectic_bounds, smul_mulVec]) (fun _ _ _ => mulVec_add _ _ _) fun _ _ _ => mulVec_smul _ _ _
variable (L) in
def kappa_abs_sum : vec_2 n K →ₗ[K] vec_2 n K →ₗ[K] K := LinearMap.mk₂ K (fun x y => x ⬝ᵥ transpose_relation L K *ᵥ y) (fun _ _ _ => add_dotProduct _ _ _)
  (fun _ _ _ => smul_dotProduct _ _ _) (fun _ _ _ => by rw [mulVec_add, dotProduct_add]) fun _ _ _ => by rw [mulVec_smul, dotProduct_smul]
theorem ad_killing_form_symmetric (x y : vec_2 n K) : kappa_abs_sum L x y = kappa_abs_sum L y x := dot_product_symmetry x y
theorem adjugate_relation_inverse (x u v : vec_2 n K) : kappa_abs_sum L (ad L K x *ᵥ u) v = -kappa_abs_sum L u (ad L K x *ᵥ v) := ad_skew_orthogonality x u v
theorem ad_orthogonal_symmetric (e : ad L K x *ᵥ y = 0) : ad L K y *ᵥ x = 0 := by rw [ad_antisymmetric_simultaneous_diagonalization_lie, e, neg_zero]
theorem ad_orthogonal_implies_commute (e : ad L K x *ᵥ y = 0) : Commute (ad L K x) (ad L K y) := sub_eq_zero.1 (by rw [← ad_antisymmetry_lie_algebra_adjoint_properties, e, ad_zero_simultaneous_diagonalization_lie])
theorem ad_killing_form_nilpotent_orthogonal_zero (e : ad L K x *ᵥ y = 0) (k : IsNilpotent (ad L K y)) : kappa_abs_sum L x y = 0 :=
  (ad_trace_bilinear_form x y).trans (isNilpotent_trace_of_isNilpotent ((ad_orthogonal_implies_commute e).isNilpotent_mul_left k)).eq_zero
variable (L h p) in
def height_growth_structure : is_symplectic_form n K := ⨆ i, ⨆ _ : p i, wt L h i
theorem eigenvector_in_weight_space {i : ℤ} (k : p i) (e : ad L K h *ᵥ v = (i : K) • v) : v ∈ height_growth_structure L h p :=
  Submodule.mem_iSup_of_mem i (Submodule.mem_iSup_of_mem k (End.mem_eigenspace_iff.2 e))
theorem connected_group_induction (W : is_symplectic_form n K) (e : ∀ i, p i → ∀ v, ad L K h *ᵥ v = (i : K) • v → v ∈ W) (m : v ∈ height_growth_structure L h p) : v ∈ W :=
  (show height_growth_structure L h p ≤ W from iSup_le fun i => iSup_le fun k v f => e i k v (End.mem_eigenspace_iff.1 f)) m
theorem ad_exp_submonoid_monotone (e : ∀ i, p i → q i) (m : v ∈ height_growth_structure L h p) : v ∈ height_growth_structure L h q := connected_group_induction (height_growth_structure L h q) (fun i k _ f => eigenvector_in_weight_space (e i k) f) m
theorem gv_minus_v_in_submodule : v ∈ of_lb_and L h ↔ v ∈ height_growth_structure L h fun _ => True := by
  rw [show of_lb_and L h = height_growth_structure L h fun _ => True from iSup_congr fun i => (iSup_pos (f := fun _ : True => wt L h i) trivial).symm]
theorem full_eigenspace_of_top (f : of_lb_and L h = ⊤) (v : vec_2 n K) : v ∈ height_growth_structure L h fun _ => True := gv_minus_v_in_submodule.1 (by rw [f]; trivial)
theorem single_eigenvalue_ad_action {k : ℤ} (e : ∀ i, p i → i = k) (m : v ∈ height_growth_structure L h p) : ad L K h *ᵥ v = (k : K) • v :=
  End.mem_eigenspace_iff.1 (connected_group_induction (wt L h k) (fun i t _ f => End.mem_eigenspace_iff.2 (by rw [← e i t]; exact f)) m)
theorem zero_eigenspace_ad_annihilates (e : ∀ i, p i → i = 0) (m : v ∈ height_growth_structure L h p) : ad L K h *ᵥ v = 0 := by simpa using single_eigenvalue_ad_action e m
theorem ext_implies_group_action_axioms (k : p 0) (e : ad L K h *ᵥ v = 0) : v ∈ height_growth_structure L h p := eigenvector_in_weight_space k (by simpa using e)
theorem bilinear_map_eigenspace_product {T : Type} [AddCommGroup T] [Module K T] (β : vec_2 n K →ₗ[K] vec_2 n K →ₗ[K] T) (W : Submodule K T) (e : ∀ i j x y, p i → q j →
    ad L K h *ᵥ x = (i : K) • x → ad L K h *ᵥ y = (j : K) • y → β x y ∈ W) (m : x ∈ height_growth_structure L h p) (m' : y ∈ height_growth_structure L h q) : β x y ∈ W :=
  connected_group_induction (W.comap (β.flip y)) (fun i k x f => connected_group_induction (W.comap (β x)) (fun j t y g => e i j x y k t f g) m') m
theorem ad_product_eigenspace (e : ∀ i j, p i → q j → r (i + j)) (m : x ∈ height_growth_structure L h p) (m' : y ∈ height_growth_structure L h q) : ad L K x *ᵥ y ∈ height_growth_structure L h r :=
  bilinear_map_eigenspace_product (matrix_block_diagonal_support L) _ (fun i j x y k t f g => eigenvector_in_weight_space (e i j k t) (show ad L K h *ᵥ ad L K x *ᵥ y = _ • ad L K x *ᵥ y by
    rw [twisted_discriminant, f, g, ad_smul_linear_bilinear_symplectic_bounds, smul_mulVec, mulVec_smul, Int.cast_add, add_smul])) m m'
variable [CharZero K]
theorem bracket_eigenspace_vanishing (e : ∀ i j, p i → q j → i + j ≠ 0) (m : x ∈ height_growth_structure L h p) (m' : y ∈ height_growth_structure L h q) : kappa_abs_sum L x y = 0 :=
  bilinear_map_eigenspace_product (kappa_abs_sum L) ⊥ (fun i j x y k t f g => mul_left_cancel₀ (Int.cast_ne_zero.2 (e i j k t)) (by
    have := adjugate_relation_inverse (L := L) h x y
    rw [f, g, map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul] at this
    push_cast; linear_combination this)) m m'
variable (L h p) in
theorem existence_of_commuting_projection : ∃ M ∈ adjoin K {ad L K h}, ∀ q, ∀ v ∈ height_growth_structure L h q,
    M *ᵥ v ∈ height_growth_structure L h (fun i => q i ∧ p i) ∧ v - M *ᵥ v ∈ height_growth_structure L h fun i => q i ∧ ¬ p i := by
  classical
  obtain ⟨M, m, f⟩ := normalizer_element_has_weight (ad L K h) fun μ => if ∃ i : ℤ, p i ∧ μ = i then 1 else 0
  refine ⟨M, m, fun q v => connected_group_induction ((height_growth_structure L h fun i => q i ∧ p i).comap M.mulVecLin ⊓ (height_growth_structure L h fun i => q i ∧ ¬ p i).comap
    (.id - M.mulVecLin)) fun i k v e => ?_⟩
  simp only [Submodule.mem_inf, Submodule.mem_comap, mulVecLin_apply, LinearMap.sub_apply, LinearMap.id_apply]
  rw [f _ v e]
  by_cases t : p i
  · simp only [if_pos (⟨i, t, rfl⟩ : ∃ j : ℤ, p j ∧ (i : K) = j), one_smul, sub_self]
    exact ⟨eigenvector_in_weight_space ⟨k, t⟩ e, zero_mem _⟩
  · simp only [if_neg fun (⟨j, g, g'⟩ : ∃ j : ℤ, p j ∧ (i : K) = j) => t (Int.cast_injective g' ▸ g), zero_smul, sub_zero]
    exact ⟨zero_mem _, eigenvector_in_weight_space ⟨k, t⟩ e⟩
theorem ad_injective_via_dot_product (f : of_lb_and L h = ⊤) (nd : ∀ x ∈ V, (∀ y ∈ V, kappa_abs_sum L x y = 0) → x = 0) (e : ∀ v ∈ V, ad L K h *ᵥ v ∈ V) (m : z ∈ V)
    (k : ∀ y ∈ V, y ∈ height_growth_structure L h (fun i => ¬ p (-i)) → kappa_abs_sum L z y = 0) : z ∈ height_growth_structure L h p := by
  obtain ⟨M, m1, double_poly_map⟩ := existence_of_commuting_projection L h p
  obtain ⟨N, n1, shift_two⟩ := existence_of_commuting_projection L h fun i => ¬ p (-i)
  obtain ⟨integer_matrix_one, total_scale⟩ := double_poly_map _ z (full_eigenspace_of_top f z)
  rw [sub_eq_zero.1 (nd _ (sub_mem m (lift_matrix_invariance m1 e z m)) fun y t => ?_)]
  · exact ad_exp_submonoid_monotone (fun _ => And.right) integer_matrix_one
  obtain ⟨one_le_y_x, y2⟩ := shift_two _ y (full_eigenspace_of_top f y)
  rw [← sub_add_cancel y (N *ᵥ y), map_add, bracket_eigenspace_vanishing (fun i j g g' o => g'.2 (by rw [neg_eq_of_add_eq_zero_left o]; exact g.2)) total_scale y2,
    map_sub, LinearMap.sub_apply, k _ (lift_matrix_invariance n1 e y t) (ad_exp_submonoid_monotone (fun _ => And.right) one_le_y_x),
    bracket_eigenspace_vanishing (fun i j g g' o => g'.2 (by rw [neg_eq_of_add_eq_zero_left o]; exact g.2)) integer_matrix_one one_le_y_x, sub_self, add_zero]
theorem finite_special_elements {P : Type} [AddCommGroup P] [Module K P] [FiniteDimensional K P] (T : End K P) :
    ∃ k : ℕ, ∀ i : ℤ, k ≤ i.natAbs → T.eigenspace i = ⊥ := by
  obtain ⟨k, e⟩ := ((T.finite_hasEigenvalue.preimage (Int.cast_injective (α := K)).injOn).image Int.natAbs).bddAbove
  exact ⟨k + 1, fun i t => by_contra fun g => by have := e ⟨i, End.hasEigenvalue_iff.2 g, rfl⟩; omega⟩
variable (L x y) in
def same_charpoly_under_rep : Prop := ∀ (m : ℕ) (ρ : vec_2 n K →ₗ[K] sq_matrix m K), (∀ u v, ρ (Lie.commutator_x L K u v) = ρ u * ρ v - ρ v * ρ u) →
  (ρ x).charpoly = (ρ y).charpoly
omit [CharZero K] in
theorem same_charpoly_under_rep.trans (e : same_charpoly_under_rep L x y) (f : same_charpoly_under_rep L y z) : same_charpoly_under_rep L x z := fun m ρ k => (e m ρ k).trans (f m ρ k)
omit [CharZero K] in
theorem same_charpoly_under_rep.symm (e : same_charpoly_under_rep L x y) : same_charpoly_under_rep L y x := fun m ρ k => (e m ρ k).symm
omit [CharZero K] in
theorem same_charpoly_under_rep.ad (e : same_charpoly_under_rep L x y) : (ad L K x).charpoly = (ad L K y).charpoly := e n (ad_linear_map_simultaneous_diagonalization_lie L K) ad_antisymmetry_lie_algebra_adjoint_properties
theorem positive_diff_implies_equivalence (m : x ∈ height_growth_structure L h (0 ≤ ·)) (m' : y - x ∈ height_growth_structure L h (· > 0)) : same_charpoly_under_rep L y x := fun k ρ e => by
  obtain ⟨G, g1, g2, l, eta2_over_eta3_cubed⟩ : ∃ G : ℤ → Submodule K (sq_matrix k K), (∀ (i j : ℤ) X, i ≤ j → ρ h * X - X * ρ h = (j : K) • X → X ∈ G i) ∧
      (∀ i (W : Submodule K (sq_matrix k K)), (∀ (j : ℤ) X, i ≤ j → ρ h * X - X * ρ h = (j : K) • X → X ∈ W) → ∀ ⦃X⦄, X ∈ G i → X ∈ W) ∧
      ∃ l : ℕ, G l ≤ ⊥ := ⟨fun i => ⨆ j, ⨆ _ : i ≤ j, End.eigenspace (LinearMap.mulLeft K (ρ h) - LinearMap.mulRight K (ρ h)) j,
    fun i j X t f => Submodule.mem_iSup_of_mem j (Submodule.mem_iSup_of_mem t (End.mem_eigenspace_iff.2 f)),
    fun i W t => SetLike.le_def.1 (iSup_le fun j => iSup_le fun f X g => t j X f (End.mem_eigenspace_iff.1 g)),
    (finite_special_elements _).imp fun l t => iSup₂_le fun j f => (t j (by omega)).le⟩
  have analytic_zeta_polynomial_dependence_result : ∀ i j, ∀ X ∈ G i, ∀ Y ∈ G j, X * Y ∈ G (i + j) := fun i j X f Y g => g2 i ((G (i + j)).comap (LinearMap.mulRight K Y))
    (fun i' X t f => g2 j ((G (i + j)).comap (LinearMap.mulLeft K X)) (fun j' Y t' g => g1 _ (i' + j') (X * Y) (add_le_add t t') (by
      rw [Int.cast_add, add_smul, ← smul_mul_assoc, ← mul_smul_comm, ← f, ← g]; noncomm_ring)) g) f
  have integer_null_vector_existence_result : ∀ i, ∀ v ∈ height_growth_structure L h (i ≤ ·), ρ v ∈ G i := fun i v => connected_group_induction ((G i).comap ρ) fun j t v f =>
    g1 i j _ t (by rw [← e, Lie.commutator_x, f, map_smul])
  have existence_bound_lie_auxiliary : 1 ∈ G 0 := g1 0 0 1 le_rfl (by simp)
  refine eq_of_infinite_eval_eq _ _ ((ρ x).finite_spectrum.infinite_compl.mono fun t f => ?_)
  have f' : IsUnit (t • 1 - ρ x) := Algebra.algebraMap_eq_smul_one (A := sq_matrix k K) t ▸ spectrum.notMem_iff.1 f
  obtain ⟨⟨Y, one_le_y_x⟩, y2⟩ := LinearMap.surjective_of_injective (f := (LinearMap.mulLeft K (t • 1 - ρ x)).restrict (p := G 1) (q := G 1)
    fun Y g => analytic_zeta_polynomial_dependence_result 0 1 _ (sub_mem ((G 0).smul_mem t existence_bound_lie_auxiliary) (integer_null_vector_existence_result 0 x m)) Y g) (fun Y Z g => Subtype.ext (f'.mul_left_cancel
      (congrArg Subtype.val g))) ⟨_, integer_null_vector_existence_result 1 _ m'⟩
  replace y2 : (t • 1 - ρ x) * Y = ρ (y - x) := congrArg Subtype.val y2
  have h_zero_set_cover : ∀ j : ℕ, Y ^ j ∈ G j := fun j => by
    induction j with
    | zero => exact existence_bound_lie_auxiliary
    | succ j ih => rw [pow_succ]; exact analytic_zeta_polynomial_dependence_result _ _ _ ih _ one_le_y_x
  have def_delta_weighted_term := congrArg (eval 1) (nilpotent_iff_charpoly_is_power.1 ⟨l, eta2_over_eta3_cubed (h_zero_set_cover l)⟩)
  rw [eval_charpoly, map_one, eval_pow, eval_X, one_pow] at def_delta_weighted_term
  rw [Set.mem_setOf, eval_charpoly, eval_charpoly, scalar_apply, ← smul_one_eq_diagonal, ← mul_one (t • 1 - ρ x).det, ← def_delta_weighted_term, ← det_mul,
    mul_sub, y2, mul_one, map_sub, sub_sub, add_sub_cancel]
theorem positive_cone_element_is_nilpotent (m : y ∈ height_growth_structure L h (· > 0)) : IsNilpotent (ad L K y) :=
  nilpotent_iff_charpoly_is_power.2 ((positive_diff_implies_equivalence (zero_mem _) (by rwa [sub_zero])).ad.trans (nilpotent_iff_charpoly_is_power.1 (by rw [ad_zero_simultaneous_diagonalization_lie]; exact .zero)))
omit [CharZero K] in
theorem engel_subalgebra_maximality (s : Lie.Sub L V) (k : ∀ x ∈ V, IsNilpotent (ad L K x)) (e : ∀ x ∈ V, ad L K z *ᵥ x ∈ V) (m : x ∈ V) : kappa_abs_sum L z x = 0 := by
  obtain ⟨l, f⟩ := nilpotent_ad_implies_engel_range s k
  exact (ad_trace_bilinear_form _ _).trans (trace_zero_from_flag (fun k => (ad_action_span L V)^[k] ⊤) rfl (f ⊤) fun k v c => by
    rw [← mulVec_mulVec]; exact ad_preserves_iterate e (fun _ _ => Submodule.mem_top) _ _ (ad_iterate_step_membership k x m v c))

variable {J : vec_2 n ℝ} (left_kernel_of_one_minus_eps : J ∈ special_mu_set L)
include left_kernel_of_one_minus_eps
theorem matrix_vector_product_trivial_kernel (e : ∀ y, kappa_abs_sum L x y = 0) : x = 0 := eq_zero_of_mulVec_eq_zero (M_nonsingular left_kernel_of_one_minus_eps) (funext fun i => by
  have := (ad_killing_form_symmetric (Pi.single i 1) x).trans (e _)
  rwa [show kappa_abs_sum L _ x = _ from single_dotProduct _ _ i, one_mul] at this)
theorem adjoin_preserves_annihilation (m : ad L K s ∈ adjoin K {ad L K b}) (e : ad L K b *ᵥ y = 0) : ad L K s *ᵥ y = 0 := ad_trivial_kernel left_kernel_of_one_minus_eps (by
  rw [ad_antisymmetry_lie_algebra_adjoint_properties, (Algebra.commute_of_mem_adjoin_singleton_of_commute m (ad_orthogonal_implies_commute e).symm).eq, sub_self])
theorem local_constancy_of_coordinates (s : Lie.Sub L V) (u : ∀ x ∈ V, IsNilpotent (ad L K x)) : ∃ h, of_lb_and L h = ⊤ ∧ V ≤ height_growth_structure L h (· > 0) ∧
    ∀ z, (∀ x ∈ V, ad L K z *ᵥ x ∈ V) → z ∈ height_growth_structure L h (0 ≤ ·) := by
  obtain ⟨N, ⟨n1, shift_two, degree_triple, square_cubic_bound⟩, max_bound_bounded_arithmetic_instances_3_2⟩ := (wellFounded_gt (α := is_symplectic_form n K)).has_min {N | V ≤ N ∧ Lie.Sub L N ∧
    (∀ x ∈ N, IsNilpotent (ad L K x)) ∧ ∀ z, (∀ x ∈ V, ad L K z *ᵥ x ∈ V) → ∀ x ∈ N, ad L K z *ᵥ x ∈ N}
    ⟨V, le_rfl, s, u, fun _ => id⟩
  obtain ⟨m, e⟩ := nilpotent_ad_implies_engel_range shift_two degree_triple
  obtain ⟨o, one_le_I_one, one_le_two_pow_nat⟩ := exists_orthogonal_complement_involution (K := K) left_kernel_of_one_minus_eps
  obtain ⟨Q, q_bracket_bound, pm_identity⟩ := exists_normalizer_submodule L N
  have l1 : N ≤ Q := fun x a => (pm_identity x).2 (shift_two x a)
  have choice_q_H_pi_bound : N ≤ o Q := fun x a => (one_le_I_one _ x).2 fun z b => engel_subalgebra_maximality shift_two degree_triple ((pm_identity z).1 b) a
  have m_divisible_by_three : ∀ z ∈ Q, ∀ x ∈ o Q, ad L K z *ᵥ x ∈ o Q := fun z a x b => (one_le_I_one _ _).2 fun w c =>
    neg_eq_zero.1 ((ad_skew_orthogonality z w x).symm.trans ((one_le_I_one _ x).1 b _ (q_bracket_bound z a w c)))
  have choice_cp_log_q_bound : Q ⊓ o Q = N := ((le_inf l1 choice_q_H_pi_bound).eq_of_not_lt (max_bound_bounded_arithmetic_instances_3_2 _ ⟨n1.trans (le_inf l1 choice_q_H_pi_bound), fun x a z b =>
    ⟨q_bracket_bound x a.1 z b.1, m_divisible_by_three x a.1 z b.2⟩, fun x a => ad_nilpotent_from_orthogonality left_kernel_of_one_minus_eps ((pm_identity x).1 a.1) fun w c => (one_le_I_one _ x).1 a.2 w ((pm_identity w).2 c),
    fun z a x b => ⟨q_bracket_bound z ((pm_identity z).2 (square_cubic_bound z a)) x b.1, m_divisible_by_three z ((pm_identity z).2 (square_cubic_bound z a)) x b.2⟩⟩)).symm
  have le_H_plus_one_times_pi : ∀ k, (ad_action_span L N)^[k] (o Q) ≤ N → o Q ≤ N := fun k => by
    induction k with
    | zero => exact id
    | succ k ih =>
      exact fun c => ih fun v a => choice_cp_log_q_bound.le ⟨(pm_identity v).2 fun x b => ad_antisymmetric_simultaneous_diagonalization_lie v x ▸ neg_mem (c (ad_iterate_step_membership k x b v a)),
        ad_iterate_antitone (fun x b => m_divisible_by_three x (l1 b)) k.zero_le a⟩
  obtain ⟨h, h1, h2⟩ := nilpotent_eigenspace_decomposition_simultaneous_diagonalization_lie left_kernel_of_one_minus_eps (e N) (fun x a z b => (one_le_I_one _ z).1 (choice_q_H_pi_bound b) x (l1 a)) fun z c =>
    (pm_identity z).1 ((one_le_two_pow_nat Q).le ((one_le_I_one _ z).2 fun x a => c x (le_H_plus_one_times_pi m ((e _).trans_le bot_le) a)))
  exact ⟨h, h1, n1.trans_eq h2, fun z a => ad_injective_via_dot_product (V := ⊤) h1 (fun x _ k => matrix_vector_product_trivial_kernel left_kernel_of_one_minus_eps fun y => k y trivial) (fun _ _ => trivial) trivial
    fun y _ k => engel_subalgebra_maximality shift_two degree_triple (square_cubic_bound z a) (h2.ge (ad_exp_submonoid_monotone (q := (· > 0)) (fun i t => by omega) k))⟩
theorem nilpotent_diff_implies_equivalence (e : ad L K x *ᵥ y = 0) (k : IsNilpotent (ad L K (y - x))) : same_charpoly_under_rep L y x := by
  have z : ∀ w, ad L K w *ᵥ (y - x) = 0 → ∀ v ∈ K ∙ (y - x), ad L K w *ᵥ v ∈ K ∙ (y - x) := fun w f v g => by
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 g
    rw [mulVec_smul, f, smul_zero]; exact zero_mem _
  obtain ⟨h, -, h2, h3⟩ := local_constancy_of_coordinates left_kernel_of_one_minus_eps (V := K ∙ (y - x)) (fun w f => z w (by
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 f
    rw [ad_smul_linear_bilinear_symplectic_bounds, smul_mulVec, ad_self_zero, smul_zero])) fun w f => by
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 f
    rw [ad_smul_linear_bilinear_symplectic_bounds]; exact k.smul t
  exact positive_diff_implies_equivalence (h3 x (z x (by rw [mulVec_sub, e, ad_self_zero, sub_self]))) (h2 (Submodule.mem_span_singleton_self _))

end almost_complex_lattice_automorphic.LT.A.K
