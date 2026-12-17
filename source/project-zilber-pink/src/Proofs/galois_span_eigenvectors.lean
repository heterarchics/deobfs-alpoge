import Proofs.galois_stable_submodule
import Proofs.adic_valuation_splitting
import Proofs.lie_algebra_embedding_2
import Proofs.ad_kernel_subalgebra

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace almost_complex_lattice_automorphic.matrix_degree_bounded.galois_span_eigenvectors
open Matrix almost_complex_lattice_automorphic.LT almost_complex_lattice_automorphic.LT.A almost_complex_lattice_automorphic.Lie almost_complex_lattice_automorphic.L Complex Submodule
open Module (finrank)
open Top (filtration_structure_filtration_weight_decomposition main_hypothesis_bundle_derivation_property_equivalence)
variable {D : data_bundle_almost_complex_lattice_automorphic} {E : filtration_structure_filtration_weight_decomposition} (p : main_hypothesis_bundle_derivation_property_equivalence D E) {V : Submodule ℂ (vec_2 D.n ℂ)} {t x y : vec_2 D.n ℂ} {i j : Fin p.m} {σ : fixed_weight_structure}

theorem construct_H_from_e (d : i ≠ j) (a : x ∈ cons_bit (p.U i)) (b : y ∈ cons_bit (p.U j)) : B D.L x y = 0 := bilinear_on_spans (V := ⊥) (fun u c w e => by
  rw [← rational_ad_mul_compat_complex, mem_iff_ad_zero.1 (p.sum.2 j i d.symm e) u c]; exact funext fun _ => Rat.cast_zero) a b
theorem union_of_components_in_V (h : ∀ j, cons_bit (p.U j) ≤ V) (x) : x ∈ V :=
  span_le_iff.2 (fun _ m => iSup_le (a := integrality_conditions_main V) (fun j _ c => h j (mem_span_iff_x.2 c)) (p.sum.1.ge m)) (Top.U.element_in_span_top x)
theorem bilinear_form_preserves_component (j) (x) : ∀ y ∈ W (p.P j), B D.L x y ∈ W (p.P j) := orthogonal_complement_mem_iff.1 (union_of_components_in_V p (fun i u a => orthogonal_complement_mem_iff.2 fun y b => by
  obtain rfl | d := eq_or_ne i j
  exacts [witt_ideal _ a b, zero_mem_V (construct_H_from_e p d a (span_le_subalgebra _ b))]) x)
theorem S_maps_basis_into_U (j σ i) : S σ ((p.P j).e i) ∈ cons_bit (p.U j) := (p.P j).gen.1.2 σ i
theorem centralizer_zero (h : ∀ j σ i, B D.L x (S σ ((p.P j).e i)) = 0) : x = 0 := ad_trivial_kernel D.mem (ext_iff_mulVec.2 fun y =>
  (LinearMap.mem_ker.1 (union_of_components_in_V p (V := LinearMap.ker (B D.L x)) (fun j => A.gen _ (fun u a v b => by
    rw [LinearMap.mem_ker] at a b ⊢
    exact (b_jacobi_identity x u v).trans (by rw [a, b]; simp)) (h j)) y)).trans (zero_mulVec _).symm)
theorem all (h : ∀ j σ, ∀ x ∈ W (p.P j), S σ x ∈ V) (x) : x ∈ V := union_of_components_in_V p (fun j => by
  have k : ∀ u, galois_span (W (p.P j)) ≤ (galois_span (W (p.P j))).comap (B D.L u) := fun u => galois_span_le fun σ y c => by
    rw [mem_comap, bilinear_equiv_commute]; exact galois_apply_mem_galois_span σ (bilinear_form_preserves_component p j _ y c)
  exact (A.gen (p.P j) (W := galois_span (W (p.P j))) (fun u _ y b => show B D.L u y ∈ _ from k u b) fun σ i => galois_apply_mem_galois_span σ (e_i_in_minimal_lie_sub i)).trans
    (galois_span_le (h j))) x
def T : Submodule ℂ (vec_2 D.n ℂ) := ⨅ (j) (σ) (i), (ℂ ∙ S σ ((p.P j).e i)).comap ((B D.L).flip (S σ ((p.P j).e i)))
theorem mem_torus_iff_diagonal : t ∈ T p ↔ ∀ j σ i, ∃ a : ℂ, a • S σ ((p.P j).e i) = B D.L t (S σ ((p.P j).e i)) := by
  simp [T, mem_iInf, mem_span_singleton]
theorem submodule_T_satisfies_opaque_property : ad_invariant_submodule_filtration_weight_decomposition (T p) := fun ρ t h => (mem_torus_iff_diagonal p).2 fun j σ i =>
  let ⟨a, e⟩ := (mem_torus_iff_diagonal p).1 h j (σ.trans ρ.symm) i
  ⟨ρ a, by rw [← s_symm_inverse_left ρ (S σ _), ← s_preserves_b, ← s_smul_compat, s_composition ρ.symm, e]⟩
theorem y_zero_in_T : unit_conjugate D.y₀ ∈ T p := (mem_torus_iff_diagonal p).2 fun _ σ i => ⟨_, (eigenvalue_equation_for_P_e _ σ i).symm⟩
theorem basis_element_in_T (j k) : hi_expand (p.P j) k ∈ T p := (mem_torus_iff_diagonal p).2 fun i σ l => by
  have m : hi_expand (p.P j) k ∈ W (p.P j) := minimal_lie_sub_closed_under_B (e_i_in_minimal_lie_sub k) (f_i_in_minimal_lie_sub k)
  obtain rfl | d := eq_or_ne j i
  · by_cases q : A.transcendental_witness E σ (.refl ℂ)
    · exact (group_action_eigenvector_dichotomy p.cm q).elim (fun h => ⟨_, ((h _ _ (basis_vector_is_joint_eigenvector _ l)).2 k).symm⟩) fun h => ⟨_, ((h _ _ (basis_vector_is_joint_eigenvector _ l)).2 k).symm⟩
    · exact ⟨0, (zero_smul _ _).trans ((three_way_shifted_sum _).mapped_G_satisfies_condition (p.opaque_composition_claim j).1 (fun z => q z.symm) m (e_i_in_minimal_lie_sub l)).symm⟩
  · exact ⟨0, (zero_smul _ _).trans (construct_H_from_e p d (span_le_subalgebra _ m) (S_maps_basis_into_U p i σ l)).symm⟩
variable {p}
theorem T_is_isotropic (a : t ∈ T p) (b : x ∈ T p) : B D.L t x = 0 := centralizer_zero p fun j σ i => by
  obtain ⟨⟨c, e⟩, c', e'⟩ := And.intro ((mem_torus_iff_diagonal p).1 a j σ i) ((mem_torus_iff_diagonal p).1 b j σ i)
  have := b_jacobi_identity (L := D.L) t x (S σ ((p.P j).e i))
  rw [← e, ← e', map_smul, map_smul, ← e, ← e', smul_comm] at this
  exact (add_eq_right.1 this.symm)
theorem T_is_maximal_isotropic (h : ∀ t ∈ T p, B D.L t x = 0) : x ∈ T p := (mem_torus_iff_diagonal p).2 fun j σ i => by
  obtain ⟨q, R⟩ := exists_root_at_places D.mem (bilinear_form_preserves_component p j)
  obtain ⟨c, e⟩ := R.line _ _ (B D.L (S σ.symm x) ((p.P j).e i)) (by simp) (basis_vector_is_joint_eigenvector _ i) ((three_way_shifted_sum _).e0 i)
    ⟨bilinear_form_preserves_component p j _ _ (e_i_in_minimal_lie_sub i), fun k => by
      rw [b_jacobi_identity, (basis_vector_is_joint_eigenvector _ i).2, map_smul, bilinear_equiv_commute, h _ (submodule_T_satisfies_opaque_property p _ _ (basis_element_in_T p j k)), map_zero, map_zero, LinearMap.zero_apply, zero_add]⟩
  exact ⟨σ c, by rw [bilinear_equiv_commute, ← e, s_smul_compat]⟩
theorem T_action_is_scalar_on_components (a : t ∈ T p) (j) : ∃ c : Fin (p.r j) → ℂ, ∀ v x, joint_eigenvector (p.P j) v x → B D.L t x = (∑ k, v k * c k) • x := by
  choose c e using (mem_torus_iff_diagonal p).1 a j
  exact ⟨_, fun v x h => h.tor (fun i => (e (.refl ℂ) i).symm) fun i => ⟨c (matrix_conjugate.trans (.refl ℂ)) i, by
    rw [show (p.P j).f i = _ from (three_way_shifted_sum _).bounded_moment_condition i (.refl ℂ), map_smul, ← e, smul_comm]⟩⟩
theorem det_nat_abs_pos {a b : ℂ} (h : B D.L t x = a • x) (h' : B D.L t y = b • y) (d : a + b ≠ 0) : x ⬝ᵥ transpose_relation D.L ℂ *ᵥ y = 0 := by
  have := ad_skew_orthogonality (L := D.L) t x y
  rw [← b_eq_ad_mul_vec, ← b_eq_ad_mul_vec, h, h', smul_dotProduct, mulVec_smul, dotProduct_smul, eq_neg_iff_add_eq_zero, ← add_smul] at this
  exact (smul_eq_zero.1 this).resolve_left d

def pair_with_shift (x : vec_2 D.n ℂ) : Fin 2 → vec_2 D.n ℂ := ![x, S matrix_conjugate x]
def submatrix_is_type_A (x : vec_2 D.n ℂ) (_ : Fin 1) : vec_2 D.n ℂ := B D.L x (S matrix_conjugate x)
abbrev span_of_pair (x : vec_2 D.n ℂ) := galois_span (Set.range (pair_with_shift x))
abbrev span_of_bilinear_pair (x : vec_2 D.n ℂ) := galois_span (Set.range (submatrix_is_type_A x))
theorem degree_sequence {a b} (c : a ∈ span ℂ (Set.range (pair_with_shift x))) (e : b ∈ span ℂ (Set.range (pair_with_shift x))) : B D.L a b ∈ span ℂ (Set.range (submatrix_is_type_A x)) := by
  have t : B D.L x (S matrix_conjugate x) ∈ span ℂ (Set.range (submatrix_is_type_A x)) := subset_span ⟨0, rfl⟩
  obtain ⟨⟨r, rfl⟩, s, rfl⟩ := And.intro ((mem_span_range_iff_exists_fun ℂ).1 c) ((mem_span_range_iff_exists_fun ℂ).1 e)
  simp only [Fin.sum_univ_two, show pair_with_shift x 0 = x from rfl, show pair_with_shift x 1 = S matrix_conjugate x from rfl, map_add, map_smul, LinearMap.add_apply,
    LinearMap.smul_apply, b_self_zero, b_antisymmetric (S matrix_conjugate x) x, smul_zero, zero_add, add_zero]
  exact add_mem (smul_mem _ _ (smul_mem _ _ (neg_mem t))) (smul_mem _ _ (smul_mem _ _ t))
theorem poly_set_from_zeta (s : ad_invariant_submodule_filtration_weight_decomposition V) (a : x ∈ V) (b : B D.L x (S matrix_conjugate x) ∈ V) : span_of_pair x ⊔ span_of_bilinear_pair x ≤ V :=
  sup_le (fun _ => linear_map_on_galois_span .id fun σ => Fin.forall_fin_two.2 ⟨s σ _ a, s σ _ (s matrix_conjugate _ a)⟩) fun _ => linear_map_on_galois_span .id fun σ _ => s σ _ b
theorem join_span_pair_is_subspace : ad_invariant_submodule_filtration_weight_decomposition (span_of_pair x ⊔ span_of_bilinear_pair x) := fun σ w a => by
  obtain ⟨u, b, c, d, rfl⟩ := mem_sup.1 a
  rw [map_add]
  exact add_mem_sup (galois_span_is_stable σ u b) (galois_span_is_stable σ c d)
section
variable {v : Fin (p.r j) → ℤ} (h : joint_eigenvector (p.P j) v x)
include h
theorem eqv_scaling : ∀ i, ∃ u, (u = v ∨ u = -v) ∧ joint_eigenvector (p.P j) u (pair_with_shift x i) := Fin.forall_fin_two.2 ⟨⟨_, .inl rfl, h⟩, _, .inr rfl, h.matrix_conjugate⟩
theorem gl_int_to_matrix_R (i) : pair_with_shift x i ∈ W (p.P j) := (eqv_scaling h i).choose_spec.2.1
theorem ring_hom_matrix_vector_compat (i) : submatrix_is_type_A x i ∈ W (p.P j) := minimal_lie_sub_closed_under_B h.1 h.matrix_conjugate.1
theorem perm_from_sum_elim (a : t ∈ T p) (σ i) : ∃ c : ℂ, B D.L t (S σ (pair_with_shift x i)) = c • S σ (pair_with_shift x i) :=
  let ⟨_, e⟩ := T_action_is_scalar_on_components (submodule_T_satisfies_opaque_property p σ.symm t a) j
  ⟨_, by rw [bilinear_equiv_commute, e _ _ (eqv_scaling h i).choose_spec.2, s_smul_compat]⟩
theorem khatri_rao_transpose : span_of_bilinear_pair x ≤ T p := fun _ => linear_map_on_galois_span .id fun σ _ => submodule_T_satisfies_opaque_property p σ _ (T_is_maximal_isotropic fun t a => by
  obtain ⟨c, e⟩ := T_action_is_scalar_on_components a j
  rw [submatrix_is_type_A, b_jacobi_identity, e _ _ h, e _ _ h.matrix_conjugate]; simp)
theorem join_span_pair_torus_invariant (t) (a : t ∈ T p) : ∀ w ∈ span_of_pair x ⊔ span_of_bilinear_pair x, B D.L t w ∈ span_of_pair x ⊔ span_of_bilinear_pair x := fun w b => by
  obtain ⟨u, c, w, e, rfl⟩ := mem_sup.1 b
  rw [map_add, T_is_isotropic a (khatri_rao_transpose h e), add_zero]
  refine mem_sup_left (linear_map_on_galois_span (B D.L t) (fun σ i => ?_) c)
  obtain ⟨c, e⟩ := perm_from_sum_elim h a σ i
  rw [e]
  exact smul_mem _ c (galois_apply_mem_galois_span σ ⟨i, rfl⟩)
variable (v0 : v ≠ 0)
include v0
theorem disjoint_complement_and_subgroup : span_of_pair x ⊓ T p = ⊥ := eq_bot_iff.2 fun w a => Q_to_B D.mem (submodule_T_satisfies_opaque_property p matrix_conjugate) (fun w b => zero_mem_V (T_is_isotropic (y_zero_in_T p) b)) w a.2 fun t b => by
  obtain ⟨l, p_adic_prime_nonzero⟩ := nonzero_weight_nonzero_image (p.P j) v0
  rw [← toBilin'_apply']
  refine linear_map_on_galois_span ((toBilin' (transpose_relation D.L ℂ)).flip t) (N := ⊥) (fun σ i => ?_) a.1
  obtain ⟨u, c, e⟩ := eqv_scaling h i
  show toBilin' (transpose_relation D.L ℂ) (S σ (pair_with_shift x i)) t = 0
  rw [toBilin'_apply']
  refine det_nat_abs_pos (t := S σ (hi_expand (p.P j) l)) (by rw [← s_preserves_b, e.2, s_smul_compat]) ((T_is_isotropic (submodule_T_satisfies_opaque_property p σ _ (basis_element_in_T p j l)) b).trans (zero_smul ℂ t).symm) ?_
  rcases c with rfl | rfl <;> simpa [neg_vecMul] using p_adic_prime_nonzero
variable (x0 : x ≠ 0)
include x0
theorem shift_preserves_span_pair (σ) (a : A.transcendental_witness E σ (.refl ℂ)) (i) : S σ (pair_with_shift x i) ∈ span ℂ (Set.range (pair_with_shift x)) := by
  obtain ⟨q, R⟩ := exists_root_at_places D.mem (bilinear_form_preserves_component p j)
  have specialized_vector : ∀ u y, u = v ∨ u = -v → joint_eigenvector (p.P j) u y → y ∈ span ℂ (Set.range (pair_with_shift x)) := by
    rintro _ y (rfl | rfl) a
    · obtain ⟨c, rfl⟩ := R.line _ _ _ v0 h x0 a
      exact smul_mem _ c (subset_span ⟨0, rfl⟩)
    · obtain ⟨c, rfl⟩ := R.line _ _ _ (neg_ne_zero.2 v0) h.matrix_conjugate (s_nonzero_preservation x0) a
      exact smul_mem _ c (subset_span ⟨1, rfl⟩)
  obtain ⟨u, b, c⟩ := eqv_scaling h i
  exact (group_action_eigenvector_dichotomy p.cm a).elim (fun e => specialized_vector _ _ b (e _ _ c)) fun e => specialized_vector _ _ (b.symm.imp neg_eq_iff_eq_neg.2 (congrArg _)) (e _ _ c)
theorem three_way_index_sum_type : ∀ t ∈ span_of_pair x ⊔ span_of_bilinear_pair x, ∀ w ∈ span_of_pair x ⊔ span_of_bilinear_pair x, B D.L t w ∈ span_of_pair x ⊔ span_of_bilinear_pair x := fun t a w b => by
  obtain ⟨u, c, t, e, rfl⟩ := mem_sup.1 a
  rw [map_add, LinearMap.add_apply]
  refine add_mem ?_ (join_span_pair_torus_invariant h t (khatri_rao_transpose h e) w b)
  obtain ⟨u', c', w, e', rfl⟩ := mem_sup.1 b
  rw [map_add, b_antisymmetric u w]
  refine add_mem (mem_sup_right (linear_map_on_galois_span (B D.L u) (fun ρ k => linear_map_on_galois_span ((B D.L).flip (S ρ (pair_with_shift x k))) (fun σ i => ?_) c) c'))
    (neg_mem (join_span_pair_torus_invariant h w (khatri_rao_transpose h e') u (mem_sup_left c)))
  rw [LinearMap.flip_apply, bilinear_equiv_commute, s_composition]
  by_cases c : A.transcendental_witness E (σ.trans ρ.symm) (.refl ℂ)
  · exact galois_apply_mem_span_galois_span ρ (degree_sequence (shift_preserves_span_pair h v0 x0 _ c i) (subset_span ⟨k, rfl⟩))
  · exact zero_mem_V ((congrArg (S ρ) ((three_way_shifted_sum _).mapped_G_satisfies_condition (p.opaque_composition_claim j).1 c (gl_int_to_matrix_R h i) (gl_int_to_matrix_R h k))).trans (map_zero _))
theorem kappa_injective : B D.L x (S matrix_conjugate x) ≠ 0 := fun z => by
  obtain ⟨l, p_adic_prime_nonzero⟩ := nonzero_weight_nonzero_image (p.P j) v0
  refine x0 (Q_to_B D.mem (W := span ℂ (Set.range (pair_with_shift x))) (fun w => semilinear_map_on_span (S matrix_conjugate) (shift_preserves_span_pair h v0 x0 matrix_conjugate fun _ _ => id))
    (fun w => semilinear_map_on_span (B D.L (unit_conjugate D.y₀)) fun i => ?_) x (subset_span ⟨0, rfl⟩) fun w a => ?_)
  · obtain ⟨c, e : B D.L _ (pair_with_shift x i) = c • pair_with_shift x i⟩ := perm_from_sum_elim h (y_zero_in_T p) (.refl ℂ) i
    rw [e]
    exact smul_mem _ c (subset_span ⟨i, rfl⟩)
  rw [← toBilin'_apply']
  refine semilinear_map_on_span (toBilin' (transpose_relation D.L ℂ) x) (N := ⊥) (Fin.forall_fin_two.2 ⟨?_, ?_⟩) a <;> rw [mem_bot, toBilin'_apply']
  · exact det_nat_abs_pos (h.2 l) (h.2 l) (add_self_eq_zero.not.2 p_adic_prime_nonzero)
  · have := ad_skew_orthogonality (L := D.L) x (hi_expand (p.P j) l) (S matrix_conjugate x)
    rw [← b_eq_ad_mul_vec, ← b_eq_ad_mul_vec, b_antisymmetric, h.2, z, mulVec_zero, dotProduct_zero, neg_dotProduct, neg_inj, smul_dotProduct] at this
    exact (smul_eq_zero.1 this).resolve_left p_adic_prime_nonzero
theorem finrank_join_equals_three_times_meet : finrank ℂ ↥(span_of_pair x ⊔ span_of_bilinear_pair x) = 3 * finrank ℂ ↥((span_of_pair x ⊔ span_of_bilinear_pair x) ⊓ T p) := by
  obtain ⟨q, R⟩ := exists_root_at_places D.mem (bilinear_form_preserves_component p j)
  obtain ⟨d, good_dim⟩ := R.dim D.mem (p.opaque_composition_claim j).1 p.cm
  obtain ⟨l, p_adic_prime_nonzero⟩ := nonzero_weight_nonzero_image (p.P j) v0
  have d2 := good_dim 2 (pair_with_shift x) (LinearIndependent.pair_iff.2 fun a b e => by
    have := congrArg (B D.L (hi_expand (p.P j) l)) e
    rw [map_add, map_smul, map_smul, h.2, h.matrix_conjugate.2, map_zero, smul_comm a, smul_comm b, eq_neg_of_add_eq_zero_right e, smul_neg,
      ← neg_smul, ← add_smul, smul_smul, smul_eq_zero_iff_left x0, mul_eq_zero] at this
    obtain rfl := this.resolve_left (by simpa [neg_vecMul] using p_adic_prime_nonzero)
    exact ⟨rfl, Or.resolve_right (by simpa using e) (s_nonzero_preservation (σ := matrix_conjugate) x0)⟩) (gl_int_to_matrix_R h) (shift_preserves_span_pair h v0 x0)
  have d1 := good_dim 1 (submatrix_is_type_A x) (linearIndependent_unique_iff.2 (kappa_injective h v0 x0)) (ring_hom_matrix_vector_compat h) fun σ a _ => by
    rw [submatrix_is_type_A, s_preserves_b]; exact degree_sequence (shift_preserves_span_pair h v0 x0 σ a 0) (shift_preserves_span_pair h v0 x0 σ a 1)
  have := finrank_sup_add_finrank_inf_eq (span_of_pair x) (span_of_bilinear_pair x)
  rw [eq_bot_iff.2 ((inf_le_inf_left _ (khatri_rao_transpose h)).trans (disjoint_complement_and_subgroup h v0).le), finrank_bot, d1, d2] at this
  rw [sup_comm, sup_inf_assoc_of_le _ (khatri_rao_transpose h), disjoint_complement_and_subgroup h v0, sup_bot_eq, sup_comm, d1]
  omega
theorem denominable_element {q} (R : weight_space_structure (p.P j) q) (z : v ⬝ᵥ (p.P j).μ σ = 0) (a : y ∈ span_of_pair x ⊔ span_of_bilinear_pair x) : B D.L (S σ.symm (unit_conjugate D.y₀)) (q *ᵥ y) = 0 := by
  have o : ∀ {ι : Type} {g : ι → _} {y}, (∀ i, g i ∈ W (p.P j)) → (∀ ρ, A.transcendental_witness E ρ (.refl ℂ) → ∀ i,
      B D.L (S σ.symm (unit_conjugate D.y₀)) (S ρ (g i)) = 0) → y ∈ galois_span (Set.range g) → B D.L (S σ.symm (unit_conjugate D.y₀)) (q *ᵥ y) = 0 := fun a b =>
    linear_map_on_galois_span (B D.L (S σ.symm (unit_conjugate D.y₀)) ∘ₗ q.mulVecLin) (N := ⊥) fun ρ i => by
      rw [mem_bot, LinearMap.comp_apply, mulVecLin_apply]
      by_cases e : A.transcendental_witness E ρ (.refl ℂ)
      · rw [R.id _ ((three_way_shifted_sum _).S_sigma_preserves_span_e_f p.cm e (a i)), b ρ e]
      · rw [R.identity_lift_in_equivalence_class D.mem (p.opaque_composition_claim j).1 e (a i), map_zero]
  obtain ⟨u, c, w, e, rfl⟩ := mem_sup.1 a
  rw [mulVec_add, map_add, o (ring_hom_matrix_vector_compat h) (fun ρ _ i => T_is_isotropic (submodule_T_satisfies_opaque_property p _ _ (y_zero_in_T p)) (khatri_rao_transpose h (galois_apply_mem_galois_span ρ ⟨i, rfl⟩))) e, add_zero]
  refine o (gl_int_to_matrix_R h) (fun ρ e i => semilinear_map_on_span (B D.L _) (N := ⊥) (fun i => ?_) (shift_preserves_span_pair h v0 x0 ρ e i)) c
  obtain ⟨u, b, c⟩ := eqv_scaling h i
  rw [mem_bot, ← s_symm_inverse_right σ (pair_with_shift x i), ← s_preserves_b, c.eigenvalue_equation_for_P_e p.cm, show u ⬝ᵥ (p.P j).μ σ = 0 by rcases b with rfl | rfl <;> simp [z], Int.cast_zero,
    mul_zero, zero_smul, map_zero]
omit v0 in
theorem annihilator_is_zero (al : p.holds_free_lattice_evaluation) (scaling_factor_existence : local_solution_data_group_action_analytic_solution (p.A j) v) : ∃ τ, v ⬝ᵥ (p.P j).μ τ = 0 := by
  obtain ⟨_, ⟨τ, rfl⟩, c, e⟩ := exists_even_dot_product (𝓜 := Set.range (p.P j).μ) (p.P j).eval_shift_hom.1 (p.opaque_composition_claim j).2.1 (p.opaque_composition_claim j).2.2.1 ⟨_, matrix_conjugate, rfl⟩
    (Set.forall_mem_range.2 fun τ l => al j τ _ ⟨_, .s 0 l .z, by simp⟩) scaling_factor_existence
  obtain ⟨m, m1, double_poly_map⟩ := span_covers_top D.mem (s_nonzero_preservation x0) (h.eigenvalue_equation_for_P_e p.cm τ)
  have := Int.cast_injective (mul_left_cancel₀ I_ne_zero double_poly_map)
  have := abs_le.1 m1
  exact ⟨τ, by omega⟩
end
theorem nilpotent_ad_implies_zero {q u} (R : weight_space_structure (p.P j) q) (z : B D.L (S σ.symm (unit_conjugate D.y₀)) (q *ᵥ A.le_pow_base_bound u) = 0) (a : u ∈ p.U j)
    (coordinate_cell : IsNilpotent (ad D.L ℚ u)) : u = 0 := by
  have integer_matrix_one : ∀ w ∈ W (p.P j), B D.L (A.le_pow_base_bound u - q *ᵥ A.le_pow_base_bound u) w = 0 := fun w b => by
    rw [b_antisymmetric, map_sub, ← R.mapped_G_satisfies_condition, R.id _ (by rw [b_antisymmetric]; exact neg_mem (bilinear_form_preserves_component p j _ w b)), sub_self, neg_zero]
  have pl : A.transcendental_witness E ((σ.trans matrix_conjugate).trans σ.symm) (.refl ℂ) := fun c d e => σ.symm_apply_eq.2
    (((p.cm.2.2 σ c d).2.symm.trans (congrArg σ e) :))
  obtain ⟨w, hw⟩ := exp_action_on_X (x := S σ (q *ᵥ A.le_pow_base_bound u)) (by
    have := R.map_complement D.mem (x := S ((σ.trans matrix_conjugate).trans σ.symm) (A.le_pow_base_bound u - q *ᵥ A.le_pow_base_bound u)) fun w b => by
      rw [← s_symm_inverse_left ((σ.trans matrix_conjugate).trans σ.symm) w, ← s_preserves_b, integer_matrix_one _ ((three_way_shifted_sum _).S_sigma_preserves_span_e_f p.cm (σ := ((σ.trans matrix_conjugate).trans σ.symm).symm)
        (fun c d e => (RingEquiv.symm_apply_eq _).2 (pl c d e).symm) b), map_zero]
    rw [map_sub, conjugate_rational_is_id, mulVec_sub, R.id _ ((three_way_shifted_sum _).S_sigma_preserves_span_e_f p.cm pl (R.mem _)), sub_eq_zero, ← s_composition, ← s_composition] at this
    exact ((congrArg (S σ) this).trans (s_symm_inverse_left _ _)).symm)
  have val_in_ring_of_int : ad D.L ℂ (q *ᵥ A.le_pow_base_bound u) = q * ad D.L ℂ (A.le_pow_base_bound u) := ext_iff_mulVec.2 fun w => by
    rw [← mulVec_mulVec, ← b_eq_ad_mul_vec, ← b_eq_ad_mul_vec, b_antisymmetric, ← R.mapped_G_satisfies_condition, b_antisymmetric (A.le_pow_base_bound u), mulVec_neg]
  have n0 : IsNilpotent (ad D.L ℂ (A.le_pow_base_bound u)) := (congrArg IsNilpotent (ad_rational_lift u)).mpr (coordinate_cell.map (algebraMap ℚ ℂ).mapMatrix)
  have n1 : IsNilpotent (ad D.L ℂ (q *ᵥ A.le_pow_base_bound u)) := by
    rw [val_in_ring_of_int]
    exact Commute.isNilpotent_mul_left (ext_iff_mulVec.2 fun w => by rw [← mulVec_mulVec, ← mulVec_mulVec]; exact R.mapped_G_satisfies_condition _ w) n0
  have w_of_EE_identity : ad D.L ℝ D.y₀ *ᵥ w = 0 := real_embed_injective (by rw [real_embed_preserves_ad, hw, bilinear_equiv_commute, z, map_zero]; exact funext fun _ => rfl)
  have w_of_WEx_identity : w ⬝ᵥ transpose_relation D.L ℝ *ᵥ w = 0 := ofReal_eq_zero.1 (by
    rw [real_bilinear_form_complex_coeq, hw, sesqilin_bilinear_form, ad_trace_bilinear_form, (isNilpotent_trace_of_isNilpotent ((Commute.refl _).isNilpotent_mul_left n1)).eq_zero, map_zero])
  obtain rfl := transfer_structure_congruence.adjoint_kernel_and_exponential_coordinate_bounds.positive_form_kernel_trivial (mem_connectedComponentIn D.mem) w_of_EE_identity w_of_WEx_identity.ge
  rw [show q *ᵥ A.le_pow_base_bound u = 0 from by_contra fun z => s_nonzero_preservation z (hw.symm.trans (funext fun _ => rfl)), sub_zero] at integer_matrix_one
  refine map_q_matrix_injective ((centralizer_zero p fun i ρ c => ?_).trans lt_a_zero_eq_zero.symm)
  obtain rfl | e := eq_or_ne j i
  · rw [bilinear_equiv_commute, conjugate_rational_is_id, integer_matrix_one _ (e_i_in_minimal_lie_sub c), map_zero]
  · exact construct_H_from_e p e (mem_span_iff_x.2 a) (S_maps_basis_into_U p i ρ c)
theorem bilinear_rank (a2 : matrix_quadratic_form_bounds.F.countable_subfield_galois_property_irreducible_component_dimension_3) (al : p.holds_free_lattice_evaluation) {v} (v0 : v ≠ 0) (scaling_factor_existence : local_solution_data_group_action_analytic_solution (p.A j) v) (h : joint_eigenvector (p.P j) v x) (x0 : x ≠ 0)
    (m0 : v ⬝ᵥ (p.P j).μ σ ≠ 0) : ∃ U, good_submodule_condition D.y₀ (integrality_conditions_main (T p)) U ∧ S σ x ∈ cons_bit U := by
  have e1 := stable_span_eq_self a2 (join_span_pair_is_subspace (x := x))
  have sum_x_coords : S σ x ∈ cons_bit (integrality_conditions_main (span_of_pair x ⊔ span_of_bilinear_pair x)) := e1.ge (mem_sup_left (galois_apply_mem_galois_span σ ⟨0, rfl⟩))
  have unit_is_type_valued : ∀ u ∈ integrality_conditions_main (span_of_pair x ⊔ span_of_bilinear_pair x), ad D.L ℝ D.y₀ *ᵥ int_to_rat_coe u ∈ real_span_lie (integrality_conditions_main (span_of_pair x ⊔ span_of_bilinear_pair x)) := fun u a => by
    rw [← maps_into_submodule, e1, real_embed_preserves_ad]; exact join_span_pair_torus_invariant h _ (y_zero_in_T p) _ a
  refine ⟨_, ⟨⟨⟨mem_connectedComponentIn D.mem, bilinear_closure_submodule (three_way_index_sum_type h v0 x0), unit_is_type_valued⟩, fun U s le u a => ?_⟩, bilinear_closure_submodule (join_span_pair_torus_invariant h), ?_, fun u a coordinate_cell => ?_⟩, sum_x_coords⟩
  · have := linear_map_on_rational_span (B D.L (unit_conjugate D.y₀)) (V := cons_bit U) (fun u a =>
      (congrArg (· ∈ cons_bit U) (real_embed_preserves_ad D.y₀ (int_to_rat_coe u))).mp (maps_into_submodule.2 (le ⟨unit_is_type_valued u a, _, rfl⟩))) sum_x_coords
    rw [h.eigenvalue_equation_for_P_e p.cm, smul_mem_iff _ (mul_ne_zero I_ne_zero (Int.cast_ne_zero.2 m0))] at this
    have xU := linear_map_preserves_set σ.symm _ this
    rw [s_symm_inverse_right] at xU
    exact mem_span_iff_x.1 (poly_set_from_zeta linear_map_preserves_set xU (bilinear_on_spans (fun u a w b => by rw [← rational_ad_mul_compat_complex]; exact mem_span_iff_x.2 (s u a w b)) xU (linear_map_preserves_set matrix_conjugate x xU)) a)
  · rw [← finrank_complex_eq_rational, ← finrank_complex_eq_rational, complex_span_inf, e1, stable_span_eq_self a2 (submodule_T_satisfies_opaque_property p), finrank_join_equals_three_times_meet h v0 x0]
  · obtain ⟨q, R⟩ := exists_root_at_places D.mem (bilinear_form_preserves_component p j)
    obtain ⟨τ, z⟩ := annihilator_is_zero h x0 al scaling_factor_existence
    exact nilpotent_ad_implies_zero R (denominable_element h v0 x0 R z a) (mem_span_iff_x.1 (poly_set_from_zeta linear_map_preserves_set (span_le_subalgebra _ h.1) (span_le_subalgebra _ (ring_hom_matrix_vector_compat h 0)) a)) coordinate_cell
theorem sup_of_sup_le_sup_of_sup {n : ℕ} {Q : nat_le_mul_class n → Prop} : real_span_lie (⨆ U, ⨆ _ : Q U, U) ≤ ⨆ U, ⨆ _ : Q U, real_span_lie U := by
  have : (⨆ U, ⨆ _ : Q U, U) ≤ ((⨆ U, ⨆ _ : Q U, real_span_lie U).restrictScalars ℚ).comap ((Algebra.linearMap ℚ ℝ).compLeft (Fin n)) :=
    iSup₂_le fun U b u c => show int_to_rat_coe u ∈ (⨆ U, ⨆ _ : Q U, real_span_lie U) from mem_iSup_of_mem U (mem_iSup_of_mem b (coe_mem_real_span c))
  exact real_span_le_iff.2 this
theorem A_one_is (a2 : matrix_quadratic_form_bounds.F.countable_subfield_galois_property_irreducible_component_dimension_3) (a) : a ∈ integrality_conditions_main (T p) ↔ ∀ b ∈ integrality_conditions_main (T p), ad D.L ℚ a *ᵥ b = 0 := by
  refine ⟨fun c b d => map_q_matrix_injective ?_, fun h => mem_restrict_iff.2 (T_is_maximal_isotropic fun t c => ?_)⟩
  · rw [rational_ad_mul_compat_complex, lt_a_zero_eq_zero, T_is_isotropic (mem_restrict_iff.1 c) (mem_restrict_iff.1 d)]
  · rw [← stable_span_eq_self a2 (submodule_T_satisfies_opaque_property p)] at c
    rw [b_antisymmetric, neg_eq_zero, ← mem_bot ℂ]
    exact linear_map_on_rational_span (B D.L (A.le_pow_base_bound a)) (fun b d => zero_mem_V (by rw [← rational_ad_mul_compat_complex, h b d, lt_a_zero_eq_zero])) c
theorem at_2 (a2 : matrix_quadratic_form_bounds.F.countable_subfield_galois_property_irreducible_component_dimension_3) (al : p.holds_free_lattice_evaluation) {U₀} (h₀ : ∀ U, good_submodule_condition D.y₀ (integrality_conditions_main (T p)) U → U ≤ U₀) (m : x ∈ W (p.P j)) :
    x ∈ ((cons_bit U₀).comap (B D.L (unit_conjugate D.y₀))).comap (S σ) := by
  obtain ⟨q, R⟩ := exists_root_at_places D.mem (bilinear_form_preserves_component p j)
  refine R.span.trans (span_le.2 fun x a => ?_) m
  rw [SetLike.mem_coe, mem_comap, mem_comap]
  obtain ⟨i, rfl⟩ | ⟨x0, v, v0, scaling_factor_existence, h⟩ := a
  · exact zero_mem_V (T_is_isotropic (y_zero_in_T p) (submodule_T_satisfies_opaque_property p σ _ (basis_element_in_T p j i)))
  rw [h.eigenvalue_equation_for_P_e p.cm]
  by_cases z : v ⬝ᵥ (p.P j).μ σ = 0
  · exact zero_mem_V (by rw [z, Int.cast_zero, mul_zero, zero_smul])
  obtain ⟨U, a, b⟩ := bilinear_rank a2 al v0 scaling_factor_existence h x0 z
  exact smul_mem _ _ (linear_map_on_rational_span .id (fun u c => mem_span_iff_x.2 (h₀ U a c)) b)
theorem tower_one_lower_bound (a2 : matrix_quadratic_form_bounds.F.countable_subfield_galois_property_irreducible_component_dimension_3) : prime_field_extension := fun D ⟨E, p, al⟩ => by
  refine ⟨integrality_conditions_main (T p), ⟨mem_connectedComponentIn D.mem, fun a c b d => ?_, ?_⟩, A_one_is a2, le_trans ?_ sup_of_sup_le_sup_of_sup⟩
  · rw [(A_one_is a2 a).1 c b d]; exact zero_mem _
  · rw [← maps_into_submodule, stable_span_eq_self a2 (submodule_T_satisfies_opaque_property p)]; exact y_zero_in_T p
  rintro _ ⟨w, rfl⟩
  rw [← maps_into_submodule, mulVecLin_apply, real_embed_preserves_ad, ← mem_comap]
  exact all p (fun j σ x m => mem_comap.1 (at_2 a2 al (fun U a => le_iSup₂_of_le U a le_rfl) m)) _
end almost_complex_lattice_automorphic.matrix_degree_bounded.galois_span_eigenvectors
