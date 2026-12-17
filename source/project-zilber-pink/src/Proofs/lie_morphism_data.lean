import Proofs.twisted_lie_algebra_projection
import Proofs.special_element_embedding
import Proofs.orbit_transfer_conclusion
import Proofs.submodule_lattice_bounds
import Proofs.orbit_membership_transcendence
import Proofs.exp_submodule_coordinates
import Proofs.ad_kernel_subalgebra
import Proofs.pairing_compatibility_lie
import Proofs.tau_matrix_decomposition

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.lie_adjugation_intertwining.R
open Matrix Module almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.transfer_structure_congruence almost_complex_lattice_automorphic.E
variable {D D' D'' : data_bundle_almost_complex_lattice_automorphic} {U V : nat_le_mul_class D.n} {U' : nat_le_mul_class D'.n} {x y : vec_2 D.n ℝ} {y' : vec_2 D'.n ℝ} {y'' : vec_2 D''.n ℝ} {α : compatible_embedding_structure D D'} {β : compatible_embedding_structure D' D''}

def is_morphism_data (D D' : data_bundle_almost_complex_lattice_automorphic) (U : nat_le_mul_class D.n) (α : compatible_embedding_structure D D') (y : vec_2 D.n ℝ) (y' : vec_2 D'.n ℝ) : Prop :=
  y' ∈ D'.X ∧ ∀ x ∈ U, (∀ x' ∈ U, α *ᵥ (ad D.L ℚ x *ᵥ x') = ad D'.L ℚ (α *ᵥ x) *ᵥ (α *ᵥ x')) ∧
  ad D'.L ℝ y' *ᵥ int_to_rat_coe (α *ᵥ x) = map_to_real_x α *ᵥ (ad D.L ℝ y *ᵥ int_to_rat_coe x)
theorem forall_image_of_forall {P : vec_2 D'.n ℚ → Prop} (h : ∀ a ∈ U, P (α.mulVecLin a)) : ∀ x ∈ U.map α.mulVecLin, P x := fun _ ⟨a, u, e⟩ => e ▸ h a u
theorem is_morphism_data.mono (h : is_morphism_data D D' U α y y') (l : V ≤ U) : is_morphism_data D D' V α y y' :=
  ⟨h.1, fun a u => ⟨fun b v => (h.2 a (l u)).1 b (l v), (h.2 a (l u)).2⟩⟩
theorem is_morphism_data.exp_action_on_X (h : is_morphism_data D D' U α y y') : ∀ w ∈ real_span_lie U, ad D'.L ℝ y' *ᵥ map_to_real_x α *ᵥ w = map_to_real_x α *ᵥ ad D.L ℝ y *ᵥ w := by
  simp only [mulVec_mulVec]
  exact adjoint_kernel_and_exponential_coordinate_bounds.matrix_agree_on_module fun a u => by rw [← mulVec_mulVec, ← mulVec_mulVec, coe_matrix_vecMul_commute, (h.2 a u).2]
theorem is_morphism_data.comp (h : is_morphism_data D D' U α y y') (h' : is_morphism_data D' D'' U' β y' y'') (l : ∀ a ∈ U, α *ᵥ a ∈ U') : is_morphism_data D D'' U (β * α) y y'' :=
  ⟨h'.1, fun a u => by
    simp only [rat_det_mul, ← mulVec_mulVec]
    exact ⟨fun b v => by rw [(h.2 a u).1 b v, (h'.2 _ (l a u)).1 _ (l b v)], by rw [(h'.2 _ (l a u)).2, (h.2 a u).2]⟩⟩
theorem is_morphism_data.symm (h : is_morphism_data D D' U α y y') (o : D.compatible_tau_lie U y) (i : ∀ a ∈ U, α *ᵥ a = 0 → a = 0) :
    ∃ β : compatible_embedding_structure D' D, (∀ a ∈ U, β *ᵥ α *ᵥ a = a) ∧ is_morphism_data D' D (U.map α.mulVecLin) β y' y := by
  obtain ⟨f, e⟩ := (α.mulVecLin.comp U.subtype).exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 fun a u =>
    Subtype.ext (i a a.2 u))
  have k : ∀ a ∈ U, LinearMap.toMatrix' (U.subtype.comp f) *ᵥ α *ᵥ a = a := fun a u =>
    (LinearMap.toMatrix'_mulVec _ _).trans (congrArg Subtype.val (LinearMap.congr_fun e ⟨a, u⟩))
  refine ⟨_, k, o.1, forall_image_of_forall fun a u => ⟨forall_image_of_forall fun b v => ?_, ?_⟩⟩
  · rw [mulVecLin_apply, mulVecLin_apply, ← (h.2 a u).1 b v, k a u, k b v, k _ (o.2.1 a u b v)]
  · rw [mulVecLin_apply, k a u, (h.2 a u).2, mulVec_mulVec (_ *ᵥ _), adjoint_kernel_and_exponential_coordinate_bounds.matrix_agree_on_module (B := 1) (fun b v => by
      rw [← mulVec_mulVec, coe_matrix_vecMul_commute, coe_matrix_vecMul_commute, k b v, one_mulVec]) _ (o.2.2 a u), one_mulVec]
theorem is_morphism_data.exists_intermediate_set (h : is_morphism_data D D' U α y y') (t : D.stewart_theorem_identity U y) : D'.stewart_theorem_identity (U.map α.mulVecLin) y' := by
  refine ⟨⟨h.1, forall_image_of_forall fun a u => forall_image_of_forall fun b v => ⟨_, t.1.2.1 a u b v, (h.2 a u).1 b v⟩,
    forall_image_of_forall fun a u => (span_map_eq_map_span α).ge ⟨_, t.1.2.2 a u, (h.2 a u).2.symm⟩⟩, fun W s l =>
    Submodule.map_le_iff_le_comap.2 ((t.2 (U ⊓ W.comap α.mulVecLin) (fun a u b v => ⟨t.1.2.1 a u.1 b v.1,
      show α *ᵥ _ ∈ W from (h.2 a u.1).1 b v.1 ▸ s _ u.2 _ v.2⟩) fun w m => real_span_inf.ge ⟨m.1, span_rational_comap_iff.2 (l ⟨(span_map_eq_map_span α).ge
        ⟨w, m.1, rfl⟩, -(map_to_real_x α *ᵥ ad D.L ℝ y *ᵥ w), ?_⟩)⟩).trans inf_le_right)⟩
  rw [map_neg, mulVecLin_apply, h.exp_action_on_X _ (bounded_lattice_approximation.ad_mulVec_mem_extension t.1 m.1), ad_y_squared_neg_one t.1.1 m.2, mulVec_neg, neg_neg]
theorem hom_implies_morphism_data (h : D.Hom D' α) (u : y ∈ D.X) : is_morphism_data D D' U α y (map_to_real_x α *ᵥ y) :=
  have k : ∀ a b, α *ᵥ ad D.L ℚ a *ᵥ b = ad D'.L ℚ (α *ᵥ a) *ᵥ α *ᵥ b := fun a b => by rw [mulVec_mulVec, h.1, mulVec_mulVec]
  ⟨h.2 y u, fun a _ => ⟨fun b _ => k a b, subspace_data_structure.matrix_eq_of_map_linear_eq fun φ => by rw [ad_map_linear_eq, qlinear_map_matrix_vecMul_commute, qlinear_map_matrix_vecMul_commute, ad_map_linear_eq, k]⟩⟩
theorem identity_morphism_data (u : x ∈ D.shifted_set (D.exists_commute U) y) : is_morphism_data D D U 1 y x := ⟨u.1, fun a v => by
  simp only [one_mulVec, coe_matrix_one, implies_true, true_and]
  rw [← sub_eq_zero, ← sub_mulVec, ← ad_subtractive_simultaneous_diagonalization_lie, ad_antisymmetric_simultaneous_diagonalization_lie, mem_span_iff_ad_zero.1 u.2 _ (coe_mem_real_span v), neg_zero]⟩
theorem morphism_data_transfer_bracket (l_fixes_vector_c : uniform_scaling_bound) (le_H_plus_one_times_pi : F.gram_matrix_determinant) (m0 : galois_analytic_division_framework) (k : K) (matrix_entry_bound_conjTranspose : pair_zmod_function_space) (direct_sum_submodule_correspondence_instance : direct_sum_submodule_correspondence) (pc : expressible_by_small_circuit) {C : D.galois_descent_data_approximation_admissibility} {C' : D'.galois_descent_data_approximation_admissibility} {σ u v}
    (r : respects_quadratic_scaling D D' U α y y') (m : C.is_Galois_equivariant_pair σ y y u) (m' : C'.is_Galois_equivariant_pair σ y' y' v) : matrix_congruence_compatibility u v U α α := by
  obtain ⟨E, e, P, h, i, co⟩ := pc D D' C C'
  obtain ⟨G, g⟩ := (direct_sum_submodule_correspondence_instance D D' E e h).1 U α
  have mp := (i σ _ _ fun N => reindex_family_via_equiv_structure_transfer_via_reindexing e (u N) (v N)).2 ⟨y, y, u, y', y', v, m, m', rfl, rfl, fun _ _ => congruent_mod_N_refl⟩
  have c := p_adic_density_averaging.stability_under_galois l_fixes_vector_c le_H_plus_one_times_pi m0 k matrix_entry_bound_conjTranspose co mp ((((direct_sum_submodule_correspondence_instance D D' E e h).2.2 U α G g).2.2 y y').2 r)
  rw [equiv_iff_span_map (P.wf _ _ _ _ mp).2.2.2.1, matroid_structure_entropy_decomposition_determinant_4.pair_limit_commutes] at c
  refine (equiv_on_submodule_iff (C.wf _ _ _ _ m).2.2.2.1 (C'.wf _ _ _ _ m').2.2.2.1).2 fun z a => And.right ((matroid_structure_entropy_decomposition_determinant_4.orbit_membership_characterization_equivalence_block_matrix_properties g).1 ?_)
  rw [← matroid_structure_entropy_decomposition_determinant_4.block_matrix_mul_vec_equivalence_block_matrix_properties]
  exact c _ ((matroid_structure_entropy_decomposition_determinant_4.orbit_membership_characterization_equivalence_block_matrix_properties g).2 ⟨a, rfl⟩)

variable (D U y) in
def diophantine_approximation_data_diophantine_homogeneous_fraction_bounds : Prop := ∃ (g : ℕ) (ρ : vec_2 D.n ℚ →ₗ[ℚ] matrix_quadratic_form_bounds.matrix_over g ℚ) (τ : matrix_quadratic_form_bounds.triplet_structure g), τ ∈ matrix_quadratic_form_bounds.symm_implies g ∧ Set.InjOn ρ U ∧
  (∀ x ∈ U, matrix_quadratic_form_bounds.anti_commutes_with_J (ρ x) ∧ ∀ x' ∈ U, ρ (ad D.L ℚ x *ᵥ x') = ρ x * ρ x' - ρ x' * ρ x) ∧ ∃ r : vec_2 D.n ℝ →ₗ[ℝ] matrix_quadratic_form_bounds.matrix_over g ℝ,
    (∀ x, r (int_to_rat_coe x) = matrix_quadratic_form_bounds.toR (ρ x)) ∧ ∀ x ∈ real_span_lie U, matrix_quadratic_form_bounds.cast_to_complex τ * r x - r x * matrix_quadratic_form_bounds.cast_to_complex τ = (2 : ℝ) • r (ad D.L ℝ y *ᵥ x)
theorem char_of : valuation_det_bounds D U y ↔ D.stewart_theorem_identity U y ∧ U ≤ D.minimal_sub_object y ∧ ∀ V ≤ U, V ≠ ⊥ → D.stewart_theorem_identity V y → ¬ diophantine_approximation_data_diophantine_homogeneous_fraction_bounds D V y :=
  and_congr_right' (and_congr_right' (forall₃_congr fun _ _ _ => ⟨fun h t ⟨g, ρ, τ, r⟩ => h g ρ τ ⟨t, r⟩,
    fun h g ρ τ r => h r.1 ⟨g, ρ, τ, r.2⟩⟩))
theorem is_morphism_data.signed_sup_helper (h : is_morphism_data D D' U α y y') (i : ∀ a ∈ U, α *ᵥ a = 0 → a = 0) (l : ∀ a ∈ U, α *ᵥ a ∈ U') (s : diophantine_approximation_data_diophantine_homogeneous_fraction_bounds D' U' y') : diophantine_approximation_data_diophantine_homogeneous_fraction_bounds D U y := by
  obtain ⟨g, ρ, τ, s1, s2, cancellation_mod_three, r, existence_bound_nat_param, iterated_ack_right_bound⟩ := s
  exact ⟨g, ρ.comp α.mulVecLin, τ, s1, fun a u b v e => sub_eq_zero.1 (i _ (sub_mem u v) ((mulVec_sub _ _ _).trans
    (sub_eq_zero.2 (s2 (l a u) (l b v) e)))), fun a u => ⟨(cancellation_mod_three _ (l a u)).1, fun b v => (congrArg ρ ((h.2 a u).1 b v)).trans
      ((cancellation_mod_three _ (l a u)).2 _ (l b v))⟩, r.comp (map_to_real_x α).mulVecLin, fun a => (congrArg r (coe_matrix_vecMul_commute α a)).trans (existence_bound_nat_param _), fun w u =>
        (iterated_ack_right_bound _ (span_rational_comap_iff.1 (real_span_mono.2 l u))).trans (congrArg (fun z => (2 : ℝ) • r z) (h.exp_action_on_X w u))⟩
theorem top_morphism_data_lie_rep (on : automorphic_forms_lie_algebra.local_trivialization_exists) {g m : ℕ} {J : vec_2 D.n ℝ} (c : automorphic_forms_lie_algebra.group_action_separation_structure D.L J g m) (h : y ∈ affine_set D.L J) : diophantine_approximation_data_diophantine_homogeneous_fraction_bounds D ⊤ y := by
  obtain ⟨c⟩ := Top.U.orbit_nonempty_transfer matrix_quadratic_form_bounds.period_domain_axiom_holds_matrix_quadratic_form_bounds on c h
  let φ : matrix_quadratic_form_bounds.matrix_over g ℚ →+* matrix_quadratic_form_bounds.matrix_over g ℝ := (Rat.castHom ℝ).mapMatrix
  refine ⟨g, Fintype.linearCombination ℚ c.ρ, c.τ₀, c.mem, ((injective_iff_map_eq_zero _).2 fun a u =>
    funext (Fintype.linearIndependent_iff.1 c.ind a u)).injOn,
    fun a _ => ⟨?_, fun b _ => ad_commutator_expansion _ c.lie a b⟩, Fintype.linearCombination ℝ fun k => φ (c.ρ k), fun a => ?_, fun w _ => ?_⟩
  · simp only [matrix_quadratic_form_bounds.anti_commutes_with_J, Fintype.linearCombination_apply, transpose_sum, transpose_smul, Finset.sum_mul, Finset.mul_sum,
      smul_mul_assoc, mul_smul_comm, ← Finset.sum_add_distrib, ← smul_add, c.h_symplectic_condition, smul_zero, Finset.sum_const_zero]
  · ext; simp [Fintype.linearCombination_apply, φ, matrix_quadratic_form_bounds.toR, int_to_rat_coe, Matrix.sum_apply]
  · have := ad_commutator_expansion (L := D.L) (fun k => φ (c.ρ k)) (fun i j => by
      rw [← map_mul, ← map_mul, ← map_sub, c.lie]
      ext; simp [φ, Matrix.sum_apply]) y w
    rw [← (((matrix_quadratic_form_bounds.period_domain_axiom_holds_matrix_quadratic_form_bounds g).1 _ c.mem).2.2.2.2 _).1 c.cast_to_complex, Fintype.linearCombination_apply, Fintype.linearCombination_apply, this,
      add_mul, mul_add, smul_mul_assoc, mul_smul_comm, (Commute.sum_left _ _ _ fun k _ => (Commute.sum_right _ _ _ fun i _ =>
        (Commute.map ((c.exists_commute k).1 i) φ).smul_right _).smul_left _ : Commute (∑ k, c.t k • (c.z k).map Rat.cast) _).eq,
      add_sub_add_right_eq_sub, smul_sub]
    rfl
theorem is_morphism_data.energy_minus_max_def (h : is_morphism_data D D' U α y y') (e : valuation_det_bounds D U y) (i : ∀ a ∈ U, α *ᵥ a = 0 → a = 0) (l : U.map α.mulVecLin ≤ D'.minimal_sub_object y') :
    valuation_det_bounds D' (U.map α.mulVecLin) y' := by
  obtain ⟨β, bound_iterated, k_leq_R_bound⟩ := h.symm e.1.1 i
  refine char_of.2 ⟨h.exists_intermediate_set e.1, l, fun V u v t s => ?_⟩
  have k : ∀ w ∈ V, β *ᵥ w ∈ U ∧ α *ᵥ β *ᵥ w = w := fun w m => (u m).elim fun a p => by
    rw [← p.2, mulVecLin_apply, bound_iterated a p.1]; exact ⟨p.1, rfl⟩
  have l' : V.map β.mulVecLin ≤ U := Submodule.map_le_iff_le_comap.2 fun w m => (k w m).1
  exact (char_of.1 e).2.2 _ l' (fun z => v (eq_bot_iff.2 fun w m => (k w m).2.symm.trans ((congrArg _ (z.le ⟨w, m, rfl⟩)).trans
    (mulVec_zero _)))) ((k_leq_R_bound.mono u).exists_intermediate_set t) ((h.mono l').signed_sup_helper (fun a m => i a (l' m))
      (forall_image_of_forall fun w m => (k w m).2.symm ▸ m) s)
theorem point_stabilizer_le_submodule (h : D.good_sequence_properties V y) : D.minimal_sub_object y ≤ V := sInf_le h.2
theorem hom_map_mul_vec_le (h : D.Hom D' α) (u : y ∈ D.X) : (D.minimal_sub_object y).map α.mulVecLin ≤ D'.minimal_sub_object (map_to_real_x α *ᵥ y) :=
  have a := projection_satisfies_relation (h.2 y u)
  Submodule.map_le_iff_le_comap.2 (point_stabilizer_le_submodule ⟨u, fun b v c w => show α *ᵥ _ ∈ D'.minimal_sub_object _ from
    ((hom_implies_morphism_data (U := ⊤) h u).2 b trivial).1 c trivial ▸ a.2.1 _ v _ w, span_rational_comap_iff.2 a.2.2⟩)
theorem mem_annihilator_iff_mul_vec {a : vec_2 D.n ℚ} : a ∈ commutator_set D U V ↔ ∀ b ∈ U, ad D.L ℚ a *ᵥ b ∈ V := by
  simp only [commutator_set, Submodule.mem_iInf, Submodule.mem_comap, mulVecLin_apply, ad_antisymmetric_simultaneous_diagonalization_lie a, neg_mem_iff]
theorem mem_V_implies_mem_annihilator_pair (h : D.compatible_tau_lie V y) : D.good_sequence_properties (commutator_set D V V) y :=
  ⟨h.1, fun a u b v => mem_annihilator_iff_mul_vec.2 fun c w => by
    rw [← sub_eq_of_eq_add (twisted_discriminant a b c)]
    exact sub_mem (mem_annihilator_iff_mul_vec.1 u _ (mem_annihilator_iff_mul_vec.1 v c w)) (mem_annihilator_iff_mul_vec.1 v _ (mem_annihilator_iff_mul_vec.1 u c w)),
    toR_mem_span_toR.2 fun φ => mem_annihilator_iff_mul_vec.2 ((predicate_iff.1 h).2.2 φ)⟩
theorem annihilator_pair_le_join (h : D.compatible_tau_lie V y) : commutator_set D V V ≤ V ⊔ D.exists_commute V := fun a u => by
  obtain ⟨v, v1, v2⟩ := orthogonal_complement_projection V (fun _ => bounded_lattice_approximation.lie_module_property h) a
  refine Submodule.mem_sup.2 ⟨v, v1, a - v, mem_iff_ad_zero.2 fun b w => bounded_lattice_approximation.lie_module_property h ?_ fun c m => ?_, add_sub_cancel _ _⟩
  · rw [mulVec_sub, ad_antisymmetric_simultaneous_diagonalization_lie]
    exact sub_mem (neg_mem (mem_annihilator_iff_mul_vec.1 u b w)) (h.2.1 b w v v1)
  · rw [ad_skew_orthogonality, v2 _ (h.2.1 b w c m), neg_zero]
abbrev decision_tree_structure (D : data_bundle_almost_complex_lattice_automorphic) (y : vec_2 D.n ℝ) : nat_le_mul_class D.n → Prop := Minimal fun V => D.stewart_theorem_identity V y ∧ V ≠ ⊥
theorem split (le_H_plus_one_times_pi : F.gram_matrix_determinant) (galois_gl_finite_fiber_3 : F.galois_gl_finite_fiber) (field_descent_valuation_3 : F.field_descent_valuation) (t : D.stewart_theorem_identity U y) (l : U ≤ D.minimal_sub_object y) (d : U ≠ ⊥) :
    ∃ V V', decision_tree_structure D y V ∧ D.stewart_theorem_identity V' y ∧ V' ≤ D.exists_commute V ∧ U = V ⊔ V' ∧ V' < U := by
  obtain ⟨V, v, m⟩ := exists_minimal_le_of_wellFoundedLT (fun V => D.stewart_theorem_identity V y ∧ V ≠ ⊥) U ⟨t, d⟩
  have o := m.1.1.1
  have o' := inter_simultaneous_diagonalization_lie t.1 (le_H_plus_one_times_pi D V y o).2.2.2.1
  obtain ⟨V', a1, a2, a3⟩ := (field_descent_valuation_3 D _ y).1 o'
  have a_le_t_minus_invR_times_J_with_Q : U ≤ V ⊔ U ⊓ D.exists_commute V := fun a u => by
    obtain ⟨b, bound_iterated, c, c1, rfl⟩ := Submodule.mem_sup.1 (annihilator_pair_le_join o (point_stabilizer_le_submodule (mem_V_implies_mem_annihilator_pair o) (l u)))
    exact Submodule.add_mem_sup bound_iterated ⟨(U.add_mem_iff_right (v bound_iterated)).1 u, c1⟩
  have ackermann_bound_by_A : real_span_lie (U ⊓ D.exists_commute V) ⊓ D.pp y ≤ real_span_lie V' := (Submodule.eq_of_le_of_finrank_le (inf_le_inf_right _ (real_span_mono.2 a1)) (by
    rw [finrank_meet_eq_double_dim o', finrank_meet_eq_double_dim a2.1]
    exact Nat.mul_le_mul_left 2 ((galois_gl_finite_fiber_3 D _ y o').2.1 V' a2.1 a3.ge).1)).ge.trans inf_le_left
  refine ⟨V, V', m, a2, a1.trans inf_le_right, le_antisymm (t.2 _ (fun a u b w => ?_) fun w u => ?_) (sup_le v (a1.trans inf_le_left)),
    (a1.trans inf_le_left).lt_of_ne fun e => m.1.2 (eq_bot_iff.2 (((field_descent_valuation_3 D V y).2 m.1.1).2.1.ge.trans (Submodule.span_le.2 ?_)))⟩
  · obtain ⟨a, p, a', p', rfl⟩ := Submodule.mem_sup.1 u
    obtain ⟨b, q, b', q', rfl⟩ := Submodule.mem_sup.1 w
    rw [ad_additive_adjoint_structure_constants, add_mulVec, mulVec_add, mulVec_add, mem_iff_ad_zero.1 (a1 q').2 a p, ad_antisymmetric_simultaneous_diagonalization_lie a' b, mem_iff_ad_zero.1 (a1 p').2 b q, add_zero, neg_zero,
      zero_add]
    exact Submodule.add_mem_sup (o.2.1 a p b q) (a2.1.2.1 a' p' b' q')
  · obtain ⟨b, bound_iterated, c, c1, rfl⟩ := Submodule.mem_sup.1 (real_span_sup.le (real_span_mono.2 a_le_t_minus_invR_times_J_with_Q u.1))
    rw [real_span_sup, ← neg_mem_iff, ← ad_y_squared_neg_one o.1 u.2, mulVec_add, mulVec_add]
    exact Submodule.add_mem_sup (bounded_lattice_approximation.ad_mulVec_mem_extension o (bounded_lattice_approximation.ad_mulVec_mem_extension o bound_iterated)) (ackermann_bound_by_A ⟨bounded_lattice_approximation.ad_mulVec_mem_extension o' (bounded_lattice_approximation.ad_mulVec_mem_extension o' c1), _, rfl⟩)
  · rintro _ ⟨a, p, b, q, rfl⟩
    exact mem_iff_ad_zero.1 (a1 (e.ge (v q))).2 a p
theorem mem_downward_closed (e : valuation_det_bounds D U y) (t : D.stewart_theorem_identity V y) (l : V ≤ U) : valuation_det_bounds D V y := ⟨t, l.trans e.2.1, fun W u => e.2.2 W (u.trans l)⟩

end almost_complex_lattice_automorphic.lie_adjugation_intertwining.R
