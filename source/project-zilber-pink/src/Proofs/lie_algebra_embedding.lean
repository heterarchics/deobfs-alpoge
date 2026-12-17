import Proofs.rational_span_characterization
import Proofs.orbit_map_structural_axioms

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace almost_complex_lattice_automorphic.L
open Matrix Module
open Complex Filter Topology
variable {D : data_bundle_almost_complex_lattice_automorphic} {U : nat_le_mul_class D.n} {x y b : vec_2 D.n ℝ}

variable (D y) in
def real_to_complex_lie_embedding : vec_2 D.n ℝ →ₗ[ℝ] vec_2 D.n ℂ where
  toFun := Lie.evaluated_family_in_kernel D.L y
  map_add' a b := funext fun i => by simp [Lie.evaluated_family_in_kernel, Lie.commutator_x, unit_conjugate, mulVec_add]; ring
  map_smul' t a := funext fun i => by simp [Lie.evaluated_family_in_kernel, Lie.commutator_x, unit_conjugate, mulVec_smul]; ring
theorem real_part_recovers_original (b : vec_2 D.n ℝ) (i) : (Lie.evaluated_family_in_kernel D.L y b i).re = b i := by
  simp [Lie.evaluated_family_in_kernel, unit_conjugate]
theorem lie_embedding_injective : Function.Injective (Lie.evaluated_family_in_kernel D.L y) :=
  fun a b e => funext fun i => by rw [← real_part_recovers_original (y := y) a, e, real_part_recovers_original]
theorem matrix_decomposition_complex (u v : vec_2 D.n ℝ) : D.embed_right_real y *ᵥ (unit_conjugate u + I • unit_conjugate v) = unit_conjugate (ad D.L ℝ y *ᵥ u) + I • unit_conjugate (ad D.L ℝ y *ᵥ v) := by
  rw [mulVec_add, mulVec_smul, data_bundle_almost_complex_lattice_automorphic.embed_right_real, ad_complex_lifts_real, ← mat_vec_mul_commutes_real_embedding, ← mat_vec_mul_commutes_real_embedding]
theorem projection_fixes_embedding (h : y ∈ D.X) (a : b ∈ D.pp y) : D.pm y *ᵥ Lie.evaluated_family_in_kernel D.L y b = Lie.evaluated_family_in_kernel D.L y b := by
  rw [data_bundle_almost_complex_lattice_automorphic.pm, smul_mulVec, sub_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, Lie.evaluated_family_in_kernel, Lie.commutator_x, matrix_decomposition_complex, matrix_decomposition_complex, ad_y_squared_neg_one h a,
    mulVec_neg]
  exact funext fun i => Complex.ext (by simp [unit_conjugate]; ring) (by simp [unit_conjugate]; ring)
theorem local_subalgebra_separation (hc : Lie.main_structural_properties) (co : Lie.coefficient_integral_formula) (ch : N.arc_relation_property) (h : y ∈ D.X) {O} (hO : O ∈ 𝓝[D.X] y) (a : b ∈ D.pp y) :
    ∃ x ∈ O, x ∈ D.X ∧ ∀ W, Lie.Sub D.L W → (∀ z ∈ W, ad D.L ℝ y *ᵥ z ∈ W) → (x - y ∈ W ↔ b ∈ W) := by
  obtain ⟨matrix_right_inverse, -, -, -, -, -, matrix_left_inverse⟩ := hc _ D.L y (connectedComponentIn_subset _ _ h)
  have e : D.co y y = (0 : ℝ) • real_to_complex_lie_embedding D y b := by
    rw [data_bundle_almost_complex_lattice_automorphic.co, show D.pm y *ᵥ unit_conjugate y = 0 by rw [data_bundle_almost_complex_lattice_automorphic.pm, smul_mulVec, sub_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec,
      data_bundle_almost_complex_lattice_automorphic.embed_right_real, ad_self_zero, mulVec_zero, smul_zero, sub_zero, smul_zero], mulVec_zero, smul_zero, zero_smul]
  have t : Tendsto (fun t : ℝ => t • real_to_complex_lie_embedding D y b) (𝓝[≠] 0) (𝓝[{ξ | D.pm y *ᵥ ξ = ξ}] D.co y y) :=
    tendsto_nhdsWithin_iff.2 ⟨e ▸ ((continuous_id.smul continuous_const).tendsto 0).mono_left nhdsWithin_le_nhds,
      .of_forall fun t => map_smul (real_to_complex_lie_embedding D y) t b ▸ projection_fixes_embedding h ((D.pp y).smul_mem t a)⟩
  obtain ⟨t, ⟨x, ⟨x1, c0_prime_bound⟩, n0_times_c0_cubed_bound⟩, t0⟩ := ((t.eventually_mem ((((ch D).1 y h).2 y h).2.2.2 _
    (inter_mem hO self_mem_nhdsWithin))).and self_mem_nhdsWithin).exists
  obtain ⟨c, c1, rfl⟩ := matrix_right_inverse.surjOn ((co D y h).1.ge c0_prime_bound)
  obtain rfl := lie_embedding_injective ((((co D y h).2.2 c c1).1.symm.trans n0_times_c0_cubed_bound).trans (map_smul (real_to_complex_lie_embedding D y) t b).symm)
  exact ⟨_, x1, c0_prime_bound, fun W w w' => ((matrix_left_inverse _ c1).2.2 W w w').trans (W.smul_mem_iff t0)⟩
theorem quadratic_form_negativity (h : y ∈ D.X) {w : vec_2 D.n ℝ} (w_is_grade_zero : w ≠ 0) :
    w ⬝ᵥ transpose_relation D.L ℝ *ᵥ (w + (2 : ℝ) • ad D.L ℝ y *ᵥ ad D.L ℝ y *ᵥ w) < 0 := by
  have := (connectedComponentIn_subset _ _ h).2.dotProduct_mulVec_pos w_is_grade_zero
  rwa [star_trivial, neg_mulVec, dotProduct_neg, neg_pos, ← mulVec_mulVec, add_mulVec, one_mulVec, smul_mulVec, pow_two,
    ← mulVec_mulVec] at this
theorem maximizer_dominates (h : D.compatible_tau_lie U y) (a : x ∈ D.X) : D.product_height U x ≤ D.product_height U y := by
  refine Nat.div_le_div_right (LinearMap.finrank_le_finrank_of_injective (f := (ad D.L ℝ y).mulVecLin.restrict
    fun z c => ⟨ad_real_span_closure h.2.2 z c.1, z, rfl⟩) ((injective_iff_map_eq_zero _).2 fun z e => Subtype.ext
      (by_contra fun z0 => ?_)))
  have h1 := quadratic_form_negativity h.1 z0
  have h2 := quadratic_form_negativity a z0
  rw [show ad D.L ℝ y *ᵥ z.1 = 0 from congrArg Subtype.val e, mulVec_zero, smul_zero, add_zero] at h1
  rw [ad_y_squared_neg_one a z.2.2, two_smul, add_neg_cancel_left, mulVec_neg, dotProduct_neg] at h2
  linarith
theorem maximizer_neighborhood_membership (h : D.compatible_tau_lie U y) (a : x ∈ D.shifted_set U y) : D.compatible_tau_lie U x := ⟨a.1, h.2.1, fun z c => by
  rw [← sub_add_cancel x y, ad_additive_adjoint_structure_constants, add_mulVec]
  exact add_mem (sub_implies_lie_sub h.2.1 _ a.2 _ (coe_mem_real_span c)) (h.2.2 z c)⟩
theorem neighborhood_subset_under_tangent_order (hc : Lie.main_structural_properties) (co : Lie.coefficient_integral_formula) {V : nat_le_mul_class D.n} (h : D.compatible_tau_lie U y) (h' : D.compatible_tau_lie V y) (l : real_span_lie U ⊓ D.pp y ≤ real_span_lie V) :
    D.shifted_set U y ⊆ D.shifted_set V y := by
  intro x a
  obtain ⟨b, bound_iterated, k_leq_R_bound⟩ := submodule_finite_support_basis hc co h.1 a.1
  exact ⟨a.1, (k_leq_R_bound _ (sub_implies_lie_sub h'.2.1) (ad_real_span_closure h'.2.2)).2 (l ⟨(k_leq_R_bound _ (sub_implies_lie_sub h.2.1) (ad_real_span_closure h.2.2)).1 a.2, bound_iterated⟩)⟩

theorem main_existence_result_simultaneous_diagonalization_lie (hc : Lie.main_structural_properties) (co : Lie.coefficient_integral_formula) (ch : N.arc_relation_property) : F.galois_gl_finite_fiber := by
  refine fun D U y h => ⟨fun x a => ⟨maximizer_neighborhood_membership h a, (maximizer_dominates h a.1).antisymm (maximizer_dominates (maximizer_neighborhood_membership h a) h.1)⟩, fun V h' s => ?_,
    fun O 𝒳 one_le_I_one one_le_two_pow_nat f k s => ?_⟩
  · have l : real_span_lie U ⊓ D.pp y ≤ real_span_lie V ⊓ D.pp y := fun b a => by
      obtain ⟨x, -, x1, c0_prime_bound⟩ := local_subalgebra_separation hc co ch h.1 univ_mem a.2
      exact ⟨(c0_prime_bound _ (sub_implies_lie_sub h'.2.1) (ad_real_span_closure h'.2.2)).1 (s ⟨x1, (c0_prime_bound _ (sub_implies_lie_sub h.2.1) (ad_real_span_closure h.2.2)).2 a.1⟩).2, a.2⟩
    exact ⟨Nat.div_le_div_right (Submodule.finrank_mono l), fun c => s.antisymm (neighborhood_subset_under_tangent_order hc co h' h
      ((Submodule.eq_of_le_of_finrank_le l (by rw [finrank_meet_eq_double_dim h, finrank_meet_eq_double_dim h']; omega)).ge.trans inf_le_left))⟩
  classical
  choose! V z matrix_right_inverse matrix_left_inverse using k
  have n : ∀ S ∈ 𝒳, y ∈ S → D.compatible_tau_lie (V S) y ∧ S = D.shifted_set (V S) y := fun S a c =>
    have m := (matrix_left_inverse S a).le c
    ⟨maximizer_neighborhood_membership (matrix_right_inverse S a) m, (matrix_left_inverse S a).trans (Set.ext fun x => and_congr_right' (by
      rw [← sub_add_sub_cancel x y, Submodule.add_mem_iff_left _ m.2]))⟩
  have e : ∀ᶠ x in 𝓝 y, ∀ S ∈ 𝒳, x ∈ S → y ∈ S := (eventually_all_finite f).2 fun S a => by
    by_cases c : y ∈ S
    · exact .of_forall fun _ _ => c
    · exact (((real_span_lie (V S)).closed_of_finiteDimensional.preimage (continuous_sub_right (z S))).isOpen_compl.eventually_mem
        fun m => c ((matrix_left_inverse S a).ge ⟨h.1, m⟩)).mono fun x m m' => (m ((matrix_left_inverse S a).le m').2).elim
  obtain ⟨S, a, c⟩ := Finset.mem_image.1 (Subspace.top_mem_of_biUnion_eq_univ (s := (f.toFinset.filter (y ∈ ·)).image
    fun S => (real_span_lie (V S)).comap (real_span_lie U ⊓ D.pp y).subtype) (Set.eq_univ_of_forall fun b => by
      obtain ⟨x, ⟨x0, n0_times_c0_cubed_bound⟩, x1, c0_prime_bound⟩ := local_subalgebra_separation hc co ch h.1 (mem_nhdsWithin_of_mem_nhds (inter_mem (one_le_I_one.mem_nhds one_le_two_pow_nat) e)) b.2.2
      obtain ⟨S, a, c⟩ := s ⟨x0, x1, (c0_prime_bound _ (sub_implies_lie_sub h.2.1) (ad_real_span_closure h.2.2)).2 b.2.1⟩
      obtain ⟨n1, shift_two⟩ := n S a (n0_times_c0_cubed_bound S a c)
      exact Set.mem_iUnion₂.2 ⟨_, Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨f.mem_toFinset.2 a, n0_times_c0_cubed_bound S a c⟩),
        (c0_prime_bound _ (sub_implies_lie_sub n1.2.1) (ad_real_span_closure n1.2.2)).1 (shift_two.le c).2⟩))
  rw [Finset.mem_filter, f.mem_toFinset] at a
  exact ⟨S, a.1, (neighborhood_subset_under_tangent_order hc co h (n S a.1 a.2).1 (Submodule.comap_subtype_eq_top.1 c)).trans (n S a.1 a.2).2.ge⟩

end almost_complex_lattice_automorphic.L
