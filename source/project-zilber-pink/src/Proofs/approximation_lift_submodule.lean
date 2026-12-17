import Proofs.bounded_power_submodule

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace almost_complex_lattice_automorphic.lie_adjugation_intertwining.etale_subring_valuation
open Matrix Filter Topology almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.E.p_adic_complete_regular almost_complex_lattice_automorphic.Z.OpSubgroupStructure
open almost_complex_lattice_automorphic.E (submodule_extension_structure approx_pair_polynomial_approximation_bounds_2 theta_linear_map)
open almost_complex_lattice_automorphic.frobenius_lift_framework (map_int_to_rat is_clearable_by_scaling)
open almost_complex_lattice_automorphic.H (map_submodule_by_linear)
open almost_complex_lattice_automorphic.W (irreducibility_and_nonzero)
variable {n l M N : ℕ} {D : data_bundle_almost_complex_lattice_automorphic} {α β : sq_matrix D.n ℚ}

theorem zero_from_trace_condition {H H' a : sq_matrix n ℝ} (p : H.PosDef) (i : H * H' = 1) (e : (a * (H' * aᵀ * H)).trace = 0) : a = 0 := by
  obtain ⟨B, rfl⟩ : ∃ B : sq_matrix n ℝ, H = Bᵀ * B := by
    open scoped MatrixOrder in exact CStarAlgebra.nonneg_iff_eq_star_mul_self.1 p.posSemidef.nonneg
  have i_two_ge_one : B * H' * Bᵀ = 1 := mul_eq_one_comm.1 (by rwa [← mul_assoc])
  have inv_gamma_mul_eq_one : H' * Bᵀ * B = 1 := by rw [mul_assoc]; exact mul_eq_one_comm.1 i
  have s : H'ᵀ = H' := left_inv_eq_right_inv (a := Bᵀ * B) (by
    rw [← transpose_one, ← i, transpose_mul, transpose_mul, transpose_transpose]) i
  have : B * a * (H' * Bᵀ) = 0 := trace_mul_conjTranspose_self_eq_zero_iff.1 (by
    rw [conjTranspose_eq_transpose_of_trivial, transpose_mul, transpose_mul, transpose_mul, transpose_transpose, s, mul_assoc,
      ← mul_assoc (H' * Bᵀ), ← mul_assoc (H' * Bᵀ), inv_gamma_mul_eq_one, one_mul, mul_assoc, trace_mul_comm, ← e]
    simp only [mul_assoc])
  rw [← one_mul a, ← mul_one a, ← inv_gamma_mul_eq_one, mul_assoc _ B, ← mul_assoc a, ← mul_assoc B, ← mul_assoc B, this, zero_mul, mul_zero]
theorem zero_from_trace_on_submonoid_span (S : Submonoid (sq_matrix D.n ℚ)) (i : ∀ α ∈ S, D.matroid_isomorphism D α) (s : ∀ x, ad D.L ℚ x ∈ Submodule.span ℚ (S : Set (sq_matrix D.n ℚ)))
    (m : α ∈ Submodule.span ℚ (S : Set (sq_matrix D.n ℚ))) (e : ∀ β ∈ S, (α * β).trace = 0) : α = 0 := by
  obtain ⟨A, hA⟩ : ∃ A : Subalgebra ℚ (sq_matrix D.n ℚ), ∀ a, a ∈ A ↔ a ∈ Submodule.span ℚ (S : Set (sq_matrix D.n ℚ)) :=
    ⟨Algebra.adjoin ℚ S, fun a => by rw [← Subalgebra.mem_toSubmodule, Algebra.adjoin_eq_span, Submonoid.closure_eq]⟩
  have k := nonsing_inv_mul _ (M_nonsingular (R := ℚ) D.mem).isUnit
  have m' : (transpose_relation D.L ℚ)⁻¹ * αᵀ * transpose_relation D.L ℚ ∈ A := by
    clear e
    induction m using Submodule.span_induction with
    | zero => simpa using zero_mem A
    | add a b _ _ p q => simpa only [transpose_add, mul_add, add_mul] using add_mem p q
    | smul c a _ p => simpa only [transpose_smul, mul_smul_comm, smul_mul_assoc] using A.smul_mem p c
    | mem a p =>
      have u : (transpose_relation D.L ℚ)⁻¹ * aᵀ * transpose_relation D.L ℚ * a = 1 := by rw [mul_assoc _ aᵀ, mul_assoc, transpose_conjugates_form (i a p), k]
      obtain ⟨b, hb⟩ := LinearMap.injective_iff_surjective.1 (show Function.Injective (LinearMap.mulLeft ℚ
        (⟨a, (hA a).2 (Submodule.subset_span p)⟩ : A)) from fun x y z => Subtype.ext
          (((isUnit_iff_isUnit_det a).2 (det_unit_of (i a p))).mul_left_cancel (congrArg Subtype.val z))) 1
      rw [left_inv_eq_right_inv u (congrArg Subtype.val hb)]
      exact b.2
  obtain ⟨A', a1, a2⟩ : ∃ A' : Subalgebra ℝ (sq_matrix D.n ℝ), (∀ a ∈ A, le_pow_base_bound ℝ a ∈ A') ∧ ∀ b ∈ A', (le_pow_base_bound ℝ α * b).trace = 0 := by
    refine ⟨Algebra.adjoin ℝ (A.toSubmonoid.map (le_pow_base_bound ℝ)), fun a p => Algebra.subset_adjoin ⟨a, p, rfl⟩, fun b p => ?_⟩
    rw [← Subalgebra.mem_toSubmodule, Algebra.adjoin_eq_span, Submonoid.closure_eq] at p
    refine (Submodule.span_le (p := LinearMap.ker (traceLinearMap _ ℝ ℝ ∘ₗ LinearMap.mulLeft ℝ (le_pow_base_bound ℝ α)))).2 ?_ p
    rintro _ ⟨a, q, rfl⟩
    have : (α * a).trace = 0 := (Submodule.span_le (p := LinearMap.ker (traceLinearMap _ ℚ ℚ ∘ₗ LinearMap.mulLeft ℚ α))).2
      e ((hA a).1 q)
    exact (congrArg Matrix.trace (map_mul (le_pow_base_bound ℝ) α a)).symm.trans ((map_sum (Rat.castHom ℝ) _ _).symm.trans
      ((congrArg _ this).trans (map_zero _)))
  have t : left_mult_conjugation D.L D.y₀ ∈ A' := add_mem (one_mem _) (A'.smul_mem (pow_mem (show ad D.L ℝ D.y₀ ∈ A' by
    rw [ad_eq_linear_map]
    exact (real_span_le_iff (U := ⊤) (W := A'.toSubmodule.comap (ad_linear_map_simultaneous_diagonalization_lie D.L ℝ))).2 (fun x _ => show ad_linear_map_simultaneous_diagonalization_lie D.L ℝ (int_to_rat_coe x) ∈ A' by
      rw [← ad_eq_linear_map, ad_real_commutes_with_coe]; exact a1 _ ((hA _).2 (s x))) mem_real_span_top) 2) 2)
  have e1 := a2 _ (mul_mem (mul_mem t (a1 _ m')) t)
  have matrix_right_inverse := congrArg (le_pow_base_bound ℝ) (mul_eq_one_comm.1 k)
  rw [map_mul, map_mul, ring_hom_map_identity_matrix] at e1
  rw [map_mul, map_one, ring_hom_map_identity_matrix] at matrix_right_inverse
  refine Matrix.map_injective (f := Rat.castHom ℝ) Rat.cast_injective ((zero_from_trace_condition (H := -(transpose_relation D.L ℝ * left_mult_conjugation D.L D.y₀))
    (H' := -(left_mult_conjugation D.L D.y₀ * le_pow_base_bound ℝ (transpose_relation D.L ℚ)⁻¹)) (a := le_pow_base_bound ℝ α) D.mem.2 (by
      rw [neg_mul_neg, mul_assoc, ← mul_assoc (left_mult_conjugation D.L D.y₀), left_mult_involution D.mem.1, one_mul, matrix_right_inverse]) ?_).trans (map_zero (le_pow_base_bound ℝ)).symm)
  rw [neg_mul, neg_mul_neg, ← e1]
  simp only [mul_assoc]
  rfl

variable [Fact l.Prime]
theorem member_implies_condition (h : α ∈ submodule_extension_structure D l M) : D.matroid_isomorphism D α := equiv_bounded_iff h.2.1.choose_spec.2.1.isUnit h.1.1 h.1.2
theorem product_closed_in (h : α ∈ submodule_extension_structure D l M) (h' : β ∈ submodule_extension_structure D l M) : α * β ∈ submodule_extension_structure D l M := by
  obtain ⟨γ, m, e⟩ := (pair_well_formed l D M).mul_mem ⟨α, h, rfl⟩ ⟨β, h', rfl⟩
  rwa [show α * β = γ from Matrix.map_injective (f := Rat.castHom ℚ_[l]) Rat.cast_injective ((map_mul (le_pow_base_bound ℚ_[l]) α β).trans e)]
theorem member_implies_zariski_closure_group_action (h : α ∈ submodule_extension_structure D l M) : monotone_predicate_le (representable_by_polynomial l) α := let ⟨_, _, _, _, a, _⟩ := (isunit_equiv_mod_p (Fact.out : l.Prime).pos).1 h; a
theorem inverse_closed_in (h : α ∈ submodule_extension_structure D l M) : α⁻¹ ∈ submodule_extension_structure D l M := by
  obtain ⟨-, α', B, i, a, a', b, e⟩ := (isunit_equiv_mod_p (Fact.out : l.Prime).pos).1 h
  obtain rfl := inv_eq_right_inv i
  refine (isunit_equiv_mod_p (Fact.out : l.Prime).pos).2 ⟨(inv_unit_closed (member_implies_condition h)).2.2, α, -(B * α⁻¹), mul_eq_one_comm.1 i, a', a,
    fun p q => neg_mem (b.mul a' p q), ?_⟩
  generalize α⁻¹ = α' at i
  rw [e, add_mul, one_mul, smul_mul_assoc] at i
  rw [smul_neg, ← i, add_neg_cancel_right]
theorem scalar_multiple_existence_zariski_closure_group_action {A : sq_matrix n ℚ} (h : monotone_predicate_le (representable_by_polynomial l) A) {c : ℚ} (m : c ∈ representable_by_polynomial l) (d : ‖(c : ℚ_[l])‖ * ‖le_pow_base_bound ℚ_[l] A‖ ≤ 1) : ∃ B, map_int_to_rat B = c • A := by
  choose B hB using fun i j => l_integral_norm_one_is_integer (mul_mem m (h i j)) (by
    rw [Rat.cast_mul, norm_mul]
    exact (mul_le_mul_of_nonneg_left ((nat_le_pow_T (norm_nonneg _)).1 le_rfl i j) (norm_nonneg _)).trans d)
  exact ⟨of B, Matrix.ext fun i j => (hB i j).symm⟩
theorem approximation_lift_zariski_closure_group_action (c : M.Coprime l) (h : α ∈ submodule_extension_structure D l M) {j : ℕ} (d : ‖le_pow_base_bound ℚ_[l] α - 1‖ ≤ ‖(l : ℚ_[l])‖ ^ j) :
    ∃ γ ∈ D.tag_of (M * l ^ j), int_vec_to_rat γ = α := by
  obtain ⟨-, -, B, -, -, -, b, e⟩ := (isunit_equiv_mod_p (Fact.out : l.Prime).pos).1 h
  have q0 : (l : ℚ) ^ j ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero)
  rw [e, map_add, map_one, add_sub_cancel_left, Nat.cast_smul_eq_nsmul, map_nsmul, ← Nat.cast_smul_eq_nsmul ℚ_[l], norm_smul,
    Padic.norm_natCast_eq_one_iff.2 c.symm, one_mul] at d
  obtain ⟨S, hS⟩ := scalar_multiple_existence_zariski_closure_group_action b (c := ((l : ℚ) ^ j)⁻¹) ⟨j, 1, by rw [mul_inv_cancel₀ q0, Int.cast_one]⟩ (by
    rw [Rat.cast_inv, Rat.cast_pow, Rat.cast_natCast, norm_inv, norm_pow]; exact (inv_mul_le_one₀ (pow_pos height_zero_real j)).2 d)
  exact lift_to_set_member (member_implies_condition h) ⟨S, hS⟩ (by
    rw [← Nat.cast_smul_eq_nsmul ℚ, Nat.cast_mul, Nat.cast_pow, mul_smul, smul_inv_smul₀ q0]; exact e)
theorem bounded_set_is {A : Set (sq_matrix D.n ℚ)} {R : ℝ} (h : ∀ α ∈ A, α ∈ submodule_extension_structure D l M ∧ ‖le_pow_base_bound ℚ_[l] α‖ ≤ R) : specialized_witness_weighted_valuation_3 (l := l) A := by
  obtain ⟨j, a, b⟩ := ((reversed_projection (l := l) R one_pos).and (reversed_projection (l := l) (‖le_pow_base_bound ℚ_[l] (transpose_relation D.L ℚ)⁻¹‖ * R * ‖le_pow_base_bound ℚ_[l] (transpose_relation D.L ℚ)‖)
    one_pos)).exists
  refine ⟨j, fun α m => ?_⟩
  obtain ⟨u, r⟩ := h α m
  have k : ∀ {A : sq_matrix D.n ℚ} {R : ℝ}, monotone_predicate_le (representable_by_polynomial l) A → ‖le_pow_base_bound ℚ_[l] A‖ ≤ R → ‖(l : ℚ_[l])‖ ^ j * R < 1 →
      ∃ B, map_int_to_rat B = ((l ^ j : ℕ) : ℚ) • A := fun p q s => scalar_multiple_existence_zariski_closure_group_action p (natCast_mem _ _) (by
    rw [Rat.cast_natCast, Nat.cast_pow, norm_pow]; exact (mul_le_mul_of_nonneg_left q (by positivity)).trans s.le)
  obtain ⟨B, hB⟩ := k (member_implies_zariski_closure_group_action u) r a
  obtain ⟨B', hB'⟩ := k (member_implies_zariski_closure_group_action (inverse_closed_in u)) (by
    rw [inv_eq_left_inv (A := α) (B := (transpose_relation D.L ℚ)⁻¹ * αᵀ * transpose_relation D.L ℚ) (by
      rw [mul_assoc _ αᵀ, mul_assoc, transpose_conjugates_form (member_implies_condition u), nonsing_inv_mul _ (M_nonsingular D.mem).isUnit]), map_mul, map_mul]
    have pair_relation_def := (norm_nonneg _).trans r
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left
      ((nat_le_pow_T pair_relation_def).2 fun i j => (nat_le_pow_T pair_relation_def).1 r j i) (norm_nonneg _))) (norm_nonneg _))) b
  exact ⟨pow_pos (Fact.out : l.Prime).pos j, (det_unit_of (member_implies_condition u)).ne_zero, B, B', hB, hB'⟩

theorem invariant_subset_is (extract_witness_from_existential_bounded_field_degree_framework : galois_descent_framework.special_submodule_idempotent.orbit_boundedness) (ta : main_approximation_property_padic_exponential_subring_norm) (bu : traceless_submonoid_bounded) (id : lie_ideal_nerette_bound) (s : irreducibility_and_nonzero D) (M0 : 0 < M) (c : M.Coprime l) {j : ℕ}
    (block_matrix_type : 3 ∣ M * l ^ j) {𝒲} (cl : transfer_structure_congruence.compatible_subring_structure D (M * l ^ j) 𝒲) (ne : 𝒲.Nonempty) (w_field_2 : 𝒲 ≠ D.X) :
    specialized_witness_weighted_valuation_3 (l := l) {α ∈ submodule_extension_structure D l M | map_submodule_by_linear D α '' 𝒲 ⊆ 𝒲} := by
  have p0 := (Fact.out : l.Prime).pos
  have triangular_action_conditions : 0 < M * l ^ j := by positivity
  have lv : ∀ γ ∈ D.tag_of (M * l ^ j), int_vec_to_rat γ ∈ submodule_extension_structure D l M ∧ map_submodule_by_linear D (int_vec_to_rat γ) '' 𝒲 ⊆ 𝒲 := fun γ g =>
    ⟨integral_matrix_maps_to_congruence_group p0 (transfer_structure_congruence.set_antitone_in_M (dvd_mul_right _ _) g), Set.image_subset_iff.2 fun y m => cl.2.le ⟨γ, g, y, m, of_scalar_gamma γ y⟩⟩
  obtain ⟨S, hS⟩ : ∃ S : Submonoid (sq_matrix D.n ℚ), ∀ α, α ∈ S ↔ α ∈ submodule_extension_structure D l M ∧ map_submodule_by_linear D α '' 𝒲 ⊆ 𝒲 :=
    ⟨⟨⟨{α ∈ submodule_extension_structure D l M | map_submodule_by_linear D α '' 𝒲 ⊆ 𝒲}, fun a b => ⟨product_closed_in a.1 b.1, Set.image_subset_iff.2 fun y m =>
      a.2 ⟨_, b.2 ⟨y, m, rfl⟩, (transitivity_of _ _ y).symm⟩⟩⟩, Set.mem_of_eq_of_mem gl_int_to_matrix_R_one.symm (lv 1 (one_mem _))⟩, fun _ => Iff.rfl⟩
  have sp := ad_in_span_of_level_set_differences extract_witness_from_existential_bounded_field_degree_framework (implies_E s) triangular_action_conditions block_matrix_type
  obtain ⟨R, hR⟩ := bu ℚ_[l] D.n (S.map (le_pow_base_bound ℚ_[l])) (fun a m e => Matrix.ext fun p q =>
      (Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun φ => congrFun₂ (zero_from_trace_on_submonoid_span S (fun α m => member_implies_condition ((hS α).1 m).1) (fun x =>
        Submodule.span_le.2 (by
          rintro _ ⟨γ, g, rfl⟩
          exact sub_mem (Submodule.subset_span ((hS _).2 (lv γ g))) (Submodule.subset_span (one_mem S))) (sp x)) (α := a.map φ) (by
        clear e
        induction m using Submodule.span_induction generalizing φ with
        | zero => exact Set.mem_of_eq_of_mem (Matrix.ext fun _ _ => map_zero φ) (zero_mem _)
        | add a b _ _ u v => exact Set.mem_of_eq_of_mem (Matrix.ext fun _ _ => map_add φ _ _) (add_mem (u φ) (v φ))
        | smul c a _ u => exact u (φ ∘ₗ LinearMap.mulLeft ℚ c)
        | mem a u =>
          obtain ⟨α, u, rfl⟩ := u
          exact Set.mem_of_eq_of_mem (Matrix.ext fun p q => (congrArg φ (Rat.smul_one_eq_cast ℚ_[l] _).symm).trans
            ((map_smul φ _ _).trans (mul_comm _ _))) (Submodule.smul_mem _ (φ 1) (Submodule.subset_span u))) fun β m => by
        refine Eq.trans ?_ ((congrArg φ (e _ ⟨β, m, rfl⟩)).trans (map_zero φ))
        simp only [Matrix.trace, diag, mul_apply, map_sum]
        exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => (mul_comm _ _).trans ((map_smul φ _ _).symm.trans
          (congrArg φ ((Rat.smul_def _ _).trans (mul_comm _ _))))) p q) (by
    rintro _ ⟨α, m, rfl⟩
    obtain ⟨C, hC, C0⟩ : ∃ C : Submonoid (sq_matrix D.n ℚ_[l]), (∀ g, g ∈ C ↔ ∀ ε > 0, ∃ α ∈ S, ‖le_pow_base_bound ℚ_[l] α - g‖ < ε) ∧
        le_pow_base_bound ℚ_[l] α ∈ C := ⟨(S.map (le_pow_base_bound ℚ_[l])).topologicalClosure, fun g => Metric.mem_closure_iff.trans (forall₂_congr fun ε e =>
      ⟨fun ⟨_, ⟨α, m, e1⟩, d⟩ => ⟨α, m, by rwa [dist_comm, dist_eq_norm, ← e1] at d⟩,
        fun ⟨α, m, d⟩ => ⟨_, ⟨α, m, rfl⟩, by rwa [dist_comm, dist_eq_norm]⟩⟩), subset_closure ⟨α, m, rfl⟩⟩
    obtain ⟨ε, e, e1, main_assembly_step⟩ : ∃ ε > 0, ε ≤ 1 ∧ ∀ g, parabolic_automorphism_structure D.L g → ‖g - 1‖ < ε → g ∈ C := by
      obtain ⟨ε, e, H⟩ := E.mod_three_cancellation_stabilizer.cocycle_ray_open D l _ (transfer_structure_congruence.set_antitone_in_M block_matrix_type) sp
      refine ⟨min ε 1, lt_min e one_pos, min_le_right _ _, fun g a d => (hC g).2 fun ε' e' => ?_⟩
      obtain ⟨g', i, -⟩ := unit_near_one_has_bounded_inverse (d.trans_le (min_le_right _ _))
      obtain ⟨γ, m, d'⟩ := H g ⟨IsUnit.of_mul_eq_one _ i, a⟩ ((matrix_norm_lt_iff_entries_lt e).1 (d.trans_le (min_le_left _ _))) ε' e'
      exact ⟨_, (hS _).2 (lv γ m), (matrix_norm_lt_iff_entries_lt e').2 d'⟩
    have h_morphism_2 : ∀ g, Lie.is_good_transform D.L g → approx_pair_polynomial_approximation_bounds_2 ε g 1 → g ∈ C ∧ ∃ g' ∈ C, g * g' = 1 ∧ ‖g'‖ ≤ 1 := fun g a d => by
      replace d := (matrix_norm_lt_iff_entries_lt e).2 d
      obtain ⟨g', i, -, n'⟩ := unit_near_one_has_bounded_inverse (d.trans_le e1)
      refine ⟨main_assembly_step g a.2 d, g', main_assembly_step g' (parabolic_automorphism_structure.action_preserves_membership a.2 i) ?_, i, n'⟩
      rw [norm_sub_rev, show 1 - g' = (g - 1) * g' by rw [sub_mul, i, one_mul]]
      exact (fiber_norm_scaling n' _).trans_lt d
    have unit_embedding := member_implies_condition ((hS α).1 m).1
    obtain ⟨E, h, σ, k, k', R, mu_prime_at_base, t, h_gaussian_2, fx, ack_monotone_add, integrable_fderiv_smul, cm, eq, hR⟩ := c_vertex_element D.mem (g := le_pow_base_bound ℚ_[l] α) (g' := le_pow_base_bound ℚ_[l] α⁻¹)
      (matrix_set_preserved_under_ring_hom _ unit_embedding.2.2.1) (by rw [← map_mul, mul_nonsing_inv _ (det_unit_of unit_embedding), map_one])
    obtain ⟨ν, weight_bound_mul, h_density⟩ := compact_monoid_power_convergence (isCompact_closedBall (0 : sq_matrix D.n ℚ_[l]) R) integrable_fderiv_smul fun m =>
      ⟨mem_closedBall_zero_iff.2 (hR m).1, mem_closedBall_zero_iff.2 (hR m).2⟩
    obtain ⟨i, hi⟩ := (Metric.tendsto_nhds.1 h_density ε e).exists
    have nu_nonzero_parabolic := weight_bound_mul i
    generalize ν i = ν at hi nu_nonzero_parabolic
    have m1 : σ ^ ν ∈ C := by
      have := C.mul_mem (C.pow_mem (C.pow_mem C0 E) ν) (main_assembly_step _ (is_eigenvector_pow ack_monotone_add ν) (by rwa [dist_eq_norm] at hi))
      rwa [eq, cm.mul_pow, mul_assoc, pow_mul_pow_eq_one ν (mul_eq_one_comm.1 integrable_fderiv_smul), mul_one] at this
    obtain ⟨a, sq, ha⟩ := at_4 (K := ℚ_[l]) D.mem h
    obtain ⟨τ, h_tau_in_insert, J, v, w, eisenstein_lambert_series, el, volume_bound_measure, alpha_mul_w_zero, dvd_map, downward_map, e2, matrix_to_complex⟩ := ta D l M (σ ^ ν) a M0 c ⟨h_gaussian_2.1.pow ν, is_eigenvector_pow h_gaussian_2.2 ν⟩ sq
      (fun b hb => ⟨by
        obtain ⟨r, hr⟩ := (ha b hb).1
        clear hi nu_nonzero_parabolic m1
        induction ν with
        | zero => rw [pow_zero, one_mulVec]
        | succ ν ih => rw [pow_succ, ← mulVec_mulVec, fx b (kernel_chain_stabilizes_at_zero t r hr), ih], (ha b hb).2⟩) ε e
    obtain ⟨local_transfer, v', h_exists_32, inv_apply_2, -⟩ := h_morphism_2 v volume_bound_measure dvd_map
    obtain ⟨complement_wrt_subalgebra_sup, w', -, semiconj_submodule, perturbation_weight⟩ := h_morphism_2 w alpha_mul_w_zero downward_map
    have g_inverse_lipschitz : le_pow_base_bound ℚ_[l] τ = v * ((σ ^ ν) ^ J * w) * v' := by rw [← mul_assoc v, ← e2, mul_assoc, inv_apply_2, mul_one]; rfl
    have q0 : 0 < ‖le_pow_base_bound ℚ_[l] τ⁻¹‖ + 1 := by positivity
    obtain ⟨β, atom_beta_pair, d⟩ := (hC _).1 (g_inverse_lipschitz ▸ C.mul_mem (C.mul_mem local_transfer (C.mul_mem (C.pow_mem m1 J) complement_wrt_subalgebra_sup)) h_exists_32 : le_pow_base_bound ℚ_[l] τ ∈ C) _
      (div_pos (pow_pos (height_zero_real (l := l)) j) q0)
    have pi_pow_mul_tau_pow_identity := det_unit_of (member_implies_condition h_tau_in_insert)
    obtain ⟨γ, g, eventually_property_c_at_top⟩ := approximation_lift_zariski_closure_group_action c (product_closed_in ((hS β).1 atom_beta_pair).1 (inverse_closed_in h_tau_in_insert)) (j := j) (by
      rw [show le_pow_base_bound ℚ_[l] (β * τ⁻¹) - 1 = (le_pow_base_bound ℚ_[l] β - le_pow_base_bound ℚ_[l] τ) * le_pow_base_bound ℚ_[l] τ⁻¹ by
        rw [sub_mul, ← map_mul, ← map_mul, mul_nonsing_inv _ pi_pow_mul_tau_pow_identity, map_one]]
      exact (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)).trans
        ((le_div_iff₀ q0).1 d.le)))
    obtain ⟨r, rho_preserves_integral_subring, hr⟩ := isOfFinOrder_iff_pow_eq_one.1 (by_contra fun o => w_field_2 (id D _ 𝒲 τ s triangular_action_conditions block_matrix_type cl ne (member_implies_condition h_tau_in_insert) el o
      (Set.image_subset_iff.2 fun y u => cl.2.le ⟨γ⁻¹, inv_mem g, _, ((hS β).1 atom_beta_pair).2 ⟨y, u, rfl⟩, by
        rw [← nonsing_inv_mul_cancel_right τ β pi_pow_mul_tau_pow_identity, ← eventually_property_c_at_top, transitivity_of, of_scalar_gamma, transfer_structure_congruence.action_inv_right]; rfl⟩)))
    have bounded_height_and_index_main_implication : ((σ ^ ν) ^ J) ^ r = w' ^ r := by
      have := congrArg (fun x => v' * le_pow_base_bound ℚ_[l] x * v) hr
      simp only [map_pow, map_one, g_inverse_lipschitz, conjugate_power_identity_adic_approximation_submonoids inv_apply_2 (mul_eq_one_comm.1 inv_apply_2), (Commute.pow_left matrix_to_complex J).mul_pow] at this
      rw [mul_one, mul_assoc, mul_assoc _ v', mul_eq_one_comm.1 inv_apply_2, mul_one, ← mul_assoc, mul_eq_one_comm.1 inv_apply_2, one_mul] at this
      exact left_inv_eq_right_inv this (pow_mul_pow_eq_one r semiconj_submodule)
    refine matrix_product_trace_bound (e := E * (ν * J * r)) (by positivity) (R := R) fun m => ?_
    rw [pow_mul, eq, cm.mul_pow, (cm.pow_pow _ _).mul_pow, pow_mul σ, pow_mul σ, bounded_height_and_index_main_implication, ← pow_mul, ← pow_mul]
    refine (coordinate_cell ?_ _).trans (hR _).2
    induction r * m with
    | zero => exact sum_cubic_bound
    | succ r ih => rw [pow_succ]; exact (fiber_norm_scaling perturbation_weight _).trans ih)
  exact bounded_set_is (R := max R 0) fun α m => ⟨m.1, (nat_le_pow_T (le_max_right _ _)).2 fun p q =>
    (hR _ ⟨α, (hS α).2 m, rfl⟩ p q).trans (le_max_left _ _)⟩
omit [Fact l.Prime] in
theorem from_S (extract_witness_from_existential_bounded_field_degree_framework : galois_descent_framework.special_submodule_idempotent.orbit_boundedness) (ta : main_approximation_property_padic_exponential_subring_norm) (bu : traceless_submonoid_bounded) (id : lie_ideal_nerette_bound) : closure_under_operation := fun D l _ M ε s block_matrix_type c d _ j 𝒲 cl ne w_field_2 =>
  (invariant_subset_is extract_witness_from_existential_bounded_field_degree_framework ta bu id s (by omega) c (d.trans (mul_dvd_mul_left M (dvd_pow_self l j.succ_ne_zero))) cl ne w_field_2).imp
    fun _ h α m => h α ⟨m.1.1, m.2⟩

end almost_complex_lattice_automorphic.lie_adjugation_intertwining.etale_subring_valuation
