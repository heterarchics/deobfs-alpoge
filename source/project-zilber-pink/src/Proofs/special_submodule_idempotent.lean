import Proofs.directional_derivative_analytic
import Proofs.cubic_matrix_eigenvectors
import Proofs.inverse_branch_analyticity
import Proofs.equivariant_homomorphism
import Proofs.scalar_mul_congruence
import Proofs.lie_algebra_complexification
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.galois_descent_framework.special_submodule_idempotent
open Matrix Complex almost_complex_lattice_automorphic.L NormedSpace
open matrix_entrywise_analytic_complex_structure_analytic_matrices (integer_cast_bound_at_level)
open matrix_entrywise_analytic_complex_structure_analytic_matrices.G (map_ad_map exp_of_nilpotent_truncated_series)
def orbit_boundedness : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) M, 0 < M → 3 ∣ M → ∃ U, D.stewart_theorem_identity U D.y₀ ∧ D.shifted_set U D.y₀ = D.X ∧
  ∀ x ∈ U, ad D.L ℚ x ∈ Submodule.span ℚ ((fun γ => int_vec_to_rat γ - 1) '' (D.tag_of M : Set (gl_int D.n)))
theorem extract_witness_from_existential_bounded_field_degree_framework (bs : divisibility_base_property) (partial_sum_mul_element : bounded_lattice_approximation) (al : master_axioms) (derive_transcendence_axioms_from_chain : F.axiom_compact_finiteness) (field_descent_valuation_3 : F.field_descent_valuation) : orbit_boundedness := fun D M M0 block_matrix_type => by
  obtain ⟨r, θ, 𝒯, hB⟩ := bs D M M0 block_matrix_type
  have ho : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  have n0 : D.compatible_tau_lie ⊤ D.y₀ := ⟨ho, fun _ _ _ _ => trivial, fun _ _ => mem_real_span_top⟩
  have hW := (al D M _ θ 𝒯 M0 block_matrix_type hB _ _ n0).1
  obtain ⟨B, h, U, -, h1, ⟨y₁, m1, n1⟩, h2, -, h3, h4⟩ := partial_sum_mul_element D M _ θ 𝒯 M0 block_matrix_type hB _ hW
  obtain ⟨-, -, y, hy, -⟩ := h2 _ m1 n1
  obtain ⟨t, sub⟩ := h3 y hy
  have h5 := (hW.2.2 _ {x ∈ D.X | ∀ f ∈ ({h} : Set _), f x = 0} (al D M _ θ 𝒯 M0 block_matrix_type hB _ _ t.1).1.1
    ⟨_, Set.singleton_subset_iff.2 h1, rfl⟩ fun x m => (ne_or_eq (h x) 0).imp
      (fun k => (h2 x m k).imp fun _ k => ⟨k.1, k.2.imp fun _ k => ⟨sub k.1, k.2⟩⟩)
      fun k => ⟨hW.1.elim fun _ e => (e.2.le m).1, fun f e => e ▸ k⟩).resolve_right fun k => n1 ((k m1).2 h rfl)
  obtain ⟨γ, hγ, reduction_coordinate_height_dichotomy⟩ := (derive_transcendence_axioms_from_chain D U y t.1).2 M _ _ n0 fun x m => h5 ⟨1, one_mem _, x, m,
    ((congrArg (· *ᵥ x) gl_int_to_matrix_R_one).trans (one_mulVec x)).symm⟩
  have h7 : D.X ⊆ D.shifted_set U y := by
    have := Set.image_mono (f := multiplicative_action_instance γ⁻¹) (show D.X ⊆ _ from fun x m => reduction_coordinate_height_dichotomy ⟨m, mem_real_span_top⟩)
    rwa [(((field_property_instance D M).1 _).1 (inv_mem hγ)).1.2, ← action_composition_group_action_height_bounds_2, inv_mul_cancel, gl_rep_one] at this
  refine ⟨U, ((field_descent_valuation_3 D U y).2 t).1 _ (h7 ho), Set.ext fun x => ⟨And.left, fun m => ⟨m, ?_⟩⟩, fun x m => ?_⟩
  · exact sub_sub_sub_cancel_right x D.y₀ y ▸ sub_mem (h7 m).2 (h7 ho).2
  · obtain ⟨_, c, γ, a, e⟩ := h4 x m
    exact e ▸ sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨γ i, (a i).1, rfl⟩)

variable {D : data_bundle_almost_complex_lattice_automorphic} {e : sq_matrix D.n ℝ} {w : vec_2 D.n ℝ}
theorem centralizer_element_in_central_subalgebra (h : ∀ y ∈ D.X, w ⬝ᵥ transpose_relation D.L ℝ *ᵥ (y - D.y₀) = 0) : ∀ y ∈ D.X, ad D.L ℝ y *ᵥ w = 0 := fun y hy =>
  matrix_entrywise_analytic_complex_structure_analytic_matrices.G.isometry_null_implies_zero (X_mem_domain_of_L hy) (by
    generalize left_mult_conjugation D.L y *ᵥ _ = v
    have := exp_of_nilpotent_truncated_series (ad D.L ℝ v) (w ᵥ* transpose_relation D.L ℝ) y 0
    rw [show (fun s : ℝ => _) = fun _ => w ⬝ᵥ transpose_relation D.L ℝ *ᵥ D.y₀ from funext fun s => by
      have := h _ (exp_ad_preserves_set (s • v) hy)
      rwa [mulVec_sub, dotProduct_sub, sub_eq_zero, ad_smul_linear_bilinear_symplectic_bounds, dotProduct_mulVec] at this] at this
    have := this.unique (hasDerivAt_const _ _)
    rw [zero_smul, NormedSpace.exp_zero, one_mulVec, ← dotProduct_mulVec] at this
    rw [ad_skew_orthogonality, ad_antisymmetric_simultaneous_diagonalization_lie y v, mulVec_neg, dotProduct_neg, this, neg_zero, neg_zero])
theorem ad_mul_vec_smul_eq_smul_mul_vec (term_soudpy : central_idempotent_axioms) (h : idempotent_projection D e) (v : vec_2 D.n ℝ) : ad D.L ℝ v * e = ad D.L ℝ (e *ᵥ v) :=
  Matrix.map_injective ofReal_injective (by
    have := ((term_soudpy D e h).2.1 (unit_conjugate v)).2
    rw [← mat_vec_mul_commutes_real_embedding, ad_complex_lifts_real, ad_complex_lifts_real] at this
    exact (Matrix.map_mul (f := ofRealHom)).trans this)
theorem e_zero_is_one (term_soudpy : central_idempotent_axioms) (h : idempotent_projection D e) (k : ∀ y ∈ D.X, ad D.L ℝ y *ᵥ w = 0) : e *ᵥ w = 0 :=
  ad_trivial_kernel D.mem (mulVec_injective (funext fun v => by
    rw [← ad_mul_vec_smul_eq_smul_mul_vec term_soudpy h, ← mulVec_mulVec, zero_mulVec]
    exact Submodule.span_le (p := LinearMap.ker (ad D.L ℝ w).mulVecLin) |>.2 (fun y hy =>
      (ad_antisymmetric_simultaneous_diagonalization_lie w y).trans (neg_eq_zero.2 (k y hy))) (h.2 v).1))
theorem idempotent_unique (term_soudpy : central_idempotent_axioms) (h : idempotent_projection D e) {e'} (h' : idempotent_projection D e') : e = e' := mulVec_injective (funext fun v => by
  have := e_zero_is_one term_soudpy h (h'.2 v).2
  rw [mulVec_sub, sub_eq_zero] at this
  exact this.trans (Submodule.span_le (p := LinearMap.eqLocus e.mulVecLin LinearMap.id) |>.2 h.1 (h'.2 v).1))
abbrev ι {n : ℕ} : sq_matrix n ℚ →+* sq_matrix n ℂ := (Rat.castHom ℂ).mapMatrix
theorem map_ofReal_eq_rat_to_complex {n : ℕ} (B : sq_matrix n ℚ) : (map_to_real_x B).map ofReal = ι B := Matrix.ext fun _ _ => ofReal_ratCast _
theorem rat_matrix_mul_vec_compat {n : ℕ} (B : sq_matrix n ℚ) (v : vec_2 n ℚ) : ι B *ᵥ unit_conjugate (int_to_rat_coe v) = unit_conjugate (int_to_rat_coe (B *ᵥ v)) := by rw [← map_ofReal_eq_rat_to_complex, ← mat_vec_mul_commutes_real_embedding, coe_matrix_vecMul_commute]
theorem ad_rat_to_complex_compat (v : vec_2 D.n ℚ) : ι (ad D.L ℚ v) = ad D.L ℂ (unit_conjugate (int_to_rat_coe v)) := by rw [ad_complex_lifts_real, ad_real_commutes_with_coe, map_ofReal_eq_rat_to_complex]
theorem complex_matrix_eq_of_basis {n : ℕ} {A B : sq_matrix n ℂ} (h : ∀ j, A *ᵥ unit_conjugate (int_to_rat_coe (Pi.single j 1)) = B *ᵥ unit_conjugate (int_to_rat_coe (Pi.single j 1))) : A = B :=
  Matrix.ext_of_mulVec_single fun j => by
    rw [← show unit_conjugate (int_to_rat_coe (Pi.single j 1)) = Pi.single j 1 from funext fun k => by
      by_cases e : k = j <;> simp [unit_conjugate, int_to_rat_coe, e]]
    exact h j
theorem existence_of_commuting_projection (le_H_plus_one_times_pi : F.gram_matrix_determinant) (term_soudpy : schwarz_vanishing_approximation) (central_idempotent_axioms_conclusion : central_idempotent_axioms) (h : idempotent_projection D e) {U : nat_le_mul_class D.n} (t : D.stewart_theorem_identity U D.y₀) (s : D.shifted_set U D.y₀ = D.X) :
    ∃ π : sq_matrix D.n ℚ, (∀ v, π *ᵥ v ∈ U) ∧ e.map ofReal * ι π = e.map ofReal ∧ (∀ v, e *ᵥ int_to_rat_coe v = 0 → π *ᵥ v = 0) ∧
      (∀ B B', e.map ofReal * ι B = e.map ofReal * ι B' → π * B = π * B') ∧
      ∀ v, π * ad D.L ℚ v = ad D.L ℚ v * π ∧ ad D.L ℚ (π *ᵥ v) = π * ad D.L ℚ v := by
  obtain ⟨N, triangular_action_conditions, hN⟩ := (le_H_plus_one_times_pi D U _ t.1).1
  have h0 : ∀ j, ∃ u ∈ U, ∀ x ∈ U, (Pi.single j 1 - u) ⬝ᵥ transpose_relation D.L ℚ *ᵥ x = 0 := fun j => by
    obtain ⟨b, m, k⟩ := hN (Pi.single j 1)
    refine ⟨_, U.smul_mem (N : ℚ)⁻¹ m, fun x i => ?_⟩
    rw [← smul_zero (N : ℚ)⁻¹, ← k x i, ← smul_dotProduct, smul_sub, inv_smul_smul₀ (Nat.cast_ne_zero.2 triangular_action_conditions.ne'),
      show cast_vec_int_to_rat (Pi.single j 1) = Pi.single j 1 from funext fun k => by by_cases e : k = j <;> simp [cast_vec_int_to_rat, e]]
  choose u u1 double_submodule_via_product using h0
  obtain ⟨π, hπ⟩ : ∃ π : sq_matrix D.n ℚ, ∀ j, π *ᵥ Pi.single j 1 = u j := ⟨(of u)ᵀ, fun j => mulVec_single_one _ j⟩
  have p1 : ∀ v, π *ᵥ v ∈ U := fun v => by
    rw [pi_eq_sum_univ' v, mulVec_sum]
    exact sum_mem fun j _ => by rw [mulVec_smul, hπ]; exact U.smul_mem _ (u1 j)
  have p2 : e.map ofReal * ι π = e.map ofReal := complex_matrix_eq_of_basis fun j => by
    have := e_zero_is_one central_idempotent_axioms_conclusion h (w := int_to_rat_coe (Pi.single j 1 - u j)) (centralizer_element_in_central_subalgebra fun y hy => real_span_le_iff (W := LinearMap.ker
      (dotProductBilin ℝ ℝ (int_to_rat_coe (Pi.single j 1 - u j)) ∘ₗ (transpose_relation D.L ℝ).mulVecLin)) |>.2 (fun x m => by
        simpa [int_to_rat_coe, dotProduct, mulVec, transpose_relation] using congrArg (Rat.cast : ℚ → ℝ) (double_submodule_via_product j x m)) (s.ge hy).2)
    rw [show int_to_rat_coe (Pi.single j 1 - u j) = int_to_rat_coe _ - int_to_rat_coe _ from funext fun _ => Rat.cast_sub _ _, mulVec_sub, sub_eq_zero] at this
    rw [← mulVec_mulVec, rat_matrix_mul_vec_compat, hπ, ← mat_vec_mul_commutes_real_embedding, ← mat_vec_mul_commutes_real_embedding, this]
  have two_pow_le_ack_three : ∀ v v', e.map ofReal *ᵥ unit_conjugate (int_to_rat_coe v) = e.map ofReal *ᵥ unit_conjugate (int_to_rat_coe v') → π *ᵥ v = π *ᵥ v' := fun v v' k => by
    obtain ⟨e', a, -, -, b⟩ := term_soudpy D
    refine sub_eq_zero.1 ((b U t s).1 _ (sub_mem (p1 v) (p1 v')) ?_)
    rw [← p2, ← mulVec_mulVec, ← mulVec_mulVec, rat_matrix_mul_vec_compat, rat_matrix_mul_vec_compat, ← mat_vec_mul_commutes_real_embedding, ← mat_vec_mul_commutes_real_embedding] at k
    rw [← idempotent_unique central_idempotent_axioms_conclusion h a, show int_to_rat_coe (π *ᵥ v - π *ᵥ v') = int_to_rat_coe _ - int_to_rat_coe _ from funext fun _ => Rat.cast_sub _ _, mulVec_sub,
      sub_eq_zero]
    exact funext fun i => ofReal_injective (congrFun k i)
  have pow_four_le_two_pow : ∀ B B', e.map ofReal * ι B = e.map ofReal * ι B' → π * B = π * B' := fun B B' k =>
    mulVec_injective (funext fun v => by
      rw [← mulVec_mulVec, ← mulVec_mulVec]
      exact two_pow_le_ack_three _ _ (by rw [← rat_matrix_mul_vec_compat, ← rat_matrix_mul_vec_compat, mulVec_mulVec, mulVec_mulVec, k]))
  have ad_H_is_diagonalizable : transpose_relation D.L ℚ * π = πᵀ * transpose_relation D.L ℚ * π := Matrix.ext fun i j => by
    have := double_submodule_via_product i _ (u1 j)
    rw [sub_dotProduct, sub_eq_zero, ← hπ, ← hπ, ← vecMul_transpose π (Pi.single i 1), ← dotProduct_mulVec, mulVec_mulVec,
      mulVec_mulVec, ← mul_assoc] at this
    simp only [single_one_dotProduct, mulVec_single_one] at this
    exact this
  have hecke_Hv_satisfies_condition : πᵀ * transpose_relation D.L ℚ = transpose_relation D.L ℚ * π := by
    have := congrArg transpose ad_H_is_diagonalizable
    rwa [transpose_mul, transpose_mul, transpose_mul, transpose_transpose, ad_trace_form_symmetric, ← mul_assoc, ← ad_H_is_diagonalizable] at this
  have prime_bound_3 : ∀ v, π * ad D.L ℚ v = ad D.L ℚ v * π := fun v => by
    have a := pow_four_le_two_pow (ad D.L ℚ v * π) (ad D.L ℚ v) (by
      rw [map_mul, ad_rat_to_complex_compat, ← mul_assoc, ((central_idempotent_axioms_conclusion D e h).2.1 _).1, ← ((central_idempotent_axioms_conclusion D e h).2.1 _).2, mul_assoc, p2])
    have b := congrArg (·ᵀ * transpose_relation D.L ℚ) a
    simp only [transpose_mul, mul_assoc, hecke_Hv_satisfies_condition] at b
    simp only [← mul_assoc _ (transpose_relation D.L ℚ), ad_transpose_anti_commute, neg_mul, mul_neg, neg_inj, mul_assoc (transpose_relation D.L ℚ), hecke_Hv_satisfies_condition, a] at b
    exact ((isUnit_iff_isUnit_det _).2 (M_nonsingular D.mem).isUnit).mul_left_cancel b
  exact ⟨π, p1, p2, fun v k => (two_pow_le_ack_three v 0 (by
    rw [← mat_vec_mul_commutes_real_embedding, ← mat_vec_mul_commutes_real_embedding, k, show int_to_rat_coe (0 : vec_2 D.n ℚ) = 0 from funext fun _ => Rat.cast_zero, mulVec_zero])).trans
    (mulVec_zero _), pow_four_le_two_pow, fun v => ⟨prime_bound_3 v, mulVec_injective (funext fun z => by
      rw [ad_antisymmetric_simultaneous_diagonalization_lie, mulVec_mulVec, ← prime_bound_3, ← mulVec_mulVec, ← mulVec_mulVec, ad_antisymmetric_simultaneous_diagonalization_lie z, mulVec_neg, neg_neg])⟩⟩

theorem special_perm_commutes_with_product (le_H_plus_one_times_pi : F.gram_matrix_determinant) (cn : matrix_entrywise_analytic_complex_structure_analytic_matrices.image_density_property) (extract_witness_from_existential_bounded_field_degree_framework : orbit_boundedness) (nat_poly_bound_growth_bound_predicates : adjoin_power_membership) (term_soudpy : schwarz_vanishing_approximation) (central_idempotent_axioms_conclusion : central_idempotent_axioms) (ch : structure_nonempty_galois_descent_framework) (over_matrix_identity : jet_bundle_axioms) : commutant_extension_with_group_action := by
  intro D e c Γ h σ1 hc proper_subgroup_existence hΓ
  obtain ⟨U, t, s, sp⟩ := extract_witness_from_existential_bounded_field_degree_framework D 3 three_pos dvd_rfl
  obtain ⟨π, p1, p2, two_pow_le_ack_three, pow_four_le_two_pow, ad_H_is_diagonalizable⟩ := existence_of_commuting_projection le_H_plus_one_times_pi term_soudpy central_idempotent_axioms_conclusion h t s
  obtain ⟨K⟩ := ch D
  have tr := ((over_matrix_identity D K c).2.2.2.2.2.2.2.2.1 σ1).1
  obtain ⟨e1, e2, -⟩ := central_idempotent_axioms_conclusion D e h
  have g_inverse_lipschitz : ∀ γ ∈ D.tag_of 3, ι (int_vec_to_rat γ) = integer_cast_bound_at_level D γ ∧ e.map ofReal * integer_cast_bound_at_level D γ = integer_cast_bound_at_level D γ * e.map ofReal := fun γ m => by
    obtain ⟨e', a, -, b, -⟩ := term_soudpy D
    have := congrArg (·.map ofRealHom) (b _ ((cn D).2.2.1 γ (((field_property_instance D 3).1 γ).1 m).1))
    simp only [Matrix.map_mul, ← idempotent_unique central_idempotent_axioms_conclusion h a] at this
    refine ⟨Matrix.ext fun _ _ => Rat.cast_intCast _, ?_⟩
    rw [show integer_cast_bound_at_level D γ = (γ.1.map (Int.cast : ℤ → ℝ)).map ofRealHom from Matrix.ext fun _ _ => (ofReal_intCast _).symm]
    exact this.symm
  replace e1 : e.map ofReal * e.map ofReal = e.map ofReal :=
    (Matrix.map_mul (f := ofRealHom)).symm.trans (congrArg (·.map ofReal) e1)
  have eval_mv_poly_map : e.map ofReal *ᵥ unit_conjugate c.y = unit_conjugate c.y := by rw [← mat_vec_mul_commutes_real_embedding, h.1 _ c.ok.1]
  have e0 : ∀ v, e.map ofReal *ᵥ unit_conjugate v = 0 → e *ᵥ v = 0 := fun v k =>
    funext fun i => ofReal_injective (congrFun ((mat_vec_mul_commutes_real_embedding e v).trans k) i)
  have em : ∀ a, (e * map_to_real_x a).map ofReal = e.map ofReal * ι a := fun a =>
    (Matrix.map_mul (f := ofRealHom)).trans (congrArg _ (map_ofReal_eq_rat_to_complex a))
  simp only [em]
  generalize e.map ofReal = E at *
  have eventually_property_c_at_top := fun x => (e2 x).1.trans (e2 x).2.symm
  obtain ⟨g, u⟩ := ((isUnit_iff_isUnit_det _).2 c.ok.2.2.1.1).exists_right_inv
  have u' := mul_eq_one_comm.1 u
  have hg := parabolic_automorphism_structure.action_preserves_membership c.ok.2.2.1.2 u
  have mem_pow_mul_E : g * E = E * g := by rw [← mul_one (g * E), ← u, ← mul_assoc, mul_assoc g, ← hc, ← mul_assoc, u', one_mul]
  have am : ∀ q : ℚ, ι (algebraMap ℚ (sq_matrix D.n ℚ) q) = q • 1 := fun q => by
    rw [Algebra.algebraMap_eq_smul_one, map_rat_smul, map_one]
  let 𝒜 : Subalgebra ℚ (sq_matrix D.n ℚ) :=
    { carrier := {A | E * ι A = ι A * E ∧ ∃ B : sq_matrix D.n ℚ, E * ι A * c.h = E * c.h * ι B}
      mul_mem' := fun ⟨a, B, b⟩ ⟨a', B', b'⟩ => ⟨by rw [map_mul, ← mul_assoc, a, mul_assoc, a', mul_assoc], B * B', by
        rw [map_mul, map_mul, ← mul_assoc, ← mul_assoc, ← b, a, mul_assoc _ E, mul_assoc, b', ← mul_assoc, ← mul_assoc]⟩
      add_mem' := fun ⟨a, B, b⟩ ⟨a', B', b'⟩ => ⟨by rw [map_add, mul_add, add_mul, a, a'], B + B', by
        rw [map_add, map_add, mul_add, add_mul, mul_add, b, b']⟩
      algebraMap_mem' := fun q => ⟨by simp only [am, mul_smul_comm, smul_mul_assoc, mul_one, one_mul], algebraMap _ _ q, by
        simp only [am, mul_smul_comm, smul_mul_assoc, mul_one]⟩ }
  have a1 : ∀ γ ∈ D.tag_of 3, int_vec_to_rat γ ∈ 𝒜 := fun γ m => by
    obtain ⟨d, d0, -, k⟩ := Subgroup.exists_pow_mem_of_relIndex_ne_zero proper_subgroup_existence m
    obtain ⟨β, b, q⟩ := hΓ _ k
    refine Algebra.adjoin_le (Set.singleton_subset_iff.2 ?_) (nat_poly_bound_growth_bound_predicates _ γ d d0 (((field_property_instance D 3).1 γ).1 m).2)
    rw [show int_vec_to_rat γ ^ d = int_vec_to_rat (γ ^ d) from (map_pow (Int.castRingHom ℚ).mapMatrix γ.1 d).symm.trans
      (congrArg _ (Units.val_pow_eq_pow_val γ d).symm)]
    exact ⟨(g_inverse_lipschitz _ k.2).1.symm ▸ (g_inverse_lipschitz _ k.2).2, int_vec_to_rat β, by rw [(g_inverse_lipschitz _ k.2).1, (g_inverse_lipschitz _ b).1, q]⟩
  have a2 : ∀ x, ∃ x', E *ᵥ unit_conjugate (int_to_rat_coe x') = (E * g) *ᵥ unit_conjugate (int_to_rat_coe x) := fun x => by
    obtain ⟨-, B, b⟩ := Submodule.span_le (p := 𝒜.toSubmodule) |>.2 (by
      rintro _ ⟨γ, m, rfl⟩
      exact 𝒜.sub_mem (a1 γ m) 𝒜.one_mem) (sp _ (p1 x))
    have bound_iterated : E * ι B = E * ad D.L ℂ (g *ᵥ unit_conjugate (int_to_rat_coe x)) := by
      rw [(ad_H_is_diagonalizable x).2, map_mul, ← mul_assoc, p2, ad_rat_to_complex_compat, ← hc] at b
      rw [hg.ad_linear_expansion u', ← mul_assoc, ← mul_assoc, ← mem_pow_mul_E, mul_assoc g, mul_assoc g, b, ← mul_assoc, ← mul_assoc, u', one_mul]
    rw [← mulVec_mulVec]
    generalize g *ᵥ unit_conjugate (int_to_rat_coe x) = z at bound_iterated
    obtain ⟨x', k⟩ := derivation_is_inner_simultaneous_diagonalization_lie D.mem (δ := π * B) fun v => by
      rw [← mulVec_mulVec, (ad_H_is_diagonalizable _).2, ← mul_assoc, ← (ad_H_is_diagonalizable v).1, mul_assoc, mul_assoc, ← mul_sub]
      refine pow_four_le_two_pow _ _ ?_
      rw [map_sub, map_mul, map_mul, ad_rat_to_complex_compat, ad_rat_to_complex_compat, (e2 _).1, ← rat_matrix_mul_vec_compat, mulVec_mulVec, bound_iterated, ← mulVec_mulVec, ← (e2 _).1, ad_antisymmetry_lie_algebra_adjoint_properties,
        mul_sub, mul_sub, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc, bound_iterated, eventually_property_c_at_top (unit_conjugate (int_to_rat_coe v)), mul_assoc _ E, mul_assoc _ E, bound_iterated]
    exact ⟨x', ad_L_injective_char_zero D.mem (by rw [← (e2 _).1, ← (e2 _).1, ← ad_rat_to_complex_compat, ← k, map_mul, ← mul_assoc, p2, bound_iterated])⟩
  obtain ⟨b, bound_iterated, k_leq_R_bound, card_le_two_pow_T⟩ : ∃ b : sq_matrix D.n ℚ, E * ι b = E * g ∧ (1 - π) * b = 1 - π ∧ b * (1 - π) = 1 - π := by
    choose f hf using a2
    have k : E * ι (of fun j => f (Pi.single j 1))ᵀ = E * g := complex_matrix_eq_of_basis fun j => by
      rw [← hf, ← mulVec_mulVec, rat_matrix_mul_vec_compat, mulVec_single_one]
      rfl
    generalize (of fun j => f (Pi.single j 1))ᵀ = b at k
    have i := pow_four_le_two_pow π 1 (by rw [p2, map_one, mul_one])
    have j := pow_four_le_two_pow (b * π) b (by rw [map_mul, ← mul_assoc, k, ← mem_pow_mul_E, mul_assoc, p2])
    refine ⟨π * b + (1 - π), by rw [map_add, map_mul, map_sub, mul_add, mul_sub, ← mul_assoc, p2, k, map_one, mul_one,
      sub_self, add_zero], ?_, ?_⟩
    · linear_combination (norm := noncomm_ring) i - i * b
    · linear_combination (norm := noncomm_ring) i - j
  have block_matrix_assembly : parabolic_automorphism_structure D.L b := fun v => by
    have i := pow_four_le_two_pow (b * ad D.L ℚ v) (ad D.L ℚ (b *ᵥ v) * b) (by
      rw [map_mul, map_mul, ad_rat_to_complex_compat, ad_rat_to_complex_compat, ← mul_assoc, ← mul_assoc, bound_iterated, mul_assoc, hg, (e2 _).1, ← rat_matrix_mul_vec_compat, mulVec_mulVec, bound_iterated,
        ← mulVec_mulVec, ← (e2 _).2, mul_assoc, bound_iterated, ← mul_assoc, eventually_property_c_at_top, mul_assoc])
    have j := congrArg (fun M => ad D.L ℚ (M *ᵥ v)) k_leq_R_bound
    simp only [← mulVec_mulVec, sub_mulVec, one_mulVec, ad_subtractive_simultaneous_diagonalization_lie, (ad_H_is_diagonalizable _).2] at j
    linear_combination (norm := noncomm_ring) i + k_leq_R_bound * ad D.L ℚ v - j - ad D.L ℚ (b *ᵥ v) * k_leq_R_bound + (ad_H_is_diagonalizable (b *ᵥ v)).1 * b -
      (ad_H_is_diagonalizable (b *ᵥ v)).1
  obtain ⟨a, v⟩ := (mulVec_injective_iff_isUnit.1 ((injective_iff_map_eq_zero b.mulVecLin).2 fun v (k : b *ᵥ v = 0) => by
    have i := congrArg (· *ᵥ v) k_leq_R_bound
    simp only [← mulVec_mulVec, k, mulVec_zero, sub_mulVec, one_mulVec] at i
    rwa [two_pow_le_ack_three v (e0 _ (by
      rw [← one_mul E, ← u, mul_assoc, mem_pow_mul_E, ← bound_iterated, ← mulVec_mulVec, ← mulVec_mulVec, rat_matrix_mul_vec_compat, k,
        show unit_conjugate (int_to_rat_coe (0 : vec_2 D.n ℚ)) = 0 from funext fun _ => by simp [unit_conjugate, int_to_rat_coe], mulVec_zero, mulVec_zero])), sub_zero,
      eq_comm] at i)).exists_right_inv
  have v' := mul_eq_one_comm.1 v
  have c1 : E * ι a = E * c.h := by
    rw [← hc, ← mul_one (c.h * E), ← map_one ι, ← v, map_mul, mul_assoc, ← mul_assoc E, bound_iterated, ← mem_pow_mul_E, ← mul_assoc, ← mul_assoc, u,
      one_mul]
  have c2 : parabolic_automorphism_structure D.L (map_to_real_x a) := fun x => by
    rw [pi_eq_sum_univ' x, mulVec_sum, ad_finset_sum, ad_finset_sum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show Pi.single j (1 : ℝ) = int_to_rat_coe (Pi.single j 1) from funext fun k => by by_cases e : k = j <;> simp [int_to_rat_coe, e],
      mulVec_smul, ad_smul_linear_bilinear_symplectic_bounds, ad_smul_linear_bilinear_symplectic_bounds, coe_matrix_vecMul_commute, ad_real_commutes_with_coe, ad_real_commutes_with_coe, mul_smul_comm, smul_mul_assoc, ← rat_det_mul, ← rat_det_mul, block_matrix_assembly.action_preserves_membership v]
  have abs_le_one_cases : c.y' = map_to_real_x a *ᵥ c.y := matrix_entrywise_analytic_complex_structure_analytic_matrices.Y.real_inverse_unique (by
    have i : ι a *ᵥ unit_conjugate c.y = c.h *ᵥ unit_conjugate c.y := ad_L_injective_char_zero D.mem (by
      have j : parabolic_automorphism_structure D.L (ι a) := map_ofReal_eq_rat_to_complex a ▸ matrix_entrywise_analytic_complex_structure_analytic_matrices.G.of_real_implies_complex c2
      conv_rhs => rw [← eval_mv_poly_map, mulVec_mulVec, hc, ← c1, ← mulVec_mulVec, ← (e2 _).2]
      rw [j.ad_linear_expansion (g' := ι b) (by rw [← map_mul, v', map_one]), ← eval_mv_poly_map, ← (e2 _).2]
      simp only [mul_assoc, bound_iterated]
      rw [mem_pow_mul_E, ← mul_assoc E, e1])
    rw [N.is_fixed_point_condition, map_ofReal_eq_rat_to_complex, i]
    exact tr)
  refine ⟨a, ⟨⟨(rank_of_isUnit _ (IsUnit.of_mul_eq_one _ v')).trans (Fintype.card_fin _), rfl, block_matrix_assembly.action_preserves_membership v, fun x m => ?_⟩,
    fun x k => ?_⟩, c1, abs_le_one_cases.symm⟩
  · exact (connectedComponentIn_eq c.ok.2.1).ge ((isPreconnected_connectedComponentIn.image (map_to_real_x a *ᵥ ·)
      (continuous_const.matrix_mulVec continuous_id).continuousOn).subset_connectedComponentIn (F := special_mu_set D.L)
      ⟨_, c.ok.1, abs_le_one_cases.symm⟩ (Set.image_subset_iff.2 fun z m => c2.special_mu_set (g' := map_to_real_x b) (by rw [← rat_det_mul, v', coe_matrix_one])
        (X_mem_domain_of_L m)) ⟨x, m, rfl⟩)
  · have i := congrArg (fun M => a *ᵥ M *ᵥ x) card_le_two_pow_T
    simp only [← mulVec_mulVec, sub_mulVec, one_mulVec, two_pow_le_ack_three x (e_zero_is_one central_idempotent_axioms_conclusion h k), sub_zero] at i
    rw [← i, mulVec_mulVec, v', one_mulVec]
end almost_complex_lattice_automorphic.galois_descent_framework.special_submodule_idempotent
