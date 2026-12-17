import Proofs.integral_matrix_properties

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.integer_matrix_properties.quaternionic_adjoin_extension
open Matrix Complex lie_adjoint_and_bilinear_forms almost_complex_lattice_automorphic.L
open matrix_quadratic_form_bounds (matrix_over triplet_structure fin_g_coproduct cast_to_complex neg_j_times_tau symm_implies)
open Lie (commutator_x)

section
variable {K A : Type} [Field K] [CharZero K] [Ring A] [Algebra K A] {J X Y E : A}
theorem insert_root (j : J * J = -1) (h : J * X - X * J = (2 : K) • Y) : J * (X + (J * Y - Y * J)) = X * J := by
  refine smul_right_injective A (two_ne_zero (α := K)) ?_
  simp only [two_smul] at h ⊢
  linear_combination (norm := noncomm_ring) -(J * J * h) + J * h * J + j * (J * X) - 2 * (j * (X * J)) + (J * X) * j
theorem nilpotent_element_from_anticommutation (j : J * J = -1) {s : K} (s0 : s ≠ 0) (h : J * E - E * J = s • E) : E ^ 2 = 0 := by
  have a : J * E + E * J = 0 := by
    refine (smul_eq_zero_iff_right s0).1 ?_
    rw [smul_add, ← mul_smul_comm, ← smul_mul_assoc, ← h]
    linear_combination (norm := noncomm_ring) j * E - E * j
  refine (smul_eq_zero_iff_right (mul_ne_zero two_ne_zero s0)).1 ?_
  have b : s • E ^ 2 = E * (J * E - E * J) := by rw [h, pow_two, mul_smul_comm]
  have c : s • E ^ 2 = (J * E - E * J) * E := by rw [h, pow_two, smul_mul_assoc]
  rw [mul_smul, two_smul]
  linear_combination (norm := noncomm_ring) b + c + a * E - E * a
end

variable {D : data_bundle_almost_complex_lattice_automorphic} {g g' : ℕ} {y : vec_2 D.n ℝ} {U : nat_le_mul_class D.n} {ρ : vec_2 D.n ℚ →ₗ[ℚ] matrix_over g ℚ} {τ : triplet_structure g} {i : matrix_over g ℚ}
section
variable {K : Type} [Field K] [CharZero K]
theorem rational_to_k_embedding {x : vec_2 D.n ℚ} (h : x ∈ U) : (fun j => (x j : K)) ∈ ultrametric_bounded_ultrametric_germ_davenport U K := Submodule.subset_span ⟨x, h, rfl⟩
theorem submodule_containment_extension_quaternionic_adjoin_extension {W : Submodule K (matrix_over g K)} (h : ∀ x ∈ U, semiconj_map K (ρ x) ∈ W) : ∀ x ∈ ultrametric_bounded_ultrametric_germ_davenport U K, block_embed ρ K x ∈ W :=
  (Submodule.span_le (p := W.comap (block_embed ρ K))).2 (by
    rintro _ ⟨x, a, rfl⟩
    show block_embed ρ K _ ∈ W
    rw [representation_to_matrix_rational]; exact h x a)
theorem adjoin_containment_quaternionic_adjoin_extension : ∀ x ∈ ultrametric_bounded_ultrametric_germ_davenport U K, block_embed ρ K x ∈ Algebra.adjoin K (semiconj_map K '' insert i (ρ '' U)) :=
  submodule_containment_extension_quaternionic_adjoin_extension (W := (Algebra.adjoin K (semiconj_map K '' insert i (ρ '' U))).toSubmodule) fun x m =>
    Algebra.subset_adjoin ⟨_, .inr ⟨x, m, rfl⟩, rfl⟩
theorem adjoin_le_centralizer : Algebra.adjoin K (semiconj_map K '' insert i (ρ '' U)) ≤ A_j_is_valid_bound K (trivial_at_other_places U ρ i) :=
  Algebra.adjoin_mono (Set.image_mono Algebra.subset_adjoin)
theorem eq_complex_span : cons_bit U = ultrametric_bounded_ultrametric_germ_davenport U ℂ := by simp only [cons_bit, cast_hom_composition]
theorem ad_compatibility_with_scalar_extension (x x' : vec_2 D.n ℚ) :
    ad D.L K (fun j => (x j : K)) *ᵥ (fun j => (x' j : K)) = fun j => ((ad D.L ℚ x *ᵥ x') j : K) := by
  ext; simp [ad, mulVec, dotProduct, Matrix.sum_apply]
theorem involution_on_span (h : Real D U ρ y τ) : ∀ x ∈ ultrametric_bounded_ultrametric_germ_davenport U K, digit_weighted_with_piecewise_gamma (block_embed ρ K x) = -block_embed ρ K x := fun x a => by
  induction a using Submodule.span_induction with
  | mem x a =>
    obtain ⟨x, a, rfl⟩ := a
    rw [representation_to_matrix_rational]
    exact (valuation_commutes_with_scalar_lift K _).symm.trans ((congrArg _ (symplectic_conjugate_fixed_iff.1 (h.2.2.2.1 x a).1)).trans (map_neg _ _))
  | zero => simp [digit_weighted_with_piecewise_gamma]
  | add _ _ _ _ p q => rw [map_add, neg_add, ← p, ← q]; simp only [digit_weighted_with_piecewise_gamma, transpose_add, mul_add, add_mul]
  | smul c _ _ p => rw [map_smul, ← smul_neg, ← p]; simp only [digit_weighted_with_piecewise_gamma, transpose_smul, mul_smul_comm, smul_mul_assoc]
theorem commutator_formula_on_span (h : Real D U ρ y τ) : ∀ x ∈ ultrametric_bounded_ultrametric_germ_davenport U K, ∀ z ∈ ultrametric_bounded_ultrametric_germ_davenport U K,
    block_embed ρ K (ad D.L K x *ᵥ z) = block_embed ρ K x * block_embed ρ K z - block_embed ρ K z * block_embed ρ K x := fun x a z b => by
  induction a using Submodule.span_induction with
  | mem x a =>
    obtain ⟨x, a, rfl⟩ := a
    induction b using Submodule.span_induction with
    | mem z b =>
      obtain ⟨z, b, rfl⟩ := b
      rw [ad_compatibility_with_scalar_extension, representation_to_matrix_rational, representation_to_matrix_rational, representation_to_matrix_rational, (h.2.2.2.1 x a).2 z b]
      exact (map_sub (semiconj_map K) _ _).trans (by rw [map_mul, map_mul]; rfl)
    | zero => simp
    | add _ _ _ _ p q => rw [mulVec_add, map_add, map_add, p, q]; noncomm_ring
    | smul c _ _ p => rw [mulVec_smul, map_smul, map_smul, p, smul_sub, mul_smul_comm, smul_mul_assoc]
  | zero => simp [ad_zero_simultaneous_diagonalization_lie]
  | add _ _ _ _ p q => rw [ad_additive_adjoint_structure_constants, add_mulVec, map_add, map_add, p, q]; noncomm_ring
  | smul c _ _ p => rw [ad_smul_linear_bilinear_symplectic_bounds, smul_mulVec, map_smul, map_smul, p, smul_sub, mul_smul_comm, smul_mul_assoc]
end

theorem monotone_sub (h : Real D U ρ y τ) :
    ∀ x ∈ real_span_lie U, cast_to_complex τ * block_embed ρ ℝ x - block_embed ρ ℝ x * cast_to_complex τ = (2 : ℝ) • block_embed ρ ℝ (ad D.L ℝ y *ᵥ x) := by
  obtain ⟨r, a, b⟩ := h.2.2.2.2
  have : r = block_embed ρ ℝ := LinearMap.ext fun x =>
    (real_span_le_iff (U := ⊤) (W := LinearMap.eqLocus r (block_embed ρ ℝ))).2 (fun x _ => (a x).trans (representation_to_matrix_real ρ x).symm) mem_real_span_top
  exact this ▸ b

theorem trivial_from (l1 : matrix_quadratic_form_bounds.inverse_sq_list) : real_representation_relations := fun D g U ρ y τ h x a => ⟨by
  rw [ad_L_action_identity, map_add, map_smul, ← monotone_sub h _ (ad_real_span_closure h.1.1.2.2 x a), neg_j_times_tau, neg_mul, neg_neg, mul_assoc,
    insert_root ((l1 g).1 _ h.2.1).1 (monotone_sub h x a), mul_neg, ← mul_assoc, val_monomial_degree, involution_on_span h x a]
  noncomm_ring, monotone_sub h x a⟩

theorem complex_commutator_relation (h : Real D U ρ y τ) :
    ∀ x ∈ cons_bit U, real_to_complex_matrix_algebra_map_integer_matrix_properties (cast_to_complex τ) * block_embed ρ ℂ x - block_embed ρ ℂ x * real_to_complex_matrix_algebra_map_integer_matrix_properties (cast_to_complex τ) = (2 : ℂ) • block_embed ρ ℂ (D.embed_right_real y *ᵥ x) := fun x a => by
  induction a using Submodule.span_induction with
  | mem x a =>
    obtain ⟨x, a, rfl⟩ := a
    have e := congrArg real_to_complex_matrix_algebra_map_integer_matrix_properties (monotone_sub h _ (coe_mem_real_span a))
    rw [map_sub, map_mul, map_mul, two_smul, map_add] at e
    rw [show D.embed_right_real y *ᵥ unit_conjugate (int_to_rat_coe x) = _ from (adjoint_action_complex_compat _ _).symm, representation_to_matrix_complex, representation_to_matrix_complex, two_smul]
    exact e
  | zero => simp
  | add _ _ _ _ p q => rw [mulVec_add, map_add, map_add, smul_add, ← p, ← q]; noncomm_ring
  | smul c _ _ p => rw [mulVec_smul, map_smul, map_smul, smul_comm, ← p, smul_sub, mul_smul_comm, smul_mul_assoc]
theorem span_covers_top (h : y ∈ D.X) {x : vec_2 D.n ℂ} (e : D.filter_add_step y *ᵥ x = x ∨ D.pm y *ᵥ x = x) : ∃ s : ℂ, s ≠ 0 ∧ D.embed_right_real y *ᵥ x = s • x := by
  have h3 : D.embed_right_real y * D.embed_right_real y ^ 2 = -D.embed_right_real y := by
    have := congrArg real_to_complex_matrix_algebra_map_integer_matrix_properties (pt_maps_omega_to_X h).1
    rw [map_pow, map_neg] at this
    rw [← pow_succ', data_bundle_almost_complex_lattice_automorphic.embed_right_real, ad_complex_lifts_real]; exact this
  rcases e with e | e
  · refine ⟨I, I_ne_zero, ?_⟩
    have : D.embed_right_real y * D.filter_add_step y = I • D.filter_add_step y := by
      simp only [data_bundle_almost_complex_lattice_automorphic.filter_add_step, mul_neg, mul_smul_comm, mul_add, h3, ← pow_two]
      match_scalars
      · ring
      · linear_combination (2 : ℂ)⁻¹ * I_mul_I
    rw [← e, mulVec_mulVec, this, smul_mulVec]
  · refine ⟨-I, neg_ne_zero.2 I_ne_zero, ?_⟩
    have : D.embed_right_real y * D.pm y = -I • D.pm y := by
      simp only [data_bundle_almost_complex_lattice_automorphic.pm, mul_smul_comm, mul_sub, h3, ← pow_two]
      match_scalars
      · ring
      · linear_combination (2 : ℂ)⁻¹ * I_mul_I
    rw [← e, mulVec_mulVec, this, smul_mulVec]
theorem ring_equiv_commutes_with_matrix_map (t : ℂ ≃+* ℂ) (x : vec_2 D.n ℂ) : block_embed ρ ℂ (t ∘ x) = t.mapMatrix (block_embed ρ ℂ x) := by
  ext a b; simp [block_embed, Fintype.linearCombination_apply, Matrix.sum_apply]
theorem main_existence_with_rank (l1 : matrix_quadratic_form_bounds.inverse_sq_list) (h : Real D U ρ y τ) {m : ℕ} (Φ : matrix_over g ℂ →ₐ[ℂ] sq_matrix m ℂ) : is_toric_image_set y U (Φ.toLinearMap ∘ₗ block_embed ρ ℂ) :=
  fun x a => ⟨fun z b => by
    have := congrArg Φ (commutator_formula_on_span h x (eq_complex_span.le a) z (eq_complex_span.le b))
    rwa [map_sub, map_mul, map_mul] at this, fun e t => by
    obtain ⟨s, s0, e⟩ := span_covers_top h.1.1.1 e
    have c := complex_commutator_relation h x a
    rw [e, map_smul, smul_smul] at c
    have j : real_to_complex_matrix_algebra_map_integer_matrix_properties (cast_to_complex τ) * real_to_complex_matrix_algebra_map_integer_matrix_properties (cast_to_complex τ) = -1 := by rw [← map_mul, ((l1 g).1 _ h.2.1).1, map_neg, map_one]
    show Φ (block_embed ρ ℂ _) ^ 2 = 0
    rw [ring_equiv_commutes_with_matrix_map, ← map_pow, ← map_pow, nilpotent_element_from_anticommutation j (mul_ne_zero two_ne_zero s0) c, map_zero, map_zero]⟩

theorem involution_on_image_set (h : submodule_extension_structure y U ρ τ i) : ∀ m ∈ insert i (ρ '' U), digit_weighted_with_piecewise_gamma m = -m := by
  rintro _ (rfl | ⟨x, a, rfl⟩)
  exacts [symplectic_conjugate_fixed_iff.1 h.im.2.1, symplectic_conjugate_fixed_iff.1 (h.re.2.2.2.1 x a).1]
theorem index_membership (h : submodule_extension_structure y U ρ τ i) : i ∈ matrix_entrywise_norm_bound_p_adic_valuation_galois_2 U ρ i := by
  rintro _ (rfl | ⟨x, a, rfl⟩)
  exacts [rfl, (h.im.2.2 x a).symm]
end almost_complex_lattice_automorphic.integer_matrix_properties.quaternionic_adjoin_extension
