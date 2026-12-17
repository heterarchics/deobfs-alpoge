import Proofs.hensel_lifting_deformation
import Proofs.galois_adjugate_valuation
import Proofs.scalar_mul_congruence

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.K
open Matrix data_bundle_almost_complex_lattice_automorphic Filter
open L (gl_int_to_matrix_R_mul gl_int_to_matrix_R_inv gl_int_to_matrix_R_one)
open frobenius_lift_framework (OpSubgroupStructure Eqv map_int_to_rat is_clearable_by_scaling)
open matrix_degree_bounded (multiplier_structure transpose_2 le_pow_base_bound)
variable {D : data_bundle_almost_complex_lattice_automorphic} {p d d' M n : ℕ} {α β : sq_matrix D.n ℚ} {a b k : sq_matrix D.n (contraction_like_map p)} {q : primes_neq_p p}
theorem den_one_iff_int_mul {α : sq_matrix n ℚ} : (∀ i j, (d * α i j).den = 1) ↔ ∃ A, map_int_to_rat A = (d : ℚ) • α :=
  ⟨fun h => ⟨of fun i j => (d * α i j).num, Matrix.ext fun i j => Rat.coe_int_num_of_den_eq_one (h i j)⟩,
    fun ⟨A, e⟩ i j => (congrArg Rat.den (congrFun₂ e i j)).symm.trans (Rat.den_intCast (A i j))⟩
theorem iff_integral_extension_automorphism : multiplier_structure D D d α ↔ 0 < d ∧ α * α⁻¹ = 1 ∧ D.Hom D α ∧ D.Hom D α⁻¹ ∧ (∃ A, map_int_to_rat A = (d : ℚ) • α) ∧
    ∃ A, map_int_to_rat A = (d : ℚ) • α⁻¹ := by
  refine ⟨fun ⟨h0, h1, β, h2, _, h3, h4⟩ => ?_, fun ⟨h0, h1, h2, h3, h4, h5⟩ =>
    ⟨h0, h2, _, h3, mul_eq_one_comm.1 h1, h1, fun i j => ⟨den_one_iff_int_mul.2 h4 i j, den_one_iff_int_mul.2 h5 j i⟩⟩⟩
  obtain rfl := inv_eq_right_inv h3
  exact ⟨h0, h3, h1, h2, den_one_iff_int_mul.1 fun i j => (h4 i j).1, den_one_iff_int_mul.1 fun i j => (h4 j i).2⟩
theorem right_inv_2 (h : multiplier_structure D D d α) : α * α⁻¹ = 1 := (iff_integral_extension_automorphism.1 h).2.1
theorem left_inv_2 (h : multiplier_structure D D d α) : α⁻¹ * α = 1 := mul_eq_one_comm.1 (right_inv_2 h)
theorem inv_integral_extension_automorphism (h : multiplier_structure D D d α) : multiplier_structure D D d α⁻¹ := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := iff_integral_extension_automorphism.1 h
  exact ⟨h0, h3, _, h2, h1, left_inv_2 h, fun i j => ⟨den_one_iff_int_mul.2 h5 i j, den_one_iff_int_mul.2 h4 j i⟩⟩
theorem mul_integral_extension_automorphism_3 (h : multiplier_structure D D d α) (h' : multiplier_structure D D d' β) : multiplier_structure D D (d * d') (α * β) := by
  obtain ⟨h0, h1, h2, h3, ⟨A, h4⟩, B, h5⟩ := iff_integral_extension_automorphism.1 h
  obtain ⟨g_at_base, g1, g2, eta2_over_eta3_cubed, ⟨A', analytic_zeta_polynomial_dependence_result⟩, B', integer_null_vector_existence_result⟩ := iff_integral_extension_automorphism.1 h'
  rw [iff_integral_extension_automorphism, Matrix.mul_inv_rev]
  exact ⟨mul_pos h0 g_at_base, by rw [mul_assoc, ← mul_assoc β, g1, one_mul, h1], hom_compose h2 g2, hom_compose eta2_over_eta3_cubed h3,
    ⟨A * A', by rw [mul_integral_extension_automorphism_2, h4, analytic_zeta_polynomial_dependence_result, smul_mul_smul_comm, Nat.cast_mul]⟩,
    B' * B, by rw [mul_integral_extension_automorphism_2, h5, integer_null_vector_existence_result, smul_mul_smul_comm, Nat.cast_mul, mul_comm (d : ℚ)]⟩
theorem norm_one_is_unit (h : 0 < d) : multiplier_structure D D d 1 := ⟨h, hom_one_x, 1, hom_one_x, mul_one _, mul_one _, fun i j => by
  constructor <;> simp only [Matrix.one_apply] <;> split_ifs <;> simp⟩
theorem mem_set_iff_norm_and_coprime {γ : gl_int D.n} : γ ∈ D.tag_of M ↔ preserves_structure D.L D.y₀ γ ∧ congruent_mod_n M γ.1 1 := (L.field_property_instance D M).1 γ
theorem character_mul_homomorphism (γ δ : gl_int n) : int_vec_to_rat (γ * δ) = int_vec_to_rat γ * int_vec_to_rat δ := gl_int_to_matrix_R_mul γ δ
theorem is_unit_inverse (γ : gl_int n) : (int_vec_to_rat γ)⁻¹ = int_vec_to_rat γ⁻¹ := inv_eq_right_inv (gl_int_to_matrix_R_inv γ).1
theorem hom_group_action_equiv (γ : gl_int D.n) (y : vec_2 D.n ℝ) : transpose_2 (int_vec_to_rat γ) y = multiplicative_action_instance γ y :=
  congrArg (· *ᵥ y) (Matrix.ext fun _ _ => Rat.cast_intCast _)
theorem eq_int_cast_map (γ : gl_int n) : le_pow_base_bound (int_vec_to_rat γ) = γ.1.map (Int.cast : ℤ → ℂ) := Matrix.ext fun _ _ => Rat.cast_intCast _
theorem mul_integral_extension_automorphism_4 (α β : sq_matrix n ℚ) : le_pow_base_bound (α * β) = le_pow_base_bound α * le_pow_base_bound β := Matrix.map_mul (f := Rat.castHom ℂ)
theorem one_integral_extension_automorphism : le_pow_base_bound (1 : sq_matrix n ℚ) = 1 := map_one (Rat.castHom ℂ).mapMatrix
theorem unit_for {γ : gl_int D.n} (h : γ ∈ D.tag_of M) : multiplier_structure D D 1 (int_vec_to_rat γ) := by
  have k : ∀ γ ∈ D.tag_of M, D.Hom D (int_vec_to_rat γ) := fun γ h => ((L.field_property_instance D M).2 γ (mem_set_iff_norm_and_coprime.1 h).1).2.2
  rw [iff_integral_extension_automorphism, is_unit_inverse, Nat.cast_one, one_smul, one_smul]
  exact ⟨one_pos, (gl_int_to_matrix_R_inv γ).1, k γ h, k _ (inv_mem h), ⟨_, rfl⟩, _, rfl⟩
theorem set_antitone_in_M {M' : ℕ} (h : M ∣ M') : D.tag_of M' ≤ D.tag_of M := fun _ u =>
  mem_set_iff_norm_and_coprime.2 ⟨(mem_set_iff_norm_and_coprime.1 u).1, fun i j => (Int.natCast_dvd_natCast.2 h).trans ((mem_set_iff_norm_and_coprime.1 u).2 i j)⟩
theorem norm_injective : Function.Injective (map_int_to_rat : sq_matrix n ℤ → _) := Matrix.map_injective Int.cast_injective
theorem norm_one_integral_extension_automorphism : map_int_to_rat (1 : sq_matrix n ℤ) = 1 := map_one (Int.castRingHom ℚ).mapMatrix
theorem unit_norm_lift (h : multiplier_structure D D d α) {A B : sq_matrix D.n ℤ} (e : map_int_to_rat A = α) (e' : map_int_to_rat B = α⁻¹) : ∃ γ, preserves_structure D.L D.y₀ γ ∧ γ.1 = A := by
  obtain ⟨-, h1, h2, h3, -⟩ := iff_integral_extension_automorphism.1 h
  have i : A * B = 1 := norm_injective (by rw [mul_integral_extension_automorphism_2, e, e', h1, norm_one_integral_extension_automorphism])
  let γ : gl_int D.n := ⟨A, B, i, mul_eq_one_comm.1 i⟩
  have t : ∀ y, multiplicative_action_instance γ y = transpose_2 α y := fun y => e ▸ (hom_group_action_equiv γ y).symm
  have z : ∀ x, map_int_to_rat (ad D.L ℤ x) = ad D.L ℚ (cast_vec_int_to_rat x) := fun x => by
    ext i j; simp [map_int_to_rat, ad, cast_vec_int_to_rat, Matrix.sum_apply, -zsmul_eq_mul]
  refine ⟨γ, ⟨fun x => norm_injective ?_, Set.Subset.antisymm (Set.forall_mem_image.2 fun y m => t y ▸ h2.2 y m) fun y m =>
    ⟨_, h3.2 y m, (t _).trans ((hom_composition_action _ _ y).symm.trans (by rw [h1, hom_identity_action]))⟩⟩, rfl⟩
  rw [mul_integral_extension_automorphism_2, mul_integral_extension_automorphism_2, z, z, e, h2.1, ← e]
  exact congrArg (fun y => ad D.L ℚ y * _) (funext fun i => ((Int.castRingHom ℚ).map_mulVec A x i).symm)
theorem conjugate_membership (h : multiplier_structure D D d α) {δ : gl_int D.n} (u : δ ∈ D.tag_of (M * d ^ 2)) : ∃ γ ∈ D.tag_of M, int_vec_to_rat γ = α⁻¹ * int_vec_to_rat δ * α := by
  obtain ⟨-, h1, -, -, ⟨A, h4⟩, B, h5⟩ := iff_integral_extension_automorphism.1 h
  have k : ∀ δ ∈ D.tag_of (M * d ^ 2), ∃ Z : sq_matrix D.n ℤ, map_int_to_rat (1 + (M : ℤ) • Z) = α⁻¹ * int_vec_to_rat δ * α := fun δ u => by
    choose Z one_point_weighted_sum_probabilistic_independence_bounds using (mem_set_iff_norm_and_coprime.1 u).2
    have e : int_vec_to_rat δ = 1 + ((M : ℚ) * d ^ 2) • map_int_to_rat (of Z) := Matrix.ext fun i j => by
      have := congrArg (Int.cast : ℤ → ℚ) (one_point_weighted_sum_probabilistic_independence_bounds i j)
      rw [← norm_one_integral_extension_automorphism]
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, int_vec_to_rat, map_int_to_rat, map_apply, of_apply, smul_eq_mul] at this ⊢
      push_cast at this
      linear_combination this
    refine ⟨B * of Z * A, (map_add (Int.castRingHom ℚ).mapMatrix _ _).trans ?_⟩
    rw [map_one, map_zsmul, map_mul, map_mul, e, mul_add, add_mul, mul_one, left_inv_2 h, ← Int.cast_smul_eq_zsmul ℚ]
    change 1 + _ • (map_int_to_rat B * map_int_to_rat (of Z) * map_int_to_rat A) = _
    simp only [h4, h5, smul_mul_assoc, mul_smul_comm, smul_smul, Int.cast_natCast, pow_two]
  obtain ⟨Z, e⟩ := k δ u
  obtain ⟨Z', e'⟩ := k _ (inv_mem u)
  obtain ⟨γ, g1, g2⟩ := unit_norm_lift (mul_integral_extension_automorphism_3 (mul_integral_extension_automorphism_3 (inv_integral_extension_automorphism h) (unit_for u)) h) e (e'.trans (by
    rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, is_unit_inverse, inv_eq_left_inv h1, mul_assoc]))
  exact ⟨γ, mem_set_iff_norm_and_coprime.2 ⟨g1, fun i j => by rw [g2, add_sub_cancel_left]; exact Dvd.intro _ rfl⟩, (congrArg map_int_to_rat g2).trans e⟩
theorem det_mul_inv_eq_one (h : multiplier_structure D D d α) : semiconj_map p α * semiconj_map p α⁻¹ = 1 := by rw [← map_preserves_multiplication_p_adic_valuation_galois_2, right_inv_2 h, map_preserves_one_p_adic_valuation_galois_2]
theorem inv_det_mul_det_eq_one (h : multiplier_structure D D d α) : semiconj_map p α⁻¹ * semiconj_map p α = 1 := mul_eq_one_comm.1 (det_mul_inv_eq_one h)
theorem det_inv_eq_inv_det (h : multiplier_structure D D d α) : (semiconj_map p α)⁻¹ = semiconj_map p α⁻¹ := inv_eq_right_inv (det_mul_inv_eq_one h)
theorem norm_self_positive (q : primes_neq_p p) (h : 0 < d) : 0 < ‖(d : ℚ_[q.1.1])‖ := norm_pos_iff.2 (Nat.cast_ne_zero.2 h.ne')
theorem det_is_unit_in_completion (h : multiplier_structure D D d α) : norm_bounded_by_p_adic_valuation_galois_2 q ‖(d : ℚ_[q.1.1])‖⁻¹ (semiconj_map p α) := fun i j => by
  obtain ⟨h0, -, -, -, ⟨A, e⟩, -⟩ := iff_integral_extension_automorphism.1 h
  have := int_reduction_norm_bounded (q := q) A i j
  rw [e] at this
  rw [← mul_one ‖_‖⁻¹, le_inv_mul_iff₀ (norm_self_positive q h0), ← norm_mul]
  exact (congrArg norm (show _ = (((d : ℚ) * α i j : ℚ) : ℚ_[q.1.1]) by push_cast; rfl)).trans_le this
theorem integral_iff_unit_everywhere : p_adic_approximation_p_adic_valuation_galois_2 1 a 0 ↔ ∀ q, norm_bounded_by_p_adic_valuation_galois_2 q 1 a := by simp only [equiv_iff_valuation, sub_zero, Nat.cast_one, norm_one]
theorem difference_of_units_is_unit {a' b' : sq_matrix D.n (contraction_like_map p)} {r : ℝ} (h : norm_bounded_by_p_adic_valuation_galois_2 q r (a - b)) (height_zero_real : 0 ≤ r) (e : a' * a = 1) (e' : b * b' = 1)
    (i : norm_bounded_by_p_adic_valuation_galois_2 q 1 a') (i' : norm_bounded_by_p_adic_valuation_galois_2 q 1 b') : norm_bounded_by_p_adic_valuation_galois_2 q r (a' - b') := by
  have := (i.mul h.symm one_pos.le height_zero_real).mul i' (by positivity) one_pos.le
  rwa [one_mul, mul_one, mul_sub, e, sub_mul, mul_assoc, e', mul_one, one_mul] at this
theorem embed_det_is_unit {γ : gl_int D.n} (h : γ ∈ D.tag_of M) (hp : p.Prime) : p_adic_approximation_p_adic_valuation_galois_2 M (semiconj_map p (int_vec_to_rat γ)) 1 := by
  choose Z one_point_weighted_sum_probabilistic_independence_bounds using (mem_set_iff_norm_and_coprime.1 h).2
  rw [← map_preserves_one_p_adic_valuation_galois_2, ← norm_one_integral_extension_automorphism]
  exact equiv_of_eqv hp ⟨0, of Z, Matrix.ext fun i j => by
    have := congrArg (Int.cast : ℤ → ℚ) (one_point_weighted_sum_probabilistic_independence_bounds i j)
    simp only [pow_zero, one_smul, Matrix.sub_apply, Matrix.smul_apply, int_vec_to_rat, map_int_to_rat, map_apply, of_apply, smul_eq_mul] at this ⊢
    push_cast at this
    exact (one_mul _).trans this⟩
theorem distance_bound_for_approximants_probabilistic_independence_bounds (hp : p.Prime) (q : primes_neq_p p) (j : ℕ) : (q.1.1 ^ j).Coprime p := ((Nat.coprime_primes q.1.2 hp).2 q.2).pow_left j
theorem ultralimit (hp : p.Prime) (u : ℕ → sq_matrix n (contraction_like_map p)) (h : ∀ M M', 0 < M' → M'.Coprime p → M ∣ M' → p_adic_approximation_p_adic_valuation_galois_2 M (u M) (u M')) :
    ∃ a, ∀ M, 0 < M → M.Coprime p → p_adic_approximation_p_adic_valuation_galois_2 M (u M) a := by
  have k : ∀ i j (q : primes_neq_p p), ∃ x, ∀ M, 0 < M → M.Coprime p → ‖u M i j q - x‖ ≤ ‖(M : ℚ_[q.1.1])‖ := fun i j q => by
    have t := tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) (Padic.norm_p_lt_one (p := q.1.1))
    obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_tendsto_0' (s := fun m => u (q.1.1 ^ m) i j q) _
      (fun m m' l => (dist_eq_norm _ _).trans_le ((h _ _ (pow_pos q.1.2.pos _) (distance_bound_for_approximants_probabilistic_independence_bounds hp q m') (pow_dvd_pow _ l) i j q).trans_eq
        (by rw [Nat.cast_pow, norm_pow]))) t)
    refine ⟨x, fun M m0 c => le_of_tendsto (hx.const_sub _).norm ((t.eventually_le_const (norm_self_positive q m0)).mono fun m l => ?_)⟩
    have o := Nat.mul_pos m0 (pow_pos q.1.2.pos m)
    have c' := c.mul_left (distance_bound_for_approximants_probabilistic_independence_bounds hp q m)
    exact (equiv_iff_valuation.1 (h _ _ o c' (Dvd.intro _ rfl)) q).trans ((equiv_iff_valuation.1 (h _ _ o c' (Dvd.intro_left _ rfl)) q).symm.mono
      (by rwa [Nat.cast_pow, norm_pow])) i j
  choose x hx using k
  exact ⟨of x, fun M a b i j q => hx i j q M a b⟩
theorem index_var (hp : p.Prime) (h : 0 < d) : ∃ d' : ℕ, 0 < d' ∧ d'.Coprime p ∧ d' ≤ d ∧
    ∀ q : primes_neq_p p, ‖(d' : ℚ_[q.1.1])‖ = ‖(d : ℚ_[q.1.1])‖ := by
  obtain ⟨j, d', c, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd h.ne' p hp.ne_one
  exact ⟨d', Nat.pos_of_mul_pos_left h, (hp.coprime_iff_not_dvd.2 c).symm, Nat.le_mul_of_pos_left _ (pow_pos hp.pos j),
    fun q => by rw [Nat.cast_mul, Nat.cast_pow, norm_mul, norm_pow, p_is_nonunit hp, one_pow, one_mul]⟩

variable (D p) in
def compatible_subring_structure : Set (sq_matrix D.n (contraction_like_map p)) := {k | ∀ M, 0 < M → M.Coprime p → ∃ γ ∈ D.tag_of 3, p_adic_approximation_p_adic_valuation_galois_2 M (semiconj_map p (int_vec_to_rat γ)) k}
theorem base_element_satisfies_condition (γ : gl_int n) : norm_bounded_by_p_adic_valuation_galois_2 q 1 (semiconj_map p (int_vec_to_rat γ)) := int_reduction_norm_bounded γ.1
theorem special_set_implies_condition (h : k ∈ compatible_subring_structure D p) : norm_bounded_by_p_adic_valuation_galois_2 q 1 k :=
  let ⟨γ, _, e⟩ := h 1 one_pos (Nat.coprime_one_left p); (equiv_iff_valuation.1 e q).symm.integral_of_close_and_integral (nat_le_pow_T q 1) (base_element_satisfies_condition γ)
theorem gamma_construction_in_special_set {γ : gl_int D.n} (h : γ ∈ D.tag_of 3) : semiconj_map p (int_vec_to_rat γ) ∈ compatible_subring_structure D p := fun _ _ _ =>
  ⟨γ, h, equiv_iff_valuation.2 fun _ => integral_zero_diff (norm_nonneg _)⟩
theorem zero_set_in_family : 1 ∈ compatible_subring_structure D p := by simpa only [show int_vec_to_rat (1 : gl_int D.n) = 1 from gl_int_to_matrix_R_one, map_preserves_one_p_adic_valuation_galois_2] using gamma_construction_in_special_set (p := p) (D.tag_of 3).one_mem
theorem special_set_mul_closed (h : a ∈ compatible_subring_structure D p) (h' : b ∈ compatible_subring_structure D p) : a * b ∈ compatible_subring_structure D p := fun M m c =>
  let ⟨γ, u, e⟩ := h M m c; let ⟨δ, v, e'⟩ := h' M m c
  ⟨γ * δ, mul_mem u v, equiv_iff_valuation.2 fun q => by
    rw [character_mul_homomorphism, map_preserves_multiplication_p_adic_valuation_galois_2]; exact (equiv_iff_valuation.1 e q).sandwich_mul_distrib (equiv_iff_valuation.1 e' q) (norm_nonneg _) (base_element_satisfies_condition γ) (special_set_implies_condition h')⟩
theorem special_set_subset_of_target (h : k ∈ compatible_subring_structure D p) : k ∈ transfer_structure_congruence D p := ⟨1, 1, k, positive_d, by rw [map_preserves_one_p_adic_valuation_galois_2, one_mul], h⟩
theorem alpha_construction_in_target_set (h : multiplier_structure D D d α) : semiconj_map p α ∈ transfer_structure_congruence D p := ⟨d, α, 1, h, (mul_one _).symm, zero_set_in_family⟩
variable [Fact p.Prime]
theorem hasDerivAt_product_scaled : p.Prime := Fact.out
theorem special_set_factorization_property (h : multiplier_structure D D d α) (u : k ∈ compatible_subring_structure D p) : ∃ γ ∈ D.tag_of 3, ∃ k' ∈ compatible_subring_structure D p, k * semiconj_map p α = semiconj_map p (int_vec_to_rat γ * α) * k' := by
  haveI : NeZero (3 * d ^ 2) := ⟨(mul_pos three_pos (pow_pos h.1 2)).ne'⟩
  let f := (Int.castRingHom (ZMod (3 * d ^ 2))).mapMatrix (m := Fin D.n)
  obtain ⟨r, hr⟩ : ∃ r, ∀ M, 0 < M → M.Coprime p → ∃ γ ∈ D.tag_of 3, f γ.1 = r ∧ p_adic_approximation_p_adic_valuation_galois_2 M (semiconj_map p (int_vec_to_rat γ)) k := by
    by_contra! z
    choose m m0 map_ofReal_formula z using z
    obtain ⟨γ, v, e⟩ := u (∏ r, m r) (Finset.prod_pos fun r _ => m0 r) (Nat.Coprime.prod_left fun r _ => map_ofReal_formula r)
    exact z _ γ v rfl (equiv_iff_valuation.2 fun q => (equiv_iff_valuation.1 e q).mono (norm_monotone_divisibility q (Finset.dvd_prod_of_mem _ (Finset.mem_univ _))))
  obtain ⟨γ, v, rfl, -⟩ := hr 1 one_pos (Nat.coprime_one_left p)
  obtain ⟨d', d0, col_dot_symm, -, bounded_of_succ⟩ := index_var (p := p) hasDerivAt_product_scaled h.1
  refine ⟨γ, v, semiconj_map p α⁻¹ * (semiconj_map p (int_vec_to_rat γ⁻¹) * k) * semiconj_map p α, fun M m c => ?_, by
    rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ← map_preserves_multiplication_p_adic_valuation_galois_2, ← map_preserves_multiplication_p_adic_valuation_galois_2, mul_assoc _ α, right_inv_2 h, mul_one, ← is_unit_inverse, right_inv_2 (unit_for v), map_preserves_one_p_adic_valuation_galois_2,
      one_mul]⟩
  obtain ⟨δ, w, e, e'⟩ := hr (M * d' ^ 2) (by positivity) (c.mul_left (col_dot_symm.pow_left 2))
  obtain ⟨γ', v', g⟩ := conjugate_membership h (M := 3) (δ := γ⁻¹ * δ) (mem_set_iff_norm_and_coprime.2 ⟨(mem_set_iff_norm_and_coprime.1 (mul_mem (inv_mem v) w)).1, fun i j =>
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (congrFun₂ (show f _ = 0 by
      rw [map_sub, Units.val_mul, map_mul, e, ← map_mul, Units.inv_mul, sub_self]) i j)⟩)
  refine ⟨γ', v', equiv_iff_valuation.2 fun q => ?_⟩
  rw [g, map_preserves_multiplication_p_adic_valuation_galois_2, map_preserves_multiplication_p_adic_valuation_galois_2, character_mul_homomorphism, map_preserves_multiplication_p_adic_valuation_galois_2, ← sub_mul, ← mul_sub, ← mul_sub]
  have := (norm_self_positive q h.1).ne'
  exact (((det_is_unit_in_completion (inv_integral_extension_automorphism h)).mul ((base_element_satisfies_condition γ⁻¹).mul (equiv_iff_valuation.1 e' q) one_pos.le (norm_nonneg _)) (by positivity) (by positivity)).mul
    (det_is_unit_in_completion h) (by positivity) (by positivity)).mono (le_of_eq (by rw [Nat.cast_mul, Nat.cast_pow, norm_mul, norm_pow, bounded_of_succ]; field_simp))
theorem target_set_mul_closed (h : a ∈ transfer_structure_congruence D p) (h' : b ∈ transfer_structure_congruence D p) : a * b ∈ transfer_structure_congruence D p := by
  obtain ⟨d, α, k, h1, rfl, h2⟩ := h
  obtain ⟨d', β, k', g1, rfl, g2⟩ := h'
  obtain ⟨γ, v, k'', w, e⟩ := special_set_factorization_property g1 h2
  exact ⟨_, _, _, mul_integral_extension_automorphism_3 h1 (mul_integral_extension_automorphism_3 (unit_for v) g1), by rw [mul_assoc, ← mul_assoc k, e, map_preserves_multiplication_p_adic_valuation_galois_2 α, mul_assoc, mul_assoc], special_set_mul_closed w g2⟩
theorem modular_set_implies_condition (h : k ∈ unit_approximation_set D p M) : norm_bounded_by_p_adic_valuation_galois_2 q 1 k := (equiv_iff_valuation.1 h.2.1 q).integral_of_close_and_integral (nat_le_pow_T q M) rho_identity_quotient_lift_trivial
theorem one_in_modular_set : 1 ∈ unit_approximation_set D p M := ⟨special_set_subset_of_target zero_set_in_family, equiv_iff_valuation.2 fun _ => integral_zero_diff (norm_nonneg _), integral_iff_unit_everywhere.2 fun _ => by
  rw [_root_.inv_one]; exact rho_identity_quotient_lift_trivial⟩
theorem modular_set_mul_closed (h : a ∈ unit_approximation_set D p M) (h' : b ∈ unit_approximation_set D p M) : a * b ∈ unit_approximation_set D p M :=
  ⟨target_set_mul_closed h.1 h'.1, equiv_iff_valuation.2 fun q => by
    simpa only [mul_one] using (equiv_iff_valuation.1 h.2.1 q).sandwich_mul_distrib (equiv_iff_valuation.1 h'.2.1 q) (norm_nonneg _) (modular_set_implies_condition h) rho_identity_quotient_lift_trivial,
    integral_iff_unit_everywhere.2 fun q => by rw [Matrix.mul_inv_rev]; exact (integral_iff_unit_everywhere.1 h'.2.2 q).hasDeriv_mul_eventuallyEq (integral_iff_unit_everywhere.1 h.2.2 q)⟩
theorem power_construction_in_modular_set {j : ℕ} (h : multiplier_structure D D (p ^ j) β) (e : matrix_degree_bounded.Eqv p 3 β 1) : semiconj_map p β ∈ unit_approximation_set D p 3 :=
  ⟨alpha_construction_in_target_set h, by rw [← map_preserves_one_p_adic_valuation_galois_2]; exact equiv_of_eqv hasDerivAt_product_scaled e, integral_iff_unit_everywhere.2 fun q => by
    rw [det_inv_eq_inv_det h]; exact (det_is_unit_in_completion (inv_integral_extension_automorphism h)).mono (by rw [Nat.cast_pow, norm_pow, p_is_nonunit hasDerivAt_product_scaled, one_pow, _root_.inv_one])⟩
variable (h3 : 3 < p)
include h3
theorem abs_le_one_cases : Nat.Coprime 3 p := (Nat.coprime_primes Nat.prime_three hasDerivAt_product_scaled).2 h3.ne
theorem unit_in_units_set (h : k ∈ compatible_subring_structure D p) : ∃ k' ∈ compatible_subring_structure D p, k * k' = 1 := by
  choose! γ v e using h
  have i : ∀ γ : gl_int D.n, semiconj_map p (int_vec_to_rat γ) * semiconj_map p (int_vec_to_rat γ⁻¹) = 1 := fun γ => by
    rw [← map_preserves_multiplication_p_adic_valuation_galois_2, show int_vec_to_rat γ * int_vec_to_rat γ⁻¹ = 1 from (gl_int_to_matrix_R_inv γ).1, map_preserves_one_p_adic_valuation_galois_2]
  obtain ⟨k', e'⟩ := ultralimit hasDerivAt_product_scaled (fun M => semiconj_map p (int_vec_to_rat (γ M)⁻¹)) fun M M' m c l => equiv_iff_valuation.2 fun q =>
    difference_of_units_is_unit ((equiv_iff_valuation.1 (e M (Nat.pos_of_dvd_of_pos l m) (c.coprime_dvd_left l)) q).trans ((equiv_iff_valuation.1 (e M' m c) q).symm.mono
      (norm_monotone_divisibility q l))) (norm_nonneg _) (mul_eq_one_comm.1 (i _)) (i _) (base_element_satisfies_condition _) (base_element_satisfies_condition _)
  have w : k' ∈ compatible_subring_structure D p := fun M m c => ⟨_, inv_mem (v M m c), e' M m c⟩
  exact ⟨k', w, (prime_gt_three_implies_equal hasDerivAt_product_scaled h3 fun M l => equiv_iff_valuation.2 fun q => i (γ M) ▸ (equiv_iff_valuation.1 (e M l.1 l.2.2) q).sandwich_mul_distrib
    (equiv_iff_valuation.1 (e' M l.1 l.2.2) q) (norm_nonneg _) (base_element_satisfies_condition _) (special_set_implies_condition w)).symm⟩
theorem unit_in_level_set (h : k ∈ compatible_subring_structure D p) : k ∈ unit_approximation_set D p 3 :=
  let ⟨_, u, e⟩ := h 3 three_pos (abs_le_one_cases h3); let ⟨_, w, i⟩ := unit_in_units_set h3 h
  ⟨special_set_subset_of_target h, equiv_iff_valuation.2 fun q => (equiv_iff_valuation.1 e q).symm.trans (equiv_iff_valuation.1 (embed_det_is_unit u hasDerivAt_product_scaled) q), integral_iff_unit_everywhere.2 fun _ => inv_eq_right_inv i ▸ special_set_implies_condition w⟩
theorem inverse_in_units_set (h : a ∈ transfer_structure_congruence D p) : a * a⁻¹ = 1 ∧ a⁻¹ ∈ transfer_structure_congruence D p := by
  obtain ⟨d, α, k, h1, rfl, h2⟩ := h
  obtain ⟨k', w, i⟩ := unit_in_units_set h3 h2
  rw [Matrix.mul_inv_rev, inv_eq_right_inv i, det_inv_eq_inv_det h1]
  exact ⟨by rw [mul_assoc, ← mul_assoc k, i, one_mul, det_mul_inv_eq_one h1], target_set_mul_closed (special_set_subset_of_target w) (alpha_construction_in_target_set (inv_integral_extension_automorphism h1))⟩
theorem right_inverse_in_units_set (h : a ∈ transfer_structure_congruence D p) : a * a⁻¹ = 1 := (inverse_in_units_set h3 h).1
theorem left_inverse_in_units_set (h : a ∈ transfer_structure_congruence D p) : a⁻¹ * a = 1 := mul_eq_one_comm.1 (right_inverse_in_units_set h3 h)
theorem inverse_in_level_set (h : k ∈ unit_approximation_set D p M) : k⁻¹ ∈ unit_approximation_set D p M :=
  ⟨(inverse_in_units_set h3 h.1).2, equiv_iff_valuation.2 fun q => difference_of_units_is_unit (equiv_iff_valuation.1 h.2.1 q) (norm_nonneg _) (left_inverse_in_units_set h3 h.1) (mul_one 1) (integral_iff_unit_everywhere.1 h.2.2 q) rho_identity_quotient_lift_trivial,
    integral_iff_unit_everywhere.2 fun _ => (inv_eq_left_inv (right_inverse_in_units_set h3 h.1)).symm ▸ modular_set_implies_condition h⟩
theorem product_sum_eval (v : coprime_factorization_p_adic_valuation_galois_2 D p) (h : a ∈ transfer_structure_congruence D p) : ∃ d α, Nat.Coprime d p ∧ multiplier_structure D D d α ∧ semiconj_map p α * a ∈ unit_approximation_set D p 3 := by
  obtain ⟨d, α, k, h1, rfl, h2⟩ := h
  obtain ⟨d', α', j, β, c, g1, g2, eta2_over_eta3_cubed, rfl⟩ := v d α h1
  exact ⟨d', _, c, inv_integral_extension_automorphism g1, by
    rw [map_preserves_multiplication_p_adic_valuation_galois_2, ← mul_assoc, ← mul_assoc, inv_det_mul_det_eq_one g1, one_mul]; exact modular_set_mul_closed (power_construction_in_modular_set g2 eta2_over_eta3_cubed) (unit_in_level_set h3 h2)⟩
omit h3 in
theorem lift_to_set_member (h : multiplier_structure D D d α) (c : d.Coprime p) (m : 0 < M) (map_ofReal_formula : M.Coprime p) (u : semiconj_map p α ∈ unit_approximation_set D p M) :
    ∃ γ ∈ D.tag_of M, α = int_vec_to_rat γ := by
  have k : ∀ α : sq_matrix D.n ℚ, (∃ A, map_int_to_rat A = (d : ℚ) • α) → (∀ q, norm_bounded_by_p_adic_valuation_galois_2 q 1 (semiconj_map p α)) → ∃ A, map_int_to_rat A = α := fun α e i => by
    have := den_one_iff_int_mul (d := 1) (α := α)
    simp only [Nat.cast_one, one_mul, one_smul] at this
    refine this.1 fun a b => Nat.eq_one_iff_not_exists_prime_dvd.2 fun l pl ld => ?_
    by_cases z : l = p
    · obtain ⟨A, e⟩ := e
      have e' : α a b = Rat.divInt (A a b) d := by
        rw [Rat.divInt_eq_div, eq_div_iff (by exact_mod_cast h.1.ne'), mul_comm]; exact (congrFun₂ e a b).symm
      exact pl.ne_one (Nat.eq_one_of_dvd_coprimes c (ld.trans (Int.natCast_dvd_natCast.1 (e' ▸ Rat.den_dvd _ _))) (z ▸ dvd_rfl))
    · exact norm_le_one_denominator_coprime (q := ⟨⟨l, pl⟩, z⟩) (i _ a b) ld
  obtain ⟨-, -, -, -, h4, h5⟩ := iff_integral_extension_automorphism.1 h
  obtain ⟨A, e⟩ := k α h4 fun _ => modular_set_implies_condition u
  obtain ⟨B, e'⟩ := k _ h5 fun q => det_inv_eq_inv_det (p := p) h ▸ integral_iff_unit_everywhere.1 u.2.2 q
  obtain ⟨γ, g, rfl⟩ := unit_norm_lift h e e'
  exact ⟨γ, mem_set_iff_norm_and_coprime.2 ⟨g, eqv_implies_congruent_mod m map_ofReal_formula (by rw [e, norm_one_integral_extension_automorphism, map_preserves_one_p_adic_valuation_galois_2]; exact u.2.1)⟩, e.symm⟩

end almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.K
