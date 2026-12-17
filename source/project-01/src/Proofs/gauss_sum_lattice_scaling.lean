import Proofs.lie_module_zeta_dependence
import Proofs.posdef_trace_closure

set_option autoImplicit false
noncomputable section
namespace matrix_quadratic_form_bounds.matrix_bound_from_data
open Matrix Complex bilinear_form_shift_operator
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

abbrev decode_index (N : ℕ) : real_matrix g ℤ →+* real_matrix g (ZMod N) := (Int.castRingHom (ZMod N)).mapMatrix

theorem equiv_iff_mod_n_matrix_eq {N : ℕ} {A B : real_matrix g ℤ} : matrix_quadratic_form_bounds.approx_mod_integer N A B ↔ decode_index N A = decode_index N B := by
  rw [← Matrix.ext_iff]
  exact forall₂_congr fun i j => dvd_sub_comm.trans (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ N).symm

theorem rel_dvd_of_dvd {N N' : ℕ} {A B : real_matrix g ℤ} (d : N ∣ N') (h : matrix_quadratic_form_bounds.approx_mod_integer N' A B) : matrix_quadratic_form_bounds.approx_mod_integer N A B :=
  fun i j => (Int.natCast_dvd_natCast.2 d).trans (h i j)

theorem ex_power_rule_gaussian_sum_period_domain (k : ℤ) (z : ℂ) : ex (k / z) = ex (1 / z) ^ k := by
  rw [ex, ex, ← exp_int_mul]
  congr 1
  ring

theorem gauss_sum_quadratic_form_identity (E : real_matrix g ℤ) (N : ℕ) (a b : fin_g_coproduct g → ℤ) :
    e_anticommutation (sigma_ratio E (adjugate_matrix_from_b N a) (adjugate_matrix_from_b N b) / 2) = ex (1 / (2 * N ^ 2 : ℕ)) ^ (a ⬝ᵥ E *ᵥ b) := by
  have : sigma_ratio E (adjugate_matrix_from_b N a) (adjugate_matrix_from_b N b) = (a ⬝ᵥ E *ᵥ b : ℤ) / N ^ 2 := by
    simp only [sigma_ratio, adjugate_matrix_from_b, dotProduct, mulVec, map_apply, Int.cast_sum, Int.cast_mul, Finset.mul_sum, Finset.sum_div]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [← ex_power_rule_gaussian_sum_period_domain, this, e_anticommutation, ex]
  congr 2
  push_cast
  ring

theorem one_zero_id (E : real_matrix g ℤ) (N : ℕ) (θ : (fin_g_coproduct g → ℝ) → ℂ) : periodicity_data_structure E (adjugate_matrix_from_b N 0) θ = θ := by
  ext p
  simp [periodicity_data_structure, show adjugate_matrix_from_b N (0 : fin_g_coproduct g → ℤ) = 0 from funext fun i => by simp [adjugate_matrix_from_b], sigma_ratio, e_anticommutation]

theorem gauss_sum_rational_to_lattice_scaling (d : standard_and_rational_evaluation) {τ : valuation_ring_structure g} (h : τ ∈ symm_implies g) (N : ℕ) (a : fin_g_coproduct g → ℤ) :
    (coefficient_true_branch τ fun i => (a i : ℚ) / N) = theta_series_sum_theta_series_lie_algebra τ (adjugate_matrix_from_b N a) := by
  rw [← ((d g).2 τ h).2]
  congr 1
  ext i
  simp [adjugate_matrix_from_b]

theorem gauss_sum_nat_to_lattice_scaling (d : standard_and_rational_evaluation) {τ : valuation_ring_structure g} (h : τ ∈ symm_implies g) (M : ℕ) (c : extended_index_type_sieve_bilinear_intersection_axioms g M) :
    rational_theta_series M τ c = theta_series_sum_theta_series_lie_algebra τ (adjugate_matrix_from_b M fun i => (c i : ℕ)) := by
  rw [← gauss_sum_rational_to_lattice_scaling d h, rational_theta_series]
  simp

theorem eta2_over_eta3_cubed (field_descent_valuation_3 : field_descent_valuation) (conjugate_clm : lie_lattice_transfer_property_matrix_quadratic_form_bounds) (d : standard_and_rational_evaluation) : field_torsion_bound := by
  intro g σ τ u N mk theta_nonvanishing_bound
  refine ⟨⟨?_, fun a b => ?_⟩, fun 𝔩 hl => ?_⟩
  · obtain ⟨κ, -, h⟩ := mk.val
    exact ⟨κ, 0, fun a => by rw [one_zero_id, ← gauss_sum_rational_to_lattice_scaling d mk.src, ← gauss_sum_rational_to_lattice_scaling d mk.src, h N _ (by positivity) dvd_rfl]⟩
  · obtain ⟨k, h1, h2⟩ := mk.mul (2 * N ^ 2) (by positivity)
    obtain ⟨m, hm⟩ := equiv_mod_iff_map_eq.1 h2
    have z := primitive_root_exp_one_over_n (n := 2 * N ^ 2) (by positivity)
    rw [gauss_sum_quadratic_form_identity, gauss_sum_quadratic_form_identity, map_zpow₀, h1, ex_power_rule_gaussian_sum_period_domain, ← _root_.zpow_mul, ← vecMul_transpose (u _) a, ← dotProduct_mulVec,
      mulVec_mulVec, mulVec_mulVec, mul_neg, neg_mul, hm, neg_add, ← smul_neg, ← smul_neg, add_mulVec, smul_mulVec,
      smul_mulVec, dotProduct_add, dotProduct_smul, dotProduct_smul, zpow_add₀ (z.ne_zero (by positivity)),
      smul_eq_mul, smul_eq_mul, _root_.zpow_mul _ (_ : ℕ), zpow_natCast, z.pow_eq_one, _root_.one_zpow, mul_one]
  · obtain ⟨coset_elem, t, mv_poly_add_coeff, fr, -, le, -⟩ := (conjugate_clm g σ τ τ u mk).2 𝔩 hl.1
    obtain rfl : coset_elem = 𝔩 := LieSubalgebra.toSubmodule_injective (Submodule.eq_of_le_of_finrank_eq
      (((field_descent_valuation_3 g coset_elem τ).2 t).2.2 𝔩 τ hl.1.1 (hl.2.2 ▸ fun x hx =>
        ⟨hx.1, Submodule.span_mono (Set.image_mono (le hl.2.1)) hx.2⟩)) fr)
    exact mv_poly_add_coeff N theta_nonvanishing_bound

theorem norm_one_eq_sum_normSq (base : base_transfer_along_lift) (a1 : field_automorphism_compatibility) (a_le_t_minus_invR_times_J_with_Q : automorphism_transitivity_and_group_action_matrix_quadratic_form_bounds) (d : standard_and_rational_evaluation) (c2 : connected_component_subgroup) : ideal_dimension_formula := by
  intro g
  refine inf_closed_under_implication (inf_and_closed_under_conjunction (base g 1 one_pos) (a1 g)) ?_
  rintro M hM ⟨⟨galois_division_valuation, 𝒯, B⟩, a1⟩ τ k σ hk hσ
  obtain ⟨τ', u, mk, l, hu, hl⟩ := a1 σ τ hk.1
  have z : IsPrimitiveRoot (ex (1 / (2 * M ^ 2))) (2 * M ^ 2) := by
    exact_mod_cast primitive_root_exp_one_over_n (n := 2 * M ^ 2) (by positivity)
  rw [hσ _ (root_of_unity_in_k hM hk.2.2.1 ((z.pow_eq_one_iff_dvd _).2 ⟨4, by ring⟩)), ex_power_rule_gaussian_sum_period_domain] at hl
  have dl := (z.zpow_eq_one_iff_dvd (l - 1)).1 (by
    rw [zpow_sub_one₀ (z.ne_zero (by positivity)), ← hl, mul_inv_cancel₀ (z.ne_zero (by positivity))])
  have u1 : matrix_quadratic_form_bounds.approx_mod_integer (2 * M ^ 2) (u (2 * M ^ 2)) 1 := by
    rw [hu, ← fromBlocks_one]
    rintro (i | i) (j | j)
    · exact (dl.mul_right ((1 : Matrix _ _ ℤ) i j)).trans (dvd_of_eq (sub_one_mul _ _))
    all_goals simp [-fromBlocks_one]
  obtain ⟨κ, kappa_witness, h⟩ := mk.val
  replace h : ∀ c, σ (rational_theta_series M τ c) = κ * rational_theta_series M τ' c := fun c => by
    have p := (c2 _ _ _ _ ((d g).2 τ' mk.tgt).1).1 M hM 0
    rw [one_zero_id] at p
    rw [gauss_sum_nat_to_lattice_scaling d hk.1, gauss_sum_nat_to_lattice_scaling d mk.tgt, ← gauss_sum_rational_to_lattice_scaling d hk.1, h M _ (by positivity) dvd_rfl, gauss_sum_rational_to_lattice_scaling d mk.tgt, ← p, ← p]
    obtain ⟨m, hm⟩ := equiv_mod_iff_map_eq.1 u1
    congr 2
    ext i
    rw [hm, add_mulVec, smul_mulVec, one_mulVec, subgroup_map, subgroup_map, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.cast_add,
      Int.cast_mul, Int.cast_natCast (2 * M ^ 2), ZMod.natCast_self, zero_mul, add_zero]
  obtain ⟨T, hT, spec_condition_a⟩ := B.chi_extended τ hk.1
  obtain ⟨c₀, hc⟩ := Finset.card_pos.1 (B.card T hT ▸ (by positivity) : 0 < T.card)
  have n0 := Finset.prod_ne_zero_iff.1 spec_condition_a c₀ hc
  have n1 := (map_ne_zero σ).2 n0
  obtain ⟨γ, hγ, rfl⟩ := B.sep τ' mk.tgt τ hk.1 ⟨κ * rational_theta_series M τ c₀ / σ (rational_theta_series M τ c₀), div_ne_zero (mul_ne_zero kappa_witness n0) n1, funext fun c => by
    have := hσ _ (hk.2.2.2 c₀ c)
    rw [boltzmann_factor, map_div₀, h c, div_eq_div_iff n1 n0] at this
    rw [Pi.smul_apply, smul_eq_mul]
    field_simp
    linear_combination -this⟩
  have congruent_implies_div := (B.poly_congruent_mod_uniformizer_implies_divisibility γ hγ).imp (rel_dvd_of_dvd (galois_division_valuation.mul_left 2)) (rel_dvd_of_dvd (galois_division_valuation.mul_left 2))
  have two_le_W3_two_pow_2 : 4 ∣ 2 * M ^ 2 := (galois_division_valuation.pow two_ne_zero).mul_left 2
  have u4 := (equiv_iff_mod_n_matrix_eq.1 (mk.zmod_cast_compatibility 4 _ (by positivity) two_le_W3_two_pow_2)).trans (equiv_iff_mod_n_matrix_eq.1 (rel_dvd_of_dvd two_le_W3_two_pow_2 u1))
  refine ⟨_, (a_le_t_minus_invR_times_J_with_Q g).1 σ _ _ _ _ _ _ mk ((a_le_t_minus_invR_times_J_with_Q g).2 γ τ' mk.tgt congruent_implies_div), ?_⟩
  simpa only [equiv_iff_mod_n_matrix_eq, map_mul, u4, map_one, mul_one] using congruent_implies_div

theorem main_assembly {R n : Type} [CommRing R] [Fintype n] [DecidableEq n] {U V x x' y y' ω : Matrix n n R} {k : ℤ}
    (hω : ω * ω = -1) (hk : Uᵀ * ω * U = k • ω) (hV : V * U = 1) (hx : U * x = x' * U) (hy : U * y = y' * U) :
    (x'ᵀ * ω * y' * ω).trace = (xᵀ * ω * y * ω).trace := by
  have hU := mul_eq_one_comm.1 hV
  obtain rfl : U * x * V = x' := by rw [hx, mul_assoc, hU, mul_one]
  obtain rfl : U * y * V = y' := by rw [hy, mul_assoc, hU, mul_one]
  have e1 : k • V = -(ω * (Uᵀ * ω)) := by
    rw [← mul_one (Uᵀ * ω), ← hU, ← mul_assoc _ U, hk, smul_mul_assoc, mul_smul_comm, ← mul_assoc, hω, neg_one_mul,
      smul_neg, neg_neg]
  have e2 : k • V * (ω * Vᵀ) = ω := by
    rw [e1, neg_mul, mul_assoc, mul_assoc, ← mul_assoc ω ω, hω, neg_one_mul, mul_neg, ← transpose_mul, hV,
      transpose_one, mul_neg, mul_one, neg_neg]
  calc _ = (Vᵀ * (xᵀ * (Uᵀ * ω * U) * y * (V * ω))).trace := by simp only [transpose_mul, mul_assoc]
    _ = (xᵀ * ω * y * (k • V * (ω * Vᵀ))).trace := by
      rw [trace_mul_comm, hk]
      simp only [mul_assoc, smul_mul_assoc, mul_smul_comm]
    _ = _ := by rw [e2]

theorem inverse_limit_construction {u u' : ℕ → real_matrix g ℤ} (zmod_cast_compatibility : ∀ N N', 0 < N' → N ∣ N' → matrix_quadratic_form_bounds.approx_mod_integer N (u N) (u N'))
    (term_inv : ∀ N, 0 < N → matrix_quadratic_form_bounds.approx_mod_integer N (u' N * u N) 1) {ψ : real_matrix g ℤ} {φ : real_matrix g ℚ} (h : shift_invariant_data u u (int_to_rat_matrix ψ) φ) :
    ∃ ψ', int_to_rat_matrix ψ' = φ ∧ ∀ N, 0 < N → matrix_quadratic_form_bounds.approx_mod_integer N (u N * ψ) (ψ' * u N) := by
  obtain ⟨D, A, B, norm_quotient_bound, hA, hB, h⟩ := h
  obtain rfl : A = (D : ℤ) • ψ := int_to_rat_matrix_injective (hA.trans (int_to_rat_matrix_smul D ψ).symm)
  obtain ⟨m, rfl⟩ : ∃ m, B = (D : ℤ) • m := by
    have a := equiv_iff_mod_n_matrix_eq.1 (h D norm_quotient_bound)
    have b := mul_eq_one_comm.1 ((map_mul _ _ _).symm.trans ((equiv_iff_mod_n_matrix_eq.1 (term_inv D norm_quotient_bound)).trans (map_one _)))
    have c : decode_index D ((D : ℤ) • ψ) = decode_index D 0 := equiv_iff_mod_n_matrix_eq.1 (equiv_mod_iff_map_eq.2 ⟨ψ, (zero_add _).symm⟩)
    rw [map_mul, map_mul, c, map_zero, mul_zero] at a
    simpa using equiv_mod_iff_map_eq.1 (equiv_iff_mod_n_matrix_eq.2 (show decode_index D B = decode_index D 0 by
      rw [← mul_one (decode_index D B), ← b, ← mul_assoc, ← a, zero_mul, map_zero]))
  refine ⟨m, smul_right_injective _ (show (D : ℚ) ≠ 0 by positivity) ((int_to_rat_matrix_smul D m).symm.trans hB), fun N theta_nonvanishing_bound => ?_⟩
  rw [equiv_iff_mod_n_matrix_eq, map_mul, map_mul, equiv_iff_mod_n_matrix_eq.1 (zmod_cast_compatibility N (D * N) (by positivity) (dvd_mul_left _ _)), ← map_mul, ← map_mul,
    ← equiv_iff_mod_n_matrix_eq]
  intro i j
  have := h (D * N) (by positivity) i j
  rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, Nat.cast_mul] at this
  exact (mul_dvd_mul_iff_left (by positivity)).1 this

theorem negative_trace_positive_definite (l1 : inverse_sq_list) {τ : valuation_ring_structure g} (h : τ ∈ symm_implies g) {x : real_matrix g ℤ} (c : cast_to_complex τ * rational_to_real_matrix (int_matrix_to_rat_bilinear_form_shift_operator x) = rational_to_real_matrix (int_matrix_to_rat_bilinear_form_shift_operator x) * cast_to_complex τ)
    (hx : x ≠ 0) : 0 < -(xᵀ * J _ ℤ * x * J _ ℤ).trace := by
  obtain ⟨sq, -, p, -⟩ := (l1 g).1 τ h
  have := posDef_trace_product_positive p p.inv fun h : rational_to_real_matrix (int_matrix_to_rat_bilinear_form_shift_operator x) = 0 => hx (int_to_rat_matrix_injective (rat_to_real_matrix_injective_bilinear_form_shift_operator (h.trans (map_zero (rat_matrix_to_real_matrix.comp int_matrix_to_rat_matrix_bilinear_form_shift_operator)).symm)))
  have iq : (neg_j_times_tau τ)⁻¹ = -(cast_to_complex τ * J _ ℝ) := inv_eq_right_inv (by
    rw [neg_j_times_tau, neg_mul_neg, mul_assoc, ← mul_assoc (cast_to_complex τ), sq, neg_one_mul, mul_neg, J_squared, neg_neg])
  have pair_element : rational_to_real_matrix (int_matrix_to_rat_bilinear_form_shift_operator (J (Fin g) ℤ)) = J _ ℝ := by
    ext (i | i) (j | j) <;> simp [rational_to_real_matrix, int_matrix_to_rat_bilinear_form_shift_operator, J, one_apply] <;> split_ifs <;> simp
  rw [iq, neg_j_times_tau, mul_neg, mul_neg, neg_mul, neg_mul, neg_neg, mul_assoc _ _ (rational_to_real_matrix _), mul_assoc (J _ ℝ), c,
    mul_assoc, mul_assoc, mul_assoc, ← mul_assoc (cast_to_complex τ), sq, neg_one_mul, mul_neg, mul_neg, mul_neg, trace_neg, ← pair_element,
    show (rational_to_real_matrix (int_matrix_to_rat_bilinear_form_shift_operator x))ᵀ = rational_to_real_matrix (int_matrix_to_rat_bilinear_form_shift_operator xᵀ) from rfl, ← coe_matrix_mul, ← coe_matrix_mul, ← coe_matrix_mul, ← int_to_rat_matrix_mul, ← int_to_rat_matrix_mul, ← int_to_rat_matrix_mul, trace_of_rationalization_eq_trace,
    int_to_rat_matrix_trace, ← mul_assoc, ← mul_assoc] at this
  exact_mod_cast this

theorem int_equality_from_all_zmod {a b : ℤ} (h : ∀ n : ℕ, 0 < n → (a : ZMod n) = b) : a = b :=
  (sub_eq_zero.1 (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1
    (h ((b - a).natAbs + 1) (by omega))) (by omega))).symm

theorem trace_congruence_modular {n : ℕ} {k : ℤ} {u v x x' y y' : real_matrix g ℤ} (hk : matrix_quadratic_form_bounds.approx_mod_integer n (uᵀ * J _ ℤ * u) (k • J _ ℤ))
    (ratio_le_sum_cross : matrix_quadratic_form_bounds.approx_mod_integer n (v * u) 1) (hx : matrix_quadratic_form_bounds.approx_mod_integer n (u * x) (x' * u)) (hy : matrix_quadratic_form_bounds.approx_mod_integer n (u * y) (y' * u)) :
    (((x'ᵀ * J (Fin g) ℤ * y' * J (Fin g) ℤ).trace : ℤ) : ZMod n) = ((xᵀ * J (Fin g) ℤ * y * J (Fin g) ℤ).trace : ℤ) := by
  have t : ∀ x : real_matrix g ℤ, ((x.trace : ℤ) : ZMod n) = (decode_index n x).trace := fun x =>
    AddMonoidHom.map_trace (Int.castRingHom (ZMod n)) x
  have r : ∀ x : real_matrix g ℤ, decode_index n xᵀ = (decode_index n x)ᵀ := fun _ => rfl
  simp only [equiv_iff_mod_n_matrix_eq, t, r, map_mul, map_zsmul, map_one] at hk ratio_le_sum_cross hx hy ⊢
  exact main_assembly (by rw [← map_mul, J_squared, map_neg, map_one]) hk ratio_le_sum_cross hx hy

theorem e4_over_eta4_sq (l1 : inverse_sq_list) (a3 : automorphism_inverse_symplectic_matrix_quadratic_form_bounds) (pair_zero_eq_eq : ackermann_13) : scaled_convexity_bound := by
  intro g σ τ u mk h4 N theta_nonvanishing_bound ψ hψ
  obtain ⟨⟨u', -, term_inv⟩, a3⟩ := a3 g σ τ τ u mk
  let A : AddSubgroup (real_matrix g ℤ) := ((Subring.centralizer {cast_to_complex τ}).comap (rat_matrix_to_real_matrix.comp int_matrix_to_rat_matrix_bilinear_form_shift_operator)).toAddSubgroup
  have hA : ∀ x, x ∈ A ↔ cast_to_complex τ * rational_to_real_matrix (int_matrix_to_rat_bilinear_form_shift_operator x) = rational_to_real_matrix (int_matrix_to_rat_bilinear_form_shift_operator x) * cast_to_complex τ := fun x => forall_eq
  clear_value A
  have : ∀ x : A, ∃ y : A, ∀ N, 0 < N → matrix_quadratic_form_bounds.approx_mod_integer N (u N * x.1) (y.1 * u N) := fun x => by
    obtain ⟨φ, l, c⟩ := a3 _ ((hA x).1 x.2)
    obtain ⟨y, rfl, h⟩ := inverse_limit_construction mk.zmod_cast_compatibility term_inv l
    exact ⟨⟨y, (hA y).2 c⟩, h⟩
  choose ρ hρ using this
  let B : A →+ A →+ ℤ := .mk' (fun x => .mk' (fun y => -(x.1ᵀ * J _ ℤ * y.1 * J _ ℤ).trace) fun y z => by
    rw [AddSubgroup.coe_add, mul_add, add_mul, trace_add, neg_add]) fun x z => AddMonoidHom.ext fun y => by
      simp only [AddMonoidHom.mk'_apply, AddMonoidHom.add_apply, AddSubgroup.coe_add, transpose_add, add_mul,
        trace_add, neg_add]
  have := pair_zero_eq_eq A B ρ (fun x y => congrArg Neg.neg ?_) (fun x hx => ?_) (fun x y => congrArg Neg.neg ?_) (fun x => ?_)
    ⟨ψ, (hA ψ).2 (by simpa using hψ)⟩
  · have e := hρ ⟨ψ, (hA ψ).2 (by simpa using hψ)⟩ N theta_nonvanishing_bound
    rwa [this] at e
  · rw [← trace_transpose, transpose_mul, trace_mul_comm]
    simp [mul_assoc]
  · exact negative_trace_positive_definite l1 mk.src ((hA _).1 x.2) fun h => hx (Subtype.ext h)
  · refine int_equality_from_all_zmod fun n n0 => ?_
    obtain ⟨k, -, hk⟩ := mk.mul n n0
    exact trace_congruence_modular hk (term_inv n n0) (hρ x n n0) (hρ y n n0)
  · obtain ⟨m, hm⟩ := equiv_mod_iff_map_eq.1 (equiv_iff_mod_n_matrix_eq.2 (show decode_index 4 (ρ x).1 = decode_index 4 x.1 by
      have := equiv_iff_mod_n_matrix_eq.1 (hρ x 4 (by omega))
      obtain h | h := h4 <;> simpa only [map_mul, equiv_iff_mod_n_matrix_eq.1 h, map_neg, map_one, one_mul, mul_one, neg_mul, mul_neg,
        neg_inj] using this.symm))
    have e : (ρ x - x).1 = 4 • m := (sub_eq_iff_eq_add'.2 hm).trans (natCast_zsmul m 4)
    refine ⟨⟨m, (hA m).2 ?_⟩, Subtype.ext e⟩
    have := (hA _).1 (ρ x - x).2
    rw [e, show rational_to_real_matrix (int_matrix_to_rat_bilinear_form_shift_operator (4 • m)) = 4 • rational_to_real_matrix (int_matrix_to_rat_bilinear_form_shift_operator m) from map_nsmul (rat_matrix_to_real_matrix.comp int_matrix_to_rat_matrix_bilinear_form_shift_operator) 4 m, ← Nat.cast_smul_eq_nsmul ℝ,
      mul_smul_comm, smul_mul_assoc] at this
    exact smul_right_injective _ (by simp) this

end matrix_quadratic_form_bounds.matrix_bound_from_data
