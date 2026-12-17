import Proofs.adic_norm_valuation_bound
import Proofs.diophantine_approximation_3
import Proofs.continuity_lie_algebra_maps

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.M
open Matrix Filter Topology almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.E almost_complex_lattice_automorphic.E.p_adic_complete_regular
open W (height_growth_structure over_morphism_component_properties integrality_conditions_main denominators_bounded_by section_data)
variable {D : data_bundle_almost_complex_lattice_automorphic} {r M : ℕ} [hr : Fact r.Prime] {α β : sq_matrix D.n ℚ}

theorem bounded_integer_bound {x : ℚ} {q : ℕ} {z : ℤ} (q0 : 0 < q) (h : q * x = z) : x.den ∣ q := by
  have := Rat.den_dvd z q
  rwa [Rat.divInt_eq_div, ← h, Int.cast_natCast, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 q0.ne'), Int.natCast_dvd_natCast] at this
theorem denominator_divisibility_implies_integer_product {x : ℚ} {q : ℕ} (h : x.den ∣ q) : ∃ z : ℤ, q * x = z :=
  h.elim fun c e => ⟨c * x.num, by rw [e, Nat.cast_mul, mul_right_comm, Rat.den_mul_eq_num]; push_cast; ring⟩
theorem ad_equivariance {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (x : vec_2 D.n R) : (ad D.L R x).map φ = ad D.L S (φ ∘ x) := by
  ext; simp only [ad, map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_sum, map_mul, map_intCast, Function.comp]
theorem injective_sl2_triple_approximation {n : ℕ} : Function.Injective (theta_linear_map (l := r) (n := n)) := Matrix.map_injective Rat.cast_injective
theorem product_closed_in (a : α ∈ submodule_extension_structure D r M) (b : β ∈ submodule_extension_structure D r M) : α * β ∈ submodule_extension_structure D r M :=
  let ⟨_, c, e⟩ := (pair_well_formed r D M).mul_mem ⟨_, a, rfl⟩ ⟨_, b, rfl⟩
  injective_sl2_triple_approximation (r := r) ((map_mul (le_pow_base_bound ℚ_[r]) α β).trans e) ▸ c
theorem inverse_closed_in (a : α ∈ submodule_extension_structure D r M) : ∃ β ∈ submodule_extension_structure D r M, α * β = 1 := by
  obtain ⟨h, β, B, i, a1, a2, a3, e⟩ := (isunit_equiv_mod_p hr.1.pos).1 a
  have i' : map_to_real_x α * map_to_real_x β = 1 := by rw [← rat_det_mul, i, coe_matrix_one]
  refine ⟨β, (isunit_equiv_mod_p hr.1.pos).2 ⟨⟨parabolic_automorphism_structure.action_preserves_membership h.1 i, (inv_eq_right_inv i' ▸ matrix_entrywise_analytic_complex_structure_analytic_matrices.P.inverse_preserves_condition_galois_analytic_approximation ⟨⟨isUnit_det_of_right_inverse i', hom_equivariance_of_ad h⟩, h.2⟩).2⟩,
    α, -(B * β), mul_eq_one_comm.1 i, a2, a1, fun p q => neg_mem (a3.mul a2 p q), ?_⟩, i⟩
  rw [← i, e, add_mul, one_mul, smul_mul_assoc, smul_neg, add_neg_cancel_right]
theorem map_into_target_under_integral_condition (minimum_exponential_sum_implies_zero_derivative : 3 < r) (property_downward : ∀ α (q : ℕ), D.matroid_isomorphism D α → q.Coprime 3 → IsIntegral ℤ (((q : ℚ) / 3) • (α - 1)) → over_morphism_component_properties α ∈ height_growth_structure D)
    (a : α ∈ submodule_extension_structure D r 3) : over_morphism_component_properties α ∈ height_growth_structure D := by
  obtain ⟨j, A, e⟩ := a.2.2
  refine property_downward α (r ^ j) (member_implies_condition a) (((Nat.coprime_primes hr.1 Nat.prime_three).2 minimum_exponential_sum_implies_zero_derivative.ne').pow_left j) ?_
  rw [div_eq_inv_mul, mul_smul, Nat.cast_pow, e, Nat.cast_ofNat, inv_smul_smul₀ three_ne_zero]
  exact A.isIntegral.map (integer_cast_bound_at_level ℚ).toIntAlgHom
theorem norm_bound_implies_membership (a : α ∈ submodule_extension_structure D r M) {B : ℕ} (e_base_sequence : B ≠ 0) (h : ‖theta_linear_map (l := r) α‖ ≤ B) : denominators_bounded_by (B * r) α := by
  obtain ⟨-, _, _, -, a1, -⟩ := (isunit_equiv_mod_p hr.1.pos).1 a
  refine ⟨r ^ (Nat.log r B + 1), pow_pos hr.1.pos _, Nat.mul_le_mul_right r (Nat.pow_log_le_self r e_base_sequence), fun p q =>
    (l_integral_norm_one_is_integer (mul_mem (natCast_mem _ _) (a1 p q)) ?_).elim fun z => bounded_integer_bound (pow_pos hr.1.pos _)⟩
  rw [Rat.cast_mul, norm_mul, Rat.cast_natCast, Nat.cast_pow, norm_pow, Padic.norm_p, inv_pow, inv_mul_le_one₀ (pow_pos (Nat.cast_pos.2 hr.1.pos) _)]
  exact ((nat_le_pow_T (Nat.cast_nonneg B)).1 h p q).trans (by exact_mod_cast (Nat.lt_pow_succ_log_self hr.1.one_lt B).le)
theorem approximation_lift_zariski_closure_group_action {j : ℕ} {γ : gl_int D.n} (m : γ ∈ D.tag_of (3 * r ^ j)) : ‖theta_linear_map (l := r) (map_int_to_rat γ) - 1‖ ≤ ‖(r : ℚ_[r])‖ ^ j := by
  choose B hB using (((field_property_instance D _).1 γ).1 m).2
  have e : γ.1 - 1 = ((r : ℤ) ^ j) • ((3 : ℤ) • of B) := Matrix.ext fun p q => (hB p q).trans (by simp; ring)
  rw [show theta_linear_map (map_int_to_rat γ) = integer_cast_bound_at_level ℚ_[r] γ.1 from mod_three_cancellation_stabilizer.int_matrix_map_naturality γ, ← (integer_cast_bound_at_level ℚ_[r]).map_one, ← map_sub, e, int_matrix_to_R_smul, norm_smul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (nz _)).trans_eq (by simp)
theorem norm_bound_implies_existence (minimum_exponential_sum_implies_zero_derivative : 3 < r) (a : α ∈ submodule_extension_structure D r 3) {j : ℕ} (h : ‖theta_linear_map (l := r) α - 1‖ < ‖(r : ℚ_[r])‖ ^ j) : ∃ γ ∈ D.tag_of (3 * r ^ j), map_int_to_rat γ = α := by
  obtain ⟨β, b, i⟩ := inverse_closed_in a
  obtain ⟨-, _, B, -, a1, -, a3, e⟩ := (isunit_equiv_mod_p hr.1.pos).1 a
  obtain ⟨-, _, _, -, bound_iterated, -⟩ := (isunit_equiv_mod_p hr.1.pos).1 b
  obtain ⟨v, inv_apply_2, n1, shift_two⟩ := unit_near_one_has_bounded_inverse (h.trans_le (pow_le_one₀ height_zero_real.le height_one_real.le))
  obtain rfl : v = theta_linear_map β := (inv_eq_right_inv inv_apply_2).symm.trans (inv_eq_right_inv ((map_mul (le_pow_base_bound ℚ_[r]) α β).symm.trans (by rw [i, map_one])))
  choose A hA using fun p q => l_integral_norm_one_is_integer (a1 p q) ((nat_le_pow_T zero_le_one).1 n1 p q)
  choose A' hA' using fun p q => l_integral_norm_one_is_integer (bound_iterated p q) ((nat_le_pow_T zero_le_one).1 shift_two p q)
  obtain rfl : α = integer_cast_bound_at_level ℚ (of A) := Matrix.ext hA
  obtain rfl : β = integer_cast_bound_at_level ℚ (of A') := Matrix.ext hA'
  have gamma_in_level3_implies : Function.Injective (integer_cast_bound_at_level ℚ (n := D.n)) := Matrix.map_injective Int.cast_injective
  have i' : of A * of A' = 1 := gamma_in_level3_implies (by rw [map_mul, i, map_one])
  have c : ∀ x, integer_cast_bound_at_level ℚ (ad D.L ℤ x) = ad D.L ℚ (Int.castRingHom ℚ ∘ x) := ad_equivariance _
  have iR : integer_cast_bound_at_level ℝ (of A) * map_to_real_x (integer_cast_bound_at_level ℚ (of A')) = 1 :=
    (congrArg (· * map_to_real_x (integer_cast_bound_at_level ℚ (of A'))) (rat_cast_int_matrix_compat (K := ℝ) _).symm).trans ((rat_det_mul _ _).symm.trans (by rw [i, coe_matrix_one]))
  refine ⟨⟨_, _, i', mul_eq_one_comm.1 i'⟩, ((field_property_instance D _).1 _).2 ⟨⟨?_, subset_antisymm ?_ ?_⟩, ?_⟩, rfl⟩
  · refine fun x => gamma_in_level3_implies ?_
    rw [map_mul, map_mul, c, c, a.1.1]
    exact congrArg (ad D.L ℚ · * _) (funext fun k => (RingHom.map_mulVec _ _ x k).symm)
  · rintro _ ⟨y, m, rfl⟩
    exact Set.mem_of_eq_of_mem (congrArg (· *ᵥ y) (rat_cast_int_matrix_compat (K := ℝ) _).symm) (a.1.2 y m)
  · exact fun y m => ⟨_, b.1.2 y m, (mulVec_mulVec y _ _).trans ((congrArg (· *ᵥ y) iR).trans (one_mulVec y))⟩
  intro p q
  have e1 : (((of A - 1 : sq_matrix D.n ℤ) p q : ℤ) : ℚ) = (3 : ℕ) * B p q :=
    congrFun₂ (show integer_cast_bound_at_level ℚ (of A - 1) = ((3 : ℕ) : ℚ) • B by rw [map_sub, map_one, e, add_sub_cancel_left]) p q
  have e2 := ((matrix_norm_lt_iff_entries_lt (pow_pos height_zero_real j)).1 h p q).le
  rw [show theta_linear_map (integer_cast_bound_at_level ℚ (of A)) = integer_cast_bound_at_level ℚ_[r] (of A) from rat_cast_int_matrix_compat _, ← (integer_cast_bound_at_level ℚ_[r]).map_one, ← map_sub] at e2
  obtain ⟨k, z, g_inverse_lipschitz⟩ := a3 p q
  have cp : ∀ k, IsCoprime ((3 : ℕ) : ℤ) (r ^ k) := fun k =>
    (Nat.isCoprime_iff_coprime.2 ((Nat.coprime_primes Nat.prime_three hr.1).2 minimum_exponential_sum_implies_zero_derivative.ne)).pow_right
  rw [Nat.cast_mul, Nat.cast_pow]
  exact (cp j).mul_dvd ((cp k).dvd_of_dvd_mul_left ⟨z, Int.cast_injective (α := ℚ) (by
    rw [Int.cast_mul, e1, Int.cast_mul, ← g_inverse_lipschitz]; push_cast; ring)⟩) (dvd_map e2)

omit hr in
theorem perturbed_point (num : ackermann_growth_bounds_3) (tr : lie_algebra_padic_definitions) (theta_specialization : isomorphism_existence) {D₀ : data_bundle_almost_complex_lattice_automorphic} (s₀ : W.irreducibility_and_nonzero D₀) {y₀} (hy : y₀ ∈ D₀.X) (n : ℕ) : ∃ d : ℕ, ∀ D ι (X : ℕ),
    W.irreducibility_and_nonzero D → D.n ≤ n → W.theta_functoriality D₀ D ι X X → section_data D (2 * (d * X) ^ 2) (integrality_conditions_main ι y₀) := by
  obtain ⟨c, c0, num⟩ := num n
  have ev : ∀ m : Fin (n + 1), ∀ᶠ t in 𝓝 y₀, ∀ D ι (X : ℕ), W.irreducibility_and_nonzero D → D.n = m → W.theta_functoriality D₀ D ι X X →
      256 * c * evaluation_norm_bound D (integrality_conditions_main ι y₀) (integrality_conditions_main ι (t - y₀)) < 1 := fun m => by
    by_cases! h : ∀ D ι (X : ℕ), W.irreducibility_and_nonzero D → D.n = m → ¬ W.theta_functoriality D₀ D ι X X
    · exact .of_forall fun _ D ι X a b c => (h D ι X a b c).elim
    obtain ⟨D', ι', X', a', b', c'⟩ := h
    have k : Continuous fun t => integrality_conditions_main ι' (t - y₀) := continuous_const.matrix_mulVec (continuous_sub_right y₀)
    filter_upwards [(((k.dotProduct ((continuous_const (y := D'.real_quadratic_operator (integrality_conditions_main ι' y₀))).matrix_mulVec k)).const_mul (256 * c : ℝ)).tendsto
      y₀).eventually_lt_const (u := 1) (by simp [integrality_conditions_main])] with t l D ι X a b d
    obtain ⟨g, g1, g2, -⟩ := theta_specialization D₀ D ι D' ι' _ _ _ _ s₀ a a' d c' (b.trans b'.symm)
    have e : ∀ v, g *ᵥ integrality_conditions_main ι v = integrality_conditions_main ι' v := fun v => (mulVec_mulVec _ _ _).trans (congrArg (· *ᵥ v) g2)
    rwa [← (tr D D' g g1).2.1, e, e]
  obtain ⟨t, ht⟩ := (DenseRange.piMap fun _ => Rat.denseRange_cast (𝕜 := ℝ)).mem_nhds (eventually_all.2 ev)
  refine ⟨∏ i, (t i).den, fun D ι X sp le quarter_min => ⟨quarter_min.2.2.2.1 _ hy, fun a a0 => ?_⟩⟩
  replace ht : 256 * c * evaluation_norm_bound D (integrality_conditions_main ι y₀) (map_to_real_x ι *ᵥ (int_to_rat_coe t - y₀)) < 1 := ht ⟨D.n, Nat.lt_succ_of_le le⟩ D ι X sp rfl quarter_min
  obtain ⟨⟨q, q0, le_self_pow_one, bounded_of_succ⟩, -, -, m, -⟩ := quarter_min
  obtain ⟨-, -, -, -, -, -, n1, shift_two⟩ := num D le _ (m _ hy) _ (m _ hy)
  have pd : ∀ v, v ≠ 0 → 0 < evaluation_norm_bound D (integrality_conditions_main ι y₀) v := fun v => (X_mem_domain_of_L (m _ hy)).2.dotProduct_mulVec_pos
  have nn : ∀ v, 0 ≤ evaluation_norm_bound D (integrality_conditions_main ι y₀) v := fun v => (X_mem_domain_of_L (m _ hy)).2.posSemidef.dotProduct_mulVec_nonneg v
  choose u hu using fun i k => denominator_divisibility_implies_integer_product (bounded_of_succ i k)
  choose w hw using fun k => denominator_divisibility_implies_integer_product (Finset.dvd_prod_of_mem (fun i => (t i).den) (Finset.mem_univ k))
  have d0 : 0 < ∏ i, (t i).den := Finset.prod_pos fun i _ => (t i).pos
  generalize ∏ i, (t i).den = d at hw d0 ⊢
  have eT : int_to_rat_coe (cast_vec_int_to_rat (of u *ᵥ w)) = (d * q : ℝ) • (integrality_conditions_main ι y₀ + map_to_real_x ι *ᵥ (int_to_rat_coe t - y₀)) := by
    rw [mulVec_sub, show integrality_conditions_main ι y₀ = map_to_real_x ι *ᵥ y₀ from rfl, add_sub_cancel, coe_matrix_vecMul_commute]
    refine funext fun i => (congrArg Rat.cast (show cast_vec_int_to_rat (of u *ᵥ w) i = d * q * (ι *ᵥ t) i from ?_)).trans (by simp [int_to_rat_coe])
    simp only [cast_vec_int_to_rat, mulVec, dotProduct, Int.cast_sum, Int.cast_mul, of_apply, ← hu, ← hw, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have val_D_L : ∀ x : vec_2 D.n ℤ, int_to_rat_coe (cast_vec_int_to_rat x) ⬝ᵥ transpose_relation D.L ℝ *ᵥ int_to_rat_coe (cast_vec_int_to_rat x) = (x ⬝ᵥ transpose_relation D.L ℤ *ᵥ x : ℤ) := fun x => by
    simp [int_to_rat_coe, cast_vec_int_to_rat, transpose_relation, mulVec, dotProduct]
  have matrix_right_inverse := val_D_L (ad D.L ℤ (of u *ᵥ w) *ᵥ a)
  rw [show int_to_rat_coe (cast_vec_int_to_rat (ad D.L ℤ (of u *ᵥ w) *ᵥ a)) = ad D.L ℝ (int_to_rat_coe (cast_vec_int_to_rat (of u *ᵥ w))) *ᵥ int_to_rat_coe (cast_vec_int_to_rat a) from funext fun i =>
    (RingHom.map_mulVec ((Rat.castHom ℝ).comp (Int.castRingHom ℚ)) _ a i).trans (by rw [ad_equivariance]; rfl), eT, ad_smul_linear_bilinear_symplectic_bounds, ad_additive_adjoint_structure_constants, smul_mulVec, add_mulVec,
    mulVec_smul, smul_dotProduct, dotProduct_smul, mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add,
    dot_product_symmetry (ad D.L ℝ (map_to_real_x ι *ᵥ _) *ᵥ _) (ad D.L ℝ (integrality_conditions_main ι y₀) *ᵥ _), smul_eq_mul, smul_eq_mul] at matrix_right_inverse
  have triangular_action_conditions := pd (int_to_rat_coe (cast_vec_int_to_rat a)) fun e => a0 (funext fun i => by simpa [int_to_rat_coe, cast_vec_int_to_rat] using congrFun e i)
  have matrix_left_inverse := val_D_L a
  change 1 ≤ _ * evaluation_norm_bound D _ _
  generalize int_to_rat_coe (cast_vec_int_to_rat a) = b at matrix_right_inverse matrix_left_inverse triangular_action_conditions ⊢
  generalize map_to_real_x ι *ᵥ (int_to_rat_coe t - y₀) = v at matrix_right_inverse ht
  generalize integrality_conditions_main ι y₀ = y at *
  have f : evaluation_norm_bound D y b = -(b ⬝ᵥ transpose_relation D.L ℝ *ᵥ b) + 2 * ((ad D.L ℝ y *ᵥ b) ⬝ᵥ transpose_relation D.L ℝ *ᵥ ad D.L ℝ y *ᵥ b) := by
    rw [ad_skew_orthogonality, evaluation_norm_bound, show D.real_quadratic_operator y = -(transpose_relation D.L ℝ * (1 + (2 : ℝ) • ad D.L ℝ y ^ 2)) from rfl]
    simp only [neg_mulVec, ← mulVec_mulVec, add_mulVec, one_mulVec, smul_mulVec, pow_two, mulVec_add, mulVec_smul, dotProduct_neg,
      dotProduct_add, dotProduct_smul, smul_eq_mul]
    ring
  have c1 : (1 : ℝ) ≤ c := by exact_mod_cast c0
  have bound_iterated := abs_le.1 (abs_le_of_sq_le_sq (b := evaluation_norm_bound D y b / 16) ((shift_two _ _).2.trans ((mul_le_mul ((shift_two y b).1.trans
    (mul_le_mul_of_nonneg_right n1 triangular_action_conditions.le)) (shift_two v b).1 (nn _) (by positivity)).trans (by nlinarith [mul_pos triangular_action_conditions triangular_action_conditions]))) (by positivity))
  have k_leq_R_bound := abs_le.1 ((abs_le_of_sq_le_sq ((shift_two _ _).2.trans_eq (sq _).symm) (nn _)).trans ((shift_two v b).1.trans
    (mul_le_mul_of_nonneg_right (show evaluation_norm_bound D y v ≤ 1 / 16 by nlinarith [nn v]) triangular_action_conditions.le)))
  have s0 : (0 : ℝ) < (d * q) ^ 2 := by positivity
  have z : (0 : ℝ) < (2 * ((ad D.L ℤ (of u *ᵥ w) *ᵥ a) ⬝ᵥ transpose_relation D.L ℤ *ᵥ ad D.L ℤ (of u *ᵥ w) *ᵥ a) - (d * q) ^ 2 * (a ⬝ᵥ transpose_relation D.L ℤ *ᵥ a) : ℤ) := by
    push_cast; rw [← matrix_right_inverse, ← matrix_left_inverse]; nlinarith
  have integer_matrix_one := (Int.cast_one_le_of_pos (R := ℝ) (Int.cast_pos.1 z))
  have l : ((d : ℝ) * q) ^ 2 ≤ (d * X) ^ 2 := by gcongr
  push_cast at integer_matrix_one ⊢
  rw [← matrix_right_inverse, ← matrix_left_inverse] at integer_matrix_one
  nlinarith

end almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.M
