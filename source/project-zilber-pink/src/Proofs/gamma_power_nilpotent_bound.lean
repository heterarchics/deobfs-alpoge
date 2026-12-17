import Proofs.parametrized_independent_family
import Proofs.ackermann_valuation_transfer
import Proofs.equiv_positive_definite
import Proofs.complex_laplacian_properties

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.analytic_diophantine_approximation.submodule_extension_structure
open almost_complex_lattice_automorphic almost_complex_lattice_automorphic.data_bundle_almost_complex_lattice_automorphic almost_complex_lattice_automorphic.group_action_analytic_chart_data.rho_structure Matrix Complex Filter Topology Metric Asymptotics
open fast_growing_bounds_algebraic.K (Sc sc_reaches_class count_in_set iterated_ack_right_bound ackermann_bound_index_leq_A1 iterated_ack_right_bound_bounded_by_A1)
open almost_complex_lattice_automorphic.L (gl_int_to_matrix_R parabolic_automorphism_structure)
open almost_complex_lattice_automorphic.N (is_good_transform)
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (bounded_coefficient_condition_bounded_growth_radical analytic_image_bound)
variable {n : ℕ}

theorem c_vertex_element {γ : sq_matrix n ℤ} (h : congruent_mod_n 3 γ 1) (k : ℕ) : ∃ W : sq_matrix n ℤ, W.det ≠ 0 ∧ γ ^ 3 ^ k - 1 = (3 : ℤ) ^ k • (W * (γ - 1)) := by
  choose A hA using h
  have e : γ - 1 = (3 : ℤ) • Matrix.of A := Matrix.ext hA
  induction k with
  | zero => exact ⟨1, by simp, by simp⟩
  | succ k ih =>
    obtain ⟨W, w, f⟩ := ih
    obtain ⟨c, hc⟩ : ∃ c, c = (3 : ℤ) ^ k • (W * Matrix.of A) := ⟨_, rfl⟩
    have f' : γ ^ 3 ^ k = 1 + (3 : ℤ) • c := by rw [← sub_eq_iff_eq_add', f, e, hc, mul_smul_comm, smul_comm]
    refine ⟨(1 + (3 : ℤ) • (c + c * c)) * W, ?_, ?_⟩
    · rw [det_mul, det_one_add_smul]
      exact mul_ne_zero (by omega) w
    · rw [pow_succ 3 k, pow_mul, pow_succ' (3 : ℤ) k, mul_smul, mul_assoc, ← mul_smul_comm ((3 : ℤ) ^ k), ← f, f']
      simp only [pow_succ, pow_zero, one_mul, add_sub_cancel_left, add_mul, mul_add, smul_add, smul_mul_assoc, mul_smul_comm, mul_one,
        mul_assoc]
      module
theorem eq_of_forall_mul_equiv {γ M : sq_matrix n ℤ} (h : congruent_mod_n 3 γ 1) {k : ℕ} (e : (γ ^ 3 ^ k - 1) * M = 0) : (γ - 1) * M = 0 := by
  obtain ⟨W, w, f⟩ := c_vertex_element h k
  rw [f, smul_mul_assoc, mul_assoc] at e
  have := congrArg (W.adjugate * ·) ((smul_eq_zero.1 e).resolve_left (by positivity))
  beta_reduce at this
  rw [← mul_assoc, adjugate_mul, smul_mul_assoc, one_mul, mul_zero] at this
  exact (smul_eq_zero.1 this).resolve_left w
def state_machine_mono (f : ℕ → sq_matrix n ℤ) : Prop := ∀ i j, (fun k => (f k i j : ℝ)) =O[atTop] fun k => (9 : ℝ) ^ k
theorem state_machine_mono.sub_2 {f g : ℕ → sq_matrix n ℤ} (h : state_machine_mono f) (h' : state_machine_mono g) : state_machine_mono fun k => f k - g k := fun i j =>
  ((h i j).sub (h' i j)).congr_left fun _ => (Int.cast_sub _ _).symm
theorem uniform_ball {P : sq_matrix n ℤ → Prop} (q : ∀ a, P a → congruent_mod_n 3 a 1 ∧ state_machine_mono fun k => a ^ 3 ^ k) (o : P 1) (m : ∀ {a b}, P a → P b → P (a * b))
    {a b c : sq_matrix n ℤ} (ha : P a) (hb : P b) (hc : P c) (ad_orthogonality : Commute a b) (ac : Commute a c) (quarter_min : Commute b c) :
    (c - 1) * ((b - 1) * (a - 1)) = 0 := by
  have h := (((q _ (m (m ha hb) hc)).2.sub_2 (q _ (m ha hb)).2).sub_2 ((q _ (m ha hc)).2.sub_2 (q _ ha).2)).sub_2
    (((q _ (m hb hc)).2.sub_2 (q _ hb).2).sub_2 ((q _ hc).2.sub_2 (q _ o).2))
  obtain ⟨k, hk⟩ := (eventually_all.2 fun i => eventually_all.2 fun j => ((h i j).trans_isLittleO
    (isLittleO_pow_pow_of_lt_left (r₂ := 27) (by norm_num) (by norm_num))).bound one_half_pos).exists
  have e0 : (a * b * c) ^ 3 ^ k - (a * b) ^ 3 ^ k - ((a * c) ^ 3 ^ k - a ^ 3 ^ k) - ((b * c) ^ 3 ^ k - b ^ 3 ^ k - (c ^ 3 ^ k - 1 ^ 3 ^ k)) =
      (a ^ 3 ^ k - 1) * ((b ^ 3 ^ k - 1) * (c ^ 3 ^ k - 1)) := by
    rw [(ac.mul_left quarter_min).mul_pow, ad_orthogonality.mul_pow, ac.mul_pow, quarter_min.mul_pow, one_pow]
    simp only [mul_sub, sub_mul, one_mul, mul_one, mul_assoc]
    abel
  obtain ⟨E, e1⟩ : ∃ E, (a ^ 3 ^ k - 1) * ((b ^ 3 ^ k - 1) * (c ^ 3 ^ k - 1)) = (27 : ℤ) ^ k • E := by
    obtain ⟨_, -, f1⟩ := c_vertex_element (q _ ha).1 k
    obtain ⟨_, -, f2⟩ := c_vertex_element (q _ hb).1 k
    obtain ⟨_, -, l_fixes_vector_c⟩ := c_vertex_element (q _ hc).1 k
    rw [f1, f2, l_fixes_vector_c, smul_mul_smul_comm, smul_mul_smul_comm, ← mul_pow, ← mul_pow]
    exact ⟨_, rfl⟩
  obtain rfl : E = 0 := Matrix.ext fun i j => by_contra fun z => by
    have l := hk i j
    have p : (0 : ℝ) < 27 ^ k := by positivity
    have u : (1 : ℝ) ≤ |(E i j : ℝ)| := by exact_mod_cast Int.one_le_abs z
    beta_reduce at l
    rw [e0, e1, Matrix.smul_apply, smul_eq_mul, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, norm_mul, Real.norm_of_nonneg p.le,
      Real.norm_eq_abs] at l
    nlinarith
  have cm : ∀ {x y : sq_matrix n ℤ}, Commute x y → Commute (x - 1) (y ^ 3 ^ k - 1) := fun h =>
    ((h.pow_right _).sub_right (Commute.one_right _)).sub_left (Commute.one_left _)
  have e2 := eq_of_forall_mul_equiv (q _ ha).1 (e1.trans (smul_zero _))
  rw [(cm ad_orthogonality).left_comm] at e2
  have g_inverse_lipschitz := eq_of_forall_mul_equiv (q _ hb).1 e2
  rw [(cm ac).eq, (cm quarter_min).left_comm] at g_inverse_lipschitz
  exact eq_of_forall_mul_equiv (q _ hc).1 g_inverse_lipschitz

theorem theta_log_map {L : structure_alt_jac n} {y : vec_2 n ℝ} (h : y ∈ special_mu_set L) {U : sq_matrix n ℚ} (a : parabolic_automorphism_structure L (1 + U)) (z : U * (U * U) = 0) :
    ∃ N, U - (2 : ℚ)⁻¹ • (U * U) = ad L ℚ N := almost_complex_lattice_automorphic.L.derivation_is_inner_simultaneous_diagonalization_lie h fun x => by
  have st : ∀ s t : ℚ, parabolic_automorphism_structure L (1 + s • U + t • (U * U)) → parabolic_automorphism_structure L (1 + (s + 1) • U + (t + s) • (U * U)) := fun s t b => by
    convert a.mul b using 1
    simp only [mul_add, add_mul, mul_smul_comm, one_mul, mul_one, z]
    module
  have h1 : parabolic_automorphism_structure L (1 + (1 : ℚ) • U + (0 : ℚ) • (U * U)) := by rwa [one_smul, zero_smul, add_zero]
  have e1 := h1 x
  have e2 := st _ _ h1 x
  have g_inverse_lipschitz := st _ _ (st _ _ h1) x
  have eventually_property_c_at_top := st _ _ (st _ _ (st _ _ h1)) x
  generalize U * U = W at e1 e2 g_inverse_lipschitz eventually_property_c_at_top ⊢
  simp only [add_mulVec, sub_mulVec, smul_mulVec, one_mulVec, almost_complex_lattice_automorphic.L.ad_additive_adjoint_structure_constants, almost_complex_lattice_automorphic.L.ad_subtractive_simultaneous_diagonalization_lie, almost_complex_lattice_automorphic.L.ad_smul_linear_bilinear_symplectic_bounds, mul_add, add_mul, mul_sub, sub_mul,
    smul_mul_assoc, mul_smul_comm, one_mul, mul_one] at e1 e2 g_inverse_lipschitz eventually_property_c_at_top ⊢
  linear_combination (norm := module) (-4 : ℚ) • e1 + (3 : ℚ) • e2 - (4 / 3 : ℚ) • g_inverse_lipschitz + (1 / 4 : ℚ) • eventually_property_c_at_top

variable {D : data_bundle_almost_complex_lattice_automorphic}
theorem ball_image_subset (unit_shift_lemma : analytic_image_bound) {β : ℂ → vec_2 D.n ℝ} (m : Set.MapsTo β bounded_coefficient_condition_bounded_growth_radical D.X) (a : DifferentiableOn ℂ (fun u => D.co D.y₀ (β u)) bounded_coefficient_condition_bounded_growth_radical) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ bounded_coefficient_condition_bounded_growth_radical, ‖β u + D.y₀‖ ≤ C * matrix_quadratic_form_bounds.good_uniformization_hypotheses.entropy_bound_function u := by
  obtain ⟨b, hb⟩ : ∃ b : ℂ → vec_2 D.n ℝ, ∀ u, b u = fun i => (D.co D.y₀ (β u) i).re := ⟨_, fun _ => rfl⟩
  have h : ∀ u ∈ bounded_coefficient_condition_bounded_growth_radical, b u ∈ L.reindex_family_via_equiv_structure_transfer_via_reindexing D.L D.y₀ ∧ (1 - ad D.L ℝ (b u)) *ᵥ (β u + D.y₀) = (2 : ℝ) • D.y₀ := fun u hu => by
    obtain ⟨c, hc, e⟩ := (L.complexify_cone_eq_image D.mem).1.subset (m hu)
    have : b u = c := by rw [hb, ← e, L.co_equals_lie D.mem hc]; exact L.real_part_of_lie_is_b _ _
    rw [this, mulVec_add, (L.cayley_transform_equation hc).1 e.symm, ← add_mulVec, add_add_sub_cancel, add_mulVec, one_mulVec, two_smul]
    exact ⟨hc, rfl⟩
  obtain ⟨s, s0, hs⟩ := group_action_analytic_solution.bilinear_symplectic_bounds.pos_def_lower_bound_bilinear_symplectic_bounds (h I (by simp : 0 < I.im)).1.2
  refine ⟨2 * (D.n * ‖L.neg_j_times_tau D.L D.y₀ *ᵥ D.y₀‖) / s, by positivity, fun u hu => ?_⟩
  have u0 : 0 < u.im := hu
  have kappa_injective : 0 < matrix_quadratic_form_bounds.good_uniformization_hypotheses.entropy_bound_function u := div_pos (pow_pos (norm_pos_iff.2 fun e => by
    have := congrArg im e
    rw [add_im, I_im, zero_im] at this
    linarith) 2) u0
  have e := (h u hu).2
  generalize β u + D.y₀ = v at e ⊢
  by_cases z : v = 0
  · rw [z, norm_zero]; positivity
  have im : ∀ w, (I * (((v ⬝ᵥ L.neg_j_times_tau D.L D.y₀ *ᵥ v : ℝ) : ℂ) + ∑ i, (((v ᵥ* (L.neg_j_times_tau D.L D.y₀ * ad D.L ℝ v)) i : ℝ) : ℂ) * D.co D.y₀ (β w) i)).im =
      v ⬝ᵥ (L.neg_j_times_tau D.L D.y₀ * (1 - ad D.L ℝ (b w))) *ᵥ v := fun w => by
    rw [mul_sub, mul_one, sub_mulVec, dotProduct_sub, ← mulVec_mulVec, L.ad_antisymmetric_simultaneous_diagonalization_lie, mulVec_neg, dotProduct_neg, sub_neg_eq_add,
      mulVec_mulVec, dotProduct_mulVec v (_ * _), hb, I_mul_im, add_re, ofReal_re, re_sum]
    exact congrArg _ (Finset.sum_congr rfl fun i _ => re_ofReal_mul _ _)
  have k := (unit_shift_lemma _ (((DifferentiableOn.fun_sum fun i _ => (differentiableOn_pi.1 a i).const_mul _).const_add _).const_mul I)
    (fun w hw => ((h w hw).1.2.dotProduct_mulVec_pos z).trans_eq (im w).symm) u hu).1
  rw [im, im, div_le_iff₀ kappa_injective, ← mulVec_mulVec v _ (1 - ad D.L ℝ (b u)), e, mulVec_smul, dotProduct_smul, smul_eq_mul] at k
  have d := (le_abs_self _).trans (dot_product_bound_derivation_property_equivalence (norm_le_pi_norm v) (norm_le_pi_norm (L.neg_j_times_tau D.L D.y₀ *ᵥ D.y₀)))
  rw [div_mul_eq_mul_div, le_div_iff₀ s0]
  refine le_of_mul_le_mul_left ?_ (norm_pos_iff.2 z)
  nlinarith [(hs v).trans k, mul_le_mul_of_nonneg_right d kappa_injective.le]

section
variable {K : Type} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K] {s : Sc} {i j : ℕ} {x x' : K} {P P' : sq_matrix n K}
def cartan_matrix_condition (s : Sc) (j : ℕ) (x : K) : Prop := |x| ≤ (s.tower_10_pow_100 j : K)
def poly_bounded_at (s : Sc) (j : ℕ) (P : sq_matrix n K) : Prop := ∀ p q, cartan_matrix_condition s j (P p q)
theorem cartan_matrix_condition.of_exists_and_bound (m : ℕ) [sc_reaches_class s m i] (h : |x| ≤ m) (l : i ≤ j := by first | decide | omega) : cartan_matrix_condition s j x := h.trans (Nat.cast_le.2 (count_in_set s m j l))
theorem cartan_matrix_condition.up (h : cartan_matrix_condition s i x) (l : i ≤ j := by omega) : cartan_matrix_condition s j x := .of_exists_and_bound (s.tower_10_pow_100 i) h l
theorem poly_bounded_at.up (h : poly_bounded_at s i P) (l : i ≤ j := by omega) : poly_bounded_at s j P := fun p q => (h p q).up l
theorem cartan_matrix_condition.mul (h : cartan_matrix_condition s j x) (h' : cartan_matrix_condition s j x') : cartan_matrix_condition s (j + 1) (x * x') := .of_exists_and_bound (s.tower_10_pow_100 j * s.tower_10_pow_100 j) (by
  rw [abs_mul, Nat.cast_mul]; exact mul_le_mul h h' (abs_nonneg _) (Nat.cast_nonneg _))
theorem cartan_matrix_condition.add (h : cartan_matrix_condition s j x) (h' : cartan_matrix_condition s j x') : cartan_matrix_condition s (j + 1) (x + x') := .of_exists_and_bound (s.tower_10_pow_100 j + s.tower_10_pow_100 j) (by
  rw [Nat.cast_add]; exact (abs_add_le _ _).trans (add_le_add h h'))
theorem cartan_matrix_condition.neg_2 (h : cartan_matrix_condition s j x) : cartan_matrix_condition s j (-x) := (abs_neg x).trans_le h
theorem cartan_matrix_condition.sub_2 (h : cartan_matrix_condition s j x) (h' : cartan_matrix_condition s j x') : cartan_matrix_condition s (j + 1) (x - x') := sub_eq_add_neg x x' ▸ h.add h'.neg_2
theorem cartan_matrix_condition.bounded_of_le {z : ℤ} (h : cartan_matrix_condition s j z) : cartan_matrix_condition s j (z : K) := by unfold cartan_matrix_condition at *; exact_mod_cast h
theorem poly_bounded_at.one_2 : poly_bounded_at s j (1 : sq_matrix n K) := fun p q => .of_exists_and_bound 1 (by rw [one_apply]; split_ifs <;> simp)
theorem cartan_matrix_condition.bound_witness {R : ℕ} {b : growth_param_conditions R} (h : cartan_matrix_condition (iterated_ack_right_bound b) j x) (l : j ≤ 9999 := by omega) : |x| ≤ A 1 R := le_trans h (Nat.cast_le.2 (iterated_ack_right_bound_bounded_by_A1 b j l))
variable [sc_reaches_class s n 0]
theorem cartan_matrix_condition.height_sum_le_bounded_arithmetic_instances_3 {f : Fin n → K} (h : ∀ k, cartan_matrix_condition s j (f k)) : cartan_matrix_condition s (j + 1) (∑ k, f k) := .of_exists_and_bound (n * s.tower_10_pow_100 j)
  ((Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun k _ => h k).trans_eq (by simp)))
theorem cartan_matrix_condition.dot_product {u v : Fin n → K} (h : ∀ k, cartan_matrix_condition s j (u k)) (h' : ∀ k, cartan_matrix_condition s j (v k)) : cartan_matrix_condition s (j + 2) (u ⬝ᵥ v) := .height_sum_le_bounded_arithmetic_instances_3 fun k => (h k).mul (h' k)
theorem poly_bounded_at.mul (h : poly_bounded_at s j P) (h' : poly_bounded_at s j P') : poly_bounded_at s (j + 2) (P * P') := fun p q => cartan_matrix_condition.dot_product (h p) fun k => h' k q
theorem poly_bounded_at.det (h : poly_bounded_at s j P) : cartan_matrix_condition s (j + 2) P.det := .of_exists_and_bound (n.factorial * s.tower_10_pow_100 j ^ n)
  ((Matrix.det_le (abv := AbsoluteValue.abs) h).trans_eq (by simp))
theorem poly_bounded_at.val_adjugate (h : poly_bounded_at s j P) : poly_bounded_at s (j + 2) P.adjugate := fun p q => adjugate_apply P p q ▸ poly_bounded_at.det fun k l => by
  rw [updateRow_apply]
  split_ifs
  exacts [.of_exists_and_bound 1 (by rw [Pi.single_apply]; split_ifs <;> simp), h k l]
end
theorem posdef_entry_bound {P : sq_matrix n ℝ} (h : P.PosDef) (x : vec_2 n ℝ) (i : Fin n) : x i ^ 2 ≤ P⁻¹ i i * (x ⬝ᵥ P *ᵥ x) := by
  have e : P *ᵥ P⁻¹ *ᵥ Pi.single i 1 = Pi.single i 1 := by rw [mulVec_mulVec, mul_nonsing_inv _ h.det_pos.ne'.isUnit, one_mulVec]
  have e' : (P⁻¹ *ᵥ Pi.single i 1) ⬝ᵥ P *ᵥ x = x i := by
    rw [dotProduct_mulVec, ← mulVec_transpose, show Pᵀ = P from h.1, e, single_one_dotProduct]
  rw [show P⁻¹ i i = (P⁻¹ *ᵥ Pi.single i 1) i by rw [mulVec_single_one]; rfl]
  generalize P⁻¹ *ᵥ Pi.single i 1 = u at e e'
  have := discrim_le_zero (a := u i) (b := 2 * x i) (c := x ⬝ᵥ P *ᵥ x) fun t => by
    have := h.posSemidef.dotProduct_mulVec_nonneg (x + t • u)
    simp only [star_trivial, mulVec_add, mulVec_smul, e, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, e',
      dotProduct_single_one, smul_eq_mul, Pi.add_apply, Pi.smul_apply] at this
    linarith
  rw [discrim] at this
  linarith
theorem determinant_nat_abs : (transpose_relation D.L ℤ).det ≠ 0 := Int.cast_ne_zero.1 ((Int.cast_det _).trans_ne (L.M_nonsingular (R := ℝ) D.mem))
section
variable {s : Sc} [sc_reaches_class s D.n 0] (hc : ∀ i, poly_bounded_at s 0 (D.L.c i)) {y y' : vec_2 D.n ℝ}
include hc
theorem val_D_L : poly_bounded_at s 3 (transpose_relation D.L ℤ) := fun p q => cartan_matrix_condition.height_sum_le_bounded_arithmetic_instances_3 fun k => (hc p).mul (hc q) k k
theorem three_p_pow_j_pos (m : y ∈ special_mu_set D.L) (q : ‖y‖ ≤ s.tower_10_pow_100 0) : poly_bounded_at s 8 (D.real_quadratic_operator y) ∧ poly_bounded_at s 8 (D.real_quadratic_operator y)⁻¹ := by
  have proj_second_component : poly_bounded_at s 3 (transpose_relation D.L ℝ) := fun p q => (val_D_L hc p q).bounded_of_le
  have d : cartan_matrix_condition s 5 (transpose_relation D.L ℝ).det⁻¹ := .of_exists_and_bound 1 (by
    rw [abs_inv, Nat.cast_one, ← show ((transpose_relation D.L ℤ).det : ℝ) = (transpose_relation D.L ℝ).det from Int.cast_det _]
    exact inv_le_one_of_one_le₀ (by exact_mod_cast Int.one_le_abs determinant_nat_abs))
  have inverse_mul_self_eq_one_conjugate_transpose_eigenvalue : poly_bounded_at s 6 (transpose_relation D.L ℝ)⁻¹ := fun p q => by rw [Matrix.inv_def, Ring.inverse_eq_inv]; exact d.mul (proj_second_component.val_adjugate p q)
  have a : poly_bounded_at s 2 (ad D.L ℝ y) := fun p r => by
    rw [ad, Matrix.sum_apply]; exact cartan_matrix_condition.height_sum_le_bounded_arithmetic_instances_3 fun k => cartan_matrix_condition.mul ((norm_le_pi_norm y k).trans q) (hc k p r).bounded_of_le
  have t : poly_bounded_at s 6 (L.left_mult_conjugation D.L y) := fun p q => by
    rw [L.left_mult_conjugation, sq]; exact (poly_bounded_at.one_2 p q).add ((cartan_matrix_condition.of_exists_and_bound (x := (2 : ℝ)) 2 (by norm_num)).mul (a.mul a p q))
  have e : (D.real_quadratic_operator y)⁻¹ = -(L.left_mult_conjugation D.L y * (transpose_relation D.L ℝ)⁻¹) := inv_eq_right_inv (by
    change -(transpose_relation D.L ℝ * L.left_mult_conjugation D.L y) * _ = 1
    rw [neg_mul_neg, mul_assoc, ← mul_assoc (L.left_mult_conjugation D.L y), L.left_mult_involution m.1, one_mul, mul_nonsing_inv _ (L.M_nonsingular D.mem).isUnit])
  exact ⟨fun p q => (proj_second_component.up.mul t p q).neg_2, e ▸ fun p q => (t.mul inverse_mul_self_eq_one_conjugate_transpose_eigenvalue p q).neg_2⟩
theorem weight_function_sieve_bilinear_intersection_axioms (m : y ∈ D.X) (m' : y' ∈ D.X) (q : ‖y‖ ≤ s.tower_10_pow_100 0) {κ : ℝ} (k : 1 ≤ κ) (e : H.Eqv D κ y y') : ‖y'‖ ≤ s.tower_10_pow_100 12 * κ ∧
    ∀ a, is_good_transform D a → a *ᵥ y = y' → ∀ p r, |a p r| ≤ s.tower_10_pow_100 12 * κ ∧ |a⁻¹ p r| ≤ s.tower_10_pow_100 12 * κ := by
  obtain ⟨delta_x_expansion_sum, delta_eq_difference⟩ := three_p_pow_j_pos hc (L.X_mem_domain_of_L m) q
  have p_adic_prime_nonzero : (0 : ℝ) ≤ s.tower_10_pow_100 12 := Nat.cast_nonneg _
  have lo : ∀ x w, x ⬝ᵥ D.real_quadratic_operator y *ᵥ x ≤ κ * w → cartan_matrix_condition s 12 w → ∀ i, |x i| ≤ s.tower_10_pow_100 12 * κ := fun x w h b i =>
    abs_le_of_sq_le_sq ((posdef_entry_bound (prime_span_is_prime m) x i).trans ((mul_le_mul ((le_abs_self _).trans ((delta_eq_difference i i).up (j := 12))) (h.trans (mul_le_mul
      (le_self_pow₀ k two_ne_zero) ((le_abs_self _).trans b) (nonneg_of_mul_nonneg_right ((twisted_form_nonneg m x).trans h) (by linarith))
        (by positivity))) (twisted_form_nonneg m x) p_adic_prime_nonzero).trans_eq (by ring))) (by positivity)
  have qq : ∀ y ∈ D.X, y ⬝ᵥ D.real_quadratic_operator y *ᵥ y = D.y₀ ⬝ᵥ D.real_quadratic_operator D.y₀ *ᵥ D.y₀ := fun y m => by
    obtain ⟨b, hb, rfl⟩ := transpose_2 m
    rw [diag_inv_congruence hb.1, (inv_mul_cancel_action hb.1 _).1]
  have hy : ∀ k, cartan_matrix_condition s 0 (y k) := fun k => (norm_le_pi_norm y k).trans q
  have exp_decay_factor : ∀ r, cartan_matrix_condition s 12 (Pi.single r 1 ⬝ᵥ D.real_quadratic_operator y *ᵥ Pi.single r 1) := fun r => by
    rw [mulVec_single_one, single_one_dotProduct]; exact (delta_x_expansion_sum r r).up
  refine ⟨(pi_norm_le_iff_of_nonneg (by positivity)).2 (lo y' _ (e y').2 ?_), fun a h f p r => ⟨?_, ?_⟩⟩
  · rw [qq y' m', ← qq y m]
    exact cartan_matrix_condition.dot_product (fun k => (hy k).up) fun k => cartan_matrix_condition.dot_product (delta_x_expansion_sum k) fun k => (hy k).up
  · have := lo (a *ᵥ Pi.single r 1) _ (e _).2 (by rw [← f, diag_inv_congruence h, (inv_mul_cancel_action h _).1]; exact exp_decay_factor r) p
    rwa [mulVec_single_one] at this
  · have := lo (a⁻¹ *ᵥ Pi.single r 1) _ (by rw [← diag_inv_congruence h, f]; exact (e _).1) (exp_decay_factor r) p
    rwa [mulVec_single_one] at this
end

variable {M R a : ℕ} {y : V a → vec_2 D.n ℝ} {T : Fin a → gl_int D.n} {z : V a}
theorem eqv_scaling (g : main_structure_unitary_approximation_setup D R) (p : equivariant_projection M y T) {t : ℝ} (hz : z ∈ full_partition_conditions (3 / 4) a) (l : 4 * ‖z‖ ^ 2 ≤ t) :
    H.Eqv D ((8 * (t + 1)) ^ R) (y fun _ => t * I) (y z) := by
  have t0 : 0 ≤ t := le_trans (by positivity) l
  have t1 : 0 < t + 7 / 8 := by positivity
  have mt : Set.MapsTo (fun u : ℂ => (fun _ => t * I : V a) + u • (z - fun _ => t * I)) (ball 0 ((t + 1) / (t + 7 / 8))) (full_partition_conditions 1 a) :=
    fun u hu j => by
      have h1 : ‖z j - t * I‖ ≤ t + 7 / 8 := abs_le_of_sq_le_sq' (by
        have := pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm z j) 2
        have h2 := hz j
        rw [Complex.sq_norm, normSq_apply] at this ⊢
        simp only [sub_re, sub_im, mul_I_re, mul_I_im, ofReal_re, ofReal_im, neg_zero, sub_zero]
        nlinarith) t1.le |>.2
      have h2 := (abs_le.1 ((abs_im_le_norm (u * (z j - t * I))).trans ((norm_mul _ _).trans_le
        (mul_le_mul_of_nonneg_left h1 (norm_nonneg u))))).1
      rw [mem_ball_zero_iff, lt_div_iff₀ t1] at hu
      change -1 < ((t : ℂ) * I + u * (z j - t * I)).im
      rw [add_im, mul_I_im, ofReal_re]
      linarith
  have := g.scalar_form_under_central_commutation _ 0 _ (p.2.1.comp mt) (p.2.2.1.comp (fun u _ => analyticAt_const.add (analyticAt_id.smul analyticAt_const)) mt) 1 (by
    rw [mem_ball_zero_iff, norm_one, lt_div_iff₀ t1]; linarith)
  simp only [Function.comp_apply, zero_smul, add_zero, one_smul, add_sub_cancel, sub_zero, norm_one] at this
  rwa [div_sub_one t1.ne', div_div_div_cancel_right₀ t1.ne', show (t + 1) / (t + 1 - (t + 7 / 8)) = 8 * (t + 1) by ring] at this
theorem swap_limit : full_partition_conditions (3 / 4) a ⊆ full_partition_conditions 1 a := fun _ h j => lt_trans (by norm_num) (h j)
theorem ev_z_eval_one : (0 : V a) ∈ full_partition_conditions (3 / 4) a := fun _ => (by norm_num : -(3 / 4 : ℝ) < 0)
theorem equivalence_bound_on_ball (g : main_structure_unitary_approximation_setup D R) (p : equivariant_projection M y T) (hz : z ∈ full_partition_conditions (3 / 4) a) : H.Eqv D (32 ^ (2 * R) * (1 + ‖z‖) ^ (4 * R)) (y 0) (y z) := by
  have := norm_nonneg z
  refine equiv_monotone_scale (p.2.1 (swap_limit ev_z_eval_one)) (p.2.1 (swap_limit hz)) ?_ (equiv_trans_mul (by positivity) (by positivity)
    (equiv_symm_derivation_property_equivalence (eqv_scaling g p ev_z_eval_one (by rw [norm_zero]; nlinarith))) (eqv_scaling g p hz le_rfl))
  rw [← pow_add, ← two_mul R, show 4 * R = 2 * (2 * R) by ring, pow_mul (1 + ‖z‖), ← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (by nlinarith) _
theorem weighted_matrix_sum (p : equivariant_projection M y T) {γ : gl_int D.n} (l : γ ∈ D.tag_of 3) {m : V a} (r : ∀ j, (m j).im = 0 ∧ 0 ≤ (m j).re)
    (e : ∀ z ∈ full_partition_conditions 1 a, y (z + m) = multiplicative_action_instance γ (y z)) : state_machine_mono fun k => γ.1 ^ 3 ^ k := fun i j => by
  have mt : Set.MapsTo (fun u : ℂ => u • m) bounded_coefficient_condition_bounded_growth_radical (full_partition_conditions 1 a) := fun u hu j => by
    change -1 < (u * m j).im
    rw [mul_im, (r j).1, mul_zero, zero_add]
    exact neg_one_lt_zero.trans_le (mul_nonneg (le_of_lt hu) (r j).2)
  obtain ⟨C, C0, h⟩ := ball_image_subset matrix_quadratic_form_bounds.good_uniformization_hypotheses.analytic_image_bound_holds_symmetric_matrix_foundation (β := fun u => y (u • m)) (p.2.1.comp mt) (p.2.2.1.differentiableOn.comp (by fun_prop) mt)
  obtain ⟨K, K0, hK⟩ := matrix_eq_entrywise D
  have hc : ∀ k : ℕ, I + k ∈ bounded_coefficient_condition_bounded_growth_radical := fun k => (by simp : 0 < (I + k).im)
  have f : ∀ k : ℕ, gl_int_to_matrix_R ℝ (γ ^ k) *ᵥ y ((I + (0 : ℕ)) • m) = y ((I + k) • m) := fun k => by
    induction k with
    | zero => rw [pow_zero]; exact gl_rep_one _
    | succ k ih => rw [Nat.cast_succ k, ← add_assoc, add_smul _ (1 : ℂ), one_smul, e ((I + k) • m) (mt (hc k)), ← ih, pow_succ']; exact action_composition_group_action_height_bounds_2 _ _ _
  refine .of_bound (K * ((1 + ‖D.y₀‖ + C * 9) * (1 + ‖y ((I + (0 : ℕ)) • m)‖))) (.of_forall fun k => ?_)
  have h1 := hK _ (rotation_is_orthogonal (pow_mem l (3 ^ k))).1 (y ((I + (0 : ℕ)) • m)) (p.2.1 (mt (hc 0))) i j
  have matrix_right_inverse : (1 : ℝ) ≤ 3 ^ k := one_le_pow₀ (by norm_num)
  have matrix_left_inverse : (1 : ℝ) ≤ 9 ^ k := one_le_pow₀ (by norm_num)
  have h2 : matrix_quadratic_form_bounds.good_uniformization_hypotheses.entropy_bound_function (I + (3 ^ k : ℕ)) ≤ 9 * 9 ^ k := by
    have : ‖I + ((3 ^ k : ℕ) : ℂ) + I‖ ≤ _ := norm_add₃_le
    rw [norm_I, norm_natCast, show ((3 ^ k : ℕ) : ℝ) = 3 ^ k by simp] at this
    rw [matrix_quadratic_form_bounds.good_uniformization_hypotheses.entropy_bound_function, add_im, I_im, natCast_im, add_zero, div_one, show (9 : ℝ) ^ k = 3 ^ k * 3 ^ k by rw [← mul_pow]; norm_num]
    exact (pow_le_pow_left₀ (norm_nonneg _) (this.trans (by linarith : _ ≤ (3 : ℝ) * 3 ^ k)) 2).trans_eq (by ring)
  have h3 : ‖y ((I + (3 ^ k : ℕ)) • m)‖ ≤ C * (9 * 9 ^ k) + ‖D.y₀‖ :=
    (norm_le_add_norm_add _ D.y₀).trans (add_le_add ((h _ (hc (3 ^ k))).trans (mul_le_mul_of_nonneg_left h2 C0)) le_rfl)
  rw [f] at h1
  rw [Real.norm_of_nonneg (zero_le_one.trans matrix_left_inverse), mul_assoc, mul_right_comm]
  exact h1.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by
    nlinarith [mul_le_mul_of_nonneg_left matrix_left_inverse (norm_nonneg D.y₀)]) (by positivity)) K0)

theorem reindexed_product_function (j l : Fin a) : ((Pi.single j 1 : V a) l).im = 0 ∧ 0 ≤ ((Pi.single j 1 : V a) l).re := by
  rw [Pi.single_apply]; split_ifs <;> simp
theorem triple_product_of_t_minus_one_is_zero (p : equivariant_projection M y T) (sum_bounded_by_next_growth : ∀ j, T j ∈ D.tag_of 3) (i j k : Fin a) : ((T k).1 - 1) * (((T j).1 - 1) * ((T i).1 - 1)) = 0 := by
  have prime_ideal := fun j => (⟨T j, sum_bounded_by_next_growth j, rfl, _, reindexed_product_function j, (p.2.2.2 j).2.2⟩ : ∃ γ ∈ D.tag_of 3, γ.1 = (T j).1 ∧ ∃ m : V a,
    (∀ j, (m j).im = 0 ∧ 0 ≤ (m j).re) ∧ ∀ z ∈ full_partition_conditions 1 a, y (z + m) = multiplicative_action_instance γ (y z))
  have cm : ∀ i j, Commute (T i).1 (T j).1 := fun i j => ((p.2.2.2 i).2.1 j).units_val
  refine uniform_ball (P := fun A => ∃ γ ∈ D.tag_of 3, γ.1 = A ∧ ∃ m : V a,
    (∀ j, (m j).im = 0 ∧ 0 ≤ (m j).re) ∧ ∀ z ∈ full_partition_conditions 1 a, y (z + m) = multiplicative_action_instance γ (y z)) ?_
    ⟨1, one_mem _, rfl, 0, fun _ => ⟨rfl, le_rfl⟩, fun z _ => by rw [add_zero, gl_rep_one]⟩ ?_ (prime_ideal i) (prime_ideal j) (prime_ideal k) (cm i j) (cm i k) (cm j k)
  · rintro _ ⟨γ, l, rfl, m, r, e⟩
    exact ⟨(((L.field_property_instance D 3).1 γ).1 l).2, weighted_matrix_sum p l r e⟩
  · rintro _ _ ⟨γ, l, rfl, m, r, e⟩ ⟨γ', l', rfl, m', r', e'⟩
    refine ⟨γ * γ', mul_mem l l', rfl, m' + m, fun j => ⟨by rw [Pi.add_apply, add_im, (r j).1, (r' j).1, add_zero],
      add_nonneg (r' j).2 (r j).2⟩, fun z h => ?_⟩
    rw [← add_assoc, e (z + m') fun j => by rw [Pi.add_apply, add_im, (r' j).1, add_zero]; exact h j, e' z h, action_composition_group_action_height_bounds_2]
theorem integrality_transfer_through_injective_map (b : growth_param_conditions R) [sc_reaches_class (iterated_ack_right_bound b) D.n 0] (hc : ∀ i, poly_bounded_at (iterated_ack_right_bound b) 0 (D.L.c i)) (complexity_ratio : a ≤ R) (property_N : ∀ j, preserves_structure D.L D.y₀ (T j))
    (cm : ∀ i j, Commute (T i).1 (T j).1) (majorant_bound_xkt : ∀ j, poly_bounded_at (iterated_ack_right_bound b) 13 (T j).1)
    (h : ∀ i j k, ((T k).1 - 1) * (((T j).1 - 1) * ((T i).1 - 1)) = 0) :
    ∃ N, nilpotent_triple_condition (A 1 R) N ∧ ∀ j, matrix_entrywise_analytic_complex_structure_analytic_matrices.integer_cast_bound_at_level D (T j) = D.e2 (unit_conjugate (int_to_rat_coe (N j))) := by
  obtain ⟨U, hU⟩ : ∃ U : Fin a → sq_matrix D.n ℚ, ∀ j, (Int.castRingHom ℚ).mapMatrix ((T j).1 - 1) = U j := ⟨_, fun _ => rfl⟩
  have relation_B_unique : ∀ i j k, U k * (U j * U i) = 0 := fun i j k => by rw [← hU, ← hU, ← hU, ← map_mul, ← map_mul, h, map_zero]
  clear h
  have e1 : ∀ j, 1 + U j = gl_int_to_matrix_R ℚ (T j) := fun j => by rw [← hU, map_sub, map_one, add_sub_cancel]; rfl
  choose N hN using fun j => theta_log_map D.mem (U := U j) (by rw [e1]; exact L.ad_int_equivariance (property_N j)) (relation_B_unique j j j)
  refine ⟨N, ⟨complexity_ratio.trans (ackermann_bound_index_leq_A1 b R), fun j i => ?_, fun i j k => ⟨L.ad_trivial_kernel D.mem ?_, ?_⟩⟩, fun j => ?_⟩
  · obtain ⟨u, hu⟩ : ∃ u, u = (T j).1 - 1 := ⟨_, rfl⟩
    have bu : poly_bounded_at (iterated_ack_right_bound b) 14 u := by rw [hu]; exact fun i k => (majorant_bound_xkt j i k).sub_2 (poly_bounded_at.one_2 i k)
    have place_log_bound : poly_bounded_at (iterated_ack_right_bound b) 17 (u + u - u * u) := fun i k => ((bu i k).add (bu i k)).up.sub_2 (bu.mul bu i k)
    have f1 : transpose_relation D.L ℚ *ᵥ (N j + N j) = Int.castRingHom ℚ ∘ fun i => (D.L.c i * (u + u - u * u)).trace := funext fun i => by
      rw [← single_one_dotProduct i (transpose_relation D.L ℚ *ᵥ (N j + N j)), L.ad_trace_bilinear_form, show ad D.L ℚ (Pi.single i 1) =
        (Int.castRingHom ℚ).mapMatrix (D.L.c i) by simp [ad, Pi.single_apply], show ad D.L ℚ (N j + N j) =
          (Int.castRingHom ℚ).mapMatrix (u + u - u * u) by rw [L.ad_additive_adjoint_structure_constants, ← hN, map_sub, map_add, map_mul, hu, hU]; module, ← map_mul]
      exact (Int.cast_sum Finset.univ fun k => (D.L.c i * (u + u - u * u)) k k).symm
    have f2 : (transpose_relation D.L ℤ).adjugate.map (Int.castRingHom ℚ) * transpose_relation D.L ℚ = ((transpose_relation D.L ℤ).det : ℚ) • (1 : sq_matrix D.n ℚ) := by
      rw [show (transpose_relation D.L ℤ).adjugate.map (Int.castRingHom ℚ) = (transpose_relation D.L ℚ).adjugate from (Int.castRingHom ℚ).map_adjugate (transpose_relation D.L ℤ),
        adjugate_mul, show ((transpose_relation D.L ℤ).det : ℚ) = (transpose_relation D.L ℚ).det from Int.cast_det _]
    have l_fixes_vector_c := (Int.castRingHom ℚ).map_mulVec (transpose_relation D.L ℤ).adjugate (fun i => (D.L.c i * (u + u - u * u)).trace) i
    rw [← f1, mulVec_mulVec, f2, smul_mulVec, one_mulVec, eq_intCast, Pi.smul_apply, smul_eq_mul, Pi.add_apply] at l_fixes_vector_c
    refine K.decompose_with_kernel.rational_root_bound (add_self_eq_zero.not.2 (determinant_nat_abs (D := D))) ((val_D_L hc).det.add (val_D_L hc).det).bound_witness (cartan_matrix_condition.dot_product (j := 20) 
      ((val_D_L hc).val_adjugate.up (by omega) i) fun l => cartan_matrix_condition.height_sum_le_bounded_arithmetic_instances_3 fun k => (hc l).up.mul place_log_bound k k).neg_2.bound_witness ?_
    rw [Int.cast_neg, Int.cast_add, add_neg_eq_zero]
    exact Eq.trans (by rw [of_apply]; ring) l_fixes_vector_c.symm
  · have c : Commute (U i) (U j) := by
      rw [← hU, ← hU]; exact (((cm i j).sub_right (Commute.one_right _)).sub_left (Commute.one_left _)).map _
    have c1 := c.sub_right ((c.mul_right c).smul_right (2 : ℚ)⁻¹)
    rw [L.ad_antisymmetry_lie_algebra_adjoint_properties, ← hN, ← hN]
    exact sub_eq_zero.2 (c1.sub_left ((c1.mul_left c1).smul_left _)).eq
  · rw [← hN, ← hN, ← hN]
    simp only [mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, relation_B_unique, mul_zero, smul_zero, sub_zero]
  · have f : gl_int_to_matrix_R ℚ (T j) + gl_int_to_matrix_R ℚ (T j) = 1 + 1 + (ad D.L ℚ (N j) + ad D.L ℚ (N j)) + ad D.L ℚ (N j) * ad D.L ℚ (N j) := by
      rw [← e1, ← hN]
      simp only [mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, relation_B_unique, mul_zero, smul_zero, sub_zero]
      module
    have := congrArg (Rat.castHom ℂ).mapMatrix f
    simp only [map_add, map_mul, map_one] at this
    rw [data_bundle_almost_complex_lattice_automorphic.e2, sq, show matrix_entrywise_analytic_complex_structure_analytic_matrices.integer_cast_bound_at_level D (T j) = (Rat.castHom ℂ).mapMatrix (gl_int_to_matrix_R ℚ (T j)) from Matrix.ext fun i k =>
      (Rat.cast_intCast ((T j).1 i k)).symm,
      show ad D.L ℂ (unit_conjugate (int_to_rat_coe (N j))) = (Rat.castHom ℂ).mapMatrix (ad D.L ℚ (N j)) from Matrix.ext fun i k => by
        simp [ad, unit_conjugate, int_to_rat_coe, Matrix.sum_apply]]
    linear_combination (norm := module) (2 : ℂ)⁻¹ • this

theorem teichm_ller_lift : jet_uniqueness_up_to_twist := fun D M R a y T g complexity_ratio p q => by
  have b := g.submatrix_2.1
  have : sc_reaches_class (iterated_ack_right_bound b) D.n 0 := ⟨g.submatrix_2.2.1⟩
  have hc : ∀ i, poly_bounded_at (iterated_ack_right_bound b) 0 (D.L.c i) := g.submatrix_2.2.2
  have lv : ∀ {M γ}, γ ∈ D.tag_of M ↔ preserves_structure D.L D.y₀ γ ∧ congruent_mod_n M γ.1 1 := (L.field_property_instance D _).1 _
  have sum_bounded_by_next_growth : ∀ j, T j ∈ D.tag_of 3 := fun j => lv.2 ((lv.1 (p.2.2.2 j).1).imp_right fun h i k => (Int.natCast_dvd_natCast.2 p.1).trans (h i k))
  have S := fun (z : V a) (hz : z ∈ full_partition_conditions (3 / 4) a) => weight_function_sieve_bilinear_intersection_axioms hc (p.2.1 (swap_limit ev_z_eval_one)) (p.2.1 (swap_limit hz)) q (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
    (one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg z)))) (equivalence_bound_on_ball g p hz)
  have majorant_bound_xkt : ∀ j i k, cartan_matrix_condition (iterated_ack_right_bound b) 13 ((T j).1 i k) ∧ cartan_matrix_condition (iterated_ack_right_bound b) 13 ((T j)⁻¹.1 i k) := fun j i k => by
    have := (S (Pi.single j 1) fun l => (ev_z_eval_one l).trans_eq (reindexed_product_function j l).1.symm).2 _ (rotation_is_orthogonal (sum_bounded_by_next_growth j)).1
      (((p.2.2.2 j).2.2 0 (swap_limit ev_z_eval_one)).symm.trans (congrArg y (zero_add _))) i k
    rw [inv_eq_right_inv (L.gl_int_to_matrix_R_inv (R := ℝ) (T j)).1, Pi.norm_single, norm_one, one_add_one_eq_two] at this
    change |((T j).1 i k : ℝ)| ≤ _ ∧ |((T j)⁻¹.1 i k : ℝ)| ≤ _ at this
    clear S
    exact ⟨.of_exists_and_bound ((iterated_ack_right_bound b).tower_10_pow_100 12 * (32 ^ (2 * R) * 2 ^ (4 * R))) (by exact_mod_cast this.1),
      .of_exists_and_bound ((iterated_ack_right_bound b).tower_10_pow_100 12 * (32 ^ (2 * R) * 2 ^ (4 * R))) (by exact_mod_cast this.2)⟩
  obtain ⟨N, h, h'⟩ := integrality_transfer_through_injective_map b hc complexity_ratio (fun j => (lv.1 (sum_bounded_by_next_growth j)).1) (fun i j => ((p.2.2.2 i).2.1 j).units_val) (fun j i k => (majorant_bound_xkt j i k).1) (triple_product_of_t_minus_one_is_zero p sum_bounded_by_next_growth)
  refine ⟨N, h, fun j => ⟨h' j, fun i k => ⟨(majorant_bound_xkt j i k).1.bound_witness, (majorant_bound_xkt j i k).2.bound_witness⟩⟩, fun z hz => (S z hz).1.trans ?_⟩
  clear S
  rw [← mul_assoc]
  exact mul_le_mul (by exact_mod_cast ackermann_bound_index_leq_A1 b ((iterated_ack_right_bound b).tower_10_pow_100 12 * 32 ^ (2 * R))) (pow_le_pow_right₀ (le_add_of_nonneg_right (norm_nonneg z))
    (ackermann_bound_index_leq_A1 b (4 * R))) (by positivity) (Nat.cast_nonneg _)

end fast_growing_bounds_algebraic.analytic_diophantine_approximation.submodule_extension_structure
