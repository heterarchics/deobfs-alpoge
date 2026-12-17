import Proofs.cone_system_height
import Proofs.place_height_cone_fundamentals
import Proofs.poly_coefficient_norms

noncomputable section

namespace bounded_height_framework.height_bound_conjectures_2.Cone
open MvPolynomial NumberField bounded_height_framework.V.algebraic_independence_bounding

section Values
variable {K E : Type} [Field K] [Field E] (z : ring_hom_data K E)

private lemma val_agrees_with_phi_height_bound_roth_theorem_2 {y : K} (h : y ∈ z.A) : z.val y = z.φ ⟨y, h⟩ := by simp [ring_hom_data.val, h]

private lemma valuation_zero_at_zero_valuation_residue_field_approximation : z.val 0 = 0 := by
  rw [val_agrees_with_phi_height_bound_roth_theorem_2 z z.A.zero_mem]; exact map_zero z.φ

private lemma valuation_val_mul {y y' : K} (h : y ∈ z.A) (h' : y' ∈ z.A) : z.val (y * y') = z.val y * z.val y' := by
  rw [val_agrees_with_phi_height_bound_roth_theorem_2 z h, val_agrees_with_phi_height_bound_roth_theorem_2 z h', val_agrees_with_phi_height_bound_roth_theorem_2 z (z.A.mul_mem h h')]; exact map_mul z.φ ⟨y, h⟩ ⟨y', h'⟩

private lemma ring_hom_preserves_pow_discriminant_height_main {y : K} (h : y ∈ z.A) (k : ℕ) : z.val (y ^ k) = z.val y ^ k := by
  rw [val_agrees_with_phi_height_bound_roth_theorem_2 z h, val_agrees_with_phi_height_bound_roth_theorem_2 z (z.A.pow_mem h k)]; exact map_pow z.φ ⟨y, h⟩ k

private lemma val_inverse {y : K} (h : y ∈ z.A) (h' : y⁻¹ ∈ z.A) (h0 : y ≠ 0) :
    z.val y⁻¹ = (z.val y)⁻¹ ∧ z.val y ≠ 0 := by
  have h1 : z.val y * z.val y⁻¹ = 1 := by
    rw [← valuation_val_mul z h h', mul_inv_cancel₀ h0, val_agrees_with_phi_height_bound_roth_theorem_2 z z.A.one_mem]; exact map_one z.φ
  exact ⟨eq_inv_of_mul_eq_one_right h1, left_ne_zero_of_mul_eq_one h1⟩

private lemma valuation_of_power_valuation_power_properties {y : K} (h : y ∈ z.A) (h' : y⁻¹ ∈ z.A) (h0 : y ≠ 0) (k : ℤ) :
    y ^ k ∈ z.A ∧ z.val (y ^ k) = z.val y ^ k := by
  obtain ⟨frame_derivative_formula, -⟩ := val_inverse z h h' h0
  cases k with
  | ofNat k => simpa using ⟨z.A.pow_mem h k, ring_hom_preserves_pow_discriminant_height_main z h k⟩
  | negSucc k =>
    rw [zpow_negSucc, zpow_negSucc, ← inv_pow, ← inv_pow, ← frame_derivative_formula]
    exact ⟨z.A.pow_mem h' _, ring_hom_preserves_pow_discriminant_height_main z h' _⟩

private lemma valuation_commutes_with_aeval_algebraic_independence_derivations_2 {σ : Type} (w : σ → K) (hw : ∀ i, w i ∈ z.A) (P : MvPolynomial σ ℤ) :
    aeval w P ∈ z.A ∧ z.val (aeval w P) = aeval (z.val ∘ w) P := by
  have hsub : aeval w P = z.A.subtype.toIntAlgHom (aeval (fun i => (⟨w i, hw i⟩ : z.A)) P) := by
    rw [MvPolynomial.comp_aeval_apply]; rfl
  refine ⟨hsub ▸ Subtype.prop _, ?_⟩
  have complex_sign_to_zmod2 : z.val ∘ w = fun i => z.φ.toIntAlgHom ⟨w i, hw i⟩ := funext fun i => val_agrees_with_phi_height_bound_roth_theorem_2 z (hw i)
  rw [complex_sign_to_zmod2, ← MvPolynomial.comp_aeval_apply, val_agrees_with_phi_height_bound_roth_theorem_2 z (hsub ▸ Subtype.prop _)]
  exact congrArg z.φ (Subtype.ext (hsub.trans rfl))

end Values

private lemma ring_hom_commutes_with_aeval_adic_valuation_main_theorems {K L σ : Type} [Field K] [Field L] (ι : K →+* L) (w : σ → K) (P : MvPolynomial σ ℤ) :
    ι (aeval w P) = aeval (ι ∘ w) P :=
  MvPolynomial.comp_aeval_apply w ι.toIntAlgHom P

private lemma evaluation_divisibility_monotone {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (hg : g ≤ g')
    (h : bounded_dependence_with_constant g y x) : bounded_dependence_with_constant g' y x := by
  obtain ⟨H, hH, hb, hx⟩ := h
  exact ⟨H, hH, (bounded_poly_closure_properties_holds _ Unit g g' H H).1 hg hb, hx⟩


private def transcendence_cone_data.cone_mk {n : ℕ} (X : transcendence_cone_data n) : alg_indep_data_algebraic_independence_bounding := { K := X.K, τ := Fin n, y := X.τ, indep := X.basis.1 }

section Growth
variable {G G' : ℕ → ℕ}

private lemma g_is_expanding (hG : good_function_structure_probabilistic_independence_bounds G) (b : ℕ) : b < G b :=
  lt_of_lt_of_le ((by omega : b < b + 2).trans_le (Nat.le_self_pow (by omega) _)) (hG.2 b)

private lemma cone_iterate_monotone (hG : good_function_structure_probabilistic_independence_bounds G) {i k b b' : ℕ} (hik : i ≤ k) (hb : b ≤ b') : G^[i] b ≤ G^[k] b' := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hik
  rw [Function.iterate_add_apply]
  refine hG.1.iterate i (hb.trans ?_)
  clear hik
  induction d with
  | zero => exact le_rfl
  | succ d ih => rw [Function.iterate_succ_apply']; exact ih.trans (g_is_expanding hG _).le

private lemma lift_growth_bound_cone_fundamental_theory (h : Lift G G') {i b x : ℕ} (hx : x ≤ G^[i] b) (hi : i ≤ 99) : x ≤ G' b :=
  (hx.trans (cone_iterate_monotone h.1 hi le_rfl)).trans (h.2 b)

end Growth

section Bounds
variable {σ : Type}

private lemma poly_degree_monotone_algebraic_independence_bounding {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : bounded_height_number_field_structure g P) : bounded_height_number_field_structure g' P :=
  (bounded_poly_closure_properties_holds σ Unit g g' P P).1 h hP

private lemma constant_one_cone_fundamental_theory (g : ℕ) : bounded_height_number_field_structure g (C 1 : MvPolynomial σ ℤ) :=
  (bounded_poly_closure_properties_holds σ Unit g g 0 0).2.2.2.1 1 (by simpa using Nat.one_le_two_pow)

private lemma degree_of_variable (i : σ) : bounded_height_number_field_structure 1 (X i : MvPolynomial σ ℤ) :=
  (bounded_poly_closure_properties_holds σ Unit 1 1 0 0).2.2.1 i

private lemma monomial_genericity (i : σ) (k : ℕ) : bounded_height_number_field_structure k (X i ^ k : MvPolynomial σ ℤ) := by
  simpa using (bounded_poly_closure_properties_holds σ Unit 1 1 (X i) 0).2.2.2.2.2.2.2.1 (degree_of_variable i) k

private lemma valuation_mul_ball_containment_transcendence {g g' : ℕ} {P P' : MvPolynomial σ ℤ} (hP : bounded_height_number_field_structure g P) (hP' : bounded_height_number_field_structure g' P') :
    bounded_height_number_field_structure (g + g') (P * P') :=
  (bounded_poly_closure_properties_holds σ Unit g g' P P').2.2.2.2.2.2.1 hP hP'

end Bounds

section approximation_condition_weighted_triple_approximation
variable {G : ℕ → ℕ} {n : ℕ} (X : transcendence_cone_data n)

private lemma cone_div_membership (hR : has_nat_size.number_field_p_adic_transfer G) {ι : Type} {g : ℕ} (w : ι → X.K)
    (hw : ∀ l, bounded_dependence_with_constant g X.τ (w l)) (P P' : MvPolynomial ι ℤ) (hP : bounded_height_number_field_structure g P) (hP' : bounded_height_number_field_structure g P')
    (h0 : aeval w P' ≠ 0) {y : X.K} (hy : aeval w P' * y = aeval w P) : bounded_dependence_with_constant (G g) X.τ y :=
  (hR X.cone_mk g ι).1 w y hw ⟨P, P', hP, hP', h0, hy⟩

private lemma cone_inv_membership (hA : has_nat_size.inverse_and_integer_relation_preservation G) {g : ℕ} {y : X.K} (hy : bounded_dependence_with_constant g X.τ y) :
    bounded_dependence_with_constant (G g) X.τ y⁻¹ :=
  (hA X.cone_mk g y y hy hy).2.2.2.1

private lemma cone_pow_mul_membership (hR : has_nat_size.number_field_p_adic_transfer G) {g : ℕ} {a u : X.K} (ha : bounded_dependence_with_constant g X.τ a)
    (hu : bounded_dependence_with_constant g X.τ u) (ha0 : a ≠ 0) (k : ℤ) (hk : k.natAbs + 1 ≤ g) :
    bounded_dependence_with_constant (G g) X.τ (a ^ k * u) := by
  have hw : ∀ l, bounded_dependence_with_constant g X.τ (![a, u] l) := by intro l; fin_cases l <;> assumption
  obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg k
  · refine cone_div_membership X hR ![a, u] hw (MvPolynomial.X 0 ^ k * MvPolynomial.X 1) (C 1)
      (poly_degree_monotone_algebraic_independence_bounding (by simp at hk; omega) (valuation_mul_ball_containment_transcendence (monomial_genericity 0 k) (degree_of_variable 1))) (constant_one_cone_fundamental_theory g)
      (by simp) ?_
    simp
  · refine cone_div_membership X hR ![a, u] hw (MvPolynomial.X 1) (MvPolynomial.X 0 ^ k) (poly_degree_monotone_algebraic_independence_bounding (by omega) (degree_of_variable 1))
      (poly_degree_monotone_algebraic_independence_bounding (by simp at hk; omega) (monomial_genericity 0 k)) (by simpa using pow_ne_zero k ha0) ?_
    simp [zpow_neg, zpow_natCast, pow_ne_zero k ha0]

end approximation_condition_weighted_triple_approximation

private lemma system_val_inverse_preservation {K E : Type} [Field K] [Field E] (Q : System) (z : ring_hom_data K E) {a : K} (ha : a ∈ z.A)
    (ha' : a⁻¹ ∈ z.A) (ha0 : a ≠ 0) {u : Fin Q.N → K} (hu : ∀ i, u i ∈ z.A) (i : Fin Q.N) :
    Q.loc_scale a⁻¹ u i ∈ z.A ∧ z.val (Q.loc_scale a⁻¹ u i) = Q.loc_scale (z.val a)⁻¹ (z.val ∘ u) i := by
  obtain ⟨hm, frame_derivative_formula⟩ := valuation_of_power_valuation_power_properties z ha ha' ha0 (-Q.wt i)
  have he : Q.loc_scale a⁻¹ u i = a ^ (-Q.wt i) * u i := by simp [System.loc_scale, inv_zpow']
  rw [he]
  refine ⟨z.A.mul_mem hm (hu i), ?_⟩
  rw [valuation_val_mul z hm (hu i), frame_derivative_formula]
  simp [System.loc_scale, inv_zpow']

theorem cone_section_main_theorem : cone_property_10 := by
  intro hML G G' h_inj_result sl_condition _ h_b_le_c_n s
  obtain ⟨hA, hR, -⟩ := sl_condition
  have hG : good_function_structure_probabilistic_independence_bounds G := h_inj_result.1
  refine ⟨G s, (g_is_expanding hG s).le, lift_growth_bound_cone_fundamental_theory h_inj_result (i := 1) le_rfl (by norm_num), ?_⟩
  intro s₂ n m j L Q X F E _ _ _ _ _ z x f p hQ h_index_var h_witness_22 hs₂ rational_in_zmultiples_implies_zero bilinear_form_sub_left hgen h_bound_97 hp
  have h_val_compat_6 := h_index_var
  obtain ⟨hQs, hSp, h_smooth_number_bound, h_mem_span_10⟩ := h_val_compat_6
  have hxs : ∀ q, bounded_dependence_with_constant s X.τ (x q) := (h_mem_span_10 _ (hQ.point X.K x h_smooth_number_bound.1).1).1.2
  have h_s_le_s2 : s ≤ s₂ := by have := g_is_expanding hG s; omega
  have hmem : ∀ {g : ℕ} {k : ℕ} {y : X.K}, g ≤ G^[k] s₂ → k ≤ 99 → bounded_dependence_with_constant g X.τ y → y ∈ z.A :=
    fun hg hk hy => hgen _ (evaluation_divisibility_monotone (lift_growth_bound_cone_fundamental_theory h_inj_result hg hk) hy)
  have h_q_2 : G s ≤ G^[1] s₂ := hG.1 h_s_le_s2
  have hwp : 0 < Q.wt p := by
    by_contra h
    exact hp (by simp [System.pow, h])
  have house_pow_le_pow_house : Q.pow x p = x p ^ (Q.W / (Q.wt p).toNat) := by simp [System.pow, hwp]
  have he : Q.W / (Q.wt p).toNat ≤ s₂ := (Nat.div_le_self _ _).trans (by have := hQs.1; omega)
  have hL : L ≤ s₂ := by omega
  have hj : j ≤ s₂ := by omega
  have hsq : (s₂ + 1) ^ 2 ≤ G^[1] s₂ := (Nat.pow_le_pow_left (by omega) 2).trans ((Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 s₂))
  have w_corollary_bound : ∀ a, bounded_dependence_with_constant s X.τ a → bounded_dependence_with_constant (G' s₂) X.τ (Q.pow x p ^ L * a ^ j * f) := by
    intro a ha
    have hw : ∀ l, bounded_dependence_with_constant ((s₂ + 1) ^ 2) X.τ (![x p, a, f] l) := by
      intro l
      fin_cases l
      · exact evaluation_divisibility_monotone (by nlinarith) (hxs p)
      · exact evaluation_divisibility_monotone (by nlinarith) ha
      · exact evaluation_divisibility_monotone (by nlinarith) bilinear_form_sub_left
    have hb := cone_div_membership X hR ![x p, a, f] hw
      (MvPolynomial.X 0 ^ (Q.W / (Q.wt p).toNat * L) * MvPolynomial.X 1 ^ j * MvPolynomial.X 2) (C 1)
      (poly_degree_monotone_algebraic_independence_bounding (by nlinarith) (valuation_mul_ball_containment_transcendence (valuation_mul_ball_containment_transcendence (monomial_genericity 0 _) (monomial_genericity 1 j)) (degree_of_variable 2)))
      (constant_one_cone_fundamental_theory _) (by simp) (y := Q.pow x p ^ L * a ^ j * f) (by simp [house_pow_le_pow_house, pow_mul])
    exact evaluation_divisibility_monotone (lift_growth_bound_cone_fundamental_theory h_inj_result (show G ((s₂ + 1) ^ 2) ≤ G^[2] s₂ from hG.1 hsq) (by norm_num)) hb
  have corollary_Q : ∀ a : X.K, a ≠ 0 → Q.pow x p ^ L * a ^ j * f ≠ 0 := fun a ha0 =>
    mul_ne_zero (mul_ne_zero (pow_ne_zero _ hp) (pow_ne_zero _ ha0)) rational_in_zmultiples_implies_zero
  have nonvanishing_log_representation : ∀ (valuation_to_absolute_value_valuation_norm_height_bounds : AbsoluteValue E ℝ) (w : valuation_subring_data_reduced_basis_valuation E), (∀ y, valuation_to_absolute_value_valuation_norm_height_bounds y ≤ 1 → w.norm y ≤ 1) →
      ∃ a, bounded_dependence_with_constant s X.τ a ∧ Q.weighted_homogeneous_support_condition (z.val ∘ x) valuation_to_absolute_value_valuation_norm_height_bounds (z.val a) ∧
        X.solution_point_data X.has_bounded_lift z.val w (G' s₂) m (Q.pow x p ^ L * a ^ j * f) := by
    intro valuation_to_absolute_value_valuation_norm_height_bounds w hw
    obtain ⟨a, r, c, ha0, map_6, hcs, h_condition_3, hc, hbelow, off_diagonal_block, z_decomposition, hroots⟩ :=
      h_b_le_c_n s n Q X x ℝ (fun y => valuation_to_absolute_value_valuation_norm_height_bounds (z.val y)) hQ h_index_var
    have ham : a ∈ z.A := hmem (k := 0) h_s_le_s2 (by norm_num) map_6
    have h_lower_bound_8 : a⁻¹ ∈ z.A := hmem h_q_2 (by norm_num) (cone_inv_membership X hA map_6)
    have h_val_pos_2 : z.val a ≠ 0 := (val_inverse z ham h_lower_bound_8 ha0).2
    have preservation : ∀ i, c i ∈ z.A := fun i => hmem (k := 0) h_s_le_s2 (by norm_num) (hcs.2 i)
    have h_inverse_in_set : ∀ i, (c i)⁻¹ ∈ z.A := fun i => hmem h_q_2 (by norm_num) (cone_inv_membership X hA (hcs.2 i))
    have h_a_over_c_in_z : ∀ i, a / c i ∈ z.A := fun i => hmem h_q_2 (by norm_num) (h_condition_3.2 i)
    have h_val_div_2 : ∀ i, z.val (a / c i) = z.val a / z.val (c i) := by
      intro i
      have hvc := (val_inverse z (preservation i) (h_inverse_in_set i) (hc i).1).2
      rw [eq_div_iff hvc, ← valuation_val_mul z (h_a_over_c_in_z i) (preservation i), div_mul_cancel₀ _ (hc i).1]
    refine ⟨a, map_6, ⟨h_val_pos_2, (off_diagonal_block.1, z.val ∘ off_diagonal_block.2), by rw [h_bound_97]; exact ⟨off_diagonal_block, z_decomposition, rfl⟩, ?_⟩, corollary_Q a ha0,
      w_corollary_bound a map_6, r, fun i => a / c i, ⟨h_condition_3.1.trans (lift_growth_bound_cone_fundamental_theory h_inj_result h_q_2 (by norm_num)),
        fun i => evaluation_divisibility_monotone (lift_growth_bound_cone_fundamental_theory h_inj_result h_q_2 (by norm_num)) (h_condition_3.2 i)⟩, ?_,
      (h_witness_22 p a ha0 hp (evaluation_divisibility_monotone (g_is_expanding hG s).le map_6)).1 r (fun i => a / c i) h_condition_3 hbelow⟩
    · intro q hq
      rcases hroots q hq with h0 | ⟨a', h_bound_36, h_roots_bound, obtain_witness_7⟩
      · simp only [Function.comp_apply, h0, valuation_zero_at_zero_valuation_residue_field_approximation, map_zero]
        exact AbsoluteValue.nonneg _ _
      · have a_prime_in_z_a : a' ∈ z.A := hmem (k := 0) h_s_le_s2 (by norm_num) h_bound_36
        obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (hQ.weights.2.2 q hq).le
        rw [hk] at h_roots_bound ⊢
        show valuation_to_absolute_value_valuation_norm_height_bounds (z.val (off_diagonal_block.2 q)) ≤ _
        rw [← h_roots_bound, zpow_natCast, zpow_natCast, ring_hom_preserves_pow_discriminant_height_main z a_prime_in_z_a, map_pow, map_pow]
        exact pow_le_pow_left₀ (AbsoluteValue.nonneg _ _) obtain_witness_7 _
    · intro i
      apply hw
      rw [h_val_div_2 i, map_div₀]
      exact div_le_one_of_le₀ (hc i).2 (AbsoluteValue.nonneg _ _)
  have hreg : ∀ v : FinitePlace E, Q.valuation_derivative_bound_linear_recurrence_and_polynomial_bounds F (z.val ∘ x) v → ∃ a, bounded_dependence_with_constant s X.τ a ∧
      Q.weighted_homogeneous_support_condition (z.val ∘ x) v.1 (z.val a) ∧ X.regular_at_point z F v (G' s₂) m (Q.pow x p ^ L * a ^ j * f) := by
    intro v frame_derivative_formula
    obtain ⟨evaluate_over_D, evaluation_degree_bound_weighted_homogeneity_evaluation_integral, q, hq, h_witness_140, cone_satisfaction⟩ := frame_derivative_formula
    rw [h_bound_97] at evaluation_degree_bound_weighted_homogeneity_evaluation_integral
    obtain ⟨off_diagonal_block, z_decomposition, rfl⟩ := evaluation_degree_bound_weighted_homogeneity_evaluation_integral
    obtain ⟨⟨h_family_bound, h_pair_snd⟩, hroots⟩ := h_mem_span_10 off_diagonal_block z_decomposition
    obtain ⟨a, map_6, hae⟩ := hroots q hq
    have hwq : 0 < Q.wt q := hQ.weights.2.2 q hq
    have h_z_nonzero : z.val (off_diagonal_block.2 q) ≠ 0 := h_witness_140
    have ha0 : a ≠ 0 := by
      rintro rfl
      rw [zero_zpow _ hwq.ne', eq_comm] at hae
      exact h_z_nonzero (by rw [hae, valuation_zero_at_zero_valuation_residue_field_approximation])
    have ham : a ∈ z.A := hmem (k := 0) h_s_le_s2 (by norm_num) map_6
    have h_lower_bound_8 : a⁻¹ ∈ z.A := hmem h_q_2 (by norm_num) (cone_inv_membership X hA map_6)
    have h_val_pos_2 : z.val a ≠ 0 := (val_inverse z ham h_lower_bound_8 ha0).2
    have h_off_diag : ∀ i, off_diagonal_block.2 i ∈ z.A := fun i => hmem (k := 0) h_s_le_s2 (by norm_num) (h_pair_snd i)
    have hxm : ∀ i, x i ∈ z.A := fun i => hmem (k := 0) h_s_le_s2 (by norm_num) (hxs i)
    have total_degree_bound_5 : z.val a ^ Q.wt q = z.val (off_diagonal_block.2 q) := by
      rw [← (valuation_of_power_valuation_power_properties z ham h_lower_bound_8 ha0 _).2, hae]
    obtain ⟨hint, ⟨l, hl⟩, h_c_prime_3⟩ := cone_satisfaction (z.val a) total_degree_bound_5
    have log_height_upper_bound_height_bounds_and_monotonicity : ∀ i, (Q.loc_scale a⁻¹ off_diagonal_block.2 i) ∈ z.A ∧ z.val (Q.loc_scale a⁻¹ off_diagonal_block.2 i) = Q.loc_scale (z.val a)⁻¹ (z.val ∘ off_diagonal_block.2) i :=
      system_val_inverse_preservation Q z ham h_lower_bound_8 ha0 h_off_diag
    have hsx : ∀ i, (Q.loc_scale a⁻¹ x i) ∈ z.A ∧ z.val (Q.loc_scale a⁻¹ x i) = Q.loc_scale (z.val a)⁻¹ (z.val ∘ x) i :=
      system_val_inverse_preservation Q z ham h_lower_bound_8 ha0 hxm
    have hvs : z.val ∘ Q.loc_scale a⁻¹ off_diagonal_block.2 = Q.loc_scale (z.val a)⁻¹ (z.val ∘ off_diagonal_block.2) := funext fun i => (log_height_upper_bound_height_bounds_and_monotonicity i).2
    obtain ⟨hdm, h_forall_k_j⟩ := valuation_commutes_with_aeval_algebraic_independence_derivations_2 z (Q.loc_scale a⁻¹ off_diagonal_block.2) (fun i => (log_height_upper_bound_height_bounds_and_monotonicity i).1) (Q.δ off_diagonal_block.1 l)
    rw [hvs] at h_forall_k_j
    have moller_character_formula : aeval (Q.loc_scale a⁻¹ off_diagonal_block.2) (Q.δ off_diagonal_block.1 l) ≠ 0 := by
      intro h
      have : v (z.val (aeval (Q.loc_scale a⁻¹ off_diagonal_block.2) (Q.δ off_diagonal_block.1 l))) = 1 := by rw [h_forall_k_j]; exact hl
      rw [h, valuation_zero_at_zero_valuation_residue_field_approximation, map_zero] at this
      exact zero_ne_one this
    have hWs : ∀ i, (Q.wt i).natAbs ≤ s := by
      intro i
      by_cases h : Q.wt i = 0
      · simp [h]
      · have hd : (Q.wt i).natAbs ∣ Q.W := by
          simpa using Int.natAbs_dvd_natAbs.mpr (hQ.weights.2.1 i h)
        exact (Nat.le_of_dvd hQ.weights.1 hd).trans (by have := hQs.1; omega)
    have homogeneous_scaling_identity : ∀ (u : Fin Q.N → X.K), (∀ i, bounded_dependence_with_constant s X.τ (u i)) → ∀ i,
        bounded_dependence_with_constant (G (s + 1)) X.τ (Q.loc_scale a⁻¹ u i) := by
      intro u hu i
      have h := cone_pow_mul_membership X hR (evaluation_divisibility_monotone (Nat.le_succ s) map_6) (evaluation_divisibility_monotone (Nat.le_succ s) (hu i))
        ha0 (-Q.wt i) (by simpa using hWs i)
      simpa [System.loc_scale, inv_zpow'] using h
    have hd := cone_div_membership X hR (Q.loc_scale a⁻¹ off_diagonal_block.2) (homogeneous_scaling_identity _ h_pair_snd) (Q.δ off_diagonal_block.1 l) (C 1)
      (poly_degree_monotone_algebraic_independence_bounding ((Nat.le_succ s).trans (g_is_expanding hG _).le) ((hQs.2 l).2 off_diagonal_block.1).2) (constant_one_cone_fundamental_theory _) (by simp)
      (y := aeval (Q.loc_scale a⁻¹ off_diagonal_block.2) (Q.δ off_diagonal_block.1 l)) (by simp)
    have hdi := cone_inv_membership X hA hd
    have h1 : s + 1 ≤ G^[1] s₂ := by have := g_is_expanding hG s₂; simp; omega
    have h_pos_zero_two : ∀ k ≤ 3, G^[k] (s + 1) ≤ G^[4] s₂ := fun k hk =>
      (cone_iterate_monotone hG hk le_rfl).trans (show G^[3] (s + 1) ≤ G^[4] s₂ from hG.1.iterate 3 h1)
    have hdim : (aeval (Q.loc_scale a⁻¹ off_diagonal_block.2) (Q.δ off_diagonal_block.1 l))⁻¹ ∈ z.A := hmem (h_pos_zero_two 3 le_rfl) (by norm_num) hdi
    have h_implication_3 : ∀ k ≤ 3, G^[k] (s + 1) ≤ G' s₂ := fun k hk => lift_growth_bound_cone_fundamental_theory h_inj_result (h_pos_zero_two k hk) (by norm_num)
    obtain ⟨Y, ι, x', z', b', hch, h_approx_bound_14, residue_map_compat, h_modified_solution⟩ :=
      (h_witness_22 p a ha0 hp (evaluation_divisibility_monotone (g_is_expanding hG s).le map_6)).2 off_diagonal_block z_decomposition l moller_character_formula
    obtain ⟨h_reg_witness, -, -, h_coord_eq, indicator_map_eq_tau, -⟩ := hch
    have is_unit_preserved_under_ring_map := ((hML n X).1 Y ι h_reg_witness).2.2.1
    have bounded_dependence_iterated : ∀ {g : ℕ} {y : Y.K} {y' : X.K}, ι y = y' → bounded_dependence_with_constant g X.τ y' → bounded_dependence_with_constant g Y.τ y :=
      fun h hy => (is_unit_preserved_under_ring_map _ _).1 (h ▸ hy)
    have h_scale_step : ∀ i, ι (x' i) = Q.loc_scale a⁻¹ x i := fun i => congrFun h_coord_eq i
    have h_scale_step_eq_2 : ∀ i, ι (z' i) = Q.loc_scale a⁻¹ off_diagonal_block.2 i := fun i => congrFun indicator_map_eq_tau i
    have h_inv_eq : ι (aeval z' (Q.δ off_diagonal_block.1 l))⁻¹ = (aeval (Q.loc_scale a⁻¹ off_diagonal_block.2) (Q.δ off_diagonal_block.1 l))⁻¹ := by
      rw [map_inv₀, ring_hom_commutes_with_aeval_adic_valuation_main_theorems, indicator_map_eq_tau]
    have three_n_le_gn : Q.N + Q.N ≤ G' s₂ := by
      have := hQs.1
      have := h_implication_3 0 (by norm_num)
      simp at this
      omega
    refine ⟨a, map_6, ⟨h_val_pos_2, (off_diagonal_block.1, z.val ∘ off_diagonal_block.2), by rw [h_bound_97]; exact ⟨off_diagonal_block, z_decomposition, rfl⟩, ?_⟩, Y, ι, Q.N + Q.N,
      Fin.append x' z', b', h_reg_witness, ⟨three_n_le_gn, ?_⟩, h_approx_bound_14, ?_, residue_map_compat, ?_, bounded_dependence_iterated residue_map_compat (w_corollary_bound a map_6), Q.N + 1,
      Fin.cons (aeval z' (Q.δ off_diagonal_block.1 l))⁻¹ z', ⟨by have := h_implication_3 0 (by norm_num); simp at this; omega, ?_⟩, ?_, h_modified_solution⟩
    · intro p' _
      have h := hint p'
      change v (Q.loc_scale (z.val a)⁻¹ (z.val ∘ off_diagonal_block.2) p') ≤ 1 at h
      change v (z.val (off_diagonal_block.2 p')) ≤ v (z.val a ^ Q.wt p')
      have hpos : 0 < v (z.val a ^ Q.wt p') := (AbsoluteValue.pos_iff _).2 (zpow_ne_zero _ h_val_pos_2)
      simp only [System.loc_scale, Function.comp_apply, inv_zpow', map_mul, zpow_neg, map_inv₀] at h
      rwa [inv_mul_le_iff₀ hpos, mul_one] at h
    · intro i
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · rw [Fin.append_left]
        exact bounded_dependence_iterated (h_scale_step i) (evaluation_divisibility_monotone (h_implication_3 1 (by norm_num)) (homogeneous_scaling_identity x hxs i))
      · rw [Fin.append_right]
        exact bounded_dependence_iterated (h_scale_step_eq_2 i) (evaluation_divisibility_monotone (h_implication_3 1 (by norm_num)) (homogeneous_scaling_identity off_diagonal_block.2 h_pair_snd i))
    · convert h_c_prime_3 using 3
      funext i
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · simp only [Function.comp_apply, Fin.append_left, h_scale_step, (hsx i).2]
      · simp only [Function.comp_apply, Fin.append_right, h_scale_step_eq_2, (log_height_upper_bound_height_bounds_and_monotonicity i).2]
    · intro h
      exact corollary_Q a ha0 (by rw [← residue_map_compat, h, map_zero])
    · intro i
      refine Fin.cases ?_ (fun i => ?_) i
      · rw [Fin.cons_zero]
        exact bounded_dependence_iterated h_inv_eq (evaluation_divisibility_monotone (h_implication_3 3 le_rfl) hdi)
      · rw [Fin.cons_succ]
        exact bounded_dependence_iterated (h_scale_step_eq_2 i) (evaluation_divisibility_monotone (h_implication_3 1 (by norm_num)) (homogeneous_scaling_identity off_diagonal_block.2 h_pair_snd i))
    · intro i
      refine Fin.cases ?_ (fun i => ?_) i
      · change v (z.val (ι ((Fin.cons (aeval z' (Q.δ off_diagonal_block.1 l))⁻¹ z' : Fin (Q.N + 1) → Y.K) 0))) ≤ 1
        rw [Fin.cons_zero, h_inv_eq, (val_inverse z hdm hdim moller_character_formula).1, map_inv₀, h_forall_k_j, hl, inv_one]
      · change v (z.val (ι ((Fin.cons (aeval z' (Q.δ off_diagonal_block.1 l))⁻¹ z' : Fin (Q.N + 1) → Y.K) i.succ))) ≤ 1
        rw [Fin.cons_succ, h_scale_step_eq_2, (log_height_upper_bound_height_bounds_and_monotonicity i).2]
        exact hint i
  refine ⟨fun v => nonvanishing_log_representation v.1 (.inl v) ?_, fun v => ⟨nonvanishing_log_representation v.1 (.inr v) (fun y hy => hy), hreg v⟩⟩
  intro y hy
  exact pow_le_one₀ (AbsoluteValue.nonneg _ _) hy

end bounded_height_framework.height_bound_conjectures_2.Cone
