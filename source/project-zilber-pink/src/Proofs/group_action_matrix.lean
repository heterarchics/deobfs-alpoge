import Proofs.twisted_matrix_adjugate

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.weight_decomposition_proximity.independent_set_and_group_action_invariance
open Matrix Finset galois_valuation_matrix_polynomial p_adic_norm_denominator_and_twist_reduction valuation_filtration_and_conjugate_bounds matrix_valuation_torsion almost_complex_lattice_automorphic.L
open matrix_determinant_diophantine_approximation (map_ofReal_formula evaluation_norm_bound)
open W (integrality_conditions_main over_morphism_component_properties)
open frobenius_lift_framework (is_clearable_by_scaling)

theorem independent_set_extraction {ι : Type} (S : Finset ι) (r : ι → ι → Prop) (witt_trunc_lift : ∀ a b, r a b → r b a) {Δ : ℕ}
    (h : ∀ b ∈ S, ∀ T ⊆ S, (∀ a ∈ T, r a b) → T.card ≤ Δ) :
    ∃ T ⊆ S, S.card ≤ T.card * (Δ + 1) ∧ ∀ a ∈ T, ∀ b ∈ T, r a b → a = b := by
  classical
  obtain ⟨T, m, k⟩ := exists_max_image (S.powerset.filter fun T => ∀ a ∈ T, ∀ b ∈ T, r a b → a = b) card ⟨∅, by simp⟩
  simp only [mem_filter, mem_powerset] at m k
  obtain ⟨m, i⟩ := m
  refine ⟨T, m, (card_le_card fun a ha => by_contra fun d => ?_).trans (card_biUnion_le_card_mul T
    (fun b => insert b (S.filter (r · b))) _ fun b hb => (card_insert_le _ _).trans (Nat.succ_le_succ
      (h b (m hb) _ (filter_subset _ _) fun a m => (mem_filter.1 m).2))), i⟩
  simp only [mem_biUnion, mem_insert, mem_filter, ha, true_and, not_exists, not_and, not_or] at d
  have := k (insert a T) ⟨insert_subset ha m, by
    simp only [mem_insert, forall_eq_or_imp]
    exact ⟨⟨fun _ => trivial, fun b m p => ((d b m).2 p).elim⟩, fun b m => ⟨fun p => ((d b m).2 (witt_trunc_lift _ _ p)).elim, i b m⟩⟩⟩
  rw [card_insert_of_notMem fun m => (d a m).1 rfl] at this
  omega
theorem kronecker_product_multiplicative (a b : ℕ) : (a * b).divisors.card ≤ a.divisors.card * b.divisors.card := Nat.divisors_mul a b ▸ card_mul_le
theorem matrix_product_composition_filtered_ring_approximation {a b c : ℕ} (α : Matrix (Fin a) (Fin b) ℚ) (β : Matrix (Fin b) (Fin c) ℚ) (y : vec_2 c ℝ) : integrality_conditions_main (α * β) y = integrality_conditions_main α (integrality_conditions_main β y) :=
  (congrArg (· *ᵥ y) (rat_det_mul _ _)).trans (mulVec_mulVec _ _ _).symm
theorem inverse_matrix_apply_cancel {n : ℕ} (g : algebraic_group_decomposition n) (y : vec_2 n ℝ) : integrality_conditions_main g.1 (integrality_conditions_main g⁻¹.1 y) = y := by
  rw [← matrix_product_composition_filtered_ring_approximation, g.mul_inv]; exact (congrArg (· *ᵥ y) coe_matrix_one).trans (one_mulVec y)
theorem action_eq_scalar_map {n : ℕ} (γ : gl_int n) (y : vec_2 n ℝ) : integrality_conditions_main (parameterized_level_map γ).1 y = multiplicative_action_instance γ y := congrArg (· *ᵥ y) (ext fun _ _ => Rat.cast_intCast _)
theorem bilinear_form_invariant_under_group {D : data_bundle_almost_complex_lattice_automorphic} {g : algebraic_group_decomposition D.n} (h : g ∈ G D.L ℚ) (y v : vec_2 D.n ℝ) : evaluation_norm_bound D (integrality_conditions_main g.1 y) (integrality_conditions_main g.1 v) = evaluation_norm_bound D y v := by
  have i : map_to_real_x g.1 * map_to_real_x g⁻¹.1 = 1 := by rw [← rat_det_mul, g.mul_inv, coe_matrix_one]
  have k : parabolic_automorphism_structure D.L (map_to_real_x g.1) := fun a => (real_span_le_iff (U := ⊤) (W := LinearMap.eqLocus (LinearMap.mulLeft ℝ (map_to_real_x g.1) ∘ₗ ad_linear_map_simultaneous_diagonalization_lie D.L ℝ)
    (LinearMap.mulRight ℝ (map_to_real_x g.1) ∘ₗ ad_linear_map_simultaneous_diagonalization_lie D.L ℝ ∘ₗ (map_to_real_x g.1).mulVecLin))).2 (fun b _ => by
      change map_to_real_x g.1 * ad D.L ℝ (int_to_rat_coe b) = ad D.L ℝ (map_to_real_x g.1 *ᵥ int_to_rat_coe b) * map_to_real_x g.1
      rw [coe_matrix_vecMul_commute, ad_real_commutes_with_coe, ad_real_commutes_with_coe, ← rat_det_mul, ← rat_det_mul, show parabolic_automorphism_structure D.L g.1 from h.1.1]) mem_real_span_top
  change (map_to_real_x g.1 *ᵥ v) ⬝ᵥ -(_ * left_mult_conjugation D.L (map_to_real_x g.1 *ᵥ y)) *ᵥ map_to_real_x g.1 *ᵥ v = v ⬝ᵥ -(_ * left_mult_conjugation D.L y) *ᵥ v
  rw [k.left_mult_conjugation i, mulVec_mulVec, neg_mul, mul_assoc, mul_assoc, mul_eq_one_comm.1 i, mul_one, ← vecMul_transpose, ← dotProduct_mulVec,
    mulVec_mulVec, mul_neg, ← mul_assoc, ← mul_assoc, k.transpose_relation i]
variable {D D' : data_bundle_almost_complex_lattice_automorphic} {i : monotone_predicate_le D D'} {c q c₁ C C' q₁ : ℕ} {s : braid_structure i c q} {τ : auxiliary_data_weight_decomposition_proximity s} (κ : approximation_data_weight_decomposition_proximity τ c₁ C C' q₁)
theorem scaled_element_fixes_vector {d : algebraic_group_decomposition κ.D₁.n} (h : map_ofReal_formula d.1 * κ.b.J * i.e = κ.b.J * i.e) (l : e7_structure) : (shifted_finsupp_construction l d).1 * κ.g.e l = κ.g.e l := by
  by_cases m : l ∈ τ.𝓛
  swap
  · rw [(κ.off l m).2.2.1, mul_zero]
  obtain ⟨-, -, -, e, -, -, span_of_algebra_map_image⟩ := κ.on l m
  refine e ▸ Matrix.map_injective (τ.v l).κ.injective (Matrix.map_mul.trans ?_)
  rw [show (shifted_finsupp_construction l d).1.map (τ.v l).κ = map_ofReal_formula d.1 from ext fun _ _ => map_ratCast (τ.v l).κ _]
  change _ = (κ.d l m).e.map _
  rw [matrix_decomposition_sum κ.b ((κ.d l m).e.map _), Matrix.mul_sum]
  refine sum_congr rfl fun σ _ => ?_
  by_cases o : ∃ ρ, (τ.v l).direct_sum_decomposition ρ ∧ is_vanishing_on_set i.F σ ρ
  · obtain ⟨ρ, col_dot_symm, component_x⟩ := o
    rw [show κ.b.J'.map σ = κ.b.J'.map ρ from ext fun x y => component_x _ (κ.b.rat.2.1 x y), show κ.b.J.map σ = κ.b.J.map ρ from
      ext fun x y => component_x _ (κ.b.rat.1 x y), show (κ.d l m).e.map (τ.v l).κ = ((κ.d l m).e.map (τ.v l).κ).map ρ from
      ext fun _ _ => (col_dot_symm _).symm, ← reduction_idempotent d.1 ρ, ← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_mul, span_of_algebra_map_image.on.2.1,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h]
  · rw [← (κ.d l m).cut.2.2.1, Matrix.map_mul, ← Matrix.mul_assoc (κ.b.J'.map σ), (span_of_algebra_map_image.off σ o).1, Matrix.zero_mul, Matrix.mul_zero,
      Matrix.mul_zero]
theorem mul_preservation (q_properties_instance : q_properties) (ex : algebra_extension_step) {g : sq_matrix D.n ℚ} {P : ℕ} (h : D.Hom D g) (d : is_clearable_by_scaling P g) (e : frobenius_lift_framework.Eqv (i.p * i.p') (κ.M ^ 3) g 1)
    (p : ∀ l : e7_structure, l.1 ∣ P → l.1 ∣ i.p * i.p') : ∃ g₁ ∈ Q κ.D₁, g₁.1 * matrix_int_cast ℚ κ.b.ι = matrix_int_cast ℚ κ.b.ι * g ∧ ∀ l : e7_structure,
      shift_le_out (p_adic_val l) ‖(P : ℚ_[l])‖⁻¹ (shifted_finsupp_construction l g₁) ∧ (¬ l.1 ∣ i.p * i.p' → shifted_finsupp_construction l g₁ ∈ bounded_kernel_set κ.D₁.L (p_adic_val l) ‖((κ.M ^ 3 : ℕ) : ℚ_[l])‖) := by
  obtain ⟨j, A, e⟩ := e
  obtain ⟨k, hk⟩ := κ.g.pos.2.2.1.trans (dvd_pow_self κ.M three_ne_zero)
  obtain ⟨g, seq_E4_toM, rfl⟩ := (q_properties_instance D).2.2 _ g h s.hy.2.2.2.2.2.1 ⟨j, (k : ℤ) • A, by
    rw [e, hk, Nat.cast_mul, mul_smul]; congr 1; ext; simp only [frobenius_lift_framework.map_int_to_rat, map_apply, Matrix.smul_apply]; simp⟩
  obtain ⟨g₁, g1, g2, eta2_over_eta3_cubed⟩ := exists_compatible_lift_valuation_filtration_and_conjugate_bounds κ.b q_properties_instance ex s.determinant_nat_abs.1.fa.2.2.1 seq_E4_toM
  refine ⟨g₁, g1, g2, fun l => ?_⟩
  have b := ((q_properties_instance D).2.1 P g d.1).1.2 d l
  replace b : shift_le_out (p_adic_val l) _ (shifted_finsupp_construction l g₁) := ⟨(eta2_over_eta3_cubed l).1 ▸ ext_preserves_valuation_rank _ b.1 (by positivity), (eta2_over_eta3_cubed l).2 ▸ ext_preserves_valuation_rank _ b.2 (by positivity)⟩
  have n1 : ∀ N : ℕ, ¬ l.1 ∣ N → ‖(N : ℚ_[l])‖ = 1 := fun N h => by
    rw [p_adic_norm_formula l (N := N) (Nat.pos_of_ne_zero fun z => h (z ▸ dvd_zero _)), Nat.factorization_eq_zero_of_not_dvd h, pow_zero, inv_one]
  refine ⟨b, fun o => (group_membership_valuation_characterization (norm_nonneg _)).2 ⟨((q_properties_instance _).1 _ g1.1).1 l, by rwa [n1 P (mt (p l) o), inv_one] at b, ?_⟩⟩
  have : lifting_condition_integrality_embedding_bounded (p_adic_val l) ‖((κ.M ^ 3 : ℕ) : ℚ_[l])‖ ((shifted_finsupp_construction l g).1 - 1) := fun x y => by
    have := congrArg (fun a : ℚ => ‖(a : ℚ_[l])‖) (congrFun₂ e x y)
    simp only [Matrix.smul_apply, smul_eq_mul, Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast, norm_mul, norm_pow, n1 _ o, one_pow,
      one_mul, frobenius_lift_framework.map_int_to_rat, map_apply, Rat.cast_intCast] at this
    change ‖((shifted_finsupp_construction l g).1 - 1) x y‖ ≤ _
    refine le_trans (le_of_eq (congrArg norm ?_)) (this.trans_le (mul_le_of_le_one_right (norm_nonneg _) (Padic.norm_int_le_one _)))
    rw [Matrix.sub_apply, Matrix.sub_apply, Rat.cast_sub, one_apply, one_apply, apply_ite (Rat.cast : ℚ → ℚ_[l]), Rat.cast_one,
      Rat.cast_zero]
    rfl
  have one_le_I_one : κ.b.ext ℚ_[l] 1 = 1 := by
    have := eq_of_map_f_eq κ.b (Int.castRingHom ℚ_[l]) 1
    rw [Matrix.map_one _ (map_zero _) (map_one _), show κ.b.ext ℤ 1 = 1 from (sum_congr rfl fun _ _ => by
      rw [Matrix.mul_one]; rfl).trans κ.b.one.1,
      Matrix.map_one _ (map_zero _) (map_one _)] at this
    exact this.symm
  rw [(eta2_over_eta3_cubed l).1, ← one_le_I_one, transfer_data_structure_weight_decomposition_proximity.ext, transfer_data_structure_weight_decomposition_proximity.ext, ← sum_sub_distrib]
  simpa only [transfer_data_structure_weight_decomposition_proximity.ext, Matrix.mul_sub, Matrix.sub_mul] using ext_preserves_valuation_rank κ.b this (norm_nonneg _)

set_option maxHeartbeats 800000 in
theorem transfer_prop_b (property_B_monotone_in_R : hat_predicate) (block_extract_lower_right : bounded_quadratic_form_condition_main_reduction_assembly) (sc : linear_recurrence_and_polynomial_bounds) (entropy_bound_m : orbit_growth_bound) (q_properties_instance : q_properties) (ex : algebra_extension_step) (eq_on_X_from_aeq : main_covering_bound_weight_decomposition_proximity) : universal_equivalence_and_implication_subgroup_valuation_equivalence := by
  intro c c₁
  obtain ⟨a₁, property_B_monotone_in_R⟩ := property_B_monotone_in_R c c₁
  obtain ⟨a₂, block_extract_lower_right⟩ := block_extract_lower_right c c₁
  obtain ⟨a₃, sc⟩ := sc c c₁
  obtain ⟨cm, entropy_bound_m⟩ := entropy_bound_m (c₁ + 1)
  refine ⟨a₁ + a₂ + a₃, fun C C' hC => ?_⟩
  obtain ⟨preserves_mem, property_B_monotone_in_R⟩ := property_B_monotone_in_R C C' (by omega)
  obtain ⟨bound_composed, block_extract_lower_right⟩ := block_extract_lower_right C C' (by omega)
  obtain ⟨derivation_vanishes_on_k0, sc⟩ := sc C C' (by omega)
  obtain ⟨e₁, h₁⟩ : ∃ x, x = 1 + (C' + 2) + 1 := ⟨_, rfl⟩
  refine ⟨(e₁ + cm + 1) * preserves_mem + (e₁ * derivation_vanishes_on_k0 + 1 + 1 + 1 + 1) * cm + ((1 + ((C' + 2) * 2 + 4)) * bound_composed + 0 + 1),
    fun D D' i q s τ q₁ κ hf E Z r R R' r1 ⟨r2, minimum_exponential_sum_implies_zero_derivative⟩ tower_one_lower_bound one_point_weighted_sum_probabilistic_independence_bounds hr g hg => ?_⟩
  replace property_B_monotone_in_R := property_B_monotone_in_R D D' i q s τ q₁ κ hf
  replace entropy_bound_m := entropy_bound_m κ.D₁ (by have := κ.num.2.1; omega)
  obtain ⟨-, -, -, pp, h_idempotent_5, -, -, -, ⟨triangular_action_conditions, -⟩, -⟩ := s.hy
  have q0 := κ.b.quarter_min.2.1
  have M0 := κ.g.pos.2.1
  have mu_prime_at_base : 0 < E := let ⟨_, _, h, _⟩ := hg 0; (pow_pos pp.pos _).trans_le h
  have gl_lift_valuation_cover : 2 ≤ q₁ + E := by omega
  obtain ⟨P, hP⟩ : ∃ x, x = i.p ^ Nat.log i.p E * i.p' ^ Nat.log i.p' E := ⟨_, rfl⟩
  have P0 : 0 < P := hP ▸ mul_pos (pow_pos pp.pos _) (pow_pos h_idempotent_5.pos _)
  have b₂ : q₁ ^ C' * P ≤ (q₁ + E) ^ (C' + 2) := by
    rw [pow_add, hP, sq]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) (Nat.mul_le_mul ((Nat.pow_log_le_self _ mu_prime_at_base.ne').trans (by omega))
      ((Nat.pow_log_le_self _ mu_prime_at_base.ne').trans (by omega)))
  have b₁ : q₁ ≤ (q₁ + E) ^ 1 := by rw [pow_one]; omega
  have b₃ := h₁ ▸ sum_bounded_by_pow gl_lift_valuation_cover b₁ b₂
  choose g₁ g1 g2 eta2_over_eta3_cubed using fun a : algebraic_group_decomposition κ.D₁.n => let ⟨x, y, hx, hy, h, d, e⟩ := hg (a⁻¹.1 * matrix_int_cast ℚ κ.b.ι)
    mul_preservation κ q_properties_instance ex h (denominator_divisibility_upward d ((mul_dvd_mul (pow_dvd_pow _ (Nat.le_log_of_pow_le pp.one_lt hx))
      (pow_dvd_pow _ (Nat.le_log_of_pow_le h_idempotent_5.one_lt hy))).trans hP.symm.dvd) P0) e fun l h => ((Nat.Prime.dvd_mul l.2).1 (hP ▸ h)).elim
        (fun h => (l.2.dvd_of_dvd_pow h).mul_right _) fun h => (l.2.dvd_of_dvd_pow h).mul_left _
  obtain ⟨A, hA⟩ : ∃ A : algebraic_group_decomposition κ.D₁.n → gl_int κ.D₁.n → algebraic_group_decomposition κ.D₁.n, ∀ a γ, A a γ = (g₁ a)⁻¹ * a * parameterized_level_map γ := ⟨_, fun _ _ => rfl⟩
  have lv := fun γ (m : γ ∈ κ.g.Γ) => (((q_properties_instance κ.D₁).2.1 3 _ three_pos).2 dvd_rfl).1 ⟨γ, m.1, rfl⟩
  have integral_closure_with_rationals : ∀ a ∈ R', ∀ γ ∈ κ.g.Γ, A a γ ∈ Q κ.D₁ := fun a m γ k => hA a γ ▸ mul_mem (mul_mem (inv_mem (g1 a)) (r2 m).1) (lv γ k).1
  have Ab : ∀ a ∈ R', ∀ γ ∈ κ.g.Γ, ∀ l : e7_structure, shift_le_out (p_adic_val l) ‖((P * κ.M : ℕ) : ℚ_[l])‖⁻¹ (shifted_finsupp_construction l (A a γ)) := fun a m γ k l => by
    rw [hA, map_mul, map_mul, map_inv, Nat.cast_mul, norm_mul, mul_inv, ← mul_one (_ * _ : ℝ)]
    exact mul_closed_in (mul_closed_in ⟨(eta2_over_eta3_cubed a l).1.2, (eta2_over_eta3_cubed a l).1.1⟩ (((q_properties_instance _).2.1 _ a M0).1.2 ((eq_on_X_from_aeq _ _ _ _ κ.g).2.1 a (r2 m)) l) (by positivity)
      (by positivity)) ((group_membership_valuation_characterization (norm_nonneg _)).1 ((lv γ k).2 l)).2.1 (by positivity) one_pos.le
  have h_annihilator_div : ∀ a ∈ R', ∀ γ ∈ κ.g.Γ, ∀ l : e7_structure, ¬ l.1 ∣ i.p * i.p' → (shifted_finsupp_construction l a)⁻¹ * shifted_finsupp_construction l (A a γ) ∈ κ.g.K' l := fun a m γ k l o => by
    obtain ⟨x, x1, c0_prime_bound⟩ := (r2 m).2 l
    simpa [hA, mul_assoc] using mul_mem (mul_mem (mul_mem (inv_mem c0_prime_bound) (fourteen_over_lo_bound κ.g l x1 (inv_mem ((eta2_over_eta3_cubed a l).2 o)))) c0_prime_bound)
      (show shifted_finsupp_construction l (parameterized_level_map γ) ∈ _ from Subgroup.mem_iInf.1 k.2 l)
  have le_mul_pow_four : ∀ a ∈ R', ∀ γ ∈ κ.g.Γ, κ.structure_morphism_data (q₁ ^ C' * P) (A a γ) := fun a m γ k => ⟨integral_closure_with_rationals a m γ k, by positivity, fun l => ⟨fun o =>
    bound_mono_real (Ab a m γ k l) (by
      rw [Nat.cast_mul, Nat.cast_mul, norm_mul, norm_mul, mul_inv, mul_inv, mul_comm, p_adic_norm_formula l M0, Nat.cast_pow, norm_pow, p_adic_norm_formula l q0,
        inv_pow, inv_inv, inv_inv, ← pow_mul']
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (height_one_inv_le_two l).le (factorization_bound_at_non_special_prime κ o)) (by positivity)), fun o =>
    let ⟨x, x1, c0_prime_bound⟩ := (r2 m).2 l; ⟨x, x1, by simpa [mul_assoc] using mul_mem c0_prime_bound (h_annihilator_div a m γ k l (τ.pl l o).1)⟩⟩⟩
  have one_le_I_one := one_mem κ.g.Γ
  have pa : ∀ a ∈ R', ∀ a' ∈ R', ∀ γ ∈ κ.g.Γ, has_transition κ.D₁ κ.x' (A a γ * (A a' 1)⁻¹) ≤ cm → κ.valuation_derivation_degree (A a γ * (A a' 1)⁻¹).1 :=
    fun a m a' m' γ k h => property_B_monotone_in_R _ cm _ _ (le_mul_pow_four a m γ k) (le_mul_pow_four a' m' 1 one_le_I_one) h (((two_pow_q_leq_C (sum_bounded_by_pow gl_lift_valuation_cover b₃ (le_A_V_K gl_lift_valuation_cover cm)) _).trans
      (Nat.pow_le_pow_right (by omega) (by omega))).trans_lt tower_one_lower_bound)
  have combined_left_adjustment : κ.x' ∈ κ.D₁.X := κ.b.quarter_min.2.2.1.2.2.2.1 _ s.scaling_factor_existence.2.1.pt.1.1
  have hom := fun a (m : a ∈ Q κ.D₁) => (((q_properties_instance _).1 a m.1).2.1.1 m).2.2
  have submatrix_2 : ∀ (Y : ℕ) (x : ℝ), Y ≤ Z → Z * x < 1 → Y * x < 1 := fun Y x h k => (le_total 0 x).elim (fun p =>
    (mul_le_mul_of_nonneg_right (Nat.cast_le.2 h) p).trans_lt k) fun p => (mul_nonpos_of_nonneg_of_nonpos Y.cast_nonneg p).trans_lt one_pos
  have nb : ∀ a ∈ R', ∀ a' ∈ R', ∀ γ ∈ κ.g.Γ, Z * evaluation_norm_bound _ (integrality_conditions_main (A a 1)⁻¹.1 κ.x') (multiplicative_action_instance γ (integrality_conditions_main (A a' 1)⁻¹.1 κ.x') - integrality_conditions_main (A a 1)⁻¹.1 κ.x') < 1 →
      ∀ j ≤ c₁ + 1, has_transition κ.D₁ κ.x' ((A a γ * (A a' 1)⁻¹) ^ j) ≤ cm := fun a m a' m' γ k h =>
    (entropy_bound_m _ combined_left_adjustment _ (hom _ (mul_mem (integral_closure_with_rationals a m γ k) (inv_mem (integral_closure_with_rationals a' m' 1 one_le_I_one))))).1 (by
      have := (submatrix_2 1 _ ((Nat.one_le_pow _ _ (by omega)).trans one_point_weighted_sum_probabilistic_independence_bounds) h).le
      rwa [← bilinear_form_invariant_under_group (integral_closure_with_rationals a m 1 one_le_I_one).1, inverse_matrix_apply_cancel, Nat.cast_one, one_mul, show integrality_conditions_main _ (_ - _) = integrality_conditions_main _ _ - integrality_conditions_main _ _ from mulVec_sub _ _ _,
        inverse_matrix_apply_cancel, ← action_eq_scalar_map, ← matrix_product_composition_filtered_ring_approximation, ← matrix_product_composition_filtered_ring_approximation, ← Units.val_mul, ← Units.val_mul, show A a 1 * parameterized_level_map γ = A a γ by simp [hA]] at this)
  obtain ⟨T, t1, t2, sum_bounded_by_next_growth⟩ := independent_set_extraction R' (fun a a' => ∃ γ ∈ κ.g.Γ, has_transition κ.D₁ κ.x' (A a γ * (A a' 1)⁻¹) ≤ cm) (fun a a' ⟨γ, k, h⟩ =>
    ⟨γ⁻¹, inv_mem k, by
      rwa [show A a' γ⁻¹ * (A a 1)⁻¹ = (A a γ * (A a' 1)⁻¹)⁻¹ by simp [hA, mul_assoc], has_transition, inv_inv, mul_assoc (_ * _), trace_mul_comm,
        ← mul_assoc]⟩) (Δ := (2 * (P * κ.M * (P * κ.M)).divisors.card) ^ bound_composed) fun a' m' T int_to_real_matrix h => by
    choose! γ h_gamma_lt h_intro_104 using h
    refine Nat.cast_le.1 ((Set.encard_coe_eq_coe_finsetCard T).ge.trans ((block_extract_lower_right D D' i q s τ q₁ κ _ (by positivity)).trans'
      (Set.encard_le_encard_of_injOn
      (f := fun a => map_ofReal_formula (A a (γ a) * (A a' 1)⁻¹)⁻¹.1 * κ.b.J * i.e) (fun a m => ⟨_, mul_mem (integral_closure_with_rationals a (int_to_real_matrix m) _ (h_gamma_lt a m))
        (inv_mem (integral_closure_with_rationals a' m' 1 one_le_I_one)), ((q_properties_instance _).2.1 _ _ (by positivity)).1.1 fun l => ?_, pa a (int_to_real_matrix m) a' m' _ (h_gamma_lt a m) (h_intro_104 a m), rfl⟩)
      fun a m b k e => minimum_exponential_sum_implies_zero_derivative a (int_to_real_matrix m) b (int_to_real_matrix k) fun l hl => ?_)))
    · rw [map_mul, map_inv, Nat.cast_mul, norm_mul, mul_inv]
      exact mul_closed_in (Ab a (int_to_real_matrix m) _ (h_gamma_lt a m) l) ⟨(Ab a' m' 1 one_le_I_one l).2, (Ab a' m' 1 one_le_I_one l).1⟩ (by positivity) (by positivity)
    have o : ¬ l.1 ∣ i.p * i.p' := fun o => l.2.ne_one (Nat.eq_one_of_dvd_coprimes κ.num.2.2.2.1 ((κ.g.pos.2.2.2 l).1 hl) o)
    refine ⟨shifted_finsupp_construction l (A b (γ b) * (A a (γ a))⁻¹), ((q_properties_instance _).1 _ (mul_mem (integral_closure_with_rationals b (int_to_real_matrix k) _ (h_gamma_lt b k)) (inv_mem (integral_closure_with_rationals a (int_to_real_matrix m) _ (h_gamma_lt a m)))).1).1 l,
      scaled_element_fixes_vector κ ?_ l, (κ.g.lo l).tag_of.1 (by
        simpa [mul_assoc] using mul_mem (h_annihilator_div b (int_to_real_matrix k) _ (h_gamma_lt b k) l o) (inv_mem (h_annihilator_div a (int_to_real_matrix m) _ (h_gamma_lt a m) l o)))⟩
    have := congrArg (map_ofReal_formula (A b (γ b) * (A a' 1)⁻¹).1 * ·) e
    simp only [← Matrix.mul_assoc, ← mapMatrix_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, rational_matrix_map_one, Matrix.one_mul] at this
    rwa [_root_.mul_inv_rev, inv_inv, ← mul_assoc, inv_mul_cancel_right] at this
  have eq : ∀ a ∈ T, ∀ a' ∈ T, ∀ γ ∈ κ.g.Γ, _ → a = a' := fun a m a' m' γ k h =>
    sum_bounded_by_next_growth a m a' m' ⟨γ, k, pow_one (A a γ * _) ▸ nb a (t1 m) a' (t1 m') γ k h 1 (by omega)⟩
  classical
  refine ⟨T.image fun a => integrality_conditions_main (A a 1)⁻¹.1 κ.x', ?_, forall_mem_image.2 fun a m => ⟨(hom _ (inv_mem (integral_closure_with_rationals a (t1 m) 1 one_le_I_one))).2 _ combined_left_adjustment,
    forall_mem_image.2 fun a' m' γ k h => ?_⟩, forall_mem_image.2 fun a m => ⟨_, mem_image_of_mem _ (r1 (t1 m)), by
      rw [Matrix.mul_assoc, ← g2, ← Matrix.mul_assoc, matrix_product_composition_filtered_ring_approximation, ← Units.val_mul, hA]; simp [approximation_data_weight_decomposition_proximity.x']⟩⟩
  · rw [card_image_of_injOn fun a m a' m' e => eq a m a' m' 1 one_le_I_one (by
      rw [show integrality_conditions_main (A a' 1)⁻¹.1 κ.x' = _ from e.symm]; simp [multiplicative_action_instance, evaluation_norm_bound])]
    have spec_condition_a : 0 < i.N.divisors.card := card_pos.2 ⟨1, Nat.one_mem_divisors.2 triangular_action_conditions.ne'⟩
    have u1 := Nat.le_mul_of_pos_right (q₁ + E) spec_condition_a
    have double_submodule_via_product := gl_lift_valuation_cover.trans u1
    refine Nat.le_of_mul_le_mul_right (hr.trans (t2.trans (Nat.mul_le_mul_left _ ((sum_bounded_by_pow double_submodule_via_product (two_pow_q_leq_C (a := 1 + ((C' + 2) * 2 + 4)) ?_ _)
      (pow_zero _).ge).trans (Nat.pow_le_pow_right (by omega) (by omega)))))) (by positivity)
    have dvd_map := mul_dvd_mul_left P (κ.num.2.2.2.2.trans (mul_dvd_mul_left _ (pow_dvd_pow_of_dvd
      (finset_prod_dvd_of_each_dvd _ _ fun l m => (τ.pl l m).2.2.1) 2)))
    have := kronecker_product_multiplicative i.N i.N
    rw [pow_add, pow_one, pow_add]
    refine Nat.mul_le_mul double_submodule_via_product ((card_le_card (Nat.divisors_subset_of_dvd (n := (q₁ ^ C' * P) ^ 2 * (i.N * i.N * (i.N * i.N)))
      (by positivity) ((mul_dvd_mul dvd_map dvd_map).trans (dvd_of_eq (by ring))))).trans ((kronecker_product_multiplicative _ _).trans (Nat.mul_le_mul
        ((Nat.card_divisors_le_self _).trans (two_pow_q_leq_C (b₂.trans (Nat.pow_le_pow_left u1 _)) 2)) ((kronecker_product_multiplicative _ _).trans
          ((Nat.mul_le_mul this this).trans (le_trans (le_of_eq (by ring))
            (Nat.pow_le_pow_left (Nat.le_mul_of_pos_left _ (by omega)) 4)))))))
  obtain rfl := eq a m a' m' γ k h
  have aQ := integral_closure_with_rationals a (t1 m) 1 one_le_I_one
  obtain ⟨v, v1, v2, v3, bound_g_by_beta_J⟩ := (entropy_bound_m (integrality_conditions_main (A a 1)⁻¹.1 κ.x') ((hom _ (inv_mem aQ)).2 _ combined_left_adjustment) _ (hom _ (lv γ k).1)).2 ((q₁ + q₁ ^ C' * P) ^ derivation_vanishes_on_k0) ⟨γ, k.1, rfl⟩ (by
    rw [action_eq_scalar_map]
    exact_mod_cast submatrix_2 _ _ (((two_pow_q_leq_C (sum_bounded_by_pow gl_lift_valuation_cover (sum_bounded_by_pow gl_lift_valuation_cover (two_pow_q_leq_C b₃ derivation_vanishes_on_k0) ((Nat.le_of_dvd q0 (Int.natAbs_dvd_natAbs.2
      κ.b.quarter_min.2.2.2.1)).trans b₁)) (gl_lift_valuation_cover.trans_eq (pow_one _).symm)) cm).trans (Nat.pow_le_pow_right (by omega) (by omega))).trans one_point_weighted_sum_probabilistic_independence_bounds) h)
  have ae := parabolic_automorphism_structure.ad_linear_expansion (show parabolic_automorphism_structure κ.D₁.L (A a 1).1 from aQ.1.1.1) (A a 1).mul_inv (cast_vec_int_to_rat v)
  refine ⟨Units.ext (Matrix.map_injective (Int.cast_injective (α := ℚ)) ((congrArg Units.val (bound_g_by_beta_J (sc D D' i q s τ q₁ κ _ _ v _
    (le_mul_pow_four a (t1 m) 1 one_le_I_one) rfl (v1.imp fun j e => by rw [ae, Units.conj_pow, e, mul_zero, zero_mul]) ?_ (by
      rw [← bilinear_form_invariant_under_group aQ.1, inverse_matrix_apply_cancel] at v3
      rw [← coe_matrix_vecMul_commute]; exact_mod_cast v3)))).trans (Matrix.map_one _ Int.cast_zero Int.cast_one).symm)), rfl⟩
  rw [ae]
  refine Submodule.span_induction (p := fun X _ => κ.valuation_derivation_degree ((A a 1).1 * X * (A a 1)⁻¹.1)) ?_ (fun j _ b _ => by simp [map_ofReal_formula])
    (fun X Y _ _ p p' j o b u => ?_) (fun z X _ p j o b u => ?_) v2
  · rintro _ ⟨j, hj, rfl⟩
    have e : A a (γ ^ j) = A a 1 * parameterized_level_map γ ^ j := by simp [hA]
    have := pa a (t1 m) a (t1 m) _ (pow_mem k j) (by
      rw [e, ← conj_pow, show A a 1 * parameterized_level_map γ = A a γ by simp [hA]]; exact nb a (t1 m) a (t1 m) γ k h j hj)
    rwa [e] at this
  · rw [mul_add, add_mul, show map_ofReal_formula (_ + _) = map_ofReal_formula _ + map_ofReal_formula _ from Matrix.map_add _ Rat.cast_add _ _, Matrix.mul_add, Matrix.add_mul,
      add_mulVec, p j o b u, p' j o b u, add_zero]
  · rw [mul_smul_comm, smul_mul_assoc, show map_ofReal_formula (z • _) = (z : ℂ) • map_ofReal_formula _ from ext fun _ _ => Rat.cast_mul _ _, Matrix.mul_smul,
      Matrix.smul_mul, smul_mulVec, p j o b u, smul_zero]

end almost_complex_lattice_automorphic.weight_decomposition_proximity.independent_set_and_group_action_invariance
