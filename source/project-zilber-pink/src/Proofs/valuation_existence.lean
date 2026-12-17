import Proofs.prime_valuation_height_bound
import Proofs.algebraic_independence_height

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.H.U
open Matrix Complex matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds matrix_quadratic_form_bounds.number_theoretic_transfer.height_bound_thue_siegel
open MvPolynomial (aeval eval monomial)
open matrix_quadratic_form_bounds.F (proportional_entries_from)
open matrix_quadratic_form_bounds.number_theoretic_transfer (bounded_prime_ideal valuation_ring_contraction filter_add_step)
open scoped IntermediateField
open NumberField almost_complex_lattice_automorphic.H.countability_and_automorphisms Classical
variable {D : data_bundle_almost_complex_lattice_automorphic} {C : D.galois_descent_data_approximation_admissibility} {ζ : ℂ} {m m₀ : ℕ}

theorem unit_factor_two {n d A P : ℕ} {η : ℝ} (eta_pos : 0 ≤ η) (lie_adjoint_and_bilinear_forms : 2 ≤ P) (h : A = 2 * P * (n * d) + 1) :
    n * ((d : ℝ) * (η + 1) / A) ≤ (η / P + 1) / 2 := by
  have poly_q : (2 : ℝ) ≤ P := by exact_mod_cast lie_adjoint_and_bilinear_forms
  have e : η / P * P = η := div_mul_cancel₀ _ (by linarith)
  have a := div_nonneg eta_pos P.cast_nonneg
  have b := mul_nonneg (n.cast_nonneg (α := ℝ)) d.cast_nonneg
  rw [← mul_div_assoc, div_le_iff₀ (by rw [h]; positivity), h]
  push_cast
  generalize η / P = q at e a
  subst e
  nlinarith [mul_nonneg b (show (0 : ℝ) ≤ P - 1 by linarith)]
def bound_q_P (n d P : ℕ) : ℕ := 2 * P * (n * d) + 1
section
variable (loc : bounded_degree_bound_property_equivariant_pair_congruence) (hB : matrix_quadratic_form_bounds.number_theoretic_transfer.prime_field_extension) (hH : matrix_quadratic_form_bounds.number_theoretic_transfer.solution_set_linear_encoding) (z : is_admissible_algebraic_number C ζ) (eval_shift_hom : commutativity_under_transfer C) (G : isomorphism_data_affine_map_intertwining (Option (Fin (C.r 3)))) {Ψ : Finset G.K}
  {N e : ℕ} (triangular_action_conditions : 0 < N) (e0 : 0 < e) (hΨ : ∀ ψ ∈ insert 0 Ψ, ψ ∈ over_element_in_subring G.x) (block_extract_lower_right : ∀ o, G.M * G.ξ o ∈ insert 0 Ψ) {c₀ : Fin (C.r 3)} {p₀}
  (x0 : p₀ ∈ D.X) (n₀ : C.θ 3 p₀ c₀ ≠ 0) (hj : ∀ o, G.j (G.ξ o) = o.elim ζ (proportional_entries_from (C.θ 3) c₀ p₀))
  (E : extended_configuration_data (C.r 3) (↥(insert 0 Ψ) ⊕ Fin G.n) ↪ Fin m)
include loc hB hH z eval_shift_hom triangular_action_conditions e0 hΨ block_extract_lower_right x0 n₀ hj E
theorem main_valuation_existence (tow : ∀ a, ∃ t : Fin G.n → G.K, coeff_ratio_eq Ψ N e a t) : ∃ c : ℕ, ∀ y (k : vector_field_and_frame_conditions) η U N₀ v (P : ℕ) (s : Finset ℕ) (pt : integral_closure_with_rationals G.x →+* ℂ),
    C.monotone_predicate_le k y → C.bounded_growth_embeddings k y η → unimodular_closure_property D U y → D.projection_structure_step_filtration_projection U N₀ v → 2 ≤ P → Module.finrank ℚ k ≤ P → C.θ 3 y c₀ ≠ 0 →
    (∀ o, val pt (G.ξ o) = o.elim ζ (proportional_entries_from (C.θ 3) c₀ y)) → (∀ ψ ∈ Ψ, val pt ψ ≠ 0) →
    (∀ p ∈ s, p.Prime ∧ ∃ O : ValuationSubring ℂ, O.valuation (p : ℂ) < 1 ∧ (∀ c, proportional_entries_from (C.θ 3) c₀ y c ∈ O) ∧
      ∀ T ∈ C.𝒯 3, O.valuation (∏ c ∈ T, proportional_entries_from (C.θ 3) c₀ y c) < 1) →
    main_conjunction_structure (compatible_subring_structure C ζ m₀ m c (P ^ c) η y v) (P ^ c) (η / P + (P ^ c : ℕ)) s := by
  choose cl nonvanishing_persists_on_closed_ball_valuation_transfer_conjugation using pushforward_witness_existence (m₀ := m₀) loc hB hH z eval_shift_hom G triangular_action_conditions e0 hΨ block_extract_lower_right x0 n₀ hj E
  obtain ⟨a, a0, ho, -, pair_action_identity⟩ := zeta z.1
  obtain ⟨F, hF⟩ : ∃ F : Finset G.K, ∀ b, b ∈ F ↔ b ∈ insert 0 Ψ ∨ b ∈ Set.range G.ξ :=
    ⟨insert 0 Ψ ∪ Finset.univ.image G.ξ, fun b => by rw [Finset.mem_union]; simp⟩
  have root_group_element : ∀ i, G.x i ∈ integral_closure_with_rationals G.ξ := fun i => by
    obtain ⟨f, h⟩ := G.to_mvpolynomial i
    have := mul_mem (mem_adjoin_of_ratCast G.ξ (G.M : ℚ)⁻¹) (h ▸ aeval_in_subfield (integral_closure_with_rationals G.ξ) (mem_adjoin_of_mem_transcendence_valuation_bounds _) f : (G.M : G.K) * G.x i ∈ integral_closure_with_rationals G.ξ)
    rwa [Rat.cast_inv, Rat.cast_natCast, inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 G.pos.ne')] at this
  have function_definable : ∀ b : F, b.1 ∈ integral_closure_with_rationals G.x ∧ b.1 ∈ integral_closure_with_rationals G.ξ := fun b => ((hF _).1 b.2).elim (fun h => ⟨subset_transcendence_valuation_bounds (hΨ _ h), integral_closure_monotone_diophantine_approximation_valuation_3 root_group_element (hΨ _ h)⟩)
    fun ⟨o, h⟩ => h ▸ ⟨G.val_in_ring_of_int o, mem_adjoin_of_mem_transcendence_valuation_bounds _ o⟩
  obtain ⟨M, M0, hM⟩ := uniform_denominator_clearing_integral_closure_denominator_clearing (ι := F) Finset.univ (over_element_in_subring G.ξ) fun b => integral_element_has_integer_multiple (function_definable b).2
  obtain ⟨q, Y, hq, scaling_factor_existence⟩ := exists_b_matching_v fun b : F => hM b (Finset.mem_univ b)
  obtain ⟨c₁, hc₁⟩ : ∃ c₁, ∀ t, (∀ i, t i ∈ Ψ) → cl t ≤ c₁ :=
    ⟨(Fintype.piFinset fun _ => Ψ).sup cl, fun t h => Finset.le_sup (Fintype.mem_piFinset.2 h)⟩
  obtain ⟨g, hg⟩ : ∃ g, g = (Y + 1) * (a + 1) + M := ⟨_, rfl⟩
  have pd := (matrix_quadratic_form_bounds.number_theoretic_transfer.height_bound_thue_siegel.rho_structure.identity_is_polynomial_growth.mul (.const a)).mul (.const (Y ^ Fintype.card F))
  have growth_subalgebra : ∀ {n d}, matrix_quadratic_form_bounds.number_theoretic_transfer.height_bound_thue_siegel.rho_structure n → matrix_quadratic_form_bounds.number_theoretic_transfer.height_bound_thue_siegel.rho_structure d → matrix_quadratic_form_bounds.number_theoretic_transfer.height_bound_thue_siegel.rho_structure fun P => bound_q_P (n P) (d P) P := fun n d =>
    (((matrix_quadratic_form_bounds.number_theoretic_transfer.height_bound_thue_siegel.rho_structure.const 2).mul .identity_is_polynomial_growth).mul (n.mul d)).add (.const 1)
  have iterate_bound_by_next_a := growth_subalgebra (.const Ψ.card) (pd.mul (.const g))
  have pr := matrix_quadratic_form_bounds.number_theoretic_transfer.height_bound_thue_siegel.rho_structure.const (C.r 3 + 1)
  obtain ⟨c, hc⟩ := (((((matrix_quadratic_form_bounds.number_theoretic_transfer.height_bound_thue_siegel.rho_structure.const m).mul ((pr.mul (iterate_bound_by_next_a.add (.const 1))).mul ((pd.mul iterate_bound_by_next_a).mul (.const g)))).add (pd.mul iterate_bound_by_next_a)).add
    (pr.mul iterate_bound_by_next_a)).add (growth_subalgebra (iterate_bound_by_next_a.pow Ψ.card) ((pd.mul iterate_bound_by_next_a).mul (.const g)))).add ((iterate_bound_by_next_a.pow Ψ.card).add (.const (c₁ + (M * G.M + 1))))
  refine ⟨c + c₁, fun y k η U N₀ v P s pt opaque_X_property_from_group_data hs block_sign_matrix hpr lie_adjoint_and_bilinear_forms hk n0 hp h0 hQ => ?_⟩
  replace hc := (hc P lie_adjoint_and_bilinear_forms).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_right c c₁))
  beta_reduce at hc
  generalize P ^ (c + c₁) = B at hc ⊢
  have := opaque_X_property_from_group_data.2.1
  have : NumberField k := NumberField.of_module_finite ℚ _
  have eta_pos := hs.1
  have bounded_by_rho : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 M0.ne'
  replace scaling_factor_existence : ∀ b : F, q.eval₂ (eval_ring_hom_transcendence_valuation_bounds_3 fun o : Option _ => o.elim ζ (proportional_entries_from (C.θ 3) c₀ y)) (M * val pt b) = 0 := fun b => by
    have := valuation_injectivity_ring_hom.ring_hom_preserves_polynomial_root pt G.val_in_ring_of_int (mul_mem (natCast_mem _ M) (function_definable b).1) (scaling_factor_existence b)
    rwa [funext hp, val_map_mul pt (natCast_mem _ M) (function_definable b).1, val_phi_nat_cast] at this
  obtain ⟨k₀, _, l₀, conditional_vector_map, r₀⟩ := pair_action_identity k
  obtain ⟨k₁, _, l₁, mk, r₁⟩ := root_extension_degree_bound k₀ hq.1 (Option.forall.2 ⟨conditional_vector_map, fun c => l₀ (opaque_X_property_from_group_data.2.2.2 c c₀)⟩) scaling_factor_existence
  replace r₁ := r₁.trans (Nat.mul_le_mul (r₀.trans (Nat.mul_le_mul_right a hk)) (Nat.pow_le_pow_left hq.2.1 _))
  generalize P * a * Y ^ Fintype.card F = d at hc r₁
  obtain ⟨t, real_commutation_property, t0, t1, t2⟩ := nonzero_element_existence hs n0
  have hb : ∀ b, b ∈ insert 0 Ψ ∨ b ∈ Set.range G.ξ → val pt b ∈ k₁ ∧ ∀ (k' : vector_field_and_frame_conditions) [NumberField k'], k₁ ≤ k' → ∀ x : k',
      x = val pt b → Height.logHeight₁ x ≤ Module.finrank ℚ k' * (g * (η + 1)) := fun b h => by
    have i := mul_mem (inv_mem (natCast_mem k₁ M)) (mk ⟨b, (hF b).2 h⟩)
    rw [inv_mul_cancel_left₀ bounded_by_rho] at i
    have l := le_add_of_nonneg_right (a := η) a.cast_nonneg
    obtain ⟨u1, double_submodule_via_product⟩ := bounded_integral_power_and_root hq (eta_pos.trans l) t0 (scaling_factor_existence ⟨b, (hF b).2 h⟩) (t1.mono l) (Option.forall.2 ⟨t1.mul ho, fun c => (t2 c).mono l⟩)
    have triple_product_of_t_minus_one_is_zero : bounded_integral_element_diophantine_approximation_valuation_3 M M := ⟨by simpa using isIntegral_algebraMap (R := ℤ) (A := ℂ) (x := M), fun σ => by
      rw [map_natCast, Complex.norm_natCast]; linarith [Real.add_one_le_exp M]⟩
    have u4 : ((Y + 1 : ℕ) : ℝ) * (η + a + 1) + M ≤ g * (η + 1) := by
      rw [hg]; push_cast
      nlinarith [mul_nonneg (mul_nonneg (show (0 : ℝ) ≤ Y + 1 by positivity) a.cast_nonneg) eta_pos, mul_nonneg M.cast_nonneg eta_pos]
    exact ⟨i, fun k' _ le x e => main_theorem_17 x (mul_mem (pow_mem (le (l₁ (l₀ real_commutation_property))) Y) (natCast_mem k' M)) (mul_ne_zero (pow_ne_zero Y t0) bounded_by_rho)
      ((u1.mul triple_product_of_t_minus_one_is_zero).mono u4) (by rw [e, mul_assoc]; exact double_submodule_via_product.mono ((le_add_of_nonneg_right M.cast_nonneg).trans u4))⟩
  obtain ⟨f, hf⟩ : ∃ f : Ψ → k₁, ∀ ψ, (f ψ : ℂ) = val pt ψ := ⟨fun ψ => ⟨_, (hb ψ (.inl (Finset.mem_insert_of_mem ψ.2))).1⟩, fun _ => rfl⟩
  have f_i_nonzero : ∀ ψ, f ψ ≠ 0 := fun ψ e => h0 ψ ψ.2 ((hf ψ).symm.trans (congrArg Subtype.val e))
  have bound_iterated := unit_factor_two (n := Ψ.card) (d := d * g) eta_pos lie_adjoint_and_bilinear_forms (A := bound_q_P _ _ P) rfl
  have mem_A_zero_iff : 0 < bound_q_P Ψ.card (d * g) P := Nat.succ_pos _
  generalize bound_q_P Ψ.card (d * g) P = A at hc bound_iterated mem_A_zero_iff
  have k_leq_R_bound := unit_factor_two (n := A ^ Ψ.card) (d := d * A * g) eta_pos lie_adjoint_and_bilinear_forms (A := bound_q_P _ _ P) rfl
  have A1 : 0 < bound_q_P (A ^ Ψ.card) (d * A * g) P := Nat.succ_pos _
  generalize bound_q_P (A ^ Ψ.card) (d * A * g) P = A' at hc k_leq_R_bound A1
  let ex : (Ψ → Fin A) → G.K → ℕ := fun a ψ => if h : ψ ∈ Ψ then a ⟨ψ, h⟩ else 0
  refine (main_conjunction_structure.inst_or (· ∣ M * G.M) (M * G.M).cast_nonneg (by positivity)
    (fun s h => sum_log_primes_bound_diophantine_approximation_valuation_3_2 (Nat.mul_pos M0 G.pos) s fun p b => ⟨(hQ p (h p b).1).1, (h p b).2⟩) fun s₁ _ h₁ =>
    main_conjunction_structure.inst_or (fun p => ∃ ψ, valuation_bounded_by_prime_power k₁ (f ψ) A p) (b := (η / P + 1) / 2) (b' := (η / P + 1) / 2) (n := B) (by positivity) (by positivity)
      (fun s h => (diophantine_union (fun ψ => valuation_bounded_by_prime_power k₁ (f ψ) A) (fun _ => (d * g : ℕ) * (η + 1) / A) s (fun p b => (h p b).2) fun ψ => delta_pow_lower_bound hB mem_A_zero_iff
        (((hb ψ (.inl (Finset.mem_insert_of_mem ψ.2))).2 k₁ le_rfl _ (hf ψ)).trans (by rw [Nat.cast_mul, mul_assoc]; gcongr))
        (f_i_nonzero ψ)).trans (by simpa using bound_iterated)) fun s₂ _ h₂ => (main_conjunction_structure.covers_log_bound_uniform_additive (ι := Ψ → Fin A) (n := 1) (b := (d * A * g : ℕ) * (η + 1) / A' + 0)
      (fun a => matrix_auxiliary_linear_relation_existence (C.𝒯 3) (proportional_entries_from (C.θ 3) c₀ y) G.M Ψ (val pt) (ex a)) (by positivity) (fun p b => ?_) fun a s ne h => ?_).mono
      (fun _ => id) (by simpa using (by omega : A ^ Ψ.card ≤ B)) (by simpa using k_leq_R_bound)).mono (fun _ => id) le_rfl ?_
  · obtain ⟨b, nb⟩ := h₂ p b
    obtain ⟨b, nd⟩ := h₁ p b
    obtain ⟨pp, O, vp, mem, option_condition⟩ := hQ p b
    have wp := (valuation_lt_one_comap_iff (algebraMap k₁ ℂ) O (p : k₁)).2 (by simpa using vp)
    obtain ⟨π, -, h_valuation_lt_one, max_bound_bounded_arithmetic_instances_3_2, col_defect_vanishes⟩ := equiv_extension_preserves_injectivity _ (Nat.cast_ne_zero.2 pp.ne_zero) wp
    choose j hj using fun ψ => col_defect_vanishes (f ψ) (by
      have := (O.valuation_le_one_iff _).2 (mem_iff_valuation_subring_transcendence_valuation_bounds_2.1 (mem_adjoin_iff_isIntegral_transcendence_valuation_bounds.2 ⟨q, hq.1, scaling_factor_existence ⟨ψ, (hF _).2 (.inl (Finset.mem_insert_of_mem ψ.2))⟩⟩) O
        (Option.forall.2 ⟨matrix_quadratic_form_bounds.valuation_gauss_sum_transcendence.integral_implies_mem_R O z.1, mem⟩))
      rwa [map_mul, valuation_nat_eq_one_when_coprime O vp pp fun h => nd (h.mul_right _), one_mul, O.valuation_le_one_iff, ← hf] at this) (f_i_nonzero ψ)
    refine ⟨fun ψ => ⟨j ψ, not_le.1 fun c => nb ⟨ψ, f_i_nonzero ψ, pp, _, π, wp, h_valuation_lt_one, (hj ψ).trans_le (pow_le_pow_right_of_le_one' h_valuation_lt_one.le c)⟩⟩,
      pp, O, π, vp, valuation_nat_eq_one_when_coprime O vp pp fun h => nd (h.mul_left _), (valuation_lt_one_comap_iff _ O π).1 h_valuation_lt_one, mem, fun T h => (valuation_le_comap_iff _ O
        ⟨_, prod_mem fun c _ => l₁ (l₀ (opaque_X_property_from_group_data.2.2.2 c c₀))⟩ π).1 (max_bound_bounded_arithmetic_instances_3_2 _ ((valuation_lt_one_comap_iff _ O _).2 (option_condition T h))), fun ψ h => ?_⟩
    have := hj ⟨ψ, h⟩
    rw [← map_pow, matrix_quadratic_form_bounds.valuation_gauss_sum_transcendence.comap_valuation_eq_iff_valuation_gauss_sum_transcendence, map_pow, map_pow] at this
    simp only [ex, dif_pos h]
    exact (congrArg _ (hf ⟨ψ, h⟩).symm).trans this
  · obtain ⟨t, iterated_power_tower_bounded_height_finiteness⟩ := tow (ex a)
    have := hc₁ t iterated_power_tower_bounded_height_finiteness.2.1
    exact (nonvanishing_persists_on_closed_ball_valuation_transfer_conjugation t _ iterated_power_tower_bounded_height_finiteness y k₁ η U N₀ v s pt g _ A A' B opaque_X_property_from_group_data.1 eta_pos block_sign_matrix hpr n0 hp (fun ψ h => ⟨h0 ψ h, by simp only [ex, dif_pos h]; exact (a _).2⟩)
      hb (Nat.mul_le_mul_right A r₁) A1 (by omega) ne h).mono (fun _ h => h.mono eta_pos le_rfl (by omega)) le_rfl le_rfl
  · have : ((M * G.M + 1 : ℕ) : ℝ) ≤ B := Nat.cast_le.2 (by omega)
    rw [Nat.cast_succ] at this
    linarith
end

end almost_complex_lattice_automorphic.H.U
