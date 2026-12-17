import Proofs.diophantine_approximation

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

theorem delta_pow_lower_bound (hB : matrix_quadratic_form_bounds.number_theoretic_transfer.prime_field_extension) {k : vector_field_and_frame_conditions} [NumberField k] {x : k} {A : ℕ} {H : ℝ} (mem_A_zero_iff : 0 < A) (h : Height.logHeight₁ x ≤ H)
    (x0 : x ≠ 0) (s : Finset ℕ) (hs : ∀ p ∈ s, valuation_bounded_by_prime_power k x A p) : ∑ p ∈ s, Real.log p ≤ H / A :=
  (le_div_iff₀' (Nat.cast_pos.2 mem_A_zero_iff)).2 ((hB k x A s x0 fun p b => (hs p b).2).trans h)
def matrix_auxiliary_linear_relation_existence {K : Type} {r : ℕ} (𝒯 : Finset (Finset (Fin r))) (u : Fin r → ℂ) (M : ℕ) (Ψ : Finset K) (f : K → ℂ) (a : K → ℕ) (p : ℕ) : Prop :=
  p.Prime ∧ ∃ (O : ValuationSubring ℂ) (π : ℂ), O.valuation (p : ℂ) < 1 ∧ O.valuation (M : ℂ) = 1 ∧ O.valuation π < 1 ∧ (∀ c, u c ∈ O) ∧
    (∀ T ∈ 𝒯, O.valuation (∏ c ∈ T, u c) ≤ O.valuation π) ∧ ∀ ψ ∈ Ψ, O.valuation (f ψ) = O.valuation π ^ a ψ
variable (loc : bounded_degree_bound_property_equivariant_pair_congruence) (hB : matrix_quadratic_form_bounds.number_theoretic_transfer.prime_field_extension) (hH : matrix_quadratic_form_bounds.number_theoretic_transfer.solution_set_linear_encoding) (z : is_admissible_algebraic_number C ζ) (eval_shift_hom : commutativity_under_transfer C) (G : isomorphism_data_affine_map_intertwining (Option (Fin (C.r 3)))) {Ψ : Finset G.K}
  {N e : ℕ} (triangular_action_conditions : 0 < N) (e0 : 0 < e) (hΨ : ∀ ψ ∈ insert 0 Ψ, ψ ∈ over_element_in_subring G.x) (block_extract_lower_right : ∀ o, G.M * G.ξ o ∈ insert 0 Ψ) {c₀ : Fin (C.r 3)} {p₀}
  (x0 : p₀ ∈ D.X) (n₀ : C.θ 3 p₀ c₀ ≠ 0) (hj : ∀ o, G.j (G.ξ o) = o.elim ζ (proportional_entries_from (C.θ 3) c₀ p₀))
  (E : extended_configuration_data (C.r 3) (↥(insert 0 Ψ) ⊕ Fin G.n) ↪ Fin m)
include loc hB hH z eval_shift_hom triangular_action_conditions e0 hΨ block_extract_lower_right x0 n₀ hj E
theorem pushforward_witness_existence (t : Fin G.n → G.K) : ∃ c : ℕ, ∀ a, coeff_ratio_eq Ψ N e a t → ∀ y (k : vector_field_and_frame_conditions) [NumberField k] (η : ℝ) U N₀ v (s : Finset ℕ)
    (pt : integral_closure_with_rationals G.x →+* ℂ) (g d A A' B : ℕ), y ∈ D.X → 0 ≤ η → unimodular_closure_property D U y → D.projection_structure_step_filtration_projection U N₀ v → C.θ 3 y c₀ ≠ 0 →
    (∀ o, val pt (G.ξ o) = o.elim ζ (proportional_entries_from (C.θ 3) c₀ y)) → (∀ ψ ∈ Ψ, val pt ψ ≠ 0 ∧ a ψ < A) →
    (∀ b, b ∈ insert 0 Ψ ∨ b ∈ Set.range G.ξ → val pt b ∈ k ∧ ∀ (k' : vector_field_and_frame_conditions) [NumberField k'], k ≤ k' → ∀ x : k', x = val pt b →
      Height.logHeight₁ x ≤ Module.finrank ℚ k' * (g * (η + 1))) → Module.finrank ℚ k * A ≤ d → 0 < A' →
    m * ((C.r 3 + 1) * (A + 1) * (d * g)) + d + (C.r 3 + 1) * A + A' + c ≤ B → s.Nonempty →
    (∀ p ∈ s, matrix_auxiliary_linear_relation_existence (C.𝒯 3) (proportional_entries_from (C.θ 3) c₀ y) G.M Ψ (val pt) a p) → main_conjunction_structure (compatible_subring_structure C ζ m₀ m c B η y v) 1 ((d * g : ℕ) * (η + 1) / A' + 0) s := by
  by_cases ht : AlgebraicIndependent ℚ t
  swap
  · exact ⟨0, fun a h => absurd h.1 ht⟩
  obtain ⟨c, hL⟩ := loc D C ζ z m₀ G.n N e G.M G.K G.j Ψ t (fun o => G.M * G.ξ o) c₀ p₀ x0 eval_shift_hom triangular_action_conditions e0 G.pos n₀
    (ht.isTranscendenceBasis_of_trdeg_le_of_finite G.bas.cardinalMk_eq_trdeg.ge) fun o => ⟨block_extract_lower_right o, by rw [map_mul, map_natCast, hj]⟩
  refine ⟨c, fun a tow y k _ η U N₀ v s pt g d A A' B hy eta_pos block_sign_matrix hpr n0 hp h0 hb hd mem_A_zero_iff hc ⟨p₁, h₁⟩ hQ => ?_⟩
  rw [add_mul _ 1 A, one_mul] at hc
  choose! pp O π vp unit_divisor h_valuation_lt_one mem option_condition ord using hQ
  have vb : ∀ o, val pt (G.M * G.ξ o) = G.M * o.elim ζ (proportional_entries_from (C.θ 3) c₀ y) := fun o => by
    rw [val_map_mul pt (natCast_mem _ _) (G.val_in_ring_of_int o), val_phi_nat_cast, hp]
  obtain ⟨T, hT, spec_condition_a⟩ := (C.base 3 three_pos dvd_rfl).1.model.Z_F_family y hy
  replace spec_condition_a : ∀ c ∈ T, proportional_entries_from (C.θ 3) c₀ y c ≠ 0 := fun c h => div_ne_zero (Finset.prod_ne_zero_iff.1 spec_condition_a c h) n0
  have h_existence_3 : ∀ c ∈ T, G.M * G.ξ (some c) ∈ Ψ := fun c h => (Finset.mem_insert.1 (block_extract_lower_right _)).resolve_left fun q =>
    mul_ne_zero (Nat.cast_ne_zero.2 G.pos.ne') (spec_condition_a c h) ((vb (some c)).symm.trans (by rw [q, val_phi_zero]))
  obtain ⟨S, S1, ⟨ψ₁, q₁, a₁⟩, extended_structure_polynomial_ring_hom_triangulation⟩ : ∃ S ≤ C.r 3 * A, (∃ ψ ∈ Ψ, a ψ ≠ 0) ∧
      ∀ p ∈ s, (O p).valuation (∏ c ∈ T, proportional_entries_from (C.θ 3) c₀ y c) = (O p).valuation (π p) ^ S := by
    have k : ∀ p ∈ s, (O p).valuation (∏ c ∈ T, proportional_entries_from (C.θ 3) c₀ y c) = (O p).valuation (π p) ^ ∑ c ∈ T, a (G.M * G.ξ (some c)) :=
      fun p h => by
      rw [map_prod, ← Finset.prod_pow_eq_pow_sum]
      exact Finset.prod_congr rfl fun c b => by rw [← ord p h _ (h_existence_3 c b), vb, map_mul, unit_divisor p h, one_mul]; rfl
    obtain ⟨c, b, q⟩ := Finset.exists_ne_zero_of_sum_ne_zero fun q => ((option_condition p₁ h₁ T hT).trans_lt (h_valuation_lt_one p₁ h₁)).ne
      ((k p₁ h₁).trans ((congrArg _ q).trans (pow_zero _)))
    exact ⟨_, (Finset.sum_le_card_nsmul _ _ _ fun c b => (h0 _ (h_existence_3 c b)).2.le).trans
      (Nat.mul_le_mul_right _ (T.card_le_univ.trans_eq (Fintype.card_fin _))), ⟨_, h_existence_3 c b, q⟩, k⟩
  have i₁ := fun {ψ} (h : ψ ∈ Ψ) => Finset.mem_insert_of_mem (b := 0) h
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (val pt ψ₁) (Nat.pos_of_ne_zero a₁)
  obtain ⟨k', _, le, option_degree_weight, rk⟩ := root_extension_degree_bound k (Polynomial.monic_X_pow_sub_C (MvPolynomial.X ()) a₁) (u := fun _ => val pt ψ₁)
    (fun _ => (hb _ (.inl (i₁ q₁))).1) (a := fun _ : Unit => w) fun _ => by simp [eval_ring_hom_transcendence_valuation_bounds_3, hw]
  rw [Polynomial.natDegree_X_pow_sub_C, Fintype.card_unit, pow_one] at rk
  replace rk := (rk.trans (Nat.mul_le_mul_left _ (h0 _ q₁).2.le)).trans hd
  lift w to k' using option_degree_weight ()
  have w_is_grade_zero : w ≠ 0 := by rintro rfl; exact (h0 _ q₁).1 (hw.symm.trans (zero_pow a₁))
  have valuation_power_set_bound : ∀ p ∈ s, (O p).valuation (π p) = (O p).valuation w := fun p h =>
    (pow_left_inj₀ zero_le zero_le a₁).1 (by rw [← ord p h _ q₁, ← hw, map_pow])
  obtain ⟨f, hf⟩ : ∃ f : G.K → k', ∀ b, b ∈ insert 0 Ψ ∨ b ∈ Set.range G.ξ → (f b : ℂ) = val pt b :=
    ⟨fun b => if h : _ then ⟨_, le (hb b h).1⟩ else 0, fun b h => by simp only [dif_pos h]⟩
  have stabilizer_fixed_3 : ∀ o, (f (G.ξ o) : ℂ) = o.elim ζ (proportional_entries_from (C.θ 3) c₀ y) := fun o => (hf _ (.inr ⟨o, rfl⟩)).trans (hp o)
  have param_power : ∀ T : Finset _, ((∏ c ∈ T, f (G.ξ (some c)) : k') : ℂ) = ∏ c ∈ T, proportional_entries_from (C.θ 3) c₀ y c := fun T => by simp [stabilizer_fixed_3]
  obtain ⟨H, d_n_times_sum_squared_plus_one⟩ : ∃ H : ℝ, H = (d * g : ℕ) * (η + 1) := ⟨_, rfl⟩
  have H0 : 0 ≤ H := by rw [d_n_times_sum_squared_plus_one]; positivity
  have hh : ∀ b, b ∈ insert 0 Ψ ∨ b ∈ Set.range G.ξ → Height.logHeight₁ (f b) ≤ H := fun b h =>
    ((hb b h).2 k' le _ (hf b h)).trans (by rw [d_n_times_sum_squared_plus_one, Nat.cast_mul, mul_assoc]; gcongr)
  have hz : Height.logHeight₁ w ≤ H := by
    have := hh _ (.inl (i₁ q₁))
    rw [show f ψ₁ = w ^ a ψ₁ from Subtype.ext ((hf _ (.inl (i₁ q₁))).trans hw.symm), Height.logHeight₁_pow] at this
    exact (le_mul_of_one_le_left (Height.zero_le_logHeight₁ _) (Nat.one_le_cast.2 (Nat.pos_of_ne_zero a₁))).trans this
  have h_z_pow_eq : ∀ {i j : ℕ}, i ≤ j → Height.logHeight₁ (w ^ i) ≤ j * H := fun h => by
    rw [Height.logHeight₁_pow]; exact mul_le_mul (Nat.cast_le.2 h) hz (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
  have hP := predicate_multiplicative_over_product (fun c => hh _ (.inr ⟨some c, rfl⟩)) H0
  refine main_conjunction_structure.inst_or (valuation_bounded_by_prime_power k' w A') (by positivity) le_rfl (fun s h => delta_pow_lower_bound hB mem_A_zero_iff (d_n_times_sum_squared_plus_one ▸ hz) w_is_grade_zero s fun p b => (h p b).2) fun s' _ h => .one_2 ?_
  obtain ⟨y', yz, h_cubic_result, diophantine_soln, h_eventual_log_bound, -, h_aux_property_2, h_aux_conclusion, cubic_diophantine_bound_for_helper_fn⟩ := coord_change_map E c₀ false w (f (G.ξ none)) (fun _ => w ^ S / ∏ c ∈ T, f (G.ξ (some c)))
    (fun _ c => f (G.ξ (some c))) (fun _ => 0) (fun T => if T ∈ C.𝒯 3 then (∏ c ∈ T, f (G.ξ (some c))) / w else 0)
    (Sum.elim (fun ψ => f ψ.1) fun i => f (t i) / w ^ a (t i))
  have hat : shift_le_x (branching_selector E c₀ false) ζ (fun _ => y) fun i => y' i := ⟨by simp only [h_cubic_result, stabilizer_fixed_3]; rfl, fun j => ⟨hy, n0, fun c => by
    simp only [h_eventual_log_bound, stabilizer_fixed_3]; rfl⟩⟩
  obtain ⟨σ, Y_sum_component⟩ : ∃ σ : G.K → Fin m, ∀ ψ ∈ insert 0 Ψ, y' (σ ψ) = f ψ :=
    ⟨fun ψ => if h : _ then E (.inr (.inr (.inr (.inr (.inr (.inl ⟨ψ, h⟩)))))) else E (.inl true), fun ψ h => by simp only [dif_pos h, h_aux_conclusion]; rfl⟩
  have r1 := mul_nonneg (C.r 3).cast_nonneg H0
  have r2 := mul_nonneg A.cast_nonneg H0
  have minimum_exponential_sum_implies_zero_derivative := mul_nonneg (C.r 3 * A).cast_nonneg H0
  refine ⟨branching_selector E c₀ false, fun _ => y, k', ‹_›, y', fun p => (O p).comap (algebraMap k' ℂ), rfl, hat, by rwa [yz], by omega,
    (log_height_option_bound_diophantine_approximation_valuation_3 hH (cubic_diophantine_bound_for_helper_fn (Height.logHeight₁ · ≤ (C.r 3 * A : ℕ) * H + C.r 3 * H + A * H + H) (by rw [Height.logHeight₁_zero]; linarith)
      (by linarith) (by linarith [hh _ (.inr ⟨none, rfl⟩)]) (fun _ => (log_height_quotient_subadditivity _ _).trans (by linarith [h_z_pow_eq S1, hP T]))
      (fun _ c => by linarith [hh _ (.inr ⟨some c, rfl⟩)]) (fun _ => by rw [Height.logHeight₁_zero]; linarith) (fun T => by
        split_ifs
        exacts [(log_height_quotient_subadditivity _ _).trans (by linarith [hP T]), by rw [Height.logHeight₁_zero]; linarith]) (Sum.forall.2
      ⟨fun ψ => (hh _ (.inl ψ.2)).trans (by linarith), fun i => (log_height_quotient_subadditivity _ _).trans (by
        linarith [hh _ (.inl (i₁ (tow.2.1 i))), h_z_pow_eq (h0 _ (tow.2.1 i)).2.le])⟩))).trans ?_, fun P bounded_finite_fiber_structure => ⟨⟨⟨T, hT, S, by omega,
      nofun, fun j => ?_⟩, nofun, fun _ T h => by simp only [h_eventual_log_bound, yz, h_aux_property_2, if_pos h, mul_div_cancel₀ _ w_is_grade_zero]⟩,
    hL a m _ σ (fun i => E (.inr (.inr (.inr (.inr (.inr (.inr i))))))) _ k' y' U N₀ P v s' _ tow rfl nofun hat (by omega) (by rwa [yz])
      block_sign_matrix hpr (fun F q => (algebraMap k' ℂ).injective ?_) (fun o => Subtype.ext ?_)
      (fun i => by rw [Y_sum_component _ (i₁ (tow.2.1 i)), yz, h_aux_conclusion, Sum.elim_inr, mul_div_cancel₀ _ (pow_ne_zero _ w_is_grade_zero)]) fun p b => ?_⟩⟩
  · have : ((m * ((C.r 3 + 1) * (A + 1) * (d * g)) : ℕ) : ℝ) ≤ B := Nat.cast_le.2 (by omega)
    refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_right this (by positivity))
    rw [d_n_times_sum_squared_plus_one]; push_cast; ring
  · simp only [diophantine_soln, h_eventual_log_bound, yz]
    exact div_mul_cancel₀ _ fun q => Finset.prod_ne_zero_iff.2 spec_condition_a ((param_power T).symm.trans (congrArg Subtype.val q))
  · have := val_phi_aeval pt (fun ψ : ↥(insert 0 Ψ) => subset_transcendence_valuation_bounds (hΨ _ ψ.2)) F
    rw [q, val_phi_zero] at this
    rw [map_zero, this]
    exact (MvPolynomial.comp_aeval_apply _ (algebraMap k' ℂ).toIntAlgHom F).trans
      (congrArg (aeval · F) (funext fun ψ => (congrArg Subtype.val (Y_sum_component _ ψ.2)).trans (hf _ (.inl ψ.2))))
  · rw [Y_sum_component _ (block_extract_lower_right o), hf _ (.inl (block_extract_lower_right o)), vb]
    cases o <;> simp [h_cubic_result, h_eventual_log_bound, stabilizer_fixed_3]
  obtain ⟨b, nb⟩ := h p b
  have wp := (valuation_lt_one_comap_iff (algebraMap k' ℂ) (O p) (p : k')).2 (by simpa using vp p b)
  have w_of_EE_identity := (valuation_power_set_bound p b).ge.trans_lt (h_valuation_lt_one p b)
  have minimal_bound_implies_main : ∀ ψ ∈ Ψ, (O p).valuation (f ψ) = (O p).valuation w ^ a ψ := fun ψ q => by rw [hf _ (.inl (i₁ q)), ord p b _ q, valuation_power_set_bound p b]
  obtain ⟨ϖ, -, consequence, max_bound_bounded_arithmetic_instances_3_2, col_defect_vanishes⟩ := equiv_extension_preserves_injectivity _ (Nat.cast_ne_zero.2 (pp p b).ne_zero) wp
  obtain ⟨i, hi⟩ := col_defect_vanishes w (((O p).valuation_le_one_iff _).1 w_of_EE_identity.le) w_is_grade_zero
  refine ⟨pp p b, wp, cubic_diophantine_bound_for_helper_fn (fun x => (x : ℂ) ∈ O p) (zero_mem _) (((O p).valuation_le_one_iff _).1 w_of_EE_identity.le)
    (stabilizer_fixed_3 none ▸ matrix_quadratic_form_bounds.valuation_gauss_sum_transcendence.integral_implies_mem_R _ z.1) (fun _ => ?_) (fun _ c => stabilizer_fixed_3 (some c) ▸ mem p b c) (fun _ => zero_mem _) (fun T => ?_)
    (Sum.forall.2 ⟨fun ψ => ?_, fun i => ?_⟩), fun ψ q => ⟨by have := (h0 ψ q).2; omega, by
      rw [Y_sum_component _ (i₁ q), yz, ← map_pow, matrix_quadratic_form_bounds.valuation_gauss_sum_transcendence.comap_valuation_eq_iff_valuation_gauss_sum_transcendence, map_pow, map_pow]; exact minimal_bound_implies_main ψ q⟩, ϖ, i,
    Nat.pos_of_ne_zero fun q => ((valuation_lt_one_comap_iff _ _ _).2 w_of_EE_identity).ne (by rw [hi, q, pow_zero]), not_lt.1 fun q => nb ⟨w_is_grade_zero, pp p b, _, ϖ, wp, consequence,
      hi.trans_le (pow_le_pow_right_of_le_one' consequence.le (by omega))⟩, consequence, max_bound_bounded_arithmetic_instances_3_2, by rwa [yz]⟩ <;> rw [← ValuationSubring.valuation_le_one_iff]
  · rw [IntermediateField.coe_div, param_power, IntermediateField.coe_pow, map_div₀, map_pow, extended_structure_polynomial_ring_hom_triangulation p b, valuation_power_set_bound p b]
    exact div_le_one_of_le₀ le_rfl zero_le
  · split_ifs with q
    · rw [IntermediateField.coe_div, param_power, map_div₀]
      exact div_le_one_of_le₀ ((option_condition p b T q).trans_eq (valuation_power_set_bound p b)) zero_le
    · simp
  · rcases Finset.mem_insert.1 ψ.2 with q | q
    · rw [Sum.elim_inl, hf _ (.inl ψ.2), q, val_phi_zero, map_zero]; exact zero_le
    · exact (minimal_bound_implies_main _ q).trans_le (pow_le_one' w_of_EE_identity.le _)
  · rw [Sum.elim_inr, IntermediateField.coe_div, IntermediateField.coe_pow, map_div₀, map_pow, minimal_bound_implies_main _ (tow.2.1 i)]
    exact div_le_one_of_le₀ le_rfl zero_le

end almost_complex_lattice_automorphic.H.U
