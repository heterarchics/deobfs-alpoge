import Proofs.ramification_bigm_condition
import Proofs.valuation_height_diophantine
import Proofs.transcendence_height_bounds

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace almost_complex_lattice_automorphic.H.U.structure_jordan_hom_data
open Matrix Complex matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds matrix_quadratic_form_bounds.number_theoretic_transfer.height_bound_thue_siegel
open MvPolynomial (aeval)
open matrix_quadratic_form_bounds.F (proportional_entries_from)
open matrix_quadratic_form_bounds.number_theoretic_transfer (valuation_ring_contraction)
open theta_series_lie_algebra.height_bounds_and_theta_series_approximation (ht p_adic_condition)
open automorphic_transfer_framework.R (transcendental_witness)
open NumberField almost_complex_lattice_automorphic.H.countability_and_automorphisms Height Module Classical
open fast_growing_bounds_algebraic.bounded_growth_height_transcendence (theta_function_properties_trace_identities_and_valuation_bounds valuation_injectivity_condition single_index implies_nine_le bounded_var bounded_zero_bounded_growth_height_transcendence exists_annihilating_poly_finite_family bound_A_monotone A_composition_law_bounded_growth_height_transcendence)
open approximation_growth_bounds (E_geq_R_monotone_lower_bound E_add_cancel E_monotone E_mono_left)
attribute [local irreducible] approximation_growth_bounds.E
variable {D : data_bundle_almost_complex_lattice_automorphic} {C : D.galois_descent_data_approximation_admissibility} {ζ : ℂ} {m m₀ : ℕ}
theorem height_bound_mv_polynomial_eval {κ : Type} [Fintype κ] {f : MvPolynomial κ ℤ} {Y : ℕ} (p : integer_matrix_properties f Y (2 ^ Y)) (k : vector_field_and_frame_conditions) [NumberField k] (u : κ → k) (H : ℝ)
    (d : (finrank ℚ k : ℝ) ≤ H) (h : ∀ c, logHeight₁ (u c) ≤ H) :
    logHeight₁ (aeval u f) ≤ ((Y + 1) ^ Fintype.card κ * (2 * 2 ^ Y + Fintype.card κ * Y + 1) : ℕ) * H := by
  obtain ⟨p1, p2⟩ := matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds.form_preservation_diophantine.poly_q_is κ f Y _ p
  have H0 := (cyclotomic_field_degree_at_least_one.trans_le d).le
  have submatrix_2 : ∀ {ι : Type} (x : ι → k) (g : ℝ) (s : Finset ι), (∀ i ∈ s, logHeight₁ (x i) ≤ g) →
      logHeight₁ (∑ i ∈ s, x i) ≤ s.card * (g + H) ∧ logHeight₁ (∏ i ∈ s, x i) ≤ s.card * g := fun x g s => by
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s m ih =>
      intro w
      obtain ⟨i_two_ge_one, inv_gamma_mul_eq_one⟩ := ih fun i c => w i (Finset.mem_cons_of_mem c)
      have := w a (Finset.mem_cons_self a s)
      rw [Finset.sum_cons, Finset.prod_cons, Finset.card_cons]
      push_cast
      exact ⟨by linarith [bound_add_diophantine_approximation_bounds_7 d (x a) (∑ i ∈ s, x i)], by linarith [logHeight₁_mul_le (x a) (∏ i ∈ s, x i)]⟩
  have dg : ∀ μ ∈ f.support, ∀ i, μ i ≤ Y := fun μ m i =>
    (MvPolynomial.monomial_le_degreeOf i m).trans ((MvPolynomial.degreeOf_le_totalDegree f i).trans p1)
  have cd : f.support.card ≤ (Y + 1) ^ Fintype.card κ := (Finset.card_le_card_of_injOn (t := Fintype.piFinset fun _ => Finset.range (Y + 1))
    (fun μ : κ →₀ ℕ => ⇑μ) (fun μ m => Fintype.mem_piFinset.2 fun i => Finset.mem_range.2 (Nat.lt_succ_of_le (dg μ m i)))
    DFunLike.coe_injective.injOn).trans_eq (by simp)
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  refine (submatrix_2 _ (2 * 2 ^ Y * H + Fintype.card κ * (Y * H)) _ fun μ m => (logHeight₁_mul_le _ _).trans (add_le_add ?_
    (submatrix_2 _ _ _ fun i _ => ?_).2)).1.trans ?_
  · have a := (submatrix_2 (fun _ => 1) H (Finset.range (f.coeff μ).natAbs) fun _ _ => by simpa using H0).1
    have b : ((f.coeff μ).natAbs : ℝ) ≤ 2 ^ Y := by rw [Nat.cast_natAbs, Int.cast_abs]; exact p2 μ
    rw [Finset.sum_const, Finset.card_range, nsmul_one] at a
    have c : logHeight₁ (algebraMap ℤ k (f.coeff μ)) = logHeight₁ ((f.coeff μ).natAbs : k) := by
      rcases Int.natAbs_eq (f.coeff μ) with e | e <;> conv_lhs => rw [e]
      · rw [map_natCast]
      · rw [map_neg, map_natCast, logHeight₁_neg]
    nlinarith
  · rw [logHeight₁_pow]
    exact mul_le_mul (Nat.cast_le.2 (dg μ m i)) (h i) (by rw [logHeight₁_eq_logHeight]; exact logHeight_nonneg _) Y.cast_nonneg
  · refine (mul_le_mul_of_nonneg_right (Nat.cast_le.2 cd) (by positivity)).trans_eq ?_
    push_cast
    ring
theorem root_height_bound_valuation_height_diophantine_approximation {κ : Type} [Fintype κ] {Y : ℕ} {q : Polynomial (MvPolynomial κ ℤ)} (hs : monic_bounded_coeff_condition q Y) :
    ∃ g ≤ (2 * Y + 1) * ((Y + 1) ^ Fintype.card κ * (2 * 2 ^ Y + Fintype.card κ * Y + 1) + 1), ∀ (k : vector_field_and_frame_conditions) [NumberField k] (u : κ → k) (b : k)
    (H : ℝ), (finrank ℚ k : ℝ) ≤ H → (∀ c, logHeight₁ (u c) ≤ H) → q.eval₂ (eval_ring_hom_transcendence_valuation_bounds_3 u) b = 0 → logHeight₁ b ≤ g * H := by
  have hq := hs.1
  have hg := fun i => height_bound_mv_polynomial_eval (hs.2.2 i)
  generalize (Y + 1) ^ Fintype.card κ * (2 * 2 ^ Y + Fintype.card κ * Y + 1) = G at hg ⊢
  have hG : ∀ i < q.natDegree, G ≤ G := fun _ _ => le_rfl
  refine ⟨(2 * q.natDegree + 1) * (G + 1), Nat.mul_le_mul_right _ (by have := hs.2.1; omega), fun k _ u b H d h e => ?_⟩
  rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, hq.coeff_natDegree, map_one, one_mul] at e
  generalize q.natDegree = n at hG e ⊢
  rcases n with _ | n
  · simp at e
  have H0 := (cyclotomic_field_degree_at_least_one.trans_le d).le
  have germ_at_zero := mul_nonneg G.cast_nonneg H0
  have := divX_eval2_identity (H := (G + 1) * H) (by linarith) b n (fun i => eval_ring_hom_transcendence_valuation_bounds_3 u (q.coeff i)) fun i a => (hg i k u H d h).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast (hG i (Nat.lt_succ_of_le a)).trans (Nat.le_succ G)) H0)
  rw [eq_neg_of_add_eq_zero_left e, logHeight₁_neg, logHeight₁_pow] at this
  push_cast at this ⊢
  linarith
section
variable (loc : automorphic_transfer_framework.R.localization_stability) (wt : theta_series_lie_algebra.height_bounds_and_theta_series_approximation.flat_instance_indexed_norm_entropy_fiber) (z : is_admissible_algebraic_number C ζ) (G : isomorphism_data_affine_map_intertwining (Option (Fin (C.r 3)))) {Ψ : Finset G.K}
  {N e : ℕ} (triangular_action_conditions : 0 < N) (e0 : 0 < e) (hΨ : ∀ ψ ∈ insert 0 Ψ, ψ ∈ over_element_in_subring G.x) (block_extract_lower_right : ∀ o, G.M * G.ξ o ∈ insert 0 Ψ) {c₀ : Fin (C.r 3)} {p₀}
  (x0 : p₀ ∈ D.X) (n₀ : C.θ 3 p₀ c₀ ≠ 0) (hj : ∀ o, G.j (G.ξ o) = o.elim ζ (proportional_entries_from (C.θ 3) c₀ p₀))
  (E : extended_configuration_data (C.r 3) (↥(insert 0 Ψ) ⊕ Fin G.n) ↪ Fin m) {X : ℕ} (hX : approximation_growth_bounds.growth_param_conditions X)
  (sz : C.r 3 + m₀ + G.n + N + e + G.M + Ψ.card < X) (fr : valuation_injectivity_condition C ζ m₀ X)
include loc wt z triangular_action_conditions e0 hΨ block_extract_lower_right x0 n₀ hj E hX sz fr
theorem valuation_condition_implies_property {c : ℕ} (e_map_i_idempotent : c = approximation_growth_bounds.E 9 X) (t : Fin G.n → G.K) (submatrix_2 : ∀ ψ ∈ Ψ, theta_function_properties_trace_identities_and_valuation_bounds t (N * ψ) X) :
    ∀ a, coeff_ratio_eq Ψ N e a t → ∀ y (k₀ k : vector_field_and_frame_conditions) [NumberField k₀] [NumberField k] (η : ℝ) (s : transcendental_witness)
    (pt : integral_closure_with_rationals G.x →+* ℂ) (g d A A' B : ℕ), y ∈ D.X → 0 ≤ η → k₀ ≤ k → C.θ 3 y c₀ ≠ 0 →
    (∀ o, val pt (G.ξ o) = o.elim ζ (proportional_entries_from (C.θ 3) c₀ y)) → (∀ ψ ∈ Ψ, val pt ψ ≠ 0 ∧ a ψ < A) →
    (∀ b, b ∈ insert 0 Ψ ∨ b ∈ Set.range G.ξ → val pt b ∈ k ∧ ∀ (k' : vector_field_and_frame_conditions) [NumberField k'], k ≤ k' → ∀ x : k', x = val pt b →
      logHeight₁ x ≤ finrank ℚ k' * (g * (η + 1))) → finrank ℚ k * A ≤ d * finrank ℚ k₀ → 0 < A' →
    m * ((C.r 3 + 1) * (A + 1) * g) + d + (C.r 3 + 1) * A + A' + c ≤ B → (∃ O, s O) →
    (∀ p, s p → matrix_auxiliary_linear_relation_existence (C.𝒯 3) (proportional_entries_from (C.θ 3) c₀ y) G.M Ψ (val pt) a p) → main_conjunction_structure k₀ (compatible_subring_structure C ζ m₀ m c B η k₀ y) 1 (d * (g * (η + 1)) / A' + 0) s := by
  intro a tow y k₀ k _ _ η s pt g d A A' B hy eta_pos l₀ n0 hp h0 hb hd mem_A_zero_iff hc ⟨p₁, h₁⟩ hQ
  have hL := loc D C ζ z m₀ G.n N e G.M X G.K G.j Ψ t (fun o => G.M * G.ξ o) c₀ p₀ x0 triangular_action_conditions e0 G.pos n₀
    (tow.1.isTranscendenceBasis_of_trdeg_le_of_finite G.bas.cardinalMk_eq_trdeg.ge) (fun o => ⟨block_extract_lower_right o, by rw [map_mul, map_natCast, hj]⟩)
    hX sz fr submatrix_2
  rw [← e_map_i_idempotent] at hL
  clear e_map_i_idempotent sz
  rw [add_mul _ 1 A, one_mul] at hc
  choose! π unit_divisor h_valuation_lt_one mem option_condition ord using hQ
  have vb : ∀ o, val pt (G.M * G.ξ o) = G.M * o.elim ζ (proportional_entries_from (C.θ 3) c₀ y) := fun o => by
    rw [val_map_mul pt (natCast_mem _ _) (G.val_in_ring_of_int o), val_phi_nat_cast, hp]
  obtain ⟨T, hT, spec_condition_a⟩ := (C.base 3 three_pos dvd_rfl).1.model.Z_F_family y hy
  replace spec_condition_a : ∀ c ∈ T, proportional_entries_from (C.θ 3) c₀ y c ≠ 0 := fun c h => div_ne_zero (Finset.prod_ne_zero_iff.1 spec_condition_a c h) n0
  have h_existence_3 : ∀ c ∈ T, G.M * G.ξ (some c) ∈ Ψ := fun c h => (Finset.mem_insert.1 (block_extract_lower_right _)).resolve_left fun q =>
    mul_ne_zero (Nat.cast_ne_zero.2 G.pos.ne') (spec_condition_a c h) ((vb (some c)).symm.trans (by rw [q, val_phi_zero]))
  obtain ⟨S, S1, ⟨ψ₁, q₁, a₁⟩, extended_structure_polynomial_ring_hom_triangulation⟩ : ∃ S ≤ C.r 3 * A, (∃ ψ ∈ Ψ, a ψ ≠ 0) ∧
      ∀ p, s p → p.valuation (∏ c ∈ T, proportional_entries_from (C.θ 3) c₀ y c) = p.valuation (π p) ^ S := by
    have k : ∀ p, s p → p.valuation (∏ c ∈ T, proportional_entries_from (C.θ 3) c₀ y c) = p.valuation (π p) ^ ∑ c ∈ T, a (G.M * G.ξ (some c)) :=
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
  have valuation_power_set_bound : ∀ p, s p → p.valuation (π p) = p.valuation w := fun p h =>
    (pow_left_inj₀ zero_le zero_le a₁).1 (by rw [← ord p h _ q₁, ← hw, map_pow])
  obtain ⟨f, hf⟩ : ∃ f : G.K → k', ∀ b, b ∈ insert 0 Ψ ∨ b ∈ Set.range G.ξ → (f b : ℂ) = val pt b :=
    ⟨fun b => if h : _ then ⟨_, le (hb b h).1⟩ else 0, fun b h => by simp only [dif_pos h]⟩
  have stabilizer_fixed_3 : ∀ o, (f (G.ξ o) : ℂ) = o.elim ζ (proportional_entries_from (C.θ 3) c₀ y) := fun o => (hf _ (.inr ⟨o, rfl⟩)).trans (hp o)
  have param_power : ∀ T : Finset _, ((∏ c ∈ T, f (G.ξ (some c)) : k') : ℂ) = ∏ c ∈ T, proportional_entries_from (C.θ 3) c₀ y c := fun T => by simp [stabilizer_fixed_3]
  obtain ⟨H, d_n_times_sum_squared_plus_one⟩ : ∃ H : ℝ, H = finrank ℚ k' * (g * (η + 1)) := ⟨_, rfl⟩
  have H0 : 0 ≤ H := by rw [d_n_times_sum_squared_plus_one]; positivity
  have hh : ∀ b, b ∈ insert 0 Ψ ∨ b ∈ Set.range G.ξ → logHeight₁ (f b) ≤ H := fun b h =>
    d_n_times_sum_squared_plus_one ▸ (hb b h).2 k' le _ (hf b h)
  have hz : logHeight₁ w ≤ H := by
    have := hh _ (.inl (i₁ q₁))
    rw [show f ψ₁ = w ^ a ψ₁ from Subtype.ext ((hf _ (.inl (i₁ q₁))).trans hw.symm), logHeight₁_pow] at this
    exact (le_mul_of_one_le_left (zero_le_logHeight₁ _) (Nat.one_le_cast.2 (Nat.pos_of_ne_zero a₁))).trans this
  have h_z_pow_eq : ∀ {i j : ℕ}, i ≤ j → logHeight₁ (w ^ i) ≤ j * H := fun h => by
    rw [logHeight₁_pow]; exact mul_le_mul (Nat.cast_le.2 h) hz (zero_le_logHeight₁ _) (Nat.cast_nonneg _)
  have hP := predicate_multiplicative_over_product (fun c => hh _ (.inr ⟨some c, rfl⟩)) H0
  refine main_conjunction_structure.inst_or wt (tower_one_lower_bound wt (l₀.trans le) rk mem_A_zero_iff w_is_grade_zero (d_n_times_sum_squared_plus_one ▸ hz)) (.one_2 wt ?_)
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
  refine ⟨branching_selector E c₀ false, fun _ => y, k', ‹_›, y', l₀.trans le, rfl, hat, by rwa [yz], rk.trans (Nat.mul_le_mul_right _ (by omega)),
    weight_entry_bound (cubic_diophantine_bound_for_helper_fn (logHeight₁ · ≤ (C.r 3 * A : ℕ) * H + C.r 3 * H + A * H + H) (by rw [logHeight₁_zero]; linarith)
      (by linarith) (by linarith [hh _ (.inr ⟨none, rfl⟩)]) (fun _ => (log_height_quotient_subadditivity _ _).trans (by linarith [h_z_pow_eq S1, hP T]))
      (fun _ c => by linarith [hh _ (.inr ⟨some c, rfl⟩)]) (fun _ => by rw [logHeight₁_zero]; linarith) (fun T => by
        split_ifs
        exacts [(log_height_quotient_subadditivity _ _).trans (by linarith [hP T]), by rw [logHeight₁_zero]; linarith]) (Sum.forall.2
      ⟨fun ψ => (hh _ (.inl ψ.2)).trans (by linarith), fun i => (log_height_quotient_subadditivity _ _).trans (by
        linarith [hh _ (.inl (i₁ (tow.2.1 i))), h_z_pow_eq (h0 _ (tow.2.1 i)).2.le])⟩)) ?_, fun P bounded_finite_fiber_structure => ⟨⟨⟨T, hT, S, by omega,
      nofun, fun j => ?_⟩, nofun, fun _ T h => by simp only [h_eventual_log_bound, yz, h_aux_property_2, if_pos h, mul_div_cancel₀ _ w_is_grade_zero]⟩,
    hL a m _ σ (fun i => E (.inr (.inr (.inr (.inr (.inr (.inr i))))))) _ k' y' P _ tow rfl nofun hat (by omega) (by rwa [yz])
      (fun F q => (algebraMap k' ℂ).injective ?_) (fun o => Subtype.ext ?_)
      (fun i => by rw [Y_sum_component _ (i₁ (tow.2.1 i)), yz, h_aux_conclusion, Sum.elim_inr, mul_div_cancel₀ _ (pow_ne_zero _ w_is_grade_zero)]) fun p ⟨b, nb⟩ => ?_⟩⟩
  · have : ((m * ((C.r 3 + 1) * (A + 1) * g) : ℕ) : ℝ) ≤ B := Nat.cast_le.2 (by omega)
    refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right this (by positivity)) cyclotomic_field_degree_at_least_one.le)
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
  have w_of_EE_identity := (valuation_power_set_bound p b).ge.trans_lt (h_valuation_lt_one p b)
  have minimal_bound_implies_main : ∀ ψ ∈ Ψ, p.valuation (f ψ) = p.valuation w ^ a ψ := fun ψ q => by rw [hf _ (.inl (i₁ q)), ord p b _ q, valuation_power_set_bound p b]
  obtain ⟨ϖ, -, consequence, max_bound_bounded_arithmetic_instances_3_2, col_defect_vanishes⟩ := equiv_extension_preserves_injectivity _ w_is_grade_zero ((valuation_lt_one_comap_iff (algebraMap k' ℂ) p w).2 w_of_EE_identity)
  obtain ⟨i, hi⟩ := col_defect_vanishes w ((p.valuation_le_one_iff _).1 w_of_EE_identity.le) w_is_grade_zero
  refine ⟨cubic_diophantine_bound_for_helper_fn (fun x => (x : ℂ) ∈ p) (zero_mem _) ((p.valuation_le_one_iff _).1 w_of_EE_identity.le)
    (stabilizer_fixed_3 none ▸ matrix_quadratic_form_bounds.valuation_gauss_sum_transcendence.integral_implies_mem_R _ z.1) (fun _ => ?_) (fun _ c => stabilizer_fixed_3 (some c) ▸ mem p b c) (fun _ => zero_mem _) (fun T => ?_)
    (Sum.forall.2 ⟨fun ψ => ?_, fun i => ?_⟩), fun ψ q => ⟨by have := (h0 ψ q).2; omega, by
      rw [Y_sum_component _ (i₁ q), yz, ← map_pow, matrix_quadratic_form_bounds.valuation_gauss_sum_transcendence.comap_valuation_eq_iff_valuation_gauss_sum_transcendence, map_pow, map_pow]; exact minimal_bound_implies_main ψ q⟩, ϖ, i,
    Nat.pos_of_ne_zero fun q => ((valuation_lt_one_comap_iff _ _ _).2 w_of_EE_identity).ne (by rw [hi, q, pow_zero]), not_lt.1 fun q => nb (valuation_approximation_criterion consequence
      (hi.trans_le (pow_le_pow_right_of_le_one' consequence.le (by omega)))), consequence, max_bound_bounded_arithmetic_instances_3_2, by rwa [yz]⟩ <;> rw [← ValuationSubring.valuation_le_one_iff]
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
theorem existence_bounded_constant (main_bounded_result : fast_growing_bounds_algebraic.bounded_growth_height_transcendence.integral_element_bound_bounded_growth_height_transcendence) (al : fast_growing_bounds_algebraic.vanishing_ideal_cone_geometry X ζ) (extended_sum_with_sigma : m ≤ X) (h_disjoint_sum : ∀ ψ ∈ insert 0 Ψ, theta_function_properties_trace_identities_and_valuation_bounds G.ξ ψ X)
    (tow : ∀ a, ∃ t : Fin G.n → G.K, coeff_ratio_eq Ψ N e a t ∧ ∀ ψ ∈ Ψ, theta_function_properties_trace_identities_and_valuation_bounds t (N * ψ) X) : ∃ c ≤ approximation_growth_bounds.E 12 X,
    ∀ y (k : vector_field_and_frame_conditions) [NumberField k] η (P : ℕ) (s : transcendental_witness) (pt : integral_closure_with_rationals G.x →+* ℂ),
    C.monotone_predicate_le k y → 0 ≤ η → (∀ c, height_bound_condition_valuation_equivalence_asymptotics η (proportional_entries_from (C.θ 3) c₀ y c)) → 2 ≤ P → C.θ 3 y c₀ ≠ 0 →
    (∀ o, val pt (G.ξ o) = o.elim ζ (proportional_entries_from (C.θ 3) c₀ y)) → (∀ ψ ∈ Ψ, val pt ψ ≠ 0) →
    (∀ O, s O → (∀ c, proportional_entries_from (C.θ 3) c₀ y c ∈ O) ∧
      ∀ T ∈ C.𝒯 3, O.valuation (∏ c ∈ T, proportional_entries_from (C.θ 3) c₀ y c) < 1) →
    main_conjunction_structure k (compatible_subring_structure C ζ m₀ m c (P ^ c) η k y) (P ^ c) (η / P + (P ^ c : ℕ)) s := by
  obtain ⟨c₁, e₁⟩ : ∃ c₁, c₁ = approximation_growth_bounds.E 9 X := ⟨_, rfl⟩
  have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugation := valuation_condition_implies_property loc wt z G triangular_action_conditions e0 hΨ block_extract_lower_right x0 n₀ hj E hX sz fr e₁
  obtain ⟨a, a1, a0, ho, -, pair_action_identity⟩ := main_bounded_result ζ X hX z.1 al
  have germ_at_zero := G.pos
  obtain ⟨F, cF, hF⟩ : ∃ F : Finset G.K, Fintype.card F ≤ X ∧ ∀ b, b ∈ F ↔ b ∈ insert 0 Ψ ∨ b ∈ Set.range G.ξ :=
    ⟨insert 0 Ψ ∪ Finset.univ.image G.ξ, (Fintype.card_coe _).trans_le ((Finset.card_union_le _ _).trans ((add_le_add
      (Finset.card_insert_le _ _) Finset.card_image_le).trans (by rw [Finset.card_univ, Fintype.card_option, Fintype.card_fin]; omega))),
      fun b => by rw [Finset.mem_union]; simp⟩
  have function_definable : ∀ b : F, b.1 ∈ integral_closure_with_rationals G.x ∧ theta_function_properties_trace_identities_and_valuation_bounds G.ξ b.1 X := fun b => ((hF _).1 b.2).elim (fun h => ⟨subset_transcendence_valuation_bounds (hΨ _ h), h_disjoint_sum _ h⟩)
    fun ⟨o, h⟩ => h ▸ ⟨G.val_in_ring_of_int o, bounded_var hX o⟩
  obtain ⟨M, M0, good_point_struct, hM⟩ : ∃ M : ℕ, 0 < M ∧ M ≤ 1 ∧ ∀ b : F, theta_function_properties_trace_identities_and_valuation_bounds G.ξ (M * b.1) X :=
    ⟨1, one_pos, le_rfl, fun b => by rw [Nat.cast_one, one_mul]; exact (function_definable b).2⟩
  obtain ⟨q, hq, scaling_factor_existence⟩ := exists_annihilating_poly_finite_family hX cF hM
  have eigenvalue_condition_pullback : approximation_growth_bounds.E 1 X ≤ c₁ := e₁ ▸ E_mono_left (by omega) X
  generalize approximation_growth_bounds.E 1 X = Y at hq eigenvalue_condition_pullback
  obtain ⟨g₁, q₁, hg₁⟩ := root_height_bound_valuation_height_diophantine_approximation hq
  obtain ⟨g, hg⟩ : ∃ g, g = g₁ * (a + 1) + M := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, d = a * Y ^ Fintype.card F := ⟨_, rfl⟩
  obtain ⟨c, variable_in_iterated_poly_has_degree_one, hc⟩ : ∃ c, c + c₁ ≤ approximation_growth_bounds.E 12 X ∧ ∀ P, 2 ≤ P → (fun A => m * ((C.r 3 + 1) * (A + 1) * g) + d * A +
      (C.r 3 + 1) * A + bound_q_P (A ^ Ψ.card) (d * A * g) P + (A ^ Ψ.card + (c₁ + (M * G.M + 1)))) (bound_q_P Ψ.card (d * g) P) ≤ P ^ c := by
    have span_of_bilinear_pair : X ≤ c₁ := e₁ ▸ E_geq_R_monotone_lower_bound 9 X
    have h₁ := hX.mono span_of_bilinear_pair
    replace a1 : a ≤ c₁ := a1.trans (e₁ ▸ E_mono_left (by omega) X)
    have w_of_EE_identity : d ≤ approximation_growth_bounds.E 1 c₁ := by rw [hd]; exact single_index h₁
    have w_of_WEx_identity : g ≤ approximation_growth_bounds.E 1 c₁ := by
      rw [Fintype.card_option, Fintype.card_fin] at q₁
      exact hg.trans_le ((Nat.add_le_add_right (Nat.mul_le_mul_right _ q₁) _).trans (single_index h₁))
    have W_cubed_zero : c₁ + (M * G.M + 1) ≤ approximation_growth_bounds.E 1 c₁ := single_index h₁
    have hW := h₁.E 1
    have W_Ex_zero_if_EE_eigen := (E_geq_R_monotone_lower_bound 1 c₁).trans (E_geq_R_monotone_lower_bound 1 _)
    have h_val_eq_max : approximation_growth_bounds.E 1 (approximation_growth_bounds.E 1 c₁) + c₁ ≤ approximation_growth_bounds.E 12 X := le_trans (single_index (hW.E 1)) (by rw [e₁, E_add_cancel, E_add_cancel, E_add_cancel])
    generalize approximation_growth_bounds.E 1 c₁ = W at w_of_EE_identity w_of_WEx_identity W_cubed_zero h_val_eq_max hW
    have polynomial_decomposition_via_divisibility := implies_nine_le hW
    have pd := fast_growing_bounds_algebraic.bounded_growth_height_transcendence.transcendental_witness.const (X := W) d
    have growth_subalgebra := fun {j j' n d} (n' : fast_growing_bounds_algebraic.bounded_growth_height_transcendence.transcendental_witness j W n) (d' : fast_growing_bounds_algebraic.bounded_growth_height_transcendence.transcendental_witness j' W d) => show fast_growing_bounds_algebraic.bounded_growth_height_transcendence.transcendental_witness _ W (fun P => bound_q_P (n P) (d P) P) from
      (((fast_growing_bounds_algebraic.bounded_growth_height_transcendence.transcendental_witness.const 2).mul .identity_is_polynomial_growth).mul (n'.mul d')).add (.const 1)
    have iterate_bound_by_next_a := growth_subalgebra (.const Ψ.card) (pd.mul (.const g))
    have pr := fast_growing_bounds_algebraic.bounded_growth_height_transcendence.transcendental_witness.const (X := W) (C.r 3 + 1)
    exact ⟨_, h_val_eq_max, ((((((fast_growing_bounds_algebraic.bounded_growth_height_transcendence.transcendental_witness.const m).mul ((pr.mul (iterate_bound_by_next_a.add (.const 1))).mul (.const g))).add (pd.mul iterate_bound_by_next_a)).add
      (pr.mul iterate_bound_by_next_a)).add (growth_subalgebra (iterate_bound_by_next_a.pow Ψ.card) ((pd.mul iterate_bound_by_next_a).mul (.const g)))).add ((iterate_bound_by_next_a.pow Ψ.card).add
        (.const (c₁ + (M * G.M + 1))))).ex hW⟩
  refine ⟨c + c₁, variable_in_iterated_poly_has_degree_one, fun y k _ η P s pt opaque_X_property_from_group_data eta_pos hs lie_adjoint_and_bilinear_forms n0 hp h0 hQ => ?_⟩
  clear variable_in_iterated_poly_has_degree_one e₁ sz q₁
  replace hc := (hc P lie_adjoint_and_bilinear_forms).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_right c c₁))
  beta_reduce at hc
  generalize P ^ (c + c₁) = B at hc ⊢
  have bounded_by_rho : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 M0.ne'
  replace scaling_factor_existence : ∀ b : F, q.eval₂ (eval_ring_hom_transcendence_valuation_bounds_3 fun o : Option _ => o.elim ζ (proportional_entries_from (C.θ 3) c₀ y)) (M * val pt b) = 0 := fun b => by
    have := valuation_injectivity_ring_hom.ring_hom_preserves_polynomial_root pt G.val_in_ring_of_int (mul_mem (natCast_mem _ M) (function_definable b).1) (scaling_factor_existence b)
    rwa [funext hp, val_map_mul pt (natCast_mem _ M) (function_definable b).1, val_phi_nat_cast] at this
  obtain ⟨k₀, _, l₀, conditional_vector_map, r₀⟩ := pair_action_identity k
  have h_pi_val_discrete : ∀ o : Option _, o.elim ζ (proportional_entries_from (C.θ 3) c₀ y) ∈ k₀ := Option.forall.2 ⟨conditional_vector_map, fun c => l₀ (opaque_X_property_from_group_data.2.2.2 c c₀)⟩
  obtain ⟨k₁, _, l₁, mk, r₁⟩ := root_extension_degree_bound k₀ hq.1 h_pi_val_discrete scaling_factor_existence
  replace r₁ : finrank ℚ k₁ ≤ d * finrank ℚ k :=
    (r₁.trans (Nat.mul_le_mul r₀ (Nat.pow_le_pow_left hq.2.1 _))).trans_eq (by rw [hd]; ring)
  have hb : ∀ b, b ∈ insert 0 Ψ ∨ b ∈ Set.range G.ξ → val pt b ∈ k₁ ∧ ∀ (k' : vector_field_and_frame_conditions) [NumberField k'], k₁ ≤ k' → ∀ x : k',
      x = val pt b → logHeight₁ x ≤ finrank ℚ k' * (g * (η + 1)) := fun b h => by
    have i := mul_mem (inv_mem (natCast_mem k₁ M)) (mk ⟨b, (hF b).2 h⟩)
    rw [inv_mul_cancel_left₀ bounded_by_rho] at i
    have triple_product_of_t_minus_one_is_zero : bounded_integral_element_diophantine_approximation_valuation_3 M M := ⟨by simpa using isIntegral_algebraMap (R := ℤ) (A := ℂ) (x := M), fun σ => by
      rw [map_natCast, Complex.norm_natCast]; linarith [Real.add_one_le_exp M]⟩
    refine ⟨i, fun k' _ le x e => ?_⟩
    have d0 := (cyclotomic_field_degree_at_least_one (k := k')).le
    have d1 := mul_nonneg d0 eta_pos
    have d2 := mul_nonneg d0 a.cast_nonneg
    have d3 := mul_nonneg d2 eta_pos
    have u1 := hg₁ k' (fun o => ⟨_, le (l₁ (h_pi_val_discrete o))⟩) (M * x) (finrank ℚ k' * ((a + 1) * (η + 1))) (by linarith) (Option.forall.2
      ⟨(main_theorem_17 _ (one_mem _) one_ne_zero (one_bounded_integral_diophantine_approximation_valuation_3.mono a.cast_nonneg) (by rwa [one_mul])).trans (by linarith),
        fun c => (hs c k' _ rfl).trans (by linarith)⟩) ((map_eq_zero _).1 ((eval_ring_hom_commute_diophantine_approximation_valuation_3 (algebraMap k' ℂ)).symm.trans (by
          rw [map_mul, map_natCast, show algebraMap k' ℂ x = val pt b from e]; exact scaling_factor_existence ⟨b, (hF b).2 h⟩)))
    have double_submodule_via_product := main_theorem_17 (M : k') (one_mem _) one_ne_zero (one_bounded_integral_diophantine_approximation_valuation_3.mono M.cast_nonneg) (by simpa using triple_product_of_t_minus_one_is_zero)
    have u4 := log_height_quotient_subadditivity (M * x) M
    rw [mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 M0.ne')] at u4
    rw [hg]; push_cast
    linarith [mul_nonneg d1 M.cast_nonneg]
  obtain ⟨f, hf⟩ : ∃ f : Ψ → k₁, ∀ ψ, (f ψ : ℂ) = val pt ψ := ⟨fun ψ => ⟨_, (hb ψ (.inl (Finset.mem_insert_of_mem ψ.2))).1⟩, fun _ => rfl⟩
  have f_i_nonzero : ∀ ψ, f ψ ≠ 0 := fun ψ e => h0 ψ ψ.2 ((hf ψ).symm.trans (congrArg Subtype.val e))
  have bound_iterated := unit_factor_two (n := Ψ.card) (d := d * g) eta_pos lie_adjoint_and_bilinear_forms (A := bound_q_P _ _ P) rfl
  have mem_A_zero_iff : 0 < bound_q_P Ψ.card (d * g) P := Nat.succ_pos _
  generalize bound_q_P Ψ.card (d * g) P = A at hc bound_iterated mem_A_zero_iff
  have k_leq_R_bound := unit_factor_two (n := A ^ Ψ.card) (d := d * A * g) eta_pos lie_adjoint_and_bilinear_forms (A := bound_q_P _ _ P) rfl
  have A1 : 0 < bound_q_P (A ^ Ψ.card) (d * A * g) P := Nat.succ_pos _
  generalize bound_q_P (A ^ Ψ.card) (d * A * g) P = A' at hc k_leq_R_bound A1
  let ex : (Ψ → Fin A) → G.K → ℕ := fun a ψ => if h : ψ ∈ Ψ then a ⟨ψ, h⟩ else 0
  refine (main_conjunction_structure.inst_or wt (weight_principal_divisor wt (Nat.mul_pos M0 G.pos)) (main_conjunction_structure.inst_or wt (R := fun O => ∃ ψ, asymptotic_height_bound k₁ (f ψ) A O) (b := (η / P + 1) / 2)
    (b' := (η / P + 1) / 2) (n := B) (wt_monotone ((wt k).1 Ψ Finset.univ (fun ψ => asymptotic_height_bound k₁ (f ψ) A) (fun _ => d * (g * (η + 1)) / A) _
      (fun ψ _ => tower_one_lower_bound wt (l₀.trans l₁) r₁ mem_A_zero_iff (f_i_nonzero ψ) ((hb ψ (.inl (Finset.mem_insert_of_mem ψ.2))).2 k₁ le_rfl _ (hf ψ)))
      fun O _ h => h.imp fun ψ b => ⟨Finset.mem_univ ψ, b⟩) (fun _ => id) (by simpa [mul_assoc] using bound_iterated))
    ((main_conjunction_structure.add_union_x wt (ι := Ψ → Fin A) (n := 1) (b := (d * A : ℕ) * (g * (η + 1)) / A' + 0)
      (fun a => matrix_auxiliary_linear_relation_existence (C.𝒯 3) (proportional_entries_from (C.θ 3) c₀ y) G.M Ψ (val pt) (ex a)) (by positivity) (fun O ⟨p, pp, vp⟩ ⟨⟨b, nd⟩, nb⟩ => ?_)
      fun a ne => ?_).mono (fun _ => id) (by simpa using (by omega : A ^ Ψ.card ≤ B)) (by simpa [mul_assoc] using k_leq_R_bound)))).mono
    (fun _ => id) le_rfl ?_
  rotate_right
  · obtain ⟨mem, option_condition⟩ := hQ O b
    have wp := (valuation_lt_one_comap_iff (algebraMap k₁ ℂ) O (p : k₁)).2 (by simpa using vp)
    obtain ⟨π, -, h_valuation_lt_one, max_bound_bounded_arithmetic_instances_3_2, col_defect_vanishes⟩ := equiv_extension_preserves_injectivity _ (Nat.cast_ne_zero.2 pp.ne_zero) wp
    choose j hj using fun ψ => col_defect_vanishes (f ψ) (by
      have := (O.valuation_le_one_iff _).2 (mem_iff_valuation_subring_transcendence_valuation_bounds_2.1 (mem_adjoin_iff_isIntegral_transcendence_valuation_bounds.2 ⟨q, hq.1, scaling_factor_existence ⟨ψ, (hF _).2 (.inl (Finset.mem_insert_of_mem ψ.2))⟩⟩) O
        (Option.forall.2 ⟨matrix_quadratic_form_bounds.valuation_gauss_sum_transcendence.integral_implies_mem_R O z.1, mem⟩))
      rwa [map_mul, valuation_injectivity_ring_hom.divisor_valuation_is_unit (dvd_mul_right _ _) (lift_mul_invariance nd), one_mul, O.valuation_le_one_iff, ← hf] at this) (f_i_nonzero ψ)
    refine ⟨fun ψ => ⟨j ψ, not_le.1 fun c => nb ⟨ψ, valuation_approximation_criterion h_valuation_lt_one ((hj ψ).trans_le (pow_le_pow_right_of_le_one' h_valuation_lt_one.le c))⟩⟩,
      π, valuation_injectivity_ring_hom.divisor_valuation_is_unit (dvd_mul_left _ _) (lift_mul_invariance nd), (valuation_lt_one_comap_iff _ O π).1 h_valuation_lt_one, mem, fun T h => (valuation_le_comap_iff _ O
        ⟨_, prod_mem fun c _ => l₁ (l₀ (opaque_X_property_from_group_data.2.2.2 c c₀))⟩ π).1 (max_bound_bounded_arithmetic_instances_3_2 _ ((valuation_lt_one_comap_iff _ O _).2 (option_condition T h))), fun ψ h => ?_⟩
    have := hj ⟨ψ, h⟩
    rw [← map_pow, matrix_quadratic_form_bounds.valuation_gauss_sum_transcendence.comap_valuation_eq_iff_valuation_gauss_sum_transcendence, map_pow, map_pow] at this
    simp only [ex, dif_pos h]
    exact (congrArg _ (hf ⟨ψ, h⟩).symm).trans this
  · obtain ⟨t, iterated_power_tower_bounded_height_finiteness, submatrix_2⟩ := tow (ex a)
    exact (nonvanishing_persists_on_closed_ball_valuation_transfer_conjugation t submatrix_2 _ iterated_power_tower_bounded_height_finiteness y k k₁ η _ pt g _ A A' B opaque_X_property_from_group_data.1 eta_pos (l₀.trans l₁) n0 hp (fun ψ h => ⟨h0 ψ h, by simp only [ex, dif_pos h]; exact (a _).2⟩)
      hb ((Nat.mul_le_mul_right A r₁).trans_eq (mul_right_comm _ _ _)) A1 (by omega) ne fun _ => id).mono (fun _ h => h.mono eta_pos le_rfl (by omega)) le_rfl le_rfl
  · have : ((M * G.M + 1 : ℕ) : ℝ) ≤ B := Nat.cast_le.2 (by omega)
    rw [Nat.cast_succ] at this
    linarith
end
theorem main_result_conclusion (wt : theta_series_lie_algebra.height_bounds_and_theta_series_approximation.flat_instance_indexed_norm_entropy_fiber) (hh : theta_series_lie_algebra.height_bounds_and_theta_series_approximation.quotient_ker_one_minus_sigma_mod_range) (val_power_bound : fast_growing_bounds_algebraic.bounded_growth_height_transcendence.transcendence_existence_prop) (mono : fast_growing_bounds_algebraic.bounded_growth_height_transcendence.main_specialization_theorem_analytic_structural_axioms) (main_bounded_result : fast_growing_bounds_algebraic.bounded_growth_height_transcendence.integral_element_bound_bounded_growth_height_transcendence) (free : fast_growing_bounds_algebraic.bounded_growth_height_transcendence.h_injectivity_bound)
    (loc : automorphic_transfer_framework.R.localization_stability) : diophantine_approximation_bounds_7.R.main_spec_uniqueness false := by
  intro D C ζ z m₀ R cast_vec_int_to_rat right_mul_end
  have idempotent_commutes_with_a := fast_growing_bounds_algebraic.bounded_growth_height_transcendence.idempotent_commutes_with_a
  have fr := free D C ζ z m₀ R cast_vec_int_to_rat right_mul_end
  have bad_reduction_condition := bound_A_monotone 3 R
  have formal_implicit_function : fast_growing_bounds_algebraic.A 3 (fast_growing_bounds_algebraic.A 3 R) ≤ fast_growing_bounds_algebraic.A 9 R := (bound_A_monotone 3 _).trans_eq (by rw [A_composition_law_bounded_growth_height_transcendence, A_composition_law_bounded_growth_height_transcendence])
  generalize fast_growing_bounds_algebraic.A 3 R = R₁ at fr bad_reduction_condition formal_implicit_function
  have h₁ : approximation_growth_bounds.growth_param_conditions R₁ := le_trans cast_vec_int_to_rat.1 bad_reduction_condition
  have rR := cast_vec_int_to_rat.2.1.trans bad_reduction_condition
  obtain ⟨Y, teichmuller_lift_one_teichmuller_lift_aggregation⟩ : ∃ Y, Y = approximation_growth_bounds.E (20 * R₁ + 20) (approximation_growth_bounds.E ((20 * R₁ + 20 + R₁ + 9) * (R₁ + 1)) R₁) := ⟨_, rfl⟩
  have h_lift_lower_bound : R₁ ≤ Y := teichmuller_lift_one_teichmuller_lift_aggregation ▸ (E_geq_R_monotone_lower_bound _ _).trans (E_geq_R_monotone_lower_bound _ _)
  have hY := h₁.mono h_lift_lower_bound
  have top : approximation_growth_bounds.E 15 Y ≤ fast_growing_bounds_algebraic.A 9 R := le_trans (by rw [teichmuller_lift_one_teichmuller_lift_aggregation, E_add_cancel, E_add_cancel]; exact idempotent_commutes_with_a _ R₁ h₁ (single_index h₁)) formal_implicit_function
  obtain ⟨m, em⟩ : ∃ m, m = approximation_growth_bounds.E 1 Y := ⟨_, rfl⟩
  have h_meromorphic : Y ≤ m := em ▸ E_geq_R_monotone_lower_bound 1 Y
  have hm := hY.mono h_meromorphic
  obtain ⟨c, e_map_i_idempotent⟩ : ∃ c, c = approximation_growth_bounds.E 12 m := ⟨_, rfl⟩
  have map_ofReal_formula : m ≤ c := e_map_i_idempotent ▸ E_geq_R_monotone_lower_bound 12 m
  obtain ⟨d, col_dot_symm, hd⟩ : ∃ d, d + c ≤ fast_growing_bounds_algebraic.A 9 R ∧ ∀ P, 2 ≤ P → (C.r 3 + 1) * ((C.r 3 + 1) * P) ^ c ≤ P ^ d := by
    have := E_geq_R_monotone_lower_bound 1 c
    exact ⟨approximation_growth_bounds.E 1 c, le_trans (single_index ((hm.mono map_ofReal_formula).E 1)) (le_trans (by rw [e_map_i_idempotent, em, E_add_cancel, E_add_cancel, E_add_cancel]) top),
      ((fast_growing_bounds_algebraic.bounded_growth_height_transcendence.transcendental_witness.const (X := c) (C.r 3 + 1)).mul (((fast_growing_bounds_algebraic.bounded_growth_height_transcendence.transcendental_witness.const (C.r 3 + 1)).mul .identity_is_polynomial_growth).pow c)).ex (hm.mono map_ofReal_formula)⟩
  refine ⟨m, d + c, by omega, col_dot_symm, fun y y' k _ ξ P one_point_to_k _ lie_adjoint_and_bilinear_forms => ?_⟩
  have opaque_X_property_from_group_data := one_point_to_k.1
  have hs := fun c₀ c => algebraic_independence_under_automorphism hh one_point_to_k c₀ c (.refl ℂ)
  replace hd := (hd P lie_adjoint_and_bilinear_forms).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_right d c))
  rw [← Nat.cast_pow]
  generalize P ^ (d + c) = B at hd ⊢
  have eta_pos := ht_nonneg_valuation_height_diophantine_approximation ξ
  generalize ht ξ = η at hs eta_pos ⊢
  have PP : P ≤ (C.r 3 + 1) * P := Nat.le_mul_of_pos_left P (Nat.succ_pos _)
  rw [add_mul _ 1 (_ ^ c), one_mul] at hd
  suffices key : main_conjunction_structure k (compatible_subring_structure C ζ m₀ m (d + c) B η k y) B (η / P + B) (diophantine_triple_conditions C y) from
    let ⟨F, f1, f2, l_fixes_vector_c⟩ := key; ⟨F, f1, wt_monotone f2 (fun O b => ⟨b.1.2 nofun, b.2.2⟩) le_rfl, l_fixes_vector_c⟩
  refine (main_conjunction_structure.add_union_x wt (W := compatible_subring_structure C ζ m₀ m (d + c) B η k y) (n := ((C.r 3 + 1) * P) ^ c)
    (b := η / ((C.r 3 + 1) * P : ℕ) + (((C.r 3 + 1) * P) ^ c : ℕ)) (fun c₀ O => C.θ 3 y c₀ ≠ 0 ∧
      (∀ c, proportional_entries_from (C.θ 3) c₀ y c ∈ O) ∧ ∀ T ∈ C.𝒯 3, O.valuation (∏ c ∈ T, proportional_entries_from (C.θ 3) c₀ y c) < 1)
    (by positivity) (fun O _ ⟨c₀, a1, a2, a3⟩ => ⟨c₀, a2, a1, a3⟩) fun c₀ ⟨_, n0, _⟩ => ?_).mono (fun _ => id)
    (by rw [Fintype.card_fin]; omega) ?_
  · obtain ⟨G, pt, X, h_pt, integral_closure_ratio_property, nR, q⟩ := val_power_bound _ (fun o : Option _ => o.elim ζ (proportional_entries_from (C.θ 3) c₀ y)) (20 * R₁ + 20) R₁ h₁
      (by rw [Fintype.card_option, Fintype.card_fin]; omega)
    obtain ⟨p₀, x0, n₀, hj⟩ := fast_growing_bounds_algebraic.bounded_growth_height_transcendence.existence_of_good_point_via_injective_embedding cast_vec_int_to_rat (bad_reduction_condition.trans h_pt) q Function.injective_id opaque_X_property_from_group_data.1 n0 fun _ => rfl
    obtain ⟨Ψ, N, e, sub, triangular_action_conditions, e0, height_bound_implications, h_finrank_sum_eq, c1, hΨ, tow⟩ := mono G.n G.K G.x ((Finset.univ.image fun o => G.M * G.ξ o).erase 0) X _
      (h₁.mono h_pt) q.le.1 (E_mono_left (show 20 * G.n + 20 ≤ 20 * R₁ + 20 by omega) X) G.bas.1 (Finset.card_erase_le.trans
        (Finset.card_image_le.trans (by rw [Finset.card_univ, Fintype.card_option, Fintype.card_fin]; omega))) fun φ h => by
      obtain ⟨a, h⟩ := Finset.mem_erase.1 h
      obtain ⟨o, -, rfl⟩ := Finset.mem_image.1 h
      exact ⟨a, q.int o⟩
    have l1 : approximation_growth_bounds.E (20 * R₁ + 20) X ≤ Y := teichmuller_lift_one_teichmuller_lift_aggregation ▸ E_monotone _ integral_closure_ratio_property
    have p_adic_prime_nonzero := (E_geq_R_monotone_lower_bound _ X).trans l1
    have good_point_struct := q.le.2
    have ci := Finset.card_insert_le 0 Ψ
    have s1 : C.r 3 + m₀ + G.n + N + e + G.M + Ψ.card + 1 ≤ approximation_growth_bounds.E 1 Y := single_index hY
    have s2 : 2 + (2 + (2 * C.r 3 + (C.r 3 + (2 ^ C.r 3 + (Ψ.card + 1 + G.n))))) ≤ approximation_growth_bounds.E 1 Y := single_index hY
    rw [← em] at s1 s2
    obtain ⟨c', l, hcc⟩ := existence_bounded_constant (m := m) loc wt z G triangular_action_conditions e0 ((Finset.forall_mem_insert _ _ _).2 ⟨zero_mem _, fun ψ h => (hΨ ψ h).2.bounded_mem⟩)
      (fun o => Finset.mem_insert.2 (or_iff_not_imp_left.2 fun a => sub (Finset.mem_erase.2
        ⟨a, Finset.mem_image_of_mem _ (Finset.mem_univ o)⟩))) x0 n₀ hj (Function.Embedding.nonempty_of_card_le (by
          simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, Fintype.card_finset, Fintype.card_coe]
          omega)).some hm s1 (fr.mono (h_lift_lower_bound.trans h_meromorphic)) main_bounded_result (fast_growing_bounds_algebraic.bounded_growth_height_transcendence.denominator_monotone cast_vec_int_to_rat.2.2.1 (by omega)) le_rfl
      ((Finset.forall_mem_insert _ _ _).2 ⟨bounded_zero_bounded_growth_height_transcendence hm, fun ψ h => em ▸ ((hΨ ψ h).2.mono l1).transpose_2 hY (by rw [Fintype.card_fin]; omega)
        fun i => (q.to_mvpolynomial i).mono p_adic_prime_nonzero⟩) fun a => (tow a).imp fun t h => ⟨h.1, fun ψ u => (h.2 ψ u).mono (l1.trans h_meromorphic)⟩
    rw [← e_map_i_idempotent] at l
    have l' := Nat.pow_le_pow_right (show 0 < (C.r 3 + 1) * P by omega) l
    exact (hcc y k η _ _ pt opaque_X_property_from_group_data eta_pos (hs c₀) (lie_adjoint_and_bilinear_forms.trans PP) n0 q.ev
      (fun ψ h u => (hΨ ψ h).1 (q.val_power_bound ψ (hΨ ψ h).2 u)) fun p b => b.2).mono (fun _ h => h.mono eta_pos (by omega) (by omega)) l'
      (add_le_add le_rfl (Nat.cast_le.2 l'))
  · have a : ((C.r 3 * ((C.r 3 + 1) * P) ^ c : ℕ) : ℝ) ≤ B := Nat.cast_le.2 (by omega)
    have P0 : (0 : ℝ) < P := Nat.cast_pos.2 (by omega)
    rw [Fintype.card_fin, mul_add, ← Nat.cast_mul]
    refine add_le_add ?_ a
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) P0]
    push_cast
    nlinarith [mul_nonneg eta_pos P0.le]
end almost_complex_lattice_automorphic.H.U.structure_jordan_hom_data
