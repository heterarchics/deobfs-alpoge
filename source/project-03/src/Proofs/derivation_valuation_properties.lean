module
public import Proofs.valuation_derivation_degree
public import Proofs.valuation_extension_maps
public import Proofs.valuation_bounded_modules

@[expose] public section

open Module IntermediateField
open scoped WithZero NNReal
noncomputable section
namespace valuation_derivation_degree.V

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [transcendental_extension_class_valuation_derivation_degree k F]
set_option linter.unusedSectionVars false

theorem existence_of_derivation_sending_transcendental_to_one {t : F} (ht : Transcendental k t) [Algebra.IsSeparable k⟮t⟯ F] :
    ∃ d : Derivation k F F, d t = 1 := by
  obtain ⟨_, _, _, _, _, _, e⟩ := transcendental_separable_extension_structure ht ‹_›
  have := Algebra.FormallyEtale.of_isLocalization (Rₘ := RatFunc k) (nonZeroDivisors (Polynomial k))
  have := Algebra.FormallyEtale.of_isSeparable (RatFunc k) F
  have := Algebra.FormallyEtale.comp (Polynomial k) (RatFunc k) F
  refine ⟨((Algebra.linearMap (Polynomial k) F ∘ₗ
    (KaehlerDifferential.polynomialEquiv k).toLinearMap).liftBaseChange F ∘ₗ
      (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale k (Polynomial k) F).symm.toLinearMap).compDer
    (KaehlerDifferential.D k F), ?_⟩
  rw [← (e Polynomial.X).trans (Polynomial.aeval_X t)]
  simp [KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap]

theorem derivation_val_bound_by_generator (d : Derivation k F F) (P : place_type_measure_minkowski_constructions k F) {f : F} (hf : P.1 f ≤ 1) :
    P.1 (d f) ≤ P.1 (d P.u) := by
  obtain ⟨s, hs⟩ := finite_generation_of_valuation_ideals (unit_implies_transcendental P P.valuation_uniformizer_properties.2.1) (valuation_one_implies_separable P P.valuation_uniformizer_properties.2.1)
  obtain ⟨s1, s2⟩ := hs P (valuation_unit_strictly_less_than_one P).le
  obtain ⟨γ, hγ⟩ : ∃ γ : ℤ, ∀ f, P.1 f ≤ 1 → P.1 (d f) ≤ WithZero.exp γ := by
    obtain ⟨γ, hγ⟩ := ((s.finite_toSet.insert P.u).image fun g => WithZero.log (P.1 (d g))).bddAbove
    exact ⟨γ, fun f hf => derivation_valuation_bound_valuation_derivation_degree d P (valuation_unit_strictly_less_than_one P).le s1
      (WithZero.le_exp_of_log_le (hγ ⟨_, Set.mem_insert _ _, rfl⟩))
      (fun g hg => WithZero.le_exp_of_log_le (hγ ⟨_, Set.mem_insert_of_mem _ hg, rfl⟩)) hf (s2 f hf)⟩
  have key : ∀ (n : ℕ) f, P.1 f ≤ 1 → P.1 (d f) ≤ max (WithZero.exp (γ - n)) (P.1 (d P.u)) := by
    intro n
    induction n with
    | zero => exact fun f hf => le_max_of_le_left (by simpa using hγ f hf)
    | succ n ih =>
      intro f hf
      obtain ⟨a, g, h1, rfl⟩ := exists_decomp_via_valuation_bound P hf
      simp only [map_add, d.map_algebraMap, zero_add, d.leibniz, smul_eq_mul]
      refine P.1.map_add_le ?_ (le_max_of_le_right ((map_mul _ _ _).trans_le
        (mul_le_of_le_one_left' h1)))
      rw [map_mul]
      rcases le_max_iff.1 (ih g h1) with c | c
      · refine le_max_of_le_left ((mul_le_mul' P.valuation_uniformizer_properties.1.le c).trans_eq ?_)
        rw [← WithZero.exp_add]
        congr 1
        push_cast
        ring
      · exact le_max_of_le_right ((mul_le_of_le_one_left' (valuation_unit_strictly_less_than_one P).le).trans c)
  by_contra c
  have d0 : P.1 (d f) ≠ 0 := fun z => c (z.trans_le zero_le)
  have := (le_max_iff.1 (key (γ - WithZero.log (P.1 (d f)) + 1).toNat f hf)).resolve_right c
  rw [← WithZero.log_le_iff_le_exp d0] at this
  omega

theorem unit_valuation_implies_val_equal (P : place_type_measure_minkowski_constructions k F) {u : F} (hu : P.valuation_log_val u = 1) : u ≠ 0 ∧ P.1 u = P.1 P.u := by
  have : u ≠ 0 := by
    rintro rfl
    simp [place_type_measure_minkowski_constructions.valuation_log_val] at hu
  exact ⟨this, by rw [P.v_as_polynomial_in_V this, hu, P.valuation_uniformizer_properties.1]⟩

theorem derivation_of_unit_times_generator_power {d : Derivation k F F} (hd : d ≠ 0) (P : place_type_measure_minkowski_constructions k F) [CharZero k] {w : F}
    (hw : P.1 w = 1) {n : ℕ} : P.1 (d (w * P.u ^ (n + 1))) = P.1 P.u ^ n * P.1 (d P.u) := by
  have h2 : d P.u ≠ 0 := fun e => hd (separable_derivation_vanishes_valuation_derivation_degree (valuation_one_implies_separable P P.valuation_uniformizer_properties.2.1) d e)
  have e : d (w * P.u ^ (n + 1)) = P.u ^ n *
      (algebraMap k F (n + 1) * w * d P.u + P.u * d w) := by
    rw [d.leibniz, d.leibniz_pow]
    simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel, map_add, map_natCast, map_one]
    push_cast
    ring
  have c : P.1 (algebraMap k F (n + 1) * w * d P.u) = P.1 (d P.u) := by
    rw [map_mul, map_mul, P.2.2 _ (Nat.cast_add_one_ne_zero n), hw, one_mul, one_mul]
  rw [e, map_mul, map_pow, P.1.map_add_eq_of_lt_left, c]
  rw [c, map_mul]
  exact (mul_le_mul_right (derivation_val_bound_by_generator d P hw.le) _).trans_lt
    (mul_lt_of_lt_one_left ((P.1.pos_iff).2 h2) (valuation_unit_strictly_less_than_one P))

theorem derivation_of_unit_nonzero_val {d : Derivation k F F} (hd : d ≠ 0) (P : place_type_measure_minkowski_constructions k F) {u : F} (hu : P.valuation_log_val u = 1) :
    d u ≠ 0 ∧ P.1 (d u) = P.1 (d P.u) := by
  have h2 : d P.u ≠ 0 := fun e => hd (separable_derivation_vanishes_valuation_derivation_degree (valuation_one_implies_separable P P.valuation_uniformizer_properties.2.1) d e)
  have h1 : P.1 (u / P.u) = 1 := by
    rw [map_div₀, (unit_valuation_implies_val_equal P hu).2, div_self ((P.1.ne_zero_iff).2 (valuation_unit_nonzero_valuation_derivation_degree_3 P))]
  refine ⟨fun e => hd (separable_derivation_vanishes_valuation_derivation_degree (valuation_one_implies_separable P hu) d e), ?_⟩
  rw [← div_mul_cancel₀ u (valuation_unit_nonzero_valuation_derivation_degree_3 P), d.leibniz, smul_eq_mul, smul_eq_mul,
    P.1.map_add_eq_of_lt_left, map_mul, h1, one_mul]
  rw [map_mul, map_mul, h1, one_mul]
  exact (mul_le_mul_right (derivation_val_bound_by_generator d P h1.le) _).trans_lt
    (mul_lt_of_lt_one_left ((P.1.pos_iff).2 h2) (valuation_unit_strictly_less_than_one P))

theorem nonzero_derivation_nonzero_on_transcendental_valuation_derivation_degree [CharZero k] {d : Derivation k F F} (hd : d ≠ 0) {f : F}
    (hf : Transcendental k f) : d f ≠ 0 := fun e => by
  have := transcendental_finite_dimensional_valuation_derivation_degree hf
  have : CharZero k⟮f⟯ := charZero_of_injective_algebraMap (algebraMap k _).injective
  exact hd (separable_derivation_vanishes_valuation_derivation_degree inferInstance d e)

theorem existence_of_witness_for_nonzero_derivation {d : Derivation k F F} (hd : d ≠ 0) : ∃ W, derivation_valuation_condition_valuation_derivation_degree d W := by
  obtain ⟨t, t₁, t₂⟩ := homogeneous_vector_delta_existence (k := k) (F := F)
  obtain ⟨s, hs⟩ := finite_generation_of_valuation_ideals t₁ t₂
  have t0 : d t ≠ 0 := fun e => hd (separable_derivation_vanishes_valuation_derivation_degree t₂ d e)
  have fin : ∀ f : F, {P : place_type_measure_minkowski_constructions k F | ¬ P.1 f ≤ 1}.Finite := fun f => by
    rcases eq_or_ne f 0 with rfl | pair_zero_eq_encode_decode_state
    · simp
    exact (polys_coeff_ne_one_finite pair_zero_eq_encode_decode_state).subset fun P hP e => hP e.le
  refine ⟨Finsupp.ofSupportFinite (fun P => -P.valuation_log_val (d P.u)) ((((fin t).union
    (s.finite_toSet.biUnion fun g _ => fin (d g))).union (polys_coeff_ne_one_finite t0)).subset fun P hP => ?_),
    fun P => rfl⟩
  by_contra c
  simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_iUnion, not_or, not_exists, not_not] at c
  obtain ⟨s1, s2⟩ := hs P c.1.1
  exact hP (show -P.valuation_log_val (d P.u) = 0 by
    rw [place_type_measure_minkowski_constructions.valuation_log_val, (derivation_valuation_bound_valuation_derivation_degree d P c.1.1 s1 c.2.le c.1.2 (valuation_unit_strictly_less_than_one P).le (s2 _ (valuation_unit_strictly_less_than_one P).le)).antisymm
      (c.2.ge.trans (derivation_val_bound_by_generator d P c.1.1)), WithZero.log_one, neg_neg])

theorem valuation_of_sum_component {W D : derivation_structure_standard_etale_charts k F} (h : v_degree_decomposition_property (W + D)) (hD : D ∈ valuation_span_submodule k F) : v_degree_decomposition_property W := fun E => by
  rw [h E, add_sub_right_comm, v_bound_add_principal_invariant hD]

theorem derivation_valuation_condition_valuation_derivation_degree.implies_valuation_derivation_degree [CharZero k] {d : Derivation k F F} (hd : d ≠ 0) {W : derivation_structure_standard_etale_charts k F}
    (h : derivation_valuation_condition_valuation_derivation_degree d W) : v_degree_decomposition_property W := by
  classical
  obtain ⟨t, ht, -⟩ := homogeneous_vector_delta_existence (k := k) (F := F)
  have t0 := nonzero_derivation_nonzero_on_transcendental_valuation_derivation_degree hd ht
  have : transcendental_extension_class_valuation_derivation_degree k (RatFunc k) := ⟨RatFunc.X, RatFunc.transcendental_X, by
    rw [RatFunc.adjoin_X]
    exact Module.Finite.of_surjective (Algebra.linearMap _ _) fun x => ⟨⟨x, trivial⟩, rfl⟩⟩
  let φ : RatFunc k →ₐ[k] F := (k⟮t⟯.val).comp (RatFunc.algEquivOfTranscendental t ht)
  have h_phi_maps_x : φ RatFunc.X = t := by simp [φ]
  obtain ⟨omega_singleton, W₀, h₀⟩ := exists_linear_map_extending_eval (k := k) (F := RatFunc k)
  obtain ⟨e, e₁, e₂⟩ := algebraically_closed_val_divisor_equiv (RatFunc.adjoin_X (K := k))
  have g_at_base := bound_is_zero_when_field_is_generated (RatFunc.adjoin_X (K := k))
  have dg : (W₀ + 2 • scaled_base_point (e none)).degree = 0 := by simp [h₀.implies_valuation_derivation_degree.field_extension_degree.1, g_at_base]
  obtain ⟨f, pair_zero_eq_encode_decode_state, hf⟩ := divisor_mem_iff_exists_valuation.1 (degree_zero_vpos_implies_special dg (by
    have := degree_plus_one_le_val_plus_bound (W₀ + 2 • scaled_base_point (e none))
    rw [dg, g_at_base] at this
    omega))
  have key : ∀ (Q : place_type_measure_minkowski_constructions k F) (π : RatFunc k), ((field_extension_with_base_equiv.linear_2 φ).project_x Q).valuation_log_val π = 1 →
      Q.valuation_log_val (d (φ π)) = (field_extension_with_base_equiv.linear_2 φ).e Q - 1 - W Q := fun Q π hπ => by
    have o : Q.valuation_log_val (φ π) = (field_extension_with_base_equiv.linear_2 φ).e Q := ((field_extension_with_base_equiv.linear_2 φ).valuation_of_map_formula Q π).trans (by rw [hπ, mul_one])
    obtain ⟨n, hn⟩ := Int.eq_succ_of_zero_lt ((field_extension_with_base_equiv.linear_2 φ).e_positive Q)
    have p0 : φ π ≠ 0 := (_root_.map_ne_zero φ).2 (unit_valuation_implies_val_equal _ hπ).1
    have u0 := pow_ne_zero (n + 1) (valuation_unit_nonzero_valuation_derivation_degree_3 Q)
    have := derivation_of_unit_times_generator_power hd Q (w := φ π / Q.u ^ (n + 1)) (n := n) (by
      rw [map_div₀, Q.v_as_polynomial_in_V p0, o, hn, map_pow, Q.valuation_uniformizer_properties.1, ← WithZero.exp_nsmul,
        div_eq_one_iff_eq WithZero.exp_ne_zero]
      simp)
    rw [div_mul_cancel₀ _ u0, ← map_pow, ← map_mul] at this
    rw [place_type_measure_minkowski_constructions.valuation_log_val, this, ← place_type_measure_minkowski_constructions.valuation_log_val, Q.valuation_mul_brunn_minkowski_lattice (pow_ne_zero _ (valuation_unit_nonzero_valuation_derivation_degree_3 Q)) (derivation_of_unit_nonzero_val hd Q Q.valuation_uniformizer_properties.2.1).1,
      ← zpow_natCast, Q.valuation_pow_additive_valuation_derivation_degree, Q.valuation_uniformizer_properties.2.1, h Q, hn]
    ring
  obtain ⟨ω, hω⟩ := extension_of_weighted_valuation (field_extension_with_base_equiv.linear_2 φ) h₀ (W := W + (monomial_weight k (d t) + monomial_weight k (φ f))) fun Q => by
    have a := congrArg (· ((field_extension_with_base_equiv.linear_2 φ).project_x Q)) hf
    have b : Q.valuation_log_val (φ f) = _ := (field_extension_with_base_equiv.linear_2 φ).valuation_of_map_formula Q f
    simp only [valuation_of_element, Finsupp.add_apply] at a ⊢
    rw [b, a]
    obtain ⟨o, ho⟩ := e.surjective ((field_extension_with_base_equiv.linear_2 φ).project_x Q)
    cases o with
    | none =>
      have schwarz_form_and_metric_smoothness : t ≠ 0 := fun z => t0 (by simp [z])
      have c := key Q RatFunc.X⁻¹ (by rw [← ho, ← zpow_neg_one, place_type_measure_minkowski_constructions.valuation_pow_additive_valuation_derivation_degree, e₁]; rfl)
      have c' : Q.valuation_log_val t = -(field_extension_with_base_equiv.linear_2 φ).e Q := 
        h_phi_maps_x ▸ ((field_extension_with_base_equiv.linear_2 φ).valuation_of_map_formula Q RatFunc.X).trans (by rw [← ho, e₁, mul_neg_one])
      rw [map_inv₀, h_phi_maps_x, d.leibniz_inv, smul_eq_mul, neg_mul, place_type_measure_minkowski_constructions.valuation_log_val, Valuation.map_neg, ← place_type_measure_minkowski_constructions.valuation_log_val,
        Q.valuation_mul_brunn_minkowski_lattice (pow_ne_zero _ (inv_ne_zero schwarz_form_and_metric_smoothness)) t0, inv_pow, ← zpow_natCast, ← zpow_neg,
        Q.valuation_pow_additive_valuation_derivation_degree, c'] at c
      simp only [← ho, Finsupp.smul_apply, Finsupp.single_eq_same]
      push_cast at c ⊢
      simp only [nsmul_eq_mul]
      push_cast
      linarith
    | some x =>
      have c := key Q (RatFunc.X - algebraMap k _ x) (by
        rw [← ho, ← valuation_of_element, e₂]
        simp)
      rw [map_sub, h_phi_maps_x, φ.commutes, map_sub, d.map_algebraMap, sub_zero] at c
      simp only [← ho, Finsupp.smul_apply]
      rw [Finsupp.single_eq_of_ne (by simp)]
      simp only [smul_zero, add_zero]
      linarith
  exact valuation_of_sum_component hω.implies_valuation_derivation_degree (add_mem (divisor_mem_iff_exists_valuation.2 ⟨_, t0, rfl⟩)
    (divisor_mem_iff_exists_valuation.2 ⟨_, (_root_.map_ne_zero φ).2 pair_zero_eq_encode_decode_state, rfl⟩))

end valuation_derivation_degree.V

end
