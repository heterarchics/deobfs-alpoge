import Proofs.valuation_ring_extension_3

noncomputable section
namespace bounded_height_framework.filter_structure_shift_lift_convexity
namespace bivariate_polynomial_evaluation
open valuation_derivation_degree.V IsLocalRing Polynomial IntermediateField Module TensorProduct
open scoped Classical Polynomial.Bivariate

variable {K L : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field L] [Algebra K L] [transcendence_cone_data K L] {m : ℕ}
  {Q : Fin m → place_type_measure_minkowski_constructions K L} {R : Subring K} {c : reduction_problem_data K L m} {W : ValuationSubring K}

omit [IsAlgClosed K] [CharZero K] [transcendence_cone_data K L] in
theorem valuation_algebraMap_lt_one_iff {U : ValuationSubring L} (h : weighted_homogeneous_support_condition W U) (a : K) :
    U.valuation (algebraMap K L a) < 1 ↔ W.valuation a < 1 := by
  rw [← ValuationSubring.mem_nonunits_iff, ← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or,
    ValuationSubring.mem_nonunits_iff_or, ← map_inv₀, h, map_eq_zero]

theorem valuation_lt_one_shift {F : Type} [Field F] (U : ValuationSubring F) {a b : F} (h : U.valuation (a - b) < 1) :
    U.valuation a < 1 ↔ U.valuation b < 1 :=
  ⟨fun e => by simpa using U.valuation.map_sub_lt e h, fun e => by simpa using U.valuation.map_add_lt h e⟩

theorem filter_indices_by_bool (h : condition_level_5_valuation_ring_axioms) (hW : ∀ q : ℚ, (q : K) ∈ W) {f : L} (tr : Transcendental K f)
    (hφ : c.φ ∈ ({f, f⁻¹} : Set L)) (g : c.good_function_structure_probabilistic_independence_bounds W.toSubring Q) (choose_good_lift : c.z ∈ integral_closure_gen_valuation_ring_axioms W.toSubring c.φ)
    (lc : integral_closure_gen_valuation_ring_axioms W.toSubring c.φ ≤ c.ring W.toSubring) {U : ValuationSubring L} (index_map_fin2_to_fin7 : weighted_homogeneous_support_condition W U) (h_phi_in_u : c.φ ∈ U)
    (hh : U.valuation (c.val c.h) = 1) :
    U.valuation (c.denominator_2 Q) < 1 ↔ ∃ j, center_subring W f U = center_subring W f (core_K_indexed W (Q j)) := by
  have lw := h.valuation_subring_set K L W hW f tr
  have hs := (h.basic K L W hW).2.2.2.2
  have h_extended_model : integral_closure_gen_valuation_ring_axioms W.toSubring c.φ ≤ U.toSubring := adic_subring_le_valuation_ring (fun a m => (index_map_fin2_to_fin7 a).2 m) h_phi_in_u
  have tower_height_base : ∀ a ∈ W.toSubring, algebraMap K L a ∈ integral_closure_gen_valuation_ring_axioms W.toSubring c.φ := fun a m => gen_le (algebra_map_mem_gen m)
  have h_mem_adj : c.φ ∈ integral_closure_gen_valuation_ring_axioms W.toSubring c.φ := gen_le (mem_gen_of_mem_set rfl)
  have hB : c.val c.h ∈ integral_closure_gen_valuation_ring_axioms W.toSubring c.φ := val_poly_in_subring tower_height_base h_mem_adj choose_good_lift fun i j => (g.coeff i j).2
  have on : ∀ j, (Q j).1 c.φ ≤ 1 → (Q j).1 (c.val c.h)⁻¹ ≤ 1 → c.log_val_sum_bound = some j := fun j a b => by
    by_contra n
    rw [map_inv₀, inv_le_one₀ ((Valuation.pos_iff _).2 g.ne)] at b
    exact (g.off j n).elim a.not_gt b.not_gt
  have of_target : ∀ j y, (Q j).1 y ≤ 1 → (core_K_indexed W (Q j)).valuation (y - algebraMap K L ((Q j).ev y)) < 1 := fun j y l => by
    have := (Q j).valuation_sub_algebra_map_lt_one l
    exact ((hs (Q j)).2 _).2.2.2 ⟨this.le, by simp [((Q j).residue_map_eq_zero_iff this.le).2 this]⟩
  constructor
  · intro l
    obtain ⟨j, e⟩ : ∃ j, c.log_val_sum_bound = some j := Option.ne_none_iff_exists'.1 fun e => by simp [reduction_problem_data.denominator_2, e] at l
    obtain ⟨E0_mul_vanishes, hs⟩ := hs (Q j)
    have pt := (g.point j e).2.1
    have param_bound_2 : c.ring W.toSubring ≤ U.toSubring := ring_b_le_R (fun a m => (index_map_fin2_to_fin7 a).2 m) h_phi_in_u (h_extended_model choose_good_lift) (unit_valuation_implies_inverse_in_subring_bivariate_polynomial_evaluation U hh)
    have h_ring_le_core : c.ring W.toSubring ≤ (core_K_indexed W (Q j)).toSubring := gen_le_iff.2 ⟨fun a m => (E0_mul_vanishes a).2 m,
      fun y m => (hs y).2.1.2 (pt y m)⟩
    obtain ⟨-, a, idempotent_commutes_with_a, -, -, ha⟩ := h.section_map_from_spec_open K L m Q _ c g
    have key : ∀ y ∈ c.ring W.toSubring, U.valuation y = 1 ↔ (core_K_indexed W (Q j)).valuation y = 1 := fun y m => by
      obtain ⟨l', w⟩ := (hs y).2.1.1 (h_ring_le_core m)
      obtain ⟨b, matrix_dim⟩ := Ideal.mem_span_singleton'.1 ((ha ⟨_, sub_mem m (algebra_map_mem_gen w)⟩).2 fun j' r => by
        obtain rfl : j = j' := Option.some.inj (e.symm.trans (on j' (r _ ring_generated_membership.1) (r _ ring_generated_membership.2.2)))
        exact (Q j).valuation_sub_algebra_map_lt_one l')
      have matrix_dim : b.1 * a.1 = y - algebraMap K L ((Q j).ev y) := congrArg Subtype.val matrix_dim
      have : U.valuation (y - algebraMap K L ((Q j).ev y)) < 1 := by
        rw [← matrix_dim, map_mul, idempotent_commutes_with_a]
        exact (mul_le_of_le_one_left' ((U.valuation_le_one_iff _).2 (param_bound_2 b.2))).trans_lt l
      rw [valuation_unit_iff_not_less_than_one U (param_bound_2 m), valuation_unit_iff_not_less_than_one _ (h_ring_le_core m), valuation_lt_one_shift U this, valuation_lt_one_shift _ (of_target j y l'), valuation_algebraMap_lt_one_iff index_map_fin2_to_fin7,
        valuation_algebraMap_lt_one_iff E0_mul_vanishes]
    refine ⟨j, Subring.ext fun x => ?_⟩
    rw [(lw U index_map_fin2_to_fin7).1 _ hφ h_phi_in_u, (lw _ E0_mul_vanishes).1 _ hφ (h_ring_le_core ring_generated_membership.1)]
    exact exists_congr fun s => and_congr_right fun m => and_congr_left fun _ => key s (lc m)
  · rintro ⟨j, e⟩
    obtain ⟨E0_mul_vanishes, hs⟩ := hs (Q j)
    have lo : ∀ y ∈ integral_closure_gen_valuation_ring_axioms W.toSubring c.φ, y ∈ center_subring W f U := fun y m =>
      ((lw U index_map_fin2_to_fin7).1 _ hφ h_phi_in_u y).2 ⟨1, one_mem _, map_one _, by rwa [one_mul]⟩
    have le : ∀ y ∈ center_subring W f U, (Q j).1 y ≤ 1 ∧ (Q j).ev y ∈ W := fun y m =>
      (hs y).2.1.1 ((lw _ E0_mul_vanishes).2.2.1 (e ▸ m))
    have φQ := le _ (lo _ h_mem_adj)
    have em := on j φQ.1 (le _ ((lw U index_map_fin2_to_fin7).2.2.2.1 _ (lo _ hB) hh)).1
    rw [show c.denominator_2 Q = c.φ - algebraMap K L ((Q j).ev c.φ) by simp [reduction_problem_data.denominator_2, em]]
    exact (((lw _ E0_mul_vanishes).2.2.2.2.2.2.2.1 U index_map_fin2_to_fin7).1 e.symm _ (e ▸ lo _ (sub_mem h_mem_adj (tower_height_base _ φQ.2)))).2 (of_target j _ φQ.1)

theorem inj (h : condition_level_5_valuation_ring_axioms) (hW : ∀ q : ℚ, (q : K) ∈ W) {φ : L} {V : lifted_valuation L W} (hV : relevant_valuations_set W φ = {V})
    {s : Set L} (hs : gen W.toSubring s = integral_closure_gen_valuation_ring_axioms W.toSubring φ) [Algebra R W.toSubring] {E : Type} [Field E]
    [Algebra R E] (r : W.toSubring →ₐ[R] E) (hr : Function.Surjective r) (i : E →+* V.residue_field_of_lift)
    (hi : ∀ a, i (r a) = V.subgroup_map (algebraMap K L a))
    (e : W.toSubring ⊗[R] gen R s ≃+* gen W.toSubring s) (he : ∀ a y, (e (a ⊗ₜ y) : L) = algebraMap K L a * y)
    (le : gen R s ≤ V.V.toSubring) (Λ : E ⊗[R] gen R s →+* V.residue_field_of_lift)
    (hΛ : ∀ a y, Λ (a ⊗ₜ y) = i a * V.subgroup_map y) : Function.Injective Λ := by
  have range_e_mulvec_iff_fixed : V ∈ relevant_valuations_set W φ := hV ▸ rfl
  obtain ⟨-, val, -, tr⟩ := (h.basic K L W hW).2.2.1 V
  have cl := (h.closure K L W hW φ (tr φ range_e_mulvec_iff_fixed).1).2.2.2.2.1
  have le' : gen W.toSubring s ≤ V.V.toSubring := fun y m => ((cl y).1 (hs ▸ m)).2 V range_e_mulvec_iff_fixed
  let π := Algebra.TensorProduct.map r (AlgHom.id R (gen R s))
  have surjectivity_alpha : Function.Surjective π := Algebra.TensorProduct.map_surjective _ _ hr Function.surjective_id
  have eq : ∀ t, Λ (π t) = V.subgroup_map (e t) := fun t => by
    induction t with
    | tmul a y => rw [he, V.cast_zmod_mul ((V.above _).2 a.2) (le y.2), ← hi]; exact hΛ _ _
    | add a b ha hb => rw [map_add, map_add, map_add, ha, hb, ← V.cast_zmod_add (le' (e a).2) (le' (e b).2)]; rfl
  refine (injective_iff_map_eq_zero _).2 fun t ht => ?_
  obtain ⟨t, rfl⟩ := surjectivity_alpha t
  rw [eq, V.residue_hahn_series_zero_iff (le' (e t).2)] at ht
  obtain ⟨a, ha⟩ := val (e t)
  rcases eq_or_ne a 0 with rfl | a0
  · have : e t = 0 := Subtype.ext (by simpa using ha)
    rw [e.map_eq_zero_iff.1 this, map_zero]
  have h_gamma_weighted := (map_ne_zero (algebraMap K L)).2 a0
  have lt := (valuation_algebraMap_lt_one_iff V.above a).1 (ha ▸ ht)
  have scaled_height := (W.valuation_le_one_iff a).1 lt.le
  have : algebraMap K L a⁻¹ * e t ∈ gen W.toSubring s := hs.ge <| (cl _).2
    ⟨mul_mem (gen_le (algebra_map_mem_gen trivial)) ((cl _).1 (hs.le (e t).2)).1, fun V' m => by
      rw [show V' = V by simpa [hV] using m]
      exact (V.V.valuation_le_one_iff _).1 (by rw [map_mul, ha, ← map_mul, map_inv₀, inv_mul_cancel₀ h_gamma_weighted, map_one])⟩
  obtain ⟨t', ht'⟩ := e.surjective ⟨_, this⟩
  have : t = (⟨a, scaled_height⟩ : W.toSubring) ⊗ₜ 1 * t' := e.injective (Subtype.ext (by
    rw [map_mul, Subring.coe_mul, he, ht']; simp [h_gamma_weighted]))
  have poly_f : r ⟨a, scaled_height⟩ = 0 := i.injective (by rw [hi, map_zero, V.residue_hahn_series_zero_iff ((V.above a).2 scaled_height), ← ha]; exact ht)
  rw [this, map_mul, Algebra.TensorProduct.map_tmul, poly_f, zero_tmul, zero_mul]

end bivariate_polynomial_evaluation
open bivariate_polynomial_evaluation valuation_derivation_degree.V IsLocalRing

theorem is_valuation_ring_axioms (h : condition_level_5_valuation_ring_axioms) : bivariate_eval_subalgebra := by
  intro K L _ _ _ _ _ _ W hW m Q d k Δ R d0 g
  obtain ⟨fin, span_2⟩ := (h.lift_to_QD K L).2 m Q d k Δ
  obtain ⟨s, hs, up⟩ := fin R g
  have lc : ∀ {R b c}, Δ.good_function_structure_probabilistic_independence_bounds R Q d k → c ∈ Δ.torsor_construction b → Δ.ring R b ≤ c.ring R := fun g m =>
    gen_le_iff.2 ⟨fun _ => algebra_map_mem_gen, Set.range_subset_iff.2 (g.local_deriv_bound _ _ m).2.2.2.1⟩
  refine ⟨fun b c m => ?_, fun exists_group_bounded_array smul_2 V hV => ?_⟩
  · have g' := up ⊤ fun _ _ => trivial
    exact valuation_extension_property_bivariate_polynomial_evaluation h (g'.local_deriv_bound b c m).2.1 ((g'.local_deriv_bound b c m).1 ▸ (g'.normal b).trans (lc g' m))
  have g' := up W.toSubring fun _ m => exists_group_bounded_array (hs m)
  have can := (h.canonical K L W hW m Q d k Δ d0 g').1
  obtain ⟨_, _, hb, hb', -⟩ := h.basic K L W hW
  obtain ⟨_, -, mv, -⟩ := hb V
  have hV' : ∀ b, relevant_valuations_set W (Δ.φ b) = {V} := fun b => by
    cases b
    exacts [hV, (h.closure K L W hW _ g.tr).2.2.1.trans hV]
  have range_e_mulvec_iff_fixed : ∀ b, V ∈ relevant_valuations_set W (Δ.φ b) := fun b => hV' b ▸ rfl
  have h_lin_indep_16 : ∀ b, Δ.ring R b ≤ integral_closure_gen_valuation_ring_axioms W.toSubring (Δ.φ b) := fun b => can b ▸ gen_mono_x exists_group_bounded_array subset_rfl
  have le' : ∀ b, integral_closure_gen_valuation_ring_axioms W.toSubring (Δ.φ b) ≤ V.V.toSubring := fun b => adic_subring_le_valuation_ring (fun a m => (V.above a).2 m) (range_e_mulvec_iff_fixed b).1
  have le : ∀ b, Δ.ring R b ≤ V.V.toSubring := fun b => (h_lin_indep_16 b).trans (le' b)
  have perm_invariant_family_pointwise : Δ.f ∈ V.V := (range_e_mulvec_iff_fixed false).1
  have tr := fun b => (mv _).1 (range_e_mulvec_iff_fixed b)
  have ex : ∀ b, (if b = true then (V.subgroup_map Δ.f)⁻¹ else V.subgroup_map Δ.f) = V.subgroup_map (Δ.φ b) := fun b => by
    cases b
    exacts [rfl, (V.red_inv_val_eq_one (V.valuation_eq_one_iff_unit_map_nonzero.1 (transcendental_ne_zero_valuation_derivation_degree (tr false)))).symm]
  have ch : ∀ b, ∀ c ∈ Δ.torsor_construction b, c.φ = Δ.φ b ∧ c.good_function_structure_probabilistic_independence_bounds W.toSubring Q ∧ c.z ∈ integral_closure_gen_valuation_ring_axioms W.toSubring (Δ.φ b) ∧
      integral_closure_gen_valuation_ring_axioms W.toSubring (Δ.φ b) ≤ c.ring W.toSubring ∧ c.coprime_condition W.toSubring := fun b c m => by
    obtain ⟨a, ha, a', ha', e⟩ := smul_2 b c m
    exact ⟨(g'.local_deriv_bound b c m).1, (g'.local_deriv_bound b c m).2.1, can b ▸ (g'.local_deriv_bound b c m).2.2.1, can b ▸ lc g' m,
      a, gen_mono_x exists_group_bounded_array subset_rfl ha, a', gen_mono_x exists_group_bounded_array subset_rfl ha', e⟩
  have h_extended_model : ∀ b P, P.1 (V.subgroup_map (Δ.φ b)) ≤ 1 → integral_closure_gen_valuation_ring_axioms W.toSubring (Δ.φ b) ≤ (tower_solution.ring ⟨V, P⟩).toSubring :=
    fun b P l => adic_subring_le_valuation_ring (fun a m => ((hb' ⟨V, P⟩).1 a).2 m) (((hb' ⟨V, P⟩).2 _).2.1.2 ⟨(range_e_mulvec_iff_fixed b).1, l⟩)
  refine ⟨⟨(residue W).comp (Subring.inclusion exists_group_bounded_array), fun b => residue_map_restriction V (le b), V.subgroup_map Δ.f, tr false, fun b a => ?_,
    fun y y' n e => ?_, fun b => ?_, fun b Λ hΛ => ?_, fun b c m hh a O algebra_extension_property_valuation_approximation_main idempotent_commutes_with_a normalized_valuation_ratio_core_diophantine_approximation mem_valuation_subring_2 h1 => ?_⟩⟩
  · rw [residue_map_restriction_evaluation]; exact V.extend_valuation_algebra_map ⟨a, exists_group_bounded_array a.2⟩
  · rw [residue_map_restriction_evaluation, residue_map_restriction_evaluation, e, V.cast_zmod_mul (le _ y'.2) (pow_mem perm_invariant_family_pointwise n), V.red_pow_nat perm_invariant_family_pointwise]
  · rw [ex]
    refine le_antisymm (gen_le_iff.2 ⟨fun a m => gen_le (algebra_map_mem_gen m), ?_⟩) fun y₀ m₀ => ?_
    · rintro _ ⟨y, rfl⟩
      refine ((h.closure _ _ ⊤ (fun _ => trivial) _ (tr b)).2.2.2.1 _).2 fun P l => ?_
      rw [residue_map_restriction_evaluation]
      exact (((hb' ⟨V, P⟩).2 _).2.1.1 (h_extended_model b P l (h_lin_indep_16 b y.2))).2
    · obtain ⟨β, hβ, e⟩ := g'.cover b
      obtain ⟨y, m, rfl⟩ := normal_form V h hW (range_e_mulvec_iff_fixed b) _ (ch b) β (fun c => can b ▸ hβ c) e m₀
      have : Δ.ring W.toSubring b ≤ ((gen (⊤ : Subring (ResidueField W)) (Set.range (residue_map_restriction V (le b)))).comap
          (residue V.V)).map V.V.subtype := gen_le_iff.2 ⟨fun a m => ⟨V.hahn_series_algebra_map_eventual_arithmetic_properties ⟨a, m⟩,
            algebra_map_mem_gen (a := residue W ⟨a, m⟩) trivial, rfl⟩, fun y m =>
              ⟨⟨y, le b (mem_gen_of_mem_set m)⟩, mem_gen_of_mem_set ⟨⟨y, mem_gen_of_mem_set m⟩, rfl⟩, rfl⟩⟩
      obtain ⟨y', m', rfl⟩ := this (can b ▸ m)
      exact V.extend_valuation_coe y' ▸ m'
  · let _ := (Subring.inclusion exists_group_bounded_array).toAlgebra
    let _ := ((residue W).comp (Subring.inclusion exists_group_bounded_array)).toAlgebra
    obtain ⟨e, he⟩ := span_2 R W.toSubring g exists_group_bounded_array (fun _ => rfl) (Set.range fun i => Δ.e i / Δ.u b) (by cases b <;> simp)
    exact inj (R := R) h hW (hV' b) (can b) ⟨residue W, fun _ => rfl⟩ (residue_surjective (R := W))
      (algebraMap _ _) (fun a => (V.extend_valuation_algebra_map ⟨a, a.2⟩).symm) e he (le b) Λ fun a y => by rw [hΛ, residue_map_restriction_evaluation]
  · obtain ⟨h_phi_compat, gc, choose_good_lift, l, -⟩ := ch b c m
    rw [ex] at mem_valuation_subring_2
    rw [residue_map_restriction_evaluation] at h1 ⊢
    rcases eq_or_ne O ⊤ with rfl | top
    · refine iff_of_false (fun l => ?_) ?_
      · rw [← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or, idempotent_commutes_with_a] at l
        have l := l.resolve_right (not_not.2 trivial)
        rw [V.residue_hahn_series_zero_iff (idempotent_commutes_with_a ▸ le b a.2), reduction_problem_data.denominator_2] at l
        cases e : c.log_val_sum_bound with
        | none => simp [e] at l
        | some j => rw [e, h_phi_compat] at l; exact l.not_ge ((range_e_mulvec_iff_fixed b).2 _)
      · rintro ⟨j, P, e, -⟩
        have : P.1 P.u⁻¹ ≤ 1 := show P.u⁻¹ ∈ P.1.valuationSubring from e ▸ trivial
        rw [map_inv₀, inv_le_one₀ ((Valuation.pos_iff _).2 (valuation_unit_nonzero_valuation_derivation_degree_3 P))] at this
        exact this.not_gt (valuation_unit_strictly_less_than_one P)
    obtain ⟨P, hP⟩ := valuation_subring_gives_place O top normalized_valuation_ratio_core_diophantine_approximation
    obtain rfl : O = P.1.valuationSubring := ValuationSubring.ext _ _ hP
    have eqv := P.1.isEquiv_valuation_valuationSubring
    obtain ⟨index_map_fin2_to_fin7, hU⟩ := hb' ⟨V, P⟩
    have := filter_indices_by_bool h hW g.tr (by rw [h_phi_compat]; cases b <;> simp [geometric_setup_linear_recurrence_and_polynomial_bounds.φ]) gc (h_phi_compat ▸ choose_good_lift) (h_phi_compat ▸ l) index_map_fin2_to_fin7
      (h_phi_compat ▸ (hU _).2.1.2 ⟨(range_e_mulvec_iff_fixed b).1, mem_valuation_subring_2⟩) (algebra_extension_property_valuation_approximation_main ▸ (valuation_unit_iff_not_less_than_one _ (h_extended_model b P mem_valuation_subring_2 (h_lin_indep_16 b hh.2))).2 fun l =>
        (eqv.lt_one_iff_lt_one.1 ((hU _).2.2.1 l).2).ne h1)
    rw [← idempotent_commutes_with_a, (hU _).2.2, and_iff_right (show a.1 ∈ V.V from le b a.2)] at this
    refine (eqv.lt_one_iff_lt_one.symm.trans this).trans (exists_congr fun j => ⟨fun e => ⟨P, rfl, e⟩, ?_⟩)
    rintro ⟨P', e, e'⟩
    obtain rfl : P = P' := place_type_measure_minkowski_constructions.valuation_extensionality_valuation_derivation_degree_3 fun f l => show f ∈ P'.1.valuationSubring from e ▸ l
    exact e'

end bounded_height_framework.filter_structure_shift_lift_convexity
