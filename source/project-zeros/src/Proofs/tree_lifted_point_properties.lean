module
public import Proofs.tower_action_fiber_map
public import Proofs.coupling_measure_distance

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal

noncomputable section

namespace spectral_character_approximation.matroid_extension

open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds additive_combinatorics_sieve.Field spectral_character_approximation.matroid_extension.ring_like_structure_on_relation

variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : finite_strict_complete_distance.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : field_bridge_data 𝔽 O M P 𝔓} {n n' : B.T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.X}

private theorem pow_in_class (T : entropy_decomposition_determinant.ring_like_structure_on_relation) : T.o ∈ T.C Unit :=
  T.pointwise_bound Unit (by simpa only [entropy_decomposition_determinant.ring_like_structure_on_relation.sub_pow_unit_eq_id] using T.o_in_C_unit Unit)

private theorem translate_preserves_property {T : entropy_decomposition_determinant.ring_like_structure_on_relation} {Λ : T.Sub Unit} (h : is_unit_sub T Λ) (t : ℝ) : is_unit_sub T (T.power_2 t Λ) := by
  obtain ⟨hL, φ, h1, h2⟩ := h
  have ho := pow_in_class T
  have hΛ := T.pointwise_bound Unit hL
  have hlo : T.power_2 (φ + |t|) T.o ≤ T.power_2 t Λ :=
    calc T.power_2 (φ + |t|) T.o ≤ T.power_2 (t + φ) T.o :=
          entropy_decomposition_determinant.ring_like_structure_on_relation.antitone_in_time (by linarith [le_abs_self t, neg_abs_le t]) ho
      _ = T.power_2 t (T.power_2 φ T.o) := entropy_decomposition_determinant.ring_like_structure_on_relation.add_apply_2 _ _ ho
      _ ≤ T.power_2 t Λ := (entropy_decomposition_determinant.ring_like_structure_on_relation.strict_mono_iff t (T.power_in_span_2 _ _ ho) hΛ).2 h1
  have bound_monotone_exponent : T.power_2 t Λ ≤ T.power_2 (-(φ + |t|)) T.o :=
    calc T.power_2 t Λ ≤ T.power_2 t (T.power_2 (-φ) T.o) := (entropy_decomposition_determinant.ring_like_structure_on_relation.strict_mono_iff t hΛ (T.power_in_span_2 _ _ ho)).2 h2
      _ = T.power_2 (t + -φ) T.o := (entropy_decomposition_determinant.ring_like_structure_on_relation.add_apply_2 _ _ ho).symm
      _ ≤ T.power_2 (-(φ + |t|)) T.o := entropy_decomposition_determinant.ring_like_structure_on_relation.antitone_in_time (by linarith [le_abs_self t, neg_abs_le t]) ho
  exact ⟨entropy_decomposition_determinant.ring_like_structure_on_relation.eval_of_le_member_in_le t hL, φ + |t|, hlo, bound_monotone_exponent⟩

private theorem intersection_preserves_property {T : entropy_decomposition_determinant.ring_like_structure_on_relation} {Λ Λ' : T.Sub Unit} (h : is_unit_sub T Λ) (h' : is_unit_sub T Λ') :
    is_unit_sub T (Λ ⊓ Λ') := by
  obtain ⟨hL, φ, h1, h2⟩ := h
  obtain ⟨hL', φ', h_coeff_eq_5, -⟩ := h'
  have ho := pow_in_class T
  exact ⟨(T.L Unit).inf_mem hL hL', max φ φ',
    le_inf ((entropy_decomposition_determinant.ring_like_structure_on_relation.antitone_in_time (le_max_left φ φ') ho).trans h1)
      ((entropy_decomposition_determinant.ring_like_structure_on_relation.antitone_in_time (le_max_right φ φ') ho).trans h_coeff_eq_5),
    inf_le_left.trans (h2.trans (entropy_decomposition_determinant.ring_like_structure_on_relation.antitone_in_time (neg_le_neg (le_max_left φ φ')) ho))⟩

private def lifted_point {Λ : B.T.Sub Unit} (h : is_unit_sub B.T Λ) (w : M.F) : B.T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.X :=
  application h ((B.make_from_power Λ h).pair_equiv_fin_mul.step_function_map w)

private theorem lifted_point_first_coord {Λ : B.T.Sub Unit} (h : is_unit_sub B.T Λ) (w : M.F) :
    (lifted_point h w).pt.1 = ((B.make_from_power Λ h).pair_equiv_fin_mul.step_function_map w).pt.1 := by
  unfold lifted_point
  exact localization_map_fst h _

private theorem lifted_point_is_lub {Λ : B.T.Sub Unit} (h : is_unit_sub B.T Λ) {w : M.F}
    (hw : (Set.range w.step).Finite) :
    IsLUB (Set.range fun β : ℝ => B.T.power_2 (-β) (truncate_sub h (B.stab_preserved_under (w.step β))))
      ((B.make_from_power Λ h).pair_equiv_fin_mul.step_function_map w).pt.1 :=
  (B.make_from_power Λ h).pair_equiv_fin_mul.range_finite_x w hw

private theorem lifted_point_lub_with_bound {Λ : B.T.Sub Unit} (h : is_unit_sub B.T Λ) {w : M.F} (hw : (Set.range w.step).Finite)
    {E : ℝ} (hE : norm_cone_card_bound h ≤ E) :
    IsLUB (Set.range fun β : ℝ => B.T.power_2 (-β) (Λ ⊓ B.T.power_2 (-E) (B.stab_preserved_under (w.step β)))) (lifted_point h w).pt.1 := by
  have e : ∀ β, truncate_sub h (B.stab_preserved_under (w.step β)) = Λ ⊓ B.T.power_2 (-E) (B.stab_preserved_under (w.step β)) := fun β => by
    rw [← truncate_sub_eq h (B.approx_dual_basis _).1 hE, entropy_decomposition_determinant.ring_like_structure_on_relation.sub_pow_unit_eq_id]
  rw [lifted_point_first_coord]
  simp only [← e]
  exact lifted_point_is_lub h hw

private theorem lifted_point_time_shift {Λ : B.T.Sub Unit} (h : is_unit_sub B.T Λ) (w : M.F) :
    B.T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.lub_value (lifted_point h w).pt.1 = B.T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.lub_value Λ + w.step_mean := by
  have h1 : (B.T.make_from_power Λ h).toadmissible_lattice_structure_entropy_decomposition_determinant_3.lub_value ((B.make_from_power Λ h).pair_equiv_fin_mul.step_function_map w).pt.1 = w.step_mean :=
    (B.make_from_power Λ h).pair_equiv_fin_mul.f_of_f_is_identity w
  rw [measure_L_subtracts_power h ((B.make_from_power Λ h).pair_equiv_fin_mul.step_function_map w).pt.2] at h1
  simp only [Fintype.card_unit, Nat.cast_one, one_mul] at h1
  rw [lifted_point_first_coord]
  linarith

private theorem lifted_point_monotone {Λ₁ Λ₂ : B.T.Sub Unit} (h₁ : is_unit_sub B.T Λ₁) (h₂ : is_unit_sub B.T Λ₂) (hle : Λ₁ ≤ Λ₂)
    {w : M.F} (hw : (Set.range w.step).Finite) : (lifted_point h₁ w).pt.1 ≤ (lifted_point h₂ w).pt.1 := by
  have l₂ := lifted_point_lub_with_bound h₂ hw (le_max_right (norm_cone_card_bound h₁) (norm_cone_card_bound h₂))
  refine (lifted_point_lub_with_bound h₁ hw (le_max_left (norm_cone_card_bound h₁) (norm_cone_card_bound h₂))).2 ?_
  rintro _ ⟨β, rfl⟩
  refine le_trans ?_ (l₂.1 ⟨β, rfl⟩)
  have hX := B.T.power_in_span_2 (-max (norm_cone_card_bound h₁) (norm_cone_card_bound h₂)) _ (B.approx_dual_basis (w.step β)).1.1
  exact (entropy_decomposition_determinant.ring_like_structure_on_relation.strict_mono_iff (-β) ((B.T.C Unit).inf_mem (B.T.pointwise_bound Unit h₁.1) hX)
    ((B.T.C Unit).inf_mem (B.T.pointwise_bound Unit h₂.1) hX)).2 (inf_le_inf_right _ hle)

private theorem translate_interchange_identity (t β E : ℝ) {Λ S : B.T.Sub Unit} (hΛ : Λ ∈ B.T.C Unit) (hS : S ∈ B.T.C Unit) :
    B.T.power_2 t (B.T.power_2 (-β) (Λ ⊓ B.T.power_2 (-(E + t)) S)) = B.T.power_2 (-β) (B.T.power_2 t Λ ⊓ B.T.power_2 (-E) S) := by
  have hX : Λ ⊓ B.T.power_2 (-(E + t)) S ∈ B.T.C Unit := (B.T.C Unit).inf_mem hΛ (B.T.power_in_span_2 _ S hS)
  rw [← entropy_decomposition_determinant.ring_like_structure_on_relation.add_apply_2 _ _ hX, show t + -β = -β + t by ring, entropy_decomposition_determinant.ring_like_structure_on_relation.add_apply_2 _ _ hX,
    entropy_decomposition_determinant.ring_like_structure_on_relation.inf_shift_lift_convexity _ hΛ (B.T.power_in_span_2 _ S hS), ← entropy_decomposition_determinant.ring_like_structure_on_relation.add_apply_2 _ _ hS, show t + -(E + t) = -E by ring]

private theorem lifted_point_equivariant {Λ : B.T.Sub Unit} (h : is_unit_sub B.T Λ) (t : ℝ) (ht : is_unit_sub B.T (B.T.power_2 t Λ))
    {w : M.F} (hw : (Set.range w.step).Finite) : (lifted_point ht w).pt.1 = B.T.power_2 t (lifted_point h w).pt.1 := by
  obtain ⟨E, hE, h_k_exists_2⟩ : ∃ E, norm_cone_card_bound ht ≤ E ∧ norm_cone_card_bound h ≤ E + t :=
    ⟨norm_cone_card_bound ht + norm_cone_card_bound h + |t|, by linarith [nonneg_bound_nonneg h, abs_nonneg t],
      by linarith [nonneg_bound_nonneg ht, neg_abs_le t]⟩
  have lt := lifted_point_lub_with_bound ht hw hE
  have l := lifted_point_lub_with_bound h hw h_k_exists_2
  have hΛ := B.T.pointwise_bound Unit h.1
  have hS : ∀ β, B.stab_preserved_under (w.step β) ∈ B.T.C Unit := fun β => (B.approx_dual_basis _).1.1
  have hf : ∀ β, B.T.power_2 (-β) (Λ ⊓ B.T.power_2 (-(E + t)) (B.stab_preserved_under (w.step β))) ∈ B.T.C Unit := fun β =>
    B.T.power_in_span_2 _ _ ((B.T.C Unit).inf_mem hΛ (B.T.power_in_span_2 _ _ (hS β)))
  have hU := B.T.pointwise_bound Unit (lifted_point h w).pt.2
  have hU' := B.T.pointwise_bound Unit (lifted_point ht w).pt.2
  apply le_antisymm
  · apply lt.2
    rintro _ ⟨β, rfl⟩
    dsimp only
    rw [← translate_interchange_identity t β E hΛ (hS β)]
    exact (entropy_decomposition_determinant.ring_like_structure_on_relation.strict_mono_iff t (hf β) hU).2 (l.1 ⟨β, rfl⟩)
  · have h1 : (lifted_point h w).pt.1 ≤ B.T.power_2 (-t) (lifted_point ht w).pt.1 := by
      apply l.2
      rintro _ ⟨β, rfl⟩
      dsimp only
      have hb := lt.1 ⟨β, rfl⟩
      dsimp only at hb
      rw [← translate_interchange_identity t β E hΛ (hS β)] at hb
      have e : B.T.power_2 (-t) (B.T.power_2 t (B.T.power_2 (-β) (Λ ⊓ B.T.power_2 (-(E + t)) (B.stab_preserved_under (w.step β))))) =
          B.T.power_2 (-β) (Λ ⊓ B.T.power_2 (-(E + t)) (B.stab_preserved_under (w.step β))) := by
        rw [← entropy_decomposition_determinant.ring_like_structure_on_relation.add_apply_2 _ _ (hf β), neg_add_cancel, entropy_decomposition_determinant.ring_like_structure_on_relation.shift_zero_eq_id_shift_lift_convexity (hf β)]
      rw [← e]
      exact (entropy_decomposition_determinant.ring_like_structure_on_relation.strict_mono_iff (-t) (B.T.power_in_span_2 _ _ (hf β)) hU').2 hb
    calc B.T.power_2 t (lifted_point h w).pt.1 ≤ B.T.power_2 t (B.T.power_2 (-t) (lifted_point ht w).pt.1) :=
          (entropy_decomposition_determinant.ring_like_structure_on_relation.strict_mono_iff t hU (B.T.power_in_span_2 _ _ hU')).2 h1
      _ = (lifted_point ht w).pt.1 := by
          rw [← entropy_decomposition_determinant.ring_like_structure_on_relation.add_apply_2 _ _ hU', add_neg_cancel, entropy_decomposition_determinant.ring_like_structure_on_relation.shift_zero_eq_id_shift_lift_convexity hU']

private theorem distance_nonexpansion {x x' : B.T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.X} (hx : is_unit_sub B.T x.pt.1) (hx' : is_unit_sub B.T x'.pt.1)
    {w : M.F} (hw : (Set.range w.step).Finite) (r : ℝ) :
    filtration_data_field_galois_approximation.cross_rel (lifted_point hx w) (lifted_point hx' w) r ≤ filtration_data_field_galois_approximation.cross_rel x x' r := by
  have h_approx_cond_14 : ∀ A : B.T.L Unit, (shifted_valued_lattice.shift r A).1 = B.T.power_2 (-r) A.1 := fun A => by
    rw [B.T.h_power_shift, neg_neg]
    rfl
  have h'' := translate_preserves_property hx' (-r)
  have h0 := intersection_preserves_property hx h''
  have hb : shifted_valued_lattice.shift r (lifted_point hx' w).pt = (lifted_point h'' w).pt :=
    Subtype.ext (by rw [h_approx_cond_14, lifted_point_equivariant hx' (-r) h'' hw])
  have hca : (lifted_point h0 w).pt ≤ (lifted_point hx w).pt := lifted_point_monotone h0 hx inf_le_left hw
  have hcb : (lifted_point h0 w).pt ≤ (lifted_point h'' w).pt := lifted_point_monotone h0 h'' inf_le_right hw
  have boolean_component_weight : ∀ A : B.T.L Unit, valued_lattice.val A = B.T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.lub_value A.1 := fun A => rfl
  unfold filtration_data_field_galois_approximation.cross_rel
  rw [hb]
  refine (valued_lattice.rel_antitone_right_submodule_relation_properties _ hcb).trans (le_of_eq ?_)
  simp only [valued_lattice.rel]
  rw [inf_eq_right.2 hca]
  simp only [boolean_component_weight, Sublattice.coe_inf, lifted_point_time_shift, h_approx_cond_14]
  ring

private theorem lifted_point_nonexpanding {x x' : B.T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.X} (hx : is_unit_sub B.T x.pt.1) (hx' : is_unit_sub B.T x'.pt.1)
    {w : M.F} (hw : (Set.range w.step).Finite) : dist (lifted_point hx w) (lifted_point hx' w) ≤ dist x x' := by
  show filtration_data_field_galois_approximation.symmetric_distance_coupling_measure_entropy _ _ ≤ filtration_data_field_galois_approximation.symmetric_distance_coupling_measure_entropy _ _
  unfold filtration_data_field_galois_approximation.symmetric_distance_coupling_measure_entropy
  apply Real.sqrt_le_sqrt
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  exact MeasureTheory.setIntegral_mono_on
    ((filtration_data_field_galois_approximation.distance_integrable_on_positive_reals _ _).add (filtration_data_field_galois_approximation.distance_integrable_on_positive_reals _ _))
    ((filtration_data_field_galois_approximation.distance_integrable_on_positive_reals _ _).add (filtration_data_field_galois_approximation.distance_integrable_on_positive_reals _ _)) measurableSet_Ioi
    fun r _ => add_le_add (distance_nonexpansion hx hx' hw r) (distance_nonexpansion hx' hx hw r)

theorem dist_le_of_vanishing (h : is_unit_sub B.T n.pt.1) (h' : is_unit_sub B.T n'.pt.1) (hn : B.pair_equiv_fin_mul.lub_value n = 0)
    (hn' : B.pair_equiv_fin_mul.lub_value n' = 0) (z : M.F) : dist (upper_set B n z) (upper_set B n' z) ≤ dist n n' := by
  have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat : IsClosed {w : M.F | dist (lifted_point h w) (lifted_point h' w) ≤ dist n n'} :=
    isClosed_le (((application h).continuous.comp (B.make_from_power _ h).pair_equiv_fin_mul.continuous_map_x).dist
      ((application h').continuous.comp (B.make_from_power _ h').pair_equiv_fin_mul.continuous_map_x)) continuous_const
  have cubic_diophantine_bound_for_helper_fn := (nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat.closure_subset_iff (s := {w : M.F | (Set.range w.step).Finite})).2
    fun w hw => lifted_point_nonexpanding h h' hw
  rw [step_function_structure_entropy_decomposition_determinant.finite_step_dense.closure_eq] at cubic_diophantine_bound_for_helper_fn
  rw [tower_action_unfold h, tower_action_unfold h']
  exact cubic_diophantine_bound_for_helper_fn (Set.mem_univ z.is_rat_of)

end spectral_character_approximation.matroid_extension
