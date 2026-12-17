module
public import Proofs.sublattice_pairing_rel

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ENNReal
noncomputable section
namespace entropy_decomposition_determinant.drop_distance_truncation
open matroid_structure_entropy_decomposition_determinant_4 matroid_structure_entropy_decomposition_determinant_4.Sub ring_like_structure_on_relation
variable {T : ring_like_structure_on_relation} {n : T.tomatroid_structure_entropy_decomposition_determinant_4.Sub Unit}

theorem antitone_vanishing_integrable {f : ℝ → ℝ} (hf : Antitone f) {a : ℝ} (h : ∀ r, a ≤ r → f r = 0) :
    IntegrableOn f (Ioi 0) := by
  have cover : Ioi (0 : ℝ) ⊆ Icc 0 (max a 0) ∪ Ioi (max a 0) := fun r hr => by
    rcases le_or_gt r (max a 0) with h' | h'
    exacts [.inl ⟨le_of_lt hr, h'⟩, .inr h']
  refine (IntegrableOn.union ((hf.antitoneOn _).integrableOn_isCompact isCompact_Icc) ?_).mono_set cover
  exact integrableOn_zero.congr_fun (fun r hr => (h r ((le_max_left _ _).trans (le_of_lt hr))).symm)
    measurableSet_Ioi

def drop (A B : T.tomatroid_structure_entropy_decomposition_determinant_4.Sub Unit) (r : ℝ) : ℝ := (T.rel A (T.nat_poly_bound_growth_bound_predicates (-r) B)).toReal

theorem drop_nonneg_drop_distance_truncation (A B : T.tomatroid_structure_entropy_decomposition_determinant_4.Sub Unit) (r : ℝ) : 0 ≤ drop A B r := ENNReal.toReal_nonneg

theorem rel_shift_eq_drop (A B : T.L Unit) (r : ℝ) : valued_lattice.rel A (shifted_valued_lattice.shift r B) = drop A.1 B.1 r := by
  rw [drop, T.h_power_shift, neg_neg, admissible_lattice_structure_entropy_decomposition_determinant_3.rel_eq_ofReal_rel, ENNReal.toReal_ofReal (valued_lattice.rel_nonneg_modular_lattice_metric_3 _ _)]
  rfl

theorem eq_drop (x x' : T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.X) (r : ℝ) : chain_of_boxes.cross_rel x x' r = drop x.pt.1 x'.pt.1 r :=
  rel_shift_eq_drop x.pt x'.pt r

theorem base_proj_is_o : (shifted_valued_lattice.base : T.L Unit).1 = T.o := ring_like_structure_on_relation.sub_pow_unit_eq_id T.o

variable {A A' B B' : T.tomatroid_structure_entropy_decomposition_determinant_4.Sub Unit}

theorem drop_zero_eq_rel (hB : B ∈ T.L Unit) : drop A B 0 = (T.rel A B).toReal := by
  rw [drop, neg_zero, shift_zero_eq_id_shift_lift_convexity (T.pointwise_bound _ hB)]

theorem drop_antitone_drop_distance_truncation_3 (hA : A ∈ T.L Unit) (hB : B ∈ T.L Unit) : Antitone (drop A B) := fun r r' h => by
  have le : T.nat_poly_bound_growth_bound_predicates (-r) B ≤ T.nat_poly_bound_growth_bound_predicates (-r') B := antitone_in_time (neg_le_neg h) (T.pointwise_bound _ hB)
  refine ENNReal.toReal_mono (admissible_lattice_structure_entropy_decomposition_determinant_3.rel_C_L_finite (N := T.toadmissible_lattice_structure_entropy_decomposition_determinant_3) ⟨A, hA⟩ ⟨_, eval_of_le_member_in_le (-r) hB⟩) ?_
  simpa only [T.rel_zero_of_le le, add_zero] using T.rel_triangle_ineq A (T.nat_poly_bound_growth_bound_predicates (-r) B) (T.nat_poly_bound_growth_bound_predicates (-r') B)

theorem drop_zero_when_sum_exceeds (hB : B ∈ T.L Unit) {a b r : ℝ} (h : A ≤ T.nat_poly_bound_growth_bound_predicates (-a) T.o) (h' : T.nat_poly_bound_growth_bound_predicates b T.o ≤ B)
    (hr : a + b ≤ r) : drop A B r = 0 := by
  have hC := T.pointwise_bound _ zero_mem_L
  have e : T.nat_poly_bound_growth_bound_predicates (-r + b) T.o = T.nat_poly_bound_growth_bound_predicates (-r) (T.nat_poly_bound_growth_bound_predicates b T.o) := add_apply_2 _ _ hC
  have le : A ≤ T.nat_poly_bound_growth_bound_predicates (-r) B := h.trans <| (antitone_in_time (by linarith) hC).trans <| e.trans_le <|
    (strict_mono_iff _ (T.power_in_span _ _ hC) (T.pointwise_bound _ hB)).2 h'
  rw [drop, T.rel_zero_of_le le, ENNReal.toReal_zero]

def pointwise_algebraic_independence_and_height_bound (hn : n ∈ T.L Unit) {φ : ℝ} (h : T.nat_poly_bound_growth_bound_predicates φ T.o ≤ n) (h' : n ≤ T.nat_poly_bound_growth_bound_predicates (-φ) T.o) : T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.X where
  pt := ⟨n, hn⟩
  chain s hs := by
    have := T.h_power_shift (-s) (⟨n, hn⟩ : T.L Unit)
    rw [neg_neg] at this
    exact ((shift_zero_eq_id_shift_lift_convexity (T.pointwise_bound _ hn)).ge.trans (antitone_in_time (neg_nonpos.2 hs) (T.pointwise_bound _ hn))).trans this.le
  vanishing_eventually := by
    simp only [rel_shift_eq_drop, base_proj_is_o]
    exact antitone_vanishing_integrable (drop_antitone_drop_distance_truncation_3 hn zero_mem_L) (a := φ + 0) fun r =>
      drop_zero_when_sum_exceeds zero_mem_L h' (shift_zero_eq_id_shift_lift_convexity (T.pointwise_bound _ zero_mem_L)).le
  h_nonzero_vanishing := by
    simp only [rel_shift_eq_drop, base_proj_is_o]
    refine antitone_vanishing_integrable (drop_antitone_drop_distance_truncation_3 zero_mem_L hn) (a := 0 + φ) fun r => drop_zero_when_sum_exceeds hn ?_ h
    rw [neg_zero, shift_zero_eq_id_shift_lift_convexity (T.pointwise_bound _ zero_mem_L)]

theorem relation_bounded_by_distance (x x' : T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.X) : (T.rel x.pt.1 x'.pt.1).toReal ≤ dist x x' := by
  have h := chain_of_boxes.map_contracting x x'
  have rk : shifted_valued_lattice.rank (T.L Unit) = 1 := by
    show ((Fintype.card Unit : ℕ) : ℝ) = 1
    simp
  rw [rk, Real.sqrt_one, one_mul, valued_lattice.dist_eq_rel_add] at h
  rw [admissible_lattice_structure_entropy_decomposition_determinant_3.rel_eq_ofReal_rel, ENNReal.toReal_ofReal (valued_lattice.rel_nonneg_modular_lattice_metric_3 _ _)]
  linarith [valued_lattice.rel_nonneg_modular_lattice_metric_3 x'.pt x.pt]

theorem dist_low_eq_up (x x' : T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.X) :
    dist x x' = √(2 * ∫ r in Ioi (0 : ℝ), (drop x.pt.1 x'.pt.1 r + drop x'.pt.1 x.pt.1 r)) := by
  simp only [chain_of_boxes.dist_eq_integral_sqrt, eq_drop]

theorem dist_xi_zeta_bound (x x' : T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.X) {φ : ℝ} (h₁ : T.nat_poly_bound_growth_bound_predicates φ T.o ≤ x.pt.1) (h₂ : x.pt.1 ≤ T.nat_poly_bound_growth_bound_predicates (-φ) T.o)
    (h₁' : T.nat_poly_bound_growth_bound_predicates φ T.o ≤ x'.pt.1) (h₂' : x'.pt.1 ≤ T.nat_poly_bound_growth_bound_predicates (-φ) T.o) :
    dist x x' ^ 2 ≤ 4 * φ * ((T.rel x.pt.1 x'.pt.1).toReal + (T.rel x'.pt.1 x.pt.1).toReal) := by
  have hφ : 0 ≤ φ := shift_le_neg_shift_implies_nonneg (h₁.trans h₂)
  have hx := x.pt.2
  have hx' := x'.pt.2
  set g := fun r => drop x.pt.1 x'.pt.1 r + drop x'.pt.1 x.pt.1 r
  have anti : Antitone g := (drop_antitone_drop_distance_truncation_3 hx hx').add (drop_antitone_drop_distance_truncation_3 hx' hx)
  have zero : ∀ r, φ + φ ≤ r → g r = 0 := fun r hr => by
    simp only [g, drop_zero_when_sum_exceeds hx' h₂ h₁' hr, drop_zero_when_sum_exceeds hx h₂' h₁ hr, add_zero]
  have int := antitone_vanishing_integrable anti zero
  have split : ∫ r in Ioi (0:ℝ), g r = ∫ r in (0:ℝ)..φ + φ, g r := by
    rw [intervalIntegral.integral_of_le (by linarith), ← Ioc_union_Ioi_eq_Ioi (by linarith : (0:ℝ) ≤ φ + φ),
      setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi (int.mono_set Ioc_subset_Ioi_self)
        (int.mono_set (Ioi_subset_Ioi (by linarith))),
      show ∫ r in Ioi (φ + φ), g r = 0 from setIntegral_eq_zero_of_forall_eq_zero fun r hr => zero r (le_of_lt hr),
      add_zero]
  have bound : ∫ r in (0:ℝ)..φ + φ, g r ≤ ∫ _ in (0:ℝ)..φ + φ, g 0 :=
    intervalIntegral.integral_mono_on (by linarith) anti.intervalIntegrable intervalIntegrable_const
      fun r hr => anti hr.1
  have g_at_base : g 0 = (T.rel x.pt.1 x'.pt.1).toReal + (T.rel x'.pt.1 x.pt.1).toReal := by
    simp only [g, drop_zero_eq_rel hx', drop_zero_eq_rel hx]
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, g_at_base] at bound
  have pos : 0 ≤ ∫ r in Ioi (0:ℝ), g r :=
    setIntegral_nonneg measurableSet_Ioi fun r _ => add_nonneg (drop_nonneg_drop_distance_truncation _ _ _) (drop_nonneg_drop_distance_truncation _ _ _)
  rw [dist_low_eq_up, Real.sq_sqrt (mul_nonneg zero_le_two pos), split]
  nlinarith [bound]

def trunc (x : T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.X) (φ : ℕ) : T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.X :=
  pointwise_algebraic_independence_and_height_bound (n := x.pt.1 ⊓ T.nat_poly_bound_growth_bound_predicates (-(φ : ℝ)) T.o ⊔ T.nat_poly_bound_growth_bound_predicates φ T.o) (φ := φ)
    ((T.L Unit).sup_mem ((T.L Unit).inf_mem x.pt.2 (eval_of_le_member_in_le _ zero_mem_L)) (eval_of_le_member_in_le _ zero_mem_L)) le_sup_right
    (sup_le inf_le_right (antitone_in_time (neg_le_self φ.cast_nonneg) (T.pointwise_bound _ zero_mem_L)))

theorem trunc_first_component (x : T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.X) (φ : ℕ) :
    (trunc x φ).pt.1 = x.pt.1 ⊓ T.nat_poly_bound_growth_bound_predicates (-(φ : ℝ)) T.o ⊔ T.nat_poly_bound_growth_bound_predicates φ T.o := rfl

theorem trunc_rel_tendsto_zero (x : T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.X) :
    Tendsto (fun φ => T.rel (trunc x φ).pt.1 x.pt.1 + T.rel x.pt.1 (trunc x φ).pt.1) atTop (𝓝 0) := by
  have tails := (T.tails x.pt.1 x.pt.2).comp tendsto_natCast_atTop_atTop
  simp only [ring_like_structure_on_relation.sub_pow_unit_eq_id] at tails
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds tails (fun _ => bot_le) fun φ => ?_
  simp only [Function.comp_apply, trunc_first_component]
  rw [add_comm]
  generalize T.nat_poly_bound_growth_bound_predicates (-(φ : ℝ)) T.o = P
  generalize T.nat_poly_bound_growth_bound_predicates (φ : ℝ) T.o = Q
  generalize x.pt.1 = X
  refine add_le_add ((T.rel_triangle_ineq X (X ⊓ P) _).trans ?_) ((T.rel_triangle_ineq _ (Q ⊔ X) X).trans ?_)
  · rw [T.rel_zero_of_le le_sup_left, add_zero]
    simpa only [inf_idem, inf_comm P] using T.rel_meet_contract X P X
  · rw [T.rel_zero_of_le (sup_le (inf_le_left.trans le_sup_right) le_sup_left), zero_add]
    simpa only [sup_idem] using T.rel_join_contract Q X X

theorem drop_trunc_subadditivity (x : T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.X) (φ : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    drop (trunc x φ).pt.1 x.pt.1 r + drop x.pt.1 (trunc x φ).pt.1 r ≤ drop T.o x.pt.1 r + drop x.pt.1 T.o r := by
  have hC := T.pointwise_bound _ zero_mem_L
  let O : T.L Unit := ⟨T.o, zero_mem_L⟩
  let P : T.L Unit := ⟨_, eval_of_le_member_in_le (-(φ : ℝ)) zero_mem_L⟩
  let Q : T.L Unit := ⟨_, eval_of_le_member_in_le (φ : ℝ) zero_mem_L⟩
  have h_mem_erase_2 : Q ≤ O := T.infl_bound_via _ φ.cast_nonneg _ hC
  have h_o_le_p : O ≤ P := (shift_zero_eq_id_shift_lift_convexity hC).ge.trans (antitone_in_time (neg_nonpos.2 φ.cast_nonneg) hC)
  have hx : x.pt ≤ shifted_valued_lattice.shift r x.pt := x.chain r hr
  have e₁ : drop (trunc x φ).pt.1 x.pt.1 r = valued_lattice.rel (x.pt ⊓ P ⊔ Q) (shifted_valued_lattice.shift r x.pt) :=
    (rel_shift_eq_drop _ _ r).symm
  have e₂ : drop x.pt.1 (trunc x φ).pt.1 r = valued_lattice.rel x.pt (shifted_valued_lattice.shift r (x.pt ⊓ P ⊔ Q)) :=
    (rel_shift_eq_drop _ _ r).symm
  have e₃ : drop T.o x.pt.1 r = valued_lattice.rel O (shifted_valued_lattice.shift r x.pt) := (rel_shift_eq_drop O x.pt r).symm
  have e₄ : drop x.pt.1 T.o r = valued_lattice.rel x.pt (shifted_valued_lattice.shift r O) := (rel_shift_eq_drop x.pt O r).symm
  rw [e₁, e₂, e₃, e₄]
  refine add_le_add ?_ ?_
  · refine (valued_lattice.rel_join_left_subadditive_modular_lattice_metric_3 _ _ _).trans ?_
    rw [valued_lattice.rel_zero_of_le (inf_le_left.trans hx), zero_add]
    exact valued_lattice.rel_mono_left_modular_lattice_metric_3 h_mem_erase_2 _
  · have le : x.pt ⊓ shifted_valued_lattice.shift r O ≤ shifted_valued_lattice.shift r (x.pt ⊓ P ⊔ Q) := by
      rw [OrderIso.map_sup, OrderIso.map_inf]
      exact le_sup_of_le_left (inf_le_inf hx ((shifted_valued_lattice.shift r).monotone h_o_le_p))
    refine (valued_lattice.rel_antitone_right_submodule_relation_properties _ le).trans_eq ?_
    rw [valued_lattice.rel, valued_lattice.rel, ← inf_assoc, inf_idem]

theorem trunc_tendsto_self (x : T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.X) : Tendsto (trunc x) atTop (𝓝 x) := by
  have hx := x.pt.2
  have hG : IntegrableOn (fun r => drop T.o x.pt.1 r + drop x.pt.1 T.o r) (Ioi 0) :=
    ((chain_of_boxes.integrable_on chain_of_boxes.o x).add (chain_of_boxes.integrable_on x chain_of_boxes.o)).congr_fun
      (fun r _ => by simp only [Pi.add_apply, eq_drop, chain_of_boxes.zero_pt_eq_base, base_proj_is_o]) measurableSet_Ioi
  have lim : Tendsto (fun φ : ℕ => ∫ r in Ioi (0:ℝ),
      (drop (trunc x φ).pt.1 x.pt.1 r + drop x.pt.1 (trunc x φ).pt.1 r)) atTop (𝓝 (∫ _ in Ioi (0:ℝ), (0:ℝ))) := by
    refine tendsto_integral_of_dominated_convergence _ (fun φ => ((drop_antitone_drop_distance_truncation_3 (trunc x φ).pt.2 hx).add
      (drop_antitone_drop_distance_truncation_3 hx (trunc x φ).pt.2)).measurable.aestronglyMeasurable) hG (fun φ => ?_) ?_
    · refine (ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun r hr => ?_)
      rw [Real.norm_of_nonneg (add_nonneg (drop_nonneg_drop_distance_truncation _ _ _) (drop_nonneg_drop_distance_truncation _ _ _))]
      exact drop_trunc_subadditivity x φ (le_of_lt hr)
    · refine (ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun r hr => ?_)
      have up := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (trunc_rel_tendsto_zero x)
      rw [ENNReal.toReal_zero] at up
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds up
        (fun φ => add_nonneg (drop_nonneg_drop_distance_truncation _ _ _) (drop_nonneg_drop_distance_truncation _ _ _)) fun φ => ?_
      have ht := (trunc x φ).pt.2
      refine (add_le_add (drop_antitone_drop_distance_truncation_3 ht hx (le_of_lt hr)) (drop_antitone_drop_distance_truncation_3 hx ht (le_of_lt hr))).trans_eq ?_
      rw [drop_zero_eq_rel hx, drop_zero_eq_rel ht, Function.comp_apply, ENNReal.toReal_add
        (admissible_lattice_structure_entropy_decomposition_determinant_3.rel_C_L_finite (N := T.toadmissible_lattice_structure_entropy_decomposition_determinant_3) _ _) (admissible_lattice_structure_entropy_decomposition_determinant_3.rel_C_L_finite (N := T.toadmissible_lattice_structure_entropy_decomposition_determinant_3) _ _)]
  rw [integral_zero] at lim
  rw [tendsto_iff_dist_tendsto_zero]
  have := (lim.const_mul 2).sqrt
  rw [mul_zero, Real.sqrt_zero] at this
  exact this.congr fun φ => (dist_low_eq_up _ _).symm

end entropy_decomposition_determinant.drop_distance_truncation
