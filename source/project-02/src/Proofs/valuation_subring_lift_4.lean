import Proofs.valuation_filtration_transcendence

noncomputable section
namespace bounded_height_framework.filter_structure_shift_lift_convexity.valuation_filtration_transcendence
open valuation_derivation_degree.V Polynomial IntermediateField IsLocalRing Module

variable {K L : Type} [Field K] [Field L] [Algebra K L]

theorem polynomial_coefficients_in_valuation_ring_lift {W : ValuationSubring K} {q : K[X]} (hq : ∀ n, q.coeff n ∈ W) :
    ∃ P : W[X], P.map (algebraMap W K) = q :=
  (mem_lifts q).1 ((lifts_iff_coeff_lifts q).2 fun n => ⟨⟨_, hq n⟩, rfl⟩)

theorem approximation_subtraction_valuation_filtration_transcendence (f : L) {x y : L} {p q : K[X]} (hp : trace_represented_by_polynomial f x p) (hq : trace_represented_by_polynomial f y q) :
    trace_represented_by_polynomial f (x - y) (p - q) := by
  rw [trace_represented_by_polynomial, map_sub, AddSubgroupClass.coe_sub, hp, hq, map_sub]

def mul_linear_map_over_valuation_subring (W : ValuationSubring K) (f : L) : L →ₗ[W] L where
  toFun x := f * x
  map_add' := mul_add f
  map_smul' c x := by change f * ((c : K) • x) = (c : K) • (f * x); rw [mul_smul_comm]

theorem mul_linear_map_apply (W : ValuationSubring K) (f x : L) : mul_linear_map_over_valuation_subring W f x = f * x := rfl

theorem valuation_subring_smul_compat {W : ValuationSubring K} {a : K} (ha : a ∈ W) (x : L) : (⟨a, ha⟩ : W) • x = a • x := rfl

theorem span_member_is_in_span (W : ValuationSubring K) {r : ℕ} (e : Fin r → L) (j : Fin r) : span_over_subring W.toSubring e (e j) := by
  classical
  exact ⟨Pi.single j 1, fun i => by by_cases hij : i = j <;> simp [hij], by simp [Pi.single_apply]⟩

theorem span_is_finitely_generated {W : ValuationSubring K} {r : ℕ} {e : Fin r → L} {S : Submodule W L}
    (he : ∀ x, span_over_subring W.toSubring e x ↔ x ∈ S) : S.FG := by
  have h_deformation : S = Submodule.span W (Set.range e) := by
    refine le_antisymm (fun x hx => ?_)
      (Submodule.span_le.2 (Set.range_subset_iff.2 fun j => (he _).1 (span_member_is_in_span W e j)))
    obtain ⟨a, ha, hx⟩ := (he x).2 hx
    rw [hx]
    refine Submodule.sum_mem _ fun j _ => ?_
    rw [← valuation_subring_smul_compat (W := W) (ha j)]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  rw [h_deformation]
  exact Submodule.fg_span (Set.finite_range e)

theorem element_in_maximal_ideal_smul_submodule {W : ValuationSubring K} {f : L} {r : ℕ} {e : Fin r → L} {S : Submodule W L}
    (he : ∀ x, span_over_subring W.toSubring e x ↔ x ∈ S) (hS : ∀ x ∈ S, ∀ V ∈ relevant_valuations_set W f, x ∈ V.V)
    (hli : LinearIndependent (ResidueField W) (fun i (V : relevant_valuations_set W f) => V.1.subgroup_map (e i)))
    {w : L} (hw : w ∈ S) (h0 : ∀ V ∈ relevant_valuations_set W f, V.subgroup_map w = 0) : w ∈ maximalIdeal W • S := by
  have bilinear_form_action_on_e_j : ∀ j, e j ∈ S := fun j => (he _).1 (span_member_is_in_span W e j)
  obtain ⟨a, ha, hwa⟩ := (he w).2 hw
  have ha' : ∀ j, a j ∈ W := ha
  have ha0 : ∀ j, residue W ⟨a j, ha' j⟩ = 0 := by
    refine Fintype.linearIndependent_iff.1 hli (fun j => residue W ⟨a j, ha' j⟩) ?_
    funext V
    rw [Finset.sum_apply, Pi.zero_apply, ← h0 V.1 V.2, hwa]
    have hmem : ∀ j ∈ Finset.univ, a j • e j ∈ V.1.V := fun j _ => by
      rw [Algebra.smul_def]; exact mul_mem ((V.1.above (a j)).2 (ha' j)) (hS _ (bilinear_form_action_on_e_j j) V.1 V.2)
    rw [(red_sum_integral V.1 _ _ hmem).2]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h_e_s_in_j := hS _ (bilinear_form_action_on_e_j j) V.1 V.2
    rw [Pi.smul_apply, Algebra.smul_def (a j), V.1.cast_zmod_mul ((V.1.above (a j)).2 (ha' j)) h_e_s_in_j]
    rw [show algebraMap K L (a j) = algebraMap K L ((⟨a j, ha' j⟩ : W) : K) from rfl, V.1.extend_valuation_algebra_map,
      ← Algebra.smul_def]
  rw [hwa]
  refine Submodule.sum_mem _ fun j _ => ?_
  rw [← valuation_subring_smul_compat (W := W) (ha' j)]
  exact Submodule.smul_mem_smul ((residue_eq_zero_iff _).1 (ha0 j)) (bilinear_form_action_on_e_j j)

theorem submodule_inclusion_via_valuation_approximation {W : ValuationSubring K} {f : L} {r : ℕ} {e : Fin r → L} {S N : Submodule W L}
    (he : ∀ x, span_over_subring W.toSubring e x ↔ x ∈ S) (hS : ∀ x ∈ S, ∀ V ∈ relevant_valuations_set W f, x ∈ V.V)
    (hli : LinearIndependent (ResidueField W) (fun i (V : relevant_valuations_set W f) => V.1.subgroup_map (e i)))
    (hN : ∀ x ∈ S, ∃ y ∈ N, x - y ∈ S ∧ ∀ V ∈ relevant_valuations_set W f, V.subgroup_map (x - y) = 0) : S ≤ N := by
  refine Submodule.le_of_le_smul_of_le_jacobson_bot (I := maximalIdeal W) (span_is_finitely_generated he)
    (jacobson_eq_maximalIdeal ⊥ bot_ne_top).ge fun x hx => ?_
  obtain ⟨y, hy, h1, h2⟩ := hN x hx
  have ex : x = y + (x - y) := by ring
  rw [ex]
  exact Submodule.add_mem_sup hy (element_in_maximal_ideal_smul_submodule he hS hli h1 h2)

theorem approximation_remainder_vanishes_mod_residue {W : ValuationSubring K} {f : L} {d : ℕ} (β : Fin d → L) {x y z : L} {P valuation_derivation_degree polynomial_growth_closure : Fin d → W[X]}
    (hP : ∀ a, trace_represented_by_polynomial f (x * β a) ((P a).map (algebraMap W K)))
    (hPa : ∀ a, trace_represented_by_polynomial f (y * β a) ((valuation_derivation_degree a).map (algebraMap W K)))
    (hPb : ∀ a, trace_represented_by_polynomial f (z * β a) ((polynomial_growth_closure a).map (algebraMap W K)))
    (h_frobenius_defect_eq : ∀ a, (P a).map (residue W) = (valuation_derivation_degree a).map (residue W) + X * (polynomial_growth_closure a).map (residue W)) :
    ∃ q : Fin d → W[X], (∀ a, trace_represented_by_polynomial f ((x - (y + f * z)) * β a) ((q a).map (algebraMap W K))) ∧
      ∀ a, (q a).map (residue W) = 0 := by
  refine ⟨fun a => P a - (valuation_derivation_degree a + X * polynomial_growth_closure a), fun a => ?_, fun a => ?_⟩
  · have e : (x - (y + f * z)) * β a = x * β a - (y * β a + f * (z * β a)) := by ring
    rw [e]
    simp only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_X]
    exact approximation_subtraction_valuation_filtration_transcendence f (hP a) (add_valuation_filtration_transcendence f (hPa a) (mul_by_f f (hPb a)))
  · simp only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_X]
    rw [h_frobenius_defect_eq a, sub_self]

theorem mem_T_iff_coeff_in_R {W : ValuationSubring K} {f : L} {d : ℕ} {β : Basis (Fin d) K⟮f⟯ L} {n : ℕ} {v} :
    v ∈ T W f β n ↔ ∃ x ∈ filtered_submodule_def_valuation_filtration_transcendence W f n, ∃ P : Fin d → W[X],
      (∀ a, trace_represented_by_polynomial f (x * β a) ((P a).map (algebraMap W K))) ∧ v = fun a => (P a).map (residue W) := Iff.rfl

theorem approx [IsAlgClosed K] [transcendence_cone_data K L] {W : ValuationSubring K} {f : L} {d : ℕ} (β : Basis (Fin d) K⟮f⟯ L)
    (pair_zero_eq_encode_decode_state : f ≠ 0) (hfc : ∀ V ∈ relevant_valuations_set W f, f ∈ V.V) {n : ℕ}
    (hz : ∀ w, (∀ V ∈ relevant_valuations_set W f, w ∈ V.V) → ∀ q : Fin d → W[X],
      (∀ a, trace_represented_by_polynomial f (w * β a) ((q a).map (algebraMap W K))) → (∀ a, (q a).map (residue W) = 0) →
        ∀ V ∈ relevant_valuations_set W f, V.subgroup_map w = 0)
    (hT : ∀ v ∈ T W f β (n + 1), ∃ a ∈ T W f β n, ∃ b ∈ T W f β n, v = a + (X : (ResidueField W)[X]) • b)
    {x : L} (hx : x ∈ filtered_submodule_def_valuation_filtration_transcendence W f (n + 1)) (hl : ∀ a, ∃ P : W[X], trace_represented_by_polynomial f (x * β a) (P.map (algebraMap W K))) :
    ∃ y ∈ filtered_submodule_def_valuation_filtration_transcendence W f n ⊔ (filtered_submodule_def_valuation_filtration_transcendence W f n).map (mul_linear_map_over_valuation_subring W f), x - y ∈ filtered_submodule_def_valuation_filtration_transcendence W f (n + 1) ∧ ∀ V ∈ relevant_valuations_set W f, V.subgroup_map (x - y) = 0 := by
  choose P hP using hl
  obtain ⟨u, hu, v, frame_derivative_formula, h_frobenius_defect_eq⟩ := hT _ (mem_T_iff_coeff_in_R.2 ⟨x, hx, P, hP, rfl⟩)
  obtain ⟨y, hy, valuation_derivation_degree, hPa, exists_derivative_operator⟩ := mem_T_iff_coeff_in_R.1 hu
  obtain ⟨z, hz', polynomial_growth_closure, hPb, ev⟩ := mem_T_iff_coeff_in_R.1 frame_derivative_formula
  have residue_map_decomp : ∀ a, (P a).map (residue W) = (valuation_derivation_degree a).map (residue W) + X * (polynomial_growth_closure a).map (residue W) := fun a => by
    have := congrFun h_frobenius_defect_eq a
    rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, exists_derivative_operator, ev] at this
    exact this
  obtain ⟨q, hq, zero_character_bounded_denominator⟩ := approximation_remainder_vanishes_mod_residue β hP hPa hPb residue_map_decomp
  have hw : x - (y + f * z) ∈ filtered_submodule_def_valuation_filtration_transcendence W f (n + 1) :=
    sub_mem hx (add_mem (filtration_monotone_valuation_filtration_transcendence W f pair_zero_eq_encode_decode_state hy) (mul_f_shifts_filtration W f pair_zero_eq_encode_decode_state hfc hz'))
  refine ⟨y + f * z, Submodule.add_mem_sup hy ?_, hw, hz _ ((filtered_submodule_mem_iff_valuation_filtration_transcendence W f).1 hw).2 q hq zero_character_bounded_denominator⟩
  exact Submodule.mem_map.2 ⟨z, hz', mul_linear_map_apply W f z⟩

theorem span_range_f_mul_closed {A : Subring L} (G : Submodule A L) {c x : L} (hc : c ∈ A) (hx : x ∈ G) : c * x ∈ G :=
  G.smul_mem ⟨c, hc⟩ hx

theorem submodule_inductive_containment {W : ValuationSubring K} {f : L} (S : ℕ → Submodule W L) (mono : ∀ n, S n ≤ S (n + 1)) {n₀ : ℕ}
    (step : ∀ n, n₀ ≤ n → S (n + 1) ≤ S n ⊔ (S n).map (mul_linear_map_over_valuation_subring W f)) {r : ℕ} {e : Fin r → L}
    (he : ∀ x ∈ S n₀, span_over_subring W.toSubring e x) (G : Submodule (gen W.toSubring {f}) L) (hG : ∀ j, e j ∈ G) :
    ∀ m, ∀ x ∈ S m, x ∈ G := by
  have hmono : ∀ {m n : ℕ}, m ≤ n → S m ≤ S n := fun hmn => monotone_nat_of_le_succ mono hmn
  have base : ∀ x ∈ S n₀, x ∈ G := fun x hx => by
    obtain ⟨a, ha, hx⟩ := he x hx
    rw [hx]
    refine Submodule.sum_mem _ fun j _ => ?_
    rw [Algebra.smul_def]
    exact span_range_f_mul_closed G (algebra_map_mem_gen (ha j)) (hG j)
  intro m
  induction m with
  | zero => exact fun x hx => base x (hmono (Nat.zero_le _) hx)
  | succ m ih =>
    intro x hx
    by_cases hm : m + 1 ≤ n₀
    · exact base x (hmono hm hx)
    · obtain ⟨y, hy, z, hz, e1⟩ := Submodule.mem_sup.1 (step m (by omega) hx)
      obtain ⟨z', hz', e2⟩ := Submodule.mem_map.1 hz
      rw [← e1, ← e2, mul_linear_map_apply]
      exact G.add_mem (ih y hy) (span_range_f_mul_closed G (mem_gen_of_mem_set (Set.mem_singleton f)) (ih z' hz'))

end bounded_height_framework.filter_structure_shift_lift_convexity.valuation_filtration_transcendence
