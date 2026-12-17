import Proofs.orbit_height_bound
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace reduction_valuation_roth
open MvPolynomial IntermediateField Filter E291425 ENNReal
noncomputable section

namespace ultrafilter_limit_structure_reduction_valuation_roth
variable (σ : ultrafilter_limit_structure_reduction_valuation_roth) {ι : Type} [Fintype ι]
def unit_valuation_family : Type := {q : σ.I → proper_valuation_subring // ∀ N : ℕ, 0 < N → ∀ᶠ i in σ.U, (q i).v N = 1}
def valuation_subring_from_family (q : σ.unit_valuation_family) : ValuationSubring σ.Q := (σ.exists_valuation_subring_from_family q.1).choose
theorem valuation_subring_over_base_ultraproduct_valuation_measure (q : σ.unit_valuation_family) : Over dual_algebraic_closure_Q (σ.valuation_subring_from_family q) := (σ.exists_valuation_subring_from_family q.1).choose_spec.1
theorem valuation_order_characterization_ultraproduct_valuation_measure (q : σ.unit_valuation_family) (x y : σ.Q) : (σ.valuation_subring_from_family q).valuation x ≤ (σ.valuation_subring_from_family q).valuation y ↔
    ∀ᶠ i in σ.U, (q.1 i).v (σ.rep x i) ≤ (q.1 i).v (σ.rep y i) := ((σ.exists_valuation_subring_from_family q.1).choose_spec.2 x y).trans ⟨fun ⟨N, hN, h⟩ =>
    (h.and (q.2 N hN)).mono fun i h => by simpa [h.2] using h.1, fun h => ⟨1, one_pos, by simpa using h⟩⟩
theorem valuation_trichotomy_and_membership (q : σ.unit_valuation_family) (x : σ.Q) : ((σ.valuation_subring_from_family q).valuation x = 1 ↔ ∀ᶠ i in σ.U, (q.1 i).v (σ.rep x i) = 1) ∧
    ((σ.valuation_subring_from_family q).valuation x < 1 ↔ ∀ᶠ i in σ.U, (q.1 i).v (σ.rep x i) < 1) ∧
    (x ∈ σ.valuation_subring_from_family q ↔ ∀ᶠ i in σ.U, σ.rep x i ∈ (q.1 i).1) := by
  have h1 : (σ.valuation_subring_from_family q).valuation x ≤ 1 ↔ ∀ᶠ i in σ.U, (q.1 i).v (σ.rep x i) ≤ 1 := by
    rw [← map_one (σ.valuation_subring_from_family q).valuation, valuation_order_characterization_ultraproduct_valuation_measure]
    exact eventually_congr (σ.rep_one_eventually.mono fun i h => by rw [h, map_one])
  have h2 : 1 ≤ (σ.valuation_subring_from_family q).valuation x ↔ ∀ᶠ i in σ.U, 1 ≤ (q.1 i).v (σ.rep x i) := by
    rw [← map_one (σ.valuation_subring_from_family q).valuation, valuation_order_characterization_ultraproduct_valuation_measure]
    exact eventually_congr (σ.rep_one_eventually.mono fun i h => by rw [h, map_one])
  refine ⟨by simp only [le_antisymm_iff, eventually_and, h1, h2], by simp only [← not_le, h2, Ultrafilter.eventually_not], ?_⟩
  simpa only [ValuationSubring.valuation_le_one_iff] using h1
theorem infinite_sum_valuation_realization (q : σ.unit_valuation_family) (a : ι → σ.Q) : ∃ x, value_group_of_family (σ.valuation_subring_from_family q) a = (σ.valuation_subring_from_family q).valuation x ∧
    ∀ᶠ i in σ.U, value_group_of_family (q.1 i).1 (fun j => σ.rep (a j) i) = (q.1 i).v (σ.rep x i) := by
  rcases isEmpty_or_nonempty ι with _ | _
  · exact ⟨0, by simp [value_group_of_family]; rfl, σ.rep_zero_eventually.mono fun i h => by simp [value_group_of_family, h]; rfl⟩
  obtain ⟨j, hj⟩ := Finite.exists_max fun j => (σ.valuation_subring_from_family q).valuation (a j)
  exact ⟨a j, le_antisymm (Finset.sup_le fun j _ => hj j)
    (Finset.le_sup (f := fun j => (σ.valuation_subring_from_family q).valuation (a j)) (Finset.mem_univ j)),
    (eventually_all.2 fun j' => (σ.valuation_order_characterization_ultraproduct_valuation_measure q _ _).1 (hj j')).mono fun i h => le_antisymm (Finset.sup_le fun j _ => h j)
      (Finset.le_sup (f := fun j => (q.1 i).v (σ.rep (a j) i)) (Finset.mem_univ j))⟩
theorem valuation_ineq_iff_eventually {ι' : Type} [Fintype ι'] (q : σ.unit_valuation_family) (a : ι → σ.Q) (b : ι' → σ.Q) (x : σ.Q) :
    value_group_of_family (σ.valuation_subring_from_family q) a ≤ (σ.valuation_subring_from_family q).valuation x * value_group_of_family (σ.valuation_subring_from_family q) b ↔ ∀ᶠ i in σ.U,
      value_group_of_family (q.1 i).1 (fun j => σ.rep (a j) i) ≤ (q.1 i).v (σ.rep x i) * value_group_of_family (q.1 i).1 fun j => σ.rep (b j) i := by
  obtain ⟨a', h1, h2⟩ := σ.infinite_sum_valuation_realization q a
  obtain ⟨b', h3, h4⟩ := σ.infinite_sum_valuation_realization q b
  rw [h1, h3, ← map_mul, valuation_order_characterization_ultraproduct_valuation_measure]
  exact eventually_congr ((h2.and (h4.and (σ.pred_comp_real_scalar_mul x b'))).mono fun i h => by rw [h.1, h.2.1, h.2.2, map_mul])
def mk_element_from_family (q : σ.unit_valuation_family) : σ.Q := ((fun i => ((q.1 i).place_ratio_pair : dual_algebraic_closure_Q) : σ.I → dual_algebraic_closure_Q) : σ.Q)
theorem exists_intermediate_field_membership (q : σ.unit_valuation_family) : ∃ E : IntermediateField dual_algebraic_closure_Q σ.Q, ∀ a, a ∈ E ↔ ∀ᶠ i in σ.U, σ.rep a i ∈ (q.1 i).entropy_condition := ⟨{
    carrier := {a | ∀ᶠ i in σ.U, σ.rep a i ∈ (q.1 i).entropy_condition}
    mul_mem' := fun {a b} ha hb => ((σ.pred_comp_real_scalar_mul a b).and (Eventually.and ha hb)).mono fun i h => h.1 ▸ mul_mem h.2.1 h.2.2
    add_mem' := fun {a b} ha hb => ((σ.rep_ring_hom_properties a b 0 0).and (Eventually.and ha hb)).mono fun i h =>
      h.1.1 ▸ add_mem h.2.1 h.2.2
    algebraMap_mem' := fun c => (integral_closure_denominator_exists c).elim fun N hN => ((σ.rep_ring_hom_properties 0 0 c 0).and (q.2 N hN.1)).mono fun i h =>
      h.1.2.2.2.2.1.symm ▸ hN.2 _ h.2
    inv_mem' := fun a ha => ((σ.rep_ring_hom_properties a a 0 0).and ha).mono fun i h => h.1.2.2.1 ▸ inv_mem h.2 }, fun _ => Iff.rfl⟩
def intermediate_field_of_q (q : σ.unit_valuation_family) : IntermediateField dual_algebraic_closure_Q σ.Q := (σ.exists_intermediate_field_membership q).choose
theorem mem_intermediate_field_iff_ultraproduct_valuation_measure (q : σ.unit_valuation_family) (a) : a ∈ σ.intermediate_field_of_q q ↔ ∀ᶠ i in σ.U, σ.rep a i ∈ (q.1 i).entropy_condition := (σ.exists_intermediate_field_membership q).choose_spec a
def outer_measure (s : Set σ.unit_valuation_family) : ℝ≥0∞ :=
  ⨅ (T : σ.I → Set proper_valuation_subring) (_ : ∀ q ∈ s, ∀ᶠ i in σ.U, q.1 i ∈ T i), σ.ultrafilter_limsup fun i => continuous_val_x (T i)
theorem outer_measure_le_cover {s : Set σ.unit_valuation_family} (T : σ.I → Set proper_valuation_subring) (h : ∀ q ∈ s, ∀ᶠ i in σ.U, q.1 i ∈ T i) :
    σ.outer_measure s ≤ σ.ultrafilter_limsup fun i => continuous_val_x (T i) := iInf₂_le T h
theorem cover_le_outer_measure {s : Set σ.unit_valuation_family} (T : σ.I → Set proper_valuation_subring) (h : ∀ q : σ.unit_valuation_family, (∀ᶠ i in σ.U, q.1 i ∈ T i) → q ∈ s) :
    (σ.ultrafilter_limsup fun i => continuous_val_x (T i)) ≤ σ.outer_measure s := by
  refine le_iInf₂ fun T' hT' => ?_
  by_cases e : ∀ n : ℕ, ∀ᶠ i in σ.U, ∃ O : proper_valuation_subring, O ∈ T i ∧ O ∉ T' i ∧ ∀ N : ℕ, 0 < N → N ≤ n → O.v N = 1
  · obtain ⟨q, hq⟩ := σ.const_map_witt_vector_valuation_filtration_2 _ (fun n n' i O l h => ⟨h.1, h.2.1, fun N h0 hN => h.2.2 N h0 (hN.trans l)⟩) e
    obtain ⟨i, h1, h2⟩ := ((hq 0).and (hT' _ (h ⟨q, fun N hN => (hq N).mono fun i h => h.2.2 N hN le_rfl⟩
      ((hq 0).mono fun i h => h.1)))).exists
    exact (h1.2.1 h2).elim
  obtain ⟨n, hn⟩ := not_forall.1 e
  refine (σ.ultrafilter_limsup_mono (g := fun i => continuous_val_x (T' i) + continuous_val_x {O | O.v (n.factorial : dual_algebraic_closure_Q) ≠ 1})
    ((Ultrafilter.eventually_not.2 hn).mono fun i h => (measure_mono_reduction_valuation_roth fun O hO => ?_).trans (measure_union_subadditive _ _))).trans_eq ?_
  · refine or_iff_not_imp_left.2 fun h' e => h ⟨O, hO, h', fun N h0 hN => ?_⟩
    exact ((O.1.valuation_le_one_iff _).2 (natCast_mem _ N)).eq_or_lt.resolve_right fun l =>
      ((O.valuation_subring_prime_char.2 _).2 (((O.valuation_subring_prime_char.2 N).1 l).trans (Nat.dvd_factorial h0 hN))).ne e
  · rw [ultrafilter_limsup_add, σ.upper_density_const_zero (measure_nonunit_set_finite n.factorial_pos), add_zero]
theorem outer_measure_empty_ultraproduct_valuation_measure : σ.outer_measure ∅ = 0 := le_zero_iff.1 ((σ.outer_measure_le_cover (fun _ => ∅) fun _ h => h.elim).trans_eq
  (by rw [measure_empty_2]; exact σ.upper_density_const_zero ENNReal.zero_ne_top))
theorem outer_measure_monotone_ultraproduct_valuation_measure (s s' : Set σ.unit_valuation_family) (h : s ⊆ s') : σ.outer_measure s ≤ σ.outer_measure s' := le_iInf₂ fun T hT => σ.outer_measure_le_cover T fun q hq => hT q (h hq)
theorem outer_measure_subadditive_ultraproduct_valuation_measure (s s' : Set σ.unit_valuation_family) : σ.outer_measure (s ∪ s') ≤ σ.outer_measure s + σ.outer_measure s' := by
  conv_rhs => simp only [outer_measure, ENNReal.iInf_add, ENNReal.add_iInf]
  refine le_iInf₂ fun T' h' => le_iInf₂ fun T h => (σ.outer_measure_le_cover (fun i => T i ∪ T' i) fun q hq => hq.elim
    (fun e => (h q e).mono fun _ => .inl) fun e => (h' q e).mono fun _ => .inr).trans ?_
  rw [← ultrafilter_limsup_add]
  exact σ.ultrafilter_limsup_mono (.of_forall fun i => measure_union_subadditive _ _)
theorem outer_measure_complement_intermediate_field (a : σ.Q) : σ.outer_measure {q | a ∉ σ.intermediate_field_of_q q} = σ.abs_val a := by
  have e : ∀ q : σ.unit_valuation_family, a ∉ σ.intermediate_field_of_q q ↔ ∀ᶠ i in σ.U, q.1 i ∈ {O : proper_valuation_subring | σ.rep a i ∉ O.entropy_condition} := fun q =>
    (not_congr (σ.mem_intermediate_field_iff_ultraproduct_valuation_measure q a)).trans Ultrafilter.eventually_not.symm
  rw [abs_val, limit_of_eventually_constant]
  simp only [conductor_measure_ennreal_eq]
  exact le_antisymm (σ.outer_measure_le_cover _ fun q => (e q).1) (σ.cover_le_outer_measure _ fun q => (e q).2)
theorem rep_mk_element (q : σ.unit_valuation_family) : ∀ᶠ i in σ.U, σ.rep (σ.mk_element_from_family q) i = (q.1 i).place_ratio_pair := σ.rep_of_coe_eventually_eq _
theorem mk_element_valuation_properties (q : σ.unit_valuation_family) : σ.mk_element_from_family q ≠ 0 ∧ (σ.valuation_subring_from_family q).valuation (σ.mk_element_from_family q) < 1 ∧
    ∀ a ∈ σ.intermediate_field_of_q q, (σ.valuation_subring_from_family q).valuation a < 1 → (σ.valuation_subring_from_family q).valuation a ≤ (σ.valuation_subring_from_family q).valuation (σ.mk_element_from_family q) := by
  refine ⟨fun e => ?_, (σ.valuation_trichotomy_and_membership q _).2.1.2 ((σ.rep_mk_element q).mono fun i h => h ▸ ((q.1 i).valuation_subring_prime_char.2 _).2 dvd_rfl),
    fun a ha h => (σ.valuation_order_characterization_ultraproduct_valuation_measure q _ _).2 (((σ.rep_mk_element q).and (((σ.mem_intermediate_field_iff_ultraproduct_valuation_measure q a).1 ha).and ((σ.valuation_trichotomy_and_membership q _).2.1.1 h))).mono
      fun i h => h.1 ▸ (q.1 i).integral_closure_subfield_spec.1 _ h.2.1 h.2.2)⟩
  obtain ⟨i, h1, h2⟩ := ((σ.rep_mk_element q).and σ.rep_zero_eventually).exists
  exact Nat.cast_ne_zero.2 (q.1 i).valuation_subring_prime_char.1.ne_zero (by rw [← h1, e, h2])
theorem hensel_lift_membership_ultraproduct_valuation_measure (q : σ.unit_valuation_family) (χ : Polynomial σ.Q) (a) (hm : χ.Monic) (hc : ∀ i, χ.coeff i ∈ σ.intermediate_field_of_q q ∧ χ.coeff i ∈ σ.valuation_subring_from_family q)
    (h0 : χ.eval a = 0) (h1 : (σ.valuation_subring_from_family q).valuation (χ.derivative.eval a) = 1) : a ∈ σ.intermediate_field_of_q q := by
  obtain ⟨p, h2, h3⟩ := σ.rep_polynomial_degree_coeff χ
  have h4 := (eventually_all_finset χ.support).2 fun n _ =>
    ((σ.mem_intermediate_field_iff_ultraproduct_valuation_measure q _).1 (hc n).1).and ((σ.valuation_trichotomy_and_membership q _).2.2.1 (hc n).2)
  refine (σ.mem_intermediate_field_iff_ultraproduct_valuation_measure q a).2 ?_
  filter_upwards [h2, h3 a, h4, (σ.valuation_trichotomy_and_membership q _).1.1 h1, σ.rep_one_eventually, σ.rep_zero_eventually] with i h2 h3 h4 h5 e1 e0
  refine (q.1 i).integral_closure_subfield_spec.2 (p i) _ ?_ (fun n => ?_) (by rw [← h3.1, h0, e0]) (h3.2 ▸ h5)
  · rw [Polynomial.Monic, Polynomial.leadingCoeff, h2.1]
    rcases h2.2 χ.natDegree with h | h <;> rw [hm.coeff_natDegree] at h
    exacts [(one_ne_zero h.2).elim, h.2.trans e1]
  · rcases h2.2 n with h | h
    exacts [h.1 ▸ ⟨zero_mem _, zero_mem _⟩, h.2 ▸ h4 n h.1]
theorem bounded_degree_ultraproduct_valuation_measure.good_pair_M_positive {σ : ultrafilter_limit_structure_reduction_valuation_roth} {a : σ.Q} {D : ℕ} (h : σ.bounded_degree_ultraproduct_valuation_measure a D) : 1 ≤ D := h.exists.elim fun _ h =>
  (minpoly.natDegree_pos (Algebra.IsAlgebraic.isAlgebraic _).isIntegral).trans_le h
theorem filter_nat_induction (Φ : σ.I → ℕ → Prop) (h0 : ∀ᶠ i in σ.U, Φ i 0)
    (h : ∀ m : σ.I → ℕ, (∀ᶠ i in σ.U, Φ i (m i)) → ∀ᶠ i in σ.U, Φ i (m i + 1)) (n : σ.I → ℕ) :
    ∀ᶠ i in σ.U, Φ i (n i) := by
  by_contra e
  have : ∀ᶠ i in σ.U, ∃ m, Φ i m ∧ ¬ Φ i (m + 1) := (h0.and (Ultrafilter.eventually_not.2 e)).mono fun i h =>
    by_contra fun e => h.2 (Nat.rec h.1 (fun m hm => by_contra fun e' => e ⟨m, hm, e'⟩) (n i))
  obtain ⟨m, hm⟩ := this.choice
  exact ((h m (hm.mono fun _ h => h.1)).and hm).exists.elim fun _ h => h.2.2 h.1
theorem _root_.reduction_valuation_roth.Over.over_nonzero_valuation_eq_one {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {O : ValuationSubring Ω} (h : Over k O)
    {c : k} (hc : c ≠ 0) : O.valuation (algebraMap k Ω c) = 1 := by
  refine le_antisymm ((O.valuation_le_one_iff _).2 (h c)) ?_
  have := (O.valuation_le_one_iff _).2 (h c⁻¹)
  rwa [map_inv₀, map_inv₀, inv_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 ((map_ne_zero _).2 hc)))] at this
theorem _root_.reduction_valuation_roth.Over.over_prime_ideal_existence {k Ω τ : Type} [Field k] [Field Ω] [Algebra k Ω] {O : ValuationSubring Ω} (h : Over k O)
    {y : τ → Ω} (hy : ∀ i, y i ∈ O) : ∃ p : Ideal (MvPolynomial τ k), p.IsPrime ∧ ∀ P, O.valuation (aeval y P) ≤ 1 ∧
      (P ∈ p ↔ O.valuation (aeval y P) < 1) ∧ (P ∉ p ↔ O.valuation (aeval y P) = 1) := by
  have m : ∀ P : MvPolynomial τ k, aeval y P ∈ O := fun P => by
    induction P using MvPolynomial.induction_on with
    | C c => rw [aeval_C]; exact h c
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | mul_X p i hp => rw [map_mul, aeval_X]; exact mul_mem hp (hy i)
  refine ⟨(IsLocalRing.maximalIdeal O).comap ((aeval y : _ →ₐ[k] Ω).toRingHom.codRestrict O m), inferInstance, fun P => ?_⟩
  have l := (O.valuation_le_one_iff _).2 (m P)
  have e := O.valuation_lt_one_iff ⟨_, m P⟩
  exact ⟨l, e, (not_congr e).trans (not_lt.trans ⟨l.antisymm, fun e => e.ge⟩)⟩
theorem rep_iterate_eq (S : graded_system dual_algebraic_closure_Q) (x) (n : σ.I → ℕ) : ∀ᶠ i in σ.U, (fun j => σ.rep (σ.iterate_eval S x n j) i) = S.ack_le_add_iter^[n i] x :=
  (eventually_all.2 fun j => σ.rep_of_coe_eventually_eq fun i => S.ack_le_add_iter^[n i] x j).mono fun _ h => funext h
theorem valuation_of_iterate_eq_one (S : graded_system dual_algebraic_closure_Q) (x) (n : σ.I → ℕ) (q : σ.unit_valuation_family) (hx : S.strong_nondegeneracy x) : value_group_of_family (σ.valuation_subring_from_family q) (σ.iterate_eval S x n) = 1 := by
  have e : ∀ m, value_group_of_family (σ.valuation_subring_from_family q) (σ.iterate_eval S x m) = 1 ↔ ∀ᶠ i in σ.U, value_group_of_family (q.1 i).1 (S.ack_le_add_iter^[m i] x) = 1 := fun m => by
    obtain ⟨a, h1, h2⟩ := σ.infinite_sum_valuation_realization q (σ.iterate_eval S x m)
    rw [h1, (σ.valuation_trichotomy_and_membership q a).1]
    exact eventually_congr ((h2.and (σ.rep_iterate_eq S x m)).mono fun i h => by rw [← h.1, h.2])
  refine (e n).2 (σ.filter_nat_induction (fun i m => value_group_of_family (q.1 i).1 (S.ack_le_add_iter^[m] x) = 1) ((e fun _ => 0).1 ?_) (fun m h =>
    (e fun i => m i + 1).1 ?_) n)
  · obtain ⟨j, hj⟩ := Function.ne_iff.1 (S.nonzero_orbit_preserved hx 0)
    exact le_antisymm (Finset.sup_le fun j _ => ((σ.valuation_subring_from_family q).valuation_le_one_iff _).2 (σ.valuation_subring_over_base_ultraproduct_valuation_measure q (x j)))
      (((σ.valuation_subring_over_base_ultraproduct_valuation_measure q).over_nonzero_valuation_eq_one hj).ge.trans (Finset.le_sup (f := fun j => (σ.valuation_subring_from_family q).valuation (σ.iterate_eval S x (fun _ => 0) j))
        (Finset.mem_univ j)))
  · rw [← shift_commutation, (S.max_valuation_power_and_inl (σ.shift_preserves_membership_ultraproduct_valuation_measure S hx.1 m) _ (σ.valuation_subring_over_base_ultraproduct_valuation_measure q)).1, (e m).2 h, one_pow]
theorem exists_unit_valuation_in_divisor (S : graded_system dual_algebraic_closure_Q) (x) (n : σ.I → ℕ) (D) (q : σ.unit_valuation_family) (hx : S.strong_nondegeneracy x) (hD : S.is_good_prime D) (h : S.finite_preimage_x D) :
    ∃ P ∈ D, (σ.valuation_subring_from_family q).valuation (aeval (σ.iterate_eval S x n) P) = 1 := by
  have hS : S.chain_and_tails_property := fun p hp h => (Nat.cast_ne_zero.2 hp.ne_zero h).elim
  choose G hG using fun D : Ideal S.R => (IsNoetherian.noetherian D : D.FG)
  choose p hp hp' using fun m => (σ.valuation_subring_over_base_ultraproduct_valuation_measure q).over_prime_ideal_existence (y := σ.iterate_eval S x m) fun j => ((σ.valuation_subring_from_family q).valuation_le_one_iff _).1
    ((Finset.le_sup (f := fun j => (σ.valuation_subring_from_family q).valuation (σ.iterate_eval S x m j)) (Finset.mem_univ j)).trans_eq (σ.valuation_of_iterate_eq_one S x m q hx))
  have e : ∀ m, (∀ D ∈ {D | S.is_good_prime D ∧ S.finite_preimage_x D}, ¬ D ≤ p m) ↔ ∀ᶠ i in σ.U, ∀ D ∈ {D | S.is_good_prime D ∧ S.finite_preimage_x D},
      ∃ P ∈ (G D : Set S.R), (q.1 i).v (aeval (S.ack_le_add_iter^[m i] x) P) = 1 := fun m => by
    rw [eventually_all_finite (S.finite_valid_nondegenerate hS)]
    refine forall₂_congr fun D _ => ?_
    rw [Ultrafilter.eventually_exists_mem_iff (G D).finite_toSet]
    conv_lhs => rw [← hG D, Submodule.span_le, Set.not_subset]
    refine exists_congr fun P => and_congr_right' (((hp' m P).2.2.trans (σ.valuation_trichotomy_and_membership q _).1).trans (eventually_congr ?_))
    exact ((σ.rep_aeval _ P).and (σ.rep_iterate_eq S x m)).mono fun i h => by rw [h.1, h.2]
  have := (e n).2 (σ.filter_nat_induction (fun i m => ∀ D ∈ {D | S.is_good_prime D ∧ S.finite_preimage_x D}, ∃ P ∈ (G D : Set S.R),
    (q.1 i).v (aeval (S.ack_le_add_iter^[m] x) P) = 1) ((e fun _ => 0).1 fun D hD l => ?_) (fun m h =>
      (e fun i => m i + 1).1 fun D hD l => ?_) n) D ⟨hD, h⟩
  · obtain ⟨P, h1, h2⟩ := Set.not_subset.1 this
    exact ⟨P, h1, (hp' n P).2.2.1 h2⟩
  · obtain ⟨P, h1, h2⟩ := S.ideal_has_nonvanishing_element hx hD.1 hD.2
    refine (hp' _ P).2.2.2 ?_ (l h1)
    rw [← (σ.valuation_subring_over_base_ultraproduct_valuation_measure q).over_nonzero_valuation_eq_one h2]
    exact congrArg _ (comp_aeval_apply x (Algebra.ofId dual_algebraic_closure_Q σ.Q) P).symm
  · obtain ⟨D', h1, h2, h3⟩ := S.nondegenerate_below_prime hS (hp m) (fun P hP => (hp' m P).2.1.2 (by
      rw [RingHom.mem_ker.1 (σ.shift_preserves_membership_ultraproduct_valuation_measure S hx.1 m hP), map_zero]; exact zero_lt_one)) hD.1 hD.2 fun P hP =>
        Ideal.mem_comap.2 ((hp' m _).2.1.2 (by
          rw [aeval_bind₁]; exact (congrArg (fun y => (σ.valuation_subring_from_family q).valuation (aeval y P)) (σ.shift_commutation S x m)).trans_lt
            ((hp' _ P).2.1.1 (l hP))))
    exact (e m).2 h D' ⟨h1, h2⟩ h3

section
variable {ι' B κ : Type} [Fintype ι'] [Fintype B] [Fintype κ]
def bounded_approximation_def (j : B → σ.Q) (u : B → κ → σ.Q) (c : ℝ≥0∞) : Prop := ∃ f : σ.I → ℝ,
  (∀ᶠ i in σ.U, bounded_log_height_condition_reduction_valuation_roth (fun β => σ.rep (j β) i) (fun β k => σ.rep (u β k) i) (f i)) ∧ σ.limsup_ratio f ≤ c
theorem trivial_bounded_approximation : σ.bounded_approximation_def (fun _ : Unit => 1) (fun _ (_ : Unit) => 1) 0 := ⟨fun _ => 0, σ.rep_one_eventually.mono fun i h => by simpa only [h] using trivial_bounded_log_height,
  by simp [limsup_ratio]⟩
theorem approximation_limit_collapse {j : B → σ.Q} {u : B → κ → σ.Q} {c : ℝ≥0∞} (hc : c ≠ ⊤)
    (h : ∀ ε : ℝ, 0 < ε → σ.bounded_approximation_def j u (ENNReal.ofReal ε * c)) : σ.bounded_approximation_def j u 0 := by
  obtain ⟨f, hf⟩ := σ.const_map_witt_vector_valuation_filtration_2 (fun n i (x : ℝ) => bounded_log_height_condition_reduction_valuation_roth (fun β => σ.rep (j β) i) (fun β k => σ.rep (u β k) i) x ∧
    ∀ m ≤ n, (m + 1 : ℝ) * x ≤ 1 * σ.J i + 0) (fun n n' i x l h => ⟨h.1, fun m hm => h.2 m (hm.trans l)⟩) fun n => by
      have c0 := c.toReal_nonneg
      obtain ⟨f, h1, h2⟩ := h (1 / ((n + 1) * (c.toReal + 1))) (by positivity)
      have h3 : σ.limsup_ratio f < ENNReal.ofReal (1 / (n + 1)) := h2.trans_lt (by
        conv_lhs => rw [← ENNReal.ofReal_toReal hc, ← ENNReal.ofReal_mul (by positivity), ENNReal.toReal_ofReal c0]
        rw [ENNReal.ofReal_lt_ofReal_iff (by positivity), one_div_mul_eq_div, div_lt_div_iff₀ (by positivity) (by positivity)]
        nlinarith [n.cast_nonneg (α := ℝ)])
      filter_upwards [h1, σ.upper_density_bound_eventual h3, σ.analytic_vanishing_tendsto.eventually_ge_atTop 0] with i h1 h3 h4
      refine ⟨f i, h1, fun m hm => ?_⟩
      have : (m + 1 : ℝ) * (1 / (n + 1)) ≤ 1 := by
        rw [mul_one_div, div_le_one (by positivity)]; exact_mod_cast Nat.succ_le_succ hm
      nlinarith [mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ m + 1)]
  refine ⟨f, (hf 0).mono fun _ h => h.1, not_lt.1 fun l => ?_⟩
  obtain ⟨n, hn⟩ := ENNReal.exists_nat_mul_gt l.ne' ENNReal.one_ne_top
  have := σ.upper_density_comparison (by positivity) zero_le_one ((hf n).mono fun _ h => h.2 n le_rfl)
  rw [upper_density_J_eq_one, ENNReal.ofReal_one, one_mul] at this
  refine hn.not_ge (le_trans (mul_le_mul_left ?_ _) this)
  rw [← ENNReal.ofReal_natCast]; exact ENNReal.ofReal_le_ofReal (by linarith)
theorem main_inequality_mass {a : ι → σ.Q} (b : ι' → σ.Q) (ha : a ≠ 0) {j : B → σ.Q} {u : B → κ → σ.Q} {c : ℝ≥0∞}
    (hc : σ.bounded_approximation_def j u c) (r M n : ℕ) {g : σ.Q} (hg : g ≠ 0) (s s' : Set σ.unit_valuation_family)
    (h0 : ∀ O : ValuationSubring σ.Q, Over dual_algebraic_closure_Q O → ∃ β, O.valuation g * value_group_of_family O a ≤ O.valuation (j β) ^ r * value_group_of_family O b ^ n)
    (h1 : ∀ q ∉ s', ∃ β, (∀ k, (σ.valuation_subring_from_family q).valuation (u β k) = 1) ∧
      (σ.valuation_subring_from_family q).valuation g * value_group_of_family (σ.valuation_subring_from_family q) a ≤ (σ.valuation_subring_from_family q).valuation (j β) ^ r * value_group_of_family (σ.valuation_subring_from_family q) b ^ n)
    (h2 : ∀ q ∈ s, ∃ β, (σ.valuation_subring_from_family q).valuation g * value_group_of_family (σ.valuation_subring_from_family q) a ≤
      (σ.valuation_subring_from_family q).valuation (j β) ^ r * (σ.valuation_subring_from_family q).valuation (σ.mk_element_from_family q) ^ (r + M) * value_group_of_family (σ.valuation_subring_from_family q) b ^ n) :
    σ.norm_tuple a + M * σ.outer_measure s ≤ n * σ.norm_tuple b + r * c + r * σ.outer_measure s' := by
  obtain ⟨τ, _, b', e1, -, e2⟩ := σ.exists_power_family b n
  simp only [← e1, ← sup_valuation_mul _ g, ← map_pow, ← map_mul] at h0 h1 h2
  rw [← σ.conjugation_element_smul_zeta a hg]
  replace ha := smul_ne_zero hg ha
  generalize g • a = a at h0 h1 h2 ha
  obtain ⟨N, hN, ht⟩ := σ.transfer a b' _ h0
  obtain ⟨f, hf, hc⟩ := hc
  have rj := eventually_all.2 fun β => σ.rep_pow (j β) r
  have m := σ.ultrafilter_limsup_mono ((ht.and (hf.and (rj.and ((σ.nonzero_family_nonzero_ae ha).and e2)))).mono fun i ⟨ht, hf, rj, ha, e2⟩ =>
    (height_inequality_enumerated (b := fun j => σ.rep (b' j) i) ha hf r M N hN (by simpa only [rj] using ht.1)
      (by simpa only [rj] using ht.2)).trans (add_le_add_left (ENNReal.ofReal_add_le.trans (add_le_add_left
        (ENNReal.ofReal_add_le.trans_eq (congrArg₂ (· + ·) ((congrArg _ e2).trans (ENNReal.ofReal_mul n.cast_nonneg))
          (ENNReal.ofReal_mul r.cast_nonneg))) _)) _))
  rw [ultrafilter_limsup_add, ultrafilter_limsup_add, ultrafilter_limsup_add, ultrafilter_limsup_add, σ.ultrafilter_limsup_smul (natCast_ne_top _), σ.ultrafilter_limsup_smul (natCast_ne_top _),
    σ.ultrafilter_limsup_smul ofReal_ne_top, σ.ultrafilter_limsup_smul ofReal_ne_top, σ.upper_density_const_zero ofReal_ne_top, add_zero, ← limit_of_eventually_constant, ← limit_of_eventually_constant, ← limit_of_eventually_constant,
    ofReal_natCast, ofReal_natCast] at m
  refine (add_le_add_right (mul_le_mul_right (σ.outer_measure_le_cover _ fun q hq => ?_) _) _).trans (m.trans (add_le_add
    (add_le_add_right (mul_le_mul_right hc _) _) (mul_le_mul_right (σ.cover_le_outer_measure _ fun q hq => by_contra fun e => ?_) _)))
  · obtain ⟨β, h⟩ := h2 q hq
    filter_upwards [(σ.valuation_ineq_iff_eventually q _ _ _).1 h, σ.pred_comp_real_scalar_mul (j β ^ r) (σ.mk_element_from_family q ^ (r + M)), rj, σ.rep_pow (σ.mk_element_from_family q) (r + M),
      σ.rep_mk_element q] with i h e1 e2 eval_rename_sum_inr_eq_aeval_map bounded_rational_projection_with_lifting_main_implication_chains
    exact ⟨β, by rwa [e1, e2, eval_rename_sum_inr_eq_aeval_map, bounded_rational_projection_with_lifting_main_implication_chains] at h⟩
  · obtain ⟨β, hu, h⟩ := h1 q e
    obtain ⟨i, h, hq, e2, hu⟩ := (((σ.valuation_ineq_iff_eventually q _ _ _).1 h).and (hq.and (rj.and
      (eventually_all.2 fun k => (σ.valuation_trichotomy_and_membership q _).1.1 (hu k))))).exists
    exact hq ⟨β, hu, by rwa [e2] at h⟩
end
theorem additive_pair_u_zero (a : ι → σ.Q) (i : ι) (M : ℕ) (h : a i ≠ 0) : M * σ.outer_measure {q | (σ.valuation_subring_from_family q).valuation (a i) ≤
    (σ.valuation_subring_from_family q).valuation (σ.mk_element_from_family q) ^ M * value_group_of_family (σ.valuation_subring_from_family q) a} ≤ σ.norm_tuple a := by
  have l : ∀ O : ValuationSubring σ.Q, O.valuation (a i) ≤ value_group_of_family O a := fun O =>
    Finset.le_sup (f := fun i => O.valuation (a i)) (Finset.mem_univ i)
  have v : ∀ O : ValuationSubring σ.Q, value_group_of_family O (fun _ : Unit => (1 : σ.Q)) = 1 := fun O => by simp [value_group_of_family]
  simpa [constant_zero_ultraproduct_valuation_measure] using σ.main_inequality_mass (a := fun _ : Unit => 1) a (fun e => one_ne_zero (congrFun e ())) σ.trivial_bounded_approximation 0 M 1 h
    _ ∅ (fun O _ => ⟨(), by simpa [v] using l O⟩) (fun q _ => ⟨(), by simpa [v] using l _⟩)
    fun q (hq : q ∈ {q | (σ.valuation_subring_from_family q).valuation (a i) ≤ (σ.valuation_subring_from_family q).valuation (σ.mk_element_from_family q) ^ M * value_group_of_family (σ.valuation_subring_from_family q) a}) =>
      ⟨(), by simpa [v] using hq⟩

structure mass_structure : Type 1 where
  P : Type
  O : P → ValuationSubring σ.Q
  ϖ : P → σ.Q
  entropy_condition : P → IntermediateField dual_algebraic_closure_Q σ.Q
  mass : Set P → ℝ≥0∞
  extend_by_default : ∀ q, Over dual_algebraic_closure_Q (O q)
  weight_nonzero : ∀ q, ϖ q ≠ 0
  h_valuation_bound_28 : ∀ q, (O q).valuation (ϖ q) < 1
  discrete : ∀ q, ∀ a ∈ entropy_condition q, (O q).valuation a < 1 → (O q).valuation a ≤ (O q).valuation (ϖ q)
  conjugation_mod_ideal_lift : ∀ q (χ : Polynomial σ.Q) (a), χ.Monic → (∀ i, χ.coeff i ∈ entropy_condition q ∧ χ.coeff i ∈ O q) → χ.eval a = 0 →
    (O q).valuation (χ.derivative.eval a) = 1 → a ∈ entropy_condition q
  empty : mass ∅ = 0
  mono : ∀ s s', s ⊆ s' → mass s ≤ mass s'
  union : ∀ s s', mass (s ∪ s') ≤ mass s + mass s'
  bad_mass_bound : ∀ a, mass {q | a ∉ entropy_condition q} ≤ σ.abs_val a
  ramification_index_bound : ∀ a D, σ.bounded_degree_ultraproduct_valuation_measure a D → σ.abs_val a ≤ D * mass {q | a ∉ entropy_condition q}
  zero : ∀ (ι : Type) [Fintype ι] (a : ι → σ.Q) (i : ι) (M : ℕ), a i ≠ 0 →
    M * mass {q | (O q).valuation (a i) ≤ (O q).valuation (ϖ q) ^ M * value_group_of_family (O q) a} ≤ σ.norm_tuple a
  precompose_injective : ∀ (S : graded_system dual_algebraic_closure_Q) (x) (n : σ.I → ℕ) (D) (q), S.strong_nondegeneracy x → S.is_good_prime D → S.finite_preimage_x D →
    ∃ P ∈ D, (O q).valuation (aeval (σ.iterate_eval S x n) P) = 1
  prim : ∀ (S : graded_system dual_algebraic_closure_Q) (x) (n : σ.I → ℕ) (q), S.strong_nondegeneracy x → value_group_of_family (O q) (σ.iterate_eval S x n) = 1

def nested_eliminate : σ.mass_structure where
  P := σ.unit_valuation_family
  O := σ.valuation_subring_from_family
  ϖ := σ.mk_element_from_family
  entropy_condition := σ.intermediate_field_of_q
  mass := σ.outer_measure
  extend_by_default := σ.valuation_subring_over_base_ultraproduct_valuation_measure
  weight_nonzero q := (σ.mk_element_valuation_properties q).1
  h_valuation_bound_28 q := (σ.mk_element_valuation_properties q).2.1
  discrete q := (σ.mk_element_valuation_properties q).2.2
  conjugation_mod_ideal_lift := σ.hensel_lift_membership_ultraproduct_valuation_measure
  empty := σ.outer_measure_empty_ultraproduct_valuation_measure
  mono := σ.outer_measure_monotone_ultraproduct_valuation_measure
  union := σ.outer_measure_subadditive_ultraproduct_valuation_measure
  bad_mass_bound a := (σ.outer_measure_complement_intermediate_field a).le
  ramification_index_bound a D h := by rw [σ.outer_measure_complement_intermediate_field a]; exact le_mul_of_one_le_left' (by exact_mod_cast h.good_pair_M_positive)
  zero _ _ a i M h := σ.additive_pair_u_zero a i M h
  precompose_injective := σ.exists_unit_valuation_in_divisor
  prim := σ.valuation_of_iterate_eq_one

theorem mass_union_finite_bound (s : ι → Set σ.unit_valuation_family) (c : ℝ≥0∞) (h : ∀ i, σ.outer_measure (s i) ≤ c) : σ.outer_measure (⋃ i, s i) ≤ Fintype.card ι * c := by
  classical
  have : ∀ t : Finset ι, σ.outer_measure (⋃ i ∈ t, s i) ≤ t.card * c := fun t => by
    induction t using Finset.induction_on with
    | empty => simp [outer_measure_empty_ultraproduct_valuation_measure]
    | insert i t hi ih =>
      rw [Finset.set_biUnion_insert, Finset.card_insert_of_notMem hi, Nat.cast_succ, add_mul, one_mul, add_comm]
      exact (σ.outer_measure_subadditive_ultraproduct_valuation_measure _ _).trans (add_le_add (h i) ih)
  simpa using this Finset.univ
theorem mass_zero_for_integral_elements (s : ι → σ.Q) (h : ∀ i, σ.choice_admissibility (s i)) : σ.outer_measure {q | ∃ i, s i ∉ σ.intermediate_field_of_q q} = 0 := by
  rw [Set.setOf_exists]
  simpa using σ.mass_union_finite_bound _ 0 fun i => ((σ.outer_measure_complement_intermediate_field (s i)).trans (h i).2.1).le
theorem mass_nonunit_bound (s : ι → σ.Q) (h : ∀ a ∈ quotient_set_of_family s, σ.choice_admissibility a) (h0 : ∀ i, s i ≠ 0) :
    σ.outer_measure {q | ∃ i, (σ.valuation_subring_from_family q).valuation (s i) ≠ value_group_of_family (σ.valuation_subring_from_family q) s} ≤ Fintype.card ι * σ.norm_tuple s := by
  rw [Set.setOf_exists]
  refine σ.mass_union_finite_bound _ _ fun i => ?_
  have h1 := σ.additive_pair_u_zero s i 1 (h0 i)
  rw [Nat.cast_one, one_mul, ← add_zero (σ.outer_measure _), ← σ.mass_zero_for_integral_elements (fun j => s i / s j) fun j => h _ ⟨i, j, rfl⟩] at h1
  refine (σ.outer_measure_monotone_ultraproduct_valuation_measure _ _ fun q hq => or_iff_not_imp_right.2 fun e => ?_).trans ((σ.outer_measure_subadditive_ultraproduct_valuation_measure _ _).trans h1)
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨i, Finset.mem_univ i⟩ fun i => (σ.valuation_subring_from_family q).valuation (s i)
  have p := zero_lt_iff.2 ((map_ne_zero (σ.valuation_subring_from_family q).valuation).2 (h0 j))
  have := (σ.mk_element_valuation_properties q).2.2 (s i / s j) (not_not.1 fun e' => e ⟨j, e'⟩) (by
    rw [map_div₀, div_lt_one₀ p, ← hj]
    exact lt_of_le_of_ne (Finset.le_sup (f := fun i => (σ.valuation_subring_from_family q).valuation (s i)) (Finset.mem_univ i)) hq)
  rwa [map_div₀, div_le_iff₀ p, ← hj, ← pow_one ((σ.valuation_subring_from_family q).valuation (σ.mk_element_from_family q))] at this
theorem null_set_of_nonmembership (s : ι → σ.Q) (h : ∀ i, σ.choice_admissibility (s i)) : σ.outer_measure {q | ∃ i, s i ∉ σ.intermediate_field_of_q q} = 0 := σ.mass_zero_for_integral_elements s h
end ultrafilter_limit_structure_reduction_valuation_roth

end
end reduction_valuation_roth
