import Proofs.computable_function_algebra

namespace number_field_discriminant_height_bounds.valuation_subring_extension_properties

open Polynomial

variable {K Ω : Type} [Field K] [Field Ω] {p : ℕ}

theorem ring_hom_mem_image_iff (j : K →+* Ω) (O : ValuationSubring K) (x : K) :
    j x ∈ j '' (O : Set K) ↔ x ∈ O := j.injective.mem_set_image

theorem valuation_le_one_iff_inv_image (j : K →+* Ω) (O : ValuationSubring K) (x : K) :
    (j x ≠ 0 ∧ (j x)⁻¹ ∈ j '' (O : Set K)) ↔ 1 ≤ O.valuation x := by
  rw [← map_inv₀, ring_hom_mem_image_iff, _root_.map_ne_zero, ← O.valuation_le_one_iff]
  by_cases h : x = 0
  · simp [h]
  · rw [O.valuation.one_le_val_iff h, and_iff_right h]

theorem ghost_is_polynomial_aeval (n : ℕ) (w : ℕ → K) : ∃ f : K[X], f.degree < n ∧ (∀ i < n, f.coeff i = w i) ∧
    ∀ x, f.eval x = ∑ i ∈ Finset.range n, w i * x ^ i :=
  ⟨∑ i ∈ Finset.range n, monomial i (w i),
    (degree_lt_iff_coeff_zero _ _).2 fun m hm => by simp [coeff_monomial, hm],
    fun i hi => by simp [coeff_monomial, hi], fun x => by simp [eval_finsetSum]⟩

theorem alg_closed_valuation_extension [IsAlgClosed Ω] (j : K →+* Ω) {O : ValuationSubring K} (h : henselian_valuation_ring p O) (n : ℕ)
    (v : ℕ → Ω) : p_adic_field_def (p, n) Ω (Set.range j) (j '' (O : Set K)) v := by
  have := h.char
  refine ⟨?_, ?_, ?_, ⟨⟨1, O.one_mem, map_one j⟩, ?_, ?_⟩, ?_, ?_, fun h1 h2 h3 => ?_⟩
  · obtain ⟨f, f1, -, f2⟩ := ghost_is_polynomial_aeval (n + 1) v
    obtain ⟨x, hx⟩ := IsAlgClosed.exists_root (X ^ (n + 1) + f) (by
      rw [degree_add_eq_left_of_degree_lt (by rwa [degree_X_pow]), degree_X_pow]
      exact_mod_cast n.succ_ne_zero)
    exact ⟨x, by simpa [f2] using hx⟩
  · rintro ⟨x, hx⟩ ⟨y, hy⟩
    rw [← hx, ← hy, ← map_inv₀, ring_hom_mem_image_iff, ring_hom_mem_image_iff]
    exact ⟨⟨_, map_add ..⟩, ⟨_, map_mul ..⟩, ⟨_, map_neg ..⟩, ⟨_, rfl⟩, O.mem_or_inv_mem x⟩
  · rintro ⟨x, x1, hx⟩ ⟨y, parameter_y_at_least_one, hy⟩
    rw [← hx, ← hy]
    exact ⟨⟨_, O.add_mem _ _ x1 parameter_y_at_least_one, map_add ..⟩, ⟨_, O.mul_mem _ _ x1 parameter_y_at_least_one, map_mul ..⟩,
      ⟨_, O.neg_mem _ x1, map_neg ..⟩, ⟨_, rfl⟩⟩
  · rw [← map_natCast j, _root_.map_ne_zero]
    exact Nat.cast_ne_zero.2 n.succ_ne_zero
  · rw [← map_natCast j, ← map_inv₀, ring_hom_mem_image_iff]
    exact h.proper
  · rintro ⟨x, x1, hx⟩
    obtain ⟨a, a1, y, parameter_y_at_least_one, e⟩ := h.residue x x1
    exact ⟨a, a1, _, ⟨y, parameter_y_at_least_one, rfl⟩, by simp [← hx, e]⟩
  · rintro ⟨x, hx⟩
    obtain ⟨i, choice_I2_lower_bound, y, e⟩ := h.group n x
    obtain ⟨u, hu⟩ := (O.valuation_eq_iff _ _).1 e
    exact ⟨i, Nat.lt_succ_of_le choice_I2_lower_bound, _, ⟨y, rfl⟩, _, ⟨_, u.1.2, rfl⟩,
      (valuation_le_one_iff_inv_image j O _).2 (O.valuation_unit u).ge, by simp [← hx, ← hu]⟩
  · choose! w period_matrix_col0 period_matrix_col1 using h1
    obtain ⟨f, f1, f2, pair_three_eq_not⟩ := ghost_is_polynomial_aeval (n + 2) w
    rw [← period_matrix_col1 _ (by simp), valuation_le_one_iff_inv_image] at h2 h3
    obtain ⟨b, box_power, box_scalar_multiple⟩ := h.root f (fun i => by
      by_cases e : i < n + 2
      · exact f2 i e ▸ period_matrix_col0 i e
      · rw [coeff_eq_zero_of_degree_lt (f1.trans_le (by exact_mod_cast not_lt.1 e))]
        exact O.zero_mem) (by rw [f2 _ (by simp)]; exact not_le.1 h2)
      (by rw [f2 _ (by simp)]; exact ((O.valuation_le_one_iff _).2 (period_matrix_col0 1 (by simp))).antisymm h3)
    refine ⟨_, ⟨b, rfl⟩, by rw [valuation_le_one_iff_inv_image]; exact not_le.2 box_power, ?_⟩
    rw [← map_zero j, ← box_scalar_multiple, pair_three_eq_not, map_sum]
    exact Finset.sum_congr rfl fun i hi => by rw [map_mul, map_pow, period_matrix_col1 i (Finset.mem_range.1 hi)]

theorem valuation_subring_from_extension_property (j : K →+* Ω) {O : ValuationSubring K}
    (h : ∀ n v, p_adic_field_def (p, n) Ω (Set.range j) (j '' (O : Set K)) v) : henselian_valuation_ring p O := by
  refine ⟨charZero_of_inj_zero fun n hn => ?_, ?_, fun x hx => ?_, fun n x => ?_,
    fun f h1 h2 h3 => ?_⟩
  · cases n with
    | zero => rfl
    | succ n => exact ((h n 0).2.2.2.1.2.1 (by rw [← map_natCast j, hn, map_zero])).elim
  · rw [← ring_hom_mem_image_iff j, map_inv₀, map_natCast]
    exact (h 0 0).2.2.2.1.2.2
  · obtain ⟨a, a1, _, ⟨y, parameter_y_at_least_one, rfl⟩, e⟩ := (h 0 fun _ => j x).2.2.2.2.1 ⟨x, hx, rfl⟩
    exact ⟨a, a1, y, parameter_y_at_least_one, j.injective (by simpa using e)⟩
  · obtain ⟨i, choice_I2_lower_bound, _, ⟨y, rfl⟩, _, ⟨u, u1, rfl⟩, primrec_snd_unpair, e⟩ := (h n fun _ => j x).2.2.2.2.2.1 ⟨x, rfl⟩
    refine ⟨i, Nat.le_of_lt_succ choice_I2_lower_bound, y, ?_⟩
    rw [show x = u * ((p : K) ^ i * y ^ (n + 1)) from j.injective (by simpa using e), map_mul,
      ((O.valuation_le_one_iff _).2 u1).antisymm ((valuation_le_one_iff_inv_image j O u).1 primrec_snd_unpair), one_mul]
  · obtain ⟨_, ⟨b, rfl⟩, box_power, box_scalar_multiple⟩ := (h f.natDegree fun i => j (f.coeff i)).2.2.2.2.2.2
      (fun i _ => ⟨_, h1 i, rfl⟩) (by rw [valuation_le_one_iff_inv_image]; exact not_le.2 h2) ((valuation_le_one_iff_inv_image j O _).2 h3.ge)
    rw [valuation_le_one_iff_inv_image] at box_power
    refine ⟨b, not_le.1 box_power, j.injective ?_⟩
    rw [eval_eq_sum_range' (n := f.natDegree + 2) (by omega)]
    simpa using box_scalar_multiple

theorem extension_property_iff_pseudo_cauchy {P O : Set Ω} : (∀ n v, p_adic_field_def (p, n) Ω P O v) ↔ entropy_axioms_full p P O := by
  constructor
  · intro h
    have h1 := fun x y : Ω => (h 0 fun i => if i = 0 then x else y).2.1
    have h2 := fun x y : Ω => (h 0 fun i => if i = 0 then x else y).2.2.1
    simp only [if_true, one_ne_zero, if_false] at h1 h2
    have h3 := (h 0 0).2.2.2.1.1
    have h4 : (0 : Ω) ∈ O := by simpa using (h2 _ _ h3 (h2 _ _ h3 h3).2.2.1).1
    have h5 : ∀ x ∈ O, x ∈ P := fun x hx => (h2 _ _ hx hx).2.2.2
    let P' : Subfield Ω :=
      { carrier := P
        mul_mem' := fun a b => (h1 _ _ a b).2.1
        one_mem' := h5 _ h3
        add_mem' := fun a b => (h1 _ _ a b).1
        zero_mem' := h5 _ h4
        neg_mem' := fun a => (h1 _ _ a a).2.2.1
        inv_mem' := fun _ a => (h1 _ _ a a).2.2.2.1 }
    let O' : ValuationSubring P' :=
      { carrier := {x | x.1 ∈ O}
        mul_mem' := fun a b => (h2 _ _ a b).2.1
        one_mem' := h3
        add_mem' := fun a b => (h2 _ _ a b).1
        zero_mem' := h4
        neg_mem' := fun a => (h2 _ _ a a).2.2.1
        mem_or_inv_mem' := fun x => (h1 _ _ x.2 x.2).2.2.2.2 }
    have e : O = P'.subtype '' (O' : Set P') :=
      Set.ext fun x => ⟨fun hx => ⟨⟨x, h5 x hx⟩, hx, rfl⟩, fun ⟨y, hy, e⟩ => e ▸ hy⟩
    have e' : P = Set.range P'.subtype := Subtype.range_coe.symm
    refine ⟨IsAlgClosed.of_exists_root _ fun f f1 f2 => ?_, P', O', rfl, e,
      valuation_subring_from_extension_property P'.subtype (by rw [← e, ← e']; exact h)⟩
    obtain ⟨n, hn⟩ := Nat.exists_eq_add_one_of_ne_zero f2.natDegree_pos.ne'
    obtain ⟨x, hx⟩ := (h n f.coeff).1
    refine ⟨x, ?_⟩
    rw [eval_eq_sum_range, Finset.sum_range_succ, coeff_natDegree, f1.leadingCoeff, one_mul, hn,
      add_comm]
    exact hx
  · rintro ⟨_, P', O', rfl, rfl, h⟩ n v
    have := alg_closed_valuation_extension P'.subtype h n v
    rwa [show Set.range P'.subtype = P' from Subtype.range_coe] at this

variable (p) [hp : Fact p.Prime]

def padic_integers_as_valuation_subring : ValuationSubring ℚ_[p] :=
  { PadicInt.subring p with
    mem_or_inv_mem' := fun x => (le_total ‖x‖ 1).imp id fun h => by
      change ‖x⁻¹‖ ≤ 1
      rw [norm_inv]
      exact inv_le_one_of_one_le₀ h }

variable {p}

theorem padic_valuation_order_iff_norm (x y : ℚ_[p]) :
    (padic_integers_as_valuation_subring p).valuation x ≤ (padic_integers_as_valuation_subring p).valuation y ↔ ‖x‖ ≤ ‖y‖ := by
  by_cases h : y = 0
  · simp [h]
  rw [← div_le_one₀ (by simpa [pos_iff_ne_zero] using h), ← map_div₀,
    ValuationSubring.valuation_le_one_iff, ← div_le_one (norm_pos_iff.2 h), ← norm_div]
  rfl

theorem padic_ints_satisfy_property : henselian_valuation_ring p (padic_integers_as_valuation_subring p) := by
  have lt : ∀ x, (padic_integers_as_valuation_subring p).valuation x < 1 ↔ ‖x‖ < 1 := fun x => by
    rw [← map_one (padic_integers_as_valuation_subring p).valuation, ← not_le, padic_valuation_order_iff_norm, norm_one, not_le]
  have h1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  refine ⟨inferInstance, ?_, fun x hx => ?_, fun n x => ?_, fun f f1 f2 pair_three_eq_not => ?_⟩
  · change ¬ ‖(p : ℚ_[p])⁻¹‖ ≤ 1
    rwa [norm_inv, Padic.norm_p, inv_inv, not_le]
  · obtain ⟨a, a1, a2⟩ := PadicInt.exists_mem_range (p := p) ⟨x, hx⟩
    rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at a2
    obtain ⟨y, hy⟩ := a2
    exact ⟨a, a1, y, y.2, congrArg Subtype.val (sub_eq_iff_eq_add'.1 hy)⟩
  · by_cases h : x = 0
    · exact ⟨0, n.zero_le, 0, by simp [h]⟩
    have nat_index_eq := Int.emod_nonneg x.valuation (b := n + 1) (by omega)
    have pair_two_eq_add := Int.emod_lt_of_pos x.valuation (b := n + 1) (by omega)
    refine ⟨(x.valuation % (n + 1)).toNat, by omega, p ^ (x.valuation / (n + 1)), ?_⟩
    rw [le_antisymm_iff, padic_valuation_order_iff_norm, padic_valuation_order_iff_norm, ← le_antisymm_iff, ← zpow_natCast, ← zpow_natCast,
      ← zpow_mul, ← zpow_add₀ (Nat.cast_ne_zero.2 hp.out.ne_zero), Int.toNat_of_nonneg nat_index_eq,
      Padic.norm_p_zpow, Padic.norm_eq_zpow_neg_valuation h]
    push_cast
    rw [Int.emod_add_ediv_mul]
  · obtain ⟨g, rfl⟩ : f ∈ lifts (PadicInt.Coe.ringHom (p := p)) :=
      (lifts_iff_coeff_lifts f).2 fun i => ⟨⟨_, f1 i⟩, rfl⟩
    rw [← map_one (padic_integers_as_valuation_subring p).valuation, le_antisymm_iff, padic_valuation_order_iff_norm, padic_valuation_order_iff_norm,
      ← le_antisymm_iff, norm_one] at pair_three_eq_not
    rw [lt] at f2
    simp only [coe_mapRingHom, coeff_map] at f2 pair_three_eq_not
    have k : ‖g.derivative.aeval (0 : ℤ_[p])‖ = 1 := by
      rw [coe_aeval_eq_eval, ← coeff_zero_eq_eval_zero, coeff_derivative]
      simpa using show ‖g.coeff 1‖ = 1 from pair_three_eq_not
    obtain ⟨z, term_one_x, total_scale, -⟩ := hensels_lemma (F := g) (a := 0) (by
      rw [k, coe_aeval_eq_eval, ← coeff_zero_eq_eval_zero, one_pow]
      exact f2)
    rw [k, sub_zero] at total_scale
    refine ⟨z, (lt _).2 total_scale, (eval_map_apply (PadicInt.Coe.ringHom (p := p)) z).trans ?_⟩
    rw [coe_aeval_eq_eval] at term_one_x
    rw [term_one_x, map_zero]

end number_field_discriminant_height_bounds.valuation_subring_extension_properties

namespace number_field_discriminant_height_bounds

theorem computable_extension_witness : ∃ embed_single_coord : ℕ × ℕ → arith_formula, Computable (fun x => (embed_single_coord x).arith_term_encode) ∧
    ∀ (p : ℕ) (Ω : Type) [Field Ω] (P O : Set Ω),
      (∀ n v, (embed_single_coord (p, n)).representable P O v) ↔ entropy_axioms_full p P O := by
  obtain ⟨embed_single_coord, h1, h2⟩ := valuation_subring_extension_properties.periodicity_transfer_across_rings_applied
  exact ⟨embed_single_coord, h1, fun p Ω _ P O => by simp only [← h2, valuation_subring_extension_properties.extension_property_iff_pseudo_cauchy]⟩

theorem padic_alg_closure_satisfies_property (p : ℕ) [Fact p.Prime] :
    entropy_axioms_full p (Set.range (algebraMap ℚ_[p] (PadicAlgCl p)))
      (Set.range fun x : ℤ_[p] => algebraMap ℚ_[p] (PadicAlgCl p) x) := by
  refine valuation_subring_extension_properties.extension_property_iff_pseudo_cauchy.1 fun n v => ?_
  convert valuation_subring_extension_properties.alg_closed_valuation_extension (algebraMap ℚ_[p] (PadicAlgCl p)) valuation_subring_extension_properties.padic_ints_satisfy_property n v
  exact Set.ext fun _ => ⟨fun ⟨x, e⟩ => ⟨x, x.2, e⟩, fun ⟨x, hx, e⟩ => ⟨⟨x, hx⟩, e⟩⟩

end number_field_discriminant_height_bounds
