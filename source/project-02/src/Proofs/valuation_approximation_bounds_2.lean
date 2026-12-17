import Proofs.valuation_approximation_hierarchy

namespace bounded_height_framework.filter_structure_shift_lift_convexity.valuation_approximation_hierarchy
open valuation_derivation_degree.V IsLocalRing WithZero
open scoped Classical
namespace valuation_bounds_and_minimality
variable {K L : Type} [Field K] [Field L] [Algebra K L] {W : ValuationSubring K} {f : L} {m : ℕ} {Q : Fin m → place_type_measure_minkowski_constructions K L}

theorem top_plus_c0_bound (ν : counting_bound_axioms W f Q) (V : lifted_valuation L W) : ν.count_in_N V ≤ ν.total_count V := by
  unfold counting_bound_axioms.total_count; omega

theorem valuation_strict_inequality_at_index (ν : counting_bound_axioms W f Q) (i : Fin m) : ν.count_in_N (ν.log_val_sum_bound i).1 < ν.total_count (ν.log_val_sum_bound i).1 := by
  have : 0 < (Finset.univ.filter fun j => (ν.log_val_sum_bound j).1 = (ν.log_val_sum_bound i).1).card := Finset.card_pos.2 ⟨i, by simp⟩
  unfold counting_bound_axioms.total_count; omega

variable [IsAlgClosed K] [CharZero K] [transcendence_cone_data K L]

theorem line_chart (h : prop_level_7_valuation_approximation_hierarchy_2) (hW : ∀ q : ℚ, (q : K) ∈ W) (ν : counting_bound_axioms W f Q) (sigma_tendsto_at_top : 3 < 2 * genus_2 K L + m)
    {V₀ : lifted_valuation L W} (h₀ : V₀ ∈ relevant_valuations_set W f) (wt : 2 * V₀.g - 2 + ν.total_count V₀ ≤ 1) (lt : ν.count_in_N V₀ < ν.total_count V₀) :
    V₀.g = 0 ∧ ∀ a ∈ ν.N, ∀ a' ∈ ν.N, a.1 = V₀ → a'.1 = V₀ → a.center_subring f = a'.center_subring f → a = a' := by
  have two := (h.exact K L W hW f m Q ν).2.1
  have haar_measure_def := ν.count
  obtain ⟨b, b', hb, mb', l, alg_indep_tactic⟩ : ∃ b b' : tower_solution L W, b.1 = V₀ ∧ b'.1 ∈ relevant_valuations_set W f ∧ b.center_subring f = b'.center_subring f ∧
      b'.1 ≠ V₀ := by
    by_contra! c
    have e := h.connected K L W hW f ν.tr {V₀} (by simpa using h₀) ⟨_, rfl⟩ c
    rw [counting_bound_axioms.total_count, counting_bound_axioms.count_in_N, Finset.filter_true_of_mem fun b a => show b.1 = V₀ from e.ge (ν.on b a),
      Finset.filter_true_of_mem fun j _ => show (ν.log_val_sum_bound j).1 = V₀ from e.ge (ν.log_sum_in_factorization j), Finset.card_univ,
      Fintype.card_fin] at wt
    rw [← e, finsum_mem_singleton] at haar_measure_def
    omega
  have ne : b ≠ b' := fun e => alg_indep_tactic (e ▸ hb)
  obtain ⟨bN, only⟩ := two b b' (hb ▸ h₀) mb' l ne
  unfold counting_bound_axioms.count_in_N at lt
  set A := ν.N.filter fun b => b.1 = V₀
  have A_j_le_F : ∀ b, b ∈ A ↔ b ∈ ν.N ∧ b.1 = V₀ := fun b => Finset.mem_filter
  have A_j_is_valid_bound := (A_j_le_F b).2 ⟨bN, hb⟩
  have pos := Finset.card_pos.2 ⟨b, A_j_is_valid_bound⟩
  have : 0 ≤ V₀.g := Int.natCast_nonneg _
  refine ⟨by omega, fun c a c' a' p p' q => by_contra fun n => ?_⟩
  have key : ∀ d ∈ ν.N, d.1 = V₀ → b.center_subring f = d.center_subring f → d = b := fun d x y z =>
    (only d (ν.on d x) z).resolve_right fun e => alg_indep_tactic (e ▸ y)
  have : 2 < A.card := Finset.two_lt_card.2 ⟨b, A_j_is_valid_bound, c, (A_j_le_F _).2 ⟨a, p⟩, c', (A_j_le_F _).2 ⟨a', p'⟩,
    fun e => n (e.symm.trans (key c' a' p' (by rw [e]; exact q)).symm),
    fun e => n ((key c a p (by rw [e]; exact q.symm)).trans e), n⟩
  omega

theorem stdBasis_x (h : prop_level_7_valuation_approximation_hierarchy_2) (hW : ∀ q : ℚ, (q : K) ∈ W) (ν : counting_bound_axioms W f Q) (T : ν.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation) (i : Fin m)
    (c : tangent_data W f) (e : ∀ P, admissible_analytic_path ν i P → c.D P = 0) {z : L} (hz : z ∈ bounded_element_submodule c.D) (hV : z ∈ (ν.log_val_sum_bound i).1.V)
    (v : (ν.log_val_sum_bound i).2.1 ((ν.log_val_sum_bound i).1.subgroup_map z) = exp (c.E (ν.log_val_sum_bound i).1 (ν.log_val_sum_bound i).2)) : is_unit_in_subring_valuation_ring_axioms (reference_subring ν i) z := by
  obtain ⟨-, -, two_pow_le_ack_three, -, primrec2_const_second⟩ := h.valuation_data_axioms_2 K L W hW f m Q ν T i
  obtain ⟨-, -, -, hb, -⟩ := h.basic K L W hW
  obtain ⟨-, -, le, inv, -⟩ := h.valuation_subring_set K L W hW f ν.tr _ (hb (ν.log_val_sum_bound i)).1
  have u := c.unit _ (ν.log_sum_in_factorization i)
  have t0 : c.t (reference_subring ν i) ≠ 0 := fun q => by simp [q] at u
  have a : (c.t (reference_subring ν i))⁻¹ ∈ reference_subring ν i := (two_pow_le_ack_three _).2 ⟨(ValuationSubring.valuation_le_one_iff _ _).1 (by simp [u]),
    fun P q => by rw [map_inv₀, P.v_factors_through_W t0, ← q, ← c.lifted_polynomial, e P q]; simp⟩
  have a' := (primrec2_const_second _ a).2.2.1
  rw [(ν.log_val_sum_bound i).1.red_inv_val_eq_one u, map_inv₀, (ν.log_val_sum_bound i).2.v_factors_through_W ((ν.log_val_sum_bound i).1.valuation_eq_one_iff_unit_map_nonzero.2 u), ← c.closed _ (ν.log_sum_in_factorization i),
    ← v] at a'
  have m : z ∈ reference_subring ν i := (two_pow_le_ack_three _).2 ⟨hV, fun P q => by simpa [e P q] using mem_bounded_iff_valuation_bound.1 hz P⟩
  refine ⟨fun q => by simpa [q, lifted_valuation.extend_valuation_zero] using v.symm, m, inv _ m
    (((ValuationSubring.valuation_le_one_iff _ _).2 (le m)).antisymm (not_lt.1 fun s => ?_))⟩
  exact (((hb _).2 _).2.2.1 s).2.not_ge ((inv_le_one₀ (by simp [v, pos_iff_ne_zero])).1 a')

end valuation_bounds_and_minimality
open valuation_bounds_and_minimality

theorem main_hypothesis_implies_property_valuation_approximation_hierarchy (h : prop_level_7_valuation_approximation_hierarchy_2) : valuation_approximation_hierarchy.quotient_etale_pderiv_vanishing := by
  intro K L _ _ _ _ _ _ W hW f m Q ν T i st sigma_tendsto_at_top d C hd hC
  obtain ⟨-, p2, -, pow_four_le_two_pow, -⟩ := h.valuation_data_axioms_2 K L W hW f m Q ν T i
  obtain ⟨-, ⟨c₁, D₁, E₁⟩, -⟩ := h.torsor_construction K L W hW f m Q ν T d C hd hC
  obtain ⟨⟨c₂, D₂, E₂, E₂'⟩, -⟩ := (h.surjective_cover K L W hW f m Q ν).2 _ (ν.log_sum_in_factorization i) (ν.off i) (Q i) (ν.centre i).symm
  have add := (h.sections K L W hW f ν.tr).2.2
  obtain ⟨c₃, -, D₃, E₃⟩ := add c₁ c₂ (-1)
  obtain ⟨c, -, D, E⟩ := add c₃ c₃ 15
  have deg : ∀ V ∈ relevant_valuations_set W f, (c.E V).degree = 16 * (2 * V.g - 2 + ν.total_count V - (c₂.E V).degree) := fun V a => by
    simp only [E, E₃, map_add, map_zsmul, E₁ V a, smul_eq_mul]; ring
  have val : ∀ P, c.D P = (16 • (C + ∑ j, scaled_y0 (Q j) - scaled_y0 (Q i)) : valuation_finsupp_type K L) P + 16 * P.to_fin_conversion (d f) := fun P => by
    simp only [D, D₃, D₁, D₂, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.sub_apply, valuation_of_element, smul_eq_mul,
      nsmul_eq_mul]
    push_cast; ring
  obtain ⟨z, hz, r, v⟩ := h.independent_pair_structure_2 K L W hW f m Q ν c _ (ν.log_sum_in_factorization i) (ν.off i) (fun V a q => by
    have := st V a
    have := top_plus_c0_bound ν V
    rw [deg V a, E₂' V q, map_zero]; omega) (by
    have := st _ (ν.log_sum_in_factorization i)
    have lt := valuation_strict_inequality_at_index ν i
    rw [deg _ (ν.log_sum_in_factorization i), E₂, Finsupp.degree_single]
    by_cases q : 2 * (ν.log_val_sum_bound i).1.g - 2 + ν.total_count (ν.log_val_sum_bound i).1 ≤ 1
    · obtain ⟨g, s⟩ := line_chart h hW ν sigma_tendsto_at_top (ν.log_sum_in_factorization i) q lt
      exact .inr ⟨g, by omega, s⟩
    · exact .inl (by omega))
  have d0 := nonzero_derivation_nonzero_on_transcendental_valuation_derivation_degree hd ν.tr
  refine ⟨z * d f ^ 16, mem_bounded_iff_valuation_bound.2 fun P => ?_, ?_⟩
  · rw [map_mul, map_pow, P.v_factors_through_W d0, ← exp_nsmul, eq_sub_of_add_eq (val P).symm, sub_eq_add_neg, exp_add]
    exact mul_le_mul' (mem_bounded_iff_valuation_bound.1 hz P) (by simp)
  rw [mul_div_cancel_right₀ _ (pow_ne_zero _ d0)]
  refine ⟨r, stdBasis_x h hW ν T i c (fun P q => ?_) hz (r _ (ν.log_sum_in_factorization i)) v⟩
  have o : P.to_fin_conversion (d f) = -C P := by
    have := (derivation_of_unit_nonzero_val hd P (pow_four_le_two_pow P q).1).2
    rw [map_sub, Derivation.map_algebraMap, sub_zero] at this
    rw [hC P, neg_neg, place_type_measure_minkowski_constructions.to_fin_conversion, this, place_type_measure_minkowski_constructions.to_fin_conversion]
  have s : (∑ j, scaled_y0 (Q j) : valuation_finsupp_type K L) P = scaled_y0 (Q i) P := by
    rw [Finsupp.finsetSum_apply]
    refine Finset.sum_eq_single i (fun j _ n => Finsupp.single_eq_of_ne' fun e => n (ν.inj ?_)) (by simp)
    exact p2 _ (ν.log_sum_in_factorization j) ((ν.centre j).trans (e ▸ q))
  rw [val, Finsupp.smul_apply, Finsupp.sub_apply, Finsupp.add_apply, s, o]
  simp

end bounded_height_framework.filter_structure_shift_lift_convexity.valuation_approximation_hierarchy
