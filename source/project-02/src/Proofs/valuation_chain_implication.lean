import Proofs.sigma_embedding_bounds
import Proofs.valuation_subring_comap_2

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.extended_scheme_cofinal_bounds

open Module reduced_basis_valuation IntermediateField main_theorems_and_valuation_conditions
open scoped NNReal Classical Matrix

theorem prop_implication_chain_proved : prop_implication_extended_scheme_cofinal_bounds_9 := by
  intro k hY hH hG L Ω F _ _ _ _ _ _ t hb hg ρ r E η ξ hE K _ _ _ _ hK B hI n d hd ι _ s m z s0 hs hz hm
  have extended_model := k.local_existence_main hb
  have := hb.valuation_field_infinite
  obtain ⟨⟨relative_measure_of_cell_submodule, l1⟩, hh⟩ := hH L Ω F t hb hg ρ r E η ξ hE
  obtain ⟨⟨u0, u1⟩, ⟨g_at_base, g1⟩, -⟩ := hh n d hd
  have gamma_bound_to_self_bound := hI.def_X F _ rfl ι s s0
  obtain ⟨Z₁, derivation_pair_in_closure, h1⟩ := gamma_bound_to_self_bound.psi_fibre_iff _ _ u0
  obtain ⟨Z₂, total_scale, h2⟩ := gamma_bound_to_self_bound.psi_fibre_iff _ _ relative_measure_of_cell_submodule
  obtain ⟨Z₃, power_p_minus_one_in_closure, h3⟩ := gamma_bound_to_self_bound.psi_fibre_iff _ _ g_at_base
  obtain ⟨four_vector_data, four_vector_interleave, h4⟩ := hm
  obtain ⟨l', l, hl, -⟩ := (hY L Ω F ι s).1 (fun q => ∃ l : ι → L, (∀ z ∈ Z₁ ∪ Z₂ ∪ Z₃ ∪ four_vector_data, l ⬝ᵥ z ≠ 0) ∧ True)
    ⟨Z₁ ∪ Z₂ ∪ Z₃ ∪ four_vector_data, by simp [derivation_pair_in_closure, total_scale, power_p_minus_one_in_closure, four_vector_interleave], fun l hl => ⟨l, hl, trivial⟩⟩
  have pow_four_le_two_pow := h4 l fun z hz => hl z (by simp [hz])
  generalize hσ : ∑ i, card_le_pow_self Ω (l i) * s i = σ at pow_four_le_two_pow
  obtain ⟨h_prime_order, -, p1⟩ := h1 l (fun z hz => hl z (by simp [hz])) σ hσ.symm
  obtain ⟨-, -, p2⟩ := h2 l (fun z hz => hl z (by simp [hz])) σ hσ.symm
  obtain ⟨-, -, two_pow_le_ack_three⟩ := h3 l (fun z hz => hl z (by simp [hz])) σ hσ.symm
  have p0 := gamma_bound_to_self_bound.fibre
  choose ψ hψ h_property_7 h_diff_on_ball_3 using hG L Ω F t hb hg ρ r E η ξ hE n d hd
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.1 s0
  have fs : ∀ y : valuation_subring_data_reduced_basis_valuation Ω F, {n | ∃ i, s i ≠ 0 ∧ y.to_fin_conversion (s i) = n}.Finite := fun y =>
    (Set.finite_range fun i => y.to_fin_conversion (s i)).subset fun _ ⟨i, _, e⟩ => ⟨i, e⟩
  have upper_tail_sup_4 : ∀ (y : valuation_subring_data_reduced_basis_valuation Ω F) i, y.upper_tail_sup (low s y) (s i) := fun y i => (em _).imp id fun h =>
    csInf_le (fs y).bddBelow ⟨i, h, rfl⟩
  have fin : (Function.support fun y : valuation_subring_data_reduced_basis_valuation Ω F => -low s y).Finite := by
    refine (Set.finite_iUnion fun i : {i // s i ≠ 0} => k.def_X.valuation_finite_support_3 Ω F _ i.2).subset fun y hy => ?_
    obtain ⟨i, hi, e⟩ : low s y ∈ {n | ∃ i, s i ≠ 0 ∧ y.to_fin_conversion (s i) = n} := Set.Nonempty.csInf_mem ⟨_, i₀, hi₀, rfl⟩
      (fs y)
    exact Set.mem_iUnion.2 ⟨⟨i, hi⟩, fun h => hy (by simp [← e, h])⟩
  have pos : ∀ y, 0 ≤ (property_closed_under_division Ω σ + neg_low_s Ω s) y := fun y => by
    have : y.upper_tail_sup (low s y) σ := hσ ▸ y.valuation_sum_of_each_ge k.def_X.multiplicative_to_additive_valuation _ _ _ fun i _ => by
      simpa using y.field_valuation_mul k.def_X.valuation_log_index_multiplicative_height_valuation_decompositio (y.zero_algebraMap k.def_X.trivial_on_base _) (upper_tail_sup_4 y i)
    rw [Finsupp.add_apply, valuation_agrees_with k.def_X.valuation_finite_support_3 h_prime_order, neg_low_s, divisor_data.finite_support_sum_eval _ fin]
    linarith [(y.iff_le_valuation h_prime_order).1 this]
  have dg : ((neg_low_s Ω s).degree_2 : ℝ) = (property_closed_under_division Ω σ + neg_low_s Ω s).sum fun _ c => (c : ℝ) := by
    have : (property_closed_under_division Ω σ + neg_low_s Ω s).degree_2 = (neg_low_s Ω s).degree_2 := by rw [divisor_data.add_is_additive, k.def_X.valuation_sep Ω F σ h_prime_order, zero_add]
    rw [← this, divisor_data.degree_2, Finsupp.sum, Finsupp.sum, Int.cast_sum]
  set A := property_closed_under_division Ω σ + neg_low_s Ω s with hA
  have smul_2 : ∀ y ∈ A.support, finite_dg_structure ((A y : ℝ) • ψ y) := fun y _ =>
    extended_model.map₂ (fun u _ => (A y : ℝ) * u) _ _ (by simp) (hψ y) (hψ y)
  obtain ⟨s1, s2⟩ := extended_model.integral_axioms_2.growth_bound_finset_sum extended_model.both A.support _ smul_2
  have le := extended_model.integral_axioms_2.mono extended_model.both s1 hz fun b => by
    obtain ⟨μ, q_bracket_bound, pm_identity⟩ := pow_four_le_two_pow b
    rw [weighted_sum_with_shift, ← hs, ← hA, Finsupp.sum] at pm_identity
    rw [Finset.sum_apply]
    exact (Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (h_diff_on_ball_3 y b μ q_bracket_bound) (by exact_mod_cast pos y)).trans pm_identity
  rw [s2, Finset.sum_congr rfl fun y _ => extended_model.integral_axioms_2.smul _ _ (hψ y)] at le
  have e : 3 * ∑ y ∈ A.support, (A y : ℝ) * step_mean (ψ y) = 3 * A.sum (fun y c => c * weighted_sum_sieve_parameters_and_approximation L (fun i : d => i.1.s) t y) +
      A.sum (fun y c => c * weighted_sum_sieve_parameters_and_approximation L (fun q : E.l => q.1) t y) - E.k * A.sum (fun _ c => (c : ℝ)) -
        3 * A.sum fun y c => c * weighted_sum_sieve_parameters_and_approximation L (fun i : d => i.1.g.2) t y := by
    simp only [Finsupp.sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun y _ => by linear_combination (A y : ℝ) * h_property_7 y
  rw [u1, divisor_data.divisor_smul_coeff] at p1
  rw [l1, divisor_data.divisor_smul_coeff] at p2
  rw [g1, divisor_data.divisor_smul_coeff] at two_pow_le_ack_three
  rw [dg] at p0
  push_cast at p1 p2 two_pow_le_ack_three
  simp only [sigma_embedding_combined, sigma_embedding_t_component, sigma_embedding_s_component, map_sub, map_add, map_smul, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
    Rat.smul_def]
  push_cast
  linear_combination le - e / 3 + p1 + p2 / 3 - E.k / 3 * p0 - two_pow_le_ack_three

end bounded_height_framework.scheme_height_bounds.extended_scheme_cofinal_bounds
