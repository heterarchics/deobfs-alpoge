module

public import Proofs.inner_product_convergence

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.inner_product_convergence
open normed_smul_metric_space katet_metric_space full_equivalence_data
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M : finite_strict_complete_distance.{0} K} {a : group_action_on_matroid (eventually_basis_fixing_subgroup p) M}

structure approximation_data_structure_inner_product_convergence (X P₀ : full_equivalence_data a) (lo : ℝ) (D : Set ℝ) where
  E : ℝ → full_equivalence_data a
  Q : ℝ → full_equivalence_data a
  all_evals_vanish_2 : all_four_evals_vanish P₀ X
  base : ∀ t ∈ D, all_four_evals_vanish (E t) X
  evals_vanish_3 : ∀ t ∈ D, all_four_evals_vanish (E t) P₀
  compat : ∀ s ∈ D, ∀ t ∈ D, all_four_evals_vanish (E s) (E t)
  mono : ∀ s ∈ D, ∀ t ∈ D, s ≤ t → Le (E s) (E t)
  greedy_orthogonal_outside : ∀ s ∈ D, ∀ t ∈ D, s ≤ t → f_zero_distance (E s) (E t) = f_zero_distance (E s) (E s)
  bot : ∀ t ∈ D, t < lo → f_zero_distance (E t) (E t) = 0
  top : ∀ t ∈ D, p * lo ≤ t → Eqv (E t) P₀
  sum : ∀ t ∈ D, good_tuple_structure_growth_sequence_moments P₀ (((p : ℝ≥0) - 1) • E t) (Q t)
  lower : ∀ t ∈ D, Le ((min t (p * lo)).toNNReal • X) (Q t)
  upper : ∀ t ∈ D, lo ≤ t → Le (Q t) ((p * t).toNNReal • X)

namespace approximation_data_structure_inner_product_convergence
variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {X P₀ : full_equivalence_data a} {lo : ℝ} {D : Set ℝ} (R : approximation_data_structure_inner_product_convergence X P₀ lo D)
theorem e_energy_monotone {s t} (hs : s ∈ D) (ht : t ∈ D) (h : s ≤ t) : f_zero_distance (R.E s) (R.E s) ≤ f_zero_distance (R.E t) (R.E t) := by
  have h₁ := (R.mono s hs t ht h).distance_monotone_le (R.compat s hs t ht) (equiv_relation_reflexive _)
  rwa [R.greedy_orthogonal_outside s hs t ht h] at h₁
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
theorem q_in_span {t} (ht : t ∈ D) {W} (h₀ : all_four_evals_vanish P₀ W) (h : all_four_evals_vanish (R.E t) W) : all_four_evals_vanish (R.Q t) W :=
  (R.sum t ht).Le_implies_mem h₀ (le_smul_left h _)

theorem infimum_of_antitone_family_exists {u : ℕ → ℝ} (hu : Antitone u) (hD : ∀ k, u k ∈ D) :
    ∃ Y, structure_good_function (fun k => R.E (u k)) Y ∧ ∀ W, (∀ k, all_four_evals_vanish (R.E (u k)) W) → all_four_evals_vanish Y W := by
  let G : ℕ → ℝ := fun k => f_zero_distance (R.E (u k)) (R.E (u k))
  have hG : Antitone G := fun i j h => R.e_energy_monotone (hD j) (hD i) (hu h)
  have hlim := tendsto_atTop_ciInf hG ⟨0, by rintro _ ⟨k, rfl⟩; exact inner_product_nonnegativity_inner_product_convergence _⟩
  have cauchy_seq_f_zero : CauchySeq fun k => (R.E (u k)).f 0 := by
    refine Metric.cauchySeq_iff'.2 fun ε hε => ?_
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.1 hlim.cauchySeq (ε ^ 2) (by positivity)
    refine ⟨N, fun k hk => lt_of_pow_lt_pow_left₀ 2 hε.le ?_⟩
    have h₁ := (abs_lt.1 (hN k hk)).1
    rw [dist_sq_law_of_cosines_inner_product_convergence_2, R.greedy_orthogonal_outside _ (hD k) _ (hD N) (hu hk)]
    simp only [G] at h₁
    linarith
  obtain ⟨Y, h₁, h₂, h₃⟩ := full_limit_construction _ (fun m k => R.compat _ (hD m) _ (hD k)) cauchy_seq_f_zero
  exact ⟨Y, ⟨h₁, h₂⟩, h₃⟩

include R in
theorem continuous_energy_extension (hD : Dense D) : ∃ R' : approximation_data_structure_inner_product_convergence X P₀ lo univ,
    ∀ t, ContinuousWithinAt (fun t => f_zero_distance (R'.E t) (R'.E t)) (Ici t) t := by
  choose u hu h_coeff_mul_inv hut using fun t => hD.exists_seq_strictAnti_tendsto t
  choose E hE h_special_derivation using fun t => R.infimum_of_antitone_family_exists (hu t).antitone fun k => (h_coeff_mul_inv t k).2
  have uD : ∀ t k, u t k ∈ D := fun t k => (h_coeff_mul_inv t k).2
  have projected_coordinate : ∀ t k, t < u t k := fun t k => (h_coeff_mul_inv t k).1
  have ev : ∀ {t d}, t < d → ∀ᶠ k in atTop, u t k < d := fun {t d} h => (hut t).eventually (gt_mem_nhds h)
  have sigma_embedding_s_component : ∀ t, ∀ d ∈ D, all_four_evals_vanish (E t) (R.E d) := fun t d hd => h_special_derivation t _ fun k => R.compat _ (uD t k) d hd
  have pi_form_sum : ∀ s t, all_four_evals_vanish (E s) (E t) := fun s t => h_special_derivation s _ fun k => (sigma_embedding_s_component t _ (uD s k)).symm
  have c₀ : ∀ t, all_four_evals_vanish (E t) P₀ := fun t => h_special_derivation t _ fun k => R.evals_vanish_3 _ (uD t k)
  have curry_pair : ∀ t m k, all_four_evals_vanish (R.E (u t m)) (R.E (u t k)) := fun t m k => R.compat _ (uD t m) _ (uD t k)
  have le₁ : ∀ t, ∀ d ∈ D, t < d → Le (E t) (R.E d) := fun t d hd h =>
    le_of_eventually_le_and_convergence ((ev h).mono fun k hk => R.mono _ (uD t k) d hd hk.le) (curry_pair t)
      (fun m _ => R.compat _ (uD t m) d hd) (fun _ _ => equiv_relation_reflexive _) (hE t) (ultraprod_const_real _)
  have le₂ : ∀ t, ∀ d ∈ D, d ≤ t → Le (R.E d) (E t) := fun t d hd h =>
    le_of_eventually_le_and_convergence (.of_forall fun k => R.mono d hd _ (uD t k) (h.trans (projected_coordinate t k).le)) (fun _ _ => equiv_relation_reflexive _)
      (fun _ k => R.compat d hd _ (uD t k)) (curry_pair t) (ultraprod_const_real _) (hE t)
  have zero_dist_eq_self : ∀ t, ∀ d ∈ D, t < d → f_zero_distance (E t) (R.E d) = f_zero_distance (E t) (E t) := fun t d hd h =>
    tendsto_nhds_unique ((hE t).f_zero_distance _) ((hE t).bilinear_form_self_eq_sq.congr'
      ((ev h).mono fun k hk => (R.greedy_orthogonal_outside _ (uD t k) d hd hk.le).symm))
  have sq₁ : ∀ t, ∀ d ∈ D, t < d → f_zero_distance (E t) (E t) ≤ f_zero_distance (R.E d) (R.E d) := fun t d hd h =>
    le_of_tendsto (hE t).bilinear_form_self_eq_sq ((ev h).mono fun k hk => R.e_energy_monotone (uD t k) hd hk.le)
  have hs : ∀ t, all_four_evals_vanish P₀ (((p : ℝ≥0) - 1) • E t) := fun t => le_smul_right (c₀ t).symm _
  have hQ : ∀ t, structure_good_function (fun k => R.Q (u t k)) (P₀.box _ (hs t)) := fun t =>
    parallel_limit_preservation (fun k => R.sum _ (uD t k)) (box_is_box_of _) (ultraprod_const_real _) (ultralim_smul tendsto_const_nhds (hE t))
  have h_vanish : ∀ t k, all_four_evals_vanish (R.Q (u t k)) X := fun t k => R.q_in_span (uD t k) R.all_evals_vanish_2 (R.base _ (uD t k))
  have h_all_evals_vanish : ∀ t m k, all_four_evals_vanish (R.Q (u t m)) (R.Q (u t k)) := fun t m k =>
    R.q_in_span (uD t m) (R.q_in_span (uD t k) (equiv_relation_reflexive _) (R.evals_vanish_3 _ (uD t k))).symm
      (R.q_in_span (uD t k) (R.evals_vanish_3 _ (uD t m)).symm (curry_pair t k m)).symm
  let R' : approximation_data_structure_inner_product_convergence X P₀ lo univ :=
    { E := E
      Q := fun t => P₀.box _ (hs t)
      all_evals_vanish_2 := R.all_evals_vanish_2
      base := fun t _ => h_special_derivation t _ fun k => R.base _ (uD t k)
      evals_vanish_3 := fun t _ => c₀ t
      compat := fun s _ t _ => pi_form_sum s t
      mono := fun s _ t _ h => by
        rcases h.eq_or_lt with rfl | h
        · exact Le.Le_refl _
        · obtain ⟨d, hd, h₁, h₂⟩ := hD.exists_between h
          exact (le₁ s d hd h₁).trans (le₂ t d hd h₂.le) (pi_form_sum s t)
      greedy_orthogonal_outside := fun s _ t _ h => by
        have := (hE t).f_zero_distance (E s)
        simp only [inner_product_symmetry_inner_product_convergence _ (E s), zero_dist_eq_self s _ (uD t _) (h.trans_lt (projected_coordinate t _))] at this
        exact (tendsto_nhds_unique tendsto_const_nhds this).symm
      bot := fun t _ h => by
        obtain ⟨d, hd, h₁, h₂⟩ := hD.exists_between h
        exact le_antisymm ((sq₁ t d hd h₁).trans (R.bot d hd h₂).le) (inner_product_nonnegativity_inner_product_convergence _)
      top := fun t _ h => by
        have h₁ := fun k => R.top _ (uD t k) (h.trans (projected_coordinate t k).le)
        obtain ⟨hf, hh⟩ := hE t
        simp only [(h₁ _).1] at hf
        simp only [(h₁ _).2] at hh
        exact ⟨(tendsto_nhds_unique tendsto_const_nhds hf).symm, (tendsto_nhds_unique tendsto_const_nhds hh).symm⟩
      sum := fun t _ => box_is_box_of _
      lower := fun t _ =>
        le_of_eventually_le_and_convergence (.of_forall fun k => R.lower _ (uD t k)) (fun _ _ => (equiv_relation_reflexive X).smul _ _)
          (fun _ k => le_smul_left (h_vanish t k).symm _) (h_all_evals_vanish t)
          (ultralim_smul ((continuous_real_toNNReal.tendsto _).comp ((hut t).min tendsto_const_nhds)) (ultraprod_const_real X)) (hQ t)
      upper := fun t _ h =>
        le_of_eventually_le_and_convergence (.of_forall fun k => R.upper _ (uD t k) (h.trans (projected_coordinate t k).le)) (h_all_evals_vanish t)
          (fun m _ => le_smul_right (h_vanish t m) _) (fun _ _ => (equiv_relation_reflexive X).smul _ _) (hQ t)
          (ultralim_smul ((continuous_real_toNNReal.tendsto _).comp ((hut t).const_mul _)) (ultraprod_const_real X)) }
  refine ⟨R', fun t => tendsto_order.2 ⟨fun c hc => ?_, fun c hc => ?_⟩⟩
  · filter_upwards [self_mem_nhdsWithin] with s hs using hc.trans_le (R'.e_energy_monotone trivial trivial hs)
  · obtain ⟨k, hk⟩ := ((hE t).bilinear_form_self_eq_sq.eventually (gt_mem_nhds hc)).exists
    filter_upwards [nhdsWithin_le_nhds (gt_mem_nhds (projected_coordinate t k))] with s hs using (sq₁ s _ (uD t k) hs).trans_lt hk
end approximation_data_structure_inner_product_convergence

end entropy_decomposition_determinant.probabilistic_independence_bounds.inner_product_convergence
