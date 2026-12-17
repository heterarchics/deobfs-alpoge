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
  main_inequality_decay : ∀ s ∈ D, ∀ t ∈ D, s ≤ t → f_zero_distance (E s) (E t) = f_zero_distance (E s) (E s)
  bot : ∀ t ∈ D, t < lo → f_zero_distance (E t) (E t) = 0
  top : ∀ t ∈ D, p * lo ≤ t → Eqv (E t) P₀
  sum : ∀ t ∈ D, structured_height_bound P₀ (((p : ℝ≥0) - 1) • E t) (Q t)
  lower : ∀ t ∈ D, Le ((min t (p * lo)).toNNReal • X) (Q t)
  upper : ∀ t ∈ D, lo ≤ t → Le (Q t) ((p * t).toNNReal • X)

namespace approximation_data_structure_inner_product_convergence
variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {X P₀ : full_equivalence_data a} {lo : ℝ} {D : Set ℝ} (R : approximation_data_structure_inner_product_convergence X P₀ lo D)

theorem E_monotone_in_D {s t} (hs : s ∈ D) (ht : t ∈ D) (h : s ≤ t) :
    f_zero_distance (R.E s) (R.E s) ≤ f_zero_distance (R.E t) (R.E t) := by
  obtain ⟨W, hW⟩ := R.mono s hs t ht h
  have hc := R.compat s hs t ht
  have h_tendsto_3 : all_four_evals_vanish W (R.E t) := hW.sub_left_in hc (reflexive_bounded_linear_combination_extremality _)
  linarith [hW.f_zero_distance hc h_tendsto_3, h_tendsto_3.nonneg_bounded_linear_combination_extremality, R.main_inequality_decay s hs t ht h]
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
theorem Q_inherits_property_from_E {t} (ht : t ∈ D) {W} (h₀ : all_four_evals_vanish P₀ W) (h : all_four_evals_vanish (R.E t) W) :
    all_four_evals_vanish (R.Q t) W :=
  (R.sum t ht).sub_right_in h₀ (le_smul_left h _)
theorem exists_subinterval_shrinking_lo {u : ℕ → ℝ} (hu' : Antitone u) (hD : ∀ k, u k ∈ D) :
    ∃ Y, structure_good_function (fun k => R.E (u k)) Y ∧ ∀ W, (∀ k, all_four_evals_vanish (R.E (u k)) W) → all_four_evals_vanish Y W := by
  have hu : CauchySeq fun k => f_zero_distance (R.E (u k)) (R.E (u k)) := (tendsto_atTop_ciInf (fun _ _ h =>
    R.E_monotone_in_D (hD _) (hD _) (hu' h)) ⟨0, by rintro _ ⟨k, rfl⟩; exact inner_product_nonnegativity_inner_product_convergence _⟩).cauchySeq
  have hd : ∀ m n, dist ((R.E (u m)).f 0) ((R.E (u n)).f 0) ^ 2 ≤
      dist (f_zero_distance (R.E (u m)) (R.E (u m))) (f_zero_distance (R.E (u n)) (R.E (u n))) := fun m n => by
    rw [dist_sq_law_of_cosines_inner_product_convergence_3, Real.dist_eq]
    rcases le_total (u m) (u n) with h | h
    · rw [R.main_inequality_decay _ (hD m) _ (hD n) h]
      exact le_abs.2 (Or.inr (by linarith))
    · rw [inner_product_symmetry_inner_product_convergence (R.E (u m)) (R.E (u n)), R.main_inequality_decay _ (hD n) _ (hD m) h]
      exact le_abs.2 (Or.inl (by linarith))
  have hC : CauchySeq fun k => (R.E (u k)).f 0 := Metric.cauchySeq_iff.2 fun ε hε => by
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hu (ε ^ 2) (by positivity)
    exact ⟨N, fun m hm n hn => lt_of_pow_lt_pow_left₀ 2 hε.le ((hd m n).trans_lt (hN m hm n hn))⟩
  obtain ⟨Y, h₁, h₂, h₃⟩ := phi_limit_full _ (fun m n => R.compat _ (hD m) _ (hD n)) hC
  exact ⟨Y, ⟨h₁, h₂⟩, h₃⟩

include R in
theorem exists_continuous_E_under_dense (hD : Dense D) : ∃ R' : approximation_data_structure_inner_product_convergence X P₀ lo univ,
    ∀ t, ContinuousWithinAt (fun t => f_zero_distance (R'.E t) (R'.E t)) (Ici t) t := by
  choose σ hσ unitary_from_special sigma_tendsto_2 using fun t => hD.exists_seq_strictAnti_tendsto t
  choose E' h_k_exists_2 hc using fun t => R.exists_subinterval_shrinking_lo (hσ t).antitone fun k => (unitary_from_special t k).2
  have ev : ∀ t s, t < s → ∀ᶠ k in atTop, σ t k < s := fun t s h =>
    (sigma_tendsto_2 t).eventually (gt_mem_nhds h)
  have hK : ∀ t, ∀ s ∈ D, t < s → f_zero_distance (E' t) (E' t) ≤ f_zero_distance (R.E s) (R.E s) := fun t s hs h =>
    le_of_tendsto (h_k_exists_2 t).tendsto_inner_diag ((ev t s h).mono fun k hk => R.E_monotone_in_D (unitary_from_special t k).2 hs hk.le)
  have hmono : Monotone fun t => f_zero_distance (E' t) (E' t) := fun t t' h =>
    ge_of_tendsto (h_k_exists_2 t').tendsto_inner_diag (Eventually.of_forall fun k =>
      hK t _ (unitary_from_special t' k).2 (h.trans_lt (unitary_from_special t' k).1))
  have pi_form_sum : ∀ t W, (∀ s ∈ D, all_four_evals_vanish (R.E s) W) → all_four_evals_vanish (E' t) W := fun t W h =>
    hc t W fun k => h _ (unitary_from_special t k).2
  have sigma_embedding_s_component : ∀ t t' m n, all_four_evals_vanish (R.E (σ t m)) (R.E (σ t' n)) := fun t t' m n =>
    R.compat _ (unitary_from_special t m).2 _ (unitary_from_special t' n).2
  have inner_product_form : ∀ s t, s < t → f_zero_distance (E' s) (E' t) = f_zero_distance (E' s) (E' s) := fun s t h => by
    have h₁ : ∀ r ∈ D, r < t → f_zero_distance (E' t) (R.E r) = f_zero_distance (R.E r) (R.E r) := fun r hr monic_root_height_bound =>
      tendsto_nhds_unique ((h_k_exists_2 t).f_zero_distance _) (tendsto_const_nhds.congr fun k =>
        (R.main_inequality_decay r hr _ (unitary_from_special t k).2 (monic_root_height_bound.trans (unitary_from_special t k).1).le).symm.trans (inner_product_symmetry_inner_product_convergence _ _))
    exact tendsto_nhds_unique ((h_k_exists_2 s).f_zero_distance (E' t)) ((h_k_exists_2 s).tendsto_inner_diag.congr'
      ((ev s t h).mono fun k hk => (h₁ _ (unitary_from_special s k).2 hk).symm.trans (inner_product_symmetry_inner_product_convergence _ _)))
  have h_vanish : ∀ s ∈ D, all_four_evals_vanish (R.Q s) X := fun s hs => R.Q_inherits_property_from_E hs R.all_evals_vanish_2 (R.base s hs)
  have h_all_evals_vanish : ∀ t m n, all_four_evals_vanish (R.Q (σ t m)) (R.Q (σ t n)) := fun t m n =>
    R.Q_inherits_property_from_E (unitary_from_special t m).2 (R.Q_inherits_property_from_E (unitary_from_special t n).2 (reflexive_bounded_linear_combination_extremality P₀) (R.evals_vanish_3 _ (unitary_from_special t n).2)).symm
      (R.Q_inherits_property_from_E (unitary_from_special t n).2 (R.evals_vanish_3 _ (unitary_from_special t m).2).symm (sigma_embedding_s_component t t n m)).symm
  have conditional_weight_function : ∀ t, all_four_evals_vanish P₀ (((p : ℝ≥0) - 1) • E' t) := fun t =>
    collinear_smul_right (pi_form_sum t P₀ R.evals_vanish_3).symm _
  have hQ : ∀ t, structure_good_function (fun k => R.Q (σ t k)) (P₀.box _ (conditional_weight_function t)) := fun t =>
    triangle_limit (fun k => R.sum _ (unitary_from_special t k).2) (box_is_box_of _) (constant_seq_converges P₀)
      (lim_smul tendsto_const_nhds (h_k_exists_2 t))
  refine ⟨⟨E', fun t => P₀.box _ (conditional_weight_function t), R.all_evals_vanish_2, fun t _ => pi_form_sum t X R.base,
    fun t _ => pi_form_sum t P₀ R.evals_vanish_3, fun s _ t _ => pi_form_sum s _ fun r hr =>
      (pi_form_sum t _ fun r' hr' => R.compat r' hr' r hr).symm, fun s _ t _ h => ?_,
    fun s _ t _ h => h.eq_or_lt.elim (fun e => by rw [e]) (inner_product_form s t), fun t _ h => ?_,
    fun t _ h => ?_, fun t _ => box_is_box_of _, fun t _ => ?_, fun t _ h => ?_⟩, fun t => ?_⟩
  · rcases h.eq_or_lt with rfl | h
    · exact Le.norm_self_le _
    exact le_of_tendsto_val ((ev s t h).mono fun k hk =>
      R.mono _ (unitary_from_special s k).2 _ (unitary_from_special t k).2 (hk.trans (unitary_from_special t k).1).le)
      (sigma_embedding_s_component s s) (sigma_embedding_s_component s t) (sigma_embedding_s_component t t) (h_k_exists_2 s) (h_k_exists_2 t)
  · exact tendsto_nhds_unique (h_k_exists_2 t).tendsto_inner_diag (tendsto_const_nhds.congr'
      ((ev t lo h).mono fun k hk => (R.bot _ (unitary_from_special t k).2 hk).symm))
  · have e := fun k => R.top _ (unitary_from_special t k).2 (h.trans (unitary_from_special t k).1.le)
    exact ⟨tendsto_nhds_unique (h_k_exists_2 t).1 (tendsto_const_nhds.congr fun k => (e k).1.symm),
      tendsto_nhds_unique (h_k_exists_2 t).2 (tendsto_const_nhds.congr fun k => (e k).2.symm)⟩
  · exact le_of_tendsto_val (Eventually.of_forall fun k => R.lower _ (unitary_from_special t k).2)
      (fun _ _ => (reflexive_bounded_linear_combination_extremality X).smul _ _)
      (fun _ n => le_smul_left (h_vanish _ (unitary_from_special t n).2).symm _) (h_all_evals_vanish t)
      (lim_smul ((continuous_real_toNNReal.tendsto _).comp ((sigma_tendsto_2 t).min tendsto_const_nhds))
        (constant_seq_converges X)) (hQ t)
  · exact le_of_tendsto_val (Eventually.of_forall fun k => R.upper _ (unitary_from_special t k).2 (h.trans (unitary_from_special t k).1.le))
      (h_all_evals_vanish t) (fun m _ => collinear_smul_right (h_vanish _ (unitary_from_special t m).2) _)
      (fun _ _ => (reflexive_bounded_linear_combination_extremality X).smul _ _) (hQ t)
      (lim_smul ((continuous_real_toNNReal.tendsto _).comp ((sigma_tendsto_2 t).const_mul _)) (constant_seq_converges X))
  refine tendsto_order.2 ⟨fun b hb => eventually_nhdsWithin_of_forall fun t' ht' =>
    hb.trans_le (hmono ht'), fun b hb => ?_⟩
  obtain ⟨k, hk⟩ := ((h_k_exists_2 t).tendsto_inner_diag.eventually (gt_mem_nhds hb)).exists
  filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (unitary_from_special t k).1)] with t' ht'
  exact (hK t' _ (unitary_from_special t k).2 ht').trans_lt hk
end approximation_data_structure_inner_product_convergence

end entropy_decomposition_determinant.probabilistic_independence_bounds.inner_product_convergence
