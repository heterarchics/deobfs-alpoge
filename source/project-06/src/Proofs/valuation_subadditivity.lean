module

public import Proofs.prime_factor_valuation
import Proofs.degree_truncation_shift

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section

namespace entropy_decomposition_determinant
open normed_smul_metric_space

theorem entropy_structure.valuation_subadditivity_bound {A : adelic_structure} (d : entropy_structure A) {ι : Type} [Fintype ι] {s : ι → Finset Nat.Primes}
    (hs : Pairwise fun a a' => Disjoint (s a) (s a')) (n : ι → ∀ ℓ, A.X ℓ) (hn : ∀ a ℓ, (A.pl ℓ).atom_2 (n a ℓ) = 0)
    {y z : A.M.F} {ρ : ℕ} (successor_x : A.finite_step_range_condition y) (cubic_polynomial_log_height_main_inequality : A.finite_step_range_condition z) (hy : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y ρ) (hz : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations z ρ) :
    d.joint_deficiency y z ≤ d.D y + d.D z - d.D (y ⊞₂ z) - ∑ a,
      (∑ ℓ ∈ s a, Real.log ℓ * (A.pl ℓ).b y (n a ℓ) + ∑ ℓ ∈ s a, Real.log ℓ * (A.pl ℓ).b z (n a ℓ) -
        ∑ ℓ ∈ s a, Real.log ℓ * (A.pl ℓ).b (y ⊞₂ z) (n a ℓ)) := by
  classical
  have my := bounded_iff.2 hy
  have substitution_preserves_property := bounded_iff.2 hz
  have part := (d.summable_log_times one_pos successor_x cubic_polynomial_log_height_main_inequality my substitution_preserves_property).sum_le_tsum (Finset.univ.biUnion s) fun ℓ _ =>
    mul_nonneg (Real.log_natCast_nonneg _) (adelic_structure.nonneg_three_step_matrix_construction_2 ℓ y z)
  rw [Finset.sum_biUnion fun a _ a' _ ne => hs ne] at part
  refine sub_le_sub_left (le_trans (Finset.sum_le_sum fun a _ => ?_) part) _
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun ℓ _ => ?_
  rw [← mul_add, ← mul_sub]
  exact mul_le_mul_of_nonneg_left (by linarith [d.bilinear_bound_sum one_pos successor_x cubic_polynomial_log_height_main_inequality my substitution_preserves_property ℓ (n a ℓ) (hn a ℓ)])
    (Real.log_natCast_nonneg _)

namespace measure_minkowski_constructions

def place_type_measure_minkowski_constructions.prime_count_in_range : place_type_measure_minkowski_constructions → ℕ → Finset Nat.Primes
  | .fin u, i => mirror_pair_structure.support_function_set (u i)
  | .inf _, _ => ∅
def place_type_measure_minkowski_constructions.finite_indicator : place_type_measure_minkowski_constructions → ℝ
  | .fin _ => 1
  | .inf _ => 0

theorem place_type_measure_minkowski_constructions.places_are_coprime.coprime_prime_factors_disjoint {R : ultrafilter_growth_data} : ∀ {𝔭 𝔮 : place_type_measure_minkowski_constructions}, 𝔭.places_are_coprime R 𝔮 →
    ∀ᶠ i in (R.U : Filter ℕ), Disjoint (𝔭.prime_count_in_range i) (𝔮.prime_count_in_range i)
  | .fin _, .fin _, h => Filter.Eventually.mono h fun _ hi => Finset.disjoint_left.2 fun _ h₁ h₂ =>
      Finset.disjoint_left.1 hi.disjoint_primeFactors (mirror_pair_structure.prime_in_set_iff_prime_factor.1 h₁) (mirror_pair_structure.prime_in_set_iff_prime_factor.1 h₂)
  | .fin _, .inf _, _ => .of_forall fun _ => Finset.disjoint_empty_right _
  | .inf _, .fin _, _ => .of_forall fun _ => Finset.disjoint_empty_left _
  | .inf _, .inf _, h => h.elim

namespace mirror_pair_structure
variable {R : ultrafilter_growth_data} (S : mirror_pair_structure R)

theorem tendsto_log_sum_convergence : ∀ {𝔭 : place_type_measure_minkowski_constructions}, 𝔭.valid_encoding_structure_conditional_midpoint_protocol R → ∀ p : (S.eval_sparse_power_series 𝔭).B, ∃ n : S.family_of_points,
    (∀ i ℓ, (S.A.pl ℓ).atom_2 (n i ℓ) = 0) ∧ ∀ (x : S.X) y, S.homogeneous_eval_membership_relation y x.1 → Tendsto (fun i =>
      (∑ ℓ ∈ 𝔭.prime_count_in_range i, Real.log ℓ * (S.A.pl ℓ).b (y i) (n i ℓ)) / ((S.lam i : ℝ) ^ 2 * R.J i))
      (R.U : Filter ℕ) (𝓝 (𝔭.finite_indicator * (𝔭.depth R * (S.eval_sparse_power_series 𝔭).eval_right_branch x p)))
  | .fin u, h, p => by
    obtain ⟨n, hn, rfl⟩ := (S.finite_case_property h).surj p
    refine ⟨n, hn.1, fun x y hy => ?_⟩
    rw [place_type_measure_minkowski_constructions.finite_indicator, one_mul]
    exact S.replace_J_with_log_u h ((S.finite_case_property h).tendsto_condition x y n hy hn)
  | .inf u, _, p => ⟨fun _ _ => chain_of_boxes.o, fun _ ℓ => (S.A.pl ℓ).rank_of_zero_is_zero, fun x y _ => by simp [place_type_measure_minkowski_constructions.prime_count_in_range, place_type_measure_minkowski_constructions.finite_indicator]⟩

variable {S} {x z : S.X} {y y' : ℕ → S.A.M.F} {c : ℕ} {E : ℕ → ℝ} {e : ℝ}

theorem limit_error_nonneg (hy : S.homogeneous_eval_membership_relation y x.1) (hy' : S.homogeneous_eval_membership_relation y' z.1) (hc : 1 ≤ c)
    (int : ∀ i, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (y i) (c * S.lam i)) (pair_snd_has_int_bound : ∀ i, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (y' i) (c * S.lam i))
    (hE : ∀ᶠ i in (R.U : Filter ℕ), S.d.joint_deficiency (y i) (y' i) ≤ E i)
    (he : Tendsto (fun i => E i / ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ) (𝓝 e)) : 0 ≤ e := by
  have small : Tendsto (fun i => -(2 * S.c₀ * c ^ 2) / R.J i) (R.U : Filter ℕ) (𝓝 0) :=
    tendsto_const_nhds.div_atTop R.ultrafilter_J_tendsto_atTop
  refine le_of_tendsto_of_tendsto small he ?_
  filter_upwards [hE, S.lam_and_J_eventually_ge_one] with i hi ⟨h₁, h₂⟩
  have hc' : (1 : ℝ) ≤ c := by exact_mod_cast hc
  have hρ : (1 : ℝ) ≤ (c * S.lam i : ℕ) := by push_cast; nlinarith
  have box := S.hA.box _ _ 1 _ one_pos hρ (hy.1.fin i) (hy'.1.fin i) (bounded_iff.2 (int i))
    (bounded_iff.2 (pair_snd_has_int_bound i))
  push_cast at box hρ
  have log : Real.log (2 * (c * S.lam i) / 1) ≤ 2 * (c * S.lam i) := by
    rw [div_one]; exact (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have error_term_def := mul_le_mul_of_nonneg_left log (mul_nonneg S.hA.nonneg (zero_le_one.trans hρ))
  rw [← mul_div_mul_left _ (R.J i) (by positivity : (S.lam i : ℝ) ^ 2 ≠ 0)]
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

theorem subadditivity_bound_by_error {𝔭 : place_type_measure_minkowski_constructions} (h : 𝔭.valid_encoding_structure_conditional_midpoint_protocol R) {u} (hu : 𝔭 = .inf u) (p : (S.eval_sparse_power_series 𝔭).B)
    (hy : S.homogeneous_eval_membership_relation y x.1) (hy' : S.homogeneous_eval_membership_relation y' z.1)
    (int : ∀ i, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (y i) (c * S.lam i)) (pair_snd_has_int_bound : ∀ i, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (y' i) (c * S.lam i))
    (hE : ∀ᶠ i in (R.U : Filter ℕ), S.d.joint_deficiency (y i) (y' i) ≤ E i)
    (he : Tendsto (fun i => E i / ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ) (𝓝 e)) :
    𝔭.depth R * ((S.eval_sparse_power_series 𝔭).eval_right_branch x p + (S.eval_sparse_power_series 𝔭).eval_right_branch z p - (S.eval_sparse_power_series 𝔭).eval_right_branch (x ⊞ z) p) ≤ e := by
  have hd := h.2.2 u hu
  rw [← le_div_iff₀' hd]
  refine le_of_forall_gt_imp_ge_of_dense fun e' coroot_commutes_with_other_e => ?_
  have ev := (S.replace_log_u_with_J h hd he).eventually_lt_const coroot_commutes_with_other_e
  subst hu
  have col := (S.infinite_case_property h).col x z y y' c e' hy hy' ?_ p
  · linarith
  filter_upwards [hE, ev, h.log_u_eventually_positive_measure_minkowski_constructions_2, S.lam_and_J_eventually_ge_one] with i hi lt pos ⟨h₁, _⟩
  exact ⟨int i, pair_snd_has_int_bound i, hi.trans ((div_lt_iff₀ (by positivity)).1 lt).le⟩

theorem pairwise_sum_inequality {ι : Type} [Fintype ι] {𝔭 : ι → place_type_measure_minkowski_constructions} (hd : Pairwise fun a a' => (𝔭 a).places_are_coprime R (𝔭 a'))
    (f : ι → ℝ) {e : ℝ} (h₀ : 0 ≤ e) (h₁ : ∀ a u, 𝔭 a = .inf u → f a ≤ e) :
    ∑ a, f a ≤ e + ∑ a, (𝔭 a).finite_indicator * f a := by
  rw [← sub_le_iff_le_add, ← Finset.sum_sub_distrib]
  by_cases real : ∃ a u, 𝔭 a = .inf u
  · obtain ⟨a, u, ha⟩ := real
    rw [Finset.sum_eq_single a (fun a' _ ne => ?_) (by simp), ha, place_type_measure_minkowski_constructions.finite_indicator, zero_mul, sub_zero]
    · exact h₁ a u ha
    have : (𝔭 a').places_are_coprime R (𝔭 a) := hd ne
    rw [ha] at this
    cases e' : 𝔭 a' with
    | fin _ => rw [place_type_measure_minkowski_constructions.finite_indicator, one_mul, sub_self]
    | inf _ => rw [e'] at this; exact this.elim
  · refine (Finset.sum_eq_zero fun a _ => ?_).trans_le h₀
    cases e' : 𝔭 a with
    | fin _ => rw [place_type_measure_minkowski_constructions.finite_indicator, one_mul, sub_self]
    | inf u => exact absurd ⟨a, u, e'⟩ real

variable {ι : Type} [Fintype ι] {𝔭 : ι → place_type_measure_minkowski_constructions} (h : ∀ a, (𝔭 a).valid_encoding_structure_conditional_midpoint_protocol R)
  (hd : Pairwise fun a a' => (𝔭 a).places_are_coprime R (𝔭 a')) (p : ∀ a, (S.eval_sparse_power_series (𝔭 a)).B)
include h hd

theorem depth_weighted_subadditivity_bounded {a₀ : ℝ≥0} (hx : x ∈ S.cauchy_bounded_distance a₀) (hz : z ∈ S.cauchy_bounded_distance a₀) :
    ∑ a, (𝔭 a).depth R * ((S.eval_sparse_power_series _).eval_right_branch x (p a) + (S.eval_sparse_power_series _).eval_right_branch z (p a) - (S.eval_sparse_power_series _).eval_right_branch (x ⊞ z) (p a)) ≤
      S.D x + S.D z - S.D (x ⊞ z) := by
  have hc : a₀ ≤ (⌈a₀⌉₊ + 1 : ℕ) := (Nat.le_ceil a₀).trans (Nat.cast_le.2 (Nat.le_succ _))
  obtain ⟨y, hy, ht, int⟩ := exists_approximation_bounded hx hc
  obtain ⟨y', hy', ht', pair_snd_has_int_bound⟩ := exists_approximation_bounded hz hc
  have hw : S.homogeneous_eval_membership_relation (fun i => y i ⊞₂ y' i) (x ⊞ z).1 := (hy.box hy').1
  choose n atom_2 lim using fun a => S.tendsto_log_sum_convergence (h a) (p a)
  have disjoint_spans_preserved : ∀ᶠ i in (R.U : Filter ℕ), Pairwise fun a a' => Disjoint ((𝔭 a).prime_count_in_range i) ((𝔭 a').prime_count_in_range i) :=
    eventually_all.2 fun a => eventually_all.2 fun a' => eventually_all.2 fun ne => (hd ne).coprime_prime_factors_disjoint
  have hE := disjoint_spans_preserved.mono fun i hi =>
    S.d.valuation_subadditivity_bound hi (fun a => n a i) (fun a => atom_2 a i) (hy.1.fin i) (hy'.1.fin i) (int i) (pair_snd_has_int_bound i)
  have he := ((((good_sequence_properties.ht_well_defined_and_nonneg hy.1).1.add (good_sequence_properties.ht_well_defined_and_nonneg hy'.1).1).sub (good_sequence_properties.ht_well_defined_and_nonneg hw.1).1).sub
    (tendsto_finsetSum Finset.univ fun a _ => ((lim a x y hy).add (lim a z y' hy')).sub (lim a _ _ hw)))
  simp only [← add_div, ← sub_div, ← Finset.sum_div, ← mul_add, ← mul_sub] at he
  have main := pairwise_sum_inequality hd _ (limit_error_nonneg hy hy' (Nat.le_add_left _ _) int pair_snd_has_int_bound hE he)
    fun a u ha => subadditivity_bound_by_error (h a) ha (p a) hy hy' int pair_snd_has_int_bound hE he
  linarith [S.depth_bounded_by_height hw]

theorem general_subadditivity_bound (x z : S.X) :
    ∑ a, (𝔭 a).depth R * ((S.eval_sparse_power_series _).eval_right_branch x (p a) + (S.eval_sparse_power_series _).eval_right_branch z (p a) - (S.eval_sparse_power_series _).eval_right_branch (x ⊞ z) (p a)) ≤
      S.D x + S.D z - S.D (x ⊞ z) := by
  have box : Tendsto (fun A => S.is_unit_dilation A x ⊞ S.is_unit_dilation A z) atTop (𝓝 (x ⊞ z)) :=
    (normed_lattice_class.infop_continuous.tendsto (x, z)).comp (f := fun A => (S.is_unit_dilation A x, S.is_unit_dilation A z))
      ((S.flow_tendsto_to_point x).prodMk_nhds (S.flow_tendsto_to_point z))
  have lim := tendsto_finsetSum Finset.univ fun a _ =>
    ((((S.f_is_additive (h a)).continuous_in_both_args (S.flow_tendsto_to_point x) (tendsto_const_nhds (x := p a))).add
      ((S.f_is_additive (h a)).continuous_in_both_args (S.flow_tendsto_to_point z) (tendsto_const_nhds (x := p a)))).sub
      ((S.f_is_additive (h a)).continuous_in_both_args box (tendsto_const_nhds (x := p a)))).const_mul ((𝔭 a).depth R)
  rw [le_sub_comm]
  refine le_of_forall_lt_imp_le_of_dense fun r hr => ?_
  rw [le_sub_comm]
  refine le_of_tendsto lim ?_
  filter_upwards [box.eventually (S.depth_lower_semicontinuous _ r hr)] with A hA
  linarith [depth_weighted_subadditivity_bounded h hd p (in_ball_2a A x) (in_ball_2a A z), S.depth_truncation_nonincreasing A x, S.depth_truncation_nonincreasing A z]

end mirror_pair_structure
end measure_minkowski_constructions
end entropy_decomposition_determinant
