module

public import Proofs.limit_upper_convergence
public import Proofs.degree_truncation_shift
public import Proofs.step_function_boundedness
public import Proofs.lattice_norm_construction

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space
namespace lattice_data
open adelic_structure
variable {A : adelic_structure} {σ : divergence_data} {d : entropy_structure A} (R : (filtration_matroid d σ).Real)
  {𝔏 : Type} [valued_complete_lattice 𝔏] (𝔘 : valued_complete_lattice.ultrafilter_limit_structure_matroid_filtration_valuation σ.𝒰 (fun _ => A.M.Sub Unit) 𝔏)

theorem sub_unit_bound_at_most_one (A : adelic_structure) (_J : ℕ) : top_val (A.M.Sub Unit) ≤ 1 := A.mass.le
def mk_word (lam : ℕ → ℕ) (y : ℕ → A.M.F) : step_function_structure_entropy_decomposition_determinant 𝔏 :=
  (𝔘.exists_g_matching_F_H 1 (sub_unit_bound_at_most_one A)).choose fun J => (lam J : ℝ≥0)⁻¹ • y J

structure tendsto_cubic_bound (σ : divergence_data) (lam : ℕ → ℕ) : Prop where
  analytic_vanishing_tendsto : Tendsto lam σ.𝒰 atTop
  le : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ), (lam J : ℝ) ^ 3 ≤ c * σ.u J

variable {lam : ℕ → ℕ} {c : ℕ} {y z : ℕ → A.M.F}
theorem tendsto_cubic_bound.ne_zero_of_equiv (hl : tendsto_cubic_bound σ lam) : ∀ᶠ J in (σ.𝒰 : Filter ℕ), lam J ≠ 0 := hl.analytic_vanishing_tendsto.eventually_ne_atTop 0

private theorem limit_additivity_and_step_formula (hy : A.cubic_dominated lam c y) (hz : A.cubic_dominated lam c z) :
    inner_product_form (mk_word 𝔘 lam y) (mk_word 𝔘 lam z) = ultrafilter_limit_ennreal σ.𝒰 (fun J => inner_product_form ((lam J : ℝ≥0)⁻¹ • y J) ((lam J : ℝ≥0)⁻¹ • z J)) ∧
      (𝔘.exists_g_matching_F_H 1 (sub_unit_bound_at_most_one A)).choose (fun J => (lam J : ℝ≥0)⁻¹ • y J ⊞₂ (lam J : ℝ≥0)⁻¹ • z J) =
        mk_word 𝔘 lam y ⊞₂ mk_word 𝔘 lam z ∧
      ∀ a, (mk_word 𝔘 lam y).step a = ⨅ b ∈ Set.Iio a, 𝔘.cls fun J => ((lam J : ℝ≥0)⁻¹ • y J).step b :=
  (𝔘.exists_g_matching_F_H 1 (sub_unit_bound_at_most_one A)).choose_spec _ _ fun ε hε => ⟨c, .of_forall fun J => by
    rw [step_function_structure_entropy_decomposition_determinant.bounded_support_step.scale_by_idempotent (hy.exists_bounded J), step_function_structure_entropy_decomposition_determinant.bounded_support_step.scale_by_idempotent (hz.exists_bounded J), dist_self, dist_self]
    exact ⟨hε.le, hε.le⟩⟩

theorem limit_step_equality (hl : tendsto_cubic_bound σ lam) (hy : A.cubic_dominated lam c y) (β : ℝ) :
    (mk_word 𝔘 lam y).step β = ⨅ b ∈ Set.Iio β, 𝔘.cls fun J => (y J).step (b * lam J) := by
  rw [(limit_additivity_and_step_formula 𝔘 hy hy).2.2]
  exact iInf_congr fun b => iInf_congr fun _ =>
    𝔘.mk_word_eq_of_eq (hl.ne_zero_of_equiv.mono fun J left_kernel_of_one_minus_eps => step_function_structure_entropy_decomposition_determinant.step_smul_commute left_kernel_of_one_minus_eps _ _)
theorem step_le_of_ratio_limit_le (hl : tendsto_cubic_bound σ lam) (hy : A.cubic_dominated lam c y) {b β : ℝ} (h : b < β) :
    (mk_word 𝔘 lam y).step β ≤ 𝔘.cls fun J => (y J).step (b * lam J) :=
  (limit_step_equality 𝔘 hl hy β).le.trans (iInf₂_le b h)
theorem step_function_limit_upper_bound (hl : tendsto_cubic_bound σ lam) (hy : A.cubic_dominated lam c y) (β : ℝ) :
    (𝔘.cls fun J => (y J).step (β * lam J)) ≤ (mk_word 𝔘 lam y).step β := by
  rw [limit_step_equality 𝔘 hl hy]
  exact le_iInf₂ fun _ hb => OrderHomClass.mono 𝔘.cls fun J =>
    (y J).anti (mul_le_mul_of_nonneg_right (le_of_lt hb) (lam J).cast_nonneg)
theorem limit_has_property (hl : tendsto_cubic_bound σ lam) (hy : A.cubic_dominated lam c y) : (mk_word 𝔘 lam y).bounded_support_step c where
  low a ha := by
    refine top_le_iff.1 (𝔘.cls_top_eq_top.ge.trans (le_trans (𝔘.mk_word_eq_of_eq ?_).le (step_function_limit_upper_bound 𝔘 hl hy a)))
    filter_upwards [hl.ne_zero_of_equiv] with J left_kernel_of_one_minus_eps
    rw [← step_function_structure_entropy_decomposition_determinant.step_smul_commute left_kernel_of_one_minus_eps, (hy.exists_bounded J).low a ha, Pi.top_apply]
  high a ha := by
    obtain ⟨b, h₁, h₂⟩ := exists_between ha
    refine le_bot_iff.1 ((step_le_of_ratio_limit_le 𝔘 hl hy h₂).trans ((𝔘.mk_word_eq_of_eq ?_).trans 𝔘.cls_bot_eq_bot).le)
    filter_upwards [hl.ne_zero_of_equiv] with J left_kernel_of_one_minus_eps
    rw [← step_function_structure_entropy_decomposition_determinant.step_smul_commute left_kernel_of_one_minus_eps, (hy.exists_bounded J).high b h₁, Pi.bot_apply]
theorem inner_product_limit_convergence (hl : tendsto_cubic_bound σ lam) (hy : A.cubic_dominated lam c y) (hz : A.cubic_dominated lam c z) :
    Tendsto (fun J => inner_product_form (y J) (z J) / (lam J : ℝ) ^ 2) σ.𝒰 (𝓝 (inner_product_form (mk_word 𝔘 lam y) (mk_word 𝔘 lam z))) := by
  have bound : ∀ J, |inner_product_form ((lam J : ℝ≥0)⁻¹ • y J) ((lam J : ℝ≥0)⁻¹ • z J)| ≤ c * c := fun J =>
    (inner_le_norm_mul_norm_normed_cone_structure_2 _ _).trans (mul_le_mul ((hy.exists_bounded J).bounded_z_le_R c.cast_nonneg (sub_unit_bound_at_most_one A J))
      ((hz.exists_bounded J).bounded_z_le_R c.cast_nonneg (sub_unit_bound_at_most_one A J)) (norm_nonneg_normed_cone_structure_2 _) c.cast_nonneg)
  rw [(limit_additivity_and_step_formula 𝔘 hy hz).1]
  refine (ultrafilter_limit_tendsto_ultrafilter_limit_completeness σ.𝒰 (.of_forall bound)).congr' (hl.ne_zero_of_equiv.mono fun J _ => ?_)
  simp only [smul_distance_invariant, NNReal.coe_inv, NNReal.coe_natCast]
  ring
private theorem limit_const_is_const_one (hl : tendsto_cubic_bound σ lam) : (mk_word 𝔘 lam fun J => (step_function_structure_entropy_decomposition_determinant.const (lam J) : A.M.F)) = step_function_structure_entropy_decomposition_determinant.const 1 := by
  have hy := cubic_dominated.const A lam
  ext β
  rcases le_or_gt β 1 with h | h
  · rw [step_function_structure_entropy_decomposition_determinant.const_step_eq_top_le h]
    refine top_le_iff.1 (𝔘.cls_top_eq_top.ge.trans (le_trans (congrArg _ (funext fun J => ?_)).ge (step_function_limit_upper_bound 𝔘 hl hy β)))
    exact step_function_structure_entropy_decomposition_determinant.const_step_eq_top_le (mul_le_of_le_one_left (lam J).cast_nonneg h)
  · rw [step_function_structure_entropy_decomposition_determinant.const_step_eq_bot_gt h, (limit_has_property 𝔘 hl hy).high β (by simpa using h)]
theorem limit_convergence_lattice_data_construction (hl : tendsto_cubic_bound σ lam) (hy : A.cubic_dominated lam c y) :
    Tendsto (fun J => (y J).step_mean / lam J) σ.𝒰 (𝓝 (mk_word 𝔘 lam y).step_mean) := by
  have lim := inner_product_limit_convergence 𝔘 hl ((cubic_dominated.const A lam).weight_dominate (Nat.le_add_left 1 c)) (hy.weight_dominate (Nat.le_add_right c 1))
  rw [limit_const_is_const_one 𝔘 hl, step_function_structure_entropy_decomposition_determinant.pairing_const_left, one_mul] at lim
  refine lim.congr' (hl.ne_zero_of_equiv.mono fun J left_kernel_of_one_minus_eps => ?_)
  simp only [step_function_structure_entropy_decomposition_determinant.pairing_const_left]
  field_simp
theorem limit_preserves_binary_op (hl : tendsto_cubic_bound σ lam) (hy : A.cubic_dominated lam c y) (hz : A.cubic_dominated lam c z) :
    mk_word 𝔘 lam (fun J => y J ⊞₂ z J) = mk_word 𝔘 lam y ⊞₂ mk_word 𝔘 lam z := by
  have _ := hl
  rw [← (limit_additivity_and_step_formula 𝔘 hy hz).2.1, mk_word]
  simp only [smul_sup_2]
theorem scaled_dist_limit_convergence (hl : tendsto_cubic_bound σ lam) (hy : A.cubic_dominated lam c y) (hz : A.cubic_dominated lam c z) (ξ : ℝ≥0) :
    Tendsto (fun J => dist (ξ • y J) (z J) / lam J) σ.𝒰 (𝓝 (dist (ξ • mk_word 𝔘 lam y) (mk_word 𝔘 lam z))) := by
  have expand : ∀ {L : Type} [valued_complete_lattice L] (a b : step_function_structure_entropy_decomposition_determinant L), dist (ξ • a) b ^ 2 = ξ ^ 2 * inner_product_form a a + inner_product_form b b - 2 * ξ * inner_product_form a b :=
    fun a b => by rw [dist_sq_formula_geodesic_square_embedding, norm_smul_normed_cone_structure, bregman_smul_left, dist_self_eq_norm_sq, dist_self_eq_norm_sq]; ring
  have lim := ((((inner_product_limit_convergence 𝔘 hl hy hy).const_mul ((ξ : ℝ) ^ 2)).add (inner_product_limit_convergence 𝔘 hl hz hz)).sub
    ((inner_product_limit_convergence 𝔘 hl hy hz).const_mul (2 * (ξ : ℝ)))).sqrt
  rw [← expand, Real.sqrt_sq dist_nonneg] at lim
  refine lim.congr fun J => ?_
  rw [← Real.sqrt_sq (div_nonneg dist_nonneg (lam J).cast_nonneg), div_pow, expand]
  congr 1
  ring
theorem step_function_compatibility_with_action (hl : tendsto_cubic_bound σ lam) (hy : A.cubic_dominated lam c y) (g : ℕ → exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) {γ₀ : 𝔏 → 𝔏}
    (h : ∀ S, γ₀ (𝔘.cls S) = 𝔘.cls fun J => (A.act.hom (g J)).app Unit (S J)) (β : ℝ) :
    (mk_word 𝔘 lam fun J => A.toadmissible_structure_entropy_decomposition_determinant.map_scalar_mult (g J) (y J)).step β = γ₀ ((mk_word 𝔘 lam y).step β) := by
  obtain ⟨γ, hγ, realized_L_lipschitz⟩ := 𝔘.exists_map_indexed 𝔘 (fun J => (A.act.hom (g J)).app Unit) 1 (.of_forall fun J =>
    ⟨fun _ _ => (A.act.hom (g J)).mono, fun a b _ => by simp only [finite_strict_complete_distance.val_unfold, A.log_bound_invariant, one_mul, le_refl]⟩)
  obtain rfl : γ₀ = γ := funext fun S => by
    obtain ⟨S, rfl⟩ := 𝔘.surj S
    rw [h, hγ]
  have anti : Antitone fun b : Set.Iio β => 𝔘.cls fun J => (y J).step (b * lam J) := fun _ _ hb =>
    OrderHomClass.mono 𝔘.cls fun J => (y J).anti (mul_le_mul_of_nonneg_right hb (lam J).cast_nonneg)
  rw [limit_step_equality 𝔘 hl hy, limit_step_equality 𝔘 hl (hy.map_scalar_mult g), iInf_subtype', iInf_subtype',
    valued_complete_lattice.lipschitz_monotone_commutes_iInf_public γ.mono realized_L_lipschitz anti.directed_ge]
  exact iInf_congr fun b => (hγ _).symm

theorem bounded_sequence_has_property_A {r : ℕ → ℕ} (hy : ∀ J, A.finite_step_range_condition (y J) ∧ matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (y J) (r J) ∧ r J ≤ c * lam J) :
    A.cubic_dominated lam c y := fun J => ⟨(hy J).1, (hy J).2.1.weight_dominate (hy J).2.2⟩
theorem log_scaled_convergence (hl : tendsto_cubic_bound σ lam) (hz : A.cubic_dominated lam c z) {x : ℕ → ℚ} {ξ : ℝ≥0}
    (hx : Tendsto (fun J => lam J * Real.log |(x J : ℝ)| / σ.u J) σ.𝒰 (𝓝 ξ)) :
    Tendsto (fun J => (z J).step_mean * Real.log |(x J : ℝ)| / σ.u J) σ.𝒰 (𝓝 (ξ • mk_word 𝔘 lam z).step_mean) := by
  rw [step_function_structure_entropy_decomposition_determinant.mass_smul]
  refine (hx.mul (limit_convergence_lattice_data_construction 𝔘 hl hz)).congr' (hl.ne_zero_of_equiv.mono fun J left_kernel_of_one_minus_eps => ?_)
  field_simp

theorem hyperfilter_extension_nonempty (hl : tendsto_cubic_bound σ lam) {r : ℕ → ℕ} {x : ℕ → ℚ} {ξ : ℝ≥0}
    (hz : ∀ J, A.finite_step_range_condition (z J) ∧ matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (z J) (r J) ∧ r J ≤ c * lam J ∧ 1 ≤ |x J|)
    (hx : Tendsto (fun J => lam J * Real.log |(x J : ℝ)| / σ.u J) σ.𝒰 (𝓝 ξ)) :
    ∃ l : lattice_data A σ, l.is_below_scaled_zero ∧ R.U l = ((eval_sparse_power_series R 𝔘).step_function_map (ξ • mk_word 𝔘 lam z)).pt.1 ∧
      ∀ J U, A.sub_module_closure_inductive U →
        d.entropy_with_trivial_index (l.S J) (l.t J) U = d.entropy_with_trivial_index (step_submodule_from_function (z J) (r J)) (power_matrix_unit_fin (x J) (r J)) U := by
  have T : construction_data_lattice_data_construction σ lam c z r x ξ :=
    ⟨hl.le, fun J => (hz J).1, fun J => (hz J).2.1, fun J => (hz J).2.2.1, fun J => (hz J).2.2.2, hx⟩
  have hs : A.cubic_dominated lam c z := bounded_sequence_has_property_A fun J => ⟨T.fin J, T.int J, T.range J⟩
  refine ⟨T.singleton_submodule, T.main_construction_nontrivial, ?_, fun _ _ _ => rfl⟩
  have mem := (T.main_construction_nontrivial.U R).1
  have submodule_map_transfer := fun S => ((eval_sparse_power_series R 𝔘).pure S).1
  have low : ∀ b b', b' < b →
      R.C.power_2 (-(ξ * b')) ((eval_sparse_power_series R 𝔘).map_stab ((mk_word 𝔘 lam z).step b)) ≤ R.U T.singleton_submodule := fun b b' hb => by
    have word := fun J => (T.fin J).2 (b' * lam J)
    refine ((ring_like_structure_on_relation.shift_le_iff _ (submodule_map_transfer _) (submodule_map_transfer _)).2 ((eval_sparse_power_series R 𝔘).map_stab.mono (step_le_of_ratio_limit_le 𝔘 hl hs hb))).trans ?_
    rw [evaluation_eq_U R 𝔘 _ word]
    exact (R.shift_power_identity _ _).ge.trans (R.mono (T.step_bound_linear b' word fun _ => le_rfl))
  have le : ((eval_sparse_power_series R 𝔘).step_function_map (ξ • mk_word 𝔘 lam z)).pt.1 ≤ R.U T.singleton_submodule := by
    refine (eval_sparse_power_series R 𝔘).exists_large_M_bound ((limit_has_property 𝔘 hl hs).smul ξ) mem fun β => ?_
    rcases eq_or_ne ξ 0 with rfl | hξ
    · rw [normed_smul_metric_space.zero_smul_eq_zero_normed_cone_structure_2, step_function_structure_entropy_decomposition_determinant.zero_step_eq_ite]
      split_ifs with hβ
      · have := low (-c) (-c - 1) (sub_one_lt _)
        rw [(limit_has_property 𝔘 hl hs).low _ le_rfl] at this
        exact (ring_like_structure_on_relation.shift_antitone_in_t (by simpa using hβ) (submodule_map_transfer _)).trans this
      · rw [theory_with_continuous_lub.lattice_map_bot_is_bot, ring_like_structure_on_relation.shift_bot_x]
        exact bot_le
    · have pos : (0 : ℝ) < ξ := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hξ)
      refine ring_like_structure_on_relation.approximation_from_below mem fun ε hε => ?_
      have := low (β / ξ) ((β - ε) / ξ) (by gcongr; linarith)
      rw [mul_div_cancel₀ _ pos.ne'] at this
      rw [step_function_structure_entropy_decomposition_determinant.smul_step_eq_step_div hξ, show -β = -ε + -(β - ε) by ring, ring_like_structure_on_relation.power_additive_equiv _ _ (submodule_map_transfer _)]
      exact (ring_like_structure_on_relation.shift_le_iff _ (R.C.power_in_span _ _ (submodule_map_transfer _)) (R.mem _)).2 this
  refine (ring_like_structure_on_relation.antisymmetry_via_relation ((eval_sparse_power_series R 𝔘).step_function_map _).pt.2 mem le ?_).symm
  exact (T.lower_bound_on_limit R (log_scaled_convergence 𝔘 hl hs hx)).trans ((eval_sparse_power_series R 𝔘).inverse_of_embedding_continuous_lub_embedding _).ge
theorem divisor_distance_limit_convergence {l : lattice_data A σ} (h : l.is_below_scaled_zero) (U : ℕ → A.M.Sub Unit) (hU : ∀ J, A.sub_module_closure_inductive (U J)) :
    Tendsto (fun J => d.entropy_with_trivial_index (l.S J) (l.t J) (U J) / σ.u J) σ.𝒰 (𝓝 (R.C.limit_under_at_top_def (R.U (sub_2 U hU)) (R.U l))) := by
  obtain ⟨mem, ⟨φ₀, hφ₀⟩, atom_2⟩ := h.U R
  obtain ⟨pure, rk⟩ := limit_upper_exists_and_converges R U hU
  obtain ⟨C, hC⟩ := l.norm
  obtain ⟨φ, h₀, h₁, h₂⟩ : ∃ φ, 0 ≤ φ ∧ φ₀ ≤ φ ∧ C ≤ φ := ⟨max 0 (max φ₀ C), by simp, by simp, by simp⟩
  have value := (ring_like_structure_on_relation.eval_sup_inf_decomposition pure mem φ).2
  rw [← ring_like_structure_on_relation.limit_equals_eval_when_contained pure mem (ring_like_structure_on_relation.main_estimates_and_descent.mono hφ₀ h₁).2, ring_like_structure_on_relation.sub_pow_unit_eq_id, mul_comm] at value
  have lim := (atom_2.sub (tendsto_normalized_matrix_expression R h hU φ)).add (rk.mul (σ.log_ratio_tends_to_exponent φ))
  have err := (((divergence_data.cubic_dominated_by_u_cubic_dominated_bounds.qexpansion_smul l.rank 2).add σ.constant_one_satisfies).over_u_tends_to_zero).const_mul 3
  rw [mul_zero] at err
  rw [value]
  refine lim.congr_dist (squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ err)
  filter_upwards [hC, h.eventually_full_submodule, σ.n_eventually_positive] with J left_kernel_of_one_minus_eps top hu
  have norm : matrix_bounded_by_entropy_decomposition_determinant (l.t J) (exp_approx_rational (σ.u J) φ) := fun k i => (left_kernel_of_one_minus_eps k i).trans <| by
    rw [exp_approx_rational, ite_eq_left h₀, Rat.cast_intCast]
    exact (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right h₂ hu.le)).trans (Int.le_ceil _)
  have h_distance_bound := d.distance_bound_with_log_correction (l.word J) top (hU J) (exp_approx_rational_is_positive (σ.u J) φ) norm
  rw [Fintype.card_fin] at h_distance_bound
  rw [Real.dist_eq, ← mul_div_assoc, ← mul_div_assoc, ← sub_div, ← add_div, ← sub_div, abs_div, abs_of_pos hu,
    abs_sub_comm]
  gcongr

section Sum
variable {v : theory_with_continuous_lub 𝔏} {n : v.T.tonorm_structure_entropy_decomposition_determinant.X} {φ : ℝ} {χ : ℕ → A.M.Sub Unit → ℝ}
  (lim : ∀ U : ℕ → A.M.Sub Unit, (∀ J, A.sub_module_closure_inductive (U J)) →
    Tendsto (fun J => χ J (U J)) σ.𝒰 (𝓝 (v.T.limit_under_at_top_def (v.map_stab (𝔘.cls U)) n.pt.1)))
include lim

theorem chi_step_lipschitz_bound (hy : ∀ J, A.finite_step_range_condition (y J)) (hb : v.T.main_estimates_and_descent n.pt.1 φ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ J in (σ.𝒰 : Filter ℕ), ∀ a b, a ≤ b → |χ J ((y J).step a) - χ J ((y J).step b)| ≤
      φ * (val ((y J).step a) - val ((y J).step b)) + ε := by
  have supremum_bound : ∀ J, ∃ a b, a ≤ b ∧ (|χ J ((y J).step a) - χ J ((y J).step b)| ≤
      φ * (val ((y J).step a) - val ((y J).step b)) + ε → ∀ a b, a ≤ b →
        |χ J ((y J).step a) - χ J ((y J).step b)| ≤ φ * (val ((y J).step a) - val ((y J).step b)) + ε) := fun J => by
    by_contra! h
    obtain ⟨-, a, b, hab, option_condition⟩ := h 0 0 le_rfl
    exact option_condition.not_ge (h a b hab).1
  choose a b hab supremum_bound using supremum_bound
  have left := ((lim _ fun J => (hy J).2 (a J)).sub (lim _ fun J => (hy J).2 (b J))).abs
  have right := (((𝔘.tendsto_val fun J => (y J).step (a J)).sub
    (𝔘.tendsto_val fun J => (y J).step (b J))).const_mul φ).add_const ε
  have lt := (v.eval_difference_bound hb
    (OrderHomClass.mono 𝔘.cls fun J => (y J).anti (hab J))).trans_lt (lt_add_of_pos_right _ hε)
  exact (left.eventually_lt right lt).mono fun J left_kernel_of_one_minus_eps => supremum_bound J left_kernel_of_one_minus_eps.le

theorem chi_integral_tendsto (hl : tendsto_cubic_bound σ lam) (hy : A.cubic_dominated lam c y) (hφ : 0 ≤ φ) (hb : v.T.main_estimates_and_descent n.pt.1 φ)
    (h0 : v.atom_2 n = 0) (bot : ∀ J, χ J ⊥ = 0) (top : ∀ J, χ J ⊤ = 0) :
    Tendsto (fun J => ∫ a, χ J (((lam J : ℝ≥0)⁻¹ • y J).step a)) σ.𝒰 (𝓝 (v.b (mk_word 𝔘 lam y) n)) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨K, hK, small⟩ := ((eventually_ge_atTop (c + 1)).and ((tendsto_const_div_atTop_nhds_zero_nat
    ((c + 1) * (2 * dist n chain_of_boxes.o + 2 * φ))).eventually_lt_const (show 0 < ε / 3 by positivity))).exists
  have hK' : (c : ℝ) + 1 ≤ K := by exact_mod_cast hK
  have k_positive : (0 : ℝ) < K := lt_of_lt_of_le (by positivity) hK'
  obtain ⟨δ, hδ, h_delta_eq_3⟩ : ∃ δ : ℝ, 0 < δ ∧ K * δ = c + 1 := ⟨(c + 1) / K, by positivity, by field_simp⟩
  have δ₁ : δ ≤ 1 := le_of_mul_le_mul_left (by rw [h_delta_eq_3, mul_one]; exact hK') k_positive
  rw [← h_delta_eq_3, mul_assoc, mul_div_cancel_left₀ _ k_positive.ne'] at small
  have of_target := v.riemann_sum_approximation_bound (limit_has_property 𝔘 hl hy) hδ hφ h0 hb
    (C := fun i => 𝔘.cls fun J => (y J).step (i * δ * lam J))
    (fun i => step_le_of_ratio_limit_le 𝔘 hl hy (by push_cast; linarith)) (fun i => step_function_limit_upper_bound 𝔘 hl hy _) (K := K) (by linarith)
  have fiber_sum_bound_chart_section_projection := (tendsto_finsetSum (Finset.Ioc (-(K : ℤ)) K) fun i _ =>
    lim _ fun J => (hy J).1.2 (i * δ * lam J)).const_mul δ
  have hη : 0 < ε / 3 / (2 * (c + 1)) := by positivity
  filter_upwards [Metric.tendsto_nhds.1 fiber_sum_bound_chart_section_projection (ε / 3) (by positivity), hl.ne_zero_of_equiv,
    chi_step_lipschitz_bound 𝔘 lim (fun J => (hy J).1.smul (lam J : ℝ≥0)⁻¹) hb hη] with J h₁ ne realized_L_lipschitz
  have h₂ := (hy.exists_bounded J).step_integral_approximation_bound ((hy J).1.smul _).1 hδ hφ (χ J) (bot J) (top J) realized_L_lipschitz (K := K)
    (by linarith)
  have e : δ * (2 * K * (ε / 3 / (2 * (c + 1)))) = ε / 3 := by rw [← h_delta_eq_3]; field_simp
  have m : top_val (A.M.Sub Unit) = 1 := A.mass
  simp only [step_function_structure_entropy_decomposition_determinant.step_smul_commute ne _ (_ * δ), m, mul_add δ, e] at h₂
  rw [Real.dist_eq, abs_lt] at h₁ ⊢
  rw [abs_le] at h₂ of_target
  constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2, of_target.1, of_target.2]
end Sum

theorem weighted_sum_tendsto_zero_lattice_data_construction_2 (hl : tendsto_cubic_bound σ lam) {r : ℕ → ℕ} (hr : ∀ J, r J ≤ c * lam J) {a : ℕ → ℝ}
    (ha : Tendsto (fun J => a J / σ.u J) σ.𝒰 (𝓝 0)) : Tendsto (fun J =>
      (∑ i ∈ Finset.Ioc (-(r J : ℤ)) (r J), finite_strict_complete_distance.log_cubed_bound ((y J).step i) * a J) / (lam J * σ.u J)) σ.𝒰 (𝓝 0) := by
  have lim := ha.abs.const_mul (2 * c : ℝ)
  rw [abs_zero, mul_zero] at lim
  refine squeeze_zero_norm' ?_ lim
  filter_upwards [hl.ne_zero_of_equiv] with J left_kernel_of_one_minus_eps
  have pos : (0 : ℝ) < lam J := by positivity
  have bound : ∑ i ∈ Finset.Ioc (-(r J : ℤ)) (r J), finite_strict_complete_distance.log_cubed_bound ((y J).step i) ≤ 2 * c * lam J := by
    refine (Finset.sum_le_card_nsmul _ _ 1 fun i _ => (valued_complete_lattice.val_le_top _).trans (sub_unit_bound_at_most_one A J)).trans ?_
    have := hr J
    rw [nsmul_eq_mul, mul_one, Int.card_Ioc, mul_assoc]
    exact_mod_cast (by omega : ((r J : ℤ) - -(r J : ℤ)).toNat ≤ 2 * (c * lam J))
  rw [← Finset.sum_mul, mul_div_mul_comm, Real.norm_eq_abs, abs_mul, abs_of_nonneg
    (div_nonneg (Finset.sum_nonneg fun i _ => finite_strict_complete_distance.rank_nonneg_matrix_rank_submodule _) pos.le)]
  exact mul_le_mul_of_nonneg_right ((div_le_iff₀ pos).2 bound) (abs_nonneg _)

theorem corrected_sum_tendsto_target_lattice_data_construction_2 (hl : tendsto_cubic_bound σ lam) {l : lattice_data A σ} (h : l.is_below_scaled_zero) {r : ℕ → ℕ}
    (hy : ∀ J, A.finite_step_range_condition (y J) ∧ matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (y J) (r J) ∧ r J ≤ c * lam J) (n : R.C.X)
    (hn : n.pt.1 = R.C.power_2 (R.C.tonorm_structure_entropy_decomposition_determinant.atom_2 (R.U l)) (R.U l)) {a : ℕ → ℝ}
    (ha : Tendsto (fun J => a J / σ.u J) σ.𝒰 (𝓝 (R.C.tonorm_structure_entropy_decomposition_determinant.atom_2 (R.U l)))) :
    Tendsto (fun J => (∑ i ∈ Finset.Ioc (-(r J : ℤ)) (r J), (d.entropy_with_trivial_index (l.S J) (l.t J) ((y J).step i) -
      finite_strict_complete_distance.log_cubed_bound ((y J).step i) * a J)) / (lam J * σ.u J)) σ.𝒰 (𝓝 ((eval_sparse_power_series R 𝔘).b (mk_word 𝔘 lam y) n)) := by
  obtain ⟨mem, ⟨φ, hφ⟩, atom_2⟩ := h.U R
  let χ : ℕ → A.M.Sub Unit → ℝ := fun J U =>
    (d.entropy_with_trivial_index (l.S J) (l.t J) U - finite_strict_complete_distance.log_cubed_bound U * d.entropy_adjusted_by_matrix (l.S J) (l.t J)) / σ.u J
  have bot : ∀ J, χ J ⊥ = 0 := fun J => by simp [χ, d.height_bottom_zero_height_and_prime_bounds_2 (l.word J), finite_strict_complete_distance.val_bot_eq_zero_matroid_filtration_valuation]
  have top : ∀ J, χ J ⊤ = 0 := fun J => by simp [χ, d.height_top_equals_height, show finite_strict_complete_distance.log_cubed_bound (⊤ : A.M.Sub Unit) = 1 from A.mass]
  have lim : ∀ U : ℕ → A.M.Sub Unit, (∀ J, A.sub_module_closure_inductive (U J)) →
      Tendsto (fun J => χ J (U J)) σ.𝒰 (𝓝 (R.C.limit_under_at_top_def ((eval_sparse_power_series R 𝔘).map_stab (𝔘.cls U)) n.pt.1)) := fun U hU => by
    obtain ⟨pure, rk⟩ := limit_upper_exists_and_converges R U hU
    rw [evaluation_eq_U R 𝔘 U hU, hn, ← neg_neg (R.C.tonorm_structure_entropy_decomposition_determinant.atom_2 _), ring_like_structure_on_relation.limit_shift_by_phi pure mem, neg_mul, mul_comm]
    exact ((divisor_distance_limit_convergence R h U hU).sub (rk.mul atom_2)).congr fun J => by simp only [χ]; ring
  have hb : R.C.main_estimates_and_descent n.pt.1 (|φ| + |R.C.tonorm_structure_entropy_decomposition_determinant.atom_2 (R.U l)|) :=
    hn ▸ (ring_like_structure_on_relation.main_estimates_and_descent.mono hφ (le_abs_self φ)).power_2 (R.mem l) _
  have h0 : (eval_sparse_power_series R 𝔘).atom_2 n = 0 := by
    change R.C.tonorm_structure_entropy_decomposition_determinant.atom_2 n.pt.1 = 0
    rw [hn, ring_like_structure_on_relation.eval_shifts_degree_by_card _ mem]
    simp
  have main := chi_integral_tendsto 𝔘 (v := eval_sparse_power_series R 𝔘) lim hl (bounded_sequence_has_property_A hy) (by positivity) hb h0 bot top
  have diff : Tendsto (fun J => (d.entropy_adjusted_by_matrix (l.S J) (l.t J) - a J) / σ.u J) σ.𝒰 (𝓝 0) := by
    simpa only [sub_div, sub_self] using atom_2.sub ha
  have sum := main.add (weighted_sum_tendsto_zero_lattice_data_construction_2 (y := y) hl (fun J => (hy J).2.2) diff)
  rw [add_zero] at sum
  refine sum.congr' (hl.ne_zero_of_equiv.mono fun J left_kernel_of_one_minus_eps => ?_)
  simp only [step_function_structure_entropy_decomposition_determinant.step_smul_commute left_kernel_of_one_minus_eps]
  rw [Measure.integral_comp_mul_right (fun a => χ J ((y J).step a)), (hy J).2.1.integral_discretization _ (bot J) (top J),
    abs_of_nonneg (by positivity), smul_eq_mul, ← Finset.sum_div, ← div_eq_inv_mul, div_div, mul_comm (σ.u J),
    ← add_div, ← Finset.sum_add_distrib]
  exact congrArg (· / _) (Finset.sum_congr rfl fun i _ => by ring)

theorem corrected_sum_with_explicit_coefficient (hl : tendsto_cubic_bound σ lam) {l : lattice_data A σ} (h : l.is_below_scaled_zero) {r : ℕ → ℕ}
    (hy : ∀ J, A.finite_step_range_condition (y J) ∧ matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (y J) (r J) ∧ r J ≤ c * lam J) (n : R.C.X)
    (hn : n.pt.1 = R.C.power_2 (R.C.tonorm_structure_entropy_decomposition_determinant.atom_2 (R.U l)) (R.U l)) :
    Tendsto (fun J => (∑ i ∈ Finset.Ioc (-(r J : ℤ)) (r J), (d.entropy_with_trivial_index (l.S J) (l.t J) ((y J).step i) -
      finite_strict_complete_distance.log_cubed_bound ((y J).step i) * (R.C.tonorm_structure_entropy_decomposition_determinant.atom_2 (R.U l) * σ.u J))) / (lam J * σ.u J)) σ.𝒰
      (𝓝 ((eval_sparse_power_series R 𝔘).b (mk_word 𝔘 lam y) n)) :=
  corrected_sum_tendsto_target_lattice_data_construction_2 R 𝔘 hl h hy n hn <| tendsto_const_nhds.congr' <|
    σ.n_eventually_positive.mono fun _ hu => (mul_div_cancel_right₀ _ hu.ne').symm

end lattice_data
end entropy_decomposition_determinant
