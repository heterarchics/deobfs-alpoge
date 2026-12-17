module
public import Proofs.diophantine_triple_setup
public import Proofs.ultrafilter_height_convergence
import Proofs.log_difference_bound
import Proofs.log_growth_limits
import Proofs.factorization_exponent_bounds

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators

noncomputable section

namespace entropy_decomposition_determinant.module_map_teichmuller
open measure_minkowski_constructions measure_minkowski_constructions.ultrafilter_growth_data measure_minkowski_constructions.log_growth_limits prime_factorization_radical_bounds UniqueFactorizationMonoid

private theorem coprime_triple_log_bound {ε : ℝ} (hε : 0 < ε) (h : ∀ K : ℝ, ∃ a b c : ℕ, 0 < a ∧ 0 < b ∧
    a + b = c ∧ Nat.Coprime a b ∧ K * (radical (a * b * c) : ℕ) ^ (1 + ε) < (c : ℝ)) {k : ℕ}
    (hk : 2 ≤ k) :
    ∃ a b c : ℕ, (0 < a ∧ a < b) ∧ a + b = c ∧ Nat.Coprime a b ∧ k < c ∧
      (1 + ε) * Real.log (radical (a * b * c) : ℕ) ≤ Real.log c := by
  obtain ⟨a, b, c, ha, hb, habc, hcop, hlt⟩ := h k
  have h1 : (1 : ℝ) ≤ (radical (a * b * c) : ℕ) := by exact_mod_cast Nat.radical_pos _
  have house_pow_le_pow_house : (1 : ℝ) ≤ ((radical (a * b * c) : ℕ) : ℝ) ^ (1 + ε) :=
    Real.one_le_rpow h1 (by linarith)
  have transition_matrix_existence : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have orthogonality_condition : k < c := by exact_mod_cast (show (k : ℝ) < c by nlinarith)
  have hle : ((radical (a * b * c) : ℕ) : ℝ) ^ (1 + ε) ≤
      k * ((radical (a * b * c) : ℕ) : ℝ) ^ (1 + ε) :=
    le_mul_of_one_le_left (by linarith) (by exact_mod_cast (by omega : 1 ≤ k))
  have nonvanishing_log_representation : (1 + ε) * Real.log (radical (a * b * c) : ℕ) ≤ Real.log c := by
    rw [← Real.log_rpow (by linarith)]
    exact Real.log_le_log (by linarith) (by linarith)
  rcases lt_trichotomy a b with hab | rfl | hab
  · exact ⟨a, b, c, ⟨ha, hab⟩, habc, hcop, orthogonality_condition, nonvanishing_log_representation⟩
  · rw [Nat.coprime_self] at hcop
    omega
  · exact ⟨b, a, c, ⟨hb, hab⟩, by omega, hcop.symm, orthogonality_condition, by rwa [mul_comm b a]⟩

theorem negation_of_abc_implies_valuation_subring_solution (h : ¬ abc_conjecture_epsilon_form) : ∃ (R : ultrafilter_growth_data) (δ : ℝ) (a b c : ℕ → ℕ), 0 < δ ∧ diophantine_triple_conditions R δ a b c := by
  rw [abc_conjecture_epsilon_form] at h
  push Not at h
  obtain ⟨ε, hε, hK⟩ := h
  choose a b c hab bound_add_diophantine_approximation_bounds_7 hcop hk nonvanishing_log_representation using fun i : ℕ => coprime_triple_log_bound hε hK (k := i + 2) (by omega)
  refine ⟨⟨hyperfilter ℕ, hyperfilter_le_cofinite.trans Nat.cofinite_eq_atTop.le,
    fun i => 2 * Real.log (c i), ?_, 0⟩, ε / (1 + ε), a, b, c, div_pos hε (by linarith),
    ⟨hab, bound_add_diophantine_approximation_bounds_7, hcop, fun i => rfl, fun i => ?_⟩⟩
  · refine (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp ?_)).const_mul_atTop
      two_pos
    exact tendsto_atTop_mono (fun i => (by have := hk i; omega : i ≤ c i)) tendsto_id
  · have hc : (1 : ℝ) < c i := by exact_mod_cast (by have := hk i; omega : 1 < c i)
    have hl := nonvanishing_log_representation i
    rw [show 1 - ε / (1 + ε) = 1 / (1 + ε) by field_simp; ring, div_mul_eq_mul_div, one_mul,
      le_div_iff₀ (by linarith)]
    linarith

private theorem ratio_tendsto_bounded {R : ultrafilter_growth_data} {f : ℕ → ℝ} {lo hi : ℝ}
    (h : ∀ i, f i / R.J i ∈ Set.Icc lo hi) :
    Tendsto (fun i => f i / R.J i) (R.U : Filter ℕ) (𝓝 (R.weight_function_sieve_bilinear_intersection_axioms f)) ∧ R.weight_function_sieve_bilinear_intersection_axioms f ∈ Set.Icc lo hi := by
  obtain ⟨x, hx, hU⟩ := isCompact_Icc.ultrafilter_le_nhds (R.U.map fun i => f i / R.J i)
    (by rw [le_principal_iff, Ultrafilter.coe_map, Filter.mem_map]; exact Filter.univ_mem' h)
  have hT : Tendsto (fun i => f i / R.J i) (R.U : Filter ℕ) (𝓝 x) := hU
  have e : R.weight_function_sieve_bilinear_intersection_axioms f = x := hT.limUnder_eq
  exact ⟨e ▸ hT, e ▸ hx⟩

private theorem sum_restriction_nonneg {ι : Type} [Fintype ι] {d : ι → ℝ} (hd : ∀ f, 0 ≤ d f) (g : ι → ℝ)
    [Fintype {f // 0 < d f}] : ∑ f : {f // 0 < d f}, d f * g f = ∑ f, d f * g f := by
  classical
  rw [← Finset.sum_subtype (Finset.univ.filter fun f => 0 < d f) (by simp) (fun f => d f * g f),
    Finset.sum_filter_of_ne]
  exact fun f _ hf => lt_of_le_of_ne (hd f) fun e => hf (by rw [← e, zero_mul])

namespace diophantine_triple_conditions
variable {R : ultrafilter_growth_data} {δ : ℝ} {a b c : ℕ → ℕ} (h : diophantine_triple_conditions R δ a b c)
include h

private theorem lift_zero_mem (v : Fin 3) (i : ℕ) : 0 < ![a, b, c] v i ∧ ![a, b, c] v i ≤ c i := by
  have := h.pos i
  have := h.add i
  fin_cases v <;> simp <;> omega

private theorem a_c_coprime (i : ℕ) : Nat.Coprime (a i) (c i) := by
  rw [← h.add i]
  exact Nat.coprime_self_add_right.2 (h.distance_bound_for_approximants_probabilistic_independence_bounds i)

private theorem b_c_coprime_rank_three_eisenstein_bound (i : ℕ) : Nat.Coprime (b i) (c i) := by
  rw [← h.add i]
  exact Nat.coprime_add_self_right.2 (h.distance_bound_for_approximants_probabilistic_independence_bounds i).symm

private theorem triple_pairwise_coprime (i : ℕ) :
    Pairwise fun v v' : Fin 3 => Nat.Coprime (![a, b, c] v i) (![a, b, c] v' i) := by
  have := h.distance_bound_for_approximants_probabilistic_independence_bounds i
  have := a_c_coprime h i
  have := b_c_coprime_rank_three_eisenstein_bound h i
  intro v v' boolean_component_weight
  fin_cases v <;> fin_cases v' <;> simp at boolean_component_weight ⊢ <;>
    first | assumption | exact Nat.Coprime.symm (by assumption)

private theorem log_c_equals_half_J (i : ℕ) : Real.log (c i) = 1 / 2 * R.J i := by
  rw [h.scale]; ring

private theorem j_positive (i : ℕ) : 0 < R.J i := by
  have := h.pos i
  have := h.add i
  rw [h.scale]
  exact mul_pos two_pos (Real.log_pos (by exact_mod_cast (by omega : 1 < c i)))

private theorem matrix_exp_continuous : R.subexponential_growth_ultrafilter_limit_independence (ring_hom_agreement_on_vanishing_elements c) :=
  ⟨1 / 2, Eventually.of_forall fun i => by
    have := (h.lift_zero_mem 2 i).1
    simp only [Matrix.cons_val] at this
    rw [← h.log_c_equals_half_J, Real.exp_log (by exact_mod_cast this)]
    simp⟩

private theorem bounded_log_ratio_in_Icc {u : ℕ → ℕ} (hu : ∀ i, 0 < u i ∧ u i ≤ c i) (i : ℕ) :
    Real.log (u i) / R.J i ∈ Set.Icc 0 (1 / 2) := by
  have left_kernel_of_one_minus_eps := h.j_positive i
  have h1 : (1 : ℝ) ≤ u i := by exact_mod_cast (hu i).1
  refine ⟨div_nonneg (Real.log_nonneg h1) left_kernel_of_one_minus_eps.le, (div_le_iff₀ left_kernel_of_one_minus_eps).2 ?_⟩
  calc Real.log (u i) ≤ Real.log (c i) := Real.log_le_log (by linarith) (by exact_mod_cast (hu i).2)
    _ = 1 / 2 * R.J i := h.log_c_equals_half_J i

theorem depth_properties_of_bounded_sequence {u : ℕ → ℕ} (hu : ∀ i, 0 < u i ∧ u i ≤ c i) : R.subexponential_growth_ultrafilter_limit_independence (ring_hom_agreement_on_vanishing_elements u) ∧ 0 ≤ (transcendental_witness.fin u).depth R ∧
    (transcendental_witness.fin u).depth R ≤ 1 / 2 ∧ R.weight_function_sieve_bilinear_intersection_axioms (fun i => Real.log (max 1 |(ring_hom_agreement_on_vanishing_elements u i : ℝ)|)) = (transcendental_witness.fin u).depth R := by
  obtain ⟨-, h0, h1⟩ := ratio_tendsto_bounded (h.bounded_log_ratio_in_Icc hu)
  refine ⟨dominated_sequence_preserves_property h.matrix_exp_continuous fun i => (hu i).2, h0, h1, ?_⟩
  refine congrArg R.weight_function_sieve_bilinear_intersection_axioms (funext fun i => ?_)
  have : (1 : ℝ) ≤ u i := by exact_mod_cast (hu i).1
  simp [max_eq_right this, transcendental_witness.u]

private theorem b_log_ratio_tendsto_half : Tendsto (fun i => Real.log (b i) / R.J i) (R.U : Filter ℕ) (𝓝 (1 / 2)) :=
  perturbation_preserves_limit_log_growth_limits (g := fun i => Real.log (c i)) (scaled_sequence_tendsto h.log_c_equals_half_J) (Eventually.of_forall fun i => by
    have := log_difference_bound (h.pos i).1 (h.pos i).2
    rwa [h.add i] at this)

theorem card_bound_option : (transcendental_witness.fin b).base_change_data R ∧ (transcendental_witness.fin c).base_change_data R ∧ (transcendental_witness.fin b).depth R = 1 / 2 ∧ (transcendental_witness.fin c).depth R = 1 / 2 ∧
    (transcendental_witness.fin b).places_are_coprime R (.fin c) := by
  have hb := fun i => h.lift_zero_mem 1 i
  simp only [Matrix.cons_val] at hb
  refine ⟨⟨Eventually.of_forall fun i => ?_, dominated_sequence_preserves_property h.matrix_exp_continuous fun i => (hb i).2,
    fun _ e => by cases e⟩, ⟨Eventually.of_forall fun i => ?_, h.matrix_exp_continuous, fun _ e => by cases e⟩,
    (b_log_ratio_tendsto_half h).limUnder_eq, (scaled_sequence_tendsto h.log_c_equals_half_J).limUnder_eq, Eventually.of_forall h.b_c_coprime_rank_three_eisenstein_bound⟩
  · have := h.pos i
    show 2 ≤ b i
    omega
  · have := h.pos i
    have := h.add i
    show 2 ≤ c i
    omega

private theorem indexed_triple_components_bounded {r : ℕ} (hr : 1 ≤ r) (f : Fin 3 × Fin (r ^ 2 + 1)) (i : ℕ) :
    0 < index_var r (![a, b, c] f.1 i) f.2 ∧ index_var r (![a, b, c] f.1 i) f.2 ≤ c i :=
  ⟨base_positive _,
    (Nat.le_of_dvd (h.lift_zero_mem f.1 i).1 (base_dvd_m hr (h.lift_zero_mem f.1 i).1.ne' _)).trans (h.lift_zero_mem f.1 i).2⟩

private theorem pairwise_coprime_construction {r : ℕ} (hr : 1 ≤ r) (i : ℕ) :
    Pairwise fun f f' : Fin 3 × Fin (r ^ 2 + 1) =>
    Nat.Coprime (index_var r (![a, b, c] f.1 i) f.2) (index_var r (![a, b, c] f'.1 i) f'.2) := by
  rintro ⟨v, j⟩ ⟨v', j'⟩ kernel_nonzero
  by_cases boolean_component_weight : v = v'
  · subst boolean_component_weight
    exact bases_coprime fun e => kernel_nonzero (Prod.ext rfl e)
  · exact Nat.Coprime.coprime_dvd_right (base_dvd_m hr (h.lift_zero_mem v' i).1.ne' j')
      (Nat.Coprime.coprime_dvd_left (base_dvd_m hr (h.lift_zero_mem v i).1.ne' j) (h.triple_pairwise_coprime i boolean_component_weight))

private theorem log_bound_by_c (v : Fin 3) (i : ℕ) : Real.log (![a, b, c] v i) ≤ Real.log (c i) :=
  Real.log_le_log (by exact_mod_cast (h.lift_zero_mem v i).1) (by exact_mod_cast (h.lift_zero_mem v i).2)

private theorem sum_beta_bound {r : ℕ} (i : ℕ) : ∑ f : Fin 3 × Fin (r ^ 2 + 1),
    Real.log (index_var r (![a, b, c] f.1 i) f.2) * ex r f.2 ≤ 3 / 2 * R.J i := by
  rw [Fintype.sum_prod_type]
  refine (Finset.sum_le_sum fun v _ => log_base_pow_ex_le_log_m.trans (h.log_bound_by_c v i)).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, h.log_c_equals_half_J]
  ring

private theorem sum_bounded_by {r : ℕ} (hr : 1 ≤ r) (i : ℕ) :
    Real.log (a i) + Real.log (b i) + (δ / 2 - 3 / r) * R.J i ≤
      ∑ f : Fin 3 × Fin (r ^ 2 + 1),
        Real.log (index_var r (![a, b, c] f.1 i) f.2) * ((ex r f.2 : ℝ) - 1) := by
  rw [Fintype.sum_prod_type, Fin.sum_univ_three]
  have la := h.log_bound_by_c 0 i
  have lb := h.log_bound_by_c 1 i
  simp only [Matrix.cons_val] at la lb ⊢
  have e0 := log_radical_lower_bound (m := a i) hr
  have e1 := log_radical_lower_bound (m := b i) hr
  have e2 := log_radical_lower_bound (m := c i) hr
  have delta_bound_hypothesis := h.max_distance i
  rw [log_radical_mul_coprime (Nat.coprime_mul_iff_left.2 ⟨h.a_c_coprime i, h.b_c_coprime_rank_three_eisenstein_bound i⟩),
    log_radical_mul_coprime (h.distance_bound_for_approximants_probabilistic_independence_bounds i)] at delta_bound_hypothesis
  have hr0 : (0 : ℝ) ≤ 2 / r := by positivity
  have := mul_le_mul_of_nonneg_left la hr0
  have := mul_le_mul_of_nonneg_left lb hr0
  have matrix_right_inverse : (δ / 2 - 3 / (r : ℝ)) * (2 * Real.log (c i)) =
      δ * Real.log (c i) - 3 * (2 / r * Real.log (c i)) := by ring
  have matrix_left_inverse : (1 - δ) * Real.log (c i) = Real.log (c i) - δ * Real.log (c i) := by ring
  rw [matrix_left_inverse] at delta_bound_hypothesis
  rw [h.scale, matrix_right_inverse]
  linarith

theorem exists_factorization_depth_bound {r₀ : ℕ} (hr : 1 ≤ r₀) : ∃ F : factorization_data_structure R r₀ a b c,
    ∑ f, (transcendental_witness.fin (F.u f)).depth R * F.e f ≤ 3 / 2 ∧
    1 / 2 + (transcendental_witness.fin a).depth R + δ / 2 - 3 / r₀ ≤ ∑ f, (transcendental_witness.fin (F.u f)).depth R * (F.e f - 1) := by
  classical
  set U : Fin 3 × Fin (r₀ ^ 2 + 1) → ℕ → ℕ := fun f i => index_var r₀ (![a, b, c] f.1 i) f.2
  set d : Fin 3 × Fin (r₀ ^ 2 + 1) → ℝ := fun f => (transcendental_witness.fin (U f)).depth R
  have hT f : Tendsto (fun i => Real.log (U f i) / R.J i) (R.U : Filter ℕ) (𝓝 (d f)) :=
    (ratio_tendsto_bounded (h.bounded_log_ratio_in_Icc (h.indexed_triple_components_bounded hr f))).1
  have hd f : 0 ≤ d f := (h.depth_properties_of_bounded_sequence (h.indexed_triple_components_bounded hr f)).2.1
  let F : factorization_data_structure R r₀ a b c :=
    { ι := {f // 0 < d f}
      v := fun f => f.1.1
      e := fun f => ex r₀ f.1.2
      u := fun f => U f.1
      u' := fun f i => ![a, b, c] f.1.1 i / U f.1 i ^ ex r₀ f.1.2
      he := fun f => ex_maps_to_ball hr _
      eq := fun f i => (Nat.mul_div_cancel' (base_pow_ex_dvd_m (h.lift_zero_mem _ i).1.ne' _)).symm
      ok := fun f =>
        ⟨⟨log_growth_eventually_bounded_below f.2 (hT f.1), (h.depth_properties_of_bounded_sequence (h.indexed_triple_components_bounded hr f.1)).1, fun _ e => by cases e⟩, f.2⟩
      disjoint_spans_preserved := fun f f' kernel_nonzero =>
        Eventually.of_forall fun i => h.pairwise_coprime_construction hr i (Subtype.coe_ne_coe.2 kernel_nonzero) }
  refine ⟨F, ?_, ?_⟩
  · show ∑ f : {f // 0 < d f}, d f * (ex r₀ f.1.2 : ℝ) ≤ 3 / 2
    rw [sum_restriction_nonneg hd (fun f => (ex r₀ f.2 : ℝ))]
    refine le_of_tendsto'
      (tendsto_finsetSum Finset.univ fun f _ => (hT f).mul_const (ex r₀ f.2 : ℝ)) fun i =>
      le_of_eq_of_le ?_ ((div_le_iff₀ (h.j_positive i)).2 (h.sum_beta_bound (r := r₀) i))
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun f _ => by ring
  · show 1 / 2 + R.weight_function_sieve_bilinear_intersection_axioms (fun i => Real.log (a i)) + δ / 2 - 3 / r₀ ≤
      ∑ f : {f // 0 < d f}, d f * ((ex r₀ f.1.2 : ℝ) - 1)
    rw [sum_restriction_nonneg hd (fun f => (ex r₀ f.2 : ℝ) - 1)]
    have ha := (ratio_tendsto_bounded (h.bounded_log_ratio_in_Icc (u := a) fun i =>
      ⟨(h.pos i).1, by have := h.add i; omega⟩)).1
    have hL := (ha.add (b_log_ratio_tendsto_half h)).add_const (δ / 2 - 3 / r₀)
    have hR := tendsto_finsetSum Finset.univ fun f _ => (hT f).mul_const ((ex r₀ f.2 : ℝ) - 1)
    have key := le_of_tendsto_of_tendsto' hL hR fun i => ?_
    · linarith
    have left_kernel_of_one_minus_eps := h.j_positive i
    calc _ = (Real.log (a i) + Real.log (b i) + (δ / 2 - 3 / r₀) * R.J i) / R.J i := by
          rw [add_div, add_div, mul_div_cancel_right₀ _ left_kernel_of_one_minus_eps.ne']
      _ ≤ (∑ f, Real.log (U f i) * ((ex r₀ f.2 : ℝ) - 1)) / R.J i :=
          div_le_div_of_nonneg_right (h.sum_bounded_by hr i) left_kernel_of_one_minus_eps.le
      _ = _ := by rw [Finset.sum_div]; exact Finset.sum_congr rfl fun f _ => by ring

end diophantine_triple_conditions

theorem integral_point_to_lattice (R : ultrafilter_growth_data) {τ : Fin 7 → ℝ≥0} (hτ : ∀ l, 0 < τ l) (y : triplet_structure ℤ) : good_sequence_properties R τ fun l => (y l : integer_sequences) := by
  have left_kernel_of_one_minus_eps : Tendsto R.J (R.U : Filter ℕ) atTop := R.left_kernel_of_one_minus_eps.mono_left R.hU
  intro l
  refine ⟨⟨|(y l : ℝ)|, (left_kernel_of_one_minus_eps.eventually_ge_atTop 1).mono fun i hi => ?_⟩, ?_⟩
  · have h0 : 0 ≤ |(y l : ℝ)| := abs_nonneg _
    have := Real.add_one_le_exp (|(y l : ℝ)| * R.J i)
    simp only [Pi.intCast_apply, Int.cast_id]
    nlinarith
  · have : Tendsto (fun i => Real.log (max 1 |((y l : integer_sequences) i : ℝ)|) / R.J i)
        (R.U : Filter ℕ) (𝓝 0) := by
      simp only [Pi.intCast_apply, Int.cast_id]
      exact tendsto_const_nhds.div_atTop left_kernel_of_one_minus_eps
    rw [show R.weight_function_sieve_bilinear_intersection_axioms _ = 0 from this.limUnder_eq]
    exact_mod_cast hτ l

end entropy_decomposition_determinant.module_map_teichmuller
