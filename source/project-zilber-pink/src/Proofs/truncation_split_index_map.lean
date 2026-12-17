module
public import Proofs.modular_lift_step_functions
public import Proofs.approximation_uniqueness

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

private theorem CoefficientData.S_is {g : Parameters} (S : CoefficientData g) {n : ℕ} (hf : ∀ i, S.f i ≤ n) : decreasing_truncated_sequence_prop n S.iterative_join := by
  refine ⟨fun m => ?_, ⟨g.K, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · unfold CoefficientData.iterative_join
    refine Finset.measurable_sum _ fun i _ => ?_
    split_ifs
    · exact (measurable_const.indicator measurableSet_Ioc).const_mul _
    · exact measurable_const
  · unfold CoefficientData.iterative_join
    calc _ ≤ ∑ _i ∈ Finset.range g.K, (1 : ℝ≥0) := Finset.sum_le_sum fun i _ => by
          split_ifs
          · calc S.φ i * (g.scaled_indicator i).indicator 1 μ ≤ 1 * 1 :=
                mul_le_mul' (S.phi_le_one i) (Set.indicator_le_self' (fun _ _ => zero_le_one) μ)
              _ = 1 := one_mul 1
          · exact zero_le_one
      _ = g.K := by simp
  · unfold CoefficientData.iterative_join
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases h : m + 1 < S.f i
    · rw [if_pos h, if_pos (by omega)]
    · rw [if_neg h]
      exact bot_le
  · funext μ
    unfold CoefficientData.iterative_join
    refine Finset.sum_eq_zero fun i _ => ?_
    have := hf i
    rw [if_neg (by omega)]

variable {g : Parameters} {Lp : ℕ}

theorem flat_sequence.trunc_at_n_has_bounded_support (t : flat_sequence g Lp) {r n : ℕ} (hr : r ≤ n) : decreasing_truncated_sequence_prop n (t.trunc r).iterative_join :=
  (t.trunc r).S_is fun i => (t.trunc_upper_bound r i).trans hr

theorem flat_sequence.trunc_zero_is_zero_additive_combinatorics_sieve_3 (t : flat_sequence g Lp) : (t.trunc 0).iterative_join = 0 := by
  funext m μ
  unfold CoefficientData.iterative_join
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [t.trunc_zero_is_zero_additive_combinatorics_sieve_2 i, if_neg (by omega)]

namespace modular_data_structure
variable (L : modular_data_structure)

def trace_JAJA (r : ℕ) (hr : r < L.n) (j : ℕ) : Option (Fin r ⊕ Fin (L.n - r)) :=
  if h : j < r then some (.inl ⟨j, h⟩) else if j = r then none
  else if h' : j - r - 1 < L.n - r then some (.inr ⟨j - r - 1, h'⟩) else some (.inr ⟨L.n - r - 1, by omega⟩)

theorem index_split_inverse_left {r : ℕ} (hr : r < L.n) {j : ℕ} (hj : j ≤ L.n) : L.option_sum_elim_to_nat r (L.trace_JAJA r hr j) = j := by
  unfold trace_JAJA
  split_ifs with h1 h2 h3 <;> simp [option_sum_elim_to_nat] <;> omega

theorem split_index_trunc_identity (t : flat_sequence g Lp) {r : ℕ} (hr : r < L.n) (j : ℕ) :
    L.truncation_index_map t r (L.trace_JAJA r hr j) = (t.trunc (L.n - j)).iterative_join := by
  unfold truncation_index_map
  by_cases hj : j ≤ L.n
  · rw [L.index_split_inverse_left hr hj]
  · have h : L.option_sum_elim_to_nat r (L.trace_JAJA r hr j) = L.n := by
      unfold trace_JAJA
      split_ifs with h1 h2 h3 <;> simp [option_sum_elim_to_nat] <;> omega
    rw [h, Nat.sub_self, show L.n - j = 0 by omega]

theorem injective_character_orthogonality_independence_3 {r : ℕ} (hr : r < L.n) {i j : ℕ} (hi : i ≤ L.n) (hj : j ≤ L.n) (h : L.trace_JAJA r hr i = L.trace_JAJA r hr j) :
    i = j := by
  rw [← L.index_split_inverse_left hr hi, ← L.index_split_inverse_left hr hj, h]

theorem index_split_surjective {r : ℕ} (hr : r < L.n) (α : Option (Fin r ⊕ Fin (L.n - r))) (hα : L.option_sum_elim_to_nat r α < L.n) :
    L.trace_JAJA r hr (L.option_sum_elim_to_nat r α) = α := by
  rcases α with _ | a | b
  · simp [option_sum_elim_to_nat, trace_JAJA]
  · have := a.2
    simp [option_sum_elim_to_nat, trace_JAJA, a.2]
  · have := b.2
    simp only [option_sum_elim_to_nat] at hα ⊢
    unfold trace_JAJA
    rw [dif_neg (by omega), if_neg (by omega), dif_pos (by omega)]
    exact congrArg (fun x => some (Sum.inr x)) (Fin.ext (by rw [Fin.val_mk]; omega))

theorem cast_Y_eq {w : main_construction_data_additive_combinatorics_sieve} {ω : prime_weight_structure} {q : ℕ} [NeZero q] {n : ℕ} {a a' : ℕ → ℝ → ℝ≥0}
    {R B e τ ε : ℝ} (h : a = a') (J : w.approximation_structure_field_sieve_construction ω q n a R B e τ ε) :
    (cast (congrArg (fun b => w.approximation_structure_field_sieve_construction ω q n b R B e τ ε) h) J).Y = J.Y := by
  subst h
  rfl

theorem main_covering_conclusion (w : main_construction_data_additive_combinatorics_sieve) {sc : sieve_parameter_context} (t : flat_sequence g Lp) {r : ℕ} (hr : r < L.n) (hn : L.n ≤ sc.n)
    {G₀ e₀ ε₀ : ℝ} {ι : Type} (s : Finset ι) (cd : ι → ℕ) (hcd : ∀ i ∈ s, cd i < L.n)
    (hinj : ∀ i ∈ s, ∀ j ∈ s, cd i = cd j → i = j) (hcov : ∀ j < L.n, ∃ i ∈ s, cd i = j)
    (q : ι → ℕ) [∀ i, NeZero (q i)]
    (J : ∀ i, w.approximation_structure_field_sieve_construction sc.ω (q i) sc.n (t.trunc (L.n - cd i)).iterative_join G₀ G₀ e₀ sc.τ ε₀)
    (Z : ∀ i, saturation_set → ZMod (q i)) (one_point_weighted_sum_probabilistic_independence_bounds : ∀ i ∈ s, proper_analytic_action_data (Z i)) (V : Option (Fin r ⊕ Fin (L.n - r)) → saturation_set → ℤ)
    (hV : ∀ i ∈ s, V (L.trace_JAJA r hr (cd i)) = inv_apply_2 (Z i)) (he₀ : 0 < e₀)
    (hε : ((L.n : ℝ) + 1) * ε₀ + sc.e / 2 ≤ 1 / 10) (he : 60 * ((L.n : ℝ) + 1) * e₀ ≤ sc.e) (hG₀ : 1 ≤ G₀)
    (log_ratio_bound_2 : Real.log (G₀ / e₀) ≤ sc.T) (hN : (L.n : ℝ) + 1 ≤ Real.exp sc.T)
    (hG : 10 ^ 5 * ((L.n : ℝ) + 1) ^ 2 * sc.T * G₀ ≤ sc.G) :
    w.good_reduction_element sc (L.truncation_index_map t r) V (span_of_finset_pairwise s fun i => (J i).Y (Z i)) := by
  classical
  obtain ⟨i₀, hi₀, -⟩ := hcov 0 (by omega)
  have hε₀ : 0 ≤ ε₀ :=
    le_trans (Finset.sum_nonneg fun P _ => sc.ω.nonneg P) ((J i₀).names (Z i₀) (one_point_weighted_sum_probabilistic_independence_bounds i₀ hi₀))
  let J' : ∀ i, w.approximation_structure_field_sieve_construction sc.ω (q i) sc.n (L.truncation_index_map t r (L.trace_JAJA r hr (cd i))) G₀ G₀ e₀ sc.τ ε₀ := fun i =>
    cast (congrArg (fun b => w.approximation_structure_field_sieve_construction sc.ω (q i) sc.n b G₀ G₀ e₀ sc.τ ε₀) (L.split_index_trunc_identity t hr (cd i)).symm) (J i)
  have hY : ∀ i, (J' i).Y = (J i).Y := fun i => cast_Y_eq (L.split_index_trunc_identity t hr (cd i)).symm (J i)
  have hcard : s.card ≤ L.n + 1 := by
    have : s.card ≤ (Finset.range L.n).card :=
      Finset.card_le_card_of_injOn cd (fun i hi => Finset.mem_coe.2 (Finset.mem_range.2 (hcd i hi)))
        fun i hi j hj h => hinj i hi j hj h
    rw [Finset.card_range] at this
    omega
  have coeff_zero_injective : ∀ i ∈ s, ∀ j ∈ s, L.trace_JAJA r hr (cd i) = L.trace_JAJA r hr (cd j) → i = j := fun i hi j hj h =>
    hinj i hi j hj (L.injective_character_orthogonality_independence_3 hr (hcd i hi).le (hcd j hj).le h)
  have ha0 : ∀ α, (∀ i ∈ s, L.trace_JAJA r hr (cd i) ≠ α) → L.truncation_index_map t r α = 0 := by
    intro α hα
    by_cases h : L.option_sum_elim_to_nat r α < L.n
    · obtain ⟨i, hi, hci⟩ := hcov _ h
      exact absurd (by rw [hci, L.index_split_surjective hr α h]) (hα i hi)
    · unfold truncation_index_map
      rw [show L.n - L.option_sum_elim_to_nat r α = 0 by omega]
      exact t.trunc_zero_is_zero_additive_combinatorics_sieve_3
  have ha : ∀ α, decreasing_truncated_sequence_prop sc.n (L.truncation_index_map t r α) := fun α =>
    t.trunc_at_n_has_bounded_support ((Nat.sub_le _ _).trans hn)
  have key := w.main_approximation_theorem_field_galois_approximation_3 (sc := sc) s hcard (by omega) (fun i => L.trace_JAJA r hr (cd i)) coeff_zero_injective
    (L.truncation_index_map t r) ha0 ha J' hε₀ Z one_point_weighted_sum_probabilistic_independence_bounds V hV he₀ (by push_cast; linarith) (by push_cast; linarith) hG₀ log_ratio_bound_2
    (by push_cast; linarith) (by push_cast; linarith)
  simpa only [hY] using key

theorem X_k_is_valid_element {k : ℕ} (hk : k < L.n) : proper_analytic_action_data (L.X k) := by
  have h1 := independent_family_measure.joint_valid_implies_component_valid (E := fun ω (k : Fin L.n) => L.X k ω)
    (E' := fun ω => (L.Z ω, L.R ω, fun j : Fin L.N => (L.right_divisibility j ω, L.polynomial_closure j ω))) L.equiv_extension_preserves_injectivity
  exact (indep_pi_iff.1 h1).1 ⟨k, hk⟩

end modular_data_structure
end additive_combinatorics_sieve
