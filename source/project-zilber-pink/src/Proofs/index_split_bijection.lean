module
public import Proofs.recursive_approximation
public import Proofs.disjoint_support_weighted_sum
public import Proofs.galois_approximation_3

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open scoped NNReal BigOperators NumberField
noncomputable section
namespace additive_combinatorics_sieve.Field.field_data_structure_field_valuation_galois
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve.Field.field_galois_approximation

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {g : Parameters} {n R : ℕ} {τ₀ τ₁ : L ≃ₐ[ℚ] L} {ϑ : ℝ}

theorem _root_.additive_combinatorics_sieve.Field.field_galois_approximation.chain_of_boxes.s_sequence_nonneg (C : chain_of_boxes g n R τ₀ τ₁ ϑ) (r : ℕ) (τ' : L ≃ₐ[ℚ] L) :
    decreasing_truncated_sequence_prop n (C.S r τ').iterative_join :=
  (C.S r τ').S_is fun i => C.f_eval_valuation_le_one r τ' i

theorem _root_.additive_combinatorics_sieve.Field.field_galois_approximation.chain_of_boxes.s_sequence_zero_at_zero (C : chain_of_boxes g n R τ₀ τ₁ ϑ) (τ' : L ≃ₐ[ℚ] L) :
    (C.S 0 τ').iterative_join = 0 := by
  funext m μ
  unfold CoefficientData.iterative_join
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [C.relation_zero_k τ' i, if_neg (by omega)]

section permutation_encoding_structure
variable {D : Type} [Fintype D] [DecidableEq D] {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (G : field_data_structure_field_valuation_galois b c)

def trace_JAJA (r : ℕ) (hr : r < G.n) (j : ℕ) : Option (Fin r ⊕ Fin (G.n - r)) :=
  if h : j < r then some (.inl ⟨j, h⟩) else if j = r then none
  else if h' : j - r - 1 < G.n - r then some (.inr ⟨j - r - 1, h'⟩) else some (.inr ⟨G.n - r - 1, by omega⟩)

theorem index_split_inverse_left {r : ℕ} (hr : r < G.n) {j : ℕ} (hj : j ≤ G.n) : G.option_sum_elim_to_nat r (G.trace_JAJA r hr j) = j := by
  unfold trace_JAJA
  split_ifs with h1 h2 h3 <;> simp [option_sum_elim_to_nat] <;> omega

theorem split_index_trunc_identity (C : chain_of_boxes g n G.n τ₀ τ₁ ϑ) {r : ℕ} (hr : r < G.n) (j : ℕ) (τ' : L ≃ₐ[ℚ] L) :
    G.truncation_index_map C r (G.trace_JAJA r hr j, τ') = (C.S (G.n - j) τ').iterative_join := by
  unfold truncation_index_map
  by_cases hj : j ≤ G.n
  · rw [G.index_split_inverse_left hr hj]
  · have h : G.option_sum_elim_to_nat r (G.trace_JAJA r hr j) = G.n := by
      unfold trace_JAJA
      split_ifs with h1 h2 h3 <;> simp [option_sum_elim_to_nat] <;> omega
    rw [h, Nat.sub_self, show G.n - j = 0 by omega]

theorem injective_character_orthogonality_independence_3 {r : ℕ} (hr : r < G.n) {i j : ℕ} (hi : i ≤ G.n) (hj : j ≤ G.n) (h : G.trace_JAJA r hr i = G.trace_JAJA r hr j) :
    i = j := by
  rw [← G.index_split_inverse_left hr hi, ← G.index_split_inverse_left hr hj, h]

theorem index_split_surjective {r : ℕ} (hr : r < G.n) (α : Option (Fin r ⊕ Fin (G.n - r))) (hα : G.option_sum_elim_to_nat r α < G.n) :
    G.trace_JAJA r hr (G.option_sum_elim_to_nat r α) = α := by
  rcases α with _ | a | b
  · simp [option_sum_elim_to_nat, trace_JAJA]
  · have := a.2
    simp [option_sum_elim_to_nat, trace_JAJA, a.2]
  · have := b.2
    simp only [option_sum_elim_to_nat] at hα ⊢
    unfold trace_JAJA
    rw [dif_neg (by omega), if_neg (by omega), dif_pos (by omega)]
    exact congrArg (fun x => some (Sum.inr x)) (Fin.ext (by rw [Fin.val_mk]; omega))

theorem X_k_is_valid_element {k : ℕ} (hk : k < G.n) : proper_analytic_action_data (G.X k) := by
  have h1 := independent_family_measure.joint_valid_implies_component_valid (E := fun ω (k : Fin G.n) => G.X k ω)
    (E' := fun ω => (G.Z ω, G.R ω, fun j : Fin G.N => (G.right_divisibility j ω, G.polynomial_closure j ω))) G.equiv_extension_preserves_injectivity
  exact (indep_pi_iff.1 h1).1 ⟨k, hk⟩

end permutation_encoding_structure

theorem cast_Y_eq {w : additive_combinatorics_sieve.Field.field_galois_approximation.main_construction_data_additive_combinatorics_sieve L} {ω : prime_weight_structure} {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q] {m : ℕ}
    {a a' : ℕ → ℝ → ℝ≥0} {R' B e τ ε : ℝ} (h : a = a') (J : w.approximation_structure_field_sieve_construction ω β q m a R' B e τ ε) :
    (cast (congrArg (fun a'' => w.approximation_structure_field_sieve_construction ω β q m a'' R' B e τ ε) h) J).Y = J.Y := by
  subst h
  rfl

theorem main_covering_conclusion (w : additive_combinatorics_sieve.Field.field_galois_approximation.main_construction_data_additive_combinatorics_sieve L) {sc : sieve_parameter_context} (G : field_data_structure_field_valuation_galois (w.ext_galois_basis 1) w.supported_by_K_only) (C : chain_of_boxes g sc.n G.n τ₀ τ₁ ϑ)
    {r : ℕ} (hr : r < G.n) (hn : G.n ≤ sc.n + 1)
    {G₀ e₀ ε₀ : ℝ} {ι : Type} (s : Finset ι) (cd : ι → ℕ) (lb : ι → L ≃ₐ[ℚ] L) (hcd : ∀ i ∈ s, cd i < G.n)
    (hinj : ∀ i ∈ s, ∀ j ∈ s, cd i = cd j → lb i = lb j → i = j)
    (hcov : ∀ j < G.n, ∀ τ' : L ≃ₐ[ℚ] L, ∃ i ∈ s, cd i = j ∧ lb i = τ')
    (q : ι → ℕ) [∀ i, NeZero (q i)]
    (J : ∀ i, w.approximation_structure_field_sieve_construction sc.ω (lb i) (q i) sc.n (C.S (G.n - cd i) (lb i)).iterative_join G₀ G₀ e₀ sc.τ ε₀)
    (hc : w.supported_by_K_only ≤ sc.T) (hω : w.monotone_predicate_le sc.ω)
    (Z : ∀ i, saturation_set → uniform_ball w.D (q i)) (one_point_weighted_sum_probabilistic_independence_bounds : ∀ i ∈ s, proper_analytic_action_data (Z i)) (V : Option (Fin r ⊕ Fin (G.n - r)) → saturation_set → 𝓞 L)
    (hV : ∀ i ∈ s, V (G.trace_JAJA r hr (cd i)) = w.twisted_module_map 1 (Z i)) (he₀ : 0 < e₀)
    (hε : ((G.n : ℝ) + 1) * (Fintype.card w.D : ℝ) * ε₀ + sc.e / 2 ≤ 1 / 10)
    (he : 60 * ((G.n : ℝ) + 1) * (Fintype.card w.D : ℝ) * e₀ ≤ sc.e) (hG₀ : 1 ≤ G₀)
    (log_ratio_bound_2 : Real.log (G₀ / e₀) ≤ sc.T) (hN : ((G.n : ℝ) + 1) * (Fintype.card w.D : ℝ) ≤ Real.exp sc.T)
    (hG : 50 * w.supported_by_K_only * (((G.n : ℝ) + 1) * (Fintype.card w.D : ℝ)) ^ 2 * sc.T * G₀ ≤ sc.G) :
    w.good_reduction_element sc (G.truncation_index_map C r) V (span_of_finset_pairwise s fun i => (J i).Y (Z i)) := by
  classical
  obtain ⟨i₀, hi₀, -⟩ := hcov 0 (by omega) 1
  have hε₀ : 0 ≤ ε₀ :=
    le_trans (Finset.sum_nonneg fun P _ => sc.ω.nonneg P) ((J i₀).names (Z i₀) (one_point_weighted_sum_probabilistic_independence_bounds i₀ hi₀))
  have h_extra_46 : Fintype.card (L ≃ₐ[ℚ] L) = Fintype.card w.D := by
    rw [Fintype.card_eq_nat_card, IsGalois.card_aut_eq_finrank, ← NumberField.RingOfIntegers.rank L,
      Module.finrank_eq_card_basis (w.ext_galois_basis 1)]
  have hcard : s.card ≤ (G.n + 1) * Fintype.card w.D := by
    have h0 : s.card ≤ (Finset.range G.n ×ˢ (Finset.univ : Finset (L ≃ₐ[ℚ] L))).card :=
      Finset.card_le_card_of_injOn (fun i => (cd i, lb i))
        (fun i hi => Finset.mem_coe.2 (Finset.mem_product.2 ⟨Finset.mem_range.2 (hcd i hi), Finset.mem_univ _⟩))
        fun i hi j hj h => hinj i hi j hj (congrArg Prod.fst h) (congrArg Prod.snd h)
    rw [Finset.card_product, Finset.card_range, Finset.card_univ, h_extra_46] at h0
    exact h0.trans (Nat.mul_le_mul_right _ (Nat.le_succ _))
  have hs1 : 1 ≤ s.card := Finset.card_pos.2 ⟨i₀, hi₀⟩
  let e : ι → Option (Fin r ⊕ Fin (G.n - r)) × (L ≃ₐ[ℚ] L) := fun i => (G.trace_JAJA r hr (cd i), lb i)
  have coroot_commutes_with_other_e : ∀ i ∈ s, ∀ j ∈ s, e i = e j → i = j := fun i hi j hj h =>
    hinj i hi j hj (G.injective_character_orthogonality_independence_3 hr (hcd i hi).le (hcd j hj).le (congrArg Prod.fst h)) (congrArg Prod.snd h)
  have ha0 : ∀ α, (∀ i ∈ s, e i ≠ α) → G.truncation_index_map C r α = 0 := by
    intro α hα
    by_cases h : G.option_sum_elim_to_nat r α.1 < G.n
    · obtain ⟨i, hi, hci, hli⟩ := hcov _ h α.2
      exact absurd (Prod.ext (by simp only [e]; rw [hci, G.index_split_surjective hr α.1 h]) hli) (hα i hi)
    · show (C.S (G.n - G.option_sum_elim_to_nat r α.1) α.2).iterative_join = 0
      rw [show G.n - G.option_sum_elim_to_nat r α.1 = 0 by omega]
      exact C.s_sequence_zero_at_zero _
  have ha : ∀ α, decreasing_truncated_sequence_prop sc.n (G.truncation_index_map C r α) := fun α => C.s_sequence_nonneg _ _
  let J' : ∀ i, w.approximation_structure_field_sieve_construction sc.ω (e i).2 (q i) sc.n (G.truncation_index_map C r (e i)) G₀ G₀ e₀ sc.τ ε₀ := fun i =>
    cast (congrArg (fun a'' => w.approximation_structure_field_sieve_construction sc.ω (lb i) (q i) sc.n a'' G₀ G₀ e₀ sc.τ ε₀)
      (G.split_index_trunc_identity C hr (cd i) (lb i)).symm) (J i)
  have hY : ∀ i, (J' i).Y = (J i).Y := fun i => cast_Y_eq (G.split_index_trunc_identity C hr (cd i) (lb i)).symm (J i)
  have key := w.main_approximation_theorem_field_galois_approximation_3 (sc := sc) s hcard (by nlinarith) e coroot_commutes_with_other_e (G.truncation_index_map C r) ha0 ha J' hω hε₀ Z one_point_weighted_sum_probabilistic_independence_bounds V
    hV he₀ (by push_cast; linarith) (by push_cast; linarith) hG₀ log_ratio_bound_2 (by push_cast; linarith)
    (by push_cast; linarith)
  simpa only [hY] using key

end additive_combinatorics_sieve.Field.field_data_structure_field_valuation_galois
