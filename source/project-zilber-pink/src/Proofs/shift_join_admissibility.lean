module

public import Proofs.approximation_limit_structure
import Proofs.coupling_entropy_bounds

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber
open coupling_entropy_bounds
variable {F : Flat} {I : Finset Nat_index_type} {E : Finset ℝ}

private theorem tendsto_bilinear_zero_on_empty {ρ κ : Type} [Fintype ρ] [IsEmpty ρ] [Fintype κ] {l : Filter (ℕ × ℕ)}
    [l.NeBot] {φ : ℕ × ℕ → height_function_structure_indexed_norm_entropy_fiber (bool_or_finset_sum E)} {s : zeta_measure_structure Nat_index_type ρ κ} {a : ℝ}
    (h : Tendsto (fun p => entropy_like_expression_def (φ p) s I p.2 p.1) l (𝓝 a)) : a = 0 :=
  tendsto_nhds_unique h (by simp only [count_zero_when_empty]; exact tendsto_const_nhds)

private theorem empty_index_shift_invariance {ρ κ : Type} [Fintype ρ] [IsEmpty ρ] [Fintype κ] {s : zeta_measure_structure Nat_index_type ρ κ}
    {J : functional_on_states_type Nat_index_type} (left_kernel_of_one_minus_eps : ∀ β, J (s.replace_coefficients_basis_system_property_preservation β) = J s) : doubly_stochastic_support s.v 0 0 ∧ convexity_wrt_functional J s 0 :=
  ⟨⟨fun _ _ => le_rfl, fun _ _ _ => rfl, isEmptyElim, fun _ => by simp⟩, fun β => by simp [left_kernel_of_one_minus_eps]⟩

private theorem approximation_structure_indexed_norm_entropy_fiber.existence_of_zero_shift (Φ : approximation_structure_indexed_norm_entropy_fiber F I E) {ρ κ : Type} [Fintype ρ] [DecidableEq ρ]
    [Fintype κ] {s : zeta_measure_structure Nat_index_type ρ κ} (hs : s.is_basis_x (modular_action_structure I E)) :
    ∃ sh w, doubly_stochastic_support s.v sh w ∧ convexity_wrt_functional Φ.q s sh := by
  rcases isEmpty_or_nonempty ρ with hρ | hρ
  · exact ⟨0, 0, empty_index_shift_invariance fun β =>
      (tendsto_bilinear_zero_on_empty (Φ.approximation_tendsto (preservation_of_under_beta hs β))).trans (tendsto_bilinear_zero_on_empty (Φ.approximation_tendsto hs)).symm⟩
  have h : ∀ᶠ p in seq_elem, ∃ x : ℕ × _ × _,
      good_parameters_structure_coupling_entropy_bounds (Φ.Φ p) s I p.2 p.1 x.1 x.2.1 ∧ valid_coupling s.v x.2.1 x.2.2 :=
    (filter_eventually_first_ge_two_and_second_ge_I (I := I)).mono fun p hp => by
      obtain ⟨n, τ, h1, -⟩ := existence_of_good_parameters_coupling_entropy_bounds (Φ.Φ p) hs hp.2 (L := p.1) (by linarith [hp.1]) 0
      obtain ⟨π, h2⟩ := existence_of_partition h1.ne
      exact ⟨(n, τ, π), h1, h2⟩
  obtain ⟨f, hf⟩ := h.choice
  obtain ⟨w, hw, h_approx_cond_3, -⟩ := limit_matrix_convergence (π := fun p => (f p).2.2) F hs Φ.Φ
    Φ.le Φ.q (fun β => Φ.approximation_tendsto (preservation_of_under_beta hs β))
    (hf.filter_mono filter_le_2)
  exact ⟨_, w, hw, h_approx_cond_3⟩

private theorem add_preserves_property_q {ρ κ ρ' κ' : Type} [DecidableEq ρ] [DecidableEq ρ']
    {Q : path_x Nat_index_type → Prop} {s : zeta_measure_structure Nat_index_type ρ κ} {s' : zeta_measure_structure Nat_index_type ρ' κ'} (hs : s.is_basis_x Q)
    (hs' : s'.is_basis_x Q) : (s.height_sum_le_bounded_arithmetic_instances_3 s').is_basis_x Q := by
  refine ⟨fun i => ?_, fun j => ?_⟩
  · cases i <;> simp [zeta_measure_structure.height_sum_le_bounded_arithmetic_instances_3, zeta_measure_structure.extract_fin_option, hs.1 _, hs'.1 _]
  · rcases j with j | j
    · obtain ⟨i, hi⟩ := hs.2 j
      exact ⟨.inl i, fun j' => by cases j' <;> simp [zeta_measure_structure.height_sum_le_bounded_arithmetic_instances_3, zeta_measure_structure.extract_fin_option, hi]⟩
    · obtain ⟨i, hi⟩ := hs'.2 j
      exact ⟨.inr i, fun j' => by cases j' <;> simp [zeta_measure_structure.height_sum_le_bounded_arithmetic_instances_3, zeta_measure_structure.extract_fin_option, hi]⟩

private theorem shift_sum_equals_card {ρ κ ρ' κ' : Type} [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ']
    {s : zeta_measure_structure Nat_index_type ρ κ} {s' : zeta_measure_structure Nat_index_type ρ' κ'} {sh w} (h : doubly_stochastic_support (s.height_sum_le_bounded_arithmetic_instances_3 s').v sh w) :
    ∑ i, sh (.inl i) = Fintype.card ρ := by
  have h1 : ∀ j i, w (.inr j) (.inl i) = 0 := fun j i => h.supp _ _ (by simp [zeta_measure_structure.height_sum_le_bounded_arithmetic_instances_3, zeta_measure_structure.extract_fin_option])
  have h2 : ∀ j i, w (.inl j) (.inr i) = 0 := fun j i => h.supp _ _ (by simp [zeta_measure_structure.height_sum_le_bounded_arithmetic_instances_3, zeta_measure_structure.extract_fin_option])
  simp_rw [← h.col, Fintype.sum_sum_type, h1, sum_const_zero, add_zero]
  rw [sum_comm]
  have h3 := fun j => h.row (.inl j)
  simp only [Fintype.sum_sum_type, h2, sum_const_zero, add_zero] at h3
  simp [h3]

private theorem approximation_structure_indexed_norm_entropy_fiber.shifted_join_lower_bound (Φ : approximation_structure_indexed_norm_entropy_fiber F I E) {ρ κ ρ' κ' : Type} [Fintype ρ]
    [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ'] {s : zeta_measure_structure Nat_index_type ρ κ}
    {s' : zeta_measure_structure Nat_index_type ρ' κ'} (c : ℝ) (hs : s.is_basis_x (modular_action_structure I E)) (hs' : s'.is_basis_x (modular_action_structure I E)) :
    Φ.q (s.height_sum_le_bounded_arithmetic_instances_3 s') + Fintype.card ρ * c ≤ Φ.q ((s.replace_coefficients_basis_system_property_preservation fun i => s.β i + c).height_sum_le_bounded_arithmetic_instances_3 s') := by
  obtain ⟨sh, w, hw, h_approx_cond_3⟩ := Φ.existence_of_zero_shift (add_preserves_property_q hs hs')
  have h : ∑ i, sh i * (Sum.elim (fun i => s.β i + c) s'.β i - (s.height_sum_le_bounded_arithmetic_instances_3 s').β i) =
      Fintype.card ρ * c := by
    rw [Fintype.sum_sum_type, ← shift_sum_equals_card hw, sum_mul]
    simp [zeta_measure_structure.height_sum_le_bounded_arithmetic_instances_3, zeta_measure_structure.extract_fin_option]
  rw [← h]
  exact h_approx_cond_3 _

theorem approximation_structure_indexed_norm_entropy_fiber.q_is_admissible (Φ : approximation_structure_indexed_norm_entropy_fiber F I E) : constant_shift_additivity_of_f I E Φ.q := by
  intro ρ κ ρ' κ' _ _ _ _ _ _ ⟨v, x, β⟩ s' c hs hs'
  have h := Φ.shifted_join_lower_bound (s := ⟨v, x, fun i => β i + c⟩) (-c) hs hs'
  have := Φ.shifted_join_lower_bound c hs hs'
  simp only [zeta_measure_structure.replace_coefficients_basis_system_property_preservation, add_neg_cancel_right] at h this ⊢
  linarith

theorem approximation_structure_indexed_norm_entropy_fiber.Q_leq_hom_subgroup (Φ : approximation_structure_indexed_norm_entropy_fiber F I E) (Z : flat_structure_indexed_norm_entropy_fiber F) : f_bounded_by_cone I E Φ.q (integrated_step_function Z.F) := by
  intro ρ κ _ _ _ s hs
  exact le_of_tendsto_of_tendsto (Φ.approximation_tendsto hs) ((Z.link s I E hs).mono_left filter_le_2)
    (((filter_eventually_first_ge_two_and_second_ge_I (I := I)).filter_mono filter_le_2).mono fun p hp =>
      count_monotone_in_val hs hp.2 _ (Φ.le p))

variable (C : minimal_flat_with_liouville_property) {ℓ : ℕ} (hℓ : ℓ.Prime)

def scaled_flat_construction (E : Finset ℝ) (p : ℕ × ℕ) : height_function_structure_indexed_norm_entropy_fiber (bool_or_finset_sum E) :=
  if h : 0 < Flat.eval_subst_valuation (test_vector E p.2 p.1) then C.bounded_lattice_hom_instance hℓ _ h
  else entropy_structure_instance C.F.tovaluation_class_entropy_decomposition_determinant_3 (test_vector E p.2 p.1)

theorem scaled_flat_G_equals_flat_value (p : ℕ × ℕ) : (scaled_flat_construction C hℓ E p).G = Flat.eval_subst_valuation (test_vector E p.2 p.1) := by
  unfold scaled_flat_construction
  split_ifs
  · rfl
  · exact C.F.flat_mean_sup_projection_equals_g _

theorem scaled_flat_g_formula (p : ℕ × ℕ) (S : Finset (bool_or_finset_sum E)) :
    (scaled_flat_construction C hℓ E p).g S = C.F.g fun v : S => test_vector E p.2 p.1 v := by
  unfold scaled_flat_construction
  split_ifs <;> rfl

theorem scaled_flat_val_bound (p : ℕ × ℕ) {X : bool_or_finset_sum E → Type} [∀ v, Fintype (X v)] (T : (∀ v, X v) → ℚ)
    (hT : Integral T) (h0 : T ≠ 0) :
    (scaled_flat_construction C hℓ E p).val T ≤ C.F.val (approx_of_leq_R T (test_vector E p.2 p.1)) := by
  unfold scaled_flat_construction
  split_ifs with h
  · exact integral_upper_bound_indexed_norm_entropy_fiber hℓ (C.F.flat_mean_sup_projection_equals_g _).le h (to_witness C hℓ _ le_rfl h) hT h0
  · exact le_rfl

private theorem positive_flat_quantity (F : Flat) (j : ℕ) {L : ℝ} (hL : 0 < L) :
    0 < Flat.eval_subst_valuation (test_vector E j L) := by
  rw [← F.flat_mean_sup_projection_equals_g]
  refine lt_of_lt_of_le ?_
    (F.monotone_of_G (y := ![0, !₂[0, L]]) ?_)
  · change 0 < F.tovaluation_class_entropy_decomposition_determinant_3.d _ _
    rw [F.dist_eq_3]
    simp [test_vector, EuclideanSpace.dist_eq, abs_of_pos hL, hL]
  · rintro _ ⟨i, rfl⟩
    fin_cases i
    exacts [⟨.inl false, by simp [test_vector]⟩, ⟨.inl true, by simp [test_vector]⟩]

theorem scaled_flat_val_scalar_shift (p : ℕ × ℕ) (hp : 0 < p.1) {X : bool_or_finset_sum E → Type} [∀ v, Fintype (X v)]
    (T : (∀ v, X v) → ℚ) (h0 : T ≠ 0) :
    (scaled_flat_construction C hℓ E p).val ((ℓ : ℚ) • T) = (scaled_flat_construction C hℓ E p).val T - 1 := by
  have h := positive_flat_quantity (E := E) C.F p.2 (Nat.cast_pos.2 hp)
  rw [scaled_flat_construction, dif_pos h]
  exact scalar_l_shift hℓ (C.F.flat_mean_sup_projection_equals_g _).le h (to_witness C hℓ _ le_rfl h) h0

private theorem prime_sum_log_bound_indexed_norm_entropy_fiber_4 (Z : flat_structure_indexed_norm_entropy_fiber C.F) {ρ κ : Type} [Fintype ρ] [DecidableEq ρ]
    [Fintype κ] [Nonempty ρ] {s : zeta_measure_structure Nat_index_type ρ κ} (hs : s.is_basis_x (modular_action_structure I E)) {P : Finset ℕ}
    (hP : ∀ ℓ ∈ P, ℓ.Prime) (ψ : ℕ → ℕ × ℕ → height_function_structure_indexed_norm_entropy_fiber (bool_or_finset_sum E))
    (hψ : ∀ ℓ (h : ℓ ∈ P), ψ ℓ = scaled_flat_construction C (hP ℓ h) E) :
    ∃ K : ℝ, ∀ᶠ p in seq_elem, ∃ x : ℕ × _ × _,
      (good_parameters_structure_coupling_entropy_bounds (entropy_structure_instance C.F.tovaluation_class_entropy_decomposition_determinant_3 (test_vector E p.2 p.1)) s I p.2 p.1 x.1 x.2.1 ∧
        valid_coupling s.v x.2.1 x.2.2) ∧
      ∑ ℓ ∈ P, Real.log ℓ * (entropy_like_expression_def (entropy_structure_instance C.F.tovaluation_class_entropy_decomposition_determinant_3 (test_vector E p.2 p.1)) s I p.2 p.1 -
          entropy_like_expression_def (ψ ℓ p) s I p.2 p.1) ≤
        Fintype.card ρ * (entropy_like_sum s.v (normalize_coupling x.2.2 x.1) - row_marginal_entropy (normalize_coupling x.2.2 x.1)) + K / p.1 := by
  obtain ⟨K, hK⟩ := existence_of_approximation_bound_coupling_entropy_bounds C hs (1 - integrated_step_function Z.F s)
  refine ⟨Fintype.card ρ * (K + ∑ ℓ ∈ P, Real.log ℓ), ?_⟩
  filter_upwards [filter_eventually_first_ge_two_and_second_ge_I (I := I),
    (Z.link s I E hs).eventually (lt_mem_nhds (sub_one_lt _))] with p hp hlt
  obtain ⟨n, τ, π, h1, h2, h3⟩ := hK p.2 p.1 hp.2 hp.1 ((neg_sub _ _).le.trans hlt.le)
  refine ⟨(n, τ, π), ⟨h1, h2⟩, h3 P (fun ℓ => ψ ℓ p) hP fun ℓ hℓ T => ?_⟩
  show (ψ ℓ p).val T = _
  rw [hψ ℓ hℓ, scaled_flat_construction, dif_pos (positive_flat_quantity C.F _ (L := p.1) (by linarith [hp.1]))]
  rfl

theorem bounded_q_difference (Z : flat_structure_indexed_norm_entropy_fiber C.F) {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ]
    (s : zeta_measure_structure Nat_index_type ρ κ) (hs : s.is_basis_x (modular_action_structure I E)) :
    ∃ K : ℝ, ∀ᶠ p in seq_elem, |entropy_like_expression_def (scaled_flat_construction C hℓ E p) s I p.2 p.1| ≤ K := by
  rcases isEmpty_or_nonempty ρ with hρ | hρ
  · exact ⟨0, Eventually.of_forall fun p => by simp [count_zero_when_empty]⟩
  obtain ⟨K, hK⟩ := prime_sum_log_bound_indexed_norm_entropy_fiber_4 C Z hs (P := {ℓ}) (fun _ h => mem_singleton.1 h ▸ hℓ)
    (fun _ => scaled_flat_construction C hℓ E) fun _ h => by obtain rfl := mem_singleton.1 h; rfl
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ π (a : ℝ), sub_probability_distribution s.v π →
      Real.log ℓ * a ≤ Fintype.card ρ * (entropy_like_sum s.v π - row_marginal_entropy π) + 1 → a ≤ M :=
    ⟨_, fun π a hπ h => (le_div_iff₀' (Real.log_pos (by exact_mod_cast hℓ.one_lt))).2
      (h.trans (add_le_add_left (mul_le_mul_of_nonneg_left hπ.optimal_upper_bound (Nat.cast_nonneg _)) 1))⟩
  refine ⟨|integrated_step_function Z.F s| + 1 + |M|, ?_⟩
  filter_upwards [hK, filter_eventually_first_ge_two_and_second_ge_I (I := I),
    (Tendsto.div_atTop (a := K) tendsto_const_nhds fst_tendsto_atTop).eventually (gt_mem_nhds one_pos),
    (Z.link s I E hs).eventually (Ioo_mem_nhds (sub_one_lt _) (lt_add_one _))]
    with p ⟨x, ⟨h1, h2⟩, h3⟩ hp hK1 ⟨hd, hu⟩
  simp only [sum_singleton] at h3
  have h4 := hM _ _ (h2.nonnegativity_of_normalized_coupling h1.pos h1.ne) (h3.trans (by linarith))
  have := count_monotone_in_val (φ := scaled_flat_construction C hℓ E p) (ψ := entropy_structure_instance C.F.tovaluation_class_entropy_decomposition_determinant_3 (test_vector E p.2 p.1))
    hs hp.2 p.1 (scaled_flat_val_bound C hℓ p)
  exact abs_le.2 ⟨by linarith [le_abs_self M, neg_abs_le (integrated_step_function Z.F s)],
    by linarith [le_abs_self (integrated_step_function Z.F s), abs_nonneg M]⟩

def make_flat_instance (Z : flat_structure_indexed_norm_entropy_fiber C.F) (I : Finset Nat_index_type) (E : Finset ℝ) : approximation_structure_indexed_norm_entropy_fiber C.F I E where
  Φ := scaled_flat_construction C hℓ E
  G_quadratic_expansion p _ := scaled_flat_G_equals_flat_value C hℓ p
  E_g_eq_algebraMap := scaled_flat_g_formula C hℓ
  le := scaled_flat_val_bound C hℓ
  bdd := bounded_q_difference C hℓ Z

open Classical in
def prime_indexed_flat_family (Z : flat_structure_indexed_norm_entropy_fiber C.F) (I : Finset Nat_index_type) (E : Finset ℝ) (ℓ : ℕ) : functional_on_states_type Nat_index_type :=
  if h : ℓ.Prime then (make_flat_instance C h Z I E).q else fun _ => 0

theorem equals_q (Z : flat_structure_indexed_norm_entropy_fiber C.F) :
    @prime_indexed_flat_family C Z I E ℓ = @approximation_structure_indexed_norm_entropy_fiber.q _ _ _ (make_flat_instance C hℓ Z I E) := by
  delta prime_indexed_flat_family
  simp [hℓ]

theorem prime_factorization_measure_bound (Z : flat_structure_indexed_norm_entropy_fiber C.F) (P : Finset ℕ) (hP : ∀ ℓ ∈ P, ℓ.Prime) :
    approximation_property_with_delta I E (integrated_step_function Z.F) P (prime_indexed_flat_family C Z I E) := by
  intro ρ κ _ _ _ s hs ε hε
  beta_reduce
  let ψ := fun ℓ => if h : Nat.Prime ℓ then scaled_flat_construction C h E else scaled_flat_construction C Nat.prime_two E
  have hq : ∀ ℓ ∈ P, Tendsto (fun p => entropy_like_expression_def (ψ ℓ p) s I p.2 p.1) ultrafilter_on_pairs
      (𝓝 (prime_indexed_flat_family C Z I E ℓ s)) := fun ℓ h => by
    rw [equals_q C (hP ℓ h)]
    simpa [ψ, dif_pos (hP ℓ h), make_flat_instance] using (make_flat_instance C (hP ℓ h) Z I E).approximation_tendsto hs
  rcases isEmpty_or_nonempty ρ with hρ | hρ
  · have h0 := tendsto_bilinear_zero_on_empty (Z.link s I E hs)
    obtain ⟨h1, h2⟩ := empty_index_shift_invariance (s := s) (J := integrated_step_function Z.F) fun β =>
      (tendsto_bilinear_zero_on_empty (Z.link _ I E (preservation_of_under_beta hs β))).trans h0.symm
    refine ⟨0, 0, h2, h1, ?_⟩
    refine (sum_eq_zero fun ℓ h => ?_).trans_le (by simp [entropy_like_sum, hε.le])
    simp [tendsto_bilinear_zero_on_empty (hq ℓ h), h0]
  obtain ⟨K, hK⟩ := prime_sum_log_bound_indexed_norm_entropy_fiber_4 C Z hs hP ψ fun ℓ h => dif_pos (hP ℓ h)
  obtain ⟨f, hf⟩ := hK.choice
  obtain ⟨w, hw, h_approx_cond_3, hc⟩ := limit_matrix_convergence (π := fun p => (f p).2.2) C.F hs
    (fun p => entropy_structure_instance C.F.tovaluation_class_entropy_decomposition_determinant_3 (test_vector E p.2 p.1)) (fun _ _ _ _ _ _ => le_rfl) (integrated_step_function Z.F)
    (fun β => (Z.link _ I E (preservation_of_under_beta hs β)).mono_left filter_le_2)
    ((hf.filter_mono filter_le_2).mono fun _ h => h.1)
  refine ⟨_, w, h_approx_cond_3, hw, ?_⟩
  have := le_of_tendsto_of_tendsto (tendsto_finsetSum P fun ℓ h =>
    (((Z.link s I E hs).mono_left filter_le_2).sub (hq ℓ h)).const_mul (Real.log ℓ))
    (hc.add (const_div_fst_tendsto_zero K)) ((hf.filter_mono filter_le_2).mono fun _ h => h.2)
  linarith

end entropy_decomposition_determinant.indexed_norm_entropy_fiber
