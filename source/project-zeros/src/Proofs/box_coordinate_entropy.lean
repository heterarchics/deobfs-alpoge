module

public import Proofs.box_coordinate_bounds
public import Proofs.transport_shift_bounds
public import Proofs.uniform_independence_norm
public import Proofs.product_metric_decomp
public import Proofs.row_update_equidistribution
public import Proofs.zmod_lift_independence
public import Proofs.coboundary_entropy

@[expose] public section

open scoped NNReal

noncomputable section

namespace spectral_character_approximation.canonical_submodule_pair.box_coordinate_decomposition

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.canonical_submodule_pair

theorem zero_add_eq {A : matroid_structure_entropy_decomposition_determinant_3} (x : A.M.F) : (0 : A.M.F) ⊞₂ x = x := by
  have h := op_smul_add (0 : ℝ≥0) 1 x
  rwa [normed_smul_metric_space.zero_smul', one_smul, zero_add, one_smul] at h

theorem product_metric_triangle {A : matroid_structure_entropy_decomposition_determinant_3} {ι : Type} (s : Finset ι) (u u' : ι → A.M.F) :
    dist (span_of_finset_pairwise s u) (span_of_finset_pairwise s u') ≤ ∑ i ∈ s, dist (u i) (u' i) := by
  unfold span_of_finset_pairwise
  rw [← Finset.sum_map_toList]
  induction s.toList with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (op_lipschitz _ _ _ _).trans (add_le_add le_rfl ih)

variable {σ Pl h_pl_type : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] (e : root_continuity_and_factorization Pl h_pl_type σ)

def lift_index_to_upper (β : σ) : σ :=
  match e.symm β with
  | Sum.inl (π, _) => e.up π
  | Sum.inr _ => β

def box_coordinate_bit {q : σ → ℕ} (v : ℤ) (X : Box q) (α : σ) : Fin 2 :=
  match e.symm α with
  | Sum.inl (π, i) => if i = 0 then e.box_sign_indicator v X π else 0
  | Sum.inr _ => 0

def box_coordinate_weight (q : σ → ℕ) (α : σ) (c : Fin 2) : ℤ :=
  match e.symm α with
  | Sum.inl (_, i) => if i = 0 then (q α : ℤ) * (c : ℕ) else 0
  | Sum.inr _ => 0

omit [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] in
theorem box_decomposition_eq_weighted_bit {q : σ → ℕ} [∀ α, NeZero (q α)] {v : ℤ} (boolean_component_weight : 0 ≤ v)
    (h_val_pos : ∀ π, v * q (e.lo π) ≤ q (e.up π)) (X : Box q) (α : σ) :
    box_coordinate_extraction e v X α = box_coordinate_weight e q α (box_coordinate_bit e v X α) := by
  obtain ⟨x, rfl⟩ := e.surjective α
  rcases x with ⟨π, i⟩ | j
  · obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    · simp only [box_coordinate_extraction, box_coordinate_weight, box_coordinate_bit, Equiv.symm_apply_apply, ite_true, root_continuity_and_factorization.box_sign_indicator]
      rcases binary_valued e boolean_component_weight h_val_pos X π  with h | h <;> simp [h]
    · simp [box_coordinate_extraction, box_coordinate_weight]
  · simp [box_coordinate_extraction, box_coordinate_weight]

def box_zmod_equiv (Q₀ q : σ → ℕ) :
    Box Q₀ × Box q ≃ ∀ α, ZMod (Q₀ α) × ∀ b : {β // lift_index_to_upper e β = α}, ZMod (q b.1) where
  toFun p α := (p.1 α, fun b => p.2 b.1)
  invFun r := (fun α => (r α).1, fun β => (r (lift_index_to_upper e β)).2 ⟨β, rfl⟩)
  left_inv _ := rfl
  right_inv r := by
    funext α
    refine Prod.ext rfl (funext fun b => ?_)
    obtain ⟨β, rfl⟩ := b
    rfl

theorem entropy_bound_with_box {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {q Q₀ : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (Q₀ α)]
    {v : ℤ} (boolean_component_weight : 0 ≤ v) (h_val_pos : ∀ π, v * q (e.lo π) ≤ q (e.up π)) (prod_monic : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q₀ α)
    {st : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.field_sieve_data sc (Q₀ α) (st α)) :
    Le (fun b X => box_offset_by_extraction e v b X) (approximation_data_field_sieve_construction.iInf_mem_x fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) (perturbed_element_construction 1 (e.box_sign_indicator v) (zero_2 : approximation_data_field_sieve_construction w (Box q)))
      (Fintype.card σ * (50 * sc.e + 20 * entropy_growth_bound (2 * (sc.T ^ 10)⁻¹ + 2 * sc.τ) sc.T)) := by
  refine ⟨fun d => (Equiv.addRight (fun α => ((box_coordinate_extraction e v d α : ℤ) : ZMod (Q₀ α)))).bijective, fun A X h_mul_le_16 => ?_⟩
  set B : ∀ α, product_finite_type → ZMod (Q₀ α) := fun α o => A o α with b_def
  set W : ∀ α, product_finite_type → Fin 2 := fun α o => box_coordinate_bit e v (X o) α with h_span
  set E : ∀ α, product_finite_type → ZMod (Q₀ α) × ∀ b : {β // lift_index_to_upper e β = α}, ZMod (q b.1) :=
    fun α o => (A o α, fun b => X o b.1) with h_e_def_3
  have hR : uniform_random_variable fun o α => E α o := independent_family_measure.indep_equiv_map h_mul_le_16 (box_zmod_equiv e Q₀ q)
  obtain ⟨h_galois_scaling, hRI⟩ := indep_pi_iff.mp hR
  have hBX : ∀ α, uniform_random_variable (B α) ∧ Indep (B α) (fun o => (E α o).2) := fun α =>
    let h := indep_pair_iff_probabilistic_independence_bounds_3.mp (h_galois_scaling α); ⟨h.1, h.2.2⟩
  have h_sign_zmod2 : ∀ α, measurable_wrt (W α) (fun o => (E α o).2) := by
    intro α ω ω' h
    obtain ⟨x, rfl⟩ := e.surjective α
    rcases x with ⟨π, i⟩ | j
    · obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
      · have hu : lift_index_to_upper e (e.up π) = e (Sum.inl (π, 0)) := by simp [lift_index_to_upper, root_continuity_and_factorization.up]
        have hl : lift_index_to_upper e (e.lo π) = e (Sum.inl (π, 0)) := by simp [lift_index_to_upper, root_continuity_and_factorization.lo, root_continuity_and_factorization.up]
        have h1 : X ω (e.up π) = X ω' (e.up π) := congrFun h ⟨e.up π, hu⟩
        have h2 : X ω (e.lo π) = X ω' (e.lo π) := congrFun h ⟨e.lo π, hl⟩
        simp only [h_span, box_coordinate_bit, Equiv.symm_apply_apply, ite_true, root_continuity_and_factorization.box_sign_indicator, root_continuity_and_factorization.eval_sum_x, h1, h2]
        rfl
      · simp [h_span, box_coordinate_bit]
    · simp [h_span, box_coordinate_bit]
  have h_wronskian_vanish : ∀ α, Indep (B α) (W α) := fun α => (hBX α).2.mono (fun _ _ h => h) (h_sign_zmod2 α)
  have h_covering_prop : ∀ α, Loc (W α) := fun α => (h_wronskian_vanish α).2.1
  have local_hyp : mutually_independent fun α => shifted_pair (B α) (W α) := mutually_independent.equidistribution_transfer_additive_combinatorics_sieve hRI fun α ω ω' h => by
    have h1 : B α ω = B α ω' := congrArg Prod.fst h
    have h2 : W α ω = W α ω' := h_sign_zmod2 α ω ω' (congrArg Prod.snd h)
    simp only [shifted_pair, h1, h2]
  have h_weight_bounded_3 : mutually_independent W := mutually_independent.equidistribution_transfer_additive_combinatorics_sieve hRI fun α ω ω' h => h_sign_zmod2 α ω ω' (congrArg Prod.snd h)
  have h_bounded_2 : ∀ α, uniform_random_variable (B α) := fun α => (hBX α).1
  have spectrum_map_composition_2 : kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o => e.box_sign_indicator v (X o)) = kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o α => W α o) := by
    refine row_update_energy_increment.equidistribution_implies_equal_expectation (fun ω ω' h => ?_) (fun ω ω' h => ?_)
    · funext π
      have h3 := congrFun h (e.up π)
      simpa [h_span, box_coordinate_bit, root_continuity_and_factorization.up] using h3
    · funext α
      simp only [h_span, box_coordinate_bit]
      rw [h]
  have zmod_two_2 : kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o α => W α o) = span_of_finset_pairwise Finset.univ fun α => kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (W α) :=
    (product_of_local_spaces w.A h_weight_bounded_3 h_covering_prop).symm
  have h_approx_cond_14 : ∀ α, (fun o => box_offset_by_extraction e v (A o) (X o) α) = shift_label (B α) (fun o => box_coordinate_weight e q α (W α o)) := by
    intro α
    funext o
    simp only [box_offset_by_extraction, shift_label, b_def, h_span, box_decomposition_eq_weighted_bit e boolean_component_weight h_val_pos]
  have proper_analytic_data_4 : ∀ α, uniform_random_variable (shift_label (B α) (fun o => box_coordinate_weight e q α (W α o))) := fun α =>
    (Indep.rel_update (h_bounded_2 α) (h_wronskian_vanish α) fun c => Equiv.addRight ((box_coordinate_weight e q α c : ℤ) : ZMod (Q₀ α))).1
  have hx0 : ∀ α, ((J α).Y (B α)).step_mean = 0 ∧ stabilizer_of_coloring (shifted_pair (B α) (W α)) ((J α).Y (B α)) := fun α =>
    ⟨(J α).toapproximation_structure_field_sieve_construction.mean _ (h_bounded_2 α), ((J α).toapproximation_structure_field_sieve_construction.fix _ (h_bounded_2 α)).mono fun ω ω' h => congrArg Prod.fst h⟩
  have hx1 : ∀ α, ((J α).Y (shift_label (B α) (fun o => box_coordinate_weight e q α (W α o)))).step_mean = 0 ∧
      stabilizer_of_coloring (shifted_pair (B α) (W α)) ((J α).Y (shift_label (B α) (fun o => box_coordinate_weight e q α (W α o)))) := fun α =>
    ⟨(J α).toapproximation_structure_field_sieve_construction.mean _ (proper_analytic_data_4 α), ((J α).toapproximation_structure_field_sieve_construction.fix _ (proper_analytic_data_4 α)).mono fun ω ω' h => by
      have h1 : B α ω = B α ω' := congrArg Prod.fst h
      have h2 : W α ω = W α ω' := congrArg Prod.snd h
      simp only [shift_label, h1, h2]⟩
  have hy : ∀ α, (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (W α)).step_mean = 0 ∧ stabilizer_of_coloring (shifted_pair (B α) (W α)) (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (W α)) :=
    fun α => ⟨localized_coboundary_vanishes _ (h_covering_prop α), (W_Z_satisfies_predicate (h_covering_prop α)).mono fun ω ω' h => congrArg Prod.snd h⟩
  have poly_f := (block_2 local_hyp hx0 hy).1
  have r1 := (block_2 local_hyp hx1 hy).1
  have hH : ∀ α, H (W α) ≤ sc.G := fun α => by
    have h1 := entropy_upper_bound_log_card (h_covering_prop α)
    norm_num at h1
    linarith [sc.sc_T_lower_bound, sc.t_upper_bound, Real.log_two_lt_d9]
  have cumulative_implication : (4 : ℝ) ≤ sc.T ^ 10 :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) sc.sc_T_lower_bound 10)
  have h_tau0_nonneg : (sc.T ^ 10)⁻¹ ≤ 1 / 4 := by
    have h1 := inv_anti₀ (by norm_num : (0 : ℝ) < 4) cumulative_implication
    simpa [one_div] using h1
  have hκ : ∀ α c, |(box_coordinate_weight e q α c : ℝ)| ≤ (sc.T ^ 10)⁻¹ * Q₀ α := by
    intro α c
    have hq : (q α : ℝ) ≤ (sc.T ^ 10)⁻¹ * Q₀ α := by
      rw [le_inv_mul_iff₀ (by positivity)]
      linarith [prod_monic α]
    have h0 : (0 : ℝ) ≤ (sc.T ^ 10)⁻¹ * Q₀ α := by positivity
    obtain ⟨x, rfl⟩ := e.surjective α
    rcases x with ⟨π, i⟩ | j
    · by_cases hi : i = 0
      · subst hi
        fin_cases c <;> simp [box_coordinate_weight] <;> linarith
      · simpa [box_coordinate_weight, hi] using h0
    · simpa [box_coordinate_weight] using h0
  have hgoal : dist (span_of_finset_pairwise Finset.univ (fun α => (J α).Y (B α)) ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o α => W α o))
      (span_of_finset_pairwise Finset.univ (fun α => (J α).Y (shift_label (B α) (fun o => box_coordinate_weight e q α (W α o)))) ⊞₂
        kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o α => W α o)) ≤
      Fintype.card σ * (50 * sc.e + 20 * entropy_growth_bound (2 * (sc.T ^ 10)⁻¹ + 2 * sc.τ) sc.T) := by
    rw [zmod_two_2, poly_f, r1]
    refine (product_metric_triangle _ _ _).trans ?_
    refine (Finset.sum_le_sum (g := fun _ => 50 * sc.e + 20 * entropy_growth_bound (2 * (sc.T ^ 10)⁻¹ + 2 * sc.τ) sc.T)
      fun α _ => ?_).trans (le_of_eq ?_)
    · rw [dist_comm]
      exact main_construction_data_additive_combinatorics_sieve.field_sieve_data.dist_bound_with_tau0 w (J α) (h_bounded_2 α) (h_covering_prop α) (h_wronskian_vanish α) (hH α) (box_coordinate_weight e q α) h_tau0_nonneg (hκ α)
    · simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h_sum_elim_eq : (fun α => (J α).toapproximation_structure_field_sieve_construction.Y (fun o => box_offset_by_extraction e v (A o) (X o) α)) =
      fun α => (J α).Y (shift_label (B α) (fun o => box_coordinate_weight e q α (W α o))) := funext fun α => by rw [h_approx_cond_14 α]
  change dist (span_of_finset_pairwise Finset.univ (fun α => (J α).toapproximation_structure_field_sieve_construction.Y (fun o => A o α)) ⊞₂
      ((0 : w.A.M.F) ⊞₂ (1 : ℝ≥0) • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => e.box_sign_indicator v (X o)))
      (span_of_finset_pairwise Finset.univ (fun α => (J α).toapproximation_structure_field_sieve_construction.Y (fun o => box_offset_by_extraction e v (A o) (X o) α)) ⊞₂
      ((0 : w.A.M.F) ⊞₂ (1 : ℝ≥0) • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => e.box_sign_indicator v (X o))) ≤ _
  rw [one_smul, zero_add_eq, spectrum_map_composition_2, h_sum_elim_eq]
  exact hgoal

end spectral_character_approximation.canonical_submodule_pair.box_coordinate_decomposition
