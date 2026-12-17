module

public import Proofs.sieve_predicate_ops
public import Proofs.predicate_height_bounds
public import Proofs.mgf_diophantine_transfer
public import Proofs.approximation_transfer_2
public import Proofs.free_lattice_independence
public import Proofs.finset_sum_cone_lemmas
public import Proofs.probabilistic_independence_bounds_4
public import Proofs.independent_family_props
public import Proofs.independent_rename_partition

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.canonical_submodule_pair

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure

private theorem product_reindexing_Y {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] {Γ : ι × κ → Type} [∀ p, Fintype (Γ p)] (F : ∀ p, approximation_data_field_sieve_construction w (Γ p))
    (X : product_finite_type → ∀ p, Γ p) (hX : uniform_random_variable X) :
    (approximation_data_field_sieve_construction.iInf_mem_x F).Y X = (approximation_data_field_sieve_construction.iInf_mem_x fun i => approximation_data_field_sieve_construction.iInf_mem_x fun a => F (i, a)).Y (fun o i a => X o (i, a)) := by
  obtain ⟨hU, hI⟩ := (indep_pi_iff (E := fun p ω => X ω p)).mp hX
  have hx : ∀ p, is_nonpositive_on_special_set ((F p).Y fun ω => X ω p) ∧ stabilizer_of_coloring (fun ω => X ω p) ((F p).Y fun ω => X ω p) :=
    fun p => ⟨zero_implies_vanishing_under_hypothesis w.A.prod ((F p).mean _ (hU p)), (F p).fix _ (hU p)⟩
  obtain ⟨K, hK, hmem, -⟩ := exists_normed_set_containing_family hI hx
  exact hK.finset_sum_fubini hmem

private theorem chinese_remainder_bijectivity_zmod_equidistribution_main {ι : Type} {Q q : ι → ℕ} (d : ∀ α, ZMod (q α)) :
    Function.Bijective fun a : (∀ α, ZMod (Q α)) => zmod_shift_add a d := by
  constructor
  · intro a b hab
    funext α
    have := congrFun hab α
    simpa [zmod_shift_add] using this
  · intro b
    refine ⟨fun α => b α - ((d α).val : ZMod (Q α)), ?_⟩
    funext α
    simp [zmod_shift_add]

private theorem sqrt_sum_bound_admissible_function_sieve {N M : ℕ} {a b : ℝ} (ha : 0 ≤ a * Real.sqrt M) (hb : 0 ≤ b) :
    Real.sqrt (∑ _i : Fin N, (a * Real.sqrt M) ^ 2) ≤ (a + b) * Real.sqrt ((N * M : ℕ) : ℝ) := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq ha, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _)]
  have h1 := Real.sqrt_nonneg (N : ℝ)
  have h2 := Real.sqrt_nonneg (M : ℝ)
  nlinarith [mul_nonneg (mul_nonneg hb h1) h2]

theorem existence_of_enlarged_system : ∃ c : ℕ, ∀ {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U zc z : ℝ}
    {σ : Type} [Fintype σ] [DecidableEq σ] {P : σ → grid_function_type} {q : σ → ℕ} [∀ α, NeZero (q α)]
    {D R o ε S S₁ radius_val : ℝ}
    (N : ℕ) {ν : ℝ},
    zmod_equidistribution_main.sieve_condition sc → sc.e ≤ (sc.T ^ c)⁻¹ → zeta_root_condition w sc h η m k₀ k₁ lo (U + 30 * Real.log sc.T) zc →
    (∀ α, (P α).valid_encoding_structure_conditional_midpoint_protocol m k₀ k₁) → (∀ α, zc ≤ Real.log (q α)) → (∀ α, Real.log (q α) ≤ z) → 1 ≤ z →
    (Fintype.card σ : ℝ) * z ≤ sc.T ^ (1 / 1000 : ℝ) → matrix_word_data.parameter_constraints_predicate_height_bounds S S₁ radius_val → R ≤ S₁ / 2 →
    (Fintype.card σ : ℝ) * z ≤ S₁ → D ≤ S / 10 ^ 10 → (∀ α, Real.log (q α) + 30 * Real.log sc.T ≤ U) →
    lo + (c + 30) * Real.log sc.T ≤ U → zc ≤ lo → U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) →
    1 ≤ N → (N : ℝ) ≤ S₁ → N * D ≤ S / 10 ^ 10 → R ^ 2 ≤ N → 1 ≤ ν + o → 1 ≤ Fintype.card σ →
    ∀ s : approximation_data_admissible_function_sieve w sc h η P q D R o ε,
      y_common_value s.y ≤ ν →
      ∃ s' : approximation_data_admissible_function_sieve w sc h η (fun p : Fin N × σ => P p.2) (fun p : Fin N × σ => q p.2)
          (N * D + S₁ ^ 5 * Real.log S) (10 * Real.sqrt N * (ν + o + 1) * Real.log S₁)
          (Real.sqrt N * o + 1 / S₁) (ε + o₁ sc),
        s'.y = lift_box_to_sum N s.y ∧ ∀ δ : ℝ, zmod_equidistribution_main.lwe_rounding_error_bound sc (approx_bound_fn h η P) s.y lo U δ →
          zmod_equidistribution_main.lwe_rounding_error_bound sc (approx_bound_fn h η fun p : Fin N × σ => P p.2) s'.y lo (U - 10 * Real.log sc.T) (δ + o₁ sc) := by
  refine ⟨0, ?_⟩
  intro w sc h η m k₀ k₁ lo U zc z σ _ _ P q _ D R o ε S S₁ radius_val N ν hT hce hSup hP coeff_complex_height_bound hz coordinate_satisfies_H h_m_le_z hr hRS
    apply_lemma h_last_hyp_2 tail_in_u hlo xu4_le_z hUT hN1 h_contradiction h_nonneg_product_15 h_s_eq h_transfer_2 h_card_bound_7 s hν
  have hS₁ : (10 : ℝ) ^ 9 ≤ S₁ := hr.h_height_lower_bound_2
  have hS : (100 : ℝ) ≤ S := hr.s_lower_bound_2
  have analytic_approx : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 10)) hT.1
  have h_log_abs_norm : 0 ≤ Real.log sc.T := Real.log_nonneg analytic_approx
  have ho₁ : 0 ≤ o₁ sc := Real.rpow_nonneg (by linarith) _
  have h_intro_var_28 := diophantine_approximation_transfer_predicate_height_bounds hr (by linarith) h_contradiction (by linarith) s.rat hν h_s_eq h_transfer_2
  refine ⟨⟨fun p => s.ζ p.2, fun p => s.good p.2, lift_box_to_sum N s.y, predicate_preserved_under_map (box_finite_product_slice_is_valid N) h_intro_var_28, ?_⟩,
    rfl, ?_⟩
  · intro X hX
    have reindexed_product := (corner_distance_structure.iInf_mem_x fun _ : Fin N => s.Z_satisfies_relation).preimage_2 (box_finite_product_slice_is_valid N (q := q)) X hX
    have hε : 0 ≤ ε * Real.sqrt (Fintype.card σ) := by
      obtain ⟨E, -, -, hE, -⟩ := exists_power_r_divisors (Box q) ∅
      exact le_trans dist_nonneg (s.Z_satisfies_relation E hE)
    rw [product_reindexing_Y (fun p : Fin N × σ => (s.ζ p.2).toapproximation_data_field_sieve_construction) X hX]
    refine le_trans reindexed_product ?_
    rw [Fintype.card_prod, Fintype.card_fin]
    exact sqrt_sum_bound_admissible_function_sieve hε ho₁
  · intro δ hA Q _ hQq hQb J
    have h_indicator_eval : ∀ i : Fin N, Le zmod_shift_add (approximation_data_field_sieve_construction.iInf_mem_x fun α => (J (i, α)).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) s.y
        (δ * Real.sqrt (Fintype.card σ)) := fun i =>
      hA (fun α => Q (i, α)) (fun α => hQq (i, α))
        (fun α => ⟨(hQb (i, α)).1, (hQb (i, α)).2.trans (by linarith)⟩) (fun α => J (i, α))
    have hδ : 0 ≤ δ * Real.sqrt (Fintype.card σ) := by
      obtain ⟨E, -, -, hE, -⟩ := exists_power_r_divisors ((∀ α, ZMod (Q ((⟨0, by omega⟩ : Fin N), α))) × Box q) ∅
      exact le_trans dist_nonneg ((h_indicator_eval ⟨0, by omega⟩).2 (fun o => (E o).1) (fun o => (E o).2) hE)
    have reindexed_product := le_pi_root_sum_square (act := fun i => @zmod_shift_add σ (fun α => Q (i, α)) q)
      (F := fun i => approximation_data_field_sieve_construction.iInf_mem_x fun α => (J (i, α)).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) (G := fun _ => s.y)
      (δ := fun _ => δ * Real.sqrt (Fintype.card σ)) h_indicator_eval
    refine ⟨fun d => chinese_remainder_bijectivity_zmod_equidistribution_main d, fun A X h_mul_le_16 => ?_⟩
    have hA' : uniform_random_variable A := indep_fst (E := A) (E' := X) h_mul_le_16
    let sh : (∀ p : Fin N × σ, ZMod (Q p)) × (∀ p : Fin N × σ, ZMod (q p.2)) ≃
        (∀ p : Fin N × σ, ZMod (Q p)) × (∀ p : Fin N × σ, ZMod (q p.2)) :=
      { toFun := fun c => (zmod_shift_add c.1 c.2, c.2)
        invFun := fun c => (fun p => c.1 p - ((c.2 p).val : ZMod (Q p)), c.2)
        left_inv := fun c => by ext p <;> simp [zmod_shift_add]
        right_inv := fun c => by ext p <;> simp [zmod_shift_add] }
    have hB : uniform_random_variable fun o => zmod_shift_add (A o) (X o) :=
      indep_fst (E := fun o => zmod_shift_add (A o) (X o)) (E' := X) (indep_equiv_map h_mul_le_16 sh)
    let curry_pair : (∀ p : Fin N × σ, ZMod (Q p)) × (∀ p : Fin N × σ, ZMod (q p.2)) ≃
        (∀ i : Fin N, ∀ α, ZMod (Q (i, α))) × (Fin N → Box q) :=
      { toFun := fun c => (fun i α => c.1 (i, α), box_finite_product_slice N c.2)
        invFun := fun c => (fun p => c.1 p.1 p.2, fun p => c.2 p.1 p.2)
        left_inv := fun c => rfl
        right_inv := fun c => rfl }
    have term_xkzjdq := indep_equiv_map h_mul_le_16 curry_pair
    have hn := reindexed_product.2 (fun o i α => A o (i, α)) (fun o => box_finite_product_slice N (X o)) term_xkzjdq
    rw [product_reindexing_Y (fun p : Fin N × σ => (J p).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) A hA',
      product_reindexing_Y (fun p : Fin N × σ => (J p).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) _ hB]
    refine le_trans hn ?_
    rw [Fintype.card_prod, Fintype.card_fin]
    exact sqrt_sum_bound_admissible_function_sieve hδ ho₁

end spectral_character_approximation.canonical_submodule_pair
