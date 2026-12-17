module

public import Proofs.ultrafilter_prime_limit
public import Proofs.entropy_modular_bounds

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace entropy_decomposition_determinant.measure_minkowski_constructions

namespace ultrafilter_growth_data
open entropy_asymptotic_bounds
variable {R : ultrafilter_growth_data} {σ τ : Type} [Fintype σ] [Fintype τ]
theorem perturbation_preserves_regularity {Z : indexed_integer_family_abbrev} {z} {V : τ → indexed_integer_family_abbrev} (h : R.distribution_approximation Z z) (l : ∀ β i, Loc (V β i)) (hi : R.joint_independence Z V)
    (f : ℕ → (τ → ℤ) → ℤ)
    (hb : ∃ C : ℝ, R.equiv_structure (fun i ω => f i fun β => V β i ω) fun i => C * Real.exp (z i) / R.J i) :
    R.distribution_approximation (fun i ω => Z i ω + f i fun β => V β i ω) z ∧ R.joint_independence (fun i ω => Z i ω + f i fun β => V β i ω) V := by
  obtain ⟨C, hb⟩ := hb
  obtain ⟨zmod_q_independence, hz, -⟩ := equivalence_loc_and_distribution_bound.1 h
  have pairwise_condition_2 := fun i => probabilistic_independence_bounds.Loc.Sub_prod fun β => l β i
  refine joint_entropy_with_auxiliary.joint_entropy_implies_r_and_indep ?_ (fun i => ((zmod_q_independence i).computable_pair_computable_function_closure_5_2 (pairwise_condition_2 i)).comp fun c => c.1 + f i c.2) l hz
  refine bigO_transitivity_via_nonneg (IsBigO.add (r_and_indep_implies_joint_entropy h hi) (IsBigO.add (constant_over_J_is_negligible (2 * |C|)) hb)) (fun _ => total_variation_nonneg _ _) ?_
  filter_upwards [J_eventually_positive] with i left_kernel_of_one_minus_eps
  refine (entropy_shift_bound (zmod_q_independence i) (pairwise_condition_2 i) (z i) (f i) (C * Real.exp (z i) / R.J i)).trans (le_of_eq ?_)
  rw [abs_div, abs_mul, abs_of_pos left_kernel_of_one_minus_eps, abs_of_pos (Real.exp_pos _)]
  congr 2
  field_simp
theorem update_preserves_independence_ultrafilter_limit_independence_2 [DecidableEq σ] {Z : σ → indexed_integer_family_abbrev} {z : σ → ℕ → ℝ} (h : R.indexed_family_independence Z z) (α : σ)
    (f : ℕ → (σ → ℤ) → ℤ) (hf : ∀ i, DependsOn (f i) {α}ᶜ)
    (hb : ∃ C : ℝ, R.equiv_structure (fun i ω => f i fun β => Z β i ω) fun i => C * Real.exp (z α i) / R.J i) :
    R.indexed_family_independence (Function.update Z α fun i ω => Z α i ω + f i fun β => Z β i ω) z ∧
      R.vector_disagreement_negligible Z (Function.update Z α fun i ω => Z α i ω + f i fun β => Z β i ω) := by
  let e : {β // β ≠ α} ↪ σ := Function.Embedding.subtype _
  let g : ℕ → ({β // β ≠ α} → ℤ) → ℤ := fun i v => f i fun β => if hβ : β = α then 0 else v ⟨β, hβ⟩
  have hg : ∀ i ω, (g i fun β => (Z ∘ e) β i ω) = f i fun β => Z β i ω := fun i ω =>
    hf i fun β hβ => dite_eq_right hβ
  have h₁ := perturbation_preserves_regularity (h.implies_pointwise α) (V := Z ∘ e) (fun β i => h.1 _ i) (h.implies_independent α e fun β => β.2) g
    (by simpa only [hg] using hb)
  simp only [hg] at h₁
  have h₂ := ((h.comp e).option h₁.1 h₁.2).comp (Equiv.optionSubtypeNe α).symm.toEmbedding
  have h₃ : R.indexed_family_independence (Function.update Z α fun i ω => Z α i ω + f i fun β => Z β i ω) z := by
    convert h₂ using 1 <;> funext β <;> by_cases hβ : β = α
    · simp [hβ]
    · simp [hβ, e]
    · simp [hβ]
    · simp [hβ, e]
  exact ⟨h₃, h.congr_right_2 h₃⟩
theorem scaled_sum_regularity {Z₁ Z₀ : indexed_integer_family_abbrev} {z} {V : τ → indexed_integer_family_abbrev} (l₁ : ∀ i, Loc (Z₁ i)) (l₀ : ∀ i, Loc (Z₀ i)) (l : ∀ β i, Loc (V β i))
    (hz : R.sequence_growth_bounds z) (u : ℕ → ℕ) (hu : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ u i ∧ R.J i * u i ≤ Real.exp (z i))
    (h : R.negligible_vs_inverse_J fun i => commute_with_ring_hom (homogeneous_prime_annihilator.map fun ω => ((Z₁ i ω, Z₀ i ω), fun β => V β i ω))
      (((eventually_height_and_prime_bounds_3 (z i - Real.log (u i))).prod (ProbabilityTheory.uniformOn (Set.Ico (0 : ℤ) (u i)))).prod
        (homogeneous_prime_annihilator.map fun ω β => V β i ω))) :
    R.distribution_approximation (const_nat_is_pred u • Z₁ + Z₀) z ∧ R.joint_independence (const_nat_is_pred u • Z₁ + Z₀) V := by
  refine joint_entropy_with_auxiliary.joint_entropy_implies_r_and_indep ?_ (fun i => ((l₁ i).computable_pair_computable_function_closure_5_2 (l₀ i)).comp fun c => u i * c.1 + c.2) l hz
  refine bigO_transitivity_via_nonneg (IsBigO.add h (ratio_2u_over_exp_is_negligible (hu.mono fun _ h => h.2))) (fun _ => total_variation_nonneg _ _) ?_
  filter_upwards [hu] with i hu
  have := product_measure_is_probability_measure_minkowski_constructions (z i) hu.1
  exact (entropy_map_bound ((l₁ i).computable_pair_computable_function_closure_5_2 (l₀ i)) (probabilistic_independence_bounds.Loc.Sub_prod fun β => l β i) _ _ fun c => (u i : ℤ) * c.1 + c.2).trans
    (add_le_add le_rfl (kl_recomposition_backward _ hu.1))
theorem indexed_family_independence.unit_is_type_fn {Z : σ → indexed_integer_family_abbrev} {z} (h : R.indexed_family_independence Z z) : R.good_data_structure_galois_lattice_torsion Z fun α => R.weight_function_sieve_bilinear_intersection_axioms (z α) := by
  intro Q h1 hE hQ
  have hα : ∀ α, R.negligible_vs_inverse_J fun i => commute_with_ring_hom ((eventually_height_and_prime_bounds_3 (z α i)).map fun x => x % (Q α i : ℤ)) (uniform_on_integer_interval (Q α i)) := fun α => by
    rcases hQ α with hQ | hQ
    · simp only [hQ, Pi.one_apply, Nat.cast_one, mod_one_is_trivial, total_variation_self_zero]
      exact isBigO_zero _ _
    · exact bigO_transitivity_via_nonneg (ratio_2u_over_exp_is_negligible (J_times_Q_le_exp_eventually (h.2.1 α) (h1 α) (hE α) hQ)) (fun _ => total_variation_nonneg _ _)
        (Eventually.of_forall fun i => kl_remainder_projection_bound _ (h1 α i))
  refine bigO_transitivity_via_nonneg (IsBigO.add h.2.2 (IsBigO.sum (s := Finset.univ) fun α _ => hα α)) (fun _ => total_variation_nonneg _ _)
    (Eventually.of_forall fun i => ?_)
  exact (entropy_modular_decomposition (fun α => h.1 α i) _ (fun α => by exact_mod_cast h1 α i) _).trans
    (add_le_add le_rfl ((kl_pi_modular_bound _ _ fun α => h1 α i).trans_eq (by rw [Finset.sum_apply])))
theorem good_data_structure_galois_lattice_torsion.comp {Z : σ → indexed_integer_family_abbrev} {t} (h : R.good_data_structure_galois_lattice_torsion Z t) (l : ∀ α i, Loc (Z α i)) (e : τ ↪ σ) : R.good_data_structure_galois_lattice_torsion (Z ∘ e) (t ∘ e) := by
  intro Q h1 hE hQ
  let Q' : σ → ℕ → ℕ := Function.extend e Q 1
  have opaque_X_property_from_group_data : ∀ β, Q' (e β) = Q β := fun β => e.injective.extend_apply _ _ β
  have p_j_eq_two_false : ∀ α, (∃ β, α = e β) ∨ Q' α = 1 := fun α => by
    by_cases hα : ∃ β, e β = α
    · exact Or.inl (hα.imp fun _ => Eq.symm)
    · exact Or.inr (Function.extend_apply' _ _ _ hα)
  have h_coeff_eq_13 : ∀ α i, 1 ≤ Q' α i := fun α i => by
    rcases p_j_eq_two_false α with ⟨β, rfl⟩ | hα
    · rw [opaque_X_property_from_group_data]
      exact h1 β i
    · simp [hα]
  have h' := h Q' h_coeff_eq_13 (fun α => ?_) fun α => ?_
  · refine bigO_transitivity_via_nonneg h' (fun _ => total_variation_nonneg _ _) (Eventually.of_forall fun i => ?_)
    have := fun α => uniform_on_integer_interval_is_probability (u := Q' α i) (by exact_mod_cast h_coeff_eq_13 α i)
    have hle := data_processing_inequality_discrete ((probabilistic_independence_bounds.Loc.Sub_prod fun α => l α i).comp fun x α => x α % (Q' α i : ℤ)) (fun x β => x (e β))
      (Measure.pi fun α => uniform_on_integer_interval (Q' α i))
    rw [pi_measure_map_embedding_pi_measure_box_2] at hle
    simpa only [Function.comp_def, opaque_X_property_from_group_data] using hle
  · rcases p_j_eq_two_false α with ⟨β, rfl⟩ | hα
    · rw [opaque_X_property_from_group_data]
      exact hE β
    · rw [hα]
      exact const_ultrafilter_limit_independence 1
  · rcases p_j_eq_two_false α with ⟨β, rfl⟩ | hα
    · rw [opaque_X_property_from_group_data]
      exact hQ β
    · exact Or.inl hα
theorem coupled_approximation_existence {X Y X₂ Y₂ : indexed_integer_family_abbrev} {x y} (h : R.indexed_family_independence ![X, Y] ![x, y]) (h₂ : R.indexed_family_independence ![X₂, Y₂] ![x, y])
    (Q : ℕ → ℕ) (hQ : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ Q i ∧ R.J i * Q i ≤ Real.exp (x i)) (hX : R.sub_module_monotone_structure Q X X₂) :
    ∃ X₃, R.indexed_family_independence ![X₃, Y] ![x, y] ∧ R.indexed_family_independence ![X₃, Y₂] ![x, y] ∧ R.sub_module_monotone_structure Q X X₃ ∧ R.sub_module_monotone_structure Q X₃ X₂ := by
  have box_dim : ∀ i, Loc (X i) := h.1 0
  have box_nat : ∀ i, Loc (Y i) := h.1 1
  have h_loc_x : ∀ i, Loc (X₂ i) := h₂.1 0
  have h_loc_2 : ∀ i, Loc (Y₂ i) := h₂.1 1
  have hx : R.sequence_growth_bounds x := h.2.1 0
  have l : ∀ α i, Loc (![X, Y, X₂, Y₂] α i) := fun α => by fin_cases α <;> assumption
  obtain ⟨W, hW, hi⟩ := exists_independent_single_family l hx
  have lift_p_exists := (equivalence_loc_and_distribution_bound.1 hW).1
  have key : ∀ {A B : indexed_integer_family_abbrev}, R.indexed_family_independence ![A, B] ![x, y] →
      (∀ i, ProbabilityTheory.IndepFun (W i) (fun ω => (A i ω, fun _ : Unit => B i ω)) homogeneous_prime_annihilator) →
      R.indexed_family_independence ![fun i ω => Q i * (W i ω / Q i) + A i ω % Q i, B] ![x, y] := fun {A B} hAB hind => by
    have hj : joint_entropy_with_auxiliary R A x fun _ : Unit => B := r_and_indep_implies_joint_entropy (hAB.implies_pointwise 0) (hAB.implies_independent 0 (fun _ => 1) (by simp))
    have hn := ratio_2u_over_exp_is_negligible (hQ.mono fun _ h => h.2)
    have h₃ := scaled_sum_regularity (Z₁ := fun i ω => W i ω / Q i) (Z₀ := fun i ω => A i ω % Q i) (V := fun _ : Unit => B)
      (fun i => (lift_p_exists i).comp (· / (Q i : ℤ))) (fun i => (hAB.1 0 i).comp (· % (Q i : ℤ))) (fun _ => hAB.1 1) hx Q hQ
      (bigO_transitivity_via_nonneg (((equivalence_loc_and_distribution_bound.1 hW).2.2.add hn).add (IsBigO.add hj hn)) (fun _ => total_variation_nonneg _ _)
        (hQ.mono fun i hQ => entropy_div_mod_bound (lift_p_exists i) (hAB.1 0 i) ((hAB.1 1 i).comp fun b _ => b) (x i) hQ.1 (hind i)))
    exact pair_entropy_from_individual h₃.1 (hAB.implies_pointwise 1) h₃.2
  have c₁ := key h fun i => (hi i).comp (φ := id) (ψ := fun v : Fin 4 → ℤ => (v 0, fun _ : Unit => v 1))
    measurable_id Measurable.of_discrete
  have c₂ := key h₂ fun i => (hi i).comp (φ := id) (ψ := fun v : Fin 4 → ℤ => (v 2, fun _ : Unit => v 3))
    measurable_id Measurable.of_discrete
  have infimum_related_value : ∀ i ω, X i ω ≡ Q i * (W i ω / Q i) + X i ω % Q i [ZMOD Q i] := fun i ω => by simp [Int.ModEq]
  have l₃ : ∀ α i, Loc (![fun i ω => Q i * (W i ω / Q i) + X i ω % Q i, Y₂] α i) := fun α => by
    fin_cases α
    exacts [c₁.1 0, h_loc_2]
  refine ⟨_, c₁, c₂.relation_preserved_under_equivalence l₃ (locally_equal_implies_equal_in_law c₂.1 l₃ fun α => ?_), ?_, ?_⟩
  · fin_cases α
    · refine bigO_transitivity_via_nonneg hX (fun _ => measureReal_nonneg)
        (Eventually.of_forall fun i => measureReal_mono fun ω hω hc => hω ?_)
      exact congrArg (Q i * (W i ω / Q i) + ·) hc.symm
    · exact disagreement_measure_negligible.Le_refl _
  · simp only [sub_module_monotone_structure, infimum_related_value, not_true, Set.ofPred_false, measureReal_empty]
    exact isBigO_zero _ _
  · exact bigO_transitivity_via_nonneg hX (fun _ => measureReal_nonneg)
      (Eventually.of_forall fun i => measureReal_mono fun ω hω hc => hω ((infimum_related_value i ω).symm.trans hc))

section sieve_main_bound
variable [DecidableEq σ] [DecidableEq τ]
theorem existence_of_exchange_pair {Z : σ → indexed_integer_family_abbrev} (l : ∀ α i, Loc (Z α i)) (h : R.modular_asymptotic_boundedness Z) : ∃ E, R.zmod_equidistribution_main Z E := by
  choose E hE h_k_exists_2 using fun p : ℕ × Nat.Primes =>
    exists_mod_mismatch_lower_bound (q := (p.2 : ℕ) ^ R.n) (Z := fun α => Z α p.1) fun α => l α p.1
  exact ⟨E, Eventually.of_forall hE,
    bigO_transitivity_via_nonneg (condition_big_o_characterization.1 h) (fun _ => density_nonneg_equidistribution_zeta_properties_2 _) (Eventually.of_forall h_k_exists_2)⟩
theorem zmod_equidistribution_main.exchange_pair_implies_condition {Z : σ → indexed_integer_family_abbrev} {E} (h : R.zmod_equidistribution_main Z E) (l : ∀ α i, Loc (Z α i)) : R.modular_asymptotic_boundedness Z :=
  condition_big_o_characterization.2 (bigO_transitivity_via_nonneg h.2 (fun _ => total_variation_nonneg _ _) (h.1.mono fun p hp => prob_mod_mismatch_upper_bound (fun α => l α p.1) hp))
theorem zmod_equidistribution_main.comp {Z : σ → indexed_integer_family_abbrev} {E} (h : R.zmod_equidistribution_main Z E) (e : τ ↪ σ) : R.zmod_equidistribution_main (Z ∘ e) fun p => E p ∘ e :=
  transfer_relation_via_surjective_hom h (fun _ => AddMonoidHom.pi fun β => Pi.evalAddMonoidHom _ (e β))
    (Eventually.of_forall fun _ => e.injective.surjective_comp_right) fun _ _ => rfl
theorem zmod_equidistribution_main.smul {Z : σ → indexed_integer_family_abbrev} {E} (h : R.zmod_equidistribution_main Z E) (l : ∀ α i, Loc (Z α i)) (g : ideal_saturation_main_theorems) :
    R.zmod_equidistribution_main (fun α => g • Z α) fun p α => loc_rename (g p.1) (E p α) := by
  refine ⟨h.1.mono fun p hp => hp.loc_rename (g p.1), bigO_transitivity_via_nonneg h.2 (fun _ => density_nonneg_equidistribution_zeta_properties_2 _) (h.1.mono fun p hp => ?_)⟩
  exact (probabilistic_independence_bounds.measure_invariant_under_reindexing (g p.1) ((hp.1.computable_pair_computable_function_closure_5_2 (probabilistic_independence_bounds.Loc.Sub_prod fun α => l α p.1)).comp
    fun c => ∃ α, c.1 α ≠ (c.2 α : ZMod _))).le
theorem zmod_equidistribution_main.exchange_pair_eq {Z Z' : σ → indexed_integer_family_abbrev} {E} (h : R.zmod_equidistribution_main Z E) (e : ∀ α, R.disagreement_measure_negligible (Z α) (Z' α)) : R.zmod_equidistribution_main Z' E := by
  refine ⟨h.1, bigO_transitivity_via_nonneg (h.2.add (IsBigO.sum (s := Finset.univ) fun α _ => IsBigO.comp_tendsto (e α) R.fst_tendsto_ultrafilter_nat))
    (fun _ => density_nonneg_equidistribution_zeta_properties_2 _) (Eventually.of_forall fun p => ?_)⟩
  have hsub : {ω | ∃ α, E p α ω ≠ (Z' α p.1 ω : ZMod _)} ⊆
      {ω | ∃ α, E p α ω ≠ (Z α p.1 ω : ZMod _)} ∪ ⋃ α, {ω | Z α p.1 ω ≠ Z' α p.1 ω} := by
    rintro ω ⟨α, hα⟩
    by_cases morphism_evaluation_at_points : Z α p.1 ω = Z' α p.1 ω
    · exact Or.inl ⟨α, by rwa [morphism_evaluation_at_points]⟩
    · exact Or.inr (Set.mem_iUnion.2 ⟨α, morphism_evaluation_at_points⟩)
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans (add_le_add le_rfl ?_))
  exact (measureReal_iUnion_fintype_le _).trans_eq (by rw [Finset.sum_apply]; rfl)
theorem zmod_equidistribution_main.shear_map {Z : σ → indexed_integer_family_abbrev} {E} (h : R.zmod_equidistribution_main Z E) {α γ : σ} (kernel_nonzero : α ≠ γ) {β χ : integer_sequences} (hβ : R.subexponential_growth_ultrafilter_limit_independence β)
    (h0 : ∀ᶠ i in (R.U : Filter ℕ), β i ≠ 0) : R.zmod_equidistribution_main (Function.update Z α (β • Z α + χ • Z γ)) fun p =>
      Function.update (E p) α fun ω => (β p.1 : ZMod _) * E p α ω + (χ p.1 : ZMod _) * E p γ ω := by
  have := transfer_relation_via_surjective_hom h (Z' := Function.update Z α (β • Z α + χ • Z γ))
    (fun p => eval_succ_ring_hom α γ (β p.1 : ZMod _) (χ p.1 : ZMod _))
    ((unit_mod_prime_power_eventually hβ h0).mono fun p hp => update_hom_surjective kernel_nonzero hp _) fun p ω => by
      funext δ
      by_cases hδ : δ = α <;> simp [eval_succ_ring_hom, hδ]
  convert this using 1
  funext p δ ω
  by_cases hδ : δ = α
  · subst hδ
    simp [eval_succ_ring_hom]
  · simp [eval_succ_ring_hom, hδ]
end sieve_main_bound

theorem indexed_family_independence.independence_implies {Z : σ → indexed_integer_family_abbrev} {z : σ → ℕ → ℝ} (h : R.indexed_family_independence Z z) : R.modular_asymptotic_boundedness Z := by
  have hn := (h.2.2.add (constant_over_J_is_negligible (Fintype.card σ * 2))).comp_tendsto R.fst_tendsto_ultrafilter_nat
  refine condition_big_o_characterization.2 (bigO_transitivity_via_nonneg hn (fun _ => total_variation_nonneg _ _) ?_)
  filter_upwards [eventually_J_times_prime_power_le_exp, R.fst_tendsto_ultrafilter_nat.eventually (eventually_all.2 fun α => (h.2.1 α).1),
    R.fst_tendsto_ultrafilter_nat.eventually J_eventually_positive] with p hp hz left_kernel_of_one_minus_eps
  have h1 : 1 ≤ (p.2 : ℕ) ^ R.n := Nat.one_le_iff_ne_zero.2 (NeZero.ne _)
  refine (entropy_modular_decomposition (fun α => h.1 α p.1) _ (fun _ => by exact_mod_cast h1) _).trans
    (add_le_add le_rfl ((kl_pi_modular_bound _ _ fun _ => h1).trans ?_))
  rw [mul_div_assoc, ← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun α _ => (kl_remainder_projection_bound _ h1).trans ?_
  rw [div_le_div_iff₀ (Real.exp_pos _) left_kernel_of_one_minus_eps]
  linarith [Real.exp_le_exp.2 (hz α)]
theorem modular_asymptotic_boundedness.comp {Z : σ → indexed_integer_family_abbrev} (h : R.modular_asymptotic_boundedness Z) (l : ∀ α i, Loc (Z α i)) (e : τ ↪ σ) :
    R.modular_asymptotic_boundedness (Z ∘ e) := by
  classical
  obtain ⟨E, hE⟩ := existence_of_exchange_pair l h
  exact (hE.comp e).exchange_pair_implies_condition fun β => l (e β)
theorem modular_asymptotic_boundedness.relation_preserved_under_equivalence {Z Z' : σ → indexed_integer_family_abbrev} (h : R.modular_asymptotic_boundedness Z) (l : ∀ α i, Loc (Z α i)) (l' : ∀ α i, Loc (Z' α i))
    (hl : R.vector_disagreement_negligible Z Z') : R.modular_asymptotic_boundedness Z' := by
  refine condition_big_o_characterization.2 (bigO_transitivity_via_nonneg ((IsBigO.comp_tendsto hl.symm R.fst_tendsto_ultrafilter_nat).add (condition_big_o_characterization.1 h))
    (fun _ => total_variation_nonneg _ _) (Eventually.of_forall fun p => ?_))
  have h1 : 1 ≤ (p.2 : ℕ) ^ R.n := Nat.one_le_iff_ne_zero.2 (NeZero.ne _)
  have := entropy_modular_decomposition (fun α => l' α p.1) (fun _ => (((p.2 : ℕ) ^ R.n : ℕ) : ℤ)) (fun _ => by exact_mod_cast h1)
    (homogeneous_prime_annihilator.map fun ω α => Z α p.1 ω)
  rwa [map_composition_discrete_entropy_asymptotic_bounds_2 (probabilistic_independence_bounds.Loc.Sub_prod fun α => l α p.1)] at this
theorem modular_asymptotic_boundedness.shear_map [DecidableEq σ] {Z : σ → indexed_integer_family_abbrev} (h : R.modular_asymptotic_boundedness Z) (l : ∀ α i, Loc (Z α i)) {α γ : σ}
    (kernel_nonzero : α ≠ γ) {β χ : integer_sequences} (hβ : R.subexponential_growth_ultrafilter_limit_independence β) (h0 : ∀ᶠ i in (R.U : Filter ℕ), β i ≠ 0) :
    R.modular_asymptotic_boundedness (Function.update Z α (β • Z α + χ • Z γ)) := by
  obtain ⟨E, hE⟩ := existence_of_exchange_pair l h
  refine (hE.shear_map kernel_nonzero hβ h0).exchange_pair_implies_condition fun δ i => ?_
  by_cases hδ : δ = α
  · rw [hδ, Function.update_self]
    exact ((l α i).computable_pair_computable_function_closure_5_2 (l γ i)).comp fun c => β i * c.1 + χ i * c.2
  · rw [Function.update_of_ne hδ]
    exact l δ i
end ultrafilter_growth_data

end entropy_decomposition_determinant.measure_minkowski_constructions
