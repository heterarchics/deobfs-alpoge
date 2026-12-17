module

public import Proofs.prime_density_filter
public import Proofs.modular_entropy_bounds

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace entropy_decomposition_determinant.measure_minkowski_constructions

namespace ultrafilter_growth_data
open entropy_asymptotic_bounds
variable {R : ultrafilter_growth_data} {σ τ : Type} [Fintype σ] [Fintype τ]
theorem add_function_preserves_regularity {Z : indexed_integer_family_abbrev} {z} {V : τ → indexed_integer_family_abbrev} (h : R.equidistribution_bound_probabilistic_independence_bounds Z z)
    (l : ∀ β i, Loc (V β i)) (hi : R.joint_independence Z V) (f : ℕ → (τ → ℤ) → ℤ)
    (hb : ∃ C : ℝ, R.morphism_structure (fun i ω => f i fun β => V β i ω) fun i => C * Real.exp (z i) / R.J i) :
    R.equidistribution_bound_probabilistic_independence_bounds (fun i ω => Z i ω + f i fun β => V β i ω) z ∧
      R.joint_independence (fun i ω => Z i ω + f i fun β => V β i ω) V := by
  obtain ⟨C, hC⟩ := hb
  obtain ⟨l₀, hz, -⟩ := equivalence_loc_and_distribution_bound.1 h
  have pairwise_condition : ∀ i, Loc fun ω β => V β i ω := fun i => probabilistic_independence_bounds.Loc.iInf_mem_x fun β => l β i
  refine joint_entropy_with_auxiliary.joint_implies_indep (big_o_transitivity_with_nonneg (negligible_vs_inverse_J.add (indep_implies_joint h hi)
    (negligible_vs_inverse_J.add (reciprocal_is (2 * |C|)) hC)) (fun _ => divergence_nonneg_measure_minkowski_constructions _ _) ?_)
    (fun i => ((l₀ i).pair_height_add (pairwise_condition i)).comp fun c => c.1 + f i c.2) l hz
  filter_upwards [eventually_j_positive] with i left_kernel_of_one_minus_eps
  refine (shift_divergence_bound (l₀ i) (pairwise_condition i) (z i) (f i) (C * Real.exp (z i) / R.J i)).trans_eq ?_
  rw [abs_div, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos left_kernel_of_one_minus_eps]
  congr 2
  field_simp

theorem update_preserves_independence_ultrafilter_limit_independence_3 [DecidableEq σ] {Z : σ → indexed_integer_family_abbrev} {z : σ → ℕ → ℝ} (h : R.indexed_family_independence Z z)
    (α : σ) (f : ℕ → (σ → ℤ) → ℤ) (hf : ∀ i, DependsOn (f i) {α}ᶜ)
    (hb : ∃ C : ℝ, R.morphism_structure (fun i ω => f i fun β => Z β i ω)
      fun i => C * Real.exp (z α i) / R.J i) :
    R.indexed_family_independence (Function.update Z α fun i ω => Z α i ω + f i fun β => Z β i ω) z ∧
      R.vector_disagreement_negligible Z (Function.update Z α fun i ω => Z α i ω + f i fun β => Z β i ω) := by
  let e : {β // β ≠ α} ↪ σ := ⟨Subtype.val, Subtype.val_injective⟩
  have hf' : ∀ i (x : σ → ℤ), (f i fun β => if β = α then 0 else x β) = f i x :=
    fun i x => hf i fun β hβ => by simp_all
  obtain ⟨hs, hn⟩ := add_function_preserves_regularity (V := Z ∘ e) (h.sum_satisfies α) (fun β => h.1 (e β))
    (h.indep_of_indep_compl α e fun β => β.2) (fun i x => f i fun β => if hβ : β = α then 0 else x ⟨β, hβ⟩)
    (by simpa [e, hf'] using hb)
  have hc : R.indexed_family_independence (Function.update Z α fun i ω => Z α i ω + f i fun β => Z β i ω) z := by
    convert ((h.comp e).option hs hn).comp ⟨fun β => if hβ : β = α then none else some ⟨β, hβ⟩,
      fun β γ => by by_cases hβ : β = α <;> by_cases hγ : γ = α <;> simp_all⟩ using 1 <;>
      funext β <;> by_cases hβ : β = α <;> subst_vars <;> simp [*, e]
  exact ⟨hc, h.unique_ultrafilter_limit_independence hc⟩

theorem mixture_preserves_regularity {Z₁ Z₀ : indexed_integer_family_abbrev} {z} {V : τ → indexed_integer_family_abbrev} (l₁ : ∀ i, Loc (Z₁ i))
    (l₀ : ∀ i, Loc (Z₀ i)) (l : ∀ β i, Loc (V β i)) (hz : R.sequence_growth_bounds z) (u : ℕ → ℕ)
    (hu : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ u i ∧ R.J i * u i ≤ Real.exp (z i))
    (h : R.negligible_vs_inverse_J fun i => trace_sequence (e7_structure.map fun ω => ((Z₁ i ω, Z₀ i ω), fun β => V β i ω))
      (((uniform_measure_on_symmetric_interval (z i - Real.log (u i))).prod
        (ProbabilityTheory.uniformOn (Set.Ico (0 : ℤ) (u i)))).prod (e7_structure.map fun ω β => V β i ω))) :
    R.equidistribution_bound_probabilistic_independence_bounds (ring_hom_agreement_on_vanishing_elements u • Z₁ + Z₀) z ∧ R.joint_independence (ring_hom_agreement_on_vanishing_elements u • Z₁ + Z₀) V := by
  have l₂ : ∀ i, Loc fun ω => (Z₁ i ω, Z₀ i ω) := fun i => (l₁ i).pair_height_add (l₀ i)
  refine joint_entropy_with_auxiliary.joint_implies_indep (big_o_transitivity_with_nonneg (negligible_vs_inverse_J.add h (summability_ratio_bound (hu.mono fun i hi => hi.2)))
    (fun _ => divergence_nonneg_measure_minkowski_constructions _ _) ?_) (fun i => (l₂ i).comp fun c => (u i : ℤ) * c.1 + c.2) l hz
  filter_upwards [hu] with i hi
  have := quotient_mod_is_probability (z i) hi.1
  exact (transform_divergence_bound (l₂ i) (probabilistic_independence_bounds.Loc.iInf_mem_x fun β => l β i) (product_measure_def (z i) (u i)) (uniform_measure_on_symmetric_interval (z i))
    fun c => (u i : ℤ) * c.1 + c.2).trans (add_le_add le_rfl (transport_mod_quotient_inverse_bound (z i) hi.1))

theorem indexed_family_independence.pair_well_formed {Z : σ → indexed_integer_family_abbrev} {z} (h : R.indexed_family_independence Z z) : R.submodule_extension_structure Z fun α => R.weight_function_sieve_bilinear_intersection_axioms (z α) := by
  intro Q h1 hE hQ
  have hα : ∀ α, R.negligible_vs_inverse_J fun i =>
      trace_sequence ((uniform_measure_on_symmetric_interval (z α i)).map fun x => x % (Q α i : ℤ)) (uniform_on_integer_interval (Q α i)) := fun α => by
    rcases hQ α with e | e
    · exact zero_is_small.congr' (Eventually.of_forall fun i => by
      simp only [e, Pi.one_apply, Nat.cast_one, map_mod_one_eq_uniform_one, divergence_self_zero])
    · exact (summability_ratio_bound (eventually_j_i_times_Q_le_exp_z (h.2.1 α) (h1 α) (hE α) e)).mono
        (fun _ => divergence_nonneg_measure_minkowski_constructions _ _) fun i => transport_mod_uniform_bound _ (h1 α i)
  exact (h.2.2.add (negligible_vs_inverse_J.height_sum_le_bounded_arithmetic_instances_3 hα)).mono (fun _ => divergence_nonneg_measure_minkowski_constructions _ _) fun i =>
    (modular_entropy_subadditivity (h.1 · i) _ (fun α => by exact_mod_cast h1 α i) _).trans
      (add_le_add le_rfl (kl_pi_modular_bound _ _ (h1 · i)))

theorem submodule_extension_structure.comp {Z : σ → indexed_integer_family_abbrev} {t} (h : R.submodule_extension_structure Z t) (l : ∀ α i, Loc (Z α i)) (e : τ ↪ σ) :
    R.submodule_extension_structure (Z ∘ e) (t ∘ e) := by
  intro Q h1 hE hQ
  have ext : ∀ P : σ → (ℕ → ℕ) → Prop, (∀ b, P (e b) (Q b)) → (∀ α, P α 1) →
      ∀ α, P α (Function.extend e Q 1 α) := fun P hb h1 α => by
    classical
    rw [Function.extend_def]
    split_ifs with h
    · have := hb h.choose
      rwa [h.choose_spec] at this
    exact h1 α
  have h_coeff_eq_15 := ext (fun _ q => ∀ i, 1 ≤ q i) h1 fun _ _ => le_rfl
  refine (h _ h_coeff_eq_15 (ext (fun _ q => R.subexponential_growth_ultrafilter_limit_independence (ring_hom_agreement_on_vanishing_elements q)) hE fun _ => R.constant_is_subexponential 1)
    (ext (fun α q => q = 1 ∨ R.weight_function_sieve_bilinear_intersection_axioms (fun i => Real.log (q i)) < t α) hQ fun _ => Or.inl rfl)).mono
    (fun _ => divergence_nonneg_measure_minkowski_constructions _ _) fun i => ?_
  have := fun α => uniform_mod_is_probability (u := Function.extend e Q 1 α i) (by exact_mod_cast h_coeff_eq_15 α i)
  have h' := data_processing_inequality_entropy_asymptotic_bounds
    (probabilistic_independence_bounds.Loc.iInf_mem_x fun α => (l α i).comp (· % (Function.extend e Q 1 α i : ℤ)))
    (fun x b => x (e b)) (Measure.pi fun α => uniform_on_integer_interval (Function.extend e Q 1 α i))
  rw [pi_measure_map_embedding_pi_measure_box_3] at h'
  simpa only [e.injective.extend_apply, Function.comp_apply] using h'

private theorem decompose_pair_into_uniform_remainder {X Y W : indexed_integer_family_abbrev} {x y} (h : R.indexed_family_independence ![X, Y] ![x, y]) (hW : R.equidistribution_bound_probabilistic_independence_bounds W x)
    (Q : ℕ → ℕ) (hQ : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ Q i ∧ R.J i * Q i ≤ Real.exp (x i))
    (hi : ∀ i, ProbabilityTheory.IndepFun (W i) (fun ω => (X i ω, fun _ : Unit => Y i ω)) e7_structure) :
    R.indexed_family_independence ![ring_hom_agreement_on_vanishing_elements Q • (fun i ω => W i ω / (Q i : ℤ)) + fun i ω => X i ω % (Q i : ℤ), Y]
      ![x, y] := by
  have hj : joint_entropy_with_auxiliary R X x fun _ : Unit => Y :=
    indep_implies_joint (h.sum_satisfies 0) (h.indep_of_indep_compl 0 (fun _ => 1) (by decide))
  have hd := summability_ratio_bound (hQ.mono fun _ h => h.2)
  obtain ⟨h₁, h₂⟩ := mixture_preserves_regularity (fun i => (hW.1 () i).comp (· / (Q i : ℤ)))
    (fun i => (h.1 0 i).comp (· % (Q i : ℤ))) (fun _ => h.1 1) (hW.2.1 ()) Q hQ
    (big_o_transitivity_with_nonneg ((hW.implies_ultrafilter_limit_independence.add hd).add (negligible_vs_inverse_J.add hj hd)) (fun _ => divergence_nonneg_measure_minkowski_constructions _ _)
      (hQ.mono fun i hq =>
        division_modulus_divergence_bound (hW.1 () i) (h.1 0 i) (probabilistic_independence_bounds.Loc.iInf_mem_x fun _ => h.1 1 i) (x i) hq.1 (hi i)))
  exact pair_independence_entropy_asymptotic_bounds h₁ (h.sum_satisfies 1) h₂

theorem coupling_existence_ultrafilter_limit_independence {X Y X₂ Y₂ : indexed_integer_family_abbrev} {x y} (h : R.indexed_family_independence ![X, Y] ![x, y])
    (h₂ : R.indexed_family_independence ![X₂, Y₂] ![x, y]) (Q : ℕ → ℕ)
    (hQ : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ Q i ∧ R.J i * Q i ≤ Real.exp (x i)) (hX : R.SubmoduleRelation Q X X₂) :
    ∃ X₃, R.indexed_family_independence ![X₃, Y] ![x, y] ∧ R.indexed_family_independence ![X₃, Y₂] ![x, y] ∧ R.SubmoduleRelation Q X X₃ ∧
      R.SubmoduleRelation Q X₃ X₂ := by
  obtain ⟨W, hW, hi⟩ := entropy_dual_neg (Z := Sum.elim ![X, Y] ![X₂, Y₂])
    (fun | .inl a => h.1 a | .inr a => h₂.1 a) (h.2.1 0)
  have c₁ := decompose_pair_into_uniform_remainder h hW Q hQ fun i => (hi i).comp (φ := id)
    (ψ := fun v : Fin 2 ⊕ Fin 2 → ℤ => (v (.inl 0), fun _ : Unit => v (.inl 1)))
    measurable_id Measurable.of_discrete
  have c₂ := decompose_pair_into_uniform_remainder h₂ hW Q hQ fun i => (hi i).comp (φ := id)
    (ψ := fun v : Fin 2 ⊕ Fin 2 → ℤ => (v (.inr 0), fun _ : Unit => v (.inr 1)))
    measurable_id Measurable.of_discrete
  have e : ∀ i ω, X i ω ≡ (ring_hom_agreement_on_vanishing_elements Q • (fun i ω => W i ω / (Q i : ℤ)) + fun i ω => X i ω % (Q i : ℤ))
      i ω [ZMOD Q i] := fun i ω => by simp [Int.ModEq]
  refine ⟨_, c₁, c₂.transfer_ultrafilter_limit_independence ?l (of_ultrafilter_limit_independence c₂.1 ?l fun α => ?_),
    negligible_vs_inverse_J.mono hX (fun _ => measureReal_nonneg) fun i =>
      measureReal_mono fun ω hω => (hω (e i ω)).elim,
    negligible_vs_inverse_J.mono hX (fun _ => measureReal_nonneg) fun i =>
      measureReal_mono fun ω hω h' => hω ((e i ω).symm.trans h')⟩
  · intro α; fin_cases α; exacts [c₁.1 0, h₂.1 1]
  fin_cases α
  exacts [negligible_vs_inverse_J.mono hX (fun _ => measureReal_nonneg) fun i =>
    measureReal_mono fun ω hω h' => hω (by simp [h'.eq]), disagreement_measure_negligible.identity_2 _]

section valid_modular_assignment
variable [DecidableEq σ] [DecidableEq τ]
theorem v_mod_p_reduction {Z : σ → indexed_integer_family_abbrev} (l : ∀ α i, Loc (Z α i)) (h : R.modular_asymptotic_boundedness Z) :
    ∃ E, R.zmod_equidistribution_main Z E := by
  choose E hE using fun p : ℕ × Nat.Primes =>
    existence_of_good_zmod_approximation (q := (p.2 : ℕ) ^ R.n) fun α => l α p.1
  exact ⟨E, Eventually.of_forall fun p => (hE p).1, big_o_transitivity_with_nonneg (ramification_criterion_big_O.1 h)
    (fun _ => density_nonneg_equidistribution_zeta_properties_3 _) (Eventually.of_forall fun p => (hE p).2)⟩

theorem zmod_equidistribution_main.exchangeability_implies_condition {Z : σ → indexed_integer_family_abbrev} {E} (h : R.zmod_equidistribution_main Z E) (l : ∀ α i, Loc (Z α i)) :
    R.modular_asymptotic_boundedness Z :=
  ramification_criterion_big_O.2 (big_o_transitivity_with_nonneg h.2 (fun _ => divergence_nonneg_measure_minkowski_constructions _ _)
    (h.1.mono fun p hp => modular_mismatch_entropy_bound (fun α => l α p.1) hp))

theorem zmod_equidistribution_main.comp {Z : σ → indexed_integer_family_abbrev} {E} (h : R.zmod_equidistribution_main Z E) (e : τ ↪ σ) :
    R.zmod_equidistribution_main (Z ∘ e) fun p => E p ∘ e :=
  transport_of_eigenvalue_data_via_surjective_maps h (fun _ => AddMonoidHom.mk' (· ∘ e) fun _ _ => rfl)
    (Eventually.of_forall fun _ => e.injective.surjective_comp_right) fun _ _ => rfl

theorem zmod_equidistribution_main.smul {Z : σ → indexed_integer_family_abbrev} {E} (h : R.zmod_equidistribution_main Z E) (l : ∀ α i, Loc (Z α i)) (g : ideal_saturation_main_theorems) :
    R.zmod_equidistribution_main (fun α => g • Z α) fun p α => loc_action (g p.1) (E p α) := by
  refine ⟨h.1.mono fun p hp => hp.loc_action (g p.1), h.2.congr' ?_ EventuallyEq.rfl⟩
  filter_upwards [h.1] with p hp
  exact (probabilistic_independence_bounds.prob_action_invariant (g p.1) ((hp.1.pair_height_add (probabilistic_independence_bounds.Loc.iInf_mem_x fun α => l α p.1)).comp
    fun c => ∃ α, c.1 α ≠ (c.2 α : ZMod _))).symm

theorem zmod_equidistribution_main.exchangeability_eq_in_distribution {Z Z' : σ → indexed_integer_family_abbrev} {E} (h : R.zmod_equidistribution_main Z E) (e : ∀ α, R.disagreement_measure_negligible (Z α) (Z' α)) :
    R.zmod_equidistribution_main Z' E := by
  refine ⟨h.1, big_o_transitivity_with_nonneg (h.2.add ((negligible_vs_inverse_J.height_sum_le_bounded_arithmetic_instances_3 e).comp_tendsto R.fst_tendsto_ultrafilter_limit_independence_3)) (fun _ => density_nonneg_equidistribution_zeta_properties_3 _)
    (Eventually.of_forall fun p => le_trans ?_ ((measureReal_union_le _ _).trans
      (add_le_add le_rfl (measureReal_iUnion_fintype_le _))))⟩
  refine measureReal_mono fun ω ⟨α, hα⟩ => ?_
  by_cases hz : Z α p.1 ω = Z' α p.1 ω
  · exact Or.inl ⟨α, hz ▸ hα⟩
  · exact Or.inr (Set.mem_iUnion.2 ⟨α, hz⟩)

theorem zmod_equidistribution_main.apply_equiv_x {Z : σ → indexed_integer_family_abbrev} {E} (h : R.zmod_equidistribution_main Z E) {α γ : σ} (kernel_nonzero : α ≠ γ) {β χ : integer_sequences}
    (hβ : R.subexponential_growth_ultrafilter_limit_independence β) (h0 : ∀ᶠ i in (R.U : Filter ℕ), β i ≠ 0) :
    R.zmod_equidistribution_main (Function.update Z α (β • Z α + χ • Z γ)) fun p =>
      Function.update (E p) α fun ω => (β p.1 : ZMod _) * E p α ω + (χ p.1 : ZMod _) * E p γ ω := by
  have e := transport_of_eigenvalue_data_via_surjective_maps (Z' := Function.update Z α (β • Z α + χ • Z γ)) h
    (fun p => eval_succ_ring_hom α γ (β p.1 : ZMod ((p.2 : ℕ) ^ R.n)) (χ p.1))
    ((eventually_isUnit_mod_p_pow_n hβ h0).mono fun p hp => surjective_linear_map kernel_nonzero hp _) fun p ω => by
      funext δ; by_cases hδ : δ = α <;> simp [eval_succ_ring_hom, hδ]
  convert e using 2 with p
  funext δ ω
  by_cases hδ : δ = α <;> simp [eval_succ_ring_hom, hδ]

end valid_modular_assignment

theorem indexed_family_independence.rel_implies_rel {Z : σ → indexed_integer_family_abbrev} {z : σ → ℕ → ℝ} (h : R.indexed_family_independence Z z) : R.modular_asymptotic_boundedness Z := by
  refine ramification_criterion_big_O.2 (big_o_transitivity_with_nonneg ((h.2.2.add (negligible_vs_inverse_J.height_sum_le_bounded_arithmetic_instances_3 fun (_ : σ) => reciprocal_is 2)).comp_tendsto
    R.fst_tendsto_ultrafilter_limit_independence_3) (fun _ => divergence_nonneg_measure_minkowski_constructions _ _) ?_)
  filter_upwards [eventually_j_p_times_n_pow_n_le_exp, R.fst_tendsto_ultrafilter_limit_independence_3.eventually eventually_j_positive,
    eventually_all.2 fun α => R.fst_tendsto_ultrafilter_limit_independence_3.eventually (h.2.1 α).1] with p hq left_kernel_of_one_minus_eps hz
  have h1 : 1 ≤ (p.2 : ℕ) ^ R.n := Nat.one_le_pow _ _ p.2.2.pos
  refine (modular_entropy_subadditivity (h.1 · p.1) _ (fun _ => by exact_mod_cast h1) _).trans (add_le_add le_rfl
    ((kl_pi_modular_bound (z · p.1) _ fun _ => h1).trans (Finset.sum_le_sum fun α _ =>
      (transport_mod_uniform_bound _ h1).trans ((div_le_div_iff₀ (Real.exp_pos _) left_kernel_of_one_minus_eps).2 ?_))))
  nlinarith [hq.trans (Real.exp_le_exp.2 (hz α))]

theorem modular_asymptotic_boundedness.comp {Z : σ → indexed_integer_family_abbrev} (h : R.modular_asymptotic_boundedness Z) (l : ∀ α i, Loc (Z α i)) (e : τ ↪ σ) :
    R.modular_asymptotic_boundedness (Z ∘ e) := by
  refine big_o_transitivity_with_nonneg h (fun _ => divergence_nonneg_measure_minkowski_constructions _ _) ?_
  filter_upwards [almost_all_primes_entropy_asymptotic_bounds] with p hp
  have := uniform_mod_is_probability (u := (p.2 : ℤ) ^ R.n) (one_le_pow₀ (by exact_mod_cast hp.one_lt.le))
  have h' := data_processing_inequality_entropy_asymptotic_bounds (probabilistic_independence_bounds.Loc.iInf_mem_x fun α => (l α p.1).comp (· % (p.2 : ℤ) ^ R.n))
    (fun x b => x (e b)) (Measure.pi fun _ => uniform_on_integer_interval ((p.2 : ℤ) ^ R.n))
  rwa [pi_measure_map_embedding_pi_measure_box_3] at h'

theorem modular_asymptotic_boundedness.transfer_ultrafilter_limit_independence {Z Z' : σ → indexed_integer_family_abbrev} (h : R.modular_asymptotic_boundedness Z) (l : ∀ α i, Loc (Z α i))
    (l' : ∀ α i, Loc (Z' α i)) (hl : R.vector_disagreement_negligible Z Z') : R.modular_asymptotic_boundedness Z' := by
  refine big_o_transitivity_with_nonneg ((IsBigO.comp_tendsto hl.symm R.fst_tendsto_ultrafilter_limit_independence_2).add h) (fun _ => divergence_nonneg_measure_minkowski_constructions _ _) ?_
  filter_upwards [almost_all_primes_entropy_asymptotic_bounds] with p hp
  have := uniform_mod_is_probability (u := (p.2 : ℤ) ^ R.n) (one_le_pow₀ (by exact_mod_cast hp.one_lt.le))
  have h' := data_processing_inequality_entropy_asymptotic_bounds (probabilistic_independence_bounds.Loc.iInf_mem_x (l' · p.1)) (fun x α => x α % (p.2 : ℤ) ^ R.n)
    (e7_structure.map fun ω α => Z α p.1 ω)
  rw [map_composition_discrete_entropy_asymptotic_bounds_3 (probabilistic_independence_bounds.Loc.iInf_mem_x (l · p.1))] at h'
  exact (total_variation_triangle_inequality _ _ _).trans (add_le_add h' le_rfl)

theorem modular_asymptotic_boundedness.apply_equiv_x [DecidableEq σ] {Z : σ → indexed_integer_family_abbrev} (h : R.modular_asymptotic_boundedness Z) (l : ∀ α i, Loc (Z α i))
    {α γ : σ} (kernel_nonzero : α ≠ γ) {β χ : integer_sequences} (hβ : R.subexponential_growth_ultrafilter_limit_independence β) (h0 : ∀ᶠ i in (R.U : Filter ℕ), β i ≠ 0) :
    R.modular_asymptotic_boundedness (Function.update Z α (β • Z α + χ • Z γ)) := by
  obtain ⟨E, hE⟩ := v_mod_p_reduction l h
  refine (hE.apply_equiv_x kernel_nonzero hβ h0).exchangeability_implies_condition fun δ i => ?_
  by_cases hδ : δ = α
  · rw [hδ, Function.update_self]
    exact ((l α i).pair_height_add (l γ i)).comp fun c => β i * c.1 + χ i * c.2
  · rw [Function.update_of_ne hδ]
    exact l δ i

end ultrafilter_growth_data

end entropy_decomposition_determinant.measure_minkowski_constructions
