module

public import Proofs.perturbation_independence

@[expose] public section

open Filter Topology Asymptotics MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators

namespace entropy_decomposition_determinant.measure_minkowski_constructions.kernel_distance_bounds
open ultrafilter_growth_data entropy_asymptotic_bounds

variable {R : ultrafilter_growth_data} {σ : Type} [Fintype σ] [DecidableEq σ]

def mixed_remainder_quotient_map (Q : ℕ → ℕ) (T X : indexed_integer_family_abbrev) : indexed_integer_family_abbrev := fun i ω => Q i * (T i ω / Q i) + X i ω % Q i

theorem mixed_map_preserves_locality (Q : ℕ → ℕ) {T X : indexed_integer_family_abbrev} (h_lattice_le_t : ∀ i, Loc (T i)) (box_dim : ∀ i, Loc (X i)) (i : ℕ) :
    Loc (mixed_remainder_quotient_map Q T X i) :=
  ((h_lattice_le_t i).computable_pair_computable_function_closure_5_2 (box_dim i)).comp fun c => (Q i : ℤ) * (c.1 / Q i) + c.2 % Q i

theorem mod_congruence_of_transform (Q : ℕ → ℕ) (T X : indexed_integer_family_abbrev) (i ω) : X i ω ≡ mixed_remainder_quotient_map Q T X i ω [ZMOD Q i] := by
  simp [mixed_remainder_quotient_map, Int.ModEq]

theorem relation_right_transform {Q : ℕ → ℕ} {X X₂ : indexed_integer_family_abbrev} (h : R.sub_module_monotone_structure Q X₂ X) (T : indexed_integer_family_abbrev) : R.sub_module_monotone_structure Q X₂ (mixed_remainder_quotient_map Q T X) :=
  negligible_vs_inverse_J.mono h (fun _ => measureReal_nonneg) fun i =>
    measureReal_mono fun ω hω hc => hω (hc.trans (mod_congruence_of_transform Q T X i ω))

theorem relation_preserved_under_transform {Q : ℕ → ℕ} {X X₂ : indexed_integer_family_abbrev} (h : R.sub_module_monotone_structure Q X₂ X) (T : indexed_integer_family_abbrev) :
    R.disagreement_measure_negligible (mixed_remainder_quotient_map Q T X₂) (mixed_remainder_quotient_map Q T X) :=
  negligible_vs_inverse_J.mono h (fun _ => measureReal_nonneg) fun i =>
    measureReal_mono fun ω hω hc => hω (congrArg (Q i * (T i ω / Q i) + ·) hc)

theorem relation_reflexive_kernel_distance_bounds (Q : ℕ → ℕ) (X : indexed_integer_family_abbrev) : R.sub_module_monotone_structure Q X X := by
  simpa [sub_module_monotone_structure] using zero_ultrafilter_limit_independence

theorem relation_symmetric_kernel_distance_bounds {Q : ℕ → ℕ} {X X₂ : indexed_integer_family_abbrev} (h : R.sub_module_monotone_structure Q X X₂) : R.sub_module_monotone_structure Q X₂ X :=
  negligible_vs_inverse_J.mono h (fun _ => measureReal_nonneg) fun _ => measureReal_mono fun _ hω hc => hω hc.symm

theorem relation_transitive_kernel_distance_bounds {Q : ℕ → ℕ} {X Y Z : indexed_integer_family_abbrev} (h : R.sub_module_monotone_structure Q X Y) (h' : R.sub_module_monotone_structure Q Y Z) : R.sub_module_monotone_structure Q X Z := by
  refine (negligible_vs_inverse_J.add h h').mono (fun _ => measureReal_nonneg) fun i => ?_
  refine (measureReal_mono fun ω hω => ?_).trans (measureReal_union_le _ _)
  by_contra hc
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hc
  exact hω (hc.1.trans hc.2)

theorem indep_fun_composition_kernel_distance_bounds_2 {ι γ : Type} [Fintype ι] [MeasurableSpace γ] {f : product_finite_type → ℤ} {g : product_finite_type → ι → ℤ} {g' : product_finite_type → γ}
    (h : IndepFun f g well_typed_assignment) (F : (ι → ℤ) → γ) (e : ∀ ω, g' ω = F (g ω)) : IndepFun f g' well_typed_assignment := by
  rw [show g' = F ∘ g from funext e]
  exact h.comp measurable_id Measurable.of_discrete

theorem transform_preserves_convergence_and_independence {τ : Type} [Fintype τ] {X T : indexed_integer_family_abbrev} {x} {V : τ → indexed_integer_family_abbrev} (hX : R.distribution_approximation X x) (hT : R.distribution_approximation T x)
    (l : ∀ β i, Loc (V β i)) (h_sieve_params : R.joint_independence X V) (hi : ∀ i, IndepFun (T i) (fun ω => (X i ω, fun β => V β i ω)) well_typed_assignment)
    {Q : ℕ → ℕ} (hQ : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ Q i ∧ R.J i * Q i ≤ Real.exp (x i)) :
    R.distribution_approximation (mixed_remainder_quotient_map Q T X) x ∧ R.joint_independence (mixed_remainder_quotient_map Q T X) V := by
  have h_lattice_le_t : ∀ i, Loc (T i) := hT.1 ()
  have box_dim : ∀ i, Loc (X i) := hX.1 ()
  have hj : joint_entropy_with_auxiliary R X x V := r_and_indep_implies_joint_entropy hX h_sieve_params
  have hn := ratio_2u_over_exp_is_negligible (hQ.mono fun _ h => h.2)
  exact scaled_sum_regularity (Z₁ := fun i ω => T i ω / Q i) (Z₀ := fun i ω => X i ω % Q i) (V := V)
    (fun i => (h_lattice_le_t i).comp (· / (Q i : ℤ))) (fun i => (box_dim i).comp (· % (Q i : ℤ))) l (hX.2.1 ()) Q hQ
    (negligible_vs_inverse_J.mono' ((hT.implies_equal_in_distribution.add hn).add (negligible_vs_inverse_J.add hj hn)) (Eventually.of_forall fun _ => total_variation_nonneg _ _)
      (hQ.mono fun i hQ => entropy_div_mod_bound (h_lattice_le_t i) (box_dim i) (probabilistic_independence_bounds.Loc.Sub_prod fun β => l β i) (x i) hQ.1 (hi i)))

theorem update_preserves_kernel_distance_bounds {A : σ → indexed_integer_family_abbrev} {z} (h : R.indexed_family_independence A z) (α : σ) {X : indexed_integer_family_abbrev} (hX : R.distribution_approximation X (z α))
    (hi : R.joint_independence X fun β : {β // β ≠ α} => A β) : R.indexed_family_independence (Function.update A α X) z := by
  have h₂ := ((h.comp (Function.Embedding.subtype (· ≠ α))).option hX hi).comp
    (Equiv.optionSubtypeNe α).symm.toEmbedding
  convert h₂ using 1 <;> funext β <;> by_cases hβ : β = α <;> simp [hβ]

theorem update_with_transform_preserves {A : σ → indexed_integer_family_abbrev} {z} (h : R.indexed_family_independence A z) (α : σ) {T : indexed_integer_family_abbrev} (hT : R.distribution_approximation T (z α))
    (hi : ∀ i, IndepFun (T i) (fun ω β => A β i ω) well_typed_assignment) {Q : ℕ → ℕ}
    (hQ : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ Q i ∧ R.J i * Q i ≤ Real.exp (z α i)) :
    R.indexed_family_independence (Function.update A α (mixed_remainder_quotient_map Q T (A α))) z := by
  have h₃ := transform_preserves_convergence_and_independence (V := fun β : {β // β ≠ α} => A β) (h.implies_pointwise α) hT (fun β => h.1 β)
    (h.implies_independent α Subtype.val fun β => β.2)
    (fun i => indep_fun_composition_kernel_distance_bounds_2 (hi i) (fun v => (v α, fun β : {β // β ≠ α} => v β)) fun _ => rfl) hQ
  exact update_preserves_kernel_distance_bounds h α h₃.1 h₃.2

theorem invariant_under_kernel_distance_bounds {A : σ → indexed_integer_family_abbrev} {z} {α : σ} {X X' : indexed_integer_family_abbrev} (h : R.indexed_family_independence (Function.update A α X) z)
    (l : ∀ i, Loc (X' i)) (e : R.disagreement_measure_negligible X X') : R.indexed_family_independence (Function.update A α X') z := by
  have l' : ∀ β i, Loc (Function.update A α X' β i) := fun β => by
    by_cases hβ : β = α
    · rwa [hβ, Function.update_self]
    · simpa only [Function.update_of_ne hβ] using h.1 β
  refine h.relation_preserved_under_equivalence l' (locally_equal_implies_equal_in_law h.1 l' fun β => ?_)
  by_cases hβ : β = α
  · rwa [hβ, Function.update_self, Function.update_self]
  · rw [Function.update_of_ne hβ, Function.update_of_ne hβ]
    exact disagreement_measure_negligible.Le_refl _

omit [Fintype σ] in
theorem piecewise_ignores_outside_update {s : Finset σ} {α : σ} (hα : α ∉ s) (C A : σ → indexed_integer_family_abbrev) (X : indexed_integer_family_abbrev) :
    s.piecewise (Function.update C α X) A = s.piecewise C A :=
  s.piecewise_congr (fun _ hβ => Function.update_of_ne (ne_of_mem_of_not_mem hβ hα) _ _) fun _ _ => rfl

theorem insert_update_preserves_piecewise {A C : σ → indexed_integer_family_abbrev} {z} {t : Finset σ} {α : σ}
    (h : ∀ s ⊆ t, R.indexed_family_independence (s.piecewise C A) z) {T : indexed_integer_family_abbrev} (hT : R.distribution_approximation T (z α))
    (hi : ∀ i, IndepFun (T i) (fun ω β => Sum.elim C A β i ω) well_typed_assignment) {Q : ℕ → ℕ}
    (hQ : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ Q i ∧ R.J i * Q i ≤ Real.exp (z α i)) {X : indexed_integer_family_abbrev} (box_dim : ∀ i, Loc (X i))
    (hX : R.sub_module_monotone_structure Q (A α) X) :
    ∀ s ⊆ insert α t, R.indexed_family_independence (s.piecewise (Function.update C α (mixed_remainder_quotient_map Q T X)) A) z := by
  intro s hs
  have hs' : s.erase α ⊆ t := Finset.subset_insert_iff.1 hs
  by_cases alpha_shift_formula : α ∈ s
  · have out : α ∉ s.erase α := s.notMem_erase α
    have ind : ∀ i, IndepFun (T i) (fun ω β => (s.erase α).piecewise C A β i ω) well_typed_assignment := fun i => by
      refine indep_fun_composition_kernel_distance_bounds_2 (hi i) (fun v => (s.erase α).piecewise (v ∘ .inl) (v ∘ .inr)) fun ω => funext fun β => ?_
      by_cases hβ : β ∈ s.erase α
      · simp only [Finset.piecewise_eq_of_mem _ _ _ hβ, Function.comp_apply, Sum.elim_inl]
      · simp only [Finset.piecewise_eq_of_notMem _ _ _ hβ, Function.comp_apply, Sum.elim_inr]
    have one := update_with_transform_preserves (h _ hs') α hT ind hQ
    rw [Finset.piecewise_eq_of_notMem _ _ _ out] at one
    rw [← Finset.insert_erase alpha_shift_formula, Finset.piecewise_insert, Function.update_self, piecewise_ignores_outside_update out]
    exact invariant_under_kernel_distance_bounds one (mixed_map_preserves_locality Q (hT.1 ()) box_dim) (relation_preserved_under_transform hX T)
  · rw [piecewise_ignores_outside_update alpha_shift_formula]
    exact h s (Finset.erase_eq_of_notMem alpha_shift_formula ▸ hs')

theorem exists_coupling_piecewise {Z Z₂ : σ → indexed_integer_family_abbrev} {z} (h : R.indexed_family_independence Z z) (h₂ : R.indexed_family_independence Z₂ z) (Q : σ → ℕ → ℕ)
    (hQ : ∀ α, ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ Q α i ∧ R.J i * Q α i ≤ Real.exp (z α i))
    (hc : ∀ α, R.sub_module_monotone_structure (Q α) (Z α) (Z₂ α)) (t : Finset σ) :
    ∃ C : σ → indexed_integer_family_abbrev, (∀ α i, Loc (C α i)) ∧ (∀ α, R.sub_module_monotone_structure (Q α) (Z α) (C α)) ∧
      (∀ s ⊆ t, R.indexed_family_independence (s.piecewise C Z) z) ∧ ∀ s ⊆ t, R.indexed_family_independence (s.piecewise C Z₂) z := by
  induction t using Finset.induction_on with
  | empty =>
    refine ⟨Z, h.1, fun α => relation_reflexive_kernel_distance_bounds _ _, fun s hs => ?_, fun s hs => ?_⟩ <;>
      rwa [Finset.subset_empty.1 hs, Finset.piecewise_empty]
  | insert α t hα ih =>
    obtain ⟨C, h_c_bound, geometric_decay_term_power_sum_bounds, morphism_evaluation_at_points, h_decay⟩ := ih
    have l : ∀ β i, Loc (Sum.elim C (Sum.elim Z Z₂) β i) := by
      rintro (β | β | β)
      exacts [h_c_bound β, h.1 β, h₂.1 β]
    obtain ⟨T, hT, hi⟩ := exists_independent_single_family l (h.2.1 α)
    have ind : ∀ (e : σ → σ ⊕ σ) (i : ℕ), IndepFun (T i) (fun ω β => Sum.elim C (Sum.elim Z Z₂ ∘ e) β i ω) well_typed_assignment :=
      fun e i => indep_fun_composition_kernel_distance_bounds_2 (hi i) (fun v β => v (β.map id e)) fun ω => funext fun β => by cases β <;> rfl
    refine ⟨Function.update C α (mixed_remainder_quotient_map (Q α) T (Z α)), fun β => ?_, fun β => ?_,
      insert_update_preserves_piecewise morphism_evaluation_at_points hT (ind .inl) (hQ α) (h.1 α) (relation_reflexive_kernel_distance_bounds _ _),
      insert_update_preserves_piecewise h_decay hT (ind .inr) (hQ α) (h.1 α) (relation_symmetric_kernel_distance_bounds (hc α))⟩ <;> by_cases hβ : β = α
    · rw [hβ, Function.update_self]
      exact mixed_map_preserves_locality _ (hT.1 ()) (h.1 α)
    · rw [Function.update_of_ne hβ]
      exact h_c_bound β
    · rw [hβ, Function.update_self]
      exact relation_right_transform (relation_reflexive_kernel_distance_bounds _ _) T
    · rw [Function.update_of_ne hβ]
      exact geometric_decay_term_power_sum_bounds β

end entropy_decomposition_determinant.measure_minkowski_constructions.kernel_distance_bounds
