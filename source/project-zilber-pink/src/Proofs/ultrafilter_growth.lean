module

public import Proofs.empty_module_18

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace entropy_decomposition_determinant.measure_minkowski_constructions

export entropy_decomposition_determinant.probabilistic_independence_bounds (saturation_set e7_structure Loc probability_x proper_analytic_action_data Indep loc_action)
abbrev exists_renaming_subgroup := entropy_decomposition_determinant.exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant
noncomputable def trace_sequence {α : Type*} [MeasurableSpace α] (p q : Measure α) : ℝ := ⨆ A : Set α, |p.real A - q.real A|
noncomputable def uniform_measure_on_symmetric_interval (z : ℝ) : Measure ℤ := ProbabilityTheory.uniformOn (Set.Icc (-⌊Real.exp z⌋) ⌊Real.exp z⌋)

structure ultrafilter_growth_data where
  U : Ultrafilter ℕ
  hU : (U : Filter ℕ) ≤ atTop
  J : ℕ → ℝ
  left_kernel_of_one_minus_eps : Tendsto J atTop atTop
  n : ℕ

noncomputable def ultrafilter_growth_data.P₀ (R : ultrafilter_growth_data) (i : ℕ) : ℕ := ⌈R.J i ^ 10⌉₊
noncomputable def ultrafilter_growth_data.log_J_squared (R : ultrafilter_growth_data) (i : ℕ) : ℝ := Real.log (R.J i) ^ 2

abbrev indexed_integer_family_abbrev := ℕ → saturation_set → ℤ
abbrev ideal_saturation_main_theorems := ℕ → exists_renaming_subgroup
abbrev integer_sequences := ℕ → ℤ

@[simp] theorem smul_apply_pointwise (u : integer_sequences) (Z : indexed_integer_family_abbrev) (i : ℕ) (ω : saturation_set) : (u • Z) i ω = u i * Z i ω := rfl
instance : MulAction ideal_saturation_main_theorems indexed_integer_family_abbrev where
  smul g Z i := loc_action (g i) (Z i)
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
abbrev ring_hom_agreement_on_vanishing_elements (u : ℕ → ℕ) : integer_sequences := fun i => (u i : ℤ)
instance (P : Nat.Primes) : Fact (P : ℕ).Prime := ⟨P.2⟩
instance (P : Nat.Primes) (n : ℕ) : NeZero ((P : ℕ) ^ n) := ⟨pow_ne_zero _ P.2.ne_zero⟩

namespace ultrafilter_growth_data
variable (R : ultrafilter_growth_data)

noncomputable def ultralimit (f : ℕ → ℝ) : ℝ := limUnder (R.U : Filter ℕ) f
def negligible_vs_inverse_J (δ : ℕ → ℝ) : Prop := δ =O[(R.U : Filter ℕ)] fun i => 1 / R.J i
def disagreement_measure_negligible (Z Z' : indexed_integer_family_abbrev) : Prop := R.negligible_vs_inverse_J fun i => e7_structure.real {ω | Z i ω ≠ Z' i ω}
def vector_disagreement_negligible {σ : Type} [Fintype σ] (Z Z' : σ → indexed_integer_family_abbrev) : Prop :=
  R.negligible_vs_inverse_J fun i => trace_sequence (e7_structure.map fun ω α => Z α i ω) (e7_structure.map fun ω α => Z' α i ω)
noncomputable def weight_function_sieve_bilinear_intersection_axioms (z : ℕ → ℝ) : ℝ := R.ultralimit fun i => z i / R.J i
def sequence_growth_bounds (z : ℕ → ℝ) : Prop :=
  (∀ᶠ i in (R.U : Filter ℕ), R.log_J_squared i ≤ z i) ∧ ∃ c < 2, ∀ᶠ i in (R.U : Filter ℕ), z i ≤ c * R.J i
def indexed_family_independence {σ : Type} [Fintype σ] (Z : σ → indexed_integer_family_abbrev) (z : σ → ℕ → ℝ) : Prop :=
  (∀ α i, Loc (Z α i)) ∧ (∀ α, R.sequence_growth_bounds (z α)) ∧
    R.negligible_vs_inverse_J fun i => trace_sequence (e7_structure.map fun ω α => Z α i ω) (Measure.pi fun α => uniform_measure_on_symmetric_interval (z α i))
def equidistribution_bound_probabilistic_independence_bounds (Z : indexed_integer_family_abbrev) (z : ℕ → ℝ) : Prop := R.indexed_family_independence (fun _ : Unit => Z) fun _ => z
def modular_uniform_product {σ : Type} [Fintype σ] (Z : σ → indexed_integer_family_abbrev) (Q : σ → ℕ → ℕ) : Prop :=
  R.negligible_vs_inverse_J fun i => trace_sequence (e7_structure.map fun ω α => Z α i ω % Q α i)
    (Measure.pi fun α => ProbabilityTheory.uniformOn (Set.Ico (0 : ℤ) (Q α i)))
def subexponential_growth_ultrafilter_limit_independence (u : integer_sequences) : Prop := ∃ C : ℝ, ∀ᶠ i in (R.U : Filter ℕ), (|u i| : ℝ) ≤ Real.exp (C * R.J i)
def morphism_structure (Y : indexed_integer_family_abbrev) (N : ℕ → ℝ) : Prop := R.negligible_vs_inverse_J fun i => e7_structure.real {ω | N i < |(Y i ω : ℝ)|}

noncomputable def holds_for_small_eta (i : ℕ) : Finset ℕ := (Finset.Icc (R.P₀ i) ⌊2 * R.J i ^ 10⌋₊).filter Nat.Prime
noncomputable def weight_nnratio (A : Set (ℕ × ℕ)) (i : ℕ) : ℝ :=
  (({P | P ∈ R.holds_for_small_eta i ∧ (i, P) ∉ A} : Set ℕ).ncard : ℝ) / (R.holds_for_small_eta i).card
theorem tendsto_univ_to_zero : Tendsto (R.weight_nnratio Set.univ) (R.U : Filter ℕ) (𝓝 0) := by
  have h0 : R.weight_nnratio Set.univ = fun _ => 0 := by
    funext i
    simp [weight_nnratio]
  rw [h0]
  exact tendsto_const_nhds
theorem tendsto_superset_of_subset {A B : Set (ℕ × ℕ)} (h : Tendsto (R.weight_nnratio A) (R.U : Filter ℕ) (𝓝 0)) (hAB : A ⊆ B) :
    Tendsto (R.weight_nnratio B) (R.U : Filter ℕ) (𝓝 0) := by
  have hle : ∀ i, R.weight_nnratio B i ≤ R.weight_nnratio A i := by
    intro i
    have hfin : ({P | P ∈ R.holds_for_small_eta i ∧ (i, P) ∉ A} : Set ℕ).Finite :=
      (R.holds_for_small_eta i).finite_toSet.subset fun P hP => hP.1
    have hsub : ({P | P ∈ R.holds_for_small_eta i ∧ (i, P) ∉ B} : Set ℕ) ⊆ {P | P ∈ R.holds_for_small_eta i ∧ (i, P) ∉ A} :=
      fun P hP => ⟨hP.1, fun hA => hP.2 (hAB hA)⟩
    unfold weight_nnratio
    gcongr
  exact squeeze_zero (fun i => by unfold weight_nnratio; positivity) hle h
theorem tendsto_intersection {A B : Set (ℕ × ℕ)} (h : Tendsto (R.weight_nnratio A) (R.U : Filter ℕ) (𝓝 0))
    (h' : Tendsto (R.weight_nnratio B) (R.U : Filter ℕ) (𝓝 0)) : Tendsto (R.weight_nnratio (A ∩ B)) (R.U : Filter ℕ) (𝓝 0) := by
  have hsum : Tendsto (fun i => R.weight_nnratio A i + R.weight_nnratio B i) (R.U : Filter ℕ) (𝓝 0) := by
    simpa using h.add h'
  apply squeeze_zero (fun i => by unfold weight_nnratio; positivity) _ hsum
  intro i
  have hunion : ({P | P ∈ R.holds_for_small_eta i ∧ (i, P) ∉ A ∩ B} : Set ℕ) ⊆
      {P | P ∈ R.holds_for_small_eta i ∧ (i, P) ∉ A} ∪ {P | P ∈ R.holds_for_small_eta i ∧ (i, P) ∉ B} := by
    rintro P ⟨hw, hAB⟩
    by_cases hA : (i, P) ∈ A
    · exact Or.inr ⟨hw, fun hB => hAB ⟨hA, hB⟩⟩
    · exact Or.inl ⟨hw, hA⟩
  have hfin : ({P | P ∈ R.holds_for_small_eta i ∧ (i, P) ∉ A} ∪ {P | P ∈ R.holds_for_small_eta i ∧ (i, P) ∉ B} : Set ℕ).Finite :=
    (R.holds_for_small_eta i).finite_toSet.subset fun P hP => hP.elim (fun h => h.1) (fun h => h.1)
  have hcard : (({P | P ∈ R.holds_for_small_eta i ∧ (i, P) ∉ A ∩ B} : Set ℕ).ncard : ℝ) ≤
      ({P | P ∈ R.holds_for_small_eta i ∧ (i, P) ∉ A} : Set ℕ).ncard + ({P | P ∈ R.holds_for_small_eta i ∧ (i, P) ∉ B} : Set ℕ).ncard := by
    exact_mod_cast (Set.ncard_le_ncard hunion hfin).trans (Set.ncard_union_le _ _)
  unfold weight_nnratio
  rw [← add_div]
  exact div_le_div_of_nonneg_right hcard (Nat.cast_nonneg _)
def density_zero_filter : Filter (ℕ × ℕ) where
  sets := {A | Tendsto (R.weight_nnratio A) (R.U : Filter ℕ) (𝓝 0)}
  univ_sets := R.tendsto_univ_to_zero
  sets_of_superset := R.tendsto_superset_of_subset
  inter_sets := R.tendsto_intersection
def density_zero_filter_primes : Filter (ℕ × Nat.Primes) := R.density_zero_filter.comap fun p => (p.1, p.2.1)
def modular_asymptotic_boundedness {σ : Type} [Fintype σ] (Z : σ → indexed_integer_family_abbrev) : Prop :=
  (fun p : ℕ × ℕ => trace_sequence (e7_structure.map fun ω α => Z α p.1 ω % (p.2 : ℤ) ^ R.n)
    (Measure.pi fun _ => ProbabilityTheory.uniformOn (Set.Ico (0 : ℤ) ((p.2 : ℤ) ^ R.n)))) =O[R.density_zero_filter]
    fun p => 1 / R.J p.1

def joint_independence {τ : Type} [Fintype τ] (Z : indexed_integer_family_abbrev) (V : τ → indexed_integer_family_abbrev) : Prop :=
  R.negligible_vs_inverse_J fun i => trace_sequence (e7_structure.map fun ω => (Z i ω, fun β => V β i ω)) ((e7_structure.map (Z i)).prod (e7_structure.map fun ω β => V β i ω))
def SubmoduleRelation (Q : ℕ → ℕ) (Z Z' : indexed_integer_family_abbrev) : Prop := R.negligible_vs_inverse_J fun i => e7_structure.real {ω | ¬ Z i ω ≡ Z' i ω [ZMOD Q i]}
def submodule_extension_structure {σ : Type} [Fintype σ] (Z : σ → indexed_integer_family_abbrev) (t : σ → ℝ) : Prop :=
  ∀ Q : σ → ℕ → ℕ, (∀ α i, 1 ≤ Q α i) → (∀ α, R.subexponential_growth_ultrafilter_limit_independence (ring_hom_agreement_on_vanishing_elements (Q α))) →
    (∀ α, Q α = 1 ∨ R.weight_function_sieve_bilinear_intersection_axioms (fun i => Real.log (Q α i)) < t α) → R.modular_uniform_product Z Q
def zmod_equidistribution_main {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → indexed_integer_family_abbrev)
    (E : ∀ p : ℕ × Nat.Primes, σ → saturation_set → ZMod ((p.2 : ℕ) ^ R.n)) : Prop :=
  (∀ᶠ p in R.density_zero_filter_primes, proper_analytic_action_data fun ω α => E p α ω) ∧
    (fun p : ℕ × Nat.Primes => probability_x fun ω => ∃ α, E p α ω ≠ (Z α p.1 ω : ZMod ((p.2 : ℕ) ^ R.n))) =O[R.density_zero_filter_primes]
      fun p => 1 / R.J p.1

def simultaneously_diagonalizable {ι : Type} (H : ι → Set ideal_saturation_main_theorems) : Prop :=
  ∃ (g : ideal_saturation_main_theorems) (I : ι → ℕ → Finset pair_index_type_entropy_decomposition_determinant), (∀ i, Pairwise fun a b => Disjoint (I a i) (I b i)) ∧
    ∀ a, H a = {h | ∀ i ω, ∀ m ∈ I a i, ((g i)⁻¹ * h i * g i : exists_renaming_subgroup).1 ω m = ω m}
end ultrafilter_growth_data

end entropy_decomposition_determinant.measure_minkowski_constructions
