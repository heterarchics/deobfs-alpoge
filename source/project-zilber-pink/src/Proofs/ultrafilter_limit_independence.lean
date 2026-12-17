module
public import Proofs.tower_growth_cubic_bounds
public import Proofs.zeta_eval_triple
public import Proofs.zeta_function_locality

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace entropy_decomposition_determinant.measure_minkowski_constructions
open normed_smul_metric_space

theorem exists_odd_nat_bound (x : ℝ) : ∃ q : ℕ, Odd q ∧ (0 < x → 3 ≤ q ∧ x ≤ q ∧ (q : ℝ) ≤ x + 3) := by
  by_cases hx : 0 < x
  · have h1 : 0 < ⌈x / 2⌉₊ := Nat.ceil_pos.2 (by positivity)
    have h2 := Nat.le_ceil (x / 2)
    have h3 := Nat.ceil_lt_add_one (by positivity : 0 ≤ x / 2)
    refine ⟨2 * ⌈x / 2⌉₊ + 1, odd_two_mul_add_one _, fun _ => ⟨by omega, ?_, ?_⟩⟩ <;> push_cast <;> linarith
  · exact ⟨1, odd_one, fun h => absurd h hx⟩

theorem exists_disjoint_pair (q : ℕ) (I : Finset pair_index_type_entropy_decomposition_determinant) : ∃ l₁ l₂, l₁ ≠ l₂ ∧ Disjoint I (pair_finset q l₁ l₂) := by
  obtain ⟨M, hM⟩ : ∃ M, ∀ a ∈ I, (a : ℕ × ℕ).2 < M :=
    ⟨I.sup (fun a => (a : ℕ × ℕ).2) + 1, fun a ha =>
      Nat.lt_succ_of_le (Finset.le_sup (f := fun a => (a : ℕ × ℕ).2) ha)⟩
  refine ⟨M, M + 1, by omega, ?_⟩
  simp only [pair_finset, Finset.disjoint_insert_right, Finset.disjoint_singleton_right]
  exact ⟨fun h => absurd (hM _ h) (by simp [probabilistic_independence_bounds.trace_JAJA]),
    fun h => absurd (hM _ h) (by simp [probabilistic_independence_bounds.trace_JAJA])⟩

namespace ultrafilter_growth_data
variable {R : ultrafilter_growth_data}
theorem log_bound_from_growth {q : ℕ → ℕ} (h : ∀ᶠ i in (R.U : Filter ℕ), (q i : ℝ) ≤ R.J i * (2 * R.P₀ i) ^ R.n + 3) :
    ∀ᶠ i in (R.U : Filter ℕ), Real.log (q i) ≤ (11 * R.n + 2) * Real.log (R.J i) := by
  filter_upwards [h, tendsto_R_J_atTop.eventually_ge_atTop 4] with i hq left_kernel_of_one_minus_eps
  have ht : 1 ≤ R.J i ^ 10 := one_le_pow₀ (by linarith)
  have hc : (R.P₀ i : ℝ) < R.J i ^ 10 + 1 := Nat.ceil_lt_add_one (pow_nonneg (by linarith) _)
  have hP : (2 * R.P₀ i : ℝ) ≤ R.J i ^ 11 := by
    rw [show R.J i ^ 11 = R.J i * R.J i ^ 10 by ring]
    nlinarith
  have hA : 1 ≤ R.J i ^ (11 * R.n + 1) := one_le_pow₀ (by linarith)
  have hq' : (q i : ℝ) ≤ R.J i ^ (11 * R.n + 2) := by
    have := pow_le_pow_left₀ (by positivity) hP R.n
    rw [← pow_mul] at this
    rw [pow_succ, pow_succ] at *
    nlinarith
  rcases (q i).eq_zero_or_pos with h0 | h0
  · simp only [h0, Nat.cast_zero, Real.log_zero]
    exact mul_nonneg (by positivity) (Real.log_nonneg (by linarith))
  · calc Real.log (q i) ≤ Real.log (R.J i ^ (11 * R.n + 2)) := Real.log_le_log (by exact_mod_cast h0) hq'
      _ = _ := by rw [Real.log_pow]; push_cast; ring

theorem zmod_equidistribution_main.exists_disjoint_pair {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → indexed_integer_family_abbrev} {E} (h : R.zmod_equidistribution_main Z E) :
    ∃ I : ℕ → Finset pair_index_type_entropy_decomposition_determinant, ∀ᶠ p in R.density_zero_filter_primes, DependsOn (fun ω α => E p α ω) (I p.1 : Set pair_index_type_entropy_decomposition_determinant) := by
  classical
  let I₀ : ℕ × Nat.Primes → Finset pair_index_type_entropy_decomposition_determinant := fun p =>
    if hp : Loc (fun ω α => E p α ω) then hp.choose else ∅
  refine ⟨fun i => (R.holds_for_small_eta i).biUnion fun P => if hP : P.Prime then I₀ (i, ⟨P, hP⟩) else ∅, ?_⟩
  filter_upwards [h.1, tendsto_comap.eventually R.second_component_in_ultrafilter_limit_independence] with p hp hw
  have hl : Loc (fun ω α => E p α ω) := hp.1
  refine (hl.choose_spec).mono ?_
  intro a ha
  refine Finset.mem_biUnion.2 ⟨p.2, hw, ?_⟩
  simp only [show (p.2 : ℕ).Prime from p.2.2, ↓reduceDIte]
  change a ∈ I₀ p
  simpa only [I₀, hl, ↓reduceDIte, Finset.mem_coe] using ha

variable {Z : Fin 2 → indexed_integer_family_abbrev} {z : Fin 2 → ℕ → ℝ}
theorem indexed_family_independence.from_log_bound (one_point_weighted_sum_probabilistic_independence_bounds : R.indexed_family_independence Z z)
    (hz : ∀ᶠ i in (R.U : Filter ℕ), z 1 i + 2 * Real.log (R.J i) ≤ z 0 i) : R.equidistribution_bound_probabilistic_independence_bounds (Z 0 + Z 1) (z 0) := by
  have hb : R.morphism_structure (Z 1) fun i => 1 * Real.exp (z 0 i) / R.J i := by
    refine negligible_vs_inverse_J.mono' (one_point_weighted_sum_probabilistic_independence_bounds.sum_satisfies 1).congr_ae_exp (Eventually.of_forall fun _ => measureReal_nonneg) ?_
    filter_upwards [hz, tendsto_R_J_atTop.eventually_ge_atTop 1] with i hi left_kernel_of_one_minus_eps
    refine measureReal_mono (fun ω (hω : _ < _) => show _ < _ from lt_of_le_of_lt ?_ hω)
    have hl : 0 ≤ Real.log (R.J i) := Real.log_nonneg left_kernel_of_one_minus_eps
    rw [one_mul, le_div_iff₀ (by linarith), ← Real.exp_log (by linarith : 0 < R.J i), ← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
  have := (update_preserves_independence_ultrafilter_limit_independence_3 one_point_weighted_sum_probabilistic_independence_bounds 0 (fun _ v => v 1) (fun _ x y hxy => hxy 1 (by simp)) ⟨1, hb⟩).1.sum_satisfies 0
  simp only [Function.update_self] at this
  exact this

def eval_family_on_support (Z : Fin 2 → indexed_integer_family_abbrev) : Fin 3 → indexed_integer_family_abbrev := ![Z 0, Z 0 + Z 1, Z 1]
theorem indexed_family_independence.triple_element_relation_existence (one_point_weighted_sum_probabilistic_independence_bounds : R.indexed_family_independence Z z)
    (hz : ∀ᶠ i in (R.U : Filter ℕ), z 1 i + 2 * Real.log (R.J i) ≤ z 0 i) (v : Fin 3) :
    ∃ y, R.equidistribution_bound_probabilistic_independence_bounds (eval_family_on_support Z v) y := by
  fin_cases v
  exacts [⟨_, one_point_weighted_sum_probabilistic_independence_bounds.sum_satisfies 0⟩, ⟨_, one_point_weighted_sum_probabilistic_independence_bounds.from_log_bound hz⟩, ⟨_, one_point_weighted_sum_probabilistic_independence_bounds.sum_satisfies 1⟩]
theorem zmod_equidistribution_main.eval_family_on_support {E} (h : R.zmod_equidistribution_main Z E) (v : Fin 3) :
    R.zmod_equidistribution_main (fun _ : Unit => eval_family_on_support Z v) fun p _ => ![E p 0, E p 0 + E p 1, E p 1] v := by
  let L : ∀ m : ℕ, (Fin 2 → ZMod m) →+ (Unit → ZMod m) := fun m =>
    AddMonoidHom.mk' (fun x _ => ![x 0, x 0 + x 1, x 1] v) fun x y => by
      funext; fin_cases v <;> simp [add_add_add_comm]
  have hL : ∀ m, Function.Surjective (L m) := fun m y => by
    fin_cases v
    exacts [⟨![y (), 0], by funext; simp [L]⟩, ⟨![y (), 0], by funext; simp [L]⟩, ⟨![0, y ()], by funext; simp [L]⟩]
  refine ⟨h.1.mono fun p hp => ?_, (isBigO_of_le _ fun p => ?_).trans h.2⟩
  · convert hp.comp (probabilistic_independence_bounds.surjective_add_hom_is_measurable (L _) (hL _)) using 1
    funext ω u; fin_cases v <;> rfl
  · unfold probabilistic_independence_bounds.probability_x
    rw [Real.norm_of_nonneg measureReal_nonneg, Real.norm_of_nonneg measureReal_nonneg]
    refine measureReal_mono fun ω hω => ?_
    by_contra hc
    simp only [Set.mem_ofPred_eq, not_exists, not_not] at hc
    obtain ⟨_, hu⟩ := hω
    apply hu
    fin_cases v <;> simp [ultrafilter_growth_data.eval_family_on_support, hc]
end ultrafilter_growth_data

namespace mirror_pair_structure
variable {R : ultrafilter_growth_data} (S : mirror_pair_structure R) {Z : Fin 2 → indexed_integer_family_abbrev} {z : Fin 2 → ℕ → ℝ}
def integer_cast_bound_at_level (Z : Fin 2 → indexed_integer_family_abbrev) (v : Fin 3) : S.X := S.K (fun _ : Unit => ultrafilter_growth_data.eval_family_on_support Z v) fun p => top R.n 1 p.2
theorem s_evaluation (one_point_weighted_sum_probabilistic_independence_bounds : R.indexed_family_independence Z z) (hz : ∀ᶠ i in (R.U : Filter ℕ), z 1 i + 2 * Real.log (R.J i) ≤ z 0 i) {E}
    (hE : R.zmod_equidistribution_main Z E) (v : Fin 3) :
    S.witt_congruence_pair (fun p => S.A.field_map p.2 (S.rep (S.integer_cast_bound_at_level Z v) p.1)) fun p => zeta_eval_triple (S.ζ p) (E p) v :=
  approximable_by_witness.Z_satisfies_relation (implies_witness_weighted_valuation (S.rep_satisfies_relation _)) (S.K_operator_matches_zeta (fun _ => one_point_weighted_sum_probabilistic_independence_bounds.triple_element_relation_existence hz v) (hE.eval_family_on_support v) _)
end mirror_pair_structure

end entropy_decomposition_determinant.measure_minkowski_constructions
