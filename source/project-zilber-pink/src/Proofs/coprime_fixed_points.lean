module

public import Proofs.ultrafilter_approximation_limit
public import Proofs.coprime_weighted_approximation
import Proofs.localized_congruence_translates

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace entropy_decomposition_determinant.measure_minkowski_constructions.shifted_lattice_and_kernel_approximation
open log_growth_and_coprime_approximation
variable {R : ultrafilter_growth_data} {σ : Type} [Fintype σ]

def sequence_selector_def (R : ultrafilter_growth_data) (z : σ → ℕ → ℝ) : Set (ℕ → ℝ) :=
  Set.range fun p : σ × ℕ => fun i => z p.1 i + p.2 * Real.log (2 * R.J i ^ 2 * R.P₀ i)

omit [Fintype σ] in
theorem shifted_sequence_hyperfilter_limit_structure (z : σ → ℕ → ℝ) (α : σ) : cone_framework.flat_sequence R (sequence_selector_def R z) (z α) :=
  fun k => ⟨(α, k), rfl⟩

def filter_structure_shift_lift_convexity (W : cone_framework R) (Z : σ → indexed_integer_family_abbrev) (z : σ → ℕ → ℝ) (k : σ → ℕ) (a : σ × Fin R.n → ℝ≥0)
    (e : ℝ) : Prop :=
  ∀ (P : ℕ → ℕ) (Z₂ : σ → indexed_integer_family_abbrev), (∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.holds_for_small_eta i) → W.good_function_structure_probabilistic_independence_bounds (sequence_selector_def R z) P →
    R.indexed_family_independence Z₂ z → (∀ α, R.SubmoduleRelation (fun i => P i ^ k α) (Z α) (Z₂ α)) →
    dist (W.ν (.fin P) (W.K Z a)) (W.ν (.fin P) (W.K Z₂ a)) ≤ e

theorem bounded_fiber_partition {Z : σ → indexed_integer_family_abbrev} {z} (h : R.indexed_family_independence Z z) {m : ℕ} {u : Fin m → ℕ → ℕ}
    (h0 : ∀ b i, 0 < u b i) {w : ℝ} (hw : 0 < w)
    (hu : ∀ b, Tendsto (fun i => Real.log (u b i) / R.J i) (R.U : Filter ℕ) (𝓝 w))
    (hcop : ∀ i, Pairwise fun b b' => Nat.Coprime (u b i) (u b' i)) {k : σ → ℕ} (hk : ∀ α, 0 < k α)
    (ht : ∀ α, m * (k α * w) < R.weight_function_sieve_bilinear_intersection_axioms (z α)) :
    ∃ H : Fin m → Set ideal_saturation_main_theorems, ultrafilter_growth_data.simultaneously_diagonalizable H ∧
      ∀ b, ∀ g ∈ H b, ∀ α, R.SubmoduleRelation (fun i => u b i ^ k α) (Z α) (g • Z α) := by
  have two := Filter.eventually_all.2 fun b => log_growth_eventually_bounded_below hw (hu b)
  refine existence_of_good_translates h.1 (fun b α i => u b i ^ k α) (two.mono fun i hi => ⟨fun b α =>
    (hi b).trans (Nat.le_self_pow (hk α).ne' _), fun α b b' hb => (hcop i hb).pow _ _⟩) ?_
  have error_bound_expression_approximation_error_bounds_3_3 α := tendsto_log_product_over_normalizer Finset.univ h0 hu (k α)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at error_bound_expression_approximation_error_bounds_3_3
  exact h.pair_well_formed _ (fun α i => Finset.prod_pos fun b _ => pow_pos (h0 b i) _)
    (fun α => log_growth_implies_property (error_bound_expression_approximation_error_bounds_3_3 α)) fun α => .inr ((ultrafilter_growth_data.ultralimit_unique (error_bound_expression_approximation_error_bounds_3_3 α)).trans_lt (ht α))

theorem maximal_ideal_quotient (W : cone_framework R) {Z : σ → indexed_integer_family_abbrev} {z} (h : R.indexed_family_independence Z z) {k : σ → ℕ}
    {a : σ × Fin R.n → ℝ≥0} {e : ℝ} (st : filter_structure_shift_lift_convexity W Z z k a e) {Ps : ℕ → Finset ℕ}
    (h_ball_bound_2 : ∀ i, Ps i ⊆ R.holds_for_small_eta i)
    (cone_satisfaction : ∀ P : ℕ → ℕ, (∀ᶠ i in (R.U : Filter ℕ), P i ∈ Ps i) → W.good_function_structure_probabilistic_independence_bounds (sequence_selector_def R z) P)
    (ok : (transcendental_witness.fin fun i => ∏ P ∈ Ps i, P).base_change_data R) (G : Subgroup ideal_saturation_main_theorems)
    (hG : ∀ g ∈ G, ∀ α, R.SubmoduleRelation (fun i => (∏ P ∈ Ps i, P) ^ k α) (Z α) (g • Z α)) :
    ∃ p : W.B (.fin fun i => ∏ P ∈ Ps i, P), (∀ g ∈ G, g • p = p) ∧
      dist p (W.ν _ (W.K Z a)) ≤ e := by
  have (𝔭 : transcendental_witness) : IsIsometricSMul G (W.B 𝔭) := ⟨fun g => isometry_smul (W.B 𝔭) (g : ideal_saturation_main_theorems)⟩
  obtain ⟨p, hp, hd⟩ := katet_metric_space.exists_fixed_point_near_orbit (G := G) (W.ν _ (W.K Z a)) e fun g => by
    rw [Subgroup.smul_def, ← W.nu_equivariant _ _ _ ok, W.entropy_scalar_mul_commutes _ _ _ fun α => ⟨_, h.sum_satisfies α⟩]
    refine W.finite_product_vn_bound _ _ _ e (fun i P hP => (Finset.mem_filter.1 (h_ball_bound_2 i hP)).2) ok fun P hP => ?_
    exact (dist_comm _ _).trans_le <| st P _ (hP.mono fun i hi => h_ball_bound_2 i hi) (cone_satisfaction P hP)
      (h.smul g) fun α => divisibility_preserves_relation_log_growth_and_coprime_approximation_3 (hG g g.2 α)
        (hP.mono fun i hi => pow_dvd_pow_of_dvd (Finset.dvd_prod_of_mem _ hi) _)
  exact ⟨p, fun g hg => hp ⟨g, hg⟩, hd⟩

theorem exists_small_generators {a' b c : ℕ → ℕ} (W : main_structure_measure_minkowski_constructions R a' b c) {Z : σ → indexed_integer_family_abbrev} {z}
    (h : R.indexed_family_independence Z z) {k : σ → ℕ} {a : σ × Fin R.n → ℝ≥0} {e : ℝ}
    (st : filter_structure_shift_lift_convexity W.tocone_framework Z z k a e) (hk : ∀ α, 0 < k α) (m : ℕ) {w : ℝ}
    (hw : 0 < w) (ht : ∀ α, m * (k α * w) < R.weight_function_sieve_bilinear_intersection_axioms (z α)) :
    ∃ (u : Fin m → ℕ → ℕ) (pt : ∀ β, W.B (.fin (u β))),
      (∀ β, (transcendental_witness.fin (u β)).base_change_data R ∧ (transcendental_witness.fin (u β)).depth R = w) ∧
      (∀ i, Pairwise fun β β' => Nat.Coprime (u β i) (u β' i)) ∧ (∀ β i, Squarefree (u β i)) ∧
      (∃ H : Fin m → Set ideal_saturation_main_theorems, ultrafilter_growth_data.simultaneously_diagonalizable H ∧ ∀ β, ∀ g ∈ H β, g • pt β = pt β) ∧
      ∀ β, dist (pt β) (W.ν _ (W.K Z a)) ≤ e := by
  obtain ⟨𝒢, h𝒢, hm, hg⟩ := W.good (sequence_selector_def R z) (Set.countable_range _)
  obtain ⟨Ps, hs, hdis, -, hr⟩ := R.monotone_partition_existence 𝒢 h𝒢 hm (fun _ => 1)
    ⟨0, .of_forall fun _ => by simp⟩ (fun _ => one_pos) m hw
  have pr β i P (hP : P ∈ Ps β i) : P.Prime := (Finset.mem_filter.1 (h𝒢 i (hs β i hP))).2
  have distance_bound_for_approximants_probabilistic_independence_bounds i β β' (kernel_nonzero : β ≠ β') : Nat.Coprime (∏ P ∈ Ps β i, P) (∏ P ∈ Ps β' i, P) :=
    Nat.Coprime.prod_left fun P hP => Nat.Coprime.prod_right fun Q hQ => (Nat.coprime_primes
      (pr β i P hP) (pr β' i Q hQ)).2 fun e => Finset.disjoint_left.1 (hdis i kernel_nonzero) hP (e ▸ hQ)
  obtain ⟨H, hH, hc⟩ := bounded_fiber_partition h (fun β i => Finset.prod_pos fun P hP => (pr β i P hP).pos)
    hw hr distance_bound_for_approximants_probabilistic_independence_bounds hk ht
  choose K hK using hH.indexed_set_is_subgroup
  choose pt existence_special_eigenvector hd using fun β => maximal_ideal_quotient W.tocone_framework h st (fun i => (hs β i).trans (h𝒢 i))
    (fun P hP => hg P (hP.mono fun i hi => hs β i hi)) (log_growth_implies_divisibility hw (hr β)) (K β)
    fun g hg => hc β g (Set.ext_iff.1 (hK β) g |>.1 hg)
  refine ⟨fun β i => ∏ P ∈ Ps β i, P, pt, fun β => ⟨log_growth_implies_divisibility hw (hr β), ultrafilter_growth_data.ultralimit_unique (hr β)⟩,
    distance_bound_for_approximants_probabilistic_independence_bounds, fun β i => Finset.squarefree_prod_of_pairwise_isCoprime (fun P hP Q hQ ne =>
      Nat.coprime_iff_isRelPrime.1 ((Nat.coprime_primes (pr β i P hP) (pr β i Q hQ)).2 ne))
      fun P hP => (pr β i P hP).prime.squarefree,
    ⟨H, hH, fun β g hg => existence_special_eigenvector β g (Set.ext_iff.1 (hK β) g |>.2 hg)⟩, hd⟩

end entropy_decomposition_determinant.measure_minkowski_constructions.shifted_lattice_and_kernel_approximation
