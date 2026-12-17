module

public import Proofs.piecewise_approximant
public import Proofs.coprime_height_approximation
import Proofs.local_congruence_measure

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace entropy_decomposition_determinant.measure_minkowski_constructions.shifted_lattice_and_kernel_approximation
open log_growth_and_coprime_approximation
variable {R : ultrafilter_growth_data} {σ : Type} [Fintype σ]

def double_iterate_power (R : ultrafilter_growth_data) (z : σ → ℕ → ℝ) : Set (ℕ → ℝ) :=
  Set.range fun p : σ × ℕ => fun i => z p.1 i + p.2 * Real.log (2 * R.J i ^ 2 * R.P₀ i)

omit [Fintype σ] in
theorem log_shifted_set_membership (z : σ → ℕ → ℝ) (α : σ) : cone_framework.tower_data_probabilistic_independence_bounds R (double_iterate_power R z) (z α) := fun k => ⟨(α, k), rfl⟩

def filter_structure_shift_lift_convexity (W : cone_framework R) (Z : σ → indexed_integer_family_abbrev) (z : σ → ℕ → ℝ) (k : σ → ℕ) (a : σ × Fin R.n → ℝ≥0) (e : ℝ) : Prop :=
  ∀ (P : ℕ → ℕ) (Z₂ : σ → indexed_integer_family_abbrev), (∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.shift_join i) → W.good_function_structure_probabilistic_independence_bounds (double_iterate_power R z) P →
    R.indexed_family_independence Z₂ z → (∀ α, R.sub_module_monotone_structure (fun i => P i ^ k α) (Z α) (Z₂ α)) →
    dist (W.ν (.fin P) (W.K Z a)) (W.ν (.fin P) (W.K Z₂ a)) ≤ e

theorem exists_bound_pair {Z : σ → indexed_integer_family_abbrev} {z} (h : R.indexed_family_independence Z z) {m : ℕ} {u : Fin m → ℕ → ℕ} (h0 : ∀ b i, 0 < u b i)
    {w : ℝ} (hw : 0 < w) (hu : ∀ b, Tendsto (fun i => Real.log (u b i) / R.J i) (R.U : Filter ℕ) (𝓝 w))
    (hcop : ∀ i, Pairwise fun b b' => Nat.Coprime (u b i) (u b' i)) {k : σ → ℕ} (hk : ∀ α, 0 < k α)
    (ht : ∀ α, m * (k α * w) < R.weight_function_sieve_bilinear_intersection_axioms (z α)) :
    ∃ H : Fin m → Set ideal_saturation_main_theorems, ultrafilter_growth_data.simultaneously_diagonalizable H ∧
      ∀ b, ∀ g ∈ H b, ∀ α, R.sub_module_monotone_structure (fun i => u b i ^ k α) (Z α) (g • Z α) := by
  have error_bound_expression_approximation_error_bounds_3_3 := fun α => log_product_tendsto_sum Finset.univ h0 hu (k α)
  simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at error_bound_expression_approximation_error_bounds_3_3
  refine filter_congruence_existence h.1 (fun b α i => u b i ^ k α) ?_
    (h.constant_color_count (fun α i => ∏ b, u b i ^ k α) (fun α i => ?_) (fun α => log_growth_implies_algebraic_element_in_adjoin (error_bound_expression_approximation_error_bounds_3_3 α)) fun α => ?_)
  · filter_upwards [eventually_all.2 fun b => eventually_at_least_two hw (hu b)] with i hi
    exact ⟨fun b α => (hi b).trans (Nat.le_self_pow (hk α).ne' _),
      fun α b b' h => Nat.Coprime.pow _ _ (hcop i h)⟩
  · exact Finset.prod_pos fun b _ => pow_pos (h0 b i) _
  · exact Or.inr ((ultrafilter_growth_data.limit_of_eventually_constant (error_bound_expression_approximation_error_bounds_3_3 α)).trans_lt (ht α))

theorem bounded_point_existence (W : cone_framework R) {Z : σ → indexed_integer_family_abbrev} {z} (h : R.indexed_family_independence Z z) {k : σ → ℕ} {a : σ × Fin R.n → ℝ≥0}
    {e : ℝ} (st : filter_structure_shift_lift_convexity W Z z k a e) {Ps : ℕ → Finset ℕ} (h_ball_bound : ∀ i, Ps i ⊆ R.shift_join i)
    (cone_satisfaction : ∀ P : ℕ → ℕ, (∀ᶠ i in (R.U : Filter ℕ), P i ∈ Ps i) → W.good_function_structure_probabilistic_independence_bounds (double_iterate_power R z) P)
    (ok : (place_type_measure_minkowski_constructions.fin fun i => ∏ P ∈ Ps i, P).valid_encoding_structure_conditional_midpoint_protocol R) (G : Subgroup ideal_saturation_main_theorems)
    (hG : ∀ g ∈ G, ∀ α, R.sub_module_monotone_structure (fun i => (∏ P ∈ Ps i, P) ^ k α) (Z α) (g • Z α)) :
    ∃ p : W.B (.fin fun i => ∏ P ∈ Ps i, P), (∀ g ∈ G, g • p = p) ∧ dist p (W.ν _ (W.K Z a)) ≤ e := by
  have : IsIsometricSMul G (W.B (.fin fun i => ∏ P ∈ Ps i, P)) := ⟨fun g => isometry_smul _ (g : ideal_saturation_main_theorems)⟩
  obtain ⟨p, fix, of_target⟩ := katet_metric_space.fixed_point_near_orbit_convex_geometry_busemann (G := G) (W.ν (.fin fun i => ∏ P ∈ Ps i, P) (W.K Z a)) e
    fun g => by
      rw [Subgroup.smul_def, ← W.nu_equivariant _ _ _ ok, W.K_scalar_compatibility _ _ _ fun α => ⟨_, h.implies_pointwise α⟩, dist_comm]
      refine W.uniform_distance_bound_via_products Ps _ _ _ (fun i P hP => (Finset.mem_filter.1 (h_ball_bound i hP)).2) ok fun P hP => ?_
      refine st P _ (hP.mono fun i hi => h_ball_bound i hi) (cone_satisfaction P hP) (h.smul g) fun α => ?_
      exact divisibility_preserves_relation_log_growth_and_coprime_approximation_2 (hG g g.2 α) (hP.mono fun i hi => pow_dvd_pow_of_dvd (Finset.dvd_prod_of_mem _ hi) _)
  exact ⟨p, fun g hg => fix ⟨g, hg⟩, of_target⟩

theorem squarefree_coprime_fixed_points_existence {a' b c : ℕ → ℕ} (W : main_structure_measure_minkowski_constructions R a' b c) {Z : σ → indexed_integer_family_abbrev} {z} (h : R.indexed_family_independence Z z) {k : σ → ℕ}
    {a : σ × Fin R.n → ℝ≥0} {e : ℝ} (st : filter_structure_shift_lift_convexity W.tocone_framework Z z k a e) (hk : ∀ α, 0 < k α) (m : ℕ) {w : ℝ}
    (hw : 0 < w) (ht : ∀ α, m * (k α * w) < R.weight_function_sieve_bilinear_intersection_axioms (z α)) :
    ∃ (u : Fin m → ℕ → ℕ) (pt : ∀ β, W.B (.fin (u β))), (∀ β, (place_type_measure_minkowski_constructions.fin (u β)).valid_encoding_structure_conditional_midpoint_protocol R ∧ (place_type_measure_minkowski_constructions.fin (u β)).depth R = w) ∧
      (∀ i, Pairwise fun β β' => Nat.Coprime (u β i) (u β' i)) ∧ (∀ β i, Squarefree (u β i)) ∧
      (∃ H : Fin m → Set ideal_saturation_main_theorems, ultrafilter_growth_data.simultaneously_diagonalizable H ∧ ∀ β, ∀ g ∈ H β, g • pt β = pt β) ∧
      ∀ β, dist (pt β) (W.ν _ (W.K Z a)) ≤ e := by
  obtain ⟨𝒢, h_ball_bound, h_ae_nonsingular, cone_satisfaction⟩ := W.good (double_iterate_power R z) (Set.countable_range _)
  obtain ⟨Ps, hPs, hdisj, -, h_error_bound_eq⟩ :=
    R.disjoint_multiplicative_decomposition 𝒢 h_ball_bound h_ae_nonsingular 1 (ultrafilter_growth_data.const_ultrafilter_limit_independence 1) (fun _ => one_pos) m hw
  have prime : ∀ β i, ∀ P ∈ Ps β i, P.Prime := fun β i P hP => (Finset.mem_filter.1 (h_ball_bound i (hPs β i hP))).2
  have hcop : ∀ i, Pairwise fun β β' => Nat.Coprime (∏ P ∈ Ps β i, P) (∏ P ∈ Ps β' i, P) := fun i β β' h =>
    Nat.Coprime.prod_left fun P hP => Nat.Coprime.prod_right fun P' hP' =>
      (Nat.coprime_primes (prime β i P hP) (prime β' i P' hP')).2 ((hdisj i h).forall_ne_finset hP hP')
  obtain ⟨H, hH, jacobian_eq⟩ := exists_bound_pair h (u := fun β i => ∏ P ∈ Ps β i, P)
    (fun β i => Finset.prod_pos fun P hP => (prime β i P hP).pos) hw h_error_bound_eq hcop hk ht
  have point := fun β => (hH.exists_subgroup_equal_to_set β).elim fun G hG => (bounded_point_existence W.tocone_framework h st
    (fun i => (hPs β i).trans (h_ball_bound i)) (fun P hP => cone_satisfaction P (hP.mono fun i hi => hPs β i hi))
    (positive_log_growth_implies_good_parameters hw (h_error_bound_eq β)) G fun g hg α => jacobian_eq β g (hG ▸ hg) α).imp fun p hp =>
      And.intro (fun g (hg : g ∈ H β) => hp.1 g (by rwa [← hG] at hg)) hp.2
  choose pt fix of_target using point
  refine ⟨fun β i => ∏ P ∈ Ps β i, P, pt, fun β => ⟨positive_log_growth_implies_good_parameters hw (h_error_bound_eq β), ultrafilter_growth_data.limit_of_eventually_constant (h_error_bound_eq β)⟩, hcop,
    fun β i => ?_, ⟨H, hH, fix⟩, of_target⟩
  refine Finset.squarefree_prod_of_pairwise_isCoprime (fun P hP P' hP' h => ?_)
    fun P hP => (prime β i P hP).squarefree
  exact Nat.coprime_iff_isRelPrime.1 ((Nat.coprime_primes (prime β i P hP) (prime β i P' hP')).2 h)

end entropy_decomposition_determinant.measure_minkowski_constructions.shifted_lattice_and_kernel_approximation
