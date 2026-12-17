module
public import Proofs.partition_function_invariance

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace entropy_decomposition_determinant.measure_minkowski_constructions.ultrafilter_limit_structure_height_and_prime_bounds
open Function (update update_self update_of_ne update_idem update_comm)

variable {R : ultrafilter_growth_data} {ρ : Type} [Fintype ρ] [DecidableEq ρ] {V : ρ → indexed_integer_family_abbrev} {z : ρ → ℕ → ℝ}

theorem ultrafilter_perturbation_preserves_dependence (h : R.indexed_family_independence V z) (α : ρ) (f : ℕ → (ρ → ℤ) → ℤ) (hf : ∀ i,
    DependsOn (f i) {α}ᶜ)
    {s : ℕ → ℝ} (hs : R.equidistribution_bound_probabilistic_independence_bounds (fun i ω => f i fun β => V β i ω) s)
    (hle : ∀ᶠ i in (R.U : Filter ℕ), s i + Real.log (R.J i) ≤ z α i) :
    R.indexed_family_independence (update V α fun i ω => V α i ω + f i fun β => V β i ω) z := by
  refine (ultrafilter_growth_data.update_preserves_independence_ultrafilter_limit_independence_3 h α f hf ⟨1, ultrafilter_growth_data.negligible_vs_inverse_J.mono'
    (ultrafilter_growth_data.equidistribution_bound_probabilistic_independence_bounds.congr_ae_exp hs) (Eventually.of_forall fun _ => measureReal_nonneg) ?_⟩).1
  filter_upwards [hle, ultrafilter_growth_data.tendsto_R_J_atTop.eventually_gt_atTop 0] with i hi left_kernel_of_one_minus_eps
  have : Real.exp (s i) ≤ 1 * Real.exp (z α i) / R.J i := by
    rw [one_mul, le_div_iff₀ left_kernel_of_one_minus_eps, ← Real.exp_log left_kernel_of_one_minus_eps, ← Real.exp_add]
    exact Real.exp_le_exp.2 hi
  exact measureReal_mono fun _ hω => lt_of_le_of_lt this hω

theorem feasibility_preserved_under_update (h : R.indexed_family_independence V z) {α γ : ρ} (kernel_nonzero : α ≠ γ)
    (hle : ∀ᶠ i in (R.U : Filter ℕ), z γ i + Real.log (R.J i) ≤ z α i) : R.indexed_family_independence (update V α (V α +
        V γ)) z :=
  ultrafilter_perturbation_preserves_dependence h α (fun _ x => x γ) (fun _ _ _ hx => hx γ kernel_nonzero.symm) (ultrafilter_growth_data.indexed_family_independence.sum_satisfies h γ)
      hle

theorem kernel_invariant_under_update_admissibility_kernel_invariance_3 (W : cone_framework R) (h : cone_framework.compatible_family_truncated_gauge_approximation R V) {α γ : ρ} (kernel_nonzero : α ≠ γ)
    (hs : ∃ s, R.equidistribution_bound_probabilistic_independence_bounds (V α + V γ) s) {b : ρ × Fin R.n → ℝ≥0}
    (hb : ∀ l, tag_of (fun j => b (α, j)) l ≤ tag_of (fun j => b (γ, j)) l) :
    W.K (update V α (V α + V γ)) b = W.K V b := by
  simpa only [one_smul] using W.entropy_update_invariance V α γ 1 1 b kernel_nonzero h.1 h.2 (ultrafilter_growth_data.constant_is_subexponential 1)
    (ultrafilter_growth_data.constant_is_subexponential 1) (.of_forall fun _ => one_ne_zero) (by simpa only [one_smul] using hs) hb

structure lifting_structure_weighted_triple_approximation (R : ultrafilter_growth_data) (u : ℕ → ℕ) (z : ρ → ℕ → ℝ) (α p q γ : ρ) : Prop where
  h_alpha_ne_prime : α ≠ p
  h_alpha_ne_q : α ≠ q
  alpha_ne_gamma : α ≠ γ
  of_symm_c : p ≠ q
  h_ne : q ≠ γ
  pair : ∀ᶠ i in (R.U : Filter ℕ), z p i = z q i + 2 * Real.log (R.J i) ∧ Real.log (u i) +
      Real.log (R.J i) ≤ z q i
  top : ∀ᶠ i in (R.U : Filter ℕ), z p i + Real.log (u i) + Real.log (R.J i) ≤ z α i
  low : ∀ᶠ i in (R.U : Filter ℕ), z γ i + Real.log (R.J i) ≤ z q i

variable {u : ℕ → ℕ} {α p q γ : ρ}

theorem log_j_nonneg_admissibility_kernel_invariance_3 : ∀ᶠ i in (R.U : Filter ℕ), 0 ≤ Real.log (R.J i) :=
  (ultrafilter_growth_data.tendsto_R_J_atTop.eventually_ge_atTop 1).mono fun _ hi => Real.log_nonneg hi

theorem sandwich_preserves_property {x y w : ℕ → ℝ} (hy : R.sequence_growth_bounds y) (hw : R.sequence_growth_bounds w)
    (h : ∀ᶠ i in (R.U : Filter ℕ), y i ≤ x i ∧ x i ≤ w i) : R.sequence_growth_bounds x := by
  obtain ⟨c, hc, hwc⟩ := hw.2
  refine ⟨?_, c, hc, ?_⟩
  · filter_upwards [hy.1, h] with i h1 h2 using h1.trans h2.1
  · filter_upwards [hwc, h] with i h1 h2 using h2.2.trans h1

omit [DecidableEq ρ] in
theorem lifting_structure_weighted_triple_approximation.z_p_plus_log_u_has_property (s : lifting_structure_weighted_triple_approximation R u z α p q γ) (h : R.indexed_family_independence V z) : R.sequence_growth_bounds fun i => z p i +
    Real.log (u i) := by
  refine sandwich_preserves_property (h.2.1 p) (h.2.1 α) ?_
  filter_upwards [s.top, log_j_nonneg_admissibility_kernel_invariance_3 (R := R)] with i h1 left_kernel_of_one_minus_eps
  have hu : 0 ≤ Real.log (u i) := Real.log_natCast_nonneg _
  constructor <;> linarith

omit [Fintype ρ] [DecidableEq ρ] in
theorem lifting_structure_weighted_triple_approximation.tail_span (s : lifting_structure_weighted_triple_approximation R u z α p q γ) : ∀ᶠ i in (R.U : Filter ℕ), z γ i + Real.log (R.J i) ≤
    z α i := by
  filter_upwards [s.pair, s.top, s.low, log_j_nonneg_admissibility_kernel_invariance_3 (R := R)] with i h1 h2 h3 left_kernel_of_one_minus_eps
  have hu : 0 ≤ Real.log (u i) := Real.log_natCast_nonneg _
  linarith [h1.1]

omit [DecidableEq ρ] in
theorem lifting_structure_weighted_triple_approximation.sum_satisfies (s : lifting_structure_weighted_triple_approximation R u z α p q γ) (hu : (transcendental_witness.inf u).base_change_data R) (h : R.indexed_family_independence V z) :
    R.equidistribution_bound_probabilistic_independence_bounds (ring_hom_agreement_on_vanishing_elements u • V p + V q) fun i => z p i + Real.log (u i) := by
  let e : Unit ⊕ (Unit ⊕ Empty) ↪ ρ :=
    ⟨Sum.elim (fun _ => p) (Sum.elim (fun _ => q) Empty.elim), by
      rintro (_ | _ | x) (_ | _ | y) hx <;>
        first | rfl | exact absurd hx s.of_symm_c | exact absurd hx.symm s.of_symm_c | exact x.elim | exact
            y.elim⟩
  have hc := h.comp e
  have hP : R.height_data_structure_ultrafilter_limit_independence (fun _ : Unit => V p) (fun _ => V q) (Empty.elim : Empty →
      indexed_integer_family_abbrev) (z p) (z q) Empty.elim u :=
    { indexed_family_indep := by
        convert hc using 1 <;> funext x <;> rcases x with _ | _ | x <;> first | rfl | exact x.elim
      image_of_X_in_quotient := s.pair.mono fun _ hi => hi.1
      h_eventual_log_bound := by filter_upwards [hu.1, s.pair] with i h1 h2 using ⟨h1, h2.2⟩
      depth := hu.2.2 u rfl
      sequence_growth := h.2.1 q
      size := s.z_p_plus_log_u_has_property h }
  exact hP.scaled_subspace_membership ()

theorem lifting_structure_weighted_triple_approximation.feasibility_preserved_under_complex_update (s : lifting_structure_weighted_triple_approximation R u z α p q γ) (hu : (transcendental_witness.inf u).base_change_data R) (h : R.indexed_family_independence V z) :
    R.indexed_family_independence (update V α (V α + (ring_hom_agreement_on_vanishing_elements u • V p + V q))) z :=
  ultrafilter_perturbation_preserves_dependence h α (fun i x => (u i : ℤ) * x p + x q)
    (fun _ _ _ hx => by simp only [hx p s.h_alpha_ne_prime.symm, hx q s.h_alpha_ne_q.symm]) (s.sum_satisfies hu h) s.top

variable {a b c : ℕ → ℕ} (W : main_structure_measure_minkowski_constructions R a b c) {w : ρ × Fin R.n → ℝ≥0}

theorem nu_kernel_invariant_under_complex_update (hn : 0 < R.n) (hu : (transcendental_witness.inf u).base_change_data R) (s : lifting_structure_weighted_triple_approximation R u z α p q γ) (h : R.indexed_family_independence V z)
    (hpq : interleave_condition (fun j => w (p, j)) fun j => w (q, j)) (h_alpha_eq_p : ∀ j, w (α, j) = w (p, j)) :
    W.ν (.inf u) (W.K (update V α (V α + (ring_hom_agreement_on_vanishing_elements u • V p + V q))) w) = W.ν (.inf u) (W.K V w) := by
  have hV' := s.feasibility_preserved_under_complex_update hu h
  have e1 := main_structure_measure_minkowski_constructions.partition_function_update_invariance W hn hu (hu.2.2 u rfl) h s.of_symm_c s.pair (s.z_p_plus_log_u_has_property h) w hpq
  have e2 := main_structure_measure_minkowski_constructions.partition_function_update_invariance W hn hu (hu.2.2 u rfl) hV' s.of_symm_c s.pair (s.z_p_plus_log_u_has_property h) w hpq
  rw [update_of_ne s.h_alpha_ne_prime.symm, update_of_ne s.h_alpha_ne_q.symm] at e2
  change W.ν _ (W.K (update V p (ring_hom_agreement_on_vanishing_elements u • V p + V q)) w) = _ at e1
  change W.ν _ (W.K (update _ p (ring_hom_agreement_on_vanishing_elements u • V p + V q)) w) = _ at e2
  have hG : cone_framework.compatible_family_truncated_gauge_approximation R (update V p (ring_hom_agreement_on_vanishing_elements u • V p + V q)) := by
    simpa only [one_smul] using cone_framework.compatible_family_truncated_gauge_approximation.apply_equiv_x (cone_framework.compatible_family_truncated_gauge_approximation.locally_orthogonal_of_pointwise h) s.of_symm_c (β := ring_hom_agreement_on_vanishing_elements u) (χ :=
        1)
      hu.2.1 (hu.1.mono fun i (hi : 2 ≤ u i) => by simp only [ring_hom_agreement_on_vanishing_elements]; omega) ⟨_,
          by rw [one_smul]; exact s.sum_satisfies hu h⟩
  have g_inverse_lipschitz := kernel_invariant_under_update_admissibility_kernel_invariance_3 W.tocone_framework hG s.h_alpha_ne_prime ⟨z α, by
    rw [update_of_ne s.h_alpha_ne_prime, update_self]
    simpa using ultrafilter_growth_data.indexed_family_independence.sum_satisfies hV' α⟩
    (b := w) (fun l => by simp only [h_alpha_eq_p, le_refl])
  rw [update_of_ne s.h_alpha_ne_prime, update_self, update_comm s.h_alpha_ne_prime.symm] at g_inverse_lipschitz
  rw [← e2, g_inverse_lipschitz, e1]

theorem nu_kernel_invariant_under_simple_update (hn : 0 < R.n) (hu : (transcendental_witness.inf u).base_change_data R) (s : lifting_structure_weighted_triple_approximation R u z α p q γ) (h : R.indexed_family_independence V z)
    (hpq : interleave_condition (fun j => w (p, j)) fun j => w (q, j)) (h_alpha_eq_p : ∀ j, w (α, j) = w (p, j))
    (weight_agreement : ∀ j, w (q, j) = w (γ, j)) :
    W.ν (.inf u) (W.K (update V α (V α + V γ)) w) = W.ν (.inf u) (W.K V w) := by
  have hA := feasibility_preserved_under_update h s.alpha_ne_gamma s.tail_span
  have hV₁ := feasibility_preserved_under_update h s.h_ne s.low
  have hsq : R.equidistribution_bound_probabilistic_independence_bounds (V q + V γ) (z q) := by simpa using ultrafilter_growth_data.indexed_family_independence.sum_satisfies hV₁ q
  rw [← nu_kernel_invariant_under_complex_update W hn hu s hA hpq h_alpha_eq_p,
    ← kernel_invariant_under_update_admissibility_kernel_invariance_3 W.tocone_framework (cone_framework.compatible_family_truncated_gauge_approximation.locally_orthogonal_of_pointwise (s.feasibility_preserved_under_complex_update hu hA)) s.h_ne
      ⟨z q, by simpa [update_of_ne s.h_alpha_ne_q.symm, update_of_ne s.alpha_ne_gamma.symm] using hsq⟩ (fun l => by simp
          only [weight_agreement, le_refl]),
    ← kernel_invariant_under_update_admissibility_kernel_invariance_3 W.tocone_framework (cone_framework.compatible_family_truncated_gauge_approximation.locally_orthogonal_of_pointwise h) s.h_ne ⟨z q, hsq⟩ (fun l => by simp only [weight_agreement,
        le_refl]),
    ← nu_kernel_invariant_under_complex_update W hn hu s hV₁ hpq h_alpha_eq_p]
  congr 2
  funext δ i ω
  by_cases h_val_one : δ = α
  · subst h_val_one
    simp [update_of_ne, s.h_alpha_ne_q, s.of_symm_c, s.h_alpha_ne_q.symm, s.h_alpha_ne_prime.symm]
    ring
  by_cases h_eps_le_delta : δ = q
  · subst h_eps_le_delta
    simp [update_of_ne, s.h_alpha_ne_q, s.h_alpha_ne_q.symm, s.alpha_ne_gamma.symm]
  simp [update_of_ne, h_val_one, h_eps_le_delta]

end entropy_decomposition_determinant.measure_minkowski_constructions.ultrafilter_limit_structure_height_and_prime_bounds
