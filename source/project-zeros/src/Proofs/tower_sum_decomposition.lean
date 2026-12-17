module

public import Proofs.coprime_shift_decomposition
public import Proofs.separated_section
public import Proofs.ultrafilter_sum_approximation
import Proofs.scaled_weighted_decomposition

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space katet_metric_space matrix_step_filtration_foundations Matrix
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p]
  [Algebra (ZMod p) K] [IsAlgClosed K]

theorem sl2f_structure.equiv_point_decomposition (S : sl2f_structure M) {m : ℕ} (hS : S.toorthogonal_decomposition_probabilistic_independence_bounds.pi_vanishes_outside_range_filtration_shift_and_stabilization m)
    (C : Finset (OnePoint (ZMod p)))
    (y : OnePoint K → weight_support_and_adic_conditions M) (hy : ∀ v ∈ C, ∀ a, S.descent_target_property ((y (onepoint_embedding_zmodp_to_k p v)).step a))
    (ω : OnePoint (ZMod p) → ℝ≥0) (w : OnePoint K → ℝ≥0) (hw : ∀ v ∈ C, w (onepoint_embedding_zmodp_to_k p v) = ω v)
    (s : OnePoint (ZMod p)) :
    limit_of_frobenius_twists p (C.map (onepoint_embedding_zmodp_to_k p)) (fun v => w v • S.sl2f_apply_one_point v ⊞₂ y v) (onepoint_embedding_zmodp_to_k p s) =
      limiting_density C ω • S.sl2f_apply_one_point (onepoint_embedding_zmodp_to_k p (stabilization_map_probabilistic_independence_bounds_3 C ω s)) ⊞₂ limit_of_frobenius_twists p (C.map (onepoint_embedding_zmodp_to_k p)) y (onepoint_embedding_zmodp_to_k p s) :=
  scaled_weighted_decomposition.equiv_point_decomposition p hS C hy hw s

theorem sl2f_structure.tower_sum_decomposition (S : sl2f_structure M) (C : Finset (OnePoint (ZMod p)))
    (y : OnePoint K → weight_support_and_adic_conditions M) (hy : ∀ v ∈ C, ∀ a, S.descent_target_property ((y (onepoint_embedding_zmodp_to_k p v)).step a))
    (ω : OnePoint (ZMod p) → ℝ≥0) (w : OnePoint K → ℝ≥0) (hw : ∀ v ∈ C, w (onepoint_embedding_zmodp_to_k p v) = ω v)
    (s : OnePoint (ZMod p)) :
    limit_of_frobenius_twists p (C.map (onepoint_embedding_zmodp_to_k p)) (fun v => w v • S.sl2f_apply_one_point v ⊞₂ y v) (onepoint_embedding_zmodp_to_k p s) =
      limiting_density C ω • S.sl2f_apply_one_point (onepoint_embedding_zmodp_to_k p (stabilization_map_probabilistic_independence_bounds_3 C ω s)) ⊞₂ limit_of_frobenius_twists p (C.map (onepoint_embedding_zmodp_to_k p)) y (onepoint_embedding_zmodp_to_k p s) := by
  set N : Finset (OnePoint K) := C.map (onepoint_embedding_zmodp_to_k p) with hN
  set D := limiting_density C ω • S.sl2f_apply_one_point (onepoint_embedding_zmodp_to_k p (stabilization_map_probabilistic_independence_bounds_3 C ω s)) with hD
  set X := limit_of_frobenius_twists p N (fun v => w v • S.sl2f_apply_one_point v ⊞₂ y v) (onepoint_embedding_zmodp_to_k p s)
  set H := limit_of_frobenius_twists p N y (onepoint_embedding_zmodp_to_k p s)
  choose O n stab_u_alpha short independent_on_Z hlt using fun k : ℕ => S.bounded_open_cover_existence (Nat.one_div_pos_of_nat (n := k))
  choose S' bdd h_ratio_bound st' using fun k => S.bounded_subspace_construction (stab_u_alpha k) (independent_on_Z k) (hlt k)
  have lim : Tendsto (fun k => finite_strict_complete_distance.is_pow_of_succ (O k)) atTop (𝓝 0) :=
    squeeze_zero (fun k => finite_strict_complete_distance.rank_nonneg_matrix_rank_submodule _) short tendsto_one_div_add_atTop_nhds_zero_nat
  have ev : ∀ {P : matrix_over_unit M → Prop}, (∃ δ > 0, ∀ O, finite_strict_complete_distance.is_pow_of_succ O ≤ δ → P O) → ∀ᶠ k in atTop, P (O k) :=
    fun ⟨δ, hδ, h⟩ => (lim.eventually (Iic_mem_nhds hδ)).mono fun k hk => h _ hk
  have key : ∀ η > 0, dist X (D ⊞₂ H) ≤ (N.card + 4) * η := by
    intro η hη
    obtain ⟨k, h₁, h₂, h₃, h₄, h₅⟩ := (ev (quotient_approximates_distance X (D ⊞₂ H) hη) |>.and <|
      ev (continuous_sum_approximation p N (fun v => w v • S.sl2f_apply_one_point v ⊞₂ y v) (onepoint_embedding_zmodp_to_k p s) hη) |>.and <|
      ev (continuous_sum_approximation p N y (onepoint_embedding_zmodp_to_k p s) hη) |>.and <| ev (quotient_map_approx_addition D H hη) |>.and <|
      N.eventually_all.2 fun v _ => ev (quotient_map_approx_addition (w v • S.sl2f_apply_one_point v) (y v) hη)).exists
    have exact := (S' k).equiv_point_decomposition p (bdd k) C (fun v => step_projection ⊤ (O k) le_top (y v))
      (fun v boolean_component_weight a => st' k _ (hy v boolean_component_weight a)) ω w hw s
    simp only [h_ratio_bound, ← quotient_map_smul, ← hN, ← hD] at exact
    have h₆ := (sum_dist_le_sum_dist p N (fun v => step_projection ⊤ (O k) le_top (w v • S.sl2f_apply_one_point v ⊞₂ y v)) _ (onepoint_embedding_zmodp_to_k p s)).trans
      (Finset.sum_le_card_nsmul N _ _ h₅)
    rw [exact, nsmul_eq_mul] at h₆
    have h₇ := (scaled_weighted_decomposition.add_left_lipschitz (step_projection ⊤ (O k) le_top D) _ _).trans h₃
    rw [dist_comm] at h₂ h₄
    linarith [(dist_triangle4 _ _ _ _).trans (add_le_add (add_le_add h₂ h₆)
      ((dist_triangle _ _ _).trans (add_le_add h₇ h₄)))]
  have h4 : (0 : ℝ) < N.card + 4 := by positivity
  exact eq_of_forall_dist_le fun ε hε => (key _ (div_pos hε h4)).trans_eq (mul_div_cancel₀ ε h4.ne')

end entropy_decomposition_determinant.probabilistic_independence_bounds
