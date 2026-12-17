module

public import Proofs.coupling_measure_metric_space
import Proofs.integral_convergence_telescoping
import Proofs.join_energy_complete_space
import Proofs.shifted_join_energy

@[expose] public section

open Filter Topology MeasureTheory Set
noncomputable section
namespace entropy_decomposition_determinant.iterative_join_energy
open shift_admissible_point shifted_valued_lattice valued_lattice
variable {L : Type*} [Lattice L] [shifted_valued_lattice L]

private theorem tendsto_rel_implies_tendsto_v {S : Set L} (ne : S.Nonempty) {M : L} (hM : IsLUB S M) {J : ℕ → L}
    (le : ∀ n, J n ≤ M) (h : ∀ x ∈ S, Tendsto (fun n => rel x (J n)) atTop (𝓝 0)) :
    Tendsto (fun n => join_meet_val_diff (J n) M) atTop (𝓝 0) := by
  have h_sup_closure_tendsto : supClosure S ⊆ {x | Tendsto (fun n => rel x (J n)) atTop (𝓝 0)} := supClosure_min h fun x hx y hy =>
    squeeze_zero (fun _ => rel_nonneg_modular_lattice_metric_2 ..) (fun _ => rel_join_left_subadditive_modular_lattice_metric_2 ..) (by simpa using Tendsto.add hx hy)
  have lub := isLUB_supClosure.2 hM
  obtain ⟨M', lub_exists, val'⟩ := exists_lub_of_set supClosed_supClosure.directedOn (ne.mono subset_supClosure)
    ⟨val M, by rintro _ ⟨x, hx, rfl⟩; exact val_monotone_modular_lattice_metric_2 (lub.1 hx)⟩
  obtain rfl := lub.unique lub_exists
  refine tendsto_order.2 ⟨fun ε hε => Eventually.of_forall fun n => hε.trans_le (symmetric_rel_nonneg ..), fun ε hε => ?_⟩
  obtain ⟨_, ⟨x, hx, rfl⟩, of_target, -⟩ := val'.exists_between (sub_lt_self _ (half_pos hε))
  filter_upwards [(h_sup_closure_tendsto hx).eventually_lt_const (half_pos hε)] with n hn
  rw [dist_eq_rank_sub (le n)]
  linarith [val_diff_eq_rel_diff x (J n), rel_nonneg_modular_lattice_metric_2 (J n) x]

variable (F G : shift_admissible_point L) {τ : ℝ} (hτ : τ ∈ Icc (0:ℝ) 1)
include hτ

private theorem integral_exists_in_L : ∃ M : shift_admissible_point L, IsLUB (range fun s => (term F G τ s).pt) M.pt := by
  have upper : (F.sup_2 G).pt ∈ upperBounds (range fun s => (term F G τ s).pt) := by
    rintro _ ⟨s, rfl⟩
    rcases le_total s 0 with h | h
    · have := F.shift_point_monotone (mul_nonpos_of_nonneg_of_nonpos hτ.1 h)
      simp only [shift_zero_is_id] at this
      exact (inf_le_left.trans this).trans le_sup_left
    · have := G.shift_point_monotone (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sub_nonneg.2 hτ.2)) h)
      simp only [shift_zero_is_id] at this
      exact (inf_le_right.trans this).trans le_sup_right
  have upper' := upper
  rw [← upperBounds_supClosure] at upper'
  obtain ⟨m, lub, -⟩ := exists_lub_of_set (s := supClosure (range fun s => (term F G τ s).pt))
    supClosed_supClosure.directedOn ((range_nonempty _).mono subset_supClosure)
    ⟨val (F.sup_2 G).pt, by rintro _ ⟨x, hx, rfl⟩; exact val_monotone_modular_lattice_metric_2 (upper' hx)⟩
  rw [isLUB_supClosure] at lub
  have fin := rel_base_shift_integrable_coupling_measure_entropy (lub.1 (mem_range_self 0)) (lub.2 upper)
  refine ⟨⟨m, fun r hr => lub.2 ?_, fin.1, fin.2⟩, lub⟩
  rintro _ ⟨s, rfl⟩
  exact ((term F G τ s).chain r hr).trans ((shifted_valued_lattice.shift r).monotone (lub.1 (mem_range_self s)))

private theorem dist_squared_bound_at_lub {M : shift_admissible_point L} (hM : IsLUB (range fun s => (term F G τ s).pt) M.pt) (H : shift_admissible_point L) :
    dist H M ^ 2 ≤ (1 - τ) * dist H F ^ 2 + τ * dist H G ^ 2 - τ * (1 - τ) * dist F G ^ 2 := by
  have sigma_tendsto_at_top : Tendsto (fun n : ℕ => (n:ℝ) + 1) atTop atTop := tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have small : Tendsto (fun n : ℕ => 1 / ((n:ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose a δ k pos digit_weight start stop sum using fun n : ℕ =>
    exists_T_with_integral_bound (continuous_squared_distance_to_H F G H τ) (energy_functional_continuous F G H τ)
      (neg_lt_self (n.cast_add_one_pos (α := ℝ))) hτ (Nat.one_div_pos_of_nat (n := n))
  have lim : Tendsto (fun n => join_meet_val_diff (iterative_join F G τ (a n) (δ n) (k n)).pt M.pt) atTop (𝓝 0) := by
    refine tendsto_rel_implies_tendsto_v (range_nonempty _) hM (fun n => step_function_exp_bound F G fun j _ => hM.1 (mem_range_self _)) ?_
    rintro _ ⟨t, rfl⟩
    refine squeeze_zero' (Eventually.of_forall fun _ => rel_nonneg_modular_lattice_metric_2 ..) ?_
      (by simpa only [zero_mul] using small.mul_const (rank L))
    filter_upwards [sigma_tendsto_at_top.eventually_ge_atTop (|t| + 1), small.eventually_le_const one_pos] with n tail_span one
    obtain ⟨j, hj, of_target⟩ := grid_point_approximation (a := a n) (t := t) (k := k n) (pos n)
      (by linarith [start n, neg_abs_le t]) (by linarith [stop n, le_abs_self t])
    refine (rel_antimono_right _ (iterative_point_le_sup F G τ _ _ hj)).trans ((lipschitz_bound_term F G hτ ..).trans ?_)
    exact mul_le_mul_of_nonneg_right (of_target.trans (digit_weight n)) tau_r_product_nonneg
  have bound := ((bound_tendsto_continuity F G H τ).comp sigma_tendsto_at_top).add small
  refine le_of_forall_pos_le_add fun ε hε => distance_squared_bound_from_limit lim H ?_
  filter_upwards [bound.eventually_le_const (add_lt_add_right hε _)] with n hn
  exact (iterative_squared_distance_telescoping_bound F G H hτ _ (pos n).le _).trans ((sum n).trans hn)

theorem main_existence_and_distance_bound : ∃ M : shift_admissible_point L,
    IsLUB (range fun s => shifted_valued_lattice.shift (τ * s) F.pt ⊓ shifted_valued_lattice.shift (-(1 - τ) * s) G.pt) M.pt ∧
    ∀ H, dist H M ^ 2 ≤ (1 - τ) * dist H F ^ 2 + τ * dist H G ^ 2 - τ * (1 - τ) * dist F G ^ 2 :=
  (integral_exists_in_L F G hτ).imp fun _ hM => ⟨hM, dist_squared_bound_at_lub F G hτ hM⟩

end entropy_decomposition_determinant.iterative_join_energy
