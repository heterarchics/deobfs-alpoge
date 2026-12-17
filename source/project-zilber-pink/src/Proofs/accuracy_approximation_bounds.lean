module

public import Proofs.decomposable_function_bounds
public import Proofs.weighted_cut_function
public import Proofs.complexity_lower_bound
public import Proofs.ptolemaic_flat_embedding
import Proofs.decomposition_distortion

@[expose] public section

open Finset Filter Topology

namespace entropy_decomposition_determinant

namespace approximation_lower_bounds
open circuit_complexity_encoding weierstrass_curve_lattice_embedding

private theorem two_type_metric_lower_bound {P : Type} (F : valuation_class_entropy_decomposition_determinant_3 P) {κ : ℕ} {Q : Type} [Fintype Q] [DecidableEq Q]
    [Nonempty Q] (y : weighted_family κ → P) {l : ℝ} (hy : ∀ i j, F.d (y (i, true, j)) (y (i, false, j)) = l) :
    2 * κ * (l * Real.log (Fintype.card Q)) ≤ F.val (approx_of_leq_R (tensor_balance_indicator_extended κ Q) y) := by
  have h := F.lift_zmod_equidistribution_approximation (integer_factorizable.sub'
    (S := edge_indicator (fun (e : Fin 2 × Fin κ) (b : Bool) => ((e.1, !b, e.2) : weighted_family κ)) fun _ => Q)
    (T := tensor_balance_indicator_extended κ Q) (fun v z => z (v.1, v.2.2))
    fun x => by simp [edge_indicator, tensor_balance_indicator_extended, Prod.forall]).lift_zmod_equidistribution_approximation y
  rw [F.edge_indicator] at h
  simpa [hy, Fintype.card_prod, mul_assoc] using h

theorem no_small_accuracy_implies_no_flat_on_open_set (h : ¬ no_small_accuracy_approximation_entropy_decomposition_determinant) : ¬ exists_flat_satisfying specific_growth_class_instance := by
  rintro ⟨F, hF⟩
  obtain ⟨κ, hκ⟩ : ∃ κ : ℕ, κ = 100 := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β : ℕ, β = 12000 := ⟨_, rfl⟩
  obtain ⟨Λ, _, _, pos, hm, hinj, hlen, hdiam, co_intertwining⟩ := embedding_with_bounded_distortion κ
  have kernel_nonzero : hm (0, true, ⟨0, by omega⟩) ≠ hm (0, false, ⟨0, by omega⟩) := fun he => by
    simpa [he, hκ] using hlen 0 ⟨0, by omega⟩
  haveI : Nontrivial Λ := ⟨⟨_, _, kernel_nonzero⟩⟩
  set G := F.tovaluation_class_entropy_decomposition_determinant_3.preimage_2 pos
  have hd : ∀ p q, G.d p q = dist (pos p) (pos q) := fun p q => by simp [G, F.dist_eq_3]
  set c := 4 * (κ : ℝ) + 8 + G.g (id : Λ → Λ) * Real.log #(univ : Finset Λ).offDiag
  obtain ⟨u, ⟨L, J, j_squared_eq_neg_one, left_kernel_of_one_minus_eps, hS, hL⟩, hu, hcu⟩ :=
    ((subset_sum_approximation h (δ := 1 / 100) (by norm_num) 1100).and
      ((eventually_ge_atTop 300).and (eventually_ge_atTop ⌈10 * c⌉₊))).exists
  obtain ⟨H, one_le_h, hH⟩ := existence_of_decomposition_bound j_squared_eq_neg_one L hS
  have hT := embedding_distortion_bounds.final_decomposition_consequence (β := β) hinj (by omega) co_intertwining hu j_squared_eq_neg_one left_kernel_of_one_minus_eps one_le_h hH hL (by
    rw [hκ, hβ]; have := Real.log_two_lt_d9; push_cast; nlinarith)
  have hE : (univ : Finset Λ).offDiag.Nonempty := ⟨(_, _), by simpa using kernel_nonzero⟩
  have key := valuation_class_entropy_decomposition_determinant_3.cell_lifting_data.le' (hF.preimage_2 pos) (weighted_cut_integral_averaging.nat_poly_bound_growth_bound_predicates β) (tensor_power_nonzero (weight_function_nonzero_entropy_decomposition_determinant hE) β)
    hT id
  rw [valuation_class_entropy_decomposition_determinant_3.push', valuation_class_entropy_decomposition_determinant_3.pow] at key
  have lo := two_type_metric_lower_bound G (Q := Fin (2 ^ u)) hm (l := κ) fun i j => by rw [hd, hlen]
  have hi := G.val_upper_bound_log (E := (univ : Finset Λ).offDiag) (len := fun e => dist (pos e.1) (pos e.2))
    (ρ := u) u.cast_nonneg (L := 4 * κ + 8) (by positivity) fun e he =>
      ⟨dist_pos.2 (hinj.ne (mem_offDiag.1 he).2.2), hdiam _ _, (hd _ _).le⟩
  have hc : 10 * c ≤ u := (Nat.le_ceil _).trans (by exact_mod_cast hcu)
  have hu' : (300 : ℝ) ≤ u := by exact_mod_cast hu
  simp only [Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow,
    Function.id_comp] at lo key
  have := Real.log_two_gt_d9
  have h_step_result_2 : (κ : ℝ) = 100 := by exact_mod_cast hκ
  rw [h_step_result_2] at lo hi
  rw [show (β : ℝ) = 12000 by exact_mod_cast hβ] at key
  nlinarith

theorem no_accuracy_approx_implies_not_ptolemaic (h : ¬ no_small_accuracy_approximation_entropy_decomposition_determinant) : ¬ is_ptolemaic_quadruple specific_growth_class_instance := fun hn => no_small_accuracy_implies_no_flat_on_open_set h hn.lift_additivity_formula

theorem no_small_accuracy_implies_dyadic_decomposition_conjecture (h : ¬ no_small_accuracy_approximation_entropy_decomposition_determinant) : dyadic_decomposition_complexity_conjecture := negation_implies_main_result_approximation_lower_bounds_3 (no_accuracy_approx_implies_not_ptolemaic h)

theorem no_small_accuracy_implies_spanning_set_decomposition_conjecture (h : ¬ no_small_accuracy_approximation_entropy_decomposition_determinant) : spanning_set_decomposition_conjecture := negation_implies_main_result_approximation_lower_bounds_2 (no_accuracy_approx_implies_not_ptolemaic h)

end approximation_lower_bounds

end entropy_decomposition_determinant
