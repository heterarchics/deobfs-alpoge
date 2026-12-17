module

public import Proofs.decomposition_size_bound
public import Proofs.weighted_cut_and_ceil_exp
public import Proofs.spanning_set_balancing_bound
public import Proofs.four_point_embedding
import Proofs.multidim_polynomial_transcendence

@[expose] public section

open Finset Filter Topology

namespace entropy_decomposition_determinant

namespace approximation_lower_bounds
open circuit_complexity_encoding weierstrass_curve_lattice_embedding

private theorem entropy_bound_two_by_grid {P : Type} (F : valuation_class_entropy_decomposition_determinant_2 P) {κ : ℕ} {Q : Type} [Fintype Q] [DecidableEq Q] [Nonempty Q]
    (y : weighted_family κ → P) {l : ℝ} (hy : ∀ i j, F.d (y (i, true, j)) (y (i, false, j)) = l) :
    2 * κ * (l * Real.log (Fintype.card Q)) ≤ F.val (mk_valuation_data_entropy_decomposition_determinant (random_matrix_product_filter κ Q) y) := by
  have h : integer_representable (edge_indicator (E := Fin 2 × Fin κ) (fun w b => ((w.1, !b, w.2) : weighted_family κ)) fun _ => Q) (random_matrix_product_filter κ Q) :=
    integer_representable.sub' (fun e z => z (e.1, e.2.2)) fun z => by simp [edge_indicator, random_matrix_product_filter]
  refine le_trans (le_of_eq ?_) (F.project_2 h.project_2 y)
  simp [F.edge_indicator, hy]

theorem no_small_accuracy_implies_no_flat_object (h : ¬ no_small_accuracy_approximation_entropy_decomposition_determinant) : ¬ exists_flat_satisfying specific_growth_class_instance := by
  rintro ⟨F, hF⟩
  obtain ⟨κ, hκ⟩ : ∃ κ : ℕ, κ = 100 := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β : ℕ, β = 12000 := ⟨_, rfl⟩
  have hκ' : (κ : ℝ) = 100 := by exact_mod_cast hκ
  have hβ' : (β : ℝ) = 12000 := by exact_mod_cast hβ
  obtain ⟨Λ, _, _, pos, hm, hpos, hlen, hdiam, co_intertwining⟩ := metric_embedding_with_routing_bound κ
  have hnt : Nontrivial Λ := by
    refine ⟨hm (0, true, ⟨0, by omega⟩), hm (0, false, ⟨0, by omega⟩), fun e => ?_⟩
    have := hlen 0 ⟨0, by omega⟩
    rw [e, dist_self, hκ'] at this
    norm_num at this
  let G := F.tovaluation_class_entropy_decomposition_determinant_2.reindex_T pos
  have hG : ∀ p q, G.d p q = dist (pos p) (pos q) := fun p q => by rw [valuation_class_entropy_decomposition_determinant_2.map_d_valuation, F.dist_eq_2]
  set c : ℝ := 4 * κ + 8 + G.g (id : Λ → Λ) * Real.log #(univ : Finset Λ).offDiag with hc
  obtain ⟨u, ⟨L, J, j_squared_eq_neg_one, left_kernel_of_one_minus_eps, h_rho_short, hL⟩, hu, huc⟩ := ((existence_bounded_coupling h (δ := 1 / 100) (by norm_num) 1100).and
    ((eventually_ge_atTop 300).and (eventually_ge_atTop ⌈10 * c⌉₊))).exists
  replace huc : 10 * c ≤ u := Nat.ceil_le.1 huc
  have hu' : (300 : ℝ) ≤ u := by exact_mod_cast hu
  obtain ⟨H, one_le_h, hH⟩ := bounded_decomposition_existence j_squared_eq_neg_one L h_rho_short
  have q_times_H1_times_exp_le_H1_pi := Real.log_two_gt_d9
  have order_preserved := Real.log_two_lt_d9
  have hle := embedding_distortion_bounds.main_transcendence_result_embedding_distortion_bounds (β := β) hpos (by omega) co_intertwining hu j_squared_eq_neg_one left_kernel_of_one_minus_eps one_le_h hH hL (by rw [hκ', hβ']; linarith)
  obtain ⟨p, q, hpq⟩ := exists_pair_ne Λ
  have complex_sign_to_zmod2 := valuation_class_entropy_decomposition_determinant_2.valuation_data_structure_bounded_ackermann_dependence_framework.le' (F := G) (valuation_class_entropy_decomposition_determinant_2.valuation_data_structure_bounded_ackermann_dependence_framework.reindex_T hF pos) (weighted_cut_integral_averaging.power_2 β)
    (tensor_power_nonzero_in_good_family (weighted_cut_nonzero ⟨(p, q), by simp [hpq]⟩) β) hle id
  have hS := entropy_bound_two_by_grid G (Q := Fin (2 ^ u)) hm fun i j => (hG _ _).trans (hlen i j)
  have hT := G.flow_upper_bound_via_weighted_cut (E := (univ : Finset Λ).offDiag) (len := fun e => dist (pos e.1) (pos e.2)) u.cast_nonneg
    (L := 4 * κ + 8) (by positivity)
    fun e he => ⟨dist_pos.2 (hpos.ne (mem_offDiag.1 he).2.2), hdiam _ _, (hG _ _).le⟩
  rw [G.push', G.pow, Function.id_comp] at complex_sign_to_zmod2
  rw [add_assoc, ← hc] at hT
  have hcard : Real.log (Fintype.card (Fin (2 ^ u))) = u * Real.log 2 := by simp
  rw [hcard, hκ'] at hS
  rw [hβ'] at complex_sign_to_zmod2
  nlinarith

theorem no_small_accuracy_implies_no_four_point (h : ¬ no_small_accuracy_approximation_entropy_decomposition_determinant) : ¬ has_four_point_property specific_growth_class_instance := fun h' => no_small_accuracy_implies_no_flat_object h h'.half_module

theorem no_small_accuracy_implies_dyadic_decomposition_conjecture (h : ¬ no_small_accuracy_approximation_entropy_decomposition_determinant) : dyadic_decomposition_complexity_conjecture := non_covering_implies_dyadic_decomposition_conjecture (no_small_accuracy_implies_no_four_point h)

theorem no_small_accuracy_implies_spanning_set_decomposition_conjecture (h : ¬ no_small_accuracy_approximation_entropy_decomposition_determinant) : spanning_set_decomposition_conjecture := negation_implies_target (no_small_accuracy_implies_no_four_point h)

end approximation_lower_bounds

end entropy_decomposition_determinant
