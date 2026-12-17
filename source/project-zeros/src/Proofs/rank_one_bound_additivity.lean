module

public import Proofs.energy_set_equivalence
public import Proofs.euclidean_limit_convergence
import Proofs.dyadic_entropy_convergence
import Proofs.tendsto_height_transfer

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber
open character_equivalence_chain

variable {F : Flat} {r : tagged_rmk (path_x Nat_index_type) (path_x Nat_index_type)} (h : flat_limit_convergence_indexed_norm_entropy_fiber_3 F r)
include h

theorem flat_limit_convergence_indexed_norm_entropy_fiber_3.Z_F_property (I : Finset Nat_index_type) (x : Bool → path_x Nat_index_type) (hx : ∀ j, (x j).filtration_data_field_galois_approximation)
    (hc : path_x.comparable_admissible_path_inner_product I (x false) (x true)) :
    gaussian_embedding_chernoff r (fun j => supported_smul (x j)) (fun j => supported_smul (x j))
      fun j j' => path_x.pairing_formula_via_coefficients I (x j) (x j') := by
  have hP : ∀ j, is_valid_indexed_element I (x j) := fun j => ⟨hx j, by cases j; exacts [hc.1, hc.2.1]⟩
  obtain ⟨c, poly_family, ξ₁, h₀, h₁⟩ := equal_pairing_implies_shared_chain_structure (hP false) (hP true) hc
  let ξ : Bool → Fin c.q → ℝ := fun j => bif j then ξ₁ else poly_family
  have hL : ∀ j, c.chain_threshold_structure (x j) (ξ j) := fun j => by cases j; exacts [h₀, h₁]
  obtain ⟨n, hR, hn⟩ := existence_naturals_with_log_growth c
  refine flat_height_realization F n c.e c.chain_edge_lengths_positive hn ξ (fun j => (hL j).nonneg)
    (fun j j' => ((hL j).pairing_formula_via_coefficients (hL j') (hP j) (hP j')).symm) fun b a m => ?_
  refine (h I _ _ m (fun _ => (hP _).supported_smul _) fun _ => (hP _).supported_smul _).congr' ?_
  filter_upwards [Nat.hyperfilter_le_atTop (eventually_ge_atTop #I)] with j hj
  obtain ⟨R⟩ := hR j hj
  have hS : ∀ (p : Bool × ℝ≥0 × ℝ) s, equivalent_characters ((canonical_energy_state I j (supported_smul (x p.1) p.2.1)).up s)
      (((multi_index_state_construction (n j) j ((p.2.1 : ℝ) • ξ p.1)).up s).preimage_2 R.e) :=
    fun p => (R.T_r_injective ((hL p.1).supported_smul p.2.1.2) ((hP p.1).supported_smul _).1.1).up
  exact (matrix_ex_invariant F one_pos (fun k => hS (b k) _) (fun i => hS (a i) _) m).trans
    (matrix_form_equiv_invariance F R.e 1 1 _ _ m)

theorem flat_limit_convergence_indexed_norm_entropy_fiber_3.add (I I' : Finset Nat_index_type) (x x' : path_x Nat_index_type) (hx : is_valid_indexed_element I x) (hx' : is_valid_indexed_element I' x')
    (hd : Disjoint I I') :
    gaussian_embedding_chernoff r (fun j => supported_smul (![x, x', x.add x'] j)) (fun j => supported_smul (![x, x', x.add x'] j))
      !![path_x.pairing_formula_via_coefficients I x x, 0, path_x.pairing_formula_via_coefficients I x x;
        0, path_x.pairing_formula_via_coefficients I' x' x', path_x.pairing_formula_via_coefficients I' x' x';
        path_x.pairing_formula_via_coefficients I x x, path_x.pairing_formula_via_coefficients I' x' x',
        path_x.pairing_formula_via_coefficients I x x + path_x.pairing_formula_via_coefficients I' x' x'] := by
  obtain ⟨c, ξ, -, hξ, -⟩ := equal_pairing_implies_shared_chain_structure hx hx hx.supported_self_pairing
  obtain ⟨c', index_map_x, -, neg_varpi_le_xi, -⟩ := equal_pairing_implies_shared_chain_structure hx' hx' hx'.supported_self_pairing
  obtain ⟨n, hR, hn⟩ := existence_naturals_with_log_growth c
  obtain ⟨n', hR', hn'⟩ := existence_naturals_with_log_growth c'
  let α : Fin 3 → ℝ := ![1, 0, 1]
  let α' : Fin 3 → ℝ := ![0, 1, 1]
  have hα : ∀ t, 0 ≤ α t ∧ 0 ≤ α' t := by intro t; fin_cases t <;> simp [α, α']
  have hz : ∀ z, supported_smul z 0 = path_x.zero_2 := fun _ => ite_eq_left le_rfl
  have ball_bounded_prop : ∀ t y, supported_smul (![x, x', x.add x'] t) y =
      (supported_smul x (y * α t)).add (supported_smul x' (y * α' t)) := by
    intro t y; fin_cases t <;> simp [α, α', hz, add_zero_eq, smul_add_distributes]
  refine flat_height_realization F (fun j => fin_sum_concat (n j) (n' j)) (fin_sum_concat c.e c'.e) (fun i => ?_)
    (fun i => ?_) (fun t => fin_sum_concat (α t • ξ) (α' t • index_map_x)) (fun t i => ?_) (fun t t' => ?_)
    fun b a m => ?_
  any_goals obtain ⟨p | p, rfl⟩ := finSumFinEquiv.surjective i <;>
    simp only [fin_sum_concat_commutes, Sum.elim_inl, Sum.elim_inr, Pi.smul_apply, smul_eq_mul]
  · exact c.chain_edge_lengths_positive p
  · exact c'.chain_edge_lengths_positive p
  · exact hn p
  · exact hn' p
  · exact mul_nonneg (hα t).1 (hξ.nonneg p)
  · exact mul_nonneg (hα t).2 (neg_varpi_le_xi.nonneg p)
  · rw [sum_split_fin_sum_fin_equiv, hξ.pairing_formula_via_coefficients hξ hx hx, neg_varpi_le_xi.pairing_formula_via_coefficients neg_varpi_le_xi hx' hx']
    simp only [fin_sum_concat_commutes, Sum.elim_inl, Sum.elim_inr, Pi.smul_apply, smul_eq_mul]
    fin_cases t <;> fin_cases t' <;> simp [α, α']
  simp only [ball_bounded_prop]
  refine tendsto_ratio_transfer (h (I ∪ I') _ _ m (fun _ => (hx.supported_smul _).add (hx'.supported_smul _))
    fun _ => (hx.supported_smul _).add (hx'.supported_smul _)) fun η hη => ?_
  filter_upwards [Nat.hyperfilter_le_atTop (eventually_matrix_bound F hd
    (fun k => ⟨(supported_smul x ((b k).2.1 * α (b k).1), supported_smul x' ((b k).2.1 * α' (b k).1)), (b k).2.2⟩)
    (fun i => ⟨(supported_smul x ((a i).2.1 * α (a i).1), supported_smul x' ((a i).2.1 * α' (a i).1)), (a i).2.2⟩) m
    (fun _ => ⟨hx.supported_smul _, hx'.supported_smul _⟩) (fun _ => ⟨hx.supported_smul _, hx'.supported_smul _⟩) hη),
    Nat.hyperfilter_le_atTop (eventually_ge_atTop (#I + #I'))] with j hj hj'
  obtain ⟨R⟩ := hR j (by omega)
  obtain ⟨R'⟩ := hR' j (by omega)
  have hS : ∀ (p : Fin 3 × ℝ≥0 × ℝ) s, ∃ e, equivalent_characters (((canonical_energy_state I j (supported_smul x (p.2.1 * α p.1))).mul
      (canonical_energy_state I' j (supported_smul x' (p.2.1 * α' p.1)))).up s) e ∧ equivalent_characters e (((multi_index_state_construction (fin_sum_concat (n j) (n' j)) j
      ((p.2.1 : ℝ) • fin_sum_concat (α p.1 • ξ) (α' p.1 • index_map_x))).up s).preimage_2
      ((R.e.prodCongr R'.e).trans (piSigma_equiv_prod (n j) (n' j)))) := fun p s => by
    rw [smul_sum_fin_equiv, smul_smul, smul_smul]
    obtain ⟨e, h₁, h₂⟩ := R.exists_mul_eqv_combined_reindex R' (hξ.supported_smul (mul_nonneg p.2.1.2 (hα p.1).1))
      (neg_varpi_le_xi.supported_smul (mul_nonneg p.2.1.2 (hα p.1).2)) (hx.supported_smul _).1.1 (hx'.supported_smul _).1.1
    exact ⟨e.up s, h₁.up s, h₂.up s⟩
  choose E hE h_k_exists_2 using hS
  have hQ := (matrix_ex_invariant F one_pos (fun k => hE (b k) (-(b k).2.2))
    (fun i => hE (a i) (a i).2.2) m).trans
    ((matrix_ex_invariant F one_pos (fun k => h_k_exists_2 (b k) _) (fun i => h_k_exists_2 (a i) _) m).trans
      (matrix_form_equiv_invariance F _ 1 1 _ _ m))
  exact ⟨hj.1.trans_eq (congrArg (η * ·) hQ), hQ.symm.trans_le hj.2⟩

end entropy_decomposition_determinant.indexed_norm_entropy_fiber
