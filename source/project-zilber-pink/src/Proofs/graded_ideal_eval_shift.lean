module
public import Proofs.derivative_constraint_submodule
public import Proofs.frobenius_weighted_degree
import Proofs.witt_valuation_decomposition

@[expose] public section

noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions
open MvPolynomial

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (m : ℕ)

def pair_shift : main_hypotheses_bundle_automorphic_transfer_framework_2 K (const_fin_fun 2 (m + 1)) →ₐ[K] main_hypotheses_bundle_automorphic_transfer_framework_2 K (special_index_seq (m + 1)) :=
  ev K _ ![teichm_ller_lift p (special_index_seq (m + 1)) K 0, teichm_ller_lift p (special_index_seq (m + 1)) K 1]

def submodule_inf_intersection (v : Fin 3) (e : ℕ) (θ : ℝ) : Submodule K (main_hypotheses_bundle_automorphic_transfer_framework_2 K (special_index_seq (m + 1))) :=
  ⨅ z : Fin 3 → ℤ, comap_submodule_graded_ideal_witt_constructions _ K (int_to_witt_vector p K (sig v e z)) (coefficients_small_mod_p one_2) θ

def submodule_inf_two_index (v : Fin 3) (θ : ℝ) : Submodule K (main_hypotheses_bundle_automorphic_transfer_framework_2 K (special_index_seq (m + 1))) :=
  ⨅ z : Fin 2 → ℤ, comap_submodule_graded_ideal_witt_constructions _ K (int_to_witt_vector p K (element_construction_module_map_teichmuller v z)) (coefficients_small_mod_p Finset.univ) θ

variable {p K m}

omit [Fact p.Prime] in
private theorem ring_hom_unique_if_close : pair_shift p K m = ev K _ fun k => teichm_ller_lift p (special_index_seq (m + 1)) K (witt_filtration_valuation_bound.ad_orthogonality k) := by
  unfold pair_shift
  congr 1
  funext k
  fin_cases k <;> rfl

theorem maps_into_target_set {ω : Fin 7 → ℝ} {γ : ℝ} {P : main_hypotheses_bundle_automorphic_transfer_framework_2 K (const_fin_fun 2 (m + 1))} (h : P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K ![ω 0, ω 1] γ) :
    pair_shift p K m P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K ω γ := by
  have hω : (fun k => ω (witt_filtration_valuation_bound.ad_orthogonality k)) = ![ω 0, ω 1] := by
    funext k
    fin_cases k <;> rfl
  rw [ring_hom_unique_if_close, witt_filtration_valuation_bound.ev_rename_commute (witt_filtration_valuation_bound.witt_poly_two_eq_eval (m + 1))]
  exact witt_filtration_valuation_bound.rename_preserves_weighted_degree _ (hω ▸ h)

theorem eval_product_intersection_bound [CharP K p] {v : Fin 3} {e : ℕ} (he : 1 ≤ e) {g₀ g θ δ ρ N : ℝ} {P : main_hypotheses_bundle_automorphic_transfer_framework_2 K (const_fin_fun 2 (m + 1))}
    {R : main_hypotheses_bundle_automorphic_transfer_framework_2 K (special_index_seq (m + 1))} (hP : P ∈ derivative_constraint_submodule p K m v e g₀) (hδ : P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 δ) (hR : R ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 ρ)
    (hθ : 0 ≤ θ) (hg : g + θ + (e + m + 1) * θ + 1 ≤ g₀) (hN : (e + 1) * δ + ρ < N) :
    pair_shift p K m P * R ∈ (submodule_inf_intersection p K m v e θ ⊓ forall_D_t_T_o_m_x_R p _ K N) ⊔ (weight_gt_submodule p _ K (coefficients_small_mod_p {6}) g ⊓ forall_D_t_T_o_m_x_R p _ K N) := by
  open witt_filtration_valuation_bound in
  rw [ring_hom_unique_if_close, polynomial_evaluation_decomposition_witt_filtration_valuation_bound v e P, Finset.sum_mul]
  refine Submodule.sum_mem _ fun I _ => ?_
  have product_in_graded_ideal : alg_hom_rename K m v (ev K _ (option_elim_fun p K m v e) (D p K I P)) *
      ev K _ (inv_sq p K m v e) (monomial I 1) * R ∈ forall_D_t_T_o_m_x_R p _ K N := le_degree_increases (mem_set_mul_add_grade (derivative_term_in_ball v e hδ I) hR) hN
  by_cases hI : θ < degree_2 p 1 I
  ·
    refine Submodule.mem_sup_left ⟨Submodule.mem_iInf _ |>.2 fun z => ?_, product_in_graded_ideal⟩
    rw [mul_comm (alg_hom_rename K m v _), mul_assoc]
    exact weighted_ideal_mul_right (weight_nonneg_graded_ideal_witt_constructions one_2) (monomial_eval_in_ball v e z hI) _
  ·
    set s := g₀ - (e + m + 1) * degree_2 p 1 I
    have hs : g + θ + 1 ≤ s := by
      have : ((e : ℝ) + m + 1) * degree_2 p 1 I ≤ (e + m + 1) * θ :=
        mul_le_mul_of_nonneg_left (not_lt.1 hI) (by positivity)
      linarith
    have hk : g + θ < (⌊s⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one s]
    obtain ⟨B, hB⟩ := divisibility_of v ((membership_derivative_characterization.1 hP) I)
    rw [hB, mul_assoc, mul_assoc] at product_in_graded_ideal ⊢
    exact split v e hk product_in_graded_ideal

end entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions
