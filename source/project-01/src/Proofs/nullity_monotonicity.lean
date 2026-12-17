module
public import Proofs.bounded_height_covering
public import Proofs.transcendence_wronskian_heights

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.V.extended_hypotheses_spectral_sl2_analytic_3
open bounded_height_framework_2 entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions

theorem valuation_set_monotone_valuation_set_filtration_properties (p : ℕ) {ι : Type} (dep : ι → ℕ) (K : Type) [CommRing K] (ω : ι → ℝ) {a b : ℝ} (h : a ≤ b) :
    weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω a ≤ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω b := by
  intro f hf
  rw [weight_le_submodule_graded_ideal_witt_constructions_2, MvPolynomial.mem_restrictSupport_iff] at hf ⊢
  exact fun m hm => (show degree_2 p ω m ≤ a from hf hm).trans h

theorem null_monotone_in_parameters_gaussian_theta_transformations {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι κ φ : Type} {n k k' : ℕ} (hk : k ≤ k')
    (r : valuation_ring_structure p κ (computable_with_exp_bound K fun _ : ι => n)) (τ : ι → ℝ) (γ : ℕ → ℝ) (U : ℕ → φ → computable_with_exp_bound K fun _ : ι => n) :
    ∀ j, null p K n k r τ γ U j ≤ null p K n k' r τ γ U j := by
  have hk' : (k : ℝ) ≤ k' := Nat.cast_le.2 hk
  have h0 : evaluation_submodule_bounded_height_framework p K n k r ≤ evaluation_submodule_bounded_height_framework p K n k' r :=
    Submodule.map_mono (inf_le_inf_left _ (valuation_set_monotone_valuation_set_filtration_properties p _ K 1 hk'))
  intro j
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    simp only [null]
    exact sup_le_sup ih (inf_le_inf (inf_le_inf_right _ (valuation_set_monotone_valuation_set_filtration_properties p _ K 1 hk'))
      (iInf_mono fun f => Submodule.mul_le.2 fun a ha b hb =>
        Submodule.mul_mem_mul (sup_le_sup (sup_le_sup le_rfl h0) ih ha) (valuation_set_monotone_valuation_set_filtration_properties p _ K 1 hk' hb)))

theorem property_downward_in_k {d : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ] {n s k k' J₀ Q : ℕ} (hk : 0 < k)
    (degree_le_x : k ≤ k') (h : number_field_smoothness d ι κ n s k' J₀ Q) : number_field_smoothness d ι κ n s k J₀ Q := by
  intro F _ _ hF J z ρ u g τ γ M left_kernel_of_one_minus_eps hD hz hρ hu hM hMk
  have hk' : (k : ℝ) ≤ k' := Nat.cast_le.2 degree_le_x
  have j_squared_eq_neg_one : 0 ≤ J := le_trans (Nat.cast_nonneg _) left_kernel_of_one_minus_eps
  have hinv : 1 / (k' : ℝ) ≤ 1 / k := one_div_le_one_div_of_le (Nat.cast_pos.2 hk) hk'
  obtain ⟨p, hp, σ, h1, h2, h3, h4⟩ := h F hF J z ρ u g τ γ M left_kernel_of_one_minus_eps hD hz
    (fun i => ⟨(hρ i).1.trans degree_le_x, (hρ i).2⟩)
    (fun j hj => ⟨(hu j hj).1.trans degree_le_x, (hu j hj).2.1, (hu j hj).2.2.1,
      le_trans (by linarith) (hu j hj).2.2.2⟩)
    hM (hMk.trans (mul_le_mul_of_nonneg_right hk' j_squared_eq_neg_one))
  exact ⟨p, hp, σ, h1, lt_of_le_of_lt degree_le_x h2, h3, fun G hG => h4 G (null_monotone_in_parameters_gaussian_theta_transformations degree_le_x _ _ _ _ s hG)⟩

theorem uniform_finiteness_from_smoothness_cover_oracle {tower_height combined_degree_bound_bounded_height_framework : ℕ → ℕ} (hM : existence_of_smoothness_bounded_height_framework_3) (hC : cover_property_bounded_height_framework tower_height) (hO : oracle_property combined_degree_bound_bounded_height_framework) :
    uniform_finiteness_condition := by
  intro d ι κ _ _ n s k hn hk
  obtain ⟨m, hm⟩ : ∃ m, m = max k (max (Fintype.card ι) (max (Fintype.card κ) (max d (max n s)))) := ⟨_, rfl⟩
  have final_assembly_result : k ≤ m := by omega
  have card_le_m : Fintype.card ι ≤ m := by omega
  have h_card_le_m_2 : Fintype.card κ ≤ m := by omega
  have hdm : d ≤ m := by omega
  have hnm : n ≤ m := by omega
  have eval_homogeneous_scaling_integral_nullstellensatz : s ≤ m := by omega
  have hsq : m * m ≤ combined_degree_bound_bounded_height_framework m := by rw [← sq]; exact hO.1 m
  have h_degree_bound_15 : m ≤ combined_degree_bound_bounded_height_framework m := le_trans (Nat.le_mul_of_pos_left m (by omega)) hsq
  obtain ⟨𝒯, hT, h⟩ := hC (ι × Fin d) (κ × Fin d) Unit n s (combined_degree_bound_bounded_height_framework m)
    (by rw [Fintype.card_prod, Fintype.card_fin]; exact (Nat.mul_le_mul card_le_m hdm).trans hsq)
    (by rw [Fintype.card_prod, Fintype.card_fin]; exact (Nat.mul_le_mul h_card_le_m_2 hdm).trans hsq)
    (by rw [Fintype.card_unit]; omega) hn (hnm.trans h_degree_bound_15) (eval_homogeneous_scaling_integral_nullstellensatz.trans h_degree_bound_15)
  obtain ⟨J₀, Q, hH⟩ := uniform_J0Q_exists hM 𝒯 fun T hT' => (hT T hT').1
  exact ⟨_, _, property_downward_in_k hk final_assembly_result (hO.2 d ι κ n s m _ _ card_le_m h_card_le_m_2 hdm hn hnm eval_homogeneous_scaling_integral_nullstellensatz (h J₀ Q hH))⟩

end bounded_height_framework_2.V.extended_hypotheses_spectral_sl2_analytic_3
