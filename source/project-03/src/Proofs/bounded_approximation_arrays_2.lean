module

public import Proofs.bounded_approximation_arrays_3
public import Proofs.fiber_card_iteration_bound

@[expose] public section

namespace entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence.bounded_approximation_arrays
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

variable {hyp : filter_family_structure → parameter_tuple_circuit_complexity_encoding → ℕ → Prop}

lemma card_eq_triple_product (G₁ G : Type) [Fintype G₁] [Fintype G] : card (structure_compatibility_and_submodule_decomposition G₁ G) = 3 * (card G₁ * card G) := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  simp [option_sum_cardinality]
  ring

private lemma scaling_perm_family_preserves_property {D Q X X' H : Type} [Fintype X] [Fintype X'] [Fintype H] {param_b_n_k_product s : ℕ}
    {π' : D → Equiv.Perm X'} (h : bounded_by_product_decomp param_b_n_k_product s π') (ε : X' × H ≃ X) {pm : Q → H → Equiv.Perm X'} (fl : Q → Equiv.Perm H)
    (pm_intertwining : ∀ q u, pm q u = 1 ∨ ∃ i, pm q u = π' i) : bounded_by_product_decomp (card H * param_b_n_k_product) s fun q => perm_congr_left_right ε (pm q) (fl q) := by
  obtain ⟨Y, _, e, h_distance_bound_3, comm⟩ := h
  refine ⟨H × Y, inferInstance, ((Equiv.prodAssoc ..).trans
    ((Equiv.prodComm ..).trans (e.prodCongr (.refl _)))).trans ε, ?_, fun q => ?_⟩
  · rw [Fintype.card_prod]
    exact Nat.mul_le_mul_left _ h_distance_bound_3
  · have mem : ∀ u, pm q u ∈ bounded_degree_nonvanishing e := fun u => by
      rcases pm_intertwining q u with h | ⟨i, h⟩ <;> rw [h]
      exacts [one_mem _, comm i]
    choose σ v boolean_component_weight using fun u => mem_centralizer_iff_sorting_network_permutation_bounds.1 (mem u)
    exact mem_centralizer_iff_sorting_network_permutation_bounds.2 ⟨fun y => (fl q y.1, σ y.1 y.2), fun y => v y.1 y.2, fun y w => by simp [boolean_component_weight]⟩

private lemma real_inequality_bound_bounded_approximation_arrays {x d h c t lam : ℕ} {g y Ψ ker_cod_restrict Φ w_field_2 : ℝ} (hΨ : 0 ≤ Ψ) (hh : h ≤ 4 * d) (hx : x ≤ w_field_2)
    (hy0 : 0 ≤ y) (hy : y ≤ w_field_2) (hΦ : x * d * Ψ ≤ Φ) (ht : 6 * c ≤ t)
    (injectivity_proof : g * ker_cod_restrict ≤ (16 * lam + 2) * h * Ψ + c * x + c * y) :
    x * (3 * g) * ker_cod_restrict ≤ (192 * lam + 24) * Φ + t * w_field_2 ^ 2 := by
  have hh' : (h : ℝ) ≤ 4 * d := by exact_mod_cast hh
  have ht' : (6 * c : ℝ) ≤ t := by exact_mod_cast ht
  have hX : 0 ≤ w_field_2 := hy0.trans hy
  calc x * (3 * g) * ker_cod_restrict = 3 * x * (g * ker_cod_restrict) := by ring
    _ ≤ 3 * x * ((16 * lam + 2) * h * Ψ + c * x +           c * y) := by gcongr
    _ ≤ 3 * x * ((16 * lam + 2) * (4 * d) * Ψ + c           * w_field_2 + c * w_field_2) := by gcongr
    _ = (192 * lam + 24) * (x * d * Ψ) + 6 * c * (x         * w_field_2) := by ring
    _ ≤ (192 * lam + 24) * Φ + t * (w_field_2 * w_field_2) := by gcongr
    _ = (192 * lam + 24) * Φ + t * w_field_2 ^ 2 := by ring

lemma existence_of_t_and_f_bounded_approximation_arrays_2 (D : Type) {G₁ G : Type} [Fintype D] [Fintype G₁] [Fintype G] [Nonempty G₁] [Nonempty G]
    {k lam β ld : ℕ} (hk : 2 ^ k ≤ 4 * card D) (port : D × Bool ↪ bool_vec k) {f₁ : G₁ → Equiv.Perm (bool_vec k)}
    {fl : G → Equiv.Perm (bool_vec k)} (hh : ∀ 𝓕 p j, hyp 𝓕 p j → group_local_satisfiability 𝓕 p j fl β ld)
    (hR : approximable_set_matroid_filtration_valuation f₁ (card G) β (ld + 1) lam) (c : ℕ) :
    ∃ t f, inductive_step_condition_bounded_approximation_arrays hyp D (structure_compatibility_and_submodule_decomposition G₁ G) 1 (192 * lam + 24) 1 c t f := by
  obtain ⟨c', h⟩ := merge_map D fl port hR c
  obtain ⟨t, hc, hd, h1⟩ : ∃ t, 6 * c' ≤ t ∧ 4 * card D ≤ t ∧ 1 ≤ t :=
    ⟨6 * c' + 4 * card D + 1, by omega, by omega, by omega⟩
  refine ⟨t, Module.finrank (ZMod 2) (bool_vec k), fun 𝒜 nR N K param_b_n_k_product s B w_field_2 Φ ok hy final_assembly_result sd hΦ H => ?_⟩
  obtain ⟨X, _, _, π, Ψ, h_witness_25, sym, state, energy_functional⟩ := H
  obtain ⟨X', _, _, π', ε, v, lift, sym'⟩ := unfold sym (sd.feasibility_size_bound (by omega))
  have hXB : card X ≤ B := by exact_mod_cast h_witness_25.trans sd.nodes
  have count_below_r := sd.count_below_r_bound_bool h1
  have hσ : 𝒜.σ₁ ≤ B := by
    have hz : 0 < 𝒜.z := lt_of_lt_of_le two_pos 𝒜.hz.out
    exact (Nat.le_mul_of_pos_left _ hz).trans (by exact_mod_cast count_below_r.trans sd.nodes)
  have count : c' * (B + card X + 𝒜.σ₁) ≤ t * B :=
    calc c' * (B + card X + 𝒜.σ₁) ≤ c' * (6 * B) := Nat.mul_le_mul_left _ (by omega)
      _ = 6 * c' * B := by ring
      _ ≤ t * B := Nat.mul_le_mul_right _ hc
  obtain ⟨pm, perm_h, ker_cod_restrict, pm_intertwining, state', state_prop⟩ := h 𝒜 X X' π π' ε v nR N K B Ψ lift ok (by omega)
    (hh _ _ _ (hy _ (Nat.le_add_right _ _) (by omega))) state (sd.feasibility_load_bound (by omega)) (energy_functional.trans hΦ)
    sd.count_with_offset (sd.feasibility_gamma_bound (le_trans (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)) count) (by omega))
  have bool_vec_card : card (bool_vec k) = 2 ^ k := by simp
  obtain ⟨Y, _, e, h_distance_bound_3, comm⟩ := scaling_perm_family_preserves_property sym' ε perm_h pm_intertwining
  refine ⟨X, _, ‹_›, _, ker_cod_restrict, by rwa [one_mul], ⟨Y, _, e, h_distance_bound_3.trans (Nat.mul_le_mul_right _ (by omega)), comm⟩,
    state'.mono (by omega) (by gcongr; omega) (Nat.add_le_add_left count _) (Nat.mul_le_mul_right _ (by omega))
      le_rfl, ?_⟩
  rw [card_eq_triple_product]
  push_cast
  exact real_inequality_bound_bounded_approximation_arrays state.nonneg_s (bool_vec_card ▸ hk) h_witness_25 (by positivity) count_below_r energy_functional hc state_prop

end
end entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence.bounded_approximation_arrays
