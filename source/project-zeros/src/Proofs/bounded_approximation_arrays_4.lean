module

public import Proofs.bounded_approximation_arrays_6
public import Proofs.lifting_extension_cardinality

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding.bounded_approximation_arrays
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

variable {hyp : filter_family_structure → parameter_tuple_circuit_complexity_encoding → ℕ → Prop}

lemma card_triple_set (G₁ G : Type) [Fintype G₁] [Fintype G] :
    card (structure_compatibility_and_submodule_decomposition G₁ G) = 3 * (card G₁ * card G) := by
  simp only [Fintype.card_sigma, Fintype.card_fin]
  simp [option_sum_cardinality, Fintype.sum_sum_type] <;> ring

private lemma perm_extension_card_mul {D Q X X' H : Type} [Fintype X] [Fintype X'] [Fintype H] {param_b_n_k_product s : ℕ}
    {π' : D → Equiv.Perm X'} (h : bounded_by_product_decomp param_b_n_k_product s π') (ε : X' × H ≃ X) {pm : Q → H → Equiv.Perm X'}
    (fl : Q → Equiv.Perm H) (pm_intertwining : ∀ q u, pm q u = 1 ∨ ∃ i, pm q u = π' i) :
    bounded_by_product_decomp (card H * param_b_n_k_product) s fun q => perm_from_product_equiv ε (pm q) (fl q) := by
  obtain ⟨Y, _, e, hY, hc⟩ := h
  refine ⟨H × Y, inferInstance, (Equiv.prodAssoc _ _ _).trans ((Equiv.prodComm _ _).trans
    ((e.prodCongr (Equiv.refl H)).trans ε)), by simpa using Nat.mul_le_mul_left _ hY,
    fun q => perm_membership_equiv_decomp.2 ?_⟩
  choose σ v boolean_component_weight using fun u => show ∃ σ, ∃ v : Y → bool_vec s, ∀ y w,
      pm q u (e (y, w)) = e (σ y, w + v y) from (pm_intertwining q u).elim
    (fun h1 => ⟨id, 0, by simp [h1]⟩) fun ⟨i, hi⟩ => by rw [hi]; exact perm_membership_equiv_decomp.1 (hc i)
  exact ⟨fun p => (fl q p.1, σ p.1 p.2), fun p => v p.1 p.2, fun ⟨u, y⟩ w => by simp [boolean_component_weight]⟩

private lemma algebraic_bound_inequality {x d h c t lam : ℕ} {g y Ψ ker_cod_restrict Φ w_field_2 : ℝ} (hΨ : 0 ≤ Ψ) (hh : h ≤ 4 * d)
    (hx : x ≤ w_field_2) (hy0 : 0 ≤ y) (hy : y ≤ w_field_2) (hΦ : x * d * Ψ ≤ Φ) (ht : 6 * c ≤ t)
    (injectivity_proof : g * ker_cod_restrict ≤ (16 * lam + 2) * h * Ψ + c * x + c * y) :
    x * (3 * g) * ker_cod_restrict ≤ (192 * lam + 24) * Φ + t * w_field_2 ^ 2 := by
  have hx0 : (0 : ℝ) ≤ x := x.cast_nonneg
  have h3 : (x : ℝ) * x ≤ w_field_2 ^ 2 := by nlinarith
  have h4 : (x : ℝ) * y ≤ w_field_2 ^ 2 := by nlinarith
  have h5 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (by exact_mod_cast hh : (h : ℝ) ≤ 4 * d) (by positivity : (0 : ℝ) ≤ 16 * lam + 2)) hΨ
  calc (x : ℝ) * (3 * g) * ker_cod_restrict = 3 * x * (g * ker_cod_restrict) := by ring
    _ ≤ 3 * x * ((16 * lam + 2) * (4 * d) * Ψ + c * x +           c * y) :=
      mul_le_mul_of_nonneg_left (injectivity_proof.trans (by linarith))     (by positivity)
    _ = (192 * lam + 24) * (x * d * Ψ) + 3 * c * (x * x)          + 3 * c * (x * y) := by ring
    _ ≤ (192 * lam + 24) * Φ + 3 * c * w_field_2 ^ 2 + 3 * c *      w_field_2 ^ 2 := by gcongr
    _ ≤ _ := by
      nlinarith [mul_le_mul_of_nonneg_right (by exact_mod_cast    ht : (6 * c : ℝ) ≤ t) (sq_nonneg w_field_2)]

lemma existence_of_t_and_f_bounded_approximation_arrays_3 (D : Type) {G₁ G : Type} [Fintype D] [Fintype G₁] [Fintype G] [Nonempty G₁]
    [Nonempty G] {k lam β ld : ℕ} (hk : 2 ^ k ≤ 4 * card D) (port : D × Bool ↪ bool_vec k)
    {f₁ : G₁ → Equiv.Perm (bool_vec k)} {fl : G → Equiv.Perm (bool_vec k)}
    (hh : ∀ 𝓕 p j, hyp 𝓕 p j → group_local_satisfiability 𝓕 p j fl β ld) (hR : sub_approximation_closure f₁ (card G) β (ld + 1) lam) (c : ℕ) :
    ∃ t f, inductive_step_property_bounded_approximation_arrays hyp D (structure_compatibility_and_submodule_decomposition G₁ G) 1 (192 * lam + 24) 1 c t f := by
  obtain ⟨c', hc'⟩ := merge_map D fl port hR c
  refine ⟨6 * c' + 4 * card D + 1, Module.finrank (ZMod 2) (bool_vec k),
    fun 𝒜 nR N K param_b_n_k_product s B w_field_2 Φ ok hy final_assembly_result sd hΦ substitution_hom => ?_⟩
  obtain ⟨X, _, _, π, Ψ, h_witness_18, sym, state, energy_functional⟩ := substitution_hom
  have hXB : card X ≤ B := by exact_mod_cast h_witness_18.trans sd.nodes
  have hσ : 𝒜.σ₁ ≤ B := by
    have h1 : 𝒜.z * 𝒜.σ₁ ≤ B := by exact_mod_cast (sd.z_sigma_le_w_unit (by omega)).trans sd.nodes
    nlinarith [𝒜.hz.out]
  have hH : card (bool_vec k) ≤ 4 * card D := by simpa [bool_vec] using hk
  obtain ⟨X', _, _, π', ε, v, lift, sym'⟩ :=
    unfold sym ((Nat.mul_le_mul_right param_b_n_k_product (by omega)).trans_lt sd.finite_invariant_set_exists_valuation_homogeneous_polynomials_3)
  obtain ⟨pm, perm_h, ker_cod_restrict, pm_intertwining, st, state_prop⟩ := hc' 𝒜 X X' π π' ε v nR N K B Ψ lift ok (by omega)
    (hh _ _ _ (hy _ (by omega) (by omega))) state (sd.feasibility_load_bound (by omega)) (energy_functional.trans hΦ)
    sd.nR_le_nb (sd.scaled_bound_feasibility_condition_bounds (by nlinarith) (by omega))
  obtain ⟨Y, _, e, hY, hc⟩ := perm_extension_card_mul sym' ε perm_h pm_intertwining
  refine ⟨X, _, ‹_›, fun q => perm_from_product_equiv ε (pm q) (perm_h q), ker_cod_restrict, by simpa using h_witness_18,
    ⟨Y, _, e, hY.trans (Nat.mul_le_mul_right _ (by omega)), hc⟩,
    st.mono (by omega) (by gcongr; omega) (by nlinarith) (Nat.mul_le_mul_right _ (by omega)) le_rfl,
    ?_⟩
  simp only [card_triple_set, Nat.cast_mul, Nat.cast_ofNat]
  exact algebraic_bound_inequality state.s_nonneg hH h_witness_18 (by positivity) (sd.z_sigma_le_w_unit (by omega)) energy_functional (by omega) state_prop

end
end entropy_decomposition_determinant.circuit_complexity_encoding.bounded_approximation_arrays
